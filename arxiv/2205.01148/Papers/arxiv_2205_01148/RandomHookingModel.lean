module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.HookStepMetric
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform Multi-Hooking Network Process and Hypergeometric Transitions

This module formalizes the probability space for the uniform without-replacement multi-hooking
network model (Section 3), the hypergeometric latch-degree transition law (Section 4.3), the
joint uniform node-selection space for random-node observables (Sections 4.2 and 5.2), and the
one-step expectation recurrences for degree counts, total path length, and birth-cohort node
degrees (Sections 4.1, 4.3, and 5.1) of Bhutani, Kalpathy, and Mahmoud,
*Random multi-hooking networks* (`arXiv:2205.01148v1`):

* the finite-horizon trajectory carrier `HookingState G₀ h k n` and realized network multigraph
  `stateGraph s`, equipped with the uniform probability measure `hookingMeasure G₀ h k n` over all
  step-by-step without-replacement latch selections of size `k m` (`0 ≤ m < n`), plus the joint
  uniform node-selection space `RandomNodeState` and `randomNodeMeasure`;
* the one-step expectation disintegration `integral_hookingMeasure_succ`, uniform `powersetCard`
  inclusion expectations `sum_powersetCard_indicator_mem` and `sum_powersetCard_card_inter`, and
  the exact pushforward identification `map_card_inter_uniformOn_powersetCard` with
  `TauCeti.Probability.hypergeometricMeasure`;
* the unconditional one-step expectation recurrences for the degree-`d` vertex count
  (`integral_degCount_hookingMeasure_succ`), the total path length relative to the seed hook
  (`integral_totalPathLength_hookingMeasure_succ`), and the degree of a tracked birth-cohort node
  created at step `j ≤ n` (`CohortNode`, `cohortVert`, `integral_cohortVert_deg_succ`), together
  with the canonical 2-vertex complete seed graph `k2Seed`.

## Main declarations

* `HookingState`, `stateGraph`, `hookingMeasure`, `isProbabilityMeasure_hookingMeasure`:
  finite-horizon trajectory space and uniform probability measure.
* `RandomNodeState`, `randomNodeMeasure`, `integral_randomNodeMeasure`: joint uniform trajectory
  and vertex selection space for random-node degree and depth observables.
* `integral_hookingMeasure_succ`: one-step conditional expectation disintegration.
* `sum_powersetCard_indicator_mem`, `map_card_inter_uniformOn_powersetCard`,
  `sum_powersetCard_card_inter`: subset-inclusion probabilities and hypergeometric transition law.
* `integral_degCount_hookingMeasure_succ`, `integral_degCount_minDeg_hookingMeasure_succ`:
  expected degree-`d` and smallest-degree vertex count step recurrences.
* `integral_totalPathLength_hookingMeasure_succ`: expected total path length step recurrence.
* `CohortNode`, `latchAt`, `cohortVert`, `integral_cohortVert_deg_succ`,
  `integral_cohortVert_deg_self`, `k2Seed`: birth-cohort node tracking, expected degree recurrence,
  and the $K_2$ seed multigraph under standard Lean axioms.

## Source correspondence

* Section 3: `HookingState`, `stateGraph`, `hookingMeasure`,
  `map_card_inter_uniformOn_powersetCard`.
* Section 4.1 (`\label{Theo:deg}` step recurrence and Remark 4.3 seed): `CohortNode`,
  `cohortVert`, `integral_cohortVert_deg_self`, `integral_cohortVert_deg_succ`, `k2Seed`.
* Section 4.2 and Section 5.2 (uniformly chosen node in $G_n$): `RandomNodeState`,
  `randomNodeMeasure`, `integral_randomNodeMeasure`.
* Section 4.3:
  `map_latchDegInter_uniformOn_latchSample`, `conditional_degCount_stateGraph_succ`,
  `integral_degCount_hookingMeasure_succ`, `integral_degCount_minDeg_hookingMeasure_succ`.
* Section 5.1: `integral_sum_latch_nodeDepth_hookingMeasure`,
  `integral_totalPathLength_hookingMeasure_succ`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped Graph ENNReal

namespace Papers.arxiv_2205_01148

universe u v

/-! ### Finite-horizon trajectory space and uniform probability measure -/

/-- Admissible size-`r` latch batch chosen without replacement from `V(G)`. -/
@[ext]
structure LatchSet {α : Type u} {β : Type v} (G : Graph α β) (r : ℕ) : Type u where
  /-- Selected finite batch of latch vertices. -/
  val : Finset α
  /-- Membership in `V(G)` and batch cardinality `r`. -/
  property : (val : Set α) ⊆ V(G) ∧ val.card = r

/-- Simultaneous structural recursion constructing the step-`n` trajectory type and its realized
multi-hooking multigraph. -/
@[expose]
noncomputable def hookingStateAux {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) :
    (n : ℕ) → Σ S : Type u, S → Graph (HookingVert α₀ n) (HookingEdge α₀ β₀ n)
  | 0 => ⟨PUnit, fun _ ↦ hookingGraph G₀ h (fun _ ↦ ∅) 0⟩
  | n + 1 =>
    let prev := hookingStateAux G₀ h k n
    ⟨Σ s : prev.1, LatchSet (prev.2 s) (k n),
      fun p ↦ hookStep (prev.2 p.1) G₀ h (p.2.val : Set (HookingVert α₀ n))⟩

/-- Finite-horizon trajectory space at step `n` of the uniform without-replacement multi-hooking
network grown from seed `G₀` with hook `h` and building sequence `k`. -/
@[expose]
noncomputable def HookingState {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) (n : ℕ) : Type u :=
  (hookingStateAux G₀ h k n).1

/-- The realized multigraph `G_n` associated with a trajectory `s : HookingState G₀ h k n`. -/
@[expose]
noncomputable def stateGraph {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {n : ℕ}
    (s : HookingState G₀ h k n) : Graph (HookingVert α₀ n) (HookingEdge α₀ β₀ n) :=
  (hookingStateAux G₀ h k n).2 s

/-- Type of admissible size-`k n` latch subsets of `V(stateGraph s)` at trajectory `s`. -/
abbrev LatchSample {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {n : ℕ} (s : HookingState G₀ h k n) : Type u :=
  LatchSet (stateGraph s) (k n)

/-- Step constructor extending `s : HookingState G₀ h k n` by `L : LatchSample s`. -/
@[expose]
noncomputable def HookingState.step {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {n : ℕ}
    (s : HookingState G₀ h k n) (L : LatchSample s) : HookingState G₀ h k (n + 1) :=
  ⟨s, L⟩

section TrajectorySpace

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

@[simp, grind =]
theorem stateGraph_zero (s : HookingState G₀ h k 0) :
    stateGraph s = hookingGraph G₀ h (fun _ ↦ ∅) 0 := by rfl

@[simp, grind =]
theorem stateGraph_step {n : ℕ} (s : HookingState G₀ h k n) (L : LatchSample s) :
    stateGraph (HookingState.step s L) =
      hookStep (stateGraph s) G₀ h (L.1 : Set (HookingVert α₀ n)) := by rfl

/-- Every realized trajectory multigraph `stateGraph s` has finite vertex set when `V(G₀)` is
finite. -/
theorem finite_vertexSet_stateGraph (hV₀ : V(G₀).Finite) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n), V(stateGraph s).Finite
  | 0, _ => finite_vertexSet_hookingGraph h (fun _ ↦ ∅) hV₀ 0
  | _ + 1, s' =>
      let s : HookingState G₀ h k _ := s'.1
      finite_vertexSet_hookStep (finite_vertexSet_stateGraph hV₀ s) hV₀

/-- Every realized trajectory multigraph `stateGraph s` has finite edge set when `V(G₀)` and
`E(G₀)` are finite. -/
theorem finite_edgeSet_stateGraph (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n), E(stateGraph s).Finite
  | 0, _ => finite_edgeSet_hookingGraph h (fun _ ↦ ∅) hV₀ hE₀ 0
  | _ + 1, s' =>
      let s : HookingState G₀ h k _ := s'.1
      finite_edgeSet_hookStep (finite_vertexSet_stateGraph hV₀ s)
        (finite_edgeSet_stateGraph hV₀ hE₀ s) hE₀

/-- Exact deterministic vertex-count identity `|V(stateGraph s)| = hookingOrder |V(G₀)| k n`. -/
theorem ncard_vertexSet_stateGraph (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n),
      V(stateGraph s).ncard = hookingOrder V(G₀).ncard k n
  | 0, s => by simp [stateGraph_zero]
  | n + 1, s' => by
    let s : HookingState G₀ h k n := s'.1
    let L : LatchSample s := s'.2
    change V(hookStep (stateGraph s) G₀ h (L.1 : Set (HookingVert α₀ n))).ncard =
      hookingOrder V(G₀).ncard k (n + 1)
    rw [hookingOrder_succ,
      ncard_vertexSet_hookStep (finite_vertexSet_stateGraph hV₀ s) hV₀ hh L.2.1,
      ncard_vertexSet_stateGraph hV₀ hh s, Set.ncard_coe_finset, L.2.2]

/-- Exact deterministic edge-count identity
`|E(stateGraph s)| = |E(G₀)| * (1 + ∑ i ∈ Finset.range n, k i)`. -/
theorem ncard_edgeSet_stateGraph (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n),
      E(stateGraph s).ncard = E(G₀).ncard * (1 + ∑ i ∈ Finset.range n, k i)
  | 0, s => by
    rw [stateGraph_zero, hookingGraph_zero, ncard_edgeSet_uliftEdgeGraph]
    simp
  | n + 1, s' => by
    let s : HookingState G₀ h k n := s'.1
    let L : LatchSample s := s'.2
    change E(hookStep (stateGraph s) G₀ h (L.1 : Set (HookingVert α₀ n))).ncard =
      E(G₀).ncard * (1 + ∑ i ∈ Finset.range (n + 1), k i)
    rw [ncard_edgeSet_hookStep (finite_vertexSet_stateGraph hV₀ s)
        (finite_edgeSet_stateGraph hV₀ hE₀ s) hE₀ L.2.1,
      ncard_edgeSet_stateGraph hV₀ hE₀ s, Set.ncard_coe_finset, L.2.2, Finset.sum_range_succ]
    ring

/-- Lower-bound preservation `d ≤ (stateGraph s).degree v` when every seed vertex has degree at
least `d`. -/
theorem le_degree_stateGraph (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) {d : ℕ}
    (hd : ∀ u ∈ V(G₀), d ≤ G₀.degree u) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n) (v : HookingVert α₀ n),
      v ∈ V(stateGraph s) → d ≤ (stateGraph s).degree v
  | 0, s, v, hv => by
    rw [stateGraph_zero] at hv ⊢
    simpa using hd v (by simpa using hv)
  | _ + 1, s', v, hv =>
    let s : HookingState G₀ h k _ := s'.1
    le_degree_hookStep (finite_edgeSet_stateGraph hV₀ hE₀ s) hE₀
      (le_degree_stateGraph hV₀ hE₀ hd s) (fun u hu _ ↦ hd u hu) v hv

/-- Equivalence between `LatchSample s` and `(V(stateGraph s)).powersetCard (k n)`. -/
noncomputable def latchSampleEquivPowersetCard {n : ℕ} (hV₀ : V(G₀).Finite)
    (s : HookingState G₀ h k n) :
    LatchSample s ≃
      ((finite_vertexSet_stateGraph hV₀ s).toFinset.powersetCard (k n) :
        Finset (Finset (HookingVert α₀ n))) where
  toFun L := ⟨L.1, Finset.mem_powersetCard.mpr
    ⟨fun _ hx ↦ (finite_vertexSet_stateGraph hV₀ s).mem_toFinset.mpr
      (L.2.1 (Finset.mem_coe.mpr hx)), L.2.2⟩⟩
  invFun L := ⟨L.1,
    ⟨fun _ hx ↦ (finite_vertexSet_stateGraph hV₀ s).mem_toFinset.mp
      ((Finset.mem_powersetCard.mp L.2).1 (Finset.mem_coe.mp hx)),
      (Finset.mem_powersetCard.mp L.2).2⟩⟩
  left_inv _ := LatchSet.ext rfl
  right_inv _ := Subtype.ext rfl

/-- `Fintype` instance on `LatchSample s` when `V(G₀)` is finite. -/
noncomputable instance instFintypeLatchSample [Finite V(G₀)] {n : ℕ}
    (s : HookingState G₀ h k n) : Fintype (LatchSample s) :=
  Fintype.ofEquiv _ (latchSampleEquivPowersetCard (Set.toFinite V(G₀)) s).symm

/-- Explicit `Fintype` constructor on `HookingState G₀ h k n` from `hV₀ : V(G₀).Finite`. -/
@[instance_reducible]
noncomputable def fintypeHookingState (hV₀ : V(G₀).Finite) :
    (n : ℕ) → Fintype (HookingState G₀ h k n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    let _ := fintypeHookingState hV₀ n
    let _ : ∀ s : HookingState G₀ h k n, Fintype (LatchSample s) := fun s ↦
      Fintype.ofEquiv _ (latchSampleEquivPowersetCard hV₀ s).symm
    inferInstanceAs (Fintype (Σ s : HookingState G₀ h k n, LatchSample s))

/-- `Fintype` instance on `HookingState G₀ h k n` when `V(G₀)` is finite. -/
noncomputable instance instFintypeHookingState [Finite V(G₀)] (n : ℕ) :
    Fintype (HookingState G₀ h k n) :=
  fintypeHookingState (Set.toFinite V(G₀)) n

/-- Number of admissible size-`k n` latch batches at trajectory `s` equals `(τ_n).choose (k n)`. -/
theorem card_latchSample [Finite V(G₀)] {n : ℕ} (hh : h ∈ V(G₀)) (s : HookingState G₀ h k n) :
    Fintype.card (LatchSample s) = (hookingOrder V(G₀).ncard k n).choose (k n) := by
  have hV₀ : V(G₀).Finite := Set.toFinite V(G₀)
  rw [Fintype.card_congr (latchSampleEquivPowersetCard hV₀ s), Fintype.card_coe,
    Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card _ (finite_vertexSet_stateGraph hV₀ s),
    ncard_vertexSet_stateGraph hV₀ hh s]

@[simp]
theorem card_hookingState_zero [Finite V(G₀)] : Fintype.card (HookingState G₀ h k 0) = 1 :=
  Fintype.card_punit

/-- Stepwise cardinality product formula for `HookingState`. -/
theorem card_hookingState_succ [Finite V(G₀)] (hh : h ∈ V(G₀)) (n : ℕ) :
    Fintype.card (HookingState G₀ h k (n + 1)) =
      Fintype.card (HookingState G₀ h k n) * (hookingOrder V(G₀).ncard k n).choose (k n) := by
  let instSig : Fintype (Σ s : HookingState G₀ h k n, LatchSample s) := inferInstance
  have heq : Fintype.card (HookingState G₀ h k (n + 1)) =
      @Fintype.card (Σ s : HookingState G₀ h k n, LatchSample s) instSig :=
    @Fintype.card_congr (HookingState G₀ h k (n + 1))
      (Σ s : HookingState G₀ h k n, LatchSample s)
      (instFintypeHookingState (n + 1)) instSig (Equiv.refl _)
  rw [heq, @Fintype.card_sigma _ _ (instFintypeHookingState (G₀ := G₀) (h := h) (k := k) n)
    instFintypeLatchSample]
  simp [card_latchSample hh]

/-- Nonemptiness of `HookingState G₀ h k n` under `k m ≤ τ_m`. -/
theorem nonempty_hookingState (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    Nonempty (HookingState G₀ h k n) := by
  have : Finite V(G₀) := hV₀
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih =>
    obtain ⟨s⟩ := ih
    obtain ⟨L⟩ := Fintype.card_pos_iff.mp
      (card_latchSample hh s ▸ Nat.choose_pos (horder n))
    exact ⟨HookingState.step s L⟩

/-- Discrete `MeasurableSpace` (`⊤`) on `HookingState G₀ h k n`. -/
instance instMeasurableSpaceHookingState {n : ℕ} :
    MeasurableSpace (HookingState G₀ h k n) := ⊤

/-- `DiscreteMeasurableSpace` instance on `HookingState G₀ h k n`. -/
instance instDiscreteMeasurableSpaceHookingState {n : ℕ} :
    DiscreteMeasurableSpace (HookingState G₀ h k n) := ⟨fun _ ↦ trivial⟩

/-- Discrete `MeasurableSpace` (`⊤`) on `LatchSet G r`. -/
instance instMeasurableSpaceLatchSet {α : Type u} {β : Type v} {G : Graph α β} {r : ℕ} :
    MeasurableSpace (LatchSet G r) := ⊤

/-- `DiscreteMeasurableSpace` instance on `LatchSet G r`. -/
instance instDiscreteMeasurableSpaceLatchSet {α : Type u} {β : Type v} {G : Graph α β} {r : ℕ} :
    DiscreteMeasurableSpace (LatchSet G r) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on the step-`n` trajectory space `HookingState G₀ h k n`. -/
noncomputable def hookingMeasure (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) (n : ℕ) :
    Measure (HookingState G₀ h k n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (HookingState G₀ h k n))

/-- Unfolded definition of `hookingMeasure`. -/
theorem hookingMeasure_def (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) (n : ℕ) :
    hookingMeasure G₀ h k n =
      ProbabilityTheory.uniformOn (Set.univ : Set (HookingState G₀ h k n)) := by
  rfl

/-- `hookingMeasure G₀ h k n` is a probability measure whenever `V(G₀)` is finite, `h ∈ V(G₀)`,
and `k m ≤ hookingOrder V(G₀).ncard k m` for all `m`. -/
theorem isProbabilityMeasure_hookingMeasure (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    IsProbabilityMeasure (hookingMeasure G₀ h k n) := by
  have : Finite V(G₀) := hV₀
  have : Nonempty (HookingState G₀ h k n) := nonempty_hookingState hV₀ hh horder n
  rw [hookingMeasure_def]
  infer_instance

/-- Every real-valued observable on `HookingState G₀ h k n` is integrable under `hookingMeasure`
when `V(G₀)` is finite. -/
theorem integrable_hookingMeasure [Finite V(G₀)] {n : ℕ}
    (f : HookingState G₀ h k n → ℝ) : Integrable f (hookingMeasure G₀ h k n) := by
  rw [hookingMeasure_def, ← Finset.coe_univ]
  exact Finset.integrable_uniformOn_finset Finset.univ f

@[simp]
theorem integral_hookingMeasure_zero [Finite V(G₀)] (f : HookingState G₀ h k 0 → ℝ) :
    ∫ s, f s ∂(hookingMeasure G₀ h k 0) = f PUnit.unit := by
  rw [hookingMeasure_def, TauCeti.Probability.integral_uniformOn_univ, card_hookingState_zero]
  have hsum : (∑ s : HookingState G₀ h k 0, f s) = f PUnit.unit := by
    change (@Finset.univ PUnit inferInstance).sum f = f PUnit.unit
    rw [Finset.univ_unique]
    exact Finset.sum_singleton f PUnit.unit
  simp [hsum]

/-! ### One-step disintegration and joint random-node probability space -/

/-- One-step expectation disintegration for `hookingMeasure`. -/
theorem integral_hookingMeasure_succ [Finite V(G₀)] (hh : h ∈ V(G₀)) (n : ℕ)
    (f : HookingState G₀ h k (n + 1) → ℝ) :
    ∫ s', f s' ∂(hookingMeasure G₀ h k (n + 1)) =
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
        ∫ s, (∑ L : LatchSample s, f ⟨s, L⟩) ∂(hookingMeasure G₀ h k n) := by
  rw [hookingMeasure_def, hookingMeasure_def, TauCeti.Probability.integral_uniformOn_univ,
    TauCeti.Probability.integral_uniformOn_univ, card_hookingState_succ hh n]
  have hsum : (∑ s' : HookingState G₀ h k (n + 1), f s') =
      ∑ s : HookingState G₀ h k n, ∑ L : LatchSample s, f ⟨s, L⟩ := by
    let instSig : Fintype (Σ s : HookingState G₀ h k n, LatchSample s) := inferInstance
    have heq := @Fintype.sum_equiv (HookingState G₀ h k (n + 1))
      (Σ s : HookingState G₀ h k n, LatchSample s) ℝ
      (instFintypeHookingState (n + 1)) instSig _ (Equiv.refl _) f f (fun _ ↦ rfl)
    rw [heq]
    exact @Fintype.sum_sigma _ _ ℝ
      (instFintypeHookingState (G₀ := G₀) (h := h) (k := k) n) instFintypeLatchSample _ f
  rw [hsum]
  simp only [Nat.cast_mul, smul_eq_mul, mul_inv_rev]
  ring

/-- Reindexation of a sum over `LatchSample s` to `powersetCard (k n)` of `V(stateGraph s)`. -/
theorem sum_latchSample_eq_sum_powersetCard [Finite V(G₀)] {n : ℕ} (hV₀ : V(G₀).Finite)
    (s : HookingState G₀ h k n) (g : Finset (HookingVert α₀ n) → ℝ) :
    (∑ L : LatchSample s, g L.1) =
      ∑ L ∈ (finite_vertexSet_stateGraph hV₀ s).toFinset.powersetCard (k n), g L := by
  rw [← Finset.sum_attach ((finite_vertexSet_stateGraph hV₀ s).toFinset.powersetCard (k n)) g]
  exact Fintype.sum_equiv (latchSampleEquivPowersetCard hV₀ s)
    (fun L ↦ g L.1) (fun L ↦ g L.1) (fun _ ↦ rfl)

end TrajectorySpace

/-- Outcome `(traj, node)` of sampling a step-`n` trajectory together with a vertex in the
realized network `stateGraph traj`. -/
structure RandomNodeState {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) (n : ℕ) : Type u where
  /-- Realized step-`n` hooking trajectory. -/
  traj : HookingState G₀ h k n
  /-- Selected vertex in `V(stateGraph traj)`. -/
  node : HookingVert α₀ n
  /-- Membership witness `node ∈ V(stateGraph traj)`. -/
  node_mem : node ∈ V(stateGraph traj)

section RandomNode

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

/-- Equivalence between `RandomNodeState G₀ h k n` and the sigma type over finite vertex sets. -/
noncomputable def randomNodeStateEquivSigma (hV₀ : V(G₀).Finite) (n : ℕ) :
    RandomNodeState G₀ h k n ≃
      Σ s : HookingState G₀ h k n, (finite_vertexSet_stateGraph hV₀ s).toFinset where
  toFun p :=
    ⟨p.traj, ⟨p.node, (finite_vertexSet_stateGraph hV₀ p.traj).mem_toFinset.mpr p.node_mem⟩⟩
  invFun q := ⟨q.1, q.2.1, (finite_vertexSet_stateGraph hV₀ q.1).mem_toFinset.mp q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by rcases q with ⟨s, ⟨v, hv⟩⟩; rfl

/-- `Fintype` instance on `RandomNodeState G₀ h k n` when `V(G₀)` is finite. -/
noncomputable instance instFintypeRandomNodeState [Finite V(G₀)] (n : ℕ) :
    Fintype (RandomNodeState G₀ h k n) :=
  Fintype.ofEquiv _ (randomNodeStateEquivSigma (Set.toFinite V(G₀)) n).symm

/-- Discrete `MeasurableSpace` (`⊤`) on `RandomNodeState G₀ h k n`. -/
instance instMeasurableSpaceRandomNodeState {n : ℕ} :
    MeasurableSpace (RandomNodeState G₀ h k n) := ⊤

/-- `DiscreteMeasurableSpace` instance on `RandomNodeState G₀ h k n`. -/
instance instDiscreteMeasurableSpaceRandomNodeState {n : ℕ} :
    DiscreteMeasurableSpace (RandomNodeState G₀ h k n) := ⟨fun _ ↦ trivial⟩

theorem card_randomNodeState [Finite V(G₀)] (hh : h ∈ V(G₀)) (n : ℕ) :
    Fintype.card (RandomNodeState G₀ h k n) =
      Fintype.card (HookingState G₀ h k n) * hookingOrder V(G₀).ncard k n := by
  have hV₀ : V(G₀).Finite := Set.toFinite V(G₀)
  rw [Fintype.card_congr (randomNodeStateEquivSigma hV₀ n), Fintype.card_sigma]
  have hterm : ∀ s : HookingState G₀ h k n,
      Fintype.card (finite_vertexSet_stateGraph hV₀ s).toFinset = hookingOrder V(G₀).ncard k n := by
    intro s
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ (finite_vertexSet_stateGraph hV₀ s),
      ncard_vertexSet_stateGraph hV₀ hh s]
  simp [hterm]

/-- Uniform probability measure on `RandomNodeState G₀ h k n`: because every step-`n` trajectory
has identical vertex count `τ_n`, uniform selection on `RandomNodeState G₀ h k n` equals sampling
`s ∼ hookingMeasure G₀ h k n` followed by `v ∼ uniformOn V(stateGraph s)`. -/
noncomputable def randomNodeMeasure (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) (n : ℕ) :
    Measure (RandomNodeState G₀ h k n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (RandomNodeState G₀ h k n))

theorem randomNodeMeasure_def (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) (n : ℕ) :
    randomNodeMeasure G₀ h k n =
      ProbabilityTheory.uniformOn (Set.univ : Set (RandomNodeState G₀ h k n)) := by
  rfl

theorem isProbabilityMeasure_randomNodeMeasure (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    IsProbabilityMeasure (randomNodeMeasure G₀ h k n) := by
  have : Finite V(G₀) := hV₀
  obtain ⟨s⟩ := nonempty_hookingState hV₀ hh horder n
  have hmem : ∀ {m : ℕ} (t : HookingState G₀ h k m), embedSeedVert m h ∈ V(stateGraph t) := by
    intro m
    induction m with
    | zero => intro _; simpa [stateGraph_zero] using hh
    | succ m ih => intro t'; exact mem_vertexSet_hookStep_inl.mpr (ih t'.1)
  have : Nonempty (RandomNodeState G₀ h k n) := ⟨⟨s, embedSeedVert n h, hmem s⟩⟩
  rw [randomNodeMeasure_def]
  infer_instance

/-- Disintegration of expectation under `randomNodeMeasure` into `hookingMeasure` and the
trajectory-wise vertex average `(1 / τ_n) * ∑_{v ∈ V(G_n)} f(s, v)`. -/
theorem integral_randomNodeMeasure (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) (n : ℕ)
    (f : HookingState G₀ h k n → HookingVert α₀ n → ℝ) :
    ∫ p, f p.traj p.node ∂(randomNodeMeasure G₀ h k n) =
      ((hookingOrder V(G₀).ncard k n : ℝ))⁻¹ *
        ∫ s, (∑ v ∈ (finite_vertexSet_stateGraph hV₀ s).toFinset, f s v)
          ∂(hookingMeasure G₀ h k n) := by
  have : Finite V(G₀) := hV₀
  rw [randomNodeMeasure_def, hookingMeasure_def, TauCeti.Probability.integral_uniformOn_univ,
    TauCeti.Probability.integral_uniformOn_univ, card_randomNodeState hh n]
  have hsum : (∑ p : RandomNodeState G₀ h k n, f p.traj p.node) =
      ∑ s : HookingState G₀ h k n, ∑ v ∈ (finite_vertexSet_stateGraph hV₀ s).toFinset, f s v := by
    rw [Fintype.sum_equiv (randomNodeStateEquivSigma hV₀ n)
      (fun p ↦ f p.traj p.node) (fun q ↦ f q.1 q.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Finset.sum_coe_sort (finite_vertexSet_stateGraph hV₀ s).toFinset (fun v ↦ f s v)
  rw [hsum]
  simp only [Nat.cast_mul, smul_eq_mul, mul_inv_rev]
  ring

end RandomNode

/-- Number of `r`-subsets of a finite set `V` containing a given element `v ∈ V` (`1 ≤ r`). -/
theorem card_filter_mem_powersetCard {α : Type*} [DecidableEq α]
    {V : Finset α} {v : α} {r : ℕ} (hv : v ∈ V) (hr : 1 ≤ r) :
    #{L ∈ V.powersetCard r | v ∈ L} = (V.card - 1).choose (r - 1) := by
  rw [← Finset.card_erase_of_mem hv, ← Finset.card_powersetCard (r - 1) (V.erase v)]
  refine Finset.card_bij (fun L _ ↦ L.erase v) ?_ ?_ ?_
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hL ⊢
    exact ⟨Finset.erase_subset_erase v hL.1.1, by rw [Finset.card_erase_of_mem hL.2, hL.1.2]⟩
  · intro L₁ hL₁ L₂ hL₂ heq
    simp only [Finset.mem_filter] at hL₁ hL₂
    rw [← Finset.insert_erase hL₁.2, ← Finset.insert_erase hL₂.2, heq]
  · intro M hM
    simp only [Finset.mem_powersetCard] at hM
    have hvM : v ∉ M := fun hm ↦ Finset.notMem_erase v V (hM.1 hm)
    refine ⟨insert v M, ?_, Finset.erase_insert hvM⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
    exact ⟨Finset.insert_subset_iff.mpr ⟨hv, hM.1.trans (Finset.erase_subset v V)⟩,
      by rw [Finset.card_insert_of_notMem hvM, hM.2]; omega⟩

/-- Inclusion probability of `v ∈ V` in a uniformly chosen `r`-subset of `V`. -/
theorem sum_powersetCard_indicator_mem {α : Type*} [DecidableEq α]
    {V : Finset α} {v : α} {r : ℕ} (hv : v ∈ V) (hr : r ≤ V.card) :
    ((V.card.choose r : ℝ))⁻¹ * (#{L ∈ V.powersetCard r | v ∈ L} : ℝ) =
      (r : ℝ) / (V.card : ℝ) := by
  have hVpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨v, hv⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp [Finset.powersetCard_zero]
  · rw [card_filter_mem_powersetCard hv hr1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : V.card ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hid : (V.card : ℝ) * ((V.card - 1).choose j : ℝ) =
        (V.card.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show V.card * (V.card - 1).choose j = V.card.choose (j + 1) * (j + 1) by
        rw [hm, Nat.succ_sub_one]; exact Nat.add_one_mul_choose_eq m j)
    have hV_ne : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC_ne : (V.card.choose (j + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
    rw [Nat.succ_sub_one]
    change ((V.card.choose (j + 1) : ℝ))⁻¹ * ((V.card - 1).choose j : ℝ) =
      ((j + 1 : ℕ) : ℝ) / (V.card : ℝ)
    field_simp [hV_ne, hC_ne]
    linarith [hid]

/-- Normalized sum of an additive vertex functional over all `r`-subsets of `V`. -/
theorem sum_powersetCard_sum {α : Type*}
    {V : Finset α} {r : ℕ} (hr : r ≤ V.card) (w : α → ℝ) :
    ((V.card.choose r : ℝ))⁻¹ * (∑ L ∈ V.powersetCard r, ∑ v ∈ L, w v) =
      ((r : ℝ) / (V.card : ℝ)) * ∑ v ∈ V, w v := by
  classical
  by_cases hV : V = ∅
  · subst hV; obtain rfl : r = 0 := by simpa using hr
    simp
  · have hrewrite : ∀ L ∈ V.powersetCard r,
        (∑ v ∈ L, w v) = ∑ v ∈ V, if v ∈ L then w v else 0 := fun L hL ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hL).1]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ v ∈ V,
        ((V.card.choose r : ℝ))⁻¹ * (∑ L ∈ V.powersetCard r, if v ∈ L then w v else 0) =
          ((r : ℝ) / (V.card : ℝ)) * w v := fun v hv ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        sum_powersetCard_indicator_mem hv hr]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private lemma card_filter_card_inter_powersetCard {α : Type*} [DecidableEq α]
    {V S : Finset α} (hSV : S ⊆ V) {r j : ℕ} (hjr : j ≤ r) :
    #{L ∈ V.powersetCard r | (L ∩ S).card = j} =
      S.card.choose j * (V.card - S.card).choose (r - j) := by
  rw [← Finset.card_sdiff_of_subset hSV, ← Finset.card_powersetCard j S,
    ← Finset.card_powersetCard (r - j) (V \ S), ← Finset.card_product]
  refine Finset.card_bij (fun L _ ↦ (L ∩ S, L \ S)) ?_ ?_ ?_
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product] at hL ⊢
    exact ⟨⟨Finset.inter_subset_right, hL.2⟩,
      ⟨Finset.sdiff_subset_sdiff hL.1.1 Finset.Subset.rfl,
        by have := Finset.card_sdiff_add_card_inter L S; omega⟩⟩
  · intro L₁ _ L₂ _ heq
    have h1 : L₁ ∩ S = L₂ ∩ S := congrArg Prod.fst heq
    have h2 : L₁ \ S = L₂ \ S := congrArg Prod.snd heq
    have hu : ∀ M : Finset α, (M ∩ S) ∪ (M \ S) = M := fun M ↦ by
      ext x; by_cases hx : x ∈ S <;> simp
    rw [← hu L₁, ← hu L₂, h1, h2]
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hAB
    have hBS : Disjoint B S := Disjoint.mono_left hAB.2.1 disjoint_sdiff_self_left
    have hAB_disj : Disjoint A B := (Disjoint.mono_right hAB.1.1 hBS).symm
    have hinter : (A ∪ B) ∩ S = A := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨?_, fun hxA ↦ ⟨Or.inl hxA, hAB.1.1 hxA⟩⟩
      rintro ⟨hxA | hxB, hxS⟩
      · exact hxA
      · exact absurd hxS (Finset.disjoint_left.mp hBS hxB)
    have hsdiff_eq : (A ∪ B) \ S = B := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨?_, fun hxB ↦ ⟨Or.inr hxB, Finset.disjoint_left.mp hBS hxB⟩⟩
      rintro ⟨hxA | hxB, hxS⟩
      · exact absurd (hAB.1.1 hxA) hxS
      · exact hxB
    refine ⟨A ∪ B, ?_, Prod.ext hinter hsdiff_eq⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.union_subset (hAB.1.1.trans hSV) (hAB.2.1.trans Finset.sdiff_subset),
      by rw [Finset.card_union_of_disjoint hAB_disj, hAB.1.2, hAB.2.2]; omega⟩,
      by rw [hinter, hAB.1.2]⟩

/-- Pushforward of the uniform measure on `V.powersetCard r` along `L ↦ (L ∩ S).card` equals
`TauCeti.Probability.hypergeometricMeasure V.card S.card r`. -/
theorem map_card_inter_uniformOn_powersetCard {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    {V S : Finset α} (hSV : S ⊆ V) (r : ℕ) :
    (ProbabilityTheory.uniformOn (V.powersetCard r : Set (Finset α))).map
        (fun L ↦ (L ∩ S).card) =
      TauCeti.Probability.hypergeometricMeasure V.card S.card r := by
  have hK : S.card ≤ V.card := Finset.card_le_card hSV
  let P := V.powersetCard r
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [TauCeti.Probability.hypergeometricMeasure_singleton hK j,
    Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset P _)
      (MeasurableSet.singleton j),
    ← ProbabilityTheory.uniformOn_inter_self P.finite_toSet]
  have hinter_set : (P : Set (Finset α)) ∩ (fun L : Finset α ↦ (L ∩ S).card) ⁻¹' {j} =
      ((P.filter fun L ↦ (L ∩ S).card = j : Finset (Finset α)) : Set (Finset α)) := by ext; simp
  rw [hinter_set, ProbabilityTheory.uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ P), Finset.card_powersetCard]
  by_cases hjr : j ≤ r
  · rw [TauCeti.Probability.hypergeometricWeight_of_le hjr,
      card_filter_card_inter_powersetCard hSV hjr, Nat.cast_mul]
  · rw [TauCeti.Probability.hypergeometricWeight_of_not_le hjr]
    have hempty : P.filter (fun L ↦ (L ∩ S).card = j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun L hL hcard ↦ hjr <| by
        simpa [← hcard, (Finset.mem_powersetCard.mp hL).2] using
          Finset.card_le_card (Finset.inter_subset_left (s₁ := L) (s₂ := S))
    simp [hempty]

/-- Expectation of `(L ∩ S).card` under `uniformOn (V.powersetCard r)` via
`TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure`. -/
theorem integral_card_inter_uniformOn_powersetCard {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    {V S : Finset α} (hSV : S ⊆ V) {r : ℕ} (hr : r ≤ V.card) :
    ∫ L, ((L ∩ S).card : ℝ) ∂ProbabilityTheory.uniformOn (V.powersetCard r : Set (Finset α)) =
      (r : ℝ) * (S.card : ℝ) / (V.card : ℝ) := by
  let μ := ProbabilityTheory.uniformOn (V.powersetCard r : Set (Finset α))
  let cnt : Finset α → ℕ := fun L ↦ (L ∩ S).card
  have hae : AEMeasurable cnt μ := Finset.aemeasurable_uniformOn_finset (V.powersetCard r) cnt
  have h1 := integral_map (μ := μ.map cnt) (φ := (Nat.cast : ℕ → ℝ))
    Measurable.of_discrete.aemeasurable (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  have h2 := integral_map (μ := μ) (φ := cnt) hae
    (f := fun k : ℕ ↦ (k : ℝ)) Measurable.of_discrete.aestronglyMeasurable
  have hcast : ∫ x : ℝ, x ∂((μ.map cnt).map (Nat.cast : ℕ → ℝ)) =
      ∫ L, ((L ∩ S).card : ℝ) ∂μ := h1.trans h2
  rw [show ProbabilityTheory.uniformOn (V.powersetCard r : Set (Finset α)) = μ from rfl,
    ← hcast, show μ.map cnt = TauCeti.Probability.hypergeometricMeasure V.card S.card r from
      map_card_inter_uniformOn_powersetCard hSV r]
  exact TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure
    (Finset.card_le_card hSV) hr

/-- Sum of `(L ∩ S).card` over `L ∈ V.powersetCard r` for `S ⊆ V` and `r ≤ V.card`. -/
theorem sum_powersetCard_card_inter {α : Type*} [DecidableEq α]
    {V S : Finset α} (hSV : S ⊆ V) {r : ℕ} (hr : r ≤ V.card) :
    (∑ L ∈ V.powersetCard r, ((L ∩ S).card : ℝ)) =
      (V.card.choose r : ℝ) * ((r : ℝ) * (S.card : ℝ) / (V.card : ℝ)) := by
  let _ : MeasurableSpace (Finset α) := ⊤
  have : DiscreteMeasurableSpace (Finset α) := ⟨fun _ ↦ trivial⟩
  have hint := integral_card_inter_uniformOn_powersetCard hSV hr
  rw [Finset.integral_uniformOn_finset, Finset.card_powersetCard, smul_eq_mul] at hint
  have hC_ne : (V.card.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  rw [← hint]; field_simp [hC_ne]

/-! ### One-step expected degree-`d` count recurrence -/

section DegreeTransition

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

/-- Conditional on `s`, the count of chosen latches of degree `d` has law
`TauCeti.Probability.hypergeometricMeasure τ_n X_n (k n)`. -/
theorem map_latchDegInter_uniformOn_latchSample [Finite V(G₀)] {n : ℕ}
    (hh : h ∈ V(G₀)) (s : HookingState G₀ h k n) (d : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (LatchSample s))).map
        (fun L ↦ ((L.1 : Set (HookingVert α₀ n)) ∩ degVerts (stateGraph s) d).ncard) =
      TauCeti.Probability.hypergeometricMeasure
        (hookingOrder V(G₀).ncard k n) (degCount (stateGraph s) d) (k n) := by
  classical
  have hV₀ : V(G₀).Finite := Set.toFinite V(G₀)
  let hVs := finite_vertexSet_stateGraph hV₀ s
  let Vfin := hVs.toFinset
  have hsub : degVerts (stateGraph s) d ⊆ V(stateGraph s) := fun _ hm ↦ (mem_degVerts.mp hm).1
  let Sfin := (hVs.subset hsub).toFinset
  let _ : MeasurableSpace (Finset (HookingVert α₀ n)) := ⊤
  have : DiscreteMeasurableSpace (Finset (HookingVert α₀ n)) := ⟨fun _ ↦ trivial⟩
  have hSV : Sfin ⊆ Vfin := by
    rw [← Finset.coe_subset, hVs.coe_toFinset, (hVs.subset hsub).coe_toFinset]
    exact hsub
  have hVcard : Vfin.card = hookingOrder V(G₀).ncard k n := by
    rw [← Set.ncard_eq_toFinset_card _ hVs, ncard_vertexSet_stateGraph hV₀ hh s]
  have hScard : Sfin.card = degCount (stateGraph s) d :=
    ((Set.ncard_eq_toFinset_card _ (hVs.subset hsub)).symm).trans (degCount_def _ _).symm
  have hbij : Set.BijOn (fun L : LatchSample s ↦ L.1)
      (Set.univ : Set (LatchSample s)) (Vfin.powersetCard (k n) : Set _) :=
    ⟨fun L _ ↦ (latchSampleEquivPowersetCard hV₀ s L).2,
      fun _ _ _ _ heq ↦ LatchSet.ext heq,
      fun M hM ↦ ⟨(latchSampleEquivPowersetCard hV₀ s).symm ⟨M, hM⟩, trivial, rfl⟩⟩
  have hncard_eq : (fun L : LatchSample s ↦
        ((L.1 : Set (HookingVert α₀ n)) ∩ degVerts (stateGraph s) d).ncard) =
      (fun M : Finset (HookingVert α₀ n) ↦ (M ∩ Sfin).card) ∘ (fun L : LatchSample s ↦ L.1) := by
    ext L
    simp only [Function.comp_apply]
    rw [← Set.ncard_coe_finset, Finset.coe_inter, (hVs.subset hsub).coe_toFinset]
  rw [hncard_eq, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    hbij.map_uniformOn, ← hVcard, ← hScard]
  exact map_card_inter_uniformOn_powersetCard hSV (k n)

/-- Conditional expectation of `degCount` at step `n + 1` given trajectory `s`. -/
theorem conditional_degCount_stateGraph_succ [Finite V(G₀)] {n d : ℕ}
    (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀)) (hh_deg : 1 ≤ G₀.degree h)
    (hd : ∀ u ∈ V(G₀), d ≤ G₀.degree u)
    (hk : k n ≤ hookingOrder V(G₀).ncard k n) (s : HookingState G₀ h k n) :
    (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
        (∑ L : LatchSample s,
          (degCount (stateGraph (HookingState.step s L)) d : ℝ)) =
      (1 - (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
          (degCount (stateGraph s) d : ℝ) +
        ((degCount G₀ d : ℝ) - (hookHasDeg G₀ h d : ℝ)) * (k n : ℝ) := by
  classical
  have hV₀ : V(G₀).Finite := Set.toFinite V(G₀)
  let hVs := finite_vertexSet_stateGraph hV₀ s
  let hEs := finite_edgeSet_stateGraph hV₀ hE₀ s
  let Vfin := hVs.toFinset
  have hsub : degVerts (stateGraph s) d ⊆ V(stateGraph s) := fun _ hm ↦ (mem_degVerts.mp hm).1
  let Sfin := (hVs.subset hsub).toFinset
  have hSV : Sfin ⊆ Vfin := by
    rw [← Finset.coe_subset, hVs.coe_toFinset, (hVs.subset hsub).coe_toFinset]; exact hsub
  have hVcard : Vfin.card = hookingOrder V(G₀).ncard k n := by
    rw [← Set.ncard_eq_toFinset_card _ hVs, ncard_vertexSet_stateGraph hV₀ hh s]
  have hScard : Sfin.card = degCount (stateGraph s) d :=
    ((Set.ncard_eq_toFinset_card _ (hVs.subset hsub)).symm).trans (degCount_def _ _).symm
  have hstep : ∀ L : LatchSample s,
      (degCount (stateGraph (HookingState.step s L)) d : ℝ) =
        ((degCount (stateGraph s) d : ℝ) +
            ((degCount G₀ d : ℝ) - (hookHasDeg G₀ h d : ℝ)) * (k n : ℝ)) -
          ((L.1 ∩ Sfin).card : ℝ) := fun L ↦ by
    rw [stateGraph_step, degCount_hookStep_real hVs hV₀ hEs hE₀ hh hh_deg L.2.1
      (le_degree_stateGraph hV₀ hE₀ hd s)]
    have hinter : ((L.1 : Set (HookingVert α₀ n)) ∩ degVerts (stateGraph s) d).ncard =
        (L.1 ∩ Sfin).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_inter, (hVs.subset hsub).coe_toFinset]
    rw [Set.ncard_coe_finset, L.2.2, hinter]; ring
  simp_rw [hstep]
  have h1 := sum_latchSample_eq_sum_powersetCard hV₀ s
    (fun M ↦ ((degCount (stateGraph s) d : ℝ) +
      ((degCount G₀ d : ℝ) - (hookHasDeg G₀ h d : ℝ)) * (k n : ℝ)) - ((M ∩ Sfin).card : ℝ))
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_powersetCard, nsmul_eq_mul, sum_powersetCard_card_inter hSV (hVcard ▸ hk),
    hVcard, hScard]
  have hC_ne : ((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hτ_ne : (hookingOrder V(G₀).ncard k n : ℝ) ≠ 0 :=
    hookingOrder_cast_ne_zero ((Set.ncard_pos hV₀).mpr ⟨h, hh⟩) k n
  field_simp [hC_ne, hτ_ne]; ring

/-- Expected degree-`d` count at step `0` equals the seed degree-`d` count `degCount G₀ d`. -/
theorem integral_degCount_hookingMeasure_zero (hV₀ : V(G₀).Finite) (d : ℕ) :
    ∫ s, (degCount (stateGraph s) d : ℝ) ∂(hookingMeasure G₀ h k 0) = (degCount G₀ d : ℝ) := by
  have : Finite V(G₀) := hV₀
  rw [integral_hookingMeasure_zero]
  let s0 : HookingState G₀ h k 0 := PUnit.unit
  change (degCount (stateGraph s0) d : ℝ) = _
  simp

/-- Unconditional one-step expected degree-`d` vertex count recurrence under `hookingMeasure`. -/
theorem integral_degCount_hookingMeasure_succ (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite)
    (hh : h ∈ V(G₀)) (hh_deg : 1 ≤ G₀.degree h)
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m)
    {d : ℕ} (hd : ∀ u ∈ V(G₀), d ≤ G₀.degree u) (n : ℕ) :
    ∫ s', (degCount (stateGraph s') d : ℝ) ∂(hookingMeasure G₀ h k (n + 1)) =
      (1 - (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
          ∫ s, (degCount (stateGraph s) d : ℝ) ∂(hookingMeasure G₀ h k n) +
        ((degCount G₀ d : ℝ) - (hookHasDeg G₀ h d : ℝ)) * (k n : ℝ) := by
  have : Finite V(G₀) := hV₀
  have : IsProbabilityMeasure (hookingMeasure G₀ h k n) :=
    isProbabilityMeasure_hookingMeasure hV₀ hh horder n
  rw [integral_hookingMeasure_succ hh n, ← integral_const_mul]
  have hcond := fun s : HookingState G₀ h k n ↦
    conditional_degCount_stateGraph_succ hE₀ hh hh_deg hd (horder n) s
  have hcongr : ∀ s : HookingState G₀ h k n,
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (∑ L : LatchSample s,
            (degCount (@stateGraph α₀ β₀ G₀ h k (n + 1) ⟨s, L⟩) d : ℝ)) =
        (1 - (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
            (degCount (stateGraph s) d : ℝ) +
          ((degCount G₀ d : ℝ) - (hookHasDeg G₀ h d : ℝ)) * (k n : ℝ) := hcond
  simp_rw [hcongr]
  rw [integral_add (integrable_hookingMeasure _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Specialization of `integral_degCount_hookingMeasure_succ` to `d* = minDeg G₀`. -/
theorem integral_degCount_minDeg_hookingMeasure_succ (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite)
    (hh : h ∈ V(G₀)) (hh_deg : 1 ≤ G₀.degree h)
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ s', (degCount (stateGraph s') (minDeg G₀) : ℝ) ∂(hookingMeasure G₀ h k (n + 1)) =
      (1 - (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
          ∫ s, (degCount (stateGraph s) (minDeg G₀) : ℝ) ∂(hookingMeasure G₀ h k n) +
        ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) * (k n : ℝ) := by
  rw [hookHasMinDeg_def]
  exact integral_degCount_hookingMeasure_succ hV₀ hE₀ hh hh_deg horder
    (fun _ hu ↦ minDeg_le_of_mem hu) n

end DegreeTransition

/-! ### One-step expected total path length -/

section TotalPathLengthTransition

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

/-- Every realized trajectory multigraph `stateGraph s` is connected when `G₀` is connected and
`h ∈ V(G₀)`. -/
theorem connected_toSimpleGraph_stateGraph
    (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀)) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n), (stateGraph s).toSimpleGraph.Connected
  | 0, s => by
    rw [stateGraph_zero, hookingGraph_zero, toSimpleGraph_uliftEdgeGraph]
    exact hG₀
  | _ + 1, s' =>
    let s : HookingState G₀ h k _ := s'.1
    connected_toSimpleGraph_hookStep (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh

/-- The embedded seed hook `embedSeedVert n h` belongs to `V(stateGraph s)` along every trajectory
`s`. -/
theorem embedSeedVert_mem_vertexSet_stateGraph (hh : h ∈ V(G₀)) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n), embedSeedVert n h ∈ V(stateGraph s)
  | 0, _ => by simpa [stateGraph_zero] using hh
  | _ + 1, s' =>
    let s : HookingState G₀ h k _ := s'.1
    mem_vertexSet_hookStep_inl.mpr (embedSeedVert_mem_vertexSet_stateGraph hh s)

/-- Expected total path length at step `0` equals the seed total path length `T₀`. -/
theorem integral_totalPathLength_hookingMeasure_zero (hV₀ : V(G₀).Finite) :
    ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
        (embedSeedVert 0 h) : ℝ) ∂(hookingMeasure G₀ h k 0) =
      (totalPathLength G₀ hV₀ h : ℝ) := by
  have : Finite V(G₀) := hV₀
  rw [integral_hookingMeasure_zero]
  exact_mod_cast totalPathLength_uliftEdgeGraph G₀ hV₀ h

/-- Expected sum of distances from the reference vertex `embedSeedVert n h` to the `k n` sampled
latches equals `(k n / τ_n)` times the expected total path length at step `n`. -/
theorem integral_sum_latch_nodeDepth_hookingMeasure (hV₀ : V(G₀).Finite) {n : ℕ}
    (hh : h ∈ V(G₀)) (hk : k n ≤ hookingOrder V(G₀).ncard k n) :
    ∫ s' : HookingState G₀ h k (n + 1),
        (∑ ℓ ∈ s'.2.1, (nodeDepth (stateGraph s'.1) (embedSeedVert n h) ℓ : ℝ))
          ∂(hookingMeasure G₀ h k (n + 1)) =
      ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
        ∫ s, (totalPathLength (stateGraph s)
            (finite_vertexSet_stateGraph hV₀ s) (embedSeedVert n h) : ℝ)
          ∂(hookingMeasure G₀ h k n) := by
  have : Finite V(G₀) := hV₀
  rw [integral_hookingMeasure_succ hh n, ← integral_const_mul]
  have hcond : ∀ s : HookingState G₀ h k n,
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (∑ L : LatchSample s, ∑ ℓ ∈ L.1,
            (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ)) =
        ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
          (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
            (embedSeedVert n h) : ℝ) := fun s ↦ by
    let hVs := finite_vertexSet_stateGraph hV₀ s
    have hVcard : hVs.toFinset.card = hookingOrder V(G₀).ncard k n := by
      rw [← Set.ncard_eq_toFinset_card _ hVs, ncard_vertexSet_stateGraph hV₀ hh s]
    have h1 := sum_latchSample_eq_sum_powersetCard hV₀ s
      (fun M ↦ ∑ ℓ ∈ M, (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ))
    rw [h1, ← hVcard, sum_powersetCard_sum (hVcard ▸ hk)
        (fun ℓ ↦ (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ)),
      totalPathLength_def, Nat.cast_sum]
  simp_rw [hcond]
  exact integral_const_mul _ _

/-- One-step expected total path length recurrence under `hookingMeasure`. -/
theorem integral_totalPathLength_hookingMeasure_succ
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ s', (totalPathLength (stateGraph s') (finite_vertexSet_stateGraph hV₀ s')
          (embedSeedVert (n + 1) h) : ℝ) ∂(hookingMeasure G₀ h k (n + 1)) =
      (1 + ((V(G₀).ncard : ℝ) - 1) * (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
          ∫ s, (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
              (embedSeedVert n h) : ℝ) ∂(hookingMeasure G₀ h k n) +
        (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ) := by
  have : Finite V(G₀) := hV₀
  have : IsProbabilityMeasure (hookingMeasure G₀ h k n) :=
    isProbabilityMeasure_hookingMeasure hV₀ hh horder n
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  rw [integral_hookingMeasure_succ hh n, ← integral_const_mul]
  have hcond : ∀ s : HookingState G₀ h k n,
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (∑ L : LatchSample s,
            (totalPathLength (stateGraph (HookingState.step s L))
              (finite_vertexSet_stateGraph hV₀ (HookingState.step s L))
              (embedSeedVert (n + 1) h) : ℝ)) =
        (1 + ((V(G₀).ncard : ℝ) - 1) * (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
            (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
              (embedSeedVert n h) : ℝ) +
          (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ) := fun s ↦ by
    let hVs := finite_vertexSet_stateGraph hV₀ s
    have hVcard : hVs.toFinset.card = hookingOrder V(G₀).ncard k n := by
      rw [← Set.ncard_eq_toFinset_card _ hVs, ncard_vertexSet_stateGraph hV₀ hh s]
    have hstep : ∀ L : LatchSample s,
        (totalPathLength (stateGraph (HookingState.step s L))
            (finite_vertexSet_stateGraph hV₀ (HookingState.step s L))
            (embedSeedVert (n + 1) h) : ℝ) =
          ((totalPathLength (stateGraph s) hVs (embedSeedVert n h) : ℝ) +
              (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ)) +
            ((V(G₀).ncard : ℝ) - 1) *
              ∑ ℓ ∈ L.1, (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ) := fun L ↦ by
      have htpl := totalPathLength_hookStep hVs hV₀
        (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1
        (embedSeedVert_mem_vertexSet_stateGraph hh s)
      have hfin_eq : (hVs.subset L.2.1).toFinset = L.1 := by ext; simp
      change ((totalPathLength (hookStep (stateGraph s) G₀ h (L.1 : Set _))
        (finite_vertexSet_hookStep hVs hV₀) (Sum.inl (embedSeedVert n h)) : ℕ) : ℝ) = _
      rw [htpl, hfin_eq, Set.ncard_coe_finset, L.2.2]
      push_cast [Nat.cast_sub hτ₀]; ring
    simp_rw [hstep]
    have h1 := sum_latchSample_eq_sum_powersetCard hV₀ s
      (fun M ↦ ((totalPathLength (stateGraph s) hVs (embedSeedVert n h) : ℝ) +
          (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ)) +
        ((V(G₀).ncard : ℝ) - 1) * ∑ ℓ ∈ M, (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ))
    rw [h1, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul, ← Finset.mul_sum, mul_add]
    have hsum := sum_powersetCard_sum (V := hVs.toFinset) (r := k n) (hVcard ▸ horder n)
      (fun ℓ ↦ (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ))
    rw [hVcard, ← Nat.cast_sum hVs.toFinset, ← totalPathLength_def] at hsum
    rw [hVcard]
    have hC_ne : ((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (horder n)).ne'
    have hconst : (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
        (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ) *
          ((totalPathLength (stateGraph s) hVs (embedSeedVert n h) : ℝ) +
            (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ))) =
        (totalPathLength (stateGraph s) hVs (embedSeedVert n h) : ℝ) +
          (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ) := by field_simp [hC_ne]
    have hlin : (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (((V(G₀).ncard : ℝ) - 1) *
            ∑ x ∈ hVs.toFinset.powersetCard (k n),
              ∑ ℓ ∈ x, (nodeDepth (stateGraph s) (embedSeedVert n h) ℓ : ℝ)) =
        ((V(G₀).ncard : ℝ) - 1) *
          (((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
            (totalPathLength (stateGraph s) hVs (embedSeedVert n h) : ℝ)) := by
      rw [← mul_left_comm, hsum]
    rw [hconst, hlin]; ring
  have hcongr : ∀ s : HookingState G₀ h k n,
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (∑ L : LatchSample s,
            (totalPathLength (@stateGraph α₀ β₀ G₀ h k (n + 1) ⟨s, L⟩)
              (@finite_vertexSet_stateGraph α₀ β₀ G₀ h k hV₀ (n + 1) ⟨s, L⟩)
              (embedSeedVert (n + 1) h) : ℝ)) =
        (1 + ((V(G₀).ncard : ℝ) - 1) * (k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
            (totalPathLength (stateGraph s) (finite_vertexSet_stateGraph hV₀ s)
              (embedSeedVert n h) : ℝ) +
          (totalPathLength G₀ hV₀ h : ℝ) * (k n : ℝ) := hcond
  simp_rw [hcongr]
  rw [integral_add (integrable_hookingMeasure _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

end TotalPathLengthTransition

/-! ### Birth-cohort node tracking and single-node degree recurrence -/

/-- Canonical enumeration of the `c`-th latch in `L : Finset α` via `Finset.equivFin`. -/
noncomputable def latchAt {α : Type*} (L : Finset α) (c : Fin L.card) : α :=
  (L.equivFin.symm c).1

/-- Unfolded definition of `latchAt`. -/
theorem latchAt_def {α : Type*} (L : Finset α) (c : Fin L.card) :
    latchAt L c = (L.equivFin.symm c).1 := by rfl

@[simp]
theorem latchAt_mem {α : Type*} (L : Finset α) (c : Fin L.card) : latchAt L c ∈ L :=
  (L.equivFin.symm c).2

/-- Deterministic specification of a node born at step `j`: either an initial seed vertex
`u ∈ V(G₀)` at `j = 0`, or a non-hook vertex `u ∈ V(G₀) \ {h}` in copy `c : Fin (k m)` at
step `j = m + 1`. -/
inductive CohortNode {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (k : ℕ → ℕ) : ℕ → Type u
  /-- Initial seed vertex `u ∈ V(G₀)` present at step `0`. -/
  | seed (u : α₀) (hu : u ∈ V(G₀)) : CohortNode G₀ h k 0
  /-- Non-hook vertex `u ∈ V(G₀) \ {h}` in copy `c : Fin (k m)` attached at step `m + 1`. -/
  | copy {m : ℕ} (c : Fin (k m)) (u : α₀) (hu : u ∈ V(G₀)) (hne : u ≠ h) :
      CohortNode G₀ h k (m + 1)

/-- Underlying seed vertex of a birth-cohort node `w`, determining its initial seed degree `δ`. -/
def CohortNode.seedVert {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {j : ℕ} : CohortNode G₀ h k j → α₀
  | .seed u _ => u
  | .copy _ u _ _ => u

@[simp]
theorem CohortNode.seedVert_seed {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} (u : α₀) (hu : u ∈ V(G₀)) :
    (CohortNode.seed (G₀ := G₀) (h := h) (k := k) u hu).seedVert = u := by rfl

@[simp]
theorem CohortNode.seedVert_copy {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {m : ℕ}
    (c : Fin (k m)) (u : α₀) (hu : u ∈ V(G₀)) (hne : u ≠ h) :
    (CohortNode.copy (G₀ := G₀) (h := h) (k := k) c u hu hne).seedVert = u := by rfl

section CohortTracking

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ}

/-- Prefix projection restricting a step-`n` trajectory `s` to step `j ≤ n`. -/
noncomputable def statePrefix {j : ℕ} :
    ∀ {n : ℕ}, HookingState G₀ h k n → j ≤ n → HookingState G₀ h k j
  | 0, s, hj => Nat.eq_zero_of_le_zero hj ▸ s
  | n + 1, s', _ =>
      if hjn : j ≤ n then
        let prev : HookingState G₀ h k n := s'.1
        statePrefix prev hjn
      else (by omega : n + 1 = j) ▸ s'

/-- Embedding of `HookingVert α₀ j` into `HookingVert α₀ n` (`j ≤ n`) by repeated `Sum.inl`. -/
def embedHookingVert {j : ℕ} : ∀ {n : ℕ}, j ≤ n → HookingVert α₀ j → HookingVert α₀ n
  | 0, hj, v => Nat.eq_zero_of_le_zero hj ▸ v
  | n + 1, _, v =>
      if hjn : j ≤ n then Sum.inl (embedHookingVert hjn v) else (by omega : n + 1 = j) ▸ v

/-- Realization of a birth-cohort node `w : CohortNode G₀ h k j` at its birth step `j`. -/
noncomputable def birthVert :
    ∀ {j : ℕ}, HookingState G₀ h k j → CohortNode G₀ h k j → HookingVert α₀ j
  | 0, _, .seed u _ => u
  | _ + 1, s, .copy c u _ _ => Sum.inr (latchAt s.2.1 (c.cast s.2.property.2.symm), u)

/-- Vertex in `HookingVert α₀ n` tracking a birth-cohort node `w : CohortNode G₀ h k j` along
trajectory `s : HookingState G₀ h k n` (`j ≤ n`). -/
noncomputable def cohortVert {j n : ℕ}
    (s : HookingState G₀ h k n) (hj : j ≤ n) (w : CohortNode G₀ h k j) : HookingVert α₀ n :=
  embedHookingVert hj (birthVert (statePrefix s hj) w)

/-- Unfolded definition of `cohortVert`. -/
theorem cohortVert_def {j n : ℕ}
    (s : HookingState G₀ h k n) (hj : j ≤ n) (w : CohortNode G₀ h k j) :
    cohortVert s hj w = embedHookingVert hj (birthVert (statePrefix s hj) w) := by rfl

@[simp]
theorem cohortVert_self {j : ℕ} (s : HookingState G₀ h k j) (w : CohortNode G₀ h k j) :
    cohortVert s le_rfl w = birthVert s w := by
  cases j with
  | zero => rfl
  | succ m => simp [cohortVert, statePrefix, embedHookingVert, Nat.not_succ_le_self m]

@[simp]
theorem cohortVert_step {j n : ℕ} (s : HookingState G₀ h k n) (L : LatchSample s)
    (hj : j ≤ n) (w : CohortNode G₀ h k j) :
    cohortVert (HookingState.step s L) (Nat.le_succ_of_le hj) w =
      Sum.inl (cohortVert s hj w) := by
  simp [cohortVert, statePrefix, embedHookingVert, HookingState.step, hj]

/-- Every tracked birth-cohort vertex `cohortVert s hj w` belongs to `V(stateGraph s)`. -/
theorem cohortVert_mem_vertexSet {j : ℕ} (w : CohortNode G₀ h k j) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n) (hj : j ≤ n), cohortVert s hj w ∈ V(stateGraph s)
  | 0, s, hj => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    cases w with | seed u hu => simpa [cohortVert_self, stateGraph_zero, birthVert] using hu
  | n + 1, s', hj' => by
    let s : HookingState G₀ h k n := s'.1
    let L : LatchSample s := s'.2
    change cohortVert (HookingState.step s L) hj' w ∈ V(stateGraph (HookingState.step s L))
    by_cases hjn : j ≤ n
    · have hrec : cohortVert (HookingState.step s L) hj' w = Sum.inl (cohortVert s hjn w) := by
        simp [cohortVert, statePrefix, embedHookingVert, HookingState.step, hjn]
      rw [hrec, stateGraph_step]
      exact mem_vertexSet_hookStep_inl.mpr (cohortVert_mem_vertexSet w s hjn)
    · obtain rfl : j = n + 1 := by omega
      rw [show cohortVert (HookingState.step s L) hj' w =
          birthVert (HookingState.step s L) w from cohortVert_self _ w, stateGraph_step]
      cases w with | copy c u hu hne =>
        have hmemL : latchAt L.1 (c.cast L.property.2.symm) ∈ (L.1 : Set (HookingVert α₀ n)) :=
          Finset.mem_coe.mpr (latchAt_mem _ _)
        exact mem_vertexSet_hookStep_inr.mpr ⟨⟨hmemL, L.2.1 hmemL⟩, hu, hne⟩

/-- At birth step `j`, `cohortVert s le_rfl w` deterministically has degree `G₀.degree w.seedVert`.
-/
theorem degree_stateGraph_cohortVert_self {j : ℕ}
    (s : HookingState G₀ h k j) (w : CohortNode G₀ h k j) :
    (stateGraph s).degree (cohortVert s le_rfl w) = G₀.degree w.seedVert := by
  cases w with
  | seed u _ => simp [birthVert, stateGraph_zero]
  | @copy m c u _ hne =>
    let s₀ : HookingState G₀ h k m := s.1
    let L : LatchSample s₀ := s.2
    change (stateGraph (HookingState.step s₀ L)).degree
        (cohortVert (HookingState.step s₀ L) le_rfl _) = _
    have hmemL : latchAt L.1 (c.cast L.property.2.symm) ∈ (L.1 : Set _) :=
      Finset.mem_coe.mpr (latchAt_mem _ _)
    rw [cohortVert_self, stateGraph_step, CohortNode.seedVert_copy]
    exact degree_hookStep_inr ⟨hmemL, L.2.1 hmemL⟩ hne

/-- Expected degree of a birth-cohort node at its birth step `j` equals its seed degree. -/
theorem integral_cohortVert_deg_self {j : ℕ} (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (w : CohortNode G₀ h k j) :
    ∫ s, ((stateGraph s).degree (cohortVert s le_rfl w) : ℝ) ∂(hookingMeasure G₀ h k j) =
      (G₀.degree w.seedVert : ℝ) := by
  have : IsProbabilityMeasure (hookingMeasure G₀ h k j) :=
    isProbabilityMeasure_hookingMeasure hV₀ hh horder j
  simp_rw [degree_stateGraph_cohortVert_self]
  rw [integral_const, probReal_univ, one_smul]

/-- One-step expected degree recurrence for a tracked birth-cohort node:
for `j ≤ n`, `𝔼[X_{j:n+1}] = 𝔼[X_{j:n}] + h* (k_n / τ_n)`. -/
theorem integral_cohortVert_deg_succ {j n : ℕ}
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m)
    (hj : j ≤ n) (w : CohortNode G₀ h k j) :
    ∫ s', ((stateGraph s').degree (cohortVert s' (Nat.le_succ_of_le hj) w) : ℝ)
        ∂(hookingMeasure G₀ h k (n + 1)) =
      (∫ s, ((stateGraph s).degree (cohortVert s hj w) : ℝ)
          ∂(hookingMeasure G₀ h k n)) +
        (G₀.degree h : ℝ) * ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) := by
  classical
  have : Finite V(G₀) := hV₀
  have : IsProbabilityMeasure (hookingMeasure G₀ h k n) :=
    isProbabilityMeasure_hookingMeasure hV₀ hh horder n
  rw [integral_hookingMeasure_succ hh n, ← integral_const_mul]
  have hcond : ∀ s : HookingState G₀ h k n,
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (∑ L : LatchSample s,
            ((stateGraph (HookingState.step s L)).degree
              (cohortVert (HookingState.step s L) (Nat.le_succ_of_le hj) w) : ℝ)) =
        ((stateGraph s).degree (cohortVert s hj w) : ℝ) +
          (G₀.degree h : ℝ) *
            ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) := fun s ↦ by
    let hVs := finite_vertexSet_stateGraph hV₀ s
    let hEs := finite_edgeSet_stateGraph hV₀ hE₀ s
    let v := cohortVert s hj w
    have hv : v ∈ V(stateGraph s) := cohortVert_mem_vertexSet w s hj
    have hvFin : v ∈ hVs.toFinset := hVs.mem_toFinset.mpr hv
    have hVcard : hVs.toFinset.card = hookingOrder V(G₀).ncard k n := by
      rw [← Set.ncard_eq_toFinset_card _ hVs, ncard_vertexSet_stateGraph hV₀ hh s]
    have hstep : ∀ L : LatchSample s,
        ((stateGraph (HookingState.step s L)).degree
            (cohortVert (HookingState.step s L) (Nat.le_succ_of_le hj) w) : ℝ) =
          ((stateGraph s).degree v : ℝ) +
            if v ∈ L.1 then (G₀.degree h : ℝ) else 0 := fun L ↦ by
      rw [cohortVert_step s L hj w, stateGraph_step, degree_hookStep_inl hEs hE₀ v]
      have hmem_iff : v ∈ (L.1 : Set (HookingVert α₀ n)) ∩ V(stateGraph s) ↔ v ∈ L.1 :=
        ⟨fun hm ↦ Finset.mem_coe.mp hm.1, fun hm ↦ ⟨Finset.mem_coe.mpr hm, hv⟩⟩
      push_cast; congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hmem_iff.mp h1) h2
      · exact absurd (hmem_iff.mpr h2) h1
      · rfl
    simp_rw [hstep]
    have h1 := sum_latchSample_eq_sum_powersetCard hV₀ s
      (fun M ↦ ((stateGraph s).degree v : ℝ) +
        if v ∈ M then (G₀.degree h : ℝ) else 0)
    rw [h1, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul, mul_add]
    have hC_ne : ((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (horder n)).ne'
    have hconst : (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
        ((hVs.toFinset.card.choose (k n) : ℝ) * ((stateGraph s).degree v : ℝ)) =
        ((stateGraph s).degree v : ℝ) := by rw [hVcard]; field_simp [hC_ne]
    have hind : (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
        (∑ x ∈ hVs.toFinset.powersetCard (k n), if v ∈ x then (G₀.degree h : ℝ) else 0) =
        (G₀.degree h : ℝ) * ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hVcard, ← mul_assoc,
        sum_powersetCard_indicator_mem hvFin (hVcard ▸ horder n), mul_comm]
    rw [hconst, hind]
  have hcongr : ∀ s : HookingState G₀ h k n,
      (((hookingOrder V(G₀).ncard k n).choose (k n) : ℝ))⁻¹ *
          (∑ L : LatchSample s,
            ((@stateGraph α₀ β₀ G₀ h k (n + 1) ⟨s, L⟩).degree
              (@cohortVert α₀ β₀ G₀ h k j (n + 1) ⟨s, L⟩ (Nat.le_succ_of_le hj) w) : ℝ)) =
        ((stateGraph s).degree (cohortVert s hj w) : ℝ) +
          (G₀.degree h : ℝ) *
            ((k n : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) := hcond
  simp_rw [hcongr]
  rw [integral_add (integrable_hookingMeasure _) (integrable_const _),
    integral_const, probReal_univ, one_smul]

end CohortTracking

/-! ### Canonical 2-vertex complete seed multigraph $K_2$ -/

/-- The 2-vertex, 1-edge complete graph $K_2$ on `Fin 2` with edge `()`. -/
def k2Seed : Graph (Fin 2) Unit where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by grind⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by grind
  edge_mem_iff_exists_isLink _ := by simp [exists_or]
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `k2Seed` is `Set.univ`. -/
@[simp]
theorem vertexSet_k2Seed : V(k2Seed) = Set.univ := by rfl

/-- The edge set of `k2Seed` is `Set.univ`. -/
@[simp]
theorem edgeSet_k2Seed : E(k2Seed) = Set.univ := by rfl

/-- The vertex count of `k2Seed` is `2`. -/
theorem k2Seed_ncard_vertexSet : V(k2Seed).ncard = 2 := by simp

/-- The edge count of `k2Seed` is `1`. -/
theorem k2Seed_ncard_edgeSet : E(k2Seed).ncard = 1 := by simp

/-- Vertices `0` and `1` are adjacent in the underlying simple graph of `k2Seed`. -/
theorem k2Seed_adj_zero_one :
    k2Seed.toSimpleGraph.Adj ⟨0, by simp⟩ ⟨1, by simp⟩ :=
  ⟨by decide, (), by dsimp [k2Seed]; exact Or.inl ⟨rfl, rfl⟩⟩

/-- The underlying simple graph of `k2Seed` is connected. -/
theorem k2Seed_connected : k2Seed.toSimpleGraph.Connected where
  preconnected := fun ⟨u, _⟩ ⟨v, _⟩ ↦ by
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact k2Seed_adj_zero_one.reachable
    · exact k2Seed_adj_zero_one.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  nonempty := ⟨⟨0, by simp⟩⟩

/-- Every vertex of `k2Seed` has multigraph degree `1`. -/
@[simp]
theorem k2Seed_degree (v : Fin 2) : k2Seed.degree v = 1 := by
  have hinc : k2Seed.incidenceSet v = (Set.univ : Set Unit) := by
    ext e; cases e; fin_cases v <;> simp [Graph.Inc, k2Seed]
  have hloop : k2Seed.loopSet v = (∅ : Set Unit) := by
    ext e; cases e; fin_cases v <;> simp [← Graph.isLink_self_iff, k2Seed]
  rw [k2Seed.degree_eq_ncard_add_ncard (Set.toFinite _), hinc, hloop]
  simp

/-- The minimum degree of `k2Seed` is `1`. -/
@[simp]
theorem k2Seed_minDeg : minDeg k2Seed = 1 := by
  apply le_antisymm
  · simpa using minDeg_le_of_mem (G := k2Seed) (by simp : (0 : Fin 2) ∈ V(k2Seed))
  · rw [minDeg_def]
    refine le_csInf ⟨1, ⟨0, by simp, k2Seed_degree 0⟩⟩ ?_
    rintro _ ⟨v, _, rfl⟩
    simp

/-- Both vertices of `k2Seed` attain the minimum degree `1`. -/
theorem k2Seed_degCount_minDeg : degCount k2Seed (minDeg k2Seed) = 2 := by
  have hset : degVerts k2Seed 1 = (Set.univ : Set (Fin 2)) := by ext v; simp
  simp [degCount_def, hset]

/-- Any chosen hook vertex of `k2Seed` attains the minimum degree, so `hookHasMinDeg = 1`. -/
@[simp]
theorem k2Seed_hookHasMinDeg (h : Fin 2) : hookHasMinDeg k2Seed h = 1 := by
  simp [hookHasMinDeg_def]

/-- The shortest-path distance from `0` to `1` in `k2Seed` is `1`. -/
@[simp]
theorem k2Seed_nodeDepth_zero_one : nodeDepth k2Seed 0 1 = 1 := by
  rw [nodeDepth_of_mem (by simp) (by simp)]
  exact SimpleGraph.dist_eq_one_iff_adj.mpr k2Seed_adj_zero_one

/-- The total path length of `k2Seed` rooted at `0` is `1`. -/
@[simp]
theorem k2Seed_totalPathLength_zero (hV : V(k2Seed).Finite) :
    totalPathLength k2Seed hV 0 = 1 := by
  have hfin : hV.toFinset = (Finset.univ : Finset (Fin 2)) := by ext; simp
  rw [totalPathLength_def, hfin, Fin.sum_univ_two, nodeDepth_self, k2Seed_nodeDepth_zero_one,
    zero_add]

/-- The average depth of `k2Seed` rooted at `0` is `1 / 2`. -/
@[simp]
theorem k2Seed_avgDepth_zero (hV : V(k2Seed).Finite) :
    avgDepth k2Seed hV 0 = 1 / 2 := by
  rw [avgDepth_def, k2Seed_totalPathLength_zero, k2Seed_ncard_vertexSet]
  norm_num

end Papers.arxiv_2205_01148
