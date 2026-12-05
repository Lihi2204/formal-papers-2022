module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Papers.arxiv_2211_01828.Exploration
public import TauCeti.Probability.Renewal.Count

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Root Connectedness Criteria and Poisson-Process Representation (`eq:lukapoisson`)

This module formalizes the root-connectedness criteria and the simultaneous Poisson-process
representation of the Lukasiewicz exploration walk from Section 1 of Nicolas Curien's
*Erdős–Rényi Poissonized* (`arXiv:2211.01828`, lines 213–226):

1. **Root connectedness criteria**: `corePlusRootGraph_connectedComponent_root`,
   `corePlusRootGraph_connected_iff_explorationState_eq_zero`,
   `corePlusRootGraph_connected_imp_forall_step_eq_neg_one`, `corePlusRootGraph_connected_iff`,
   `corePlusRootGraph_connected_iff_shift`, `ae_corePlusRootGraph_connected_iff`, and
   `ae_corePlusRootGraph_connected_iff_shift`.
2. **Simultaneous Poisson-process representation (`eq:lukapoisson`)**: equality in distribution of
   the entire walk `(S_k)_{k ≥ 0}` with `(𝒩 (α (1 - (1 - p)^k)) - k)_{k ≥ 0}` for any standard
   unit-rate Poisson counting process `𝒩`, together with the unconditional instantiation by
   `TauCeti.Probability.renewalCountNat` under standard Lean axioms.

## Source correspondence

`PoissonER.tex` (lines 213–226):
- Root component and connectedness via Lukasiewicz exploration:
  `corePlusRootGraph_connectedComponent_root`,
  `corePlusRootGraph_connected_iff_explorationState_eq_zero`, `corePlusRootGraph_connected_iff`,
  `ae_corePlusRootGraph_connected_iff`.
- Equation `\label{eq:lukapoisson}`: `lukaRate`, `hasLaw_explorationPrefixAndState`,
  `hasLaw_stepDiscovery_prefix`, `hasLaw_explorationState_fst`, `iIndepFun_stepDiscovery`,
  `hasIndepIncrements_lukasiewiczWalk`, `identDistrib_lukasiewiczWalk_of_poissonProcess_ae`,
  `identDistrib_lukasiewiczWalk_of_poissonProcess`,
  `identDistrib_lukasiewiczWalk_renewalCountNat`.

## Formalization notes

None for Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2211_01828

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Filter
open scoped ENNReal NNReal Finset

/-! ### 1. Root Connectedness Criteria -/

private lemma corePlusRootGraph_reachable_of_mem_visited (g : PoissonERGraph) :
    let τ := firstHitBelow (lukasiewiczWalk g) 0 (-1)
    ∀ k ≤ τ, ∀ u ∈ traceVisitedCore k g,
      (corePlusRootGraph g).Reachable (Sum.inl ()) (Sum.inr u) := by
  intro τ k hk u hu
  have hex0 : ∃ i ≥ 0, lukasiewiczWalk g i = -1 := exists_lukasiewiczWalk_eq g (by norm_num)
  have hI0 : ∀ j < 0, lukasiewiczWalk g 0 < lukasiewiczWalk g j := fun _ hj ↦ by omega
  induction k generalizing u with
  | zero => simp at hu
  | succ k ih =>
    rw [traceVisitedCore_succ] at hu
    rcases Finset.mem_union.mp hu with huk | hnew
    · exact ih (Nat.le_of_succ_le hk) u huk
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hnew
      cases k with
      | zero =>
        refine SimpleGraph.Adj.reachable ?_
        rw [corePlusRootGraph_adj]
        exact mem_stackCoreNeighbors.mp hj
      | succ k =>
        have hk_lt : k + 1 < τ := hk
        have hSk_gt : (-1 : ℤ) < lukasiewiczWalk g (k + 1) :=
          firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex0
            (by norm_num) (Nat.zero_le _) hk_lt
        have hq := (stackCounts_on_excursion g hI0 (k + 1) (by omega) hk_lt.le).2
        have hq_pos : 0 < (stackCounts (k + 1) g).2 := by rw [lukasiewiczWalk_zero] at hq; omega
        obtain ⟨c, hcV, hce⟩ := (traceEmb_stack_dichotomy (k + 1) g 0).1 hq_pos
        have hreach_c := ih hk_lt.le c hcV
        have hadj : (corePlusRootGraph g).Adj (Sum.inr c) (Sum.inr (traceCoreEmb (k + 1) g j)) := by
          rw [corePlusRootGraph_adj]
          simp only [Sum.elim_inr]
          rw [← traceEmb_inr, ← hce, ← traceEmb_adj_iff g (k + 1) (fun h ↦ by cases h.2)]
          exact mem_stackCoreNeighbors.mp hj
        exact hreach_c.trans (SimpleGraph.Adj.reachable hadj)

/-- The connected component of the root `Sum.inl ()` in `corePlusRootGraph g` consists precisely
of the root together with `traceVisitedCore (firstHitBelow (lukasiewiczWalk g) 0 (-1)) g`. -/
theorem corePlusRootGraph_connectedComponent_root (g : PoissonERGraph) :
    let τ := firstHitBelow (lukasiewiczWalk g) 0 (-1)
    ((corePlusRootGraph g).connectedComponentMk (Sum.inl ())).supp =
      insert (Sum.inl ()) (Sum.inr '' (traceVisitedCore τ g : Set (Fin g.1))) := by
  intro τ
  have hex0 : ∃ i ≥ 0, lukasiewiczWalk g i = -1 := exists_lukasiewiczWalk_eq g (by norm_num)
  have hτ_pos : 1 ≤ τ := by
    by_contra! h0
    have hτ0 : τ = 0 := by omega
    have := firstHitBelow_eq hex0
    change lukasiewiczWalk g τ = -1 at this
    rw [hτ0, lukasiewiczWalk_zero] at this
    omega
  have hτ_min : ∀ j < τ, lukasiewiczWalk g τ < lukasiewiczWalk g j :=
    (excursion_end_props g (fun (j : ℕ) (hj : j < 0) ↦ by omega)).2.2
  ext v
  rw [ConnectedComponent.mem_supp_iff]
  constructor
  · intro hv
    have hreach : (corePlusRootGraph g).Reachable (Sum.inl ()) v :=
      ConnectedComponent.exact hv.symm
    let S : Set (Unit ⊕ Fin g.1) :=
      insert (Sum.inl ()) (Sum.inr '' (traceVisitedCore τ g : Set (Fin g.1)))
    have hstep : ∀ {a b}, (corePlusRootGraph g).Adj a b → a ∈ S → b ∈ S := by
      intro a b hadj ha
      rcases ha with rfl | ⟨u, hu, rfl⟩
      · cases b with
        | inl _ => simp at hadj
        | inr j =>
          right
          refine ⟨j, traceVisitedCore_mono hτ_pos g ?_, rfl⟩
          rw [traceVisitedCore_succ, traceVisitedCore_zero, Finset.empty_union]
          refine Finset.mem_map.mpr ⟨j, ?_, rfl⟩
          exact mem_stackCoreNeighbors.mpr (by simpa [corePlusRootGraph_adj] using hadj)
      · cases b with
        | inl _ => exact Or.inl rfl
        | inr j =>
          right
          refine ⟨j, ?_, rfl⟩
          by_contra hj
          exact no_coreGraph_adj_across_traceVisitedCore hτ_min hu hj hadj
    have hwalk : ∀ {a b}, (corePlusRootGraph g).Walk a b → a ∈ S → b ∈ S := by
      intro a b w
      induction w with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hstep hadj ha)
    obtain ⟨w⟩ := hreach
    exact hwalk w (Or.inl rfl)
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · rfl
    · exact (ConnectedComponent.eq.mpr
        (corePlusRootGraph_reachable_of_mem_visited g τ le_rfl u hu)).symm

/-- `corePlusRootGraph g` is connected iff the entire core has been visited by time
`τ = firstHitBelow (lukasiewiczWalk g) 0 (-1)`, i.e. `(explorationState τ g).1 = 0`. -/
theorem corePlusRootGraph_connected_iff_explorationState_eq_zero (g : PoissonERGraph) :
    (corePlusRootGraph g).Connected ↔
      (explorationState (firstHitBelow (lukasiewiczWalk g) 0 (-1)) g).1 = 0 := by
  let τ := firstHitBelow (lukasiewiczWalk g) 0 (-1)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hcomp := corePlusRootGraph_connectedComponent_root g
  constructor
  · rintro ⟨v₀, hv₀⟩
    have hroot : ∀ w, (corePlusRootGraph g).Reachable (Sum.inl ()) w :=
      fun w ↦ (hv₀ (Sum.inl ())).symm.trans (hv₀ w)
    have huniv : traceVisitedCore τ g = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      have hmem : Sum.inr j ∈ ((corePlusRootGraph g).connectedComponentMk (Sum.inl ())).supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.mpr (hroot (Sum.inr j))).symm
      rw [hcomp] at hmem
      rcases hmem with h1 | ⟨u, hu, heq⟩
      · cases h1
      · exact Sum.inr.inj heq ▸ hu
    have hcard := card_traceVisitedCore_add τ g
    dsimp only [τ] at hcard
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · intro h0
    refine ⟨Sum.inl (), fun w ↦ ?_⟩
    have huniv : traceVisitedCore τ g = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hcard := card_traceVisitedCore_add τ g
      rw [h0, add_zero] at hcard
      simpa using hcard
    have hmem : w ∈ insert (Sum.inl ()) (Sum.inr '' (traceVisitedCore τ g : Set (Fin g.1))) := by
      cases w with
      | inl _ => exact Or.inl rfl
      | inr j => exact Or.inr ⟨j, by simp [huniv], rfl⟩
    rw [← hcomp, ConnectedComponent.mem_supp_iff] at hmem
    exact ConnectedComponent.exact hmem.symm

/-- If `corePlusRootGraph g` is connected, every increment of `lukasiewiczWalk g` after
`τ = firstHitBelow (lukasiewiczWalk g) 0 (-1)` equals `-1`. -/
theorem corePlusRootGraph_connected_imp_forall_step_eq_neg_one {g : PoissonERGraph}
    (hconn : (corePlusRootGraph g).Connected) :
    ∀ i ≥ firstHitBelow (lukasiewiczWalk g) 0 (-1),
      lukasiewiczWalk g (i + 1) - lukasiewiczWalk g i = -1 := by
  let τ := firstHitBelow (lukasiewiczWalk g) 0 (-1)
  have hτ0 : (explorationState τ g).1 = 0 :=
    (corePlusRootGraph_connected_iff_explorationState_eq_zero g).mp hconn
  have hrem : ∀ i ≥ τ, (explorationState i g).1 = 0 := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction d with
    | zero => exact hτ0
    | succ d ih =>
      rw [← add_assoc, explorationState_succ, exploreStep_def, exploreStepAt_snd_fst]
      omega
  intro i hi
  have hi0 := hrem i hi
  have hK0 : stepDiscovery (i + 1) g = 0 := by
    rw [stepDiscovery_succ_eq_degree, stackCoreDegree_def]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j _ ↦ by
      have := j.isLt; omega)
  rw [lukasiewiczWalk_succ, hK0]
  omega

private lemma explorationState_empty_stack_shift {g : PoissonERGraph} {k : ℕ}
    (h0 : ∀ i ≥ k, stepDiscovery (i + 1) g = 0) :
    ∀ t₀ m, m ≥ k → ∀ c : Fin (explorationState m g).1,
      (explorationState m g).2.Adj (Sum.inl t₀) (Sum.inr c) →
        ∃ c' : Fin (explorationState (m + t₀) g).1,
          (explorationState (m + t₀) g).2.Adj (Sum.inl 0) (Sum.inr c') := by
  intro t₀
  induction t₀ with
  | zero => intro m _ c hc; exact ⟨c, hc⟩
  | succ t₀ ih =>
    intro m hm c hc
    have hSm : stackCoreNeighbors 0 (explorationState m g) = ∅ := by
      have := h0 m hm
      exact Finset.card_eq_zero.mp this
    have hc_mem : c ∈ Set.range (exploreCoreStepEmb (explorationState m g).1
        (stackCoreNeighbors 0 (explorationState m g))) := by
      rw [range_exploreCoreStepEmb, hSm, Finset.compl_empty, Finset.coe_univ]
      exact Set.mem_univ c
    obtain ⟨c₁, hc₁⟩ := hc_mem
    have hadj₁ : (explorationState (m + 1) g).2.Adj (Sum.inl t₀) (Sum.inr c₁) := by
      have hadj : (explorationState (m + 1) g).2.Adj (Sum.inl t₀) (Sum.inr c₁) ↔
          (explorationState m g).2.Adj
            (exploreEmbOfFinset 0 (explorationState m g).1
              (stackCoreNeighbors 0 (explorationState m g)) (Sum.inl t₀))
            (exploreEmbOfFinset 0 (explorationState m g).1
              (stackCoreNeighbors 0 (explorationState m g)) (Sum.inr c₁)) ∧
          ¬((Sum.inl t₀ : ℕ ⊕ Fin (explorationState (m + 1) g).1).isLeft ∧
            (Sum.inr c₁ : ℕ ⊕ Fin (explorationState (m + 1) g).1).isLeft) := Iff.rfl
      rw [hadj]
      refine ⟨?_, fun h ↦ by cases h.2⟩
      have hcard : (stackCoreNeighbors 0 (explorationState m g)).card = 0 := by rw [hSm]; rfl
      have hemb_l : exploreEmbOfFinset 0 (explorationState m g).1
          (stackCoreNeighbors 0 (explorationState m g)) (Sum.inl t₀) = Sum.inl (t₀ + 1) := by
        rw [exploreEmbOfFinset_zero_inl_of_ge (by omega), hcard, Nat.sub_zero]
      have hemb_r : exploreEmbOfFinset 0 (explorationState m g).1
          (stackCoreNeighbors 0 (explorationState m g)) (Sum.inr c₁) = Sum.inr c := by
        rw [exploreEmbOfFinset_inr, hc₁]
      rwa [hemb_l, hemb_r]
    have hex := ih (m + 1) (by omega) c₁ hadj₁
    rwa [show m + 1 + t₀ = m + (t₀ + 1) by ring] at hex

/-- **Root connectedness criterion**: Under the stack-reachability condition
`∀ j : Fin g.1, ∃ i ≥ 1, g.2.Adj (Sum.inl i) (Sum.inr j)`, `corePlusRootGraph g` is connected
if and only if every step of `lukasiewiczWalk g` after
`τ = firstHitBelow (lukasiewiczWalk g) 0 (-1)` equals `-1`. -/
theorem corePlusRootGraph_connected_iff {g : PoissonERGraph}
    (hreach_root : ∀ j : Fin g.1, ∃ i ≥ 1, g.2.Adj (Sum.inl i) (Sum.inr j)) :
    (corePlusRootGraph g).Connected ↔
      ∀ i ≥ firstHitBelow (lukasiewiczWalk g) 0 (-1),
        lukasiewiczWalk g (i + 1) - lukasiewiczWalk g i = -1 := by
  refine ⟨corePlusRootGraph_connected_imp_forall_step_eq_neg_one, fun hstep ↦ ?_⟩
  rw [corePlusRootGraph_connected_iff_explorationState_eq_zero]
  let τ := firstHitBelow (lukasiewiczWalk g) 0 (-1)
  by_contra! hne
  have hpos : 0 < (explorationState τ g).1 := Nat.pos_of_ne_zero hne
  let c₀ : Fin (explorationState τ g).1 := ⟨0, hpos⟩
  let j₀ : Fin g.1 := traceCoreEmb τ g c₀
  obtain ⟨r, hr, hadj⟩ := hreach_root j₀
  have hqτ : (stackCounts τ g).2 = 0 :=
    (stackCounts_snd_eq_zero_iff τ g).mpr
      (excursion_end_props g (fun (j : ℕ) (hj : j < 0) ↦ by omega)).2.2
  have hex0 : ∃ i ≥ 0, lukasiewiczWalk g i = -1 := exists_lukasiewiczWalk_eq g (by norm_num)
  have hSτ : lukasiewiczWalk g τ = -1 := firstHitBelow_eq hex0
  have hrτ : (stackCounts τ g).1 = 1 := by
    have := stackCounts_sub_eq τ g; rw [hqτ, hSτ] at this; omega
  have hemb_inl : traceEmb τ g (Sum.inl (r - 1)) = Sum.inl r := by
    have := (traceEmb_stack_dichotomy τ g (r - 1)).2 (by omega)
    rw [hqτ, hrτ, Nat.sub_zero] at this
    rwa [show 1 + (r - 1) = r by omega] at this
  have hadj_τ : (explorationState τ g).2.Adj (Sum.inl (r - 1)) (Sum.inr c₀) := by
    rw [traceEmb_adj_iff g τ (fun h ↦ by cases h.2), hemb_inl, traceEmb_inr]
    exact hadj
  have hK0 : ∀ i ≥ τ, stepDiscovery (i + 1) g = 0 := by
    intro i hi
    have hs := hstep i hi
    rw [lukasiewiczWalk_succ] at hs
    omega
  obtain ⟨c', hc'⟩ := explorationState_empty_stack_shift hK0 (r - 1) τ le_rfl c₀ hadj_τ
  have hK_pos : 0 < stepDiscovery (τ + (r - 1) + 1) g := by
    rw [stepDiscovery_succ_eq_degree, stackCoreDegree_def]
    exact Finset.card_pos.mpr ⟨c', mem_stackCoreNeighbors.mpr hc'⟩
  have hK_zero := hK0 (τ + (r - 1)) (Nat.le_add_right τ (r - 1))
  omega

/-- Shifted-index form of `corePlusRootGraph_connected_iff`. -/
theorem corePlusRootGraph_connected_iff_shift {g : PoissonERGraph}
    (hreach_root : ∀ j : Fin g.1, ∃ i ≥ 1, g.2.Adj (Sum.inl i) (Sum.inr j)) :
    (corePlusRootGraph g).Connected ↔
      ∀ i > firstHitBelow (lukasiewiczWalk g) 0 (-1),
        lukasiewiczWalk g i - lukasiewiczWalk g (i - 1) = -1 := by
  rw [corePlusRootGraph_connected_iff hreach_root]
  constructor
  · intro h i hi
    have := h (i - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  · intro h i hi
    exact h (i + 1) (by omega)

/-- Under `G_{Poi}(α, p)` with `p > 0`, almost surely `corePlusRootGraph g` is connected iff
every step of `lukasiewiczWalk g` after `firstHitBelow (lukasiewiczWalk g) 0 (-1)` equals `-1`. -/
theorem ae_corePlusRootGraph_connected_iff (α : ℝ≥0) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∀ᵐ g ∂poissonErdosRenyi α p,
      (corePlusRootGraph g).Connected ↔
        ∀ i ≥ firstHitBelow (lukasiewiczWalk g) 0 (-1),
          lukasiewiczWalk g (i + 1) - lukasiewiczWalk g i = -1 := by
  have hreach : ∀ᵐ g ∂poissonErdosRenyi α p,
      ∀ j : Fin g.1, ∃ i ≥ 1, g.2.Adj (Sum.inl i) (Sum.inr j) := by
    let bad : Set PoissonERGraph :=
      {g | ¬ ∀ j : Fin g.1, ∃ i ≥ 1, g.2.Adj (Sum.inl i) (Sum.inr j)}
    have hbad_meas : MeasurableSet bad :=
      (measurable_sigma_of_fiber _ fun N ↦ Measurable.forall fun j ↦ Measurable.exists fun i ↦
        measurable_const.and
          (measurable_iff_adj.mp measurable_id (Sum.inl i) (Sum.inr j))).not.setOf
    change poissonErdosRenyi α p bad = 0
    rw [poissonErdosRenyi_def,
      Measure.bind_apply hbad_meas (measurable_of_countable _).aemeasurable]
    have h0 : ∀ N : ℕ, ((poissonERCond N p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph))) bad = 0 := by
      intro N
      rw [Measure.map_apply (measurable_sigmaMkER N) hbad_meas]
      have hsub : (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) ⁻¹' bad =
          ⋃ j : Fin N, {G | ∀ i ≥ 1, ¬ G.Adj (Sum.inl i) (Sum.inr j)} := by
        ext G; simp [bad]
      rw [hsub]
      refine measure_iUnion_null fun j ↦ le_antisymm ?_ bot_le
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
          (ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (unitInterval.le_one p))
              (by linarith))).comp tendsto_id)) ?_
      intro M
      have hM_sub : {G : SimpleGraph (ℕ ⊕ Fin N) | ∀ i ≥ 1, ¬ G.Adj (Sum.inl i) (Sum.inr j)} ⊆
          {G | ∀ i ∈ Finset.Icc 1 M, ¬ G.Adj (Sum.inl i) (Sum.inr j)} :=
        fun G hG i hi ↦ hG i (Finset.mem_Icc.mp hi).1
      refine (measure_mono hM_sub).trans ?_
      rw [poissonERCond_def, Measure.map_apply measurable_fromEdgeSet]
      swap
      · have hbi :
            {G : SimpleGraph (ℕ ⊕ Fin N) | ∀ i ∈ Finset.Icc 1 M, ¬ G.Adj (Sum.inl i) (Sum.inr j)} =
            ⋂ i ∈ Finset.Icc 1 M,
              {G : SimpleGraph (ℕ ⊕ Fin N) | ¬ G.Adj (Sum.inl i) (Sum.inr j)} := by
          ext G; simp
        rw [hbi]
        exact Finset.measurableSet_biInter (Finset.Icc 1 M) fun i _ ↦
          ((measurable_iff_adj.mp measurable_id (Sum.inl i) (Sum.inr j)).not).setOf
      · let Cfin : Finset (Sym2 (ℕ ⊕ Fin N)) :=
          (Finset.Icc 1 M).image fun i ↦ s(Sum.inl i, Sum.inr j)
        have hinj : Function.Injective (fun i : ℕ ↦ s(Sum.inl i, Sum.inr j)) := by
          intro i₁ i₂ h; simp only [Sym2.eq_iff] at h
          rcases h with ⟨h₁, _⟩ | ⟨h₁, _⟩
          · exact Sum.inl.inj h₁
          · cases h₁
        have hC_card : Cfin.card = M := by
          rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
        have hCU : (Cfin : Set _) ⊆ nonStackEdges N := fun e he ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); simp
        have hpre_eq : SimpleGraph.fromEdgeSet ⁻¹'
            {G : SimpleGraph (ℕ ⊕ Fin N) | ∀ i ∈ Finset.Icc 1 M, ¬ G.Adj (Sum.inl i) (Sum.inr j)} =
            {E | Disjoint (Cfin : Set _) E} := by
          ext E
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, fromEdgeSet_adj, ne_eq, not_and,
            Set.disjoint_left, Finset.mem_coe, Finset.mem_image, Cfin]
          constructor
          · rintro h e ⟨i, hi, rfl⟩ heE; exact h i hi heE (by simp)
          · intro h i hi heE _; exact h ⟨i, hi, rfl⟩ heE
        rw [hpre_eq]
        have hber := setBernoulli_subset_inter_disjoint_finset (u := nonStackEdges N) p
          (B := (∅ : Finset _)) (C := Cfin) (by simp) hCU (by simp)
        simp only [Finset.coe_empty, Set.empty_subset, true_and, Finset.card_empty, pow_zero,
          one_mul, hC_card] at hber
        rw [hber]
        simp only [Function.comp_apply, id_eq, ← ENNReal.ofReal_coe_nnreal,
          unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
          ENNReal.ofReal_pow (sub_nonneg.mpr (unitInterval.le_one p)), le_rfl]
    simp [h0]
  filter_upwards [hreach] with g hr
  exact corePlusRootGraph_connected_iff hr

/-- Shifted-index form of `ae_corePlusRootGraph_connected_iff`. -/
theorem ae_corePlusRootGraph_connected_iff_shift (α : ℝ≥0) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∀ᵐ g ∂poissonErdosRenyi α p,
      (corePlusRootGraph g).Connected ↔
        ∀ i > firstHitBelow (lukasiewiczWalk g) 0 (-1),
          lukasiewiczWalk g i - lukasiewiczWalk g (i - 1) = -1 := by
  filter_upwards [ae_corePlusRootGraph_connected_iff α hp] with g hg
  rw [hg]
  constructor
  · intro h i hi; have := h (i - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
  · intro h i hi; exact h (i + 1) (by omega)

/-! ### 2. Simultaneous Equality in Law (`eq:lukapoisson`) -/

/-- Time-change rate function `k ↦ α (1 - (1 - p)^k)` in `ℝ≥0`. -/
def lukaRate (α : ℝ≥0) (p : unitInterval) (k : ℕ) : ℝ≥0 :=
  α * (1 - (toNNReal (σ p)) ^ k)

/-- Definitional unfolding of `lukaRate`. -/
theorem lukaRate_def (α : ℝ≥0) (p : unitInterval) (k : ℕ) :
    lukaRate α p k = α * (1 - (toNNReal (σ p)) ^ k) := rfl

@[simp]
theorem lukaRate_zero (α : ℝ≥0) (p : unitInterval) : lukaRate α p 0 = 0 := by
  simp [lukaRate]

/-- `lukaRate α p` is monotone in the step index `k`. -/
theorem monotone_lukaRate (α : ℝ≥0) (p : unitInterval) : Monotone (lukaRate α p) := by
  intro a b hab
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine tsub_le_tsub_left (pow_le_pow_of_le_one bot_le ?_ hab) 1
  exact_mod_cast unitInterval.le_one (σ p)

/-- One-step increment of `lukaRate`: `lukaRate α p (k + 1) - lukaRate α p k = α p (1 - p)^k`. -/
theorem lukaRate_succ_sub (α : ℝ≥0) (p : unitInterval) (k : ℕ) :
    lukaRate α p (k + 1) - lukaRate α p k = α * toNNReal p * (toNNReal (σ p)) ^ k := by
  apply NNReal.coe_injective
  have hle1 : toNNReal (σ p) ≤ 1 := by exact_mod_cast unitInterval.le_one (σ p)
  have hq : (toNNReal (σ p)) ^ (k + 1) ≤ 1 := pow_le_one₀ bot_le hle1
  have hqk : (toNNReal (σ p)) ^ k ≤ 1 := pow_le_one₀ bot_le hle1
  have hmono := monotone_lukaRate α p (Nat.le_succ k)
  rw [NNReal.coe_sub hmono]
  simp only [lukaRate, NNReal.coe_mul, NNReal.coe_sub hq, NNReal.coe_sub hqk,
    NNReal.coe_one, NNReal.coe_pow, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  ring

@[simp]
theorem coe_lukaRate (α : ℝ≥0) (p : unitInterval) (k : ℕ) :
    (lukaRate α p k : ℝ) = (α : ℝ) * (1 - (1 - (p : ℝ)) ^ k) := by
  have hqk : (toNNReal (σ p)) ^ k ≤ 1 :=
    pow_le_one₀ bot_le (by exact_mod_cast unitInterval.le_one (σ p))
  simp [lukaRate, NNReal.coe_sub hqk, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- **Joint law of the first `m` discovery increments and the `m`-th residual state**. -/
theorem hasLaw_explorationPrefixAndState (α : ℝ≥0) (p : unitInterval) (m : ℕ) :
    HasLaw (fun g ↦ (fun i : Fin m ↦ stepDiscovery (i.1 + 1) g, explorationState m g))
      ((Measure.pi fun i : Fin m ↦
          ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i.1)).prod
        (poissonErdosRenyi (α * (toNNReal (σ p)) ^ m) p))
      (poissonErdosRenyi α p) := by
  induction m generalizing α with
  | zero =>
    have hm0 : Measurable (fun g : PoissonERGraph ↦ fun i : Fin 0 ↦ stepDiscovery (i.1 + 1) g) :=
      measurable_pi_iff.mpr fun i ↦ i.elim0
    refine ⟨(hm0.prodMk (measurable_explorationState 0)).aemeasurable, ?_⟩
    have h0 : (fun g : PoissonERGraph ↦
        (fun i : Fin 0 ↦ stepDiscovery (i.1 + 1) g, explorationState 0 g)) =
        (fun g ↦ (Fin.elim0, g)) := funext fun g ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
    rw [h0]
    have hpi : (Measure.pi fun i : Fin 0 ↦
        ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i.1)) =
        Measure.dirac Fin.elim0 := by
      ext s hs
      by_cases h : Fin.elim0 ∈ s
      · have hs_eq : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun f ↦ Subsingleton.elim f Fin.elim0 ▸ h
        simp [hs_eq]
      · have hs_eq : s = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ h (Subsingleton.elim Fin.elim0 f ▸ hf)
        simp [hs_eq]
    rw [hpi, Measure.dirac_prod, pow_zero, mul_one]
  | succ m ih =>
    have hm_succ : Measurable (fun g ↦ fun i : Fin (m + 1) ↦ stepDiscovery (i.1 + 1) g) :=
      measurable_pi_iff.mpr fun i ↦ measurable_stepDiscovery (i.1 + 1)
    have hmeas : Measurable (fun g ↦
        (fun i : Fin (m + 1) ↦ stepDiscovery (i.1 + 1) g, explorationState (m + 1) g)) :=
      hm_succ.prodMk (measurable_explorationState (m + 1))
    refine ⟨hmeas.aemeasurable, ?_⟩
    let α' := α * toNNReal (σ p)
    have hstep := map_exploreStep_poissonErdosRenyi α p
    have hih := (ih α').map_eq
    have hm_m : Measurable (fun g ↦ fun i : Fin m ↦ stepDiscovery (i.1 + 1) g) :=
      measurable_pi_iff.mpr fun i ↦ measurable_stepDiscovery (i.1 + 1)
    let f : ℕ × PoissonERGraph → (ℕ × (Fin m → ℕ)) × PoissonERGraph := fun kg ↦
      ((kg.1, fun i : Fin m ↦ stepDiscovery (i.1 + 1) kg.2), explorationState m kg.2)
    have hf : Measurable f :=
      (measurable_fst.prodMk (hm_m.comp measurable_snd)).prodMk
        ((measurable_explorationState m).comp measurable_snd)
    have hprod_map :
        ((ProbabilityTheory.poissonMeasure (α * toNNReal p)).prod (poissonErdosRenyi α' p)).map f =
          ((ProbabilityTheory.poissonMeasure (α * toNNReal p)).prod
            (Measure.pi fun i : Fin m ↦
              ProbabilityTheory.poissonMeasure (α' * toNNReal p * (toNNReal (σ p)) ^ i.1))).prod
            (poissonErdosRenyi (α' * (toNNReal (σ p)) ^ m) p) := by
      let g₂ : PoissonERGraph → (Fin m → ℕ) × PoissonERGraph := fun g ↦
        (fun i : Fin m ↦ stepDiscovery (i.1 + 1) g, explorationState m g)
      have hg₂ : Measurable g₂ := hm_m.prodMk (measurable_explorationState m)
      have hprod := (Measure.map_prod_map (ProbabilityTheory.poissonMeasure (α * toNNReal p))
        (poissonErdosRenyi α' p) measurable_id hg₂).symm
      rw [Measure.map_id, hih] at hprod
      let eAssoc := MeasurableEquiv.prodAssoc (α := ℕ) (β := Fin m → ℕ) (γ := PoissonERGraph)
      have heq_f : f = eAssoc.symm ∘ Prod.map id g₂ := rfl
      rw [heq_f, ← Measure.map_map eAssoc.symm.measurable (measurable_id.prodMap hg₂), hprod]
      rw [← Measure.prodAssoc_prod,
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
      simp
    let e : (ℕ × (Fin m → ℕ)) × PoissonERGraph ≃ᵐ (Fin (m + 1) → ℕ) × PoissonERGraph :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) 0).symm.prodCongr
        (MeasurableEquiv.refl PoissonERGraph)
    have he_mp : MeasurePreserving e
        (((ProbabilityTheory.poissonMeasure (α * toNNReal p)).prod
          (Measure.pi fun i : Fin m ↦
            ProbabilityTheory.poissonMeasure (α' * toNNReal p * (toNNReal (σ p)) ^ i.1))).prod
          (poissonErdosRenyi (α' * (toNNReal (σ p)) ^ m) p))
        ((Measure.pi fun i : Fin (m + 1) ↦
          ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i.1)).prod
          (poissonErdosRenyi (α * (toNNReal (σ p)) ^ (m + 1)) p)) := by
      have hpi := (measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) ↦
          ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i.1)) 0).symm
      have hr : (fun i : Fin m ↦
          ProbabilityTheory.poissonMeasure
            (α * toNNReal p * (toNNReal (σ p)) ^ ((0 : Fin (m + 1)).succAbove i).1)) =
          fun i : Fin m ↦
            ProbabilityTheory.poissonMeasure (α' * toNNReal p * (toNNReal (σ p)) ^ i.1) := by
        funext i; congr 1; simp only [α', Fin.succAbove_zero, Fin.val_succ]; ring
      rw [hr, show (0 : Fin (m + 1)).1 = 0 from rfl, pow_zero, mul_one] at hpi
      have hrate : α' * (toNNReal (σ p)) ^ m = α * (toNNReal (σ p)) ^ (m + 1) := by
        dsimp only [α']; ring
      rw [hrate] at *
      exact hpi.prod (MeasurePreserving.id _)
    have hexpl_shift : ∀ k g,
        explorationState (k + 1) g = explorationState k (exploreStep g).2 := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ihk => rw [explorationState_succ, ihk]; rfl
    have hcomp : (fun g ↦
        (fun i : Fin (m + 1) ↦ stepDiscovery (i.1 + 1) g, explorationState (m + 1) g)) =
        e ∘ f ∘ exploreStep := by
      funext g
      ext1
      · funext i
        refine Fin.cases ?_ ?_ i
        · change (exploreStep g).1 =
            Fin.cons (α := fun _ ↦ ℕ) (exploreStep g).1
              (fun j : Fin m ↦ stepDiscovery (j.1 + 1) (exploreStep g).2) 0
          rw [Fin.cons_zero]
        · intro j
          change (exploreStep (explorationState (j.1 + 1) g)).1 =
            Fin.cons (α := fun _ ↦ ℕ) (exploreStep g).1
              (fun k : Fin m ↦ stepDiscovery (k.1 + 1) (exploreStep g).2) j.succ
          rw [Fin.cons_succ]
          change (exploreStep (explorationState (j.1 + 1) g)).1 =
            (exploreStep (explorationState j.1 (exploreStep g).2)).1
          rw [hexpl_shift j.1 g]
      · change explorationState (m + 1) g = explorationState m (exploreStep g).2
        exact hexpl_shift m g
    rw [hcomp, ← Measure.map_map e.measurable (hf.comp measurable_exploreStep),
      ← Measure.map_map hf measurable_exploreStep, hstep, hprod_map, he_mp.map_eq]

/-- Joint Poisson law of the first `m` discovery increments `stepDiscovery 1, ..., stepDiscovery m`.
-/
theorem hasLaw_stepDiscovery_prefix (α : ℝ≥0) (p : unitInterval) (m : ℕ) :
    HasLaw (fun g (i : Fin m) ↦ stepDiscovery (i.1 + 1) g)
      (Measure.pi fun i : Fin m ↦
        ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i.1))
      (poissonErdosRenyi α p) :=
  MeasureTheory.measurePreserving_fst.fun_comp_hasLaw (hasLaw_explorationPrefixAndState α p m)

/-- Marginal Poisson law of the remaining core size `(explorationState k ·).1`. -/
theorem hasLaw_explorationState_fst (α : ℝ≥0) (p : unitInterval) (k : ℕ) :
    HasLaw (fun g ↦ (explorationState k g).1)
      (ProbabilityTheory.poissonMeasure (α * (toNNReal (σ p)) ^ k))
      (poissonErdosRenyi α p) := by
  have h2 := hasLaw_fst_poissonErdosRenyi (α * (toNNReal (σ p)) ^ k) p
  have hstate : HasLaw (explorationState k) (poissonErdosRenyi (α * (toNNReal (σ p)) ^ k) p)
      (poissonErdosRenyi α p) :=
    MeasureTheory.measurePreserving_snd.fun_comp_hasLaw (hasLaw_explorationPrefixAndState α p k)
  exact h2.fun_comp hstate

/-- The sequence `(stepDiscovery (i + 1))_{i ∈ ℕ}` is mutually independent under `G_{Poi}(α, p)`
with `stepDiscovery (i + 1) ~ Poisson(α p (1 - p)^i)`. -/
theorem iIndepFun_stepDiscovery (α : ℝ≥0) (p : unitInterval) :
    iIndepFun (fun i g ↦ stepDiscovery (i + 1) g) (poissonErdosRenyi α p) ∧
      ∀ i : ℕ, HasLaw (fun g ↦ stepDiscovery (i + 1) g)
        (ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i))
        (poissonErdosRenyi α p) := by
  have hlaw : ∀ i : ℕ, HasLaw (fun g ↦ stepDiscovery (i + 1) g)
      (ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ i))
      (poissonErdosRenyi α p) := fun i ↦
    (MeasureTheory.measurePreserving_eval
      (fun j : Fin (i + 1) ↦
        ProbabilityTheory.poissonMeasure (α * toNNReal p * (toNNReal (σ p)) ^ j.1))
      ⟨i, Nat.lt_succ_self i⟩).fun_comp_hasLaw (hasLaw_stepDiscovery_prefix α p (i + 1))
  refine ⟨?_, hlaw⟩
  rw [iIndepFun_iff_finset]
  intro s
  let m := (s.sup id) + 1
  have hm_lt : ∀ i ∈ s, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let emb : s → Fin m := fun i ↦ ⟨i.1, hm_lt i.1 i.2⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ Subtype.ext (congrArg Fin.val h)
  have hind_m : iIndepFun (fun i : Fin m ↦ fun g ↦ stepDiscovery (i.1 + 1) g)
      (poissonErdosRenyi α p) := by
    rw [iIndepFun_iff_hasLaw_pi_pi (fun (i : Fin m) ↦ hlaw i.1)]
    exact hasLaw_stepDiscovery_prefix α p m
  exact hind_m.precomp (g := emb) hemb_inj

/-- The Lukasiewicz walk `lukasiewiczWalk · k` has independent increments under `G_{Poi}(α, p)`. -/
theorem hasIndepIncrements_lukasiewiczWalk (α : ℝ≥0) (p : unitInterval) :
    HasIndepIncrements (fun k g ↦ lukasiewiczWalk g k) (poissonErdosRenyi α p) := by
  classical
  let Z : ℕ → PoissonERGraph → ℤ := fun i g ↦ (stepDiscovery (i + 1) g : ℤ) - 1
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    (measurable_of_countable (fun n : ℕ ↦ (n : ℤ) - 1)).comp (measurable_stepDiscovery (i + 1))
  have hZ_ind : iIndepFun Z (poissonErdosRenyi α p) :=
    (iIndepFun_stepDiscovery α p).1.comp (fun _ k ↦ (k : ℤ) - 1) (fun _ ↦ measurable_of_countable _)
  intro n t ht
  let S : Fin n → Finset ℕ := fun i ↦ Finset.Ico (t i.castSucc) (t i.succ)
  let X : Fin n → PoissonERGraph → ℤ := fun i g ↦
    lukasiewiczWalk g (t i.succ) - lukasiewiczWalk g (t i.castSucc)
  have hX_eq : ∀ i g, X i g = ∑ j ∈ S i, Z j g := fun i g ↦
    lukasiewiczWalk_sub g (ht i.castSucc_le_succ)
  have hX_meas : ∀ i, Measurable[TauCeti.Probability.blockSigma Z (S i : Set ℕ)] (X i) := by
    intro i
    have hfun : X i = fun g ↦ ∑ j ∈ S i, Z j g := funext (hX_eq i)
    rw [hfun]
    let _ : MeasurableSpace PoissonERGraph := TauCeti.Probability.blockSigma Z (S i : Set ℕ)
    exact Finset.measurable_sum _ fun j hj ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr hj)
  have hS_disj : Pairwise fun i j : Fin n ↦ Disjoint (S i : Set ℕ) (S j : Set ℕ) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro x hxi hxj
    have hi2 := (Finset.mem_Ico.mp hxi).2
    have hj1 := (Finset.mem_Ico.mp hxj).1
    have hle : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]
    have hdisj_block : Disjoint (S a : Set ℕ) (⋃ i ∈ s, (S i : Set ℕ)) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hS_disj (fun h ↦ ha (h ▸ hi))
    have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_ind hZ_meas hdisj_block
    have ha_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (S a : Set ℕ)]
        (X a ⁻¹' sets a) := (hX_meas a) (hsets a (Finset.mem_insert_self a s))
    have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, (S i : Set ℕ))]
        (⋂ i ∈ s, X i ⁻¹' sets i) := by
      let _ : MeasurableSpace PoissonERGraph :=
        TauCeti.Probability.blockSigma Z (⋃ i ∈ s, (S i : Set ℕ))
      exact Finset.measurableSet_biInter s fun i hi ↦
        ((hX_meas i).mono
          (TauCeti.Probability.blockSigma_mono
            (Set.subset_biUnion_of_mem (u := fun j ↦ (S j : Set ℕ)) hi)) le_rfl)
          (hsets i (Finset.mem_insert_of_mem hi))
    exact (Indep_iff _ _ _).mp hind_block _ _ ha_meas hs_meas

/-- **Simultaneous equality in law (`eq:lukapoisson`, a.e.-normalized form)**: for any unit-rate
Poisson counting process `𝒩`, `(lukasiewiczWalk g k)_{k ≥ 0}` has the same full path distribution
as `(𝒩 (α (1 - (1 - p)^k)) ω - k)_{k ≥ 0}`. -/
theorem identDistrib_lukasiewiczWalk_of_poissonProcess_ae {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {𝒩 : ℝ≥0 → Ω' → ℕ}
    (hN_meas : ∀ t : ℝ≥0, Measurable (𝒩 t))
    (hN_indep : HasIndepIncrements 𝒩 P')
    (hN_law : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω ↦ 𝒩 t ω - 𝒩 s ω) (ProbabilityTheory.poissonMeasure (t - s)) P')
    (hN_zero : ∀ᵐ ω ∂P', 𝒩 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P', Monotone (fun t ↦ 𝒩 t ω))
    (α : ℝ≥0) (p : unitInterval) :
    IdentDistrib (fun g k ↦ lukasiewiczWalk g k)
      (fun ω k ↦ (𝒩 (lukaRate α p k) ω : ℤ) - (k : ℤ))
      (poissonErdosRenyi α p) P' := by
  have := hN_indep.isProbabilityMeasure
  let Y : ℕ → Ω' → ℤ := fun k ω ↦ (𝒩 (lukaRate α p k) ω : ℤ) - (k : ℤ)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_of_countable (fun n : ℕ ↦ (n : ℤ) - (k : ℤ))).comp (hN_meas (lukaRate α p k))
  have hY_zero : ∀ᵐ ω ∂P', Y 0 ω = 0 := by
    filter_upwards [hN_zero] with ω hω
    simp [Y, hω]
  have hN_cast : HasIndepIncrements (fun t ω ↦ (𝒩 t ω : ℤ)) P' := hN_indep.natCast hN_mono
  have hY_indep : HasIndepIncrements Y P' := by
    intro n t ht
    have h1 := hN_cast n (fun i ↦ lukaRate α p (t i)) ((monotone_lukaRate α p).comp ht)
    have hfun : (fun (i : Fin n) ω ↦ Y (t i.succ) ω - Y (t i.castSucc) ω) =
        fun (i : Fin n) ω ↦
          ((𝒩 (lukaRate α p (t i.succ)) ω : ℤ) - (𝒩 (lukaRate α p (t i.castSucc)) ω : ℤ)) -
            ((t i.succ : ℤ) - (t i.castSucc : ℤ)) := by
      funext i ω; simp only [Y]; ring
    rw [hfun]
    exact h1.comp (fun i z ↦ z - ((t i.succ : ℤ) - (t i.castSucc : ℤ)))
      (fun _ ↦ measurable_sub_const _)
  refine (hasIndepIncrements_lukasiewiczWalk α p).identDistrib hY_indep
    measurable_lukasiewiczWalk hY_meas (ae_of_all _ fun g ↦ lukasiewiczWalk_zero g) hY_zero ?_
  intro s t hst
  have hwalk_sub : (fun g ↦ lukasiewiczWalk g t - lukasiewiczWalk g s) =
      fun g ↦ (∑ j ∈ Finset.Ico s t, (stepDiscovery (j + 1) g : ℤ)) - ((t - s : ℕ) : ℤ) := by
    funext g
    rw [lukasiewiczWalk_sub g hst, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
  have hL_sum : HasLaw (fun g ↦ ∑ j ∈ Finset.Ico s t, stepDiscovery (j + 1) g)
      (ProbabilityTheory.poissonMeasure (lukaRate α p t - lukaRate α p s))
      (poissonErdosRenyi α p) := by
    have hr_sum : ∑ j ∈ Finset.Ico s t, α * toNNReal p * (toNNReal (σ p)) ^ j =
        lukaRate α p t - lukaRate α p s := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
      clear hwalk_sub hst
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right s d), ih,
          ← lukaRate_succ_sub α p (s + d), add_comm,
          tsub_add_tsub_cancel (monotone_lukaRate α p (Nat.le_succ (s + d)))
            (monotone_lukaRate α p (Nat.le_add_right s d))]
    rw [← hr_sum]
    exact (iIndepFun_stepDiscovery α p).1.hasLaw_sum_poissonMeasure
      fun i _ ↦ (iIndepFun_stepDiscovery α p).2 i
  have hY_sub : (fun ω ↦ Y t ω - Y s ω) =ᵐ[P']
      fun ω ↦ ((𝒩 (lukaRate α p t) ω - 𝒩 (lukaRate α p s) ω : ℕ) : ℤ) - ((t - s : ℕ) : ℤ) := by
    filter_upwards [hN_mono] with ω hω
    have hle : 𝒩 (lukaRate α p s) ω ≤ 𝒩 (lukaRate α p t) ω := hω (monotone_lukaRate α p hst)
    simp only [Y, Int.ofNat_sub hle, Int.ofNat_sub hst]
    ring
  have hshift_meas : Measurable (fun n : ℕ ↦ (n : ℤ) - ((t - s : ℕ) : ℤ)) :=
    measurable_of_countable _
  have hR_law := (hasLaw_map hshift_meas.aemeasurable).fun_comp
    (hN_law (lukaRate α p s) (lukaRate α p t) (monotone_lukaRate α p hst))
  have hL_law : HasLaw (fun g ↦ lukasiewiczWalk g t - lukasiewiczWalk g s)
      ((ProbabilityTheory.poissonMeasure (lukaRate α p t - lukaRate α p s)).map
        (fun n : ℕ ↦ (n : ℤ) - ((t - s : ℕ) : ℤ)))
      (poissonErdosRenyi α p) := by
    rw [hwalk_sub]
    have hL_cast : (fun g ↦ (∑ j ∈ Finset.Ico s t, (stepDiscovery (j + 1) g : ℤ)) -
        ((t - s : ℕ) : ℤ)) =
        (fun n : ℕ ↦ (n : ℤ) - ((t - s : ℕ) : ℤ)) ∘
          (fun g ↦ ∑ j ∈ Finset.Ico s t, stepDiscovery (j + 1) g) := by
      funext g; simp [Nat.cast_sum]
    rw [hL_cast]
    exact (hasLaw_map hshift_meas.aemeasurable).comp hL_sum
  exact hL_law.identDistrib (hR_law.congr hY_sub)

/-- **Simultaneous equality in law (`eq:lukapoisson`)**: for any standard unit-rate Poisson
counting process `𝒩` with `𝒩 0 = 0` and monotone paths, `(lukasiewiczWalk g k)_{k ≥ 0}` has the
exact same joint distribution as `(𝒩 (α (1 - (1 - p)^k)) ω - k)_{k ≥ 0}`. -/
theorem identDistrib_lukasiewiczWalk_of_poissonProcess {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {𝒩 : ℝ≥0 → Ω' → ℕ}
    (hN_meas : ∀ t : ℝ≥0, Measurable (𝒩 t))
    (hN_indep : HasIndepIncrements 𝒩 P')
    (hN_law : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω ↦ 𝒩 t ω - 𝒩 s ω) (ProbabilityTheory.poissonMeasure (t - s)) P')
    (hN_zero : 𝒩 0 = 0)
    (hN_mono : ∀ ω, Monotone (fun t ↦ 𝒩 t ω))
    (α : ℝ≥0) (p : unitInterval) :
    IdentDistrib (fun g k ↦ lukasiewiczWalk g k)
      (fun ω k ↦ (𝒩 (lukaRate α p k) ω : ℤ) - (k : ℤ))
      (poissonErdosRenyi α p) P' :=
  identDistrib_lukasiewiczWalk_of_poissonProcess_ae hN_meas hN_indep hN_law
    (ae_of_all _ fun ω ↦ congrFun hN_zero ω) (ae_of_all _ hN_mono) α p

/-- Concrete unconditional instantiation of `eq:lukapoisson` via
`TauCeti.Probability.renewalCountNat` on the canonical i.i.d. `Exp(1)` infinite product space
`Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`. -/
theorem identDistrib_lukasiewiczWalk_renewalCountNat (α : ℝ≥0) (p : unitInterval) :
    let P' : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ))
    let T : ℕ → (ℕ → ℝ) → ℝ≥0 := fun n w ↦ (w n).toNNReal
    IdentDistrib (fun g k ↦ lukasiewiczWalk g k)
      (fun w k ↦ (TauCeti.Probability.renewalCountNat T (lukaRate α p k) w : ℤ) - (k : ℤ))
      (poissonErdosRenyi α p) P' := by
  intro P' T
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦ (measurable_pi_apply n).real_toNNReal
  have hT_indep : iIndepFun T P' :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (1 : ℝ))
      (X := fun _ (x : ℝ) ↦ x.toNNReal) fun _ ↦ measurable_real_toNNReal
  have hExp_pos : ∀ᵐ x ∂expMeasure (1 : ℝ), 0 < x := by
    have h1 : (expMeasure (1 : ℝ)) (Set.Ioi 0) = 1 := by
      have hr := TauCeti.Probability.measureReal_Ioi_expMeasure (r := (1 : ℝ)) one_pos 0
      simp only [mul_zero, neg_zero, Real.exp_zero, ite_self] at hr
      rw [← ofReal_measureReal, hr, ENNReal.ofReal_one]
    rw [ae_iff]
    change (expMeasure (1 : ℝ)) (Set.Ioi 0)ᶜ = 0
    rw [measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, h1, tsub_self]
  have hT_law : ∀ n, HasLaw (fun w ↦ (T n w : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P' := by
    intro n
    rw [NNReal.coe_one]
    have hproj : HasLaw (fun w : ℕ → ℝ ↦ w n) (expMeasure (1 : ℝ)) P' :=
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
    refine hproj.congr ?_
    have hae : ∀ᵐ w ∂P', 0 < w n :=
      ae_of_ae_map hproj.aemeasurable (by rwa [hproj.map_eq])
    filter_upwards [hae] with w hw
    exact Real.coe_toNNReal (w n) hw.le
  have hN_meas : ∀ t : ℝ≥0, Measurable (TauCeti.Probability.renewalCountNat T t) :=
    fun t ↦ TauCeti.Probability.measurable_renewalCountNat hT_meas t
  have hN_indep : HasIndepIncrements (TauCeti.Probability.renewalCountNat T) P' := by
    intro n t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S haS ih =>
      let pastFun := fun w (s : Set.Iic (t a.castSucc)) ↦
        TauCeti.Probability.renewalCountNat T s w
      let futFun := fun w (s : ℝ≥0) ↦
        TauCeti.Probability.renewalCountNat T (t a.castSucc + s) w -
          TauCeti.Probability.renewalCountNat T (t a.castSucc) w
      have hind := TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
        (r := (1 : ℝ≥0)) hT_meas hT_indep hT_law (t a.castSucc)
      let C_fut : Set (ℝ≥0 → ℕ) := {f | f (t a.succ - t a.castSucc) ∈ B a}
      let C_past : Set (Set.Iic (t a.castSucc) → ℕ) :=
        ⋂ (i : Fin n) (hi : i ∈ S),
          {g | g ⟨t i.succ, ht (Fin.succ_le_castSucc_iff.mpr (haS i hi))⟩ -
            g ⟨t i.castSucc, ht (le_trans i.castSucc_le_succ
              (Fin.succ_le_castSucc_iff.mpr (haS i hi)))⟩ ∈ B i}
      have hC_fut : MeasurableSet C_fut :=
        (measurable_pi_apply (t a.succ - t a.castSucc)) (hB a (Finset.mem_insert_self a S))
      have hC_past : MeasurableSet C_past :=
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ by
          let u : Set.Iic (t a.castSucc) := ⟨t i.succ, ht (Fin.succ_le_castSucc_iff.mpr (haS i hi))⟩
          let v : Set.Iic (t a.castSucc) :=
            ⟨t i.castSucc, ht (le_trans i.castSucc_le_succ
              (Fin.succ_le_castSucc_iff.mpr (haS i hi)))⟩
          have hsub : Measurable (fun g : Set.Iic (t a.castSucc) → ℕ ↦ g u - g v) := by
            change Measurable
              ((fun p : ℕ × ℕ ↦ p.1 - p.2) ∘ fun (g : Set.Iic (t a.castSucc) → ℕ) ↦ (g u, g v))
            exact (measurable_of_countable _).comp
              ((measurable_pi_apply u).prodMk (measurable_pi_apply v))
          exact hsub (hB i (Finset.mem_insert_of_mem hi))
      have h_eq_fut : (fun w ↦ TauCeti.Probability.renewalCountNat T (t a.succ) w -
            TauCeti.Probability.renewalCountNat T (t a.castSucc) w) ⁻¹' B a =
          futFun ⁻¹' C_fut := by
        ext w; simp [futFun, C_fut, add_tsub_cancel_of_le (ht a.castSucc_le_succ)]
      have h_eq_past : (⋂ i ∈ S, (fun w ↦ TauCeti.Probability.renewalCountNat T (t i.succ) w -
            TauCeti.Probability.renewalCountNat T (t i.castSucc) w) ⁻¹' B i) =
          pastFun ⁻¹' C_past := by
        ext w; simp [pastFun, C_past]
      rw [Finset.set_biInter_insert, Finset.prod_insert fun h ↦ lt_irrefl a (haS a h),
        ← ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi), h_eq_fut, h_eq_past]
      exact hind.measure_inter_preimage_eq_mul C_fut C_past hC_fut hC_past
  have hN_law : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun w ↦ TauCeti.Probability.renewalCountNat T t w -
          TauCeti.Probability.renewalCountNat T s w)
        (ProbabilityTheory.poissonMeasure (t - s)) P' := by
    intro s t hst
    have h := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure
      (r := (1 : ℝ≥0)) hT_meas hT_indep hT_law s (t - s)
    simpa [add_tsub_cancel_of_le hst, one_mul] using h
  have hN_zero : ∀ᵐ w ∂P', TauCeti.Probability.renewalCountNat T 0 w = 0 := by
    have hproj0 : HasLaw (fun w : ℕ → ℝ ↦ w 0) (expMeasure (1 : ℝ)) P' :=
      ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
    have hae0 : ∀ᵐ w ∂P', 0 < w 0 :=
      ae_of_ae_map hproj0.aemeasurable (by rwa [hproj0.map_eq])
    filter_upwards [hae0] with w hw
    by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n w) atTop atTop
    · rw [TauCeti.Probability.renewalCountNat_eq_iff hω]
      refine ⟨by rw [TauCeti.Probability.arrival_zero], ?_⟩
      simpa [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero, T] using hw
    · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto T hω 0
  exact identDistrib_lukasiewiczWalk_of_poissonProcess_ae hN_meas hN_indep hN_law hN_zero
    (ae_of_all _ (TauCeti.Probability.monotone_renewalCountNat T)) α p

end Papers.arxiv_2211_01828
