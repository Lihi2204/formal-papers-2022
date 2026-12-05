module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.UnitInterval

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Synchronous Discrete-Time Frog Model on Finite Graphs

This module formalizes the synchronous discrete-time frog model on finite rooted graphs
(`arXiv:2210.04968v1`), defining the one-step walk transition measure, independent vertex-time
stack measure, synchronous state evolution, visited vertex set and count $V_\infty$, Abelian
reachability characterization, measurability, almost-sure finite extinction for $p < 1$, and
almost-sure full graph coverage for $p = 1$.

## Main declarations

- `Papers.arxiv_2210_04968.frogStepMeasure`: uniform neighbor transition law on a finite graph,
  defaulting to a Dirac mass at isolated vertices so it is always a probability measure.
- `Papers.arxiv_2210_04968.frogLocalStepMeasure`, `Papers.arxiv_2210_04968.frogWalkMeasure`:
  one-step survival-and-jump law and independent vertex-time stack measure.
- `Papers.arxiv_2210_04968.frogSyncState`, `Papers.arxiv_2210_04968.frogSyncVisited`,
  `Papers.arxiv_2210_04968.frogVisitedInfty`, `Papers.arxiv_2210_04968.IsFrogReachable`:
  synchronous frog model dynamics, total number of visited vertices $V_\infty$, and Abelian
  reachability characterization.

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 1 (Definition of $V_\infty$): `frogStepMeasure`, `frogWalkMeasure`, `frogSyncState`,
    `frogSyncVisited`, `frogVisitedInfty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04968

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ENNReal

/-- A function into `ℕ` is measurable whenever all upper level sets `{x | n ≤ f x}` are
measurable. -/
theorem measurable_nat_of_ge {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (h : ∀ n : ℕ, MeasurableSet {x | n ≤ f x}) : Measurable f := by
  refine measurable_to_nat fun y ↦ ?_
  have heq : f ⁻¹' {f y} = {x | f y ≤ f x} \ {x | f y + 1 ≤ f x} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [heq]; exact (h (f y)).diff (h (f y + 1))

/-- Measurability of the pointwise `sSup` of a uniformly bounded sequence of measurable `ℕ`-valued
functions. -/
theorem measurable_nat_sSup_range {α : Type*} [MeasurableSpace α] {g : ℕ → α → ℕ}
    (N : ℕ) (hg_bdd : ∀ t x, g t x ≤ N) (hg_meas : ∀ t, Measurable (g t)) :
    Measurable fun x ↦ sSup (Set.range fun t : ℕ ↦ g t x) := by
  refine measurable_nat_of_ge fun n ↦ ?_
  have hset : {x | n ≤ sSup (Set.range fun t : ℕ ↦ g t x)} = ⋃ t : ℕ, {x | n ≤ g t x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    have hbdd : BddAbove (Set.range fun t : ℕ ↦ g t x) :=
      ⟨N, by rintro _ ⟨t, rfl⟩; exact hg_bdd t x⟩
    refine ⟨fun hn ↦ ?_, fun ⟨t, ht⟩ ↦ ht.trans (le_csSup hbdd ⟨t, rfl⟩)⟩
    obtain ⟨t, ht⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
    exact ⟨t, by simpa [ht] using hn⟩
  rw [hset]; exact MeasurableSet.iUnion fun t ↦ (hg_meas t) measurableSet_Ici

/-- Borel–Cantelli block lemma on `Measure.infinitePi`: any measurable event `S` of positive
probability occurs simultaneously across a contiguous block of length `N` almost surely. -/
theorem ae_exists_block_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {S : Set α} (hS : MeasurableSet S)
    (hS_pos : 0 < μ S) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      ∃ b : ℕ, ∀ r ∈ Finset.range N, ξ (b * N + r) ∈ S := by
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  let idx : ℕ → Fin N → ℕ := fun b r ↦ b * N + r
  let block : ℕ → (ℕ → α) → (Fin N → α) := fun b ξ r ↦ ξ (idx b r)
  let blockSet : Set (Fin N → α) := Set.univ.pi fun _ ↦ S
  have hblock_meas : MeasurableSet blockSet := MeasurableSet.univ_pi fun _ ↦ hS
  let E : ℕ → Set (ℕ → α) := fun b ↦ block b ⁻¹' blockSet
  have hE_meas : ∀ b, MeasurableSet (E b) := fun b ↦
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (idx b r)) hblock_meas
  let μN : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ μ
  have hblock_prob : μN blockSet = μ S ^ N := by
    change (Measure.pi fun _ : Fin N ↦ μ) (Set.univ.pi fun _ ↦ S) = μ S ^ N
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hE_prob : ∀ b, P (E b) = μ S ^ N := fun b ↦ by
    have hinj : Function.Injective (idx b) := fun r₁ r₂ h ↦
      Fin.ext (Nat.add_left_cancel h)
    have hmap := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ) hinj
    have hev : P.map (block b) = μN := by
      change (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ξ r ↦ ξ (idx b r)) =
        Measure.pi fun _ : Fin N ↦ μ
      rw [hmap, Measure.infinitePi_eq_pi]
    have hbm : Measurable (block b) := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _
    rw [show E b = block b ⁻¹' blockSet from rfl, ← Measure.map_apply hbm hblock_meas, hev,
      hblock_prob]
  let δ : ℝ≥0∞ := μ S ^ N
  have hδ_pos : 0 < δ := ENNReal.pow_pos hS_pos N
  have hblocks_eq : ∀ B : ℕ, P (⋂ b ∈ Finset.range B, (E b)ᶜ) = (1 - δ) ^ B := fun B ↦ by
    let e : (Fin B × Fin N) → ℕ := fun p ↦ p.1.1 * N + p.2.1
    have he_inj : Function.Injective e := fun ⟨⟨b₁, hb₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨b₂, hb₂⟩, ⟨r₂, hr₂⟩⟩ h ↦ by
      dsimp only [e] at h
      have hdiv := congrArg (· / N) h
      have hb : b₁ = b₂ := by
        simpa [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hr₁,
          Nat.div_eq_of_lt hr₂] using hdiv
      have hr : r₁ = r₂ := by subst hb; exact Nat.add_left_cancel h
      ext <;> simp [hb, hr]
    let split : (ℕ → α) → (Fin B → Fin N → α) := fun ξ b r ↦ ξ (e (b, r))
    have hsplit_meas : Measurable split :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hsplit_law : P.map split = Measure.pi fun _ : Fin B ↦ μN := by
      let flat : (ℕ → α) → (Fin B × Fin N → α) := fun ξ p ↦ ξ (e p)
      have hflat : P.map flat = Measure.infinitePi fun _ : Fin B × Fin N ↦ μ :=
        Measure.map_infinitePi_infinitePi_of_inj he_inj
      have hflat_m : Measurable flat := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hcomp : split = ⇑(MeasurableEquiv.curry (Fin B) (Fin N) α) ∘ flat := rfl
      have hcurry := Measure.infinitePi_map_curry (fun (_ : Fin B) (_ : Fin N) ↦ μ)
      rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hflat_m, hflat, hcurry,
        Measure.infinitePi_eq_pi]
      congr 1; funext _; exact Measure.infinitePi_eq_pi _
    have hpre : (⋂ b ∈ Finset.range B, (E b)ᶜ) =
        split ⁻¹' Set.univ.pi (fun _ : Fin B ↦ blockSetᶜ) := by
      ext ξ
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, E, block, Set.mem_preimage,
        Set.mem_univ_pi, split, e]
      exact ⟨fun h b ↦ h b.1 b.2, fun h b hb ↦ h ⟨b, hb⟩⟩
    rw [hpre, ← Measure.map_apply hsplit_meas (MeasurableSet.univ_pi fun _ ↦ hblock_meas.compl),
      hsplit_law, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      measure_compl hblock_meas (measure_ne_top _ _), measure_univ, hblock_prob]
  have hmiss_zero : P (⋂ b : ℕ, (E b)ᶜ) = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.sub_lt_self (by norm_num) (by norm_num) hδ_pos.ne')) fun B ↦ ?_) bot_le
    calc
      P (⋂ b : ℕ, (E b)ᶜ) ≤ P (⋂ b ∈ Finset.range B, (E b)ᶜ) :=
        measure_mono (Set.subset_iInter₂ fun b _ ↦ Set.iInter_subset _ b)
      _ = (1 - δ) ^ B := hblocks_eq B
  rw [ae_iff]
  have hcompl : {ξ : ℕ → α | ¬ ∃ b : ℕ, ∀ r ∈ Finset.range N, ξ (b * N + r) ∈ S} =
      ⋂ b : ℕ, (E b)ᶜ := by
    ext ξ
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, Set.mem_iInter, Set.mem_compl_iff, E,
      Set.mem_preimage, block, blockSet, Set.mem_univ_pi, idx]
    constructor
    · intro h b
      obtain ⟨r, hr, hrS⟩ := h b
      exact ⟨⟨r, Finset.mem_range.mp hr⟩, hrS⟩
    · intro h b
      obtain ⟨r, hrS⟩ := h b
      exact ⟨r.1, Finset.mem_range.mpr r.2, hrS⟩
  rw [hcompl, hmiss_zero]

section StepAndWalkMeasures

variable {V : Type*}

/-- One-step simple random walk distribution from vertex `v` on a graph `G`: uniform on
`G.neighborSet v` whenever `v` has at least one neighbor, and `Measure.dirac v` at an isolated
vertex so that the transition kernel is always a probability measure. -/
noncomputable def frogStepMeasure [MeasurableSpace V] (G : SimpleGraph V) (v : V) : Measure V := by
  classical
  exact if (G.neighborSet v).Nonempty then uniformOn (G.neighborSet v) else Measure.dirac v

theorem frogStepMeasure_eq_uniformOn_of_nonempty [MeasurableSpace V] {G : SimpleGraph V} {v : V}
    (hv : (G.neighborSet v).Nonempty) :
    frogStepMeasure G v = uniformOn (G.neighborSet v) := by
  classical
  simp [frogStepMeasure, hv]

theorem frogStepMeasure_eq_dirac_of_isIsolated [MeasurableSpace V] {G : SimpleGraph V} {v : V}
    (hv : G.IsIsolated v) :
    frogStepMeasure G v = Measure.dirac v := by
  classical
  have hne : ¬ (G.neighborSet v).Nonempty := by simpa using hv
  simp [frogStepMeasure, hne]

theorem frogStepMeasure_eq_uniformOn [Nontrivial V] [Finite V] [MeasurableSpace V]
    {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    frogStepMeasure G v = uniformOn (G.neighborSet v) := by
  have : Fintype V := Fintype.ofFinite V; classical
  refine frogStepMeasure_eq_uniformOn_of_nonempty ?_
  rw [← SimpleGraph.degree_pos_iff_nonempty]; exact hG.preconnected.degree_pos_of_nontrivial v

instance isProbabilityMeasure_frogStepMeasure [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v : V) :
    IsProbabilityMeasure (frogStepMeasure G v) := by
  by_cases hv : (G.neighborSet v).Nonempty
  · rw [frogStepMeasure_eq_uniformOn_of_nonempty hv]
    exact isProbabilityMeasure_uniformOn (Set.toFinite _) hv
  · rw [frogStepMeasure_eq_dirac_of_isIsolated (by simpa using hv)]; infer_instance

theorem frogStepMeasure_apply_singleton_of_nonempty [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hv : (G.neighborSet v).Nonempty) (w : V) :
    frogStepMeasure G v {w} = if G.Adj v w then ((G.neighborSet v).ncard : ℝ≥0∞)⁻¹ else 0 := by
  have : Fintype V := Fintype.ofFinite V; classical
  rw [frogStepMeasure_eq_uniformOn_of_nonempty hv, ← SimpleGraph.coe_neighborFinset G v,
    Finset.uniformOn_coe_finset_apply_singleton, Set.ncard_coe_finset]
  simp [SimpleGraph.mem_neighborFinset]

theorem frogStepMeasure_real_singleton [Nontrivial V] [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (v w : V) :
    (frogStepMeasure G v).real {w} =
      if G.Adj v w then ((G.neighborSet v).ncard : ℝ)⁻¹ else 0 := by
  have : Fintype V := Fintype.ofFinite V; classical
  have hv : (G.neighborSet v).Nonempty := by
    rw [← SimpleGraph.degree_pos_iff_nonempty]; exact hG.preconnected.degree_pos_of_nontrivial v
  rw [measureReal_def, frogStepMeasure_apply_singleton_of_nonempty hv w]
  by_cases hvw : G.Adj v w <;> simp [hvw]

theorem frogStepMeasure_real_finset_of_nonempty [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)]
    (hv : (G.neighborFinset v).Nonempty) (s : Finset V) :
    (frogStepMeasure G v).real (s : Set V) =
      ((s ∩ G.neighborFinset v).card : ℝ) / (G.degree v : ℝ) := by
  have hv' : (G.neighborSet v).Nonempty := by simpa using hv
  rw [frogStepMeasure_eq_uniformOn_of_nonempty hv', ← SimpleGraph.coe_neighborFinset G v,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, measureReal_def, Measure.uniformOfFinset_apply,
    SimpleGraph.card_neighborFinset_eq_degree, ENNReal.toReal_div]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem frogStepMeasure_completeGraph_real_singleton (n : ℕ) (hn : 1 ≤ n) (v w : Fin (n + 1)) :
    (frogStepMeasure (⊤ : SimpleGraph (Fin (n + 1))) v).real {w} =
      if v = w then 0 else (n : ℝ)⁻¹ := by
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_succ hn)
  rw [frogStepMeasure_real_singleton SimpleGraph.connected_top v w]
  have hncard : ((⊤ : SimpleGraph (Fin (n + 1))).neighborSet v).ncard = n := by
    rw [SimpleGraph.ncard_neighborSet, SimpleGraph.degree, SimpleGraph.neighborFinset_top,
      Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  rw [hncard]; by_cases hvw : v = w <;> simp [hvw, SimpleGraph.top_adj]

theorem frogStepMeasure_mem_neighborSet_ae [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {v : V} (hv : (G.neighborSet v).Nonempty) :
    ∀ᵐ w ∂frogStepMeasure G v, w ∈ G.neighborSet v := by
  rw [ae_iff, frogStepMeasure_eq_uniformOn_of_nonempty hv,
    uniformOn_eq_zero_iff (Set.toFinite _)]
  ext a; simp

/-- Joint one-step law for an active particle: a survival coin flip of parameter `p` together with
an independent neighbor choice from each vertex `w : V`. -/
noncomputable def frogLocalStepMeasure [Fintype V] [MeasurableSpace V] (G : SimpleGraph V)
    (p : unitInterval) : Measure (Bool × (V → V)) :=
  (bernoulliMeasure true false p).prod (Measure.pi fun w : V ↦ frogStepMeasure G w)

theorem frogLocalStepMeasure_def [Fintype V] [MeasurableSpace V] (G : SimpleGraph V)
    (p : unitInterval) :
    frogLocalStepMeasure G p =
      (bernoulliMeasure true false p).prod (Measure.pi fun w : V ↦ frogStepMeasure G w) := rfl

instance isProbabilityMeasure_frogLocalStepMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    IsProbabilityMeasure (frogLocalStepMeasure G p) := by
  rw [frogLocalStepMeasure_def]; infer_instance

theorem frogLocalStepMeasure_map_fst [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    (frogLocalStepMeasure G p).map Prod.fst = bernoulliMeasure true false p := by
  rw [frogLocalStepMeasure_def, Measure.map_fst_prod]; simp

theorem frogLocalStepMeasure_map_snd [Fintype V] [MeasurableSpace V]
    (G : SimpleGraph V) (p : unitInterval) :
    (frogLocalStepMeasure G p).map Prod.snd = Measure.pi fun w : V ↦ frogStepMeasure G w := by
  rw [frogLocalStepMeasure_def, Measure.map_snd_prod]; simp

theorem frogLocalStepMeasure_map_eval_snd [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) (w : V) :
    (frogLocalStepMeasure G p).map (fun x ↦ x.2 w) = frogStepMeasure G w := by
  have hcomp : (fun x : Bool × (V → V) ↦ x.2 w) = (Function.eval w) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), frogLocalStepMeasure_map_snd,
    (measurePreserving_eval (fun u : V ↦ frogStepMeasure G u) w).map_eq]

theorem frogLocalStepMeasure_prod_event [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) (b : Bool) (u : V)
    (S : Set V) :
    (frogLocalStepMeasure G p) {x : Bool × (V → V) | x.1 = b ∧ x.2 u ∈ S} =
      bernoulliMeasure true false p {b} * frogStepMeasure G u S := by
  have hset : {x : Bool × (V → V) | x.1 = b ∧ x.2 u ∈ S} =
      {b} ×ˢ ((Function.eval u) ⁻¹' S) := by ext x; simp
  rw [hset, frogLocalStepMeasure_def, Measure.prod_prod,
    ← Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete),
    (measurePreserving_eval (fun w : V ↦ frogStepMeasure G w) u).map_eq]

theorem frogLocalStepMeasure_real_prod_event [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) (b : Bool) (u : V)
    (S : Set V) :
    (frogLocalStepMeasure G p).real {x : Bool × (V → V) | x.1 = b ∧ x.2 u ∈ S} =
      (bernoulliMeasure true false p).real {b} * (frogStepMeasure G u).real S := by
  simp [measureReal_def, frogLocalStepMeasure_prod_event, ENNReal.toReal_mul]

/-- Independent stack measure assigning to each vertex-particle `u : V` and each local step
`m : ℕ` an independent survival-and-jump draw from `frogLocalStepMeasure G p`. -/
noncomputable def frogWalkMeasure [Fintype V] [MeasurableSpace V] (G : SimpleGraph V)
    (p : unitInterval) : Measure (V → ℕ → Bool × (V → V)) :=
  Measure.infinitePi fun _ : V ↦ Measure.infinitePi fun _ : ℕ ↦ frogLocalStepMeasure G p

theorem frogWalkMeasure_def [Fintype V] [MeasurableSpace V] (G : SimpleGraph V)
    (p : unitInterval) :
    frogWalkMeasure G p =
      Measure.infinitePi fun _ : V ↦ Measure.infinitePi fun _ : ℕ ↦ frogLocalStepMeasure G p :=
  rfl

instance isProbabilityMeasure_frogWalkMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    IsProbabilityMeasure (frogWalkMeasure G p) := by
  rw [frogWalkMeasure_def]; infer_instance

theorem hasLaw_coord_frogWalkMeasure [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : unitInterval) (u : V) (m : ℕ) :
    HasLaw (fun ω : V → ℕ → Bool × (V → V) ↦ ω u m) (frogLocalStepMeasure G p)
      (frogWalkMeasure G p) where
  aemeasurable := ((measurable_pi_apply m).comp (measurable_pi_apply u)).aemeasurable
  map_eq := by
    have hcomp : (fun ω : V → ℕ → Bool × (V → V) ↦ ω u m) =
        (fun f : ℕ → Bool × (V → V) ↦ f m) ∘ (fun ω : V → ℕ → Bool × (V → V) ↦ ω u) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply m) (measurable_pi_apply u),
      frogWalkMeasure_def, (measurePreserving_eval_infinitePi _ u).map_eq,
      (measurePreserving_eval_infinitePi _ m).map_eq]

theorem iIndepFun_coord_frogWalkMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : unitInterval) :
    iIndepFun (fun (um : V × ℕ) (ω : V → ℕ → Bool × (V → V)) ↦ ω um.1 um.2)
      (frogWalkMeasure G p) := by
  rw [frogWalkMeasure_def]
  exact iIndepFun_uncurry_infinitePi'
    (fun (_ : V) (_ : ℕ) ↦ frogLocalStepMeasure G p) (fun _ _ ↦ measurable_id)

theorem ae_exists_surv_false_frogWalkMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂frogWalkMeasure G p, ∀ u : V, ∃ m : ℕ, (ω u m).1 = false := by
  have hp_lt : ((unitInterval.toNNReal p : NNReal) : ℝ≥0∞) < 1 :=
    ENNReal.coe_lt_one_iff.mpr
      (NNReal.coe_lt_one.mp (by simpa [unitInterval.coe_toNNReal] using hp))
  have hsingle : ∀ u : V,
      frogWalkMeasure G p {ω : V → ℕ → Bool × (V → V) | ∀ m : ℕ, (ω u m).1 = true} = 0 := by
    intro u
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt) fun M ↦ ?_) bot_le
    have hsub : {ω : V → ℕ → Bool × (V → V) | ∀ m : ℕ, (ω u m).1 = true} ⊆ (Function.eval u) ⁻¹'
        (Set.pi (Finset.range M : Set ℕ) fun _ ↦ {x : Bool × (V → V) | x.1 = true}) :=
      fun _ hω m _ ↦ hω m
    have hprob : frogLocalStepMeasure G p {x : Bool × (V → V) | x.1 = true} =
        ((unitInterval.toNNReal p : NNReal) : ℝ≥0∞) := by
      have hset : {x : Bool × (V → V) | x.1 = true} =
          {x : Bool × (V → V) | x.1 = true ∧ x.2 u ∈ Set.univ} := by ext x; simp
      rw [hset, frogLocalStepMeasure_prod_event, measure_univ, mul_one,
        bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton true) rfl (by simp)]
    calc
      frogWalkMeasure G p {ω | ∀ m : ℕ, (ω u m).1 = true}
          ≤ frogWalkMeasure G p ((Function.eval u) ⁻¹' (Set.pi (Finset.range M : Set ℕ)
              fun _ ↦ {x : Bool × (V → V) | x.1 = true})) := measure_mono hsub
      _ = (Measure.infinitePi fun _ : ℕ ↦ frogLocalStepMeasure G p)
            (Set.pi (Finset.range M : Set ℕ) fun _ ↦ {x : Bool × (V → V) | x.1 = true}) := by
          rw [frogWalkMeasure_def, ← Measure.map_apply (by fun_prop)
            (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete),
            (measurePreserving_eval_infinitePi _ u).map_eq]
      _ = ((unitInterval.toNNReal p : NNReal) : ℝ≥0∞) ^ M := by
          rw [Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete, hprob]
          simp [Finset.prod_const, Finset.card_range]
  rw [ae_iff]
  have hcompl : {ω : V → ℕ → Bool × (V → V) | ¬ ∀ u : V, ∃ m : ℕ, (ω u m).1 = false} =
      ⋃ u : V, {ω : V → ℕ → Bool × (V → V) | ∀ m : ℕ, (ω u m).1 = true} := by ext ω; simp
  rw [hcompl, measure_iUnion_null hsingle]

end StepAndWalkMeasures

section SynchronousFrogModel

variable {V : Type*}

/-- Whether the particle starting at `u` is still alive after `m` steps of its own stack `ω`. -/
def frogParticleAlive (ω : V → ℕ → Bool × (V → V)) (u : V) : ℕ → Bool
  | 0 => true
  | m + 1 => frogParticleAlive ω u m && (ω u m).1

@[simp, grind =]
theorem frogParticleAlive_zero (ω : V → ℕ → Bool × (V → V)) (u : V) :
    frogParticleAlive ω u 0 = true := rfl

@[simp, grind =]
theorem frogParticleAlive_succ (ω : V → ℕ → Bool × (V → V)) (u : V) (m : ℕ) :
    frogParticleAlive ω u (m + 1) = (frogParticleAlive ω u m && (ω u m).1) := rfl

theorem frogParticleAlive_anti {ω : V → ℕ → Bool × (V → V)} {u : V} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (h2 : frogParticleAlive ω u m₂ = true) : frogParticleAlive ω u m₁ = true := by
  induction h with
  | refl => exact h2
  | step _ ih => simp only [frogParticleAlive_succ, Bool.and_eq_true] at h2; exact ih h2.1

theorem frogParticleAlive_congr_of_lt {ω₁ ω₂ : V → ℕ → Bool × (V → V)} {u : V} {m : ℕ}
    (h : ∀ j < m, ω₁ u j = ω₂ u j) : frogParticleAlive ω₁ u m = frogParticleAlive ω₂ u m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [frogParticleAlive_succ]
      rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

/-- Position of the particle starting at `u` after `m` steps of its own stack `ω`, freezing once it
dies. -/
def frogParticlePos (ω : V → ℕ → Bool × (V → V)) (u : V) : ℕ → V
  | 0 => u
  | m + 1 =>
    if frogParticleAlive ω u m && (ω u m).1 then (ω u m).2 (frogParticlePos ω u m)
    else frogParticlePos ω u m

@[simp, grind =]
theorem frogParticlePos_zero (ω : V → ℕ → Bool × (V → V)) (u : V) :
    frogParticlePos ω u 0 = u := rfl

@[simp, grind =]
theorem frogParticlePos_succ (ω : V → ℕ → Bool × (V → V)) (u : V) (m : ℕ) :
    frogParticlePos ω u (m + 1) =
      if frogParticleAlive ω u m && (ω u m).1 then (ω u m).2 (frogParticlePos ω u m)
      else frogParticlePos ω u m := rfl

theorem frogParticlePos_congr_of_lt {ω₁ ω₂ : V → ℕ → Bool × (V → V)} {u : V} {m : ℕ}
    (h : ∀ j < m, ω₁ u j = ω₂ u j) : frogParticlePos ω₁ u m = frogParticlePos ω₂ u m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [frogParticlePos_succ]
      rw [frogParticleAlive_congr_of_lt (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        h m (Nat.lt_succ_self m), ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

variable [Fintype V] [DecidableEq V]

/-- One synchronous discrete-time transition of the frog model state `(visited, activeClock)`. -/
def frogSyncStep (ω : V → ℕ → Bool × (V → V)) (st : Finset V × (V → Option ℕ)) :
    Finset V × (V → Option ℕ) :=
  let nextPosOf : V → Option V := fun u ↦
    match st.2 u with
    | none => none
    | some m => if (ω u m).1 then some ((ω u m).2 (frogParticlePos ω u m)) else none
  let hits : Finset V := Finset.univ.biUnion fun u ↦ (nextPosOf u).toFinset
  (st.1 ∪ hits, fun w ↦
    match st.2 w with
    | some m => if (ω w m).1 then some (m + 1) else none
    | none => if w ∉ st.1 ∧ w ∈ hits then some 0 else none)

/-- State `(visited, activeClock)` of the synchronous frog model at discrete time `t`, starting
with one active particle at `v₀` and one inactive particle at every other vertex. -/
def frogSyncState (v₀ : V) (ω : V → ℕ → Bool × (V → V)) : ℕ → Finset V × (V → Option ℕ)
  | 0 => ({v₀}, fun u ↦ if u = v₀ then some 0 else none)
  | t + 1 => frogSyncStep ω (frogSyncState v₀ ω t)

@[simp, grind =]
theorem frogSyncState_zero (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    frogSyncState v₀ ω 0 = ({v₀}, fun u ↦ if u = v₀ then some 0 else none) := rfl

@[simp, grind =]
theorem frogSyncState_succ (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    frogSyncState v₀ ω (t + 1) = frogSyncStep ω (frogSyncState v₀ ω t) := rfl

/-- The finite set of vertices visited by at least one active particle by time `t`. -/
def frogSyncVisited (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) : Finset V :=
  (frogSyncState v₀ ω t).1

@[simp, grind =]
theorem frogSyncVisited_apply (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    frogSyncVisited v₀ ω t = (frogSyncState v₀ ω t).1 := rfl

@[simp, grind =]
theorem frogSyncVisited_zero (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    frogSyncVisited v₀ ω 0 = {v₀} := rfl

/-- Number of vertices visited by time `t` in the synchronous frog model. -/
def frogSyncVisitedCount (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) : ℕ :=
  (frogSyncVisited v₀ ω t).card

@[simp, grind =]
theorem frogSyncVisitedCount_apply (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    frogSyncVisitedCount v₀ ω t = (frogSyncVisited v₀ ω t).card := rfl

/-- Total number of vertices $V_\infty$ ever visited in the synchronous frog model. -/
noncomputable def frogVisitedInfty (v₀ : V) (ω : V → ℕ → Bool × (V → V)) : ℕ :=
  sSup (Set.range fun t : ℕ ↦ frogSyncVisitedCount v₀ ω t)

theorem frogVisitedInfty_def (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    frogVisitedInfty v₀ ω = sSup (Set.range fun t : ℕ ↦ frogSyncVisitedCount v₀ ω t) := rfl

theorem frogSyncVisited_subset_succ (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    frogSyncVisited v₀ ω t ⊆ frogSyncVisited v₀ ω (t + 1) := by
  simp [frogSyncVisited, frogSyncState_succ, frogSyncStep]

theorem frogSyncVisited_mono (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    Monotone (frogSyncVisited v₀ ω) :=
  monotone_nat_of_le_succ fun t ↦ frogSyncVisited_subset_succ v₀ ω t

theorem frogSyncVisitedCount_mono (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    Monotone (frogSyncVisitedCount v₀ ω) :=
  fun _ _ h ↦ Finset.card_le_card (frogSyncVisited_mono v₀ ω h)

theorem root_mem_frogSyncVisited (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    v₀ ∈ frogSyncVisited v₀ ω t :=
  frogSyncVisited_mono v₀ ω (Nat.zero_le t) (by simp)

theorem frogSyncVisitedCount_pos (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    1 ≤ frogSyncVisitedCount v₀ ω t :=
  Finset.card_pos.mpr ⟨v₀, root_mem_frogSyncVisited v₀ ω t⟩

theorem frogSyncVisitedCount_le_card (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    frogSyncVisitedCount v₀ ω t ≤ Fintype.card V :=
  Finset.card_le_univ _

theorem frogVisitedInfty_le_card (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    frogVisitedInfty v₀ ω ≤ Fintype.card V :=
  csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ frogSyncVisitedCount_le_card v₀ ω t

theorem frogSyncVisitedCount_le_frogVisitedInfty (v₀ : V) (ω : V → ℕ → Bool × (V → V)) (t : ℕ) :
    frogSyncVisitedCount v₀ ω t ≤ frogVisitedInfty v₀ ω :=
  le_csSup ⟨Fintype.card V, fun _ ⟨s, hs⟩ ↦ hs ▸ frogSyncVisitedCount_le_card v₀ ω s⟩ ⟨t, rfl⟩

theorem frogVisitedInfty_pos (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    1 ≤ frogVisitedInfty v₀ ω :=
  (frogSyncVisitedCount_pos v₀ ω 0).trans (frogSyncVisitedCount_le_frogVisitedInfty v₀ ω 0)

theorem mem_frogSyncVisited_of_active {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t : ℕ} {u : V}
    {m : ℕ} (h : (frogSyncState v₀ ω t).2 u = some m) :
    u ∈ frogSyncVisited v₀ ω t := by
  induction t generalizing u m with
  | zero => simp only [frogSyncState_zero] at h; split_ifs at h with hu; simp [hu]
  | succ t ih =>
      simp only [frogSyncState_succ, frogSyncStep] at h
      cases hprev : (frogSyncState v₀ ω t).2 u with
      | some k => exact frogSyncVisited_subset_succ v₀ ω t (ih hprev)
      | none => rw [hprev] at h; split_ifs at h with hh; exact Finset.mem_union_right _ hh.2

theorem frogParticleAlive_of_active {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t : ℕ} {u : V} {m : ℕ}
    (h : (frogSyncState v₀ ω t).2 u = some m) : frogParticleAlive ω u m = true := by
  induction t generalizing u m with
  | zero => simp only [frogSyncState_zero] at h; split_ifs at h; cases h; simp
  | succ t ih =>
      simp only [frogSyncState_succ, frogSyncStep] at h
      cases hprev : (frogSyncState v₀ ω t).2 u with
      | some k =>
          simp only [hprev] at h
          by_cases hsurv : (ω u k).1 = true
          · simp only [hsurv, ↓reduceIte, Option.some.injEq] at h; subst h
            simp [ih hprev, hsurv]
          · simp [hsurv] at h
      | none => rw [hprev] at h; split_ifs at h; cases h; simp

theorem active_le_time {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t : ℕ} {u : V} {m : ℕ}
    (h : (frogSyncState v₀ ω t).2 u = some m) : m ≤ t := by
  induction t generalizing u m with
  | zero => simp only [frogSyncState_zero] at h; split_ifs at h; cases h; exact le_rfl
  | succ t ih =>
      simp only [frogSyncState_succ, frogSyncStep] at h
      cases hprev : (frogSyncState v₀ ω t).2 u with
      | some k =>
          simp only [hprev] at h
          by_cases hsurv : (ω u k).1 = true
          · simp only [hsurv, ↓reduceIte, Option.some.injEq] at h; subst h
            exact Nat.succ_le_succ (ih hprev)
          · simp [hsurv] at h
      | none => rw [hprev] at h; split_ifs at h; cases h; exact Nat.zero_le _

theorem frogSyncState_congr_of_lt {v₀ : V} {ω₁ ω₂ : V → ℕ → Bool × (V → V)} {t : ℕ}
    (h : ∀ u : V, ∀ m < t, ω₁ u m = ω₂ u m) :
    frogSyncState v₀ ω₁ t = frogSyncState v₀ ω₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hst : frogSyncState v₀ ω₁ t = frogSyncState v₀ ω₂ t :=
        ih fun u m hm ↦ h u m (Nat.lt_succ_of_lt hm)
      have hvis : (frogSyncState v₀ ω₁ t).1 = (frogSyncState v₀ ω₂ t).1 := congrArg Prod.fst hst
      have hnext : ∀ u : V,
          (match (frogSyncState v₀ ω₁ t).2 u with
          | none => none
          | some m => if (ω₁ u m).1 then some ((ω₁ u m).2 (frogParticlePos ω₁ u m)) else none) =
          (match (frogSyncState v₀ ω₂ t).2 u with
          | none => none
          | some m =>
            if (ω₂ u m).1 then some ((ω₂ u m).2 (frogParticlePos ω₂ u m)) else none) := by
        intro u
        cases hact : (frogSyncState v₀ ω₁ t).2 u with
        | none => simp [show (frogSyncState v₀ ω₂ t).2 u = none from hst ▸ hact]
        | some m =>
            have hm := active_le_time hact
            have hpos := frogParticlePos_congr_of_lt (ω₁ := ω₁) (ω₂ := ω₂)
              fun j hj ↦ h u j (lt_of_lt_of_le hj (Nat.lt_succ_of_le hm))
            have hpos' : frogParticlePos ω₁ u m = frogParticlePos ω₂ u m :=
              frogParticlePos_congr_of_lt (ω₁ := ω₁) (ω₂ := ω₂)
                fun j hj ↦ h u j (lt_of_lt_of_le hj (by omega))
            rw [show (frogSyncState v₀ ω₂ t).2 u = some m from hst ▸ hact]
            dsimp only
            rw [h u m (Nat.lt_succ_of_le hm), hpos']
      have hhits : (Finset.univ.biUnion fun u ↦ (match (frogSyncState v₀ ω₁ t).2 u with
          | none => none
          | some m =>
            if (ω₁ u m).1 then some ((ω₁ u m).2 (frogParticlePos ω₁ u m)) else none).toFinset) =
          Finset.univ.biUnion fun u ↦ (match (frogSyncState v₀ ω₂ t).2 u with
          | none => none
          | some m =>
            if (ω₂ u m).1 then some ((ω₂ u m).2 (frogParticlePos ω₂ u m)) else none).toFinset :=
        Finset.biUnion_congr rfl fun u _ ↦ congrArg Option.toFinset (hnext u)
      refine Prod.ext ?_ (funext fun w ↦ ?_)
      · change (frogSyncState v₀ ω₁ t).1 ∪ _ = (frogSyncState v₀ ω₂ t).1 ∪ _
        rw [hvis, hhits]
      · dsimp only [frogSyncState_succ, frogSyncStep]
        rw [hhits, hvis]
        cases hw : (frogSyncState v₀ ω₁ t).2 w with
        | none => simp [show (frogSyncState v₀ ω₂ t).2 w = none from hst ▸ hw]
        | some m =>
            have hm := active_le_time hw
            rw [show (frogSyncState v₀ ω₂ t).2 w = some m from hst ▸ hw]
            dsimp only
            rw [h w m (Nat.lt_succ_of_le hm)]

theorem frogSyncState_succ_of_no_active {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t : ℕ}
    (h : ∀ u : V, (frogSyncState v₀ ω t).2 u = none) :
    frogSyncState v₀ ω (t + 1) = frogSyncState v₀ ω t := by
  simp only [frogSyncState_succ, frogSyncStep, h]
  exact Prod.ext (by simp) (funext fun w ↦ by simp [h w])

theorem frogSyncState_eq_of_no_active {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t s : ℕ}
    (h : ∀ u : V, (frogSyncState v₀ ω t).2 u = none) (hts : t ≤ s) :
    frogSyncState v₀ ω s = frogSyncState v₀ ω t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, frogSyncState_succ_of_no_active
        (fun u ↦ by rw [ih (Nat.le_add_right _ _), h u])]
      exact ih (Nat.le_add_right _ _)

theorem frogVisitedInfty_eq_of_no_active {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t : ℕ}
    (h : ∀ u : V, (frogSyncState v₀ ω t).2 u = none) :
    frogVisitedInfty v₀ ω = frogSyncVisitedCount v₀ ω t := by
  refine le_antisymm ?_ (frogSyncVisitedCount_le_frogVisitedInfty v₀ ω t)
  refine csSup_le (Set.range_nonempty _) fun _ ⟨s, hs⟩ ↦ hs ▸ ?_
  rcases le_total s t with hst | hts
  · exact frogSyncVisitedCount_mono v₀ ω hst
  · simp [frogSyncVisitedCount, frogSyncVisited, frogSyncState_eq_of_no_active h hts]

/-- Inductive Abelian reachability predicate: a vertex is reachable from `v₀` under stack `ω` if it
can be reached by following killed random walks `frogParticlePos ω u` starting at already-activated
vertices `u`. -/
inductive IsFrogReachable (ω : V → ℕ → Bool × (V → V)) (v₀ : V) : V → Prop
  | root : IsFrogReachable ω v₀ v₀
  | step {u w : V} (m : ℕ) : IsFrogReachable ω v₀ u →
      frogParticleAlive ω u m = true → frogParticlePos ω u m = w → IsFrogReachable ω v₀ w

theorem mem_frogSyncVisited_imp_isFrogReachable {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {t : ℕ}
    {w : V} (hw : w ∈ frogSyncVisited v₀ ω t) : IsFrogReachable ω v₀ w := by
  induction t generalizing w with
  | zero => simp only [frogSyncVisited_zero, Finset.mem_singleton] at hw; subst hw; exact .root
  | succ t ih =>
      simp only [frogSyncVisited_apply, frogSyncState_succ, frogSyncStep, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
      rcases hw with hw | ⟨u, hu⟩
      · exact ih hw
      · cases hact : (frogSyncState v₀ ω t).2 u with
        | none => rw [hact] at hu; simp at hu
        | some m =>
            rw [hact] at hu
            by_cases hsurv : (ω u m).1 = true
            · simp only [hsurv, ↓reduceIte, Option.mem_toFinset, Option.mem_def,
                Option.some.injEq] at hu
              have hreach_u := ih (mem_frogSyncVisited_of_active hact)
              have halive_m := frogParticleAlive_of_active hact
              exact .step (m + 1) hreach_u (by simp [halive_m, hsurv])
                (by simp [halive_m, hsurv, hu])
            · simp [hsurv] at hu

private lemma active_clock_of_first_visit {v₀ : V} {ω : V → ℕ → Bool × (V → V)} {u : V}
    {t₁ : ℕ} (ht₁ : u ∈ frogSyncVisited v₀ ω t₁)
    (hmin : ∀ s < t₁, u ∉ frogSyncVisited v₀ ω s) :
    ∀ j : ℕ, frogParticleAlive ω u j = true → (frogSyncState v₀ ω (t₁ + j)).2 u = some j := by
  intro j; induction j with
  | zero =>
      intro _; cases t₁ with
      | zero => simp only [frogSyncVisited_zero, Finset.mem_singleton] at ht₁; simp [ht₁]
      | succ s =>
          have hnot : u ∉ frogSyncVisited v₀ ω s := hmin s (Nat.lt_succ_self s)
          simp only [frogSyncVisited_apply, frogSyncState_succ, frogSyncStep, Finset.mem_union]
            at ht₁
          have hhit := ht₁.resolve_left hnot
          have hnone : (frogSyncState v₀ ω s).2 u = none := by
            by_contra hne; obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
            exact hnot (mem_frogSyncVisited_of_active hk)
          simp only [frogSyncState_succ, frogSyncStep, hnone]
          simp only [frogSyncVisited_apply] at hnot
          simp [hnot, hhit]
  | succ j ih =>
      intro hj; simp only [frogParticleAlive_succ, Bool.and_eq_true] at hj
      have hprev := ih hj.1
      rw [← add_assoc, frogSyncState_succ, frogSyncStep]; simp [hprev, hj.2]

theorem isFrogReachable_imp_exists_mem_frogSyncVisited {v₀ : V} {ω : V → ℕ → Bool × (V → V)}
    {w : V} (hw : IsFrogReachable ω v₀ w) : ∃ t : ℕ, w ∈ frogSyncVisited v₀ ω t := by
  induction hw with
  | root => exact ⟨0, by simp⟩
  | @step u w m hu halive hpos ih =>
      classical
      let t₁ := Nat.find ih
      have ht₁ : u ∈ frogSyncVisited v₀ ω t₁ := Nat.find_spec ih
      have hmin : ∀ s < t₁, u ∉ frogSyncVisited v₀ ω s := fun s hs ↦ Nat.find_min ih hs
      cases m with
      | zero => simp only [frogParticlePos_zero] at hpos; exact ⟨t₁, hpos ▸ ht₁⟩
      | succ m =>
          simp only [frogParticleAlive_succ, Bool.and_eq_true] at halive
          simp only [frogParticlePos_succ, halive.1, halive.2, Bool.and_self, ↓reduceIte] at hpos
          have hclock := active_clock_of_first_visit ht₁ hmin m halive.1
          refine ⟨t₁ + m + 1, ?_⟩
          simp only [frogSyncVisited_apply, frogSyncState_succ, frogSyncStep, Finset.mem_union,
            Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
          refine Or.inr ⟨u, ?_⟩
          simp only [hclock, halive.2, ↓reduceIte, hpos]

theorem frogVisitedInfty_eq_ncard_isFrogReachable (v₀ : V) (ω : V → ℕ → Bool × (V → V)) :
    frogVisitedInfty v₀ ω = Set.ncard {w : V | IsFrogReachable ω v₀ w} := by
  classical
  have hnc : Set.ncard {w : V | IsFrogReachable ω v₀ w} =
      (Finset.univ.filter (IsFrogReachable ω v₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  rw [hnc]
  refine le_antisymm
    (csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_frogSyncVisited_imp_isFrogReachable hw⟩) ?_
  choose tfn htfn using fun w : {w : V // IsFrogReachable ω v₀ w} ↦
    isFrogReachable_imp_exists_mem_frogSyncVisited w.2
  let T : ℕ := Finset.univ.sup (fun w : {w : V // IsFrogReachable ω v₀ w} ↦ tfn w)
  have hsup : Finset.univ.filter (IsFrogReachable ω v₀) ⊆ frogSyncVisited v₀ ω T := fun w hw ↦
    frogSyncVisited_mono v₀ ω (Finset.le_sup (Finset.mem_univ ⟨w, (Finset.mem_filter.mp hw).2⟩))
      (htfn ⟨w, (Finset.mem_filter.mp hw).2⟩)
  exact (Finset.card_le_card hsup).trans (frogSyncVisitedCount_le_frogVisitedInfty v₀ ω T)

section SynchronousMeasurabilityAndExtinction

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem measurableSet_mem_frogSyncVisited (v₀ x : V) (t : ℕ) :
    MeasurableSet {ω : V → ℕ → Bool × (V → V) | x ∈ frogSyncVisited v₀ ω t} := by
  classical
  let restrict : (V → ℕ → Bool × (V → V)) → (V × Fin t → Bool × (V → V)) := fun ω p ↦ ω p.1 p.2
  have hm : Measurable restrict :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1)
  let extend : (V × Fin t → Bool × (V → V)) → (V → ℕ → Bool × (V → V)) :=
    fun f u m ↦ if h : m < t then f (u, ⟨m, h⟩) else (false, fun w ↦ w)
  have heq : {ω : V → ℕ → Bool × (V → V) | x ∈ frogSyncVisited v₀ ω t} =
      restrict ⁻¹' {f | x ∈ frogSyncVisited v₀ (extend f) t} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hcongr := frogSyncState_congr_of_lt (t := t) (v₀ := v₀) (ω₁ := ω)
      (ω₂ := extend (restrict ω)) fun u m hm ↦ by simp [extend, restrict, hm]
    simp [frogSyncVisited, hcongr]
  have hpi : MeasurableSingletonClass (V × Fin t → Bool × (V → V)) := inferInstance
  rw [heq]; exact hm (Set.toFinite _).measurableSet

theorem measurable_frogSyncVisited (v₀ : V) (t : ℕ) : Measurable (frogSyncVisited v₀ · t) :=
  measurable_finset_iff.mpr fun x ↦ (measurableSet_mem_frogSyncVisited v₀ x t).mem

theorem measurable_frogSyncVisitedCount (v₀ : V) (t : ℕ) :
    Measurable (frogSyncVisitedCount v₀ · t) := by
  have hsum : (fun ω ↦ frogSyncVisitedCount v₀ ω t) =
      fun ω ↦ ∑ x : V, if x ∈ frogSyncVisited v₀ ω t then 1 else 0 := by
    funext ω
    simp only [frogSyncVisitedCount_apply, Finset.card_eq_sum_ones, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    Measurable.ite (measurableSet_mem_frogSyncVisited v₀ x t) measurable_const measurable_const

theorem measurable_frogVisitedInfty (v₀ : V) : Measurable (frogVisitedInfty v₀) :=
  measurable_nat_sSup_range (Fintype.card V)
    (fun t ω ↦ frogSyncVisitedCount_le_card v₀ ω t)
    (fun t ↦ measurable_frogSyncVisitedCount v₀ t)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma exists_frogSyncActive_empty_of_forall_surv_false (v₀ : V)
    {ω : V → ℕ → Bool × (V → V)} (hω : ∀ u : V, ∃ m : ℕ, (ω u m).1 = false) :
    ∃ t : ℕ, ∀ u : V, (frogSyncState v₀ ω t).2 u = none := by
  classical
  let M : V → ℕ := fun u ↦ Nat.find (hω u)
  let B : ℕ := Finset.univ.sup M
  have hM_false : ∀ u : V, (ω u (M u)).1 = false := fun u ↦ Nat.find_spec (hω u)
  have halive_le : ∀ u m, frogParticleAlive ω u m = true → m ≤ M u := fun u m hm ↦ by
    by_contra hgt
    have hdead : frogParticleAlive ω u (M u + 1) = false := by
      simp [frogParticleAlive_succ, hM_false u]
    have htrue := frogParticleAlive_anti (by omega : M u + 1 ≤ m) hm
    rw [hdead] at htrue; cases htrue
  let remOpt : V → Option ℕ → ℕ := fun u o ↦ match o with | none => 0 | some m => M u + 1 - m
  let Φ : ℕ → ℕ := fun t ↦
    (∑ u : V, remOpt u ((frogSyncState v₀ ω t).2 u)) +
      (Fintype.card V - (frogSyncVisited v₀ ω t).card) * (B + 2)
  have hstep : ∀ t, (∃ u : V, (frogSyncState v₀ ω t).2 u ≠ none) → Φ (t + 1) + 1 ≤ Φ t := by
    intro t ⟨u₀, hu₀⟩
    let st := frogSyncState v₀ ω t; let st' := frogSyncState v₀ ω (t + 1)
    have hpt : ∀ u : V, remOpt u (st'.2 u) + (if u = u₀ then 1 else 0) ≤
        remOpt u (st.2 u) + (if u ∈ st'.1 \ st.1 then B + 1 else 0) := by
      intro u
      cases hact : st.2 u with
      | some m =>
          have hm_le := halive_le u m (frogParticleAlive_of_active hact)
          have hu_not_diff : u ∉ st'.1 \ st.1 :=
            fun hdiff ↦ (Finset.mem_sdiff.mp hdiff).2 (mem_frogSyncVisited_of_active hact)
          have hst' : st'.2 u = if (ω u m).1 then some (m + 1) else none := by
            simp [st', st, frogSyncState_succ, frogSyncStep, hact]
          rw [hst']; split_ifs <;> simp [remOpt] <;> omega
      | none =>
          have hu_ne : u ≠ u₀ := fun h ↦ hu₀ (h ▸ hact)
          simp only [hu_ne, ↓reduceIte, add_zero, remOpt]
          have hst' : st'.2 u = if u ∉ st.1 ∧ u ∈ Finset.univ.biUnion (fun a : V ↦
              (match st.2 a with
              | none => (none : Option V)
              | some m =>
                if (ω a m).1 then some ((ω a m).2 (frogParticlePos ω a m)) else none).toFinset)
              then some 0 else none := by
            simp [st', st, frogSyncState_succ, frogSyncStep, hact]
          rw [hst']; split_ifs with hcond hdiff
          · have hMu : M u ≤ B := Finset.le_sup (Finset.mem_univ u); simp; omega
          · exfalso; exact hdiff (Finset.mem_sdiff.mpr
              ⟨by simp [st', st, frogSyncState_succ, frogSyncStep, hcond.2], hcond.1⟩)
          · simp
          · simp
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpt u
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hdiff_eq : (st'.1 \ st.1).card = st'.1.card - st.1.card := by
      have hcard := Finset.card_sdiff_add_card_eq_card (frogSyncVisited_subset_succ v₀ ω t)
      change (st'.1 \ st.1).card + st.1.card = st'.1.card at hcard
      omega
    have hdiff_sum : (∑ u : V, if u ∈ st'.1 \ st.1 then B + 1 else 0) =
        (st'.1.card - st.1.card) * (B + 1) := by
      rw [← hdiff_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum' : (∑ u : V, remOpt u (st'.2 u)) + 1 ≤
        (∑ u : V, remOpt u (st.2 u)) + (st'.1.card - st.1.card) * (B + 1) := by
      simpa only [hdiff_sum] using hsum
    have hcard_le : st'.1.card ≤ Fintype.card V := Finset.card_le_univ _
    have hsub_le : st.1.card ≤ st'.1.card :=
      Finset.card_le_card (frogSyncVisited_subset_succ v₀ ω t)
    have hmul : (st'.1.card - st.1.card) * (B + 1) ≤ (st'.1.card - st.1.card) * (B + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have hrem : (Fintype.card V - st.1.card) * (B + 2) =
        (Fintype.card V - st'.1.card) * (B + 2) + (st'.1.card - st.1.card) * (B + 2) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hcomb : (∑ u : V, remOpt u (st'.2 u)) + (Fintype.card V - st'.1.card) * (B + 2) + 1 ≤
        (∑ u : V, remOpt u (st.2 u)) + (Fintype.card V - st.1.card) * (B + 2) := by
      rw [hrem]; linarith
    exact hcomb
  by_contra hno; push Not at hno
  have hdec : ∀ t : ℕ, Φ t + t ≤ Φ 0 := fun t ↦ by
    induction t with | zero => simp | succ t ih => have := hstep t (hno t); omega
  have := hdec (Φ 0 + 1); omega

theorem ae_exists_frogSyncActive_empty_of_lt_one (G : SimpleGraph V) (v₀ : V)
    {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂frogWalkMeasure G p, ∃ t : ℕ, ∀ u : V, (frogSyncState v₀ ω t).2 u = none := by
  filter_upwards [ae_exists_surv_false_frogWalkMeasure G hp] with ω hω
  exact exists_frogSyncActive_empty_of_forall_surv_false v₀ hω

theorem frogVisitedInfty_eq_card_ae_of_eq_one (G : SimpleGraph V) (hG : G.Connected) (v₀ : V) :
    ∀ᵐ ω ∂frogWalkMeasure G 1, frogVisitedInfty v₀ ω = Fintype.card V := by
  by_cases hsub : Subsingleton V
  · refine Filter.Eventually.of_forall fun ω ↦ le_antisymm (frogVisitedInfty_le_card v₀ ω) ?_
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨v₀, fun w ↦ Subsingleton.elim w v₀⟩
    rw [hcard]; exact frogVisitedInfty_pos v₀ ω
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let N : ℕ := Fintype.card V; have hN_pos : 0 < N := Fintype.card_pos
    have hsurv : ∀ᵐ ω ∂frogWalkMeasure G 1, ∀ m : ℕ, (ω v₀ m).1 = true := by
      rw [ae_all_iff]; intro m
      have hlaw := hasLaw_coord_frogWalkMeasure G (1 : unitInterval) v₀ m
      rw [ae_iff]
      have hpre : {ω : V → ℕ → Bool × (V → V) | (ω v₀ m).1 ≠ true} =
          (fun ω ↦ ω v₀ m) ⁻¹' {x : Bool × (V → V) | x.1 = false} := by ext ω; simp
      rw [hpre, ← Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete), hlaw.map_eq]
      have hset : {x : Bool × (V → V) | x.1 = false} =
          {x : Bool × (V → V) | x.1 = false ∧ x.2 v₀ ∈ Set.univ} := by ext x; simp
      rw [hset, frogLocalStepMeasure_prod_event, measure_univ, mul_one, bernoulliMeasure_one]; simp
    have hreach_each : ∀ w : V, ∀ᵐ ω ∂frogWalkMeasure G 1, IsFrogReachable ω v₀ w := by
      intro w; classical
      let minLen : V → ℕ := fun z ↦
        Nat.find (show ∃ n : ℕ, ∃ q : G.Walk z w, q.length = n from ⟨_, (hG z w).some, rfl⟩)
      have hmin_spec : ∀ z : V, ∃ q : G.Walk z w, q.length = minLen z := fun z ↦
        Nat.find_spec (show ∃ n : ℕ, ∃ q : G.Walk z w, q.length = n from ⟨_, (hG z w).some, rfl⟩)
      have hmin_lt_N : ∀ z : V, minLen z < N := fun z ↦ by
        obtain ⟨q, hq⟩ := (hG z w).exists_isPath
        exact lt_of_le_of_lt (Nat.find_min' _ ⟨q, rfl⟩) hq.length_lt
      have hex_parent : ∀ z : V, z ≠ w → ∃ u : V, G.Adj z u ∧ minLen u + 1 = minLen z := by
        intro z hzw; obtain ⟨q, hq⟩ := hmin_spec z
        cases q with
        | nil => exact absurd rfl hzw
        | @cons _ u _ hadj q' =>
            have hle : minLen u ≤ q'.length := Nat.find_min' _ ⟨q', rfl⟩
            have hge : q'.length + 1 = minLen z := by simpa using hq
            have hup : minLen z ≤ minLen u + 1 := by
              obtain ⟨r, hr⟩ := hmin_spec u; exact Nat.find_min' _ ⟨Walk.cons hadj r, by simp [hr]⟩
            exact ⟨u, hadj, by omega⟩
      let parent : V → V := fun z ↦
        if hz : z = w then ((G.degree_pos_iff_exists_adj z).mp
          (hG.preconnected.degree_pos_of_nontrivial z)).choose
        else (hex_parent z hz).choose
      have hadj_parent : ∀ z : V, z ≠ w → G.Adj z (parent z) := fun z hz ↦ by
        simp only [parent, hz, ↓reduceDIte]; exact (hex_parent z hz).choose_spec.1
      have hmin_parent : ∀ z : V, z ≠ w → minLen (parent z) + 1 = minLen z := fun z hz ↦ by
        simp only [parent, hz, ↓reduceDIte]; exact (hex_parent z hz).choose_spec.2
      let goodStep : Set (Bool × (V → V)) :=
        {x : Bool × (V → V) | x.1 = true ∧ ∀ z : V, z ≠ w → x.2 z = parent z}
      have hgood_pos : 0 < frogLocalStepMeasure G (1 : unitInterval) goodStep := by
        have hbox : goodStep = {true} ×ˢ Set.univ.pi
            (fun z : V ↦ if z = w then Set.univ else {parent z}) := by
          ext x; simp only [goodStep, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
            Set.mem_univ_pi]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun z ↦ ?_⟩
            by_cases hzw : z = w
            · simp [hzw]
            · simp [hzw, h2 z hzw]
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun z hzw ↦ ?_⟩
            simpa [hzw] using h2 z
        rw [hbox, frogLocalStepMeasure_def, Measure.prod_prod, bernoulliMeasure_one,
          Measure.dirac_apply_of_mem (Set.mem_singleton true), one_mul, Measure.pi_pi,
          pos_iff_ne_zero, Finset.prod_ne_zero_iff]
        intro z _; split_ifs with hzw
        · simp
        · have hv : (G.neighborSet z).Nonempty := ⟨parent z, hadj_parent z hzw⟩
          rw [frogStepMeasure_apply_singleton_of_nonempty hv (parent z),
            ite_eq_left (hadj_parent z hzw)]
          exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have hblock_ae : ∀ᵐ ω ∂frogWalkMeasure G 1,
          ∃ b : ℕ, ∀ r ∈ Finset.range N, ω v₀ (b * N + r) ∈ goodStep := by
        have hmp := measurePreserving_eval_infinitePi
          (fun _ : V ↦ Measure.infinitePi fun _ : ℕ ↦ frogLocalStepMeasure G (1 : unitInterval))
          v₀
        rw [frogWalkMeasure_def]
        exact hmp.quasiMeasurePreserving.ae (ae_exists_block_infinitePi
          (frogLocalStepMeasure G (1 : unitInterval)) hN_pos
          (MeasurableSet.of_discrete (s := goodStep)) hgood_pos)
      filter_upwards [hsurv, hblock_ae] with ω hω_surv ⟨b, hb⟩
      have halive_all : ∀ m : ℕ, frogParticleAlive ω v₀ m = true := fun m ↦ by
        induction m with | zero => rfl | succ m ih => simp [ih, hω_surv m]
      have hwalk : ∀ d : ℕ, ∀ r : ℕ, r + d < N →
          minLen (frogParticlePos ω v₀ (b * N + r)) = d →
          frogParticlePos ω v₀ (b * N + r + d) = w := by
        intro d; induction d with
        | zero =>
            intro r _ hr; obtain ⟨q, hq⟩ := hmin_spec (frogParticlePos ω v₀ (b * N + r))
            have hq0 : q.length = 0 := hq.trans hr
            cases q with | nil => simp | cons _ _ => simp at hq0
        | succ d ih =>
            intro r hrd hr
            have hne : frogParticlePos ω v₀ (b * N + r) ≠ w := fun heq ↦ by
              have h0 : minLen (frogParticlePos ω v₀ (b * N + r)) = 0 := by
                rw [heq]; exact Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨Walk.nil, rfl⟩)
              omega
            have hmem := hb r (Finset.mem_range.mpr (by omega))
            have hnext : frogParticlePos ω v₀ (b * N + (r + 1)) =
                parent (frogParticlePos ω v₀ (b * N + r)) := by
              rw [show b * N + (r + 1) = (b * N + r) + 1 by omega, frogParticlePos_succ,
                halive_all, hω_surv]
              simp [hmem.2 _ hne]
            have hmin_next : minLen (frogParticlePos ω v₀ (b * N + (r + 1))) = d := by
              rw [hnext]; have := hmin_parent _ hne; omega
            simpa [Nat.add_assoc, add_comm, add_left_comm] using ih (r + 1) (by omega) hmin_next
      have hpos_w : frogParticlePos ω v₀ (b * N + minLen (frogParticlePos ω v₀ (b * N))) = w := by
        simpa using hwalk _ 0 (by simpa using hmin_lt_N _) rfl
      exact .step _ .root (halive_all _) hpos_w
    filter_upwards [ae_all_iff.mpr hreach_each] with ω hω
    rw [frogVisitedInfty_eq_ncard_isFrogReachable]
    have hset : {w : V | IsFrogReachable ω v₀ w} = Set.univ := by ext w; simp [hω w]
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]

end SynchronousMeasurabilityAndExtinction

end SynchronousFrogModel

end Papers.arxiv_2210_04968
