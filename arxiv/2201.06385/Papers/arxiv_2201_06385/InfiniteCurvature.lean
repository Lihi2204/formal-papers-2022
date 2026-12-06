/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Probability.SpinGlassConformalKPZ.HexLattice
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Papers.arxiv_2201_06385.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Free Effective Resistance, Infinite Trees, and Planar Lattice Symmetries (`arXiv:2201.06385v3`)

Formalization of the infinite-graph effective resistance and curvature framework and the regular
tree and planar-lattice symmetry foundations for Section 4.1 (L342 and L344) of Devriendt &
Lambiotte, *Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`):

## Main declarations

- **Free effective resistance & infinite curvatures**:
  `Papers.arxiv_2201_06385.effectiveResistance_le_of_inj`,
  `Papers.arxiv_2201_06385.effectiveResistance_weightedResistorNetwork_le_of_inj_hom`,
  `Papers.arxiv_2201_06385.effectiveResistance_weightedResistorNetwork_induce_anti`,
  `Papers.arxiv_2201_06385.effectiveResistance_le_of_inj_hom`,
  `Papers.arxiv_2201_06385.freeEffectiveResistance`,
  `Papers.arxiv_2201_06385.freeRelativeResistance`,
  `Papers.arxiv_2201_06385.freeNodeCurvature`,
  `Papers.arxiv_2201_06385.freeLinkCurvature`.
- **Negative curvature — infinite regular trees (§4.1 L344)**:
  `Papers.arxiv_2201_06385.freeEffectiveResistance_eq_inv_of_isAcyclic`,
  `Papers.arxiv_2201_06385.freeRelativeResistance_eq_one_of_isAcyclic`,
  `Papers.arxiv_2201_06385.freeEffectiveResistance_regularTreeGraph`,
  `Papers.arxiv_2201_06385.freeRelativeResistance_regularTreeGraph`,
  `Papers.arxiv_2201_06385.freeNodeCurvature_regularTreeGraph`,
  `Papers.arxiv_2201_06385.freeNodeCurvature_regularTreeGraph_neg`,
  `Papers.arxiv_2201_06385.freeLinkCurvature_regularTreeGraph`,
  `Papers.arxiv_2201_06385.freeLinkCurvature_regularTreeGraph_neg`.
- **Torus lower bound, box-Foster upper bound & planar lattice edge-transitivity**:
  `Papers.arxiv_2201_06385.torus_lower_bound`,
  `Papers.arxiv_2201_06385.box_foster_upper_bound`,
  `Papers.arxiv_2201_06385.le_div_of_box_foster`,
  `Papers.arxiv_2201_06385.isEdgeTransitive_of_toBase`,
  `Papers.arxiv_2201_06385.intLatticeGraph_two_isEdgeTransitive`,
  `Papers.arxiv_2201_06385.triangularLatticeGraph_isEdgeTransitive`,
  `Papers.arxiv_2201_06385.hexGraphNeighbors`,
  `Papers.arxiv_2201_06385.hexGraph_isRegularOfDegree`,
  `Papers.arxiv_2201_06385.hexGraph_adj_iff_bool`,
  `Papers.arxiv_2201_06385.hexGraphTranslateIso`,
  `Papers.arxiv_2201_06385.hexGraphNegIso`,
  `Papers.arxiv_2201_06385.hexGraphRot120Iso`,
  `Papers.arxiv_2201_06385.hexGraph_isEdgeTransitive`.

## Source correspondence

`main_arXiv.tex` (§4.1 L342, L344).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork

/-! ### 1. Free Effective Resistance, Rayleigh Monotonicity, and Infinite Curvatures -/

section FreeEffectiveResistance

variable {V W : Type*}

private lemma weightedResistorNetwork_const_eq_resistorNetwork (G : SimpleGraph V) {c : ℝ}
    (hc : 0 < c) : weightedResistorNetwork G (fun _ ↦ c) = G.resistorNetwork c⁻¹ := by
  ext x y
  by_cases h : G.Adj x y
  · rw [weightedResistorNetwork_conductance_of_adj h hc.le,
      SimpleGraph.resistorNetwork_conductance_of_adj (inv_pos.mpr hc) h, inv_inv]
  · rw [weightedResistorNetwork_conductance_of_not_adj G _ h,
      SimpleGraph.resistorNetwork_conductance_of_not_adj c⁻¹ h]

private lemma weightedResistorNetwork_const_effectiveResistance_of_nonpos [Fintype V]
    (G : SimpleGraph V) {c : ℝ} (hc : c ≤ 0) (s t : V) :
    (weightedResistorNetwork G (fun _ ↦ c)).effectiveResistance s t = 0 := by
  by_cases hst : s = t
  · subst hst; exact ResistorNetwork.effectiveResistance_self _ _
  · have hzero : ∀ x y : V, (weightedResistorNetwork G (fun _ ↦ c)).conductance x y = 0 := by
      intro x y; rw [weightedResistorNetwork_def]
      split_ifs <;> simp [max_eq_right hc]
    have hempty :
        {θ | (weightedResistorNetwork G (fun _ ↦ c)).IsUnitFlow s t θ} = ∅ := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hsupp⟩, hdiv⟩
      have h0 : ∀ y, θ s y = 0 := fun y ↦ hsupp s y (hzero s y)
      have hs := hdiv s
      rw [flowDivergence_apply] at hs
      simp only [h0, Finset.sum_const_zero] at hs
      have h1 := unitDemand_apply_left hst
      linarith
    rw [ResistorNetwork.effectiveResistance_def, hempty, Set.image_empty, Real.sInf_empty]

private lemma weightedResistorNetwork_const_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : ℝ) (s t : V) :
    (weightedResistorNetwork H (fun _ ↦ c)).effectiveResistance (e s) (e t) =
      (weightedResistorNetwork G (fun _ ↦ c)).effectiveResistance s t := by
  rcases le_total c 0 with hc | hc
  · rw [weightedResistorNetwork_const_effectiveResistance_of_nonpos H hc,
      weightedResistorNetwork_const_effectiveResistance_of_nonpos G hc]
  · have hmap : weightedResistorNetwork H (fun _ ↦ c) =
        (weightedResistorNetwork G (fun _ ↦ c)).map e.toEquiv := by
      ext x y
      rw [ResistorNetwork.map_conductance]
      by_cases h : H.Adj x y
      · have h' : G.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) := e.symm.map_rel_iff.mpr h
        rw [weightedResistorNetwork_conductance_of_adj h hc,
          weightedResistorNetwork_conductance_of_adj h' hc]
      · have h' : ¬ G.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) :=
          fun ha ↦ h (e.symm.map_rel_iff.mp ha)
        rw [weightedResistorNetwork_conductance_of_not_adj H _ h,
          weightedResistorNetwork_conductance_of_not_adj G _ h']
    rw [hmap]
    exact ResistorNetwork.effectiveResistance_map e.toEquiv _ s t

/-- **Rayleigh monotonicity for injective resistor-network embeddings:** pushing unit flows along
an injective map `f : V → W` that does not decrease conductances cannot increase effective
resistance. -/
theorem effectiveResistance_le_of_inj [Fintype V] [Fintype W] {N₁ : ResistorNetwork V}
    {N₂ : ResistorNetwork W} (f : V → W) (hf : Function.Injective f)
    (hle : ∀ x y, N₁.conductance x y ≤ N₂.conductance (f x) (f y)) {s t : V}
    (hreach : N₁.supportGraph.Reachable s t) :
    N₂.effectiveResistance (f s) (f t) ≤ N₁.effectiveResistance s t := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := (N₁.exists_isUnitFlow_iff_reachable s t).mpr hreach
  refine le_csInf ⟨_, _, hθ₀, rfl⟩ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  let push : W → W → ℝ := fun u v ↦
    ∑ x : V, ∑ y : V, if u = f x ∧ v = f y then θ x y else 0
  have hpush_apply : ∀ a b : V, push (f a) (f b) = θ a b := fun a b ↦ by
    dsimp only [push]
    rw [Finset.sum_eq_single a
      (fun x _ hxa ↦ Finset.sum_eq_zero fun y _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (hf h.1) hxa.symm)
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b
      (fun y _ hyb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hf h.2) hyb.symm)
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp
  have hpush_zero_left : ∀ {u v : W}, u ∉ Set.range f → push u v = 0 := fun hu ↦
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨x, h.1.symm⟩ hu
  have hpush_zero_right : ∀ {u v : W}, v ∉ Set.range f → push u v = 0 := fun hv ↦
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨y, h.2.symm⟩ hv
  have hpush_flow : N₂.IsFlow push := by
    refine ⟨fun u v ↦ ?_, fun u v hc0 ↦ ?_⟩
    · dsimp only [push]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : u = f x ∧ v = f y
      · simp [h, hθ.1.1 x y]
      · have h' : ¬ (v = f y ∧ u = f x) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
        simp [h, h']
    · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with h
      · have hc1 : N₁.conductance x y = 0 := by
          have hle' := hle x y
          rw [← h.1, ← h.2, hc0] at hle'
          exact le_antisymm hle' (N₁.conductance_nonneg x y)
        exact hθ.1.2 x y hc1
      · rfl
  have hpush_div : ∀ u : W, flowDivergence push u = unitDemand (f s) (f t) u := fun u ↦ by
    by_cases hu : u ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hu
      rw [flowDivergence_apply]
      dsimp only [push]
      rw [Finset.sum_comm]
      have hswap : ∀ x : V,
          (∑ v : W, ∑ y : V, if f a = f x ∧ v = f y then θ x y else 0) =
          ∑ y : V, ∑ v : W, if f a = f x ∧ v = f y then θ x y else 0 :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      have hterm : ∀ x y : V,
          (∑ v : W, if f a = f x ∧ v = f y then θ x y else 0) =
            if a = x then θ x y else 0 := fun x y ↦ by
        by_cases hax : a = x
        · subst hax
          simp only [↓reduceIte, true_and, Finset.sum_ite_eq', Finset.mem_univ]
        · have hne : f a ≠ f x := hf.ne hax
          simp [hax, hne]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a
        (fun x _ hxa ↦ Finset.sum_eq_zero fun y _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxa)
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      simp only [↓reduceIte]
      have hdiv := hθ.2 a
      rw [flowDivergence_apply] at hdiv
      rw [hdiv, unitDemand_def, unitDemand_def]
      simp [hf.eq_iff]
    · rw [flowDivergence_apply, Finset.sum_eq_zero fun v _ ↦ hpush_zero_left hu]
      exact (unitDemand_apply_of_ne (fun h ↦ hu ⟨s, h.symm⟩)
        (fun h ↦ hu ⟨t, h.symm⟩)).symm
  refine (N₂.effectiveResistance_le_flowEnergy ⟨hpush_flow, hpush_div⟩).trans ?_
  rw [ResistorNetwork.flowEnergy_def, ResistorNetwork.flowEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let S : Finset W := Finset.univ.image f
  have hsub_outer : ∑ u : W, ∑ v : W, N₂.resistance u v * (push u v) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, N₂.resistance u v * (push u v) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hv
      have hnv : v ∉ Set.range f := by
        rintro ⟨y, rfl⟩; exact hv (Finset.mem_image_of_mem f (Finset.mem_univ y))
      rw [hpush_zero_right hnv, zero_pow two_ne_zero, mul_zero]
    · intro u _ hu
      have hnu : u ∉ Set.range f := by
        rintro ⟨x, rfl⟩; exact hu (Finset.mem_image_of_mem f (Finset.mem_univ x))
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [hpush_zero_left hnu, zero_pow two_ne_zero, mul_zero]
  rw [hsub_outer, Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [hpush_apply x y]
  rcases eq_or_lt_of_le (N₁.conductance_nonneg x y) with hc0 | hcpos
  · rw [hθ.1.2 x y hc0.symm, zero_pow two_ne_zero, mul_zero, mul_zero]
  · rw [N₂.resistance_def, N₁.resistance_def]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hcpos (hle x y)) (sq_nonneg _)

/-- **Rayleigh monotonicity for injective graph homomorphisms** on weighted simple graphs. -/
theorem effectiveResistance_weightedResistorNetwork_le_of_inj_hom [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (c : ℝ) {s t : V} (hreach : G.Reachable s t) :
    (weightedResistorNetwork H (fun _ ↦ c)).effectiveResistance (f s) (f t) ≤
      (weightedResistorNetwork G (fun _ ↦ c)).effectiveResistance s t := by
  by_cases hc : 0 < c
  · refine effectiveResistance_le_of_inj f hf (fun x y ↦ ?_) ?_
    · by_cases hadj : G.Adj x y
      · rw [weightedResistorNetwork_conductance_of_adj hadj hc.le,
          weightedResistorNetwork_conductance_of_adj (f.map_adj hadj) hc.le]
      · rw [weightedResistorNetwork_conductance_of_not_adj G _ hadj]
        exact (weightedResistorNetwork H (fun _ ↦ c)).conductance_nonneg _ _
    · rwa [weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)]
  · have hc' : c ≤ 0 := not_lt.mp hc
    rw [weightedResistorNetwork_const_effectiveResistance_of_nonpos H hc',
      weightedResistorNetwork_const_effectiveResistance_of_nonpos G hc']

/-- **Rayleigh monotonicity for finite induced subgraphs:** enlarging a finite vertex subset
`S₁ ⊆ S₂` cannot increase the effective resistance between reachable vertices. -/
theorem effectiveResistance_weightedResistorNetwork_induce_anti (G : SimpleGraph V) (c : ℝ)
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) {s t : V} (hs₁ : s ∈ S₁) (ht₁ : t ∈ S₁)
    (hreach : (G.induce (S₁ : Set V)).Reachable ⟨s, hs₁⟩ ⟨t, ht₁⟩) :
    (weightedResistorNetwork (G.induce (S₂ : Set V)) (fun _ ↦ c)).effectiveResistance
        ⟨s, hsub hs₁⟩ ⟨t, hsub ht₁⟩ ≤
      (weightedResistorNetwork (G.induce (S₁ : Set V)) (fun _ ↦ c)).effectiveResistance
        ⟨s, hs₁⟩ ⟨t, ht₁⟩ := by
  have hset : (S₁ : Set V) ⊆ (S₂ : Set V) := Finset.coe_subset.mpr hsub
  exact effectiveResistance_weightedResistorNetwork_le_of_inj_hom
    (G.induceHomOfLE hset).toHom (G.induceHomOfLE hset).injective c hreach

/-- Rayleigh monotonicity for `SimpleGraph.effectiveResistance` along injective graph
homomorphisms. -/
theorem effectiveResistance_le_of_inj_hom [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) {R : ℝ} (hR : 0 < R)
    {s t : V} (hreach : G.Reachable s t) :
    H.effectiveResistance R (f s) (f t) ≤ G.effectiveResistance R s t := by
  have h := effectiveResistance_weightedResistorNetwork_le_of_inj_hom f hf R⁻¹ hreach
  rwa [weightedResistorNetwork_const_eq_resistorNetwork H (inv_pos.mpr hR), inv_inv,
    weightedResistorNetwork_const_eq_resistorNetwork G (inv_pos.mpr hR), inv_inv,
    ← SimpleGraph.effectiveResistance_def, ← SimpleGraph.effectiveResistance_def] at h

/-- **Free effective resistance** between `s` and `t` on an infinite locally finite simple graph
`G` with uniform edge conductance `c`, defined as the infimum over all finite vertex subsets `S`
connecting `s` and `t`. -/
noncomputable def freeEffectiveResistance (G : SimpleGraph V) (c : ℝ) (s t : V) : ℝ :=
  sInf { r : ℝ | ∃ (S : Finset V) (hs : s ∈ S) (ht : t ∈ S),
    (G.induce (S : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧
      r = (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
        ⟨s, hs⟩ ⟨t, ht⟩ }

/-- Definitional equation for `freeEffectiveResistance`. -/
theorem freeEffectiveResistance_def (G : SimpleGraph V) (c : ℝ) (s t : V) :
    freeEffectiveResistance G c s t =
      sInf { r : ℝ | ∃ (S : Finset V) (hs : s ∈ S) (ht : t ∈ S),
        (G.induce (S : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧
          r = (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
            ⟨s, hs⟩ ⟨t, ht⟩ } := by
  unfold freeEffectiveResistance; rfl

private lemma bddBelow_freeEffectiveResistanceSet (G : SimpleGraph V) (c : ℝ) (s t : V) :
    BddBelow { r : ℝ | ∃ (S : Finset V) (hs : s ∈ S) (ht : t ∈ S),
      (G.induce (S : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧
        r = (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
          ⟨s, hs⟩ ⟨t, ht⟩ } :=
  ⟨0, by rintro _ ⟨S, hs, ht, _, rfl⟩; exact ResistorNetwork.effectiveResistance_nonneg _ _ _⟩

/-- `freeEffectiveResistance` is always nonnegative. -/
theorem freeEffectiveResistance_nonneg (G : SimpleGraph V) (c : ℝ) (s t : V) :
    0 ≤ freeEffectiveResistance G c s t := by
  rw [freeEffectiveResistance_def]
  exact Real.sInf_nonneg fun _ ⟨S, _, _, _, hr⟩ ↦
    hr ▸ ResistorNetwork.effectiveResistance_nonneg _ _ _

/-- Any finite induced subgraph connecting `s` and `t` upper-bounds `freeEffectiveResistance`. -/
theorem freeEffectiveResistance_le_induce {G : SimpleGraph V} (c : ℝ) {S : Finset V} {s t : V}
    (hs : s ∈ S) (ht : t ∈ S) (hreach : (G.induce (S : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩) :
    freeEffectiveResistance G c s t ≤
      (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
        ⟨s, hs⟩ ⟨t, ht⟩ := by
  rw [freeEffectiveResistance_def]
  exact csInf_le (bddBelow_freeEffectiveResistanceSet G c s t) ⟨S, hs, ht, hreach, rfl⟩

/-- `freeEffectiveResistance` vanishes on the diagonal. -/
@[simp, grind =]
theorem freeEffectiveResistance_self (G : SimpleGraph V) (c : ℝ) (s : V) :
    freeEffectiveResistance G c s s = 0 := by
  classical
  refine le_antisymm ?_ (freeEffectiveResistance_nonneg G c s s)
  have hs : s ∈ ({s} : Finset V) := Finset.mem_singleton_self s
  have hle := freeEffectiveResistance_le_induce (G := G) c hs hs SimpleGraph.Reachable.rfl
  rwa [ResistorNetwork.effectiveResistance_self] at hle

/-- Symmetry of `freeEffectiveResistance`. -/
theorem freeEffectiveResistance_symm (G : SimpleGraph V) (c : ℝ) (s t : V) :
    freeEffectiveResistance G c s t = freeEffectiveResistance G c t s := by
  rw [freeEffectiveResistance_def, freeEffectiveResistance_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨S, hs, ht, hreach, rfl⟩
  · exact ⟨S, ht, hs, hreach.symm, ResistorNetwork.effectiveResistance_symm _ _ _⟩
  · exact ⟨S, ht, hs, hreach.symm, ResistorNetwork.effectiveResistance_symm _ _ _⟩

/-- Lower bound criterion for `freeEffectiveResistance` on reachable pairs. -/
theorem le_freeEffectiveResistance_of_forall {G : SimpleGraph V} (c : ℝ) {s t : V}
    (hreach : G.Reachable s t) {b : ℝ}
    (hb : ∀ (S : Finset V) (hs : s ∈ S) (ht : t ∈ S),
      (G.induce (S : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ →
        b ≤ (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
          ⟨s, hs⟩ ⟨t, ht⟩) :
    b ≤ freeEffectiveResistance G c s t := by
  classical
  obtain ⟨w⟩ := hreach
  let S : Finset V := w.support.toFinset
  have hs : s ∈ S := List.mem_toFinset.mpr w.start_mem_support
  have ht : t ∈ S := List.mem_toFinset.mpr w.end_mem_support
  have hwi : (G.induce (S : Set V)).Walk ⟨s, hs⟩ ⟨t, ht⟩ :=
    w.induce (S : Set V) fun x hx ↦ Finset.mem_coe.mpr (List.mem_toFinset.mpr hx)
  rw [freeEffectiveResistance_def]
  refine le_csInf ⟨_, S, hs, ht, ⟨hwi⟩, rfl⟩ ?_
  rintro _ ⟨S', hs', ht', hreach', rfl⟩
  exact hb S' hs' ht' hreach'

private lemma freeEffectiveResistanceSet_subset {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : ℝ) (s t : V) :
    { r : ℝ | ∃ (S : Finset V) (hs : s ∈ S) (ht : t ∈ S),
      (G.induce (S : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧
        r = (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
          ⟨s, hs⟩ ⟨t, ht⟩ } ⊆
    { r : ℝ | ∃ (S : Finset W) (hs : e s ∈ S) (ht : e t ∈ S),
      (H.induce (S : Set W)).Reachable ⟨e s, hs⟩ ⟨e t, ht⟩ ∧
        r = (weightedResistorNetwork (H.induce (S : Set W)) (fun _ ↦ c)).effectiveResistance
          ⟨e s, hs⟩ ⟨e t, ht⟩ } := by
  classical
  rintro r ⟨S, hs, ht, hreach, rfl⟩
  let S' : Finset W := S.map e.toEquiv.toEmbedding
  have hs' : e s ∈ S' := Finset.mem_map.mpr ⟨s, hs, rfl⟩
  have ht' : e t ∈ S' := Finset.mem_map.mpr ⟨t, ht, rfl⟩
  let φ : G.induce (S : Set V) ≃g H.induce (S' : Set W) :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have hxy' : e x = y.1 := hxy
        simpa [← hxy'] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  have hreach' : (H.induce (S' : Set W)).Reachable ⟨e s, hs'⟩ ⟨e t, ht'⟩ :=
    hreach.map φ.toHom
  exact ⟨S', hs', ht', hreach',
    (weightedResistorNetwork_const_map φ c ⟨s, hs⟩ ⟨t, ht⟩).symm⟩

/-- Isomorphism invariance of `freeEffectiveResistance`. -/
theorem freeEffectiveResistance_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : ℝ) (s t : V) :
    freeEffectiveResistance H c (e s) (e t) = freeEffectiveResistance G c s t := by
  have himg := Set.Subset.antisymm
    (by simpa [e.symm_apply_apply] using freeEffectiveResistanceSet_subset e.symm c (e s) (e t))
    (freeEffectiveResistanceSet_subset e c s t)
  rw [freeEffectiveResistance_def, freeEffectiveResistance_def, himg]

/-- **Free relative resistance** `c * ω^{free}_{ij}` of pair `(i, j)` on `G` with uniform
conductance `c`. -/
noncomputable def freeRelativeResistance (G : SimpleGraph V) (c : ℝ) (i j : V) : ℝ :=
  c * freeEffectiveResistance G c i j

/-- Definitional equation for `freeRelativeResistance`. -/
theorem freeRelativeResistance_def (G : SimpleGraph V) (c : ℝ) (i j : V) :
    freeRelativeResistance G c i j = c * freeEffectiveResistance G c i j := by
  unfold freeRelativeResistance; rfl

/-- `freeRelativeResistance` is nonnegative when `0 ≤ c`. -/
theorem freeRelativeResistance_nonneg (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) (i j : V) :
    0 ≤ freeRelativeResistance G c i j :=
  mul_nonneg hc (freeEffectiveResistance_nonneg G c i j)

/-- `freeRelativeResistance` vanishes on the diagonal. -/
@[simp, grind =]
theorem freeRelativeResistance_self (G : SimpleGraph V) (c : ℝ) (i : V) :
    freeRelativeResistance G c i i = 0 := by
  rw [freeRelativeResistance_def, freeEffectiveResistance_self, mul_zero]

/-- Symmetry of `freeRelativeResistance`. -/
theorem freeRelativeResistance_symm (G : SimpleGraph V) (c : ℝ) (i j : V) :
    freeRelativeResistance G c i j = freeRelativeResistance G c j i := by
  rw [freeRelativeResistance_def, freeRelativeResistance_def, freeEffectiveResistance_symm]

/-- Graph isomorphism invariance of `freeRelativeResistance`. -/
theorem freeRelativeResistance_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : ℝ) (i j : V) :
    freeRelativeResistance H c (e i) (e j) = freeRelativeResistance G c i j := by
  rw [freeRelativeResistance_def, freeRelativeResistance_def,
    freeEffectiveResistance_map_iso e c i j]

/-- On an edge-transitive graph, `freeRelativeResistance` takes a constant value on all edges. -/
theorem freeRelativeResistance_eq_of_isEdgeTransitive {G : SimpleGraph V}
    (het : G.IsEdgeTransitive) (c : ℝ) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    freeRelativeResistance G c u₁ v₁ = freeRelativeResistance G c u₂ v₂ := by
  obtain ⟨σ, hσ⟩ := het h₁ h₂
  have hmap := freeRelativeResistance_map_iso σ c u₁ v₁
  rcases Sym2.eq_iff.mp hσ with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv] at hmap; exact hmap.symm
  · rw [hu, hv, freeRelativeResistance_symm] at hmap; exact hmap.symm

/-- On an edge-transitive graph, `freeEffectiveResistance` takes a constant value on all edges. -/
theorem freeEffectiveResistance_eq_of_isEdgeTransitive {G : SimpleGraph V}
    (het : G.IsEdgeTransitive) (c : ℝ) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    freeEffectiveResistance G c u₁ v₁ = freeEffectiveResistance G c u₂ v₂ := by
  obtain ⟨σ, hσ⟩ := het h₁ h₂
  have hmap := freeEffectiveResistance_map_iso σ c u₁ v₁
  rcases Sym2.eq_iff.mp hσ with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv] at hmap; exact hmap.symm
  · rw [hu, hv, freeEffectiveResistance_symm] at hmap; exact hmap.symm

/-- **Free node resistance curvature** `p^{free}_i = 1 - (1 / 2) * ∑ j ~ i, c * ω^{free}_{ij}` on
a locally finite simple graph `G`. -/
noncomputable def freeNodeCurvature (G : SimpleGraph V) (c : ℝ) (i : V)
    [Fintype (G.neighborSet i)] : ℝ :=
  1 - (1 / 2 : ℝ) * ∑ j ∈ G.neighborFinset i, c * freeEffectiveResistance G c i j

/-- Definitional equation for `freeNodeCurvature`. -/
theorem freeNodeCurvature_def (G : SimpleGraph V) (c : ℝ) (i : V)
    [Fintype (G.neighborSet i)] :
    freeNodeCurvature G c i =
      1 - (1 / 2 : ℝ) * ∑ j ∈ G.neighborFinset i, c * freeEffectiveResistance G c i j := by
  unfold freeNodeCurvature; rfl

/-- Expression of `freeNodeCurvature` in terms of `freeRelativeResistance`. -/
theorem freeNodeCurvature_eq_sub_half_sum_relativeResistance (G : SimpleGraph V) (c : ℝ) (i : V)
    [Fintype (G.neighborSet i)] :
    freeNodeCurvature G c i =
      1 - (1 / 2 : ℝ) * ∑ j ∈ G.neighborFinset i, freeRelativeResistance G c i j := by
  rw [freeNodeCurvature_def]
  simp_rw [freeRelativeResistance_def]

/-- Evaluation of `freeNodeCurvature` when all incident edges have equal `freeRelativeResistance`.
-/
theorem freeNodeCurvature_eq_of_const {G : SimpleGraph V} (c : ℝ) {i : V}
    [Fintype (G.neighborSet i)] {d : ℕ} (hdeg : G.degree i = d) {ρ : ℝ}
    (hconst : ∀ j, G.Adj i j → freeRelativeResistance G c i j = ρ) :
    freeNodeCurvature G c i = 1 - (d : ℝ) / 2 * ρ := by
  rw [freeNodeCurvature_eq_sub_half_sum_relativeResistance]
  have hsum : ∑ j ∈ G.neighborFinset i, freeRelativeResistance G c i j =
      ∑ _j ∈ G.neighborFinset i, ρ :=
    Finset.sum_congr rfl fun j hj ↦ hconst j ((G.mem_neighborFinset i j).mp hj)
  rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg, nsmul_eq_mul]
  ring

/-- Isomorphism invariance of `freeNodeCurvature`. -/
theorem freeNodeCurvature_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : ℝ) (i : V) [Fintype (G.neighborSet i)] [Fintype (H.neighborSet (e i))] :
    freeNodeCurvature H c (e i) = freeNodeCurvature G c i := by
  rw [freeNodeCurvature_def, freeNodeCurvature_def]
  congr 2
  refine Finset.sum_bij' (fun k _ ↦ e.symm k) (fun j _ ↦ e j)
    (fun k hk ↦ (G.mem_neighborFinset i (e.symm k)).mpr
      (by simpa using e.symm.map_rel_iff.mpr ((H.mem_neighborFinset (e i) k).mp hk)))
    (fun j hj ↦ (H.mem_neighborFinset (e i) (e j)).mpr
      (e.map_rel_iff.mpr ((G.mem_neighborFinset i j).mp hj)))
    (fun k _ ↦ e.apply_symm_apply k)
    (fun j _ ↦ e.symm_apply_apply j)
    (fun k _ ↦ ?_)
  rw [← freeEffectiveResistance_map_iso e c i (e.symm k), e.apply_symm_apply]

/-- **Free link resistance curvature** `κ^{free}_{ij} = 2 * (p^{free}_i + p^{free}_j) /
ω^{free}_{ij}` on edges `i ~ j` (and `0` otherwise). -/
noncomputable def freeLinkCurvature (G : SimpleGraph V) (c : ℝ) (i j : V)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] : ℝ :=
  @ite ℝ (G.Adj i j) (Classical.propDecidable _)
    (2 * (freeNodeCurvature G c i + freeNodeCurvature G c j) / freeEffectiveResistance G c i j) 0

/-- Definitional equation for `freeLinkCurvature`. -/
theorem freeLinkCurvature_def (G : SimpleGraph V) (c : ℝ) (i j : V)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    freeLinkCurvature G c i j = @ite ℝ (G.Adj i j) (Classical.propDecidable _)
      (2 * (freeNodeCurvature G c i + freeNodeCurvature G c j) /
        freeEffectiveResistance G c i j) 0 := by
  unfold freeLinkCurvature; rfl

/-- Evaluation of `freeLinkCurvature` on an active edge `G.Adj i j`. -/
theorem freeLinkCurvature_eq_of_adj {G : SimpleGraph V} (c : ℝ) {i j : V}
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] (hadj : G.Adj i j) :
    freeLinkCurvature G c i j =
      2 * (freeNodeCurvature G c i + freeNodeCurvature G c j) /
        freeEffectiveResistance G c i j := by
  rw [freeLinkCurvature_def]; simp only [hadj, ↓reduceIte]

/-- `freeLinkCurvature` vanishes on non-adjacent vertex pairs. -/
theorem freeLinkCurvature_eq_zero_of_not_adj {G : SimpleGraph V} (c : ℝ) {i j : V}
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] (hnadj : ¬ G.Adj i j) :
    freeLinkCurvature G c i j = 0 := by
  rw [freeLinkCurvature_def]; simp only [hnadj, ↓reduceIte]

/-- `freeLinkCurvature` vanishes on the diagonal. -/
@[simp, grind =]
theorem freeLinkCurvature_self (G : SimpleGraph V) (c : ℝ) (i : V)
    [Fintype (G.neighborSet i)] : freeLinkCurvature G c i i = 0 :=
  freeLinkCurvature_eq_zero_of_not_adj c (G.loopless.irrefl i)

/-- Symmetry of `freeLinkCurvature`. -/
theorem freeLinkCurvature_symm (G : SimpleGraph V) (c : ℝ) (i j : V)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    freeLinkCurvature G c i j = freeLinkCurvature G c j i := by
  by_cases h : G.Adj i j
  · rw [freeLinkCurvature_eq_of_adj c h, freeLinkCurvature_eq_of_adj c h.symm,
      add_comm (freeNodeCurvature G c i), freeEffectiveResistance_symm]
  · rw [freeLinkCurvature_eq_zero_of_not_adj c h,
      freeLinkCurvature_eq_zero_of_not_adj c (fun h' ↦ h h'.symm)]

end FreeEffectiveResistance

/-! ### 2. Negative Curvature: Infinite Regular Trees (§4.1 L344) -/

section RegularTreeCurvature

private lemma induce_adj_effectiveResistance_eq_inv_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {c : ℝ} (hc : 0 < c) {S : Finset V} {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) (hadj : G.Adj u v) :
    (weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)).effectiveResistance
      ⟨u, hu⟩ ⟨v, hv⟩ = c⁻¹ := by
  classical
  have hadjS : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
  have hbr : (G.induce (S : Set V)).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (hacyc.induce _)) hadjS
  let N := weightedResistorNetwork (G.induce (S : Set V)) (fun _ ↦ c)
  have hsup : N.supportGraph = G.induce (S : Set V) :=
    weightedResistorNetwork_supportGraph _ (fun _ _ ↦ hc)
  have hadjN : N.supportGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rw [hsup]; exact hadjS
  have hrel : relativeResistance N ⟨u, hu⟩ ⟨v, hv⟩ = 1 :=
    (relativeResistance_eq_one_iff_isBridge hadjN).mpr (by rwa [hsup])
  rw [relativeResistance_def, weightedResistorNetwork_conductance_of_adj hadjS hc.le] at hrel
  exact eq_inv_of_mul_eq_one_right hrel

/-- On any acyclic simple graph `G` with uniform conductance `c > 0`, every edge has free effective
resistance equal to `c⁻¹`. -/
theorem freeEffectiveResistance_eq_inv_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {c : ℝ} (hc : 0 < c) {u v : V} (hadj : G.Adj u v) :
    freeEffectiveResistance G c u v = c⁻¹ := by
  refine le_antisymm ?_ ?_
  · classical
    let S : Finset V := {u, v}
    have hu : u ∈ S := Finset.mem_insert_self u {v}
    have hv : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hadjS : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    have hR := induce_adj_effectiveResistance_eq_inv_of_isAcyclic hacyc hc hu hv hadj
    exact (freeEffectiveResistance_le_induce c hu hv hadjS.reachable).trans_eq hR
  · exact le_freeEffectiveResistance_of_forall c hadj.reachable fun S hu hv _ ↦
      (induce_adj_effectiveResistance_eq_inv_of_isAcyclic hacyc hc hu hv hadj).ge

/-- On any acyclic simple graph `G` with uniform conductance `c > 0`, every edge has free relative
resistance equal to `1`. -/
theorem freeRelativeResistance_eq_one_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {c : ℝ} (hc : 0 < c) {u v : V} (hadj : G.Adj u v) :
    freeRelativeResistance G c u v = 1 := by
  rw [freeRelativeResistance_def, freeEffectiveResistance_eq_inv_of_isAcyclic hacyc hc hadj,
    mul_inv_cancel₀ hc.ne']

/-- Effective resistance on the infinite `d`-regular tree (`regularTreeGraph d`): every edge
`u ~ v` has `freeEffectiveResistance = c⁻¹`. -/
theorem freeEffectiveResistance_regularTreeGraph (d : ℕ) {c : ℝ} (hc : 0 < c)
    {u v : SimpleGraph.RegularTreeVertex d} (hadj : (SimpleGraph.regularTreeGraph d).Adj u v) :
    freeEffectiveResistance (SimpleGraph.regularTreeGraph d) c u v = c⁻¹ :=
  freeEffectiveResistance_eq_inv_of_isAcyclic (SimpleGraph.isTree_regularTreeGraph d).isAcyclic hc
    hadj

/-- Relative resistance on the infinite `d`-regular tree (`regularTreeGraph d`): every edge
`u ~ v` has `freeRelativeResistance = 1`. -/
theorem freeRelativeResistance_regularTreeGraph (d : ℕ) {c : ℝ} (hc : 0 < c)
    {u v : SimpleGraph.RegularTreeVertex d} (hadj : (SimpleGraph.regularTreeGraph d).Adj u v) :
    freeRelativeResistance (SimpleGraph.regularTreeGraph d) c u v = 1 :=
  freeRelativeResistance_eq_one_of_isAcyclic (SimpleGraph.isTree_regularTreeGraph d).isAcyclic hc
    hadj

/-- Node resistance curvature on the infinite `d`-regular tree:
`freeNodeCurvature (regularTreeGraph d) c v = 1 - d / 2` for every vertex `v`. -/
theorem freeNodeCurvature_regularTreeGraph (d : ℕ) {c : ℝ} (hc : 0 < c)
    (v : SimpleGraph.RegularTreeVertex d) :
    freeNodeCurvature (SimpleGraph.regularTreeGraph d) c v = 1 - (d : ℝ) / 2 := by
  rw [freeNodeCurvature_eq_of_const c (SimpleGraph.degree_regularTreeGraph d v) (ρ := 1)
    fun _ hadj ↦ freeRelativeResistance_regularTreeGraph d hc hadj, mul_one]

/-- For `d > 2`, every vertex of `regularTreeGraph d` has strictly negative node resistance
curvature `1 - d / 2 < 0`. -/
theorem freeNodeCurvature_regularTreeGraph_neg {d : ℕ} (hd : 2 < d) {c : ℝ} (hc : 0 < c)
    (v : SimpleGraph.RegularTreeVertex d) :
    freeNodeCurvature (SimpleGraph.regularTreeGraph d) c v < 0 := by
  rw [freeNodeCurvature_regularTreeGraph d hc v]
  have hd' : (2 : ℝ) < d := Nat.cast_lt.mpr hd
  linarith

/-- Link resistance curvature on the infinite `d`-regular tree:
`freeLinkCurvature (regularTreeGraph d) c u v = 2 * c * (2 - d)` for every edge `u ~ v`. -/
theorem freeLinkCurvature_regularTreeGraph (d : ℕ) {c : ℝ} (hc : 0 < c)
    {u v : SimpleGraph.RegularTreeVertex d} (hadj : (SimpleGraph.regularTreeGraph d).Adj u v) :
    freeLinkCurvature (SimpleGraph.regularTreeGraph d) c u v = 2 * c * (2 - (d : ℝ)) := by
  rw [freeLinkCurvature_eq_of_adj c hadj, freeNodeCurvature_regularTreeGraph d hc u,
    freeNodeCurvature_regularTreeGraph d hc v, freeEffectiveResistance_regularTreeGraph d hc hadj]
  field_simp [hc.ne']
  ring

/-- For `d > 2` and `c > 0`, every link of `regularTreeGraph d` has strictly negative link
resistance curvature. -/
theorem freeLinkCurvature_regularTreeGraph_neg {d : ℕ} (hd : 2 < d) {c : ℝ} (hc : 0 < c)
    {u v : SimpleGraph.RegularTreeVertex d} (hadj : (SimpleGraph.regularTreeGraph d).Adj u v) :
    freeLinkCurvature (SimpleGraph.regularTreeGraph d) c u v < 0 := by
  rw [freeLinkCurvature_regularTreeGraph d hc hadj]
  have hd' : (2 : ℝ) < d := Nat.cast_lt.mpr hd
  nlinarith

end RegularTreeCurvature

/-! ### 3. General Torus Lower Bound and Box-Foster Upper Bound Machinery -/

section TorusAndBoxMachinery

/-- **Torus lower bound on free relative resistance**: if every finite induced subgraph of `G`
embeds injectively into arbitrarily large finite connected `d`-regular edge-transitive graphs `H`,
then `2 / d ≤ freeRelativeResistance G c u₀ v₀`. -/
theorem torus_lower_bound {V : Type*} {G : SimpleGraph V} {c : ℝ} (hc : 0 < c)
    {u₀ v₀ : V} (hadj₀ : G.Adj u₀ v₀) {d : ℕ} (hd : 0 < d)
    (htorus : ∀ (S : Finset V) (K : ℕ), 1 ≤ K →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
        H.Connected ∧ H.IsRegularOfDegree d ∧ H.IsEdgeTransitive ∧ K ≤ Fintype.card W ∧
        ∃ f : G.induce (S : Set V) →g H, Function.Injective f) :
    2 / (d : ℝ) ≤ freeRelativeResistance G c u₀ v₀ := by
  rw [freeRelativeResistance_def]
  have hc_ne : c ≠ 0 := hc.ne'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← div_le_iff₀' hc, show (2 / (d : ℝ)) / c = 2 * c⁻¹ / (d : ℝ) by ring]
  refine le_freeEffectiveResistance_of_forall c hadj₀.reachable fun S hu₀ hv₀ _ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * c⁻¹ / ((d : ℝ) * ε))
  let K' := max K 1
  have hK1 : 1 ≤ K' := le_max_right K 1
  have hK' : 2 * c⁻¹ / ((d : ℝ) * ε) < (K' : ℝ) :=
    lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))
  obtain ⟨W, _, H, _, hconn, hreg, het, hcard, f, hinj⟩ := htorus S K' hK1
  have hadjS : (G.induce (S : Set V)).Adj ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ := hadj₀
  have hadjH : H.Adj (f ⟨u₀, hu₀⟩) (f ⟨v₀, hv₀⟩) := f.map_adj hadjS
  have hray := effectiveResistance_weightedResistorNetwork_le_of_inj_hom f hinj c hadjS.reachable
  rw [weightedResistorNetwork_const_eq_resistorNetwork H hc,
    ← SimpleGraph.effectiveResistance_def,
    het.effectiveResistance_eq_of_isRegularOfDegree hconn hreg (inv_pos.mpr hc) hadjH] at hray
  have hW_pos : (0 : ℝ) < Fintype.card W :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos 0) (hK1.trans hcard))
  have hcardR : (K' : ℝ) ≤ Fintype.card W := Nat.cast_le.mpr hcard
  have hsmall : 2 * c⁻¹ / ((Fintype.card W : ℝ) * (d : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hW_pos hd_pos)]
    have hmul := (div_lt_iff₀ (mul_pos hd_pos hε)).mp hK'
    have hle2 : (K' : ℝ) * ((d : ℝ) * ε) ≤ (Fintype.card W : ℝ) * ((d : ℝ) * ε) :=
      mul_le_mul_of_nonneg_right hcardR (mul_pos hd_pos hε).le
    linarith
  have hsplit : 2 * c⁻¹ / (d : ℝ) =
      2 * ((Fintype.card W : ℝ) - 1) / ((Fintype.card W : ℝ) * (d : ℝ)) * c⁻¹ +
        2 * c⁻¹ / ((Fintype.card W : ℝ) * (d : ℝ)) := by
    field_simp [hW_pos.ne', hd_pos.ne', hc_ne]
    ring
  linarith

/-- **Box-Foster upper bound**: on an edge-transitive graph `G`, if an interior subset `I ⊆ B`
has induced degree at least `d` inside `B`, then
`(d / 2) * |I| * freeRelativeResistance G c u₀ v₀ ≤ |B|`. -/
theorem box_foster_upper_bound {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (het : G.IsEdgeTransitive) {c : ℝ} (hc : 0 < c) {u₀ v₀ : V}
    (hadj₀ : G.Adj u₀ v₀) {B I : Finset V} (hBne : B.Nonempty) (hIB : I ⊆ B) {d : ℕ}
    (hdeg : ∀ (x : V) (hx : x ∈ I), d ≤ (G.induce (B : Set V)).degree ⟨x, hIB hx⟩) :
    (d : ℝ) / 2 * (I.card : ℝ) * freeRelativeResistance G c u₀ v₀ ≤ (B.card : ℝ) := by
  classical
  let H := G.induce (B : Set V)
  let N := weightedResistorNetwork H (fun _ ↦ c)
  have hsup : N.supportGraph = H := weightedResistorNetwork_supportGraph H (fun _ _ ↦ hc)
  let ρ := freeRelativeResistance G c u₀ v₀
  have hρ_nn : 0 ≤ ρ := freeRelativeResistance_nonneg G hc.le u₀ v₀
  have hedge_le : ∀ e ∈ H.edgeFinset, ρ ≤ relativeResistanceSym2 N e := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hconst : ρ = freeRelativeResistance G c a.1 b.1 :=
      freeRelativeResistance_eq_of_isEdgeTransitive het c hadj₀ he
    rw [hconst, freeRelativeResistance_def, relativeResistanceSym2_mk, relativeResistance_def,
      weightedResistorNetwork_conductance_of_adj he hc.le]
    exact mul_le_mul_of_nonneg_left
      (freeEffectiveResistance_le_induce c a.2 b.2 (SimpleGraph.Adj.reachable he)) hc.le
  have hfoster : (H.edgeFinset.card : ℝ) * ρ ≤ (B.card : ℝ) - 1 := by
    calc (H.edgeFinset.card : ℝ) * ρ
        = ∑ _e ∈ H.edgeFinset, ρ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ H.edgeFinset, relativeResistanceSym2 N e := Finset.sum_le_sum hedge_le
      _ = ∑ e ∈ N.supportGraph.edgeFinset, relativeResistanceSym2 N e := by
          congr 1; simp [hsup]
      _ = (Fintype.card B : ℝ) - (componentCount N : ℝ) :=
          sum_edgeFinset_relativeResistanceSym2_eq N
      _ ≤ (B.card : ℝ) - 1 := by
          have hcardB : Fintype.card B = B.card := Fintype.card_coe B
          have : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
          have : Finite N.supportGraph.ConnectedComponent :=
            Finite.of_surjective _ Quot.exists_rep
          have : Nonempty N.supportGraph.ConnectedComponent :=
            ⟨N.supportGraph.connectedComponentMk (Classical.arbitrary B)⟩
          have hcomp : 1 ≤ (componentCount N : ℝ) := by
            rw [componentCount_def]
            exact_mod_cast Nat.card_pos (α := N.supportGraph.ConnectedComponent)
          rw [hcardB]; linarith
  have hdeg_sum : (d : ℝ) / 2 * (I.card : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    let I' : Finset B := B.attach.filter fun b ↦ b.1 ∈ I
    have hcard_eq : I'.card = I.card := by
      have hmap : I'.map ⟨Subtype.val, Subtype.val_injective⟩ = I := by
        ext v
        simp only [I', Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨a, _, haI, hEq⟩ ↦ hEq ▸ haI, fun hv ↦ ⟨v, hIB hv, hv, rfl⟩⟩
      rw [← hmap, Finset.card_map]
    have hsum1 : d * I.card ≤ ∑ b : B, H.degree b := by
      calc d * I.card
          = d * I'.card := by rw [hcard_eq]
        _ = ∑ _b ∈ I', d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ I', H.degree b :=
            Finset.sum_le_sum fun b hb ↦ hdeg b.1 (Finset.mem_filter.mp hb).2
        _ ≤ ∑ b : B, H.degree b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I')
              (fun _ _ _ ↦ Nat.zero_le _)
    have htwice : d * I.card ≤ 2 * H.edgeFinset.card :=
      hsum1.trans_eq H.sum_degrees_eq_twice_card_edges
    have htwiceR : (d : ℝ) * (I.card : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast htwice
    linarith
  have h1 : (d : ℝ) / 2 * (I.card : ℝ) * ρ ≤ (H.edgeFinset.card : ℝ) * ρ :=
    mul_le_mul_of_nonneg_right hdeg_sum hρ_nn
  linarith

/-- Asymptotic ratio lemma deducing `ρ ≤ b / a` from quadratic box bounds
`a * (M - 1)^2 * ρ ≤ b * (M + 1)^2` for all `M ≥ 1`. -/
theorem le_div_of_box_foster {a b ρ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbox : ∀ M : ℕ, 1 ≤ M → a * ((M : ℝ) - 1) ^ 2 * ρ ≤ b * ((M : ℝ) + 1) ^ 2) :
    ρ ≤ b / a := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := ρ - b / a
  have hδ : 0 < δ := sub_pos.mpr hlt
  have haδ : 0 < a * δ := mul_pos ha hδ
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((4 * b + 1) / (a * δ) + 2)
  let M : ℕ := max M₀ 2
  have hM1 : 1 ≤ M := by omega
  have hM_gt : (4 * b + 1) / (a * δ) + 2 < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left M₀ 2))
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast le_max_right M₀ 2
  have hineq := hbox M hM1
  have hρ_eq : ρ = b / a + δ := by simp [δ]
  rw [hρ_eq] at hineq
  have hdiff : a * ((M : ℝ) - 1) ^ 2 * (b / a + δ) =
      b * ((M : ℝ) - 1) ^ 2 + a * δ * ((M : ℝ) - 1) ^ 2 := by
    field_simp [ha.ne']
  rw [hdiff] at hineq
  have hbound : a * δ * ((M : ℝ) - 1) ^ 2 ≤ 4 * b * (M : ℝ) := by linarith
  have hdiv : 4 * b + 1 < a * δ * ((M : ℝ) - 2) := by
    have := (div_lt_iff₀ haδ).mp (by linarith : (4 * b + 1) / (a * δ) < (M : ℝ) - 2)
    linarith
  have hbig : 4 * b * (M : ℝ) < a * δ * ((M : ℝ) - 1) ^ 2 := by
    have h1 : (4 * b + 1) * (M : ℝ) ≤ a * δ * ((M : ℝ) - 2) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv.le (by positivity)
    have h2 : ((M : ℝ) - 2) * (M : ℝ) < ((M : ℝ) - 1) ^ 2 := by ring_nf; linarith
    have h3 : a * δ * (((M : ℝ) - 2) * (M : ℝ)) < a * δ * ((M : ℝ) - 1) ^ 2 :=
      mul_lt_mul_of_pos_left h2 haδ
    nlinarith
  linarith

end TorusAndBoxMachinery

/-! ### 4. Edge-Transitivity of the Three Planar Lattices -/

section PlanarLatticeEdgeTransitivity

/-- Helper deducing `G.IsEdgeTransitive` when every directed edge can be mapped to a fixed
base edge `(u₀, v₀)` by a graph automorphism. -/
theorem isEdgeTransitive_of_toBase {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V}
    (htoBase : ∀ ⦃u v : V⦄, G.Adj u v → ∃ σ : G ≃g G, σ u = u₀ ∧ σ v = v₀) :
    G.IsEdgeTransitive := by
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ₁, h1u, h1v⟩ := htoBase h₁
  obtain ⟨σ₂, h2u, h2v⟩ := htoBase h₂
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  change s(σ₂.symm (σ₁ u₁), σ₂.symm (σ₁ v₁)) = s(u₂, v₂)
  rw [h1u, h1v, ← h2u, ← h2v, σ₂.symm_apply_apply, σ₂.symm_apply_apply]

/-- Edge-transitivity of the 2D integer lattice `SimpleGraph.intLatticeGraph 2`. -/
theorem intLatticeGraph_two_isEdgeTransitive :
    (SimpleGraph.intLatticeGraph 2).IsEdgeTransitive := by
  have htoBase : ∀ ⦃u v : Fin 2 → ℤ⦄, (SimpleGraph.intLatticeGraph 2).Adj u v →
      ∃ σ : SimpleGraph.intLatticeGraph 2 ≃g SimpleGraph.intLatticeGraph 2,
        σ u = 0 ∧ σ v = Combinatorics.Grid.intAxisPoint 2 0 1 := by
    intro u v hadj
    let t := SimpleGraph.intLatticeTranslateIso (-u)
    have hadj' : (SimpleGraph.intLatticeGraph 2).Adj 0 (v - u) := by
      have hm := t.map_rel_iff.mpr hadj
      have htu : t u = 0 := by simp [t]
      have htv : t v = v - u := by simp [t, sub_eq_add_neg]
      rwa [htu, htv] at hm
    obtain ⟨i, hi, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj'
    have h0i : ∀ j : Fin 2, j ≠ i → (v - u) j = 0 := fun j hj ↦ (hi j hj).symm
    have hval : (v - u) i = 1 ∨ (v - u) i = -1 := by
      have h0 : (0 : Fin 2 → ℤ) i = 0 := rfl
      rw [h0, zero_sub, abs_neg] at habs
      exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs
    have hcases :
        ∃ τ : SimpleGraph.intLatticeGraph 2 ≃g SimpleGraph.intLatticeGraph 2,
          τ 0 = 0 ∧ τ (v - u) = Combinatorics.Grid.intAxisPoint 2 0 1 := by
      rcases hval with hv1 | hvm1
      · refine ⟨SimpleGraph.intLatticeSwapCoordIso (Equiv.swap 0 i), ?_, ?_⟩
        · ext j; simp
        · ext j
          simp only [SimpleGraph.intLatticeSwapCoordIso_apply, Equiv.symm_swap,
            Combinatorics.Grid.intAxisPoint_apply]
          by_cases hj : j = 0
          · subst hj; simp [hv1]
          · have hne : Equiv.swap 0 i j ≠ i := fun heq ↦ hj (by
              have := congrArg (Equiv.swap 0 i) heq; simpa using this)
            simp [hj, h0i _ hne]
      · let φ := (SimpleGraph.intLatticeFlipCoordIso i).trans
          (SimpleGraph.intLatticeSwapCoordIso (Equiv.swap 0 i))
        refine ⟨φ, ?_, ?_⟩
        · ext j; simp [φ, RelIso.trans_apply]
        · ext j
          simp only [φ, RelIso.trans_apply, SimpleGraph.intLatticeSwapCoordIso_apply,
            Equiv.symm_swap, SimpleGraph.intLatticeFlipCoordIso_apply,
            Combinatorics.Grid.intAxisPoint_apply]
          by_cases hj : j = 0
          · subst hj; simp [hvm1]
          · have hne : Equiv.swap 0 i j ≠ i := fun heq ↦ hj (by
              have := congrArg (Equiv.swap 0 i) heq; simpa using this)
            simp [hj, hne, h0i _ hne]
    obtain ⟨τ, hτ0, hτ1⟩ := hcases
    refine ⟨t.trans τ, ?_, ?_⟩
    · simp [RelIso.trans_apply, t, hτ0]
    · simp only [RelIso.trans_apply, t, SimpleGraph.intLatticeTranslateIso_apply]
      rwa [← sub_eq_add_neg]
  exact isEdgeTransitive_of_toBase htoBase

/-- Edge-transitivity of `SimpleGraph.triangularLatticeGraph`. -/
theorem triangularLatticeGraph_isEdgeTransitive :
    SimpleGraph.triangularLatticeGraph.IsEdgeTransitive := by
  have htoBase : ∀ ⦃u v : ℤ × ℤ⦄, SimpleGraph.triangularLatticeGraph.Adj u v →
      ∃ σ : SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph,
        σ u = (0, 0) ∧ σ v = (1, 0) := by
    intro u v hadj
    let t := SimpleGraph.triangularTranslateIso (-u)
    have htu : t u = (0, 0) := by simp only [t, SimpleGraph.triangularTranslateIso_apply]; abel
    have htv : t v = v - u := by simp only [t, SimpleGraph.triangularTranslateIso_apply]; abel
    have hadj' : SimpleGraph.triangularLatticeGraph.Adj (0, 0) (v - u) := by
      have hm := t.map_rel_iff.mpr hadj
      rwa [htu, htv] at hm
    have hmem : v - u ∈ SimpleGraph.triangularNeighbors (0, 0) :=
      SimpleGraph.mem_triangularNeighbors.mpr hadj'
    rw [SimpleGraph.triangularNeighbors_def] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, zero_add, zero_sub] at hmem
    rcases hmem with hv | hv | hv | hv | hv | hv
    · exact ⟨t, htu, by rw [htv, hv]⟩
    · refine ⟨t.trans SimpleGraph.triangularNegIso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu]
      · simp [RelIso.trans_apply, htv, hv]
    · refine ⟨t.trans SimpleGraph.triangularSwapIso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu]
      · simp [RelIso.trans_apply, htv, hv]
    · refine ⟨t.trans ProbabilityTheory.triangularRot60Iso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, ProbabilityTheory.triangularRot60_def]
      · simp [RelIso.trans_apply, htv, hv, ProbabilityTheory.triangularRot60_def]
    · refine ⟨t.trans (ProbabilityTheory.triangularRot60Iso.trans
          SimpleGraph.triangularSwapIso), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, ProbabilityTheory.triangularRot60_def]
      · simp [RelIso.trans_apply, htv, hv, ProbabilityTheory.triangularRot60_def]
    · refine ⟨t.trans (SimpleGraph.triangularNegIso.trans
          (ProbabilityTheory.triangularRot60Iso.trans SimpleGraph.triangularSwapIso)), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, ProbabilityTheory.triangularRot60_def]
      · simp [RelIso.trans_apply, htv, hv, ProbabilityTheory.triangularRot60_def]
  exact isEdgeTransitive_of_toBase htoBase

/-- Explicit 3-element neighbor finset of a vertex in `ProbabilityTheory.hexGraph`. -/
def hexGraphNeighbors (z : ProbabilityTheory.HexVertex) :
    Finset ProbabilityTheory.HexVertex :=
  {ProbabilityTheory.hexNeighbor z 0, ProbabilityTheory.hexNeighbor z 1,
    ProbabilityTheory.hexNeighbor z 2}

/-- Definitional equation for `hexGraphNeighbors`. -/
theorem hexGraphNeighbors_def (z : ProbabilityTheory.HexVertex) :
    hexGraphNeighbors z =
      {ProbabilityTheory.hexNeighbor z 0, ProbabilityTheory.hexNeighbor z 1,
        ProbabilityTheory.hexNeighbor z 2} := by
  unfold hexGraphNeighbors; rfl

/-- Membership in `hexGraphNeighbors z` characterizes adjacency in `ProbabilityTheory.hexGraph`. -/
@[simp, grind =]
theorem mem_hexGraphNeighbors {z w : ProbabilityTheory.HexVertex} :
    w ∈ hexGraphNeighbors z ↔ ProbabilityTheory.hexGraph.Adj z w := by
  rw [hexGraphNeighbors_def, ProbabilityTheory.hexGraph_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp

/-- Every vertex of `ProbabilityTheory.hexGraph` has exactly `3` neighbors in `hexGraphNeighbors`.
-/
@[simp, grind =]
theorem card_hexGraphNeighbors (z : ProbabilityTheory.HexVertex) :
    (hexGraphNeighbors z).card = 3 := by
  rcases z with ⟨⟨x, y⟩, b⟩
  rw [hexGraphNeighbors_def]
  cases b
  · rw [ProbabilityTheory.hexNeighbor_false_zero, ProbabilityTheory.hexNeighbor_false_one,
      ProbabilityTheory.hexNeighbor_false_two,
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  · rw [ProbabilityTheory.hexNeighbor_true_zero, ProbabilityTheory.hexNeighbor_true_one,
      ProbabilityTheory.hexNeighbor_true_two,
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- Scoped `Fintype` instance on neighbor sets of `ProbabilityTheory.hexGraph`. -/
scoped instance instFintypeHexGraphNeighborSet (z : ProbabilityTheory.HexVertex) :
    Fintype (ProbabilityTheory.hexGraph.neighborSet z) :=
  Fintype.ofFinset (hexGraphNeighbors z) fun _ ↦ mem_hexGraphNeighbors

/-- `neighborFinset` of `ProbabilityTheory.hexGraph` equals `hexGraphNeighbors`. -/
@[scoped simp]
theorem hexGraph_neighborFinset (z : ProbabilityTheory.HexVertex) :
    ProbabilityTheory.hexGraph.neighborFinset z = hexGraphNeighbors z := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, mem_hexGraphNeighbors]

/-- Every vertex of `ProbabilityTheory.hexGraph` has degree `3`. -/
@[scoped simp]
theorem hexGraph_degree (z : ProbabilityTheory.HexVertex) :
    ProbabilityTheory.hexGraph.degree z = 3 := by
  rw [← ProbabilityTheory.hexGraph.card_neighborFinset_eq_degree, hexGraph_neighborFinset,
    card_hexGraphNeighbors]

/-- `ProbabilityTheory.hexGraph` is `3`-regular. -/
theorem hexGraph_isRegularOfDegree : ProbabilityTheory.hexGraph.IsRegularOfDegree 3 :=
  hexGraph_degree

/-- Coordinate-level characterization of adjacency in `ProbabilityTheory.hexGraph`. -/
theorem hexGraph_adj_iff_bool (u v : ProbabilityTheory.HexVertex) :
    ProbabilityTheory.hexGraph.Adj u v ↔
      (u.2 = true ∧ v.2 = false ∧
        ((v.1.1 = u.1.1 ∧ v.1.2 = u.1.2) ∨
         (v.1.1 = u.1.1 + 1 ∧ v.1.2 = u.1.2) ∨
         (v.1.1 = u.1.1 ∧ v.1.2 + 1 = u.1.2))) ∨
      (u.2 = false ∧ v.2 = true ∧
        ((u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ∨
         (u.1.1 = v.1.1 + 1 ∧ u.1.2 = v.1.2) ∨
         (u.1.1 = v.1.1 ∧ u.1.2 + 1 = v.1.2))) := by
  have hex3 : ∀ P : Fin 3 → Prop, (∃ j : Fin 3, P j) ↔ P 0 ∨ P 1 ∨ P 2 := fun P ↦
    ⟨fun ⟨j, hj⟩ ↦ by
       fin_cases j <;> [exact Or.inl hj; exact Or.inr (Or.inl hj); exact Or.inr (Or.inr hj)],
     by rintro (h | h | h) <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]⟩
  rw [ProbabilityTheory.hexGraph_adj, hex3]
  rcases u with ⟨⟨ux, uy⟩, ub⟩
  rcases v with ⟨⟨vx, vy⟩, vb⟩
  cases ub
  · rw [ProbabilityTheory.hexNeighbor_false_zero, ProbabilityTheory.hexNeighbor_false_one,
      ProbabilityTheory.hexNeighbor_false_two]
    cases vb
    · simp
    · simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero, Bool.false_eq_true,
        false_and, true_and, and_true, false_or]
      omega
  · rw [ProbabilityTheory.hexNeighbor_true_zero, ProbabilityTheory.hexNeighbor_true_one,
      ProbabilityTheory.hexNeighbor_true_two]
    cases vb
    · simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero, Bool.true_eq_false,
        false_and, true_and, and_true, or_false]
      omega
    · simp

/-- Translation automorphism `(p, b) ↦ (p + t, b)` of `ProbabilityTheory.hexGraph`. -/
def hexGraphTranslateIso (t : ℤ × ℤ) :
    ProbabilityTheory.hexGraph ≃g ProbabilityTheory.hexGraph where
  toFun z := (z.1 + t, z.2)
  invFun z := (z.1 - t, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right z.1 t) rfl
  right_inv z := Prod.ext (sub_add_cancel z.1 t) rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨⟨ux, uy⟩, ub⟩
    rcases v with ⟨⟨vx, vy⟩, vb⟩
    rcases t with ⟨tx, ty⟩
    simp only [Equiv.coe_fn_mk, hexGraph_adj_iff_bool, Prod.mk_add_mk]
    cases ub <;> cases vb <;> simp <;> omega

/-- Central inversion `(p, b) ↦ (-p, !b)` as an automorphism of `ProbabilityTheory.hexGraph`. -/
def hexGraphNegIso : ProbabilityTheory.hexGraph ≃g ProbabilityTheory.hexGraph where
  toFun z := (-z.1, !z.2)
  invFun z := (-z.1, !z.2)
  left_inv z := by rcases z with ⟨p, b⟩; simp
  right_inv z := by rcases z with ⟨p, b⟩; simp
  map_rel_iff' {u v} := by
    rcases u with ⟨⟨ux, uy⟩, ub⟩
    rcases v with ⟨⟨vx, vy⟩, vb⟩
    simp only [Equiv.coe_fn_mk, hexGraph_adj_iff_bool, Prod.neg_mk]
    cases ub <;> cases vb <;> simp <;> omega

/-- Rotation `(p, b) ↦ (if b then (-p.2, p.1 - p.2) else (-p.2, p.1 - p.2 - 1), b)` by `120°`
as an automorphism of `ProbabilityTheory.hexGraph`. -/
def hexGraphRot120Iso : ProbabilityTheory.hexGraph ≃g ProbabilityTheory.hexGraph where
  toFun z := (if z.2 then (-z.1.2, z.1.1 - z.1.2) else (-z.1.2, z.1.1 - z.1.2 - 1), z.2)
  invFun z := (if z.2 then (z.1.2 - z.1.1, -z.1.1) else (z.1.2 - z.1.1 + 1, -z.1.1), z.2)
  left_inv z := by rcases z with ⟨⟨x, y⟩, b⟩; cases b <;> simp; omega
  right_inv z := by rcases z with ⟨⟨x, y⟩, b⟩; cases b <;> simp; omega
  map_rel_iff' {u v} := by
    rcases u with ⟨⟨ux, uy⟩, ub⟩
    rcases v with ⟨⟨vx, vy⟩, vb⟩
    simp only [Equiv.coe_fn_mk, hexGraph_adj_iff_bool]
    cases ub <;> cases vb <;> simp <;> omega

/-- Edge-transitivity of `ProbabilityTheory.hexGraph`. -/
theorem hexGraph_isEdgeTransitive : ProbabilityTheory.hexGraph.IsEdgeTransitive := by
  have htoBase : ∀ ⦃u v : ProbabilityTheory.HexVertex⦄,
      ProbabilityTheory.hexGraph.Adj u v → u.2 = true →
      ∃ σ : ProbabilityTheory.hexGraph ≃g ProbabilityTheory.hexGraph,
        σ u = ((0, 0), true) ∧ σ v = ((0, 0), false) := by
    intro u v hadj hu
    let t := hexGraphTranslateIso (-u.1)
    have hadj' : ProbabilityTheory.hexGraph.Adj (t u) (t v) := t.map_rel_iff.mpr hadj
    rw [hexGraph_adj_iff_bool] at hadj'
    have htu : t u = ((0, 0), true) := Prod.ext (add_neg_cancel u.1) hu
    have htv_spec : (t v).2 = false ∧
        (((t v).1.1 = 0 ∧ (t v).1.2 = 0) ∨
         ((t v).1.1 = 1 ∧ (t v).1.2 = 0) ∨
         ((t v).1.1 = 0 ∧ (t v).1.2 = -1)) := by
      rcases hadj' with ⟨_, hvb, h⟩ | ⟨huf, _, _⟩
      · refine ⟨hvb, ?_⟩
        rw [htu] at h; simp only at h; omega
      · rw [htu] at huf; simp at huf
    rcases htv_spec with ⟨hvb, hcases⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨t, htu, Prod.ext (Prod.ext h1 h2) hvb⟩
    · refine ⟨t.trans hexGraphRot120Iso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, hexGraphRot120Iso]
      · have htv : t v = ((1, 0), false) := Prod.ext (Prod.ext h1 h2) hvb
        simp [RelIso.trans_apply, htv, hexGraphRot120Iso]
    · refine ⟨t.trans (hexGraphRot120Iso.trans hexGraphRot120Iso), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, hexGraphRot120Iso]
      · have htv : t v = ((0, -1), false) := Prod.ext (Prod.ext h1 h2) hvb
        simp [RelIso.trans_apply, htv, hexGraphRot120Iso]
  have htoBaseAny : ∀ ⦃u v : ProbabilityTheory.HexVertex⦄,
      ProbabilityTheory.hexGraph.Adj u v →
      ∃ σ : ProbabilityTheory.hexGraph ≃g ProbabilityTheory.hexGraph,
        s(σ u, σ v) = s(((0, 0), true), ((0, 0), false)) := by
    intro u v hadj
    by_cases hu : u.2 = true
    · obtain ⟨σ, hσu, hσv⟩ := htoBase hadj hu
      exact ⟨σ, by rw [hσu, hσv]⟩
    · have hu' : u.2 = false := Bool.eq_false_iff.mpr hu
      have hv : v.2 = true := by
        rcases (hexGraph_adj_iff_bool u v).mp hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩
        · exact absurd (hu'.symm.trans h1) Bool.false_ne_true
        · exact h2
      obtain ⟨σ, hσv, hσu⟩ := htoBase hadj.symm hv
      exact ⟨σ, by rw [hσv, hσu, Sym2.eq_swap]⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ₁, h1'⟩ := htoBaseAny h₁
  obtain ⟨σ₂, h2'⟩ := htoBaseAny h₂
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  have hmap : s((σ₁.trans σ₂.symm) u₁, (σ₁.trans σ₂.symm) v₁) =
      (s(σ₁ u₁, σ₁ v₁)).map σ₂.symm := rfl
  rw [hmap, h1', ← h2']
  simp [Sym2.map_mk]

end PlanarLatticeEdgeTransitivity

attribute [nolint defsWithUnderscore]
  freeEffectiveResistance freeRelativeResistance freeNodeCurvature freeLinkCurvature
  hexGraphNeighbors instFintypeHexGraphNeighborSet hexGraphTranslateIso hexGraphNegIso
  hexGraphRot120Iso

end Papers.arxiv_2201_06385

end
