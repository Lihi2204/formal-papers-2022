/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random $G_{k\text{-out}}$ Multigraph and Equitable Colouring Model $G_{k,q}$

Canonical definitions and basic probability-space APIs for Section 1 of Deepak Bal, Alan Frieze,
and Paweł Prałat, *Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`):

- `OutChoice`, `outGraph`, `kOutProb`: the random multigraph $G_{k\text{-out}}(n)$
  on vertex set `Fin n` where each vertex independently chooses a uniformly random $k$-element
  subset of distinct neighbours from `Fin n \ {v}`.
- `OutInjChoice`, `outGraphInj`, `forgetOrder`, `kOutInjProb`: the ordered
  injection presentation (`k!`-to-`1` measure-preserving cover of `OutChoice n k`) used in
  sequential edge-exposure arguments.
- `equitableColor`, `ColouredOutConfig`, `colouredOutColoring`,
  `colouredOutProb`: the randomly coloured multigraph $G_{k,q}(n)$ obtained by uniformly
  assigning $kn$ tokens equitably partitioned among $q$ colours (each appearing
  $\lfloor kn/q \rfloor$ or $\lfloor kn/q \rfloor + 1$ times) to the $kn$ edges of
  $G_{k\text{-out}}(n)$.
- `Whp`: asymptotic high-probability predicate (`Filter.Tendsto P Filter.atTop (nhds 1)`).
- Non-vacuity witnesses on `n = 4, k = 2, q = 3`.

## Source correspondence

- `Rkout.tex` (Section 1, lines 236–244):
  `Whp`, `OutChoice`, `outGraph`, `kOutProb`, `equitableColor`,
  `ColouredOutConfig`, `colouredOutColoring`, `colouredOutProb`.

## Formalization Notes

None in this module (definitions only).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2210_01327

open Graph

/-! ### Random $k$-out Multigraph $G_{k\text{-out}}(n)$ -/

section OutGraph

/-- Configuration space for $G_{k\text{-out}}(n)$: each vertex `v : Fin n` chooses a `k`-element
subset of `Finset.univ.erase v`. -/
def OutChoice (n k : ℕ) : Type :=
  ∀ v : Fin n, {s : Finset (Fin n) // s ∈ (Finset.univ.erase v).powersetCard k}
deriving DecidableEq

instance instFintypeOutChoice (n k : ℕ) : Fintype (OutChoice n k) := by
  change Fintype (∀ v : Fin n, {s : Finset (Fin n) // s ∈ (Finset.univ.erase v).powersetCard k})
  infer_instance

instance instMeasurableSpaceOutChoice (n k : ℕ) : MeasurableSpace (OutChoice n k) := ⊤

instance instMeasurableSingletonClassOutChoice (n k : ℕ) :
    MeasurableSingletonClass (OutChoice n k) :=
  ⟨fun _ ↦ trivial⟩

/-- Ordered injection configuration space for $G_{k\text{-out}}(n)$: each vertex `v : Fin n`
chooses an injection `Fin k ↪ {u : Fin n // u ≠ v}`. -/
def OutInjChoice (n k : ℕ) : Type :=
  ∀ v : Fin n, Fin k ↪ {u : Fin n // u ≠ v}
deriving DecidableEq

noncomputable instance instFintypeOutInjChoice (n k : ℕ) : Fintype (OutInjChoice n k) := by
  classical
  change Fintype (∀ v : Fin n, Fin k ↪ {u : Fin n // u ≠ v})
  infer_instance

instance instMeasurableSpaceOutInjChoice (n k : ℕ) : MeasurableSpace (OutInjChoice n k) := ⊤

instance instMeasurableSingletonClassOutInjChoice (n k : ℕ) :
    MeasurableSingletonClass (OutInjChoice n k) :=
  ⟨fun _ ↦ trivial⟩

/-- Forget ordering of an `OutInjChoice n k` by taking the image `k`-set at each vertex. -/
def forgetOrder {n k : ℕ} (f : OutInjChoice n k) : OutChoice n k :=
  fun v ↦ ⟨Finset.univ.image (fun j ↦ (f v j).1), Finset.mem_powersetCard.mpr
    ⟨fun u hu ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_erase.mpr ⟨(f v j).2, Finset.mem_univ _⟩,
    by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦
        (f v).injective (Subtype.ext hj)), Finset.card_univ, Fintype.card_fin]⟩⟩

/-- Canonical sorted `j`-th chosen neighbour of `v` in `S : OutChoice n k`. -/
def outNeighbor {n k : ℕ} (S : OutChoice n k) (v : Fin n) (j : Fin k) : Fin n :=
  (S v).1.orderEmbOfFin ((Finset.mem_powersetCard.mp (S v).2).2) j

@[simp]
theorem outNeighbor_mem {n k : ℕ} (S : OutChoice n k) (v : Fin n) (j : Fin k) :
    outNeighbor S v j ∈ (S v).1 :=
  Finset.orderEmbOfFin_mem _ _ j

theorem outNeighbor_ne {n k : ℕ} (S : OutChoice n k) (v : Fin n) (j : Fin k) :
    outNeighbor S v j ≠ v :=
  Finset.ne_of_mem_erase
    ((Finset.mem_powersetCard.mp (S v).2).1 (outNeighbor_mem S v j))

theorem outNeighbor_injective {n k : ℕ} (S : OutChoice n k) (v : Fin n) :
    Function.Injective (outNeighbor S v) :=
  (Finset.orderEmbOfFin _ _).injective

/-- The multigraph `outGraph S : Graph (Fin n) (Fin n × Fin k)` realized by `S : OutChoice n k`,
with edge `(v, j)` linking `v` to its `j`-th chosen neighbour `outNeighbor S v j`. -/
def outGraph {n k : ℕ} (S : OutChoice n k) : Graph (Fin n) (Fin n × Fin k) where
  vertexSet := Set.univ
  IsLink e x y :=
    (x = e.1 ∧ y = outNeighbor S e.1 e.2) ∨ (y = e.1 ∧ x = outNeighbor S e.1 e.2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding of `IsLink` in `outGraph S`. -/
@[simp]
theorem outGraph_isLink {n k : ℕ} (S : OutChoice n k) (e : Fin n × Fin k) (x y : Fin n) :
    (outGraph S).IsLink e x y ↔
      (x = e.1 ∧ y = outNeighbor S e.1 e.2) ∨ (y = e.1 ∧ x = outNeighbor S e.1 e.2) :=
  Iff.rfl

/-- Vertex set of `outGraph S` is `Set.univ`. -/
@[simp]
theorem vertexSet_outGraph {n k : ℕ} (S : OutChoice n k) :
    V(outGraph S) = Set.univ := rfl

/-- Edge set of `outGraph S` is `Set.univ`. -/
@[simp]
theorem edgeSet_outGraph {n k : ℕ} (S : OutChoice n k) :
    E(outGraph S) = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  exact ⟨e.1, outNeighbor S e.1 e.2, (outGraph_isLink S e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Every `outGraph S` is loopless. -/
instance instLooplessOutGraph {n k : ℕ} (S : OutChoice n k) : (outGraph S).Loopless where
  not_isLoopAt e x h := by
    have hl : (outGraph S).IsLink e x x := isLink_self_iff.mpr h
    rcases (outGraph_isLink S e x x).mp hl with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact outNeighbor_ne S e.1 e.2 hy.symm
    · exact outNeighbor_ne S e.1 e.2 hx.symm

/-- The multigraph `outGraphInj f : Graph (Fin n) (Fin n × Fin k)` realized by an ordered
injection choice `f : OutInjChoice n k`. -/
def outGraphInj {n k : ℕ} (f : OutInjChoice n k) : Graph (Fin n) (Fin n × Fin k) where
  vertexSet := Set.univ
  IsLink e x y := (x = e.1 ∧ y = (f e.1 e.2).1) ∨ (y = e.1 ∧ x = (f e.1 e.2).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem outGraphInj_isLink {n k : ℕ} (f : OutInjChoice n k) (e : Fin n × Fin k) (x y : Fin n) :
    (outGraphInj f).IsLink e x y ↔
      (x = e.1 ∧ y = (f e.1 e.2).1) ∨ (y = e.1 ∧ x = (f e.1 e.2).1) :=
  Iff.rfl

@[simp]
theorem vertexSet_outGraphInj {n k : ℕ} (f : OutInjChoice n k) :
    V(outGraphInj f) = Set.univ := rfl

@[simp]
theorem edgeSet_outGraphInj {n k : ℕ} (f : OutInjChoice n k) :
    E(outGraphInj f) = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  exact ⟨e.1, (f e.1 e.2).1, (outGraphInj_isLink f e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

instance instLooplessOutGraphInj {n k : ℕ} (f : OutInjChoice n k) :
    (outGraphInj f).Loopless where
  not_isLoopAt e x h := by
    have hl : (outGraphInj f).IsLink e x x := isLink_self_iff.mpr h
    rcases (outGraphInj_isLink f e x x).mp hl with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact (f e.1 e.2).2 hy.symm
    · exact (f e.1 e.2).2 hx.symm

/-- Exact cardinality of `OutChoice n k`. -/
theorem card_outChoice (n k : ℕ) :
    Fintype.card (OutChoice n k) = ((n - 1).choose k) ^ n := by
  have hpi : Fintype.card (OutChoice n k) =
      ∏ v : Fin n, ((Finset.univ.erase v).powersetCard k).card := by
    let α := fun v : Fin n ↦ ↥((Finset.univ.erase v).powersetCard k)
    have h1 : Fintype.card (OutChoice n k) = Fintype.card (∀ v : Fin n, α v) :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1, Fintype.card_pi]
    refine Finset.prod_congr rfl fun v _ ↦ Fintype.card_coe _
  rw [hpi]
  have hterm : ∀ v : Fin n, ((Finset.univ.erase v).powersetCard k).card = (n - 1).choose k :=
    fun v ↦ by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `OutInjChoice n k`. -/
theorem card_outInjChoice (n k : ℕ) :
    Fintype.card (OutInjChoice n k) = ((n - 1).descFactorial k) ^ n := by
  classical
  have hpi : Fintype.card (OutInjChoice n k) =
      Fintype.card (∀ v : Fin n, Fin k ↪ {u : Fin n // u ≠ v}) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hpi, Fintype.card_pi]
  have hterm : ∀ v : Fin n,
      Fintype.card (Fin k ↪ {u : Fin n // u ≠ v}) = (n - 1).descFactorial k := fun v ↦ by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Nonemptiness of `OutChoice n k` whenever `k ≤ n - 1` (including `n = 0, k = 0`). -/
theorem nonempty_outChoice {n k : ℕ} (hk : k ≤ n - 1) : Nonempty (OutChoice n k) := by
  rw [← Fintype.card_pos_iff, card_outChoice]
  exact pow_pos (Nat.choose_pos hk) n

/-- Nonemptiness of `OutInjChoice n k` whenever `k ≤ n - 1`. -/
theorem nonempty_outInjChoice {n k : ℕ} (hk : k ≤ n - 1) : Nonempty (OutInjChoice n k) := by
  rw [← Fintype.card_pos_iff, card_outInjChoice]
  exact pow_pos (Nat.descFactorial_pos.mpr hk) n

/-- Vertex-wise edge permutation aligning `outGraphInj f` with `outGraph (forgetOrder f)`. -/
noncomputable def injOrderPerm {n k : ℕ} (f : OutInjChoice n k) (v : Fin n) :
    Equiv.Perm (Fin k) := by
  classical
  let s := (forgetOrder f v).1
  have hs : s.card = k := (Finset.mem_powersetCard.mp (forgetOrder f v).2).2
  let g : Fin k → Fin k := fun j ↦
    ((s.orderIsoOfFin hs).symm ⟨(f v j).1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
  have hg_inj : Function.Injective g := fun j₁ j₂ hj ↦ by
    have hval := congrArg (fun idx ↦ ((s.orderIsoOfFin hs idx).1 : Fin n)) hj
    simp only [g, OrderIso.apply_symm_apply] at hval
    exact (f v).injective (Subtype.ext hval)
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)

@[simp]
theorem outNeighbor_forgetOrder_injOrderPerm {n k : ℕ} (f : OutInjChoice n k)
    (v : Fin n) (j : Fin k) :
    outNeighbor (forgetOrder f) v (injOrderPerm f v j) = (f v j).1 := by
  classical
  dsimp [injOrderPerm, outNeighbor]
  let s := (forgetOrder f v).1
  have hs : s.card = k := (Finset.mem_powersetCard.mp (forgetOrder f v).2).2
  have hmem : (f v j).1 ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have heq : s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm ⟨(f v j).1, hmem⟩) = (f v j).1 := by
    have h1 := congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨(f v j).1, hmem⟩)
    exact h1
  exact heq

/-- Canonical edge permutation on `Fin n × Fin k` induced by `injOrderPerm f`. -/
noncomputable def injEdgePerm {n k : ℕ} (f : OutInjChoice n k) :
    Equiv.Perm (Fin n × Fin k) where
  toFun e := (e.1, injOrderPerm f e.1 e.2)
  invFun e := (e.1, (injOrderPerm f e.1).symm e.2)
  left_inv e := by simp
  right_inv e := by simp

/-- Graph isomorphism between `outGraphInj f` and `outGraph (forgetOrder f)` fixing vertices. -/
noncomputable def outGraphInjIsoOutGraph {n k : ℕ} (f : OutInjChoice n k) :
    Iso (outGraphInj f) (outGraph (forgetOrder f)) where
  vertexEquiv := Equiv.subtypeEquiv (Equiv.refl (Fin n)) (fun _ ↦ by simp)
  edgeEquiv := Equiv.subtypeEquiv (injEdgePerm f) (fun _ ↦ by simp)
  map_isLink_iff e x y := by
    simp only [outGraph_isLink, outGraphInj_isLink, Equiv.subtypeEquiv_apply, Equiv.refl_apply,
      injEdgePerm, Equiv.coe_fn_mk, outNeighbor_forgetOrder_injOrderPerm]

/-- Uniform probability measure on `OutChoice n k` defining $G_{k\text{-out}}(n)$. -/
noncomputable def kOutProb (n k : ℕ) : Measure (OutChoice n k) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Uniform probability measure on `OutInjChoice n k`. -/
noncomputable def kOutInjProb (n k : ℕ) : Measure (OutInjChoice n k) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Whenever `k ≤ n - 1`, `kOutProb n k` is a probability measure. -/
theorem isProbabilityMeasure_kOutProb {n k : ℕ} (hk : k ≤ n - 1) :
    IsProbabilityMeasure (kOutProb n k) := by
  have : Nonempty (OutChoice n k) := nonempty_outChoice hk
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

/-- Whenever `k ≤ n - 1`, `kOutInjProb n k` is a probability measure. -/
theorem isProbabilityMeasure_kOutInjProb {n k : ℕ} (hk : k ≤ n - 1) :
    IsProbabilityMeasure (kOutInjProb n k) := by
  have : Nonempty (OutInjChoice n k) := nonempty_outInjChoice hk
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

private lemma card_fiber_forgetOrder_vertex (n k : ℕ) (v : Fin n)
    (s : {s : Finset (Fin n) // s ∈ (Finset.univ.erase v).powersetCard k}) :
    Fintype.card {g : Fin k ↪ {u : Fin n // u ≠ v} //
        Finset.univ.image (fun j ↦ (g j).1) = s.1} = k.factorial := by
  classical
  have hs_card : s.1.card = k := (Finset.mem_powersetCard.mp s.2).2
  have hs_sub : ∀ x ∈ s.1, x ≠ v := fun x hx ↦
    Finset.ne_of_mem_erase ((Finset.mem_powersetCard.mp s.2).1 hx)
  let e : {g : Fin k ↪ {u : Fin n // u ≠ v} //
      Finset.univ.image (fun j ↦ (g j).1) = s.1} ≃ Equiv.Perm (Fin k) :=
    { toFun := fun ⟨g, hg⟩ ↦ by
        let fn : Fin k → Fin k := fun j ↦
          ((s.1.orderIsoOfFin hs_card).symm ⟨(g j).1, hg ▸ Finset.mem_image.mpr
            ⟨j, Finset.mem_univ _, rfl⟩⟩)
        have hfn_inj : Function.Injective fn := fun j₁ j₂ hj ↦ by
          have hval := congrArg (fun idx ↦ ((s.1.orderIsoOfFin hs_card idx).1 : Fin n)) hj
          simp only [fn, OrderIso.apply_symm_apply] at hval
          exact g.injective (Subtype.ext hval)
        exact Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr
          ⟨hfn_inj, rfl⟩)
      invFun := fun σ ↦
        ⟨⟨fun j ↦ ⟨s.1.orderEmbOfFin hs_card (σ j), hs_sub _
            (Finset.orderEmbOfFin_mem _ _ _)⟩,
          fun j₁ j₂ h ↦ σ.injective ((s.1.orderEmbOfFin hs_card).injective (Subtype.mk.inj h))⟩,
        by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ _
          · intro hx
            let idx := (s.1.orderIsoOfFin hs_card).symm ⟨x, hx⟩
            refine ⟨σ.symm idx, ?_⟩
            change (s.1.orderIsoOfFin hs_card (σ (σ.symm idx))).1 = x
            rw [σ.apply_symm_apply]
            exact congrArg Subtype.val ((s.1.orderIsoOfFin hs_card).apply_symm_apply ⟨x, hx⟩)⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        ext j
        have hmem : (g j).1 ∈ s.1 := hg ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have h0 : s.1.orderEmbOfFin hs_card
            ((s.1.orderIsoOfFin hs_card).symm ⟨(g j).1, hmem⟩) = (g j).1 := by
          rw [← Finset.coe_orderIsoOfFin_apply s.1 hs_card]
          exact congrArg Subtype.val
            ((s.1.orderIsoOfFin hs_card).apply_symm_apply ⟨(g j).1, hmem⟩)
        simpa [Equiv.ofBijective_apply] using congrArg Fin.val h0
      right_inv := fun σ ↦ by
        ext j
        simp only [Equiv.ofBijective_apply]
        change ((s.1.orderIsoOfFin hs_card).symm
          ⟨s.1.orderEmbOfFin hs_card (σ j), Finset.orderEmbOfFin_mem _ _ _⟩).1 = (σ j).1
        have hsub : (⟨s.1.orderEmbOfFin hs_card (σ j),
            Finset.orderEmbOfFin_mem _ _ _⟩ : s.1) = s.1.orderIsoOfFin hs_card (σ j) :=
          Subtype.ext (Finset.coe_orderIsoOfFin_apply s.1 hs_card (σ j)).symm
        rw [hsub, OrderIso.symm_apply_apply] }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- Every `S : OutChoice n k` has exactly `(k!)^n` preimages in `OutInjChoice n k` under
`forgetOrder`. -/
theorem card_fiber_forgetOrder (n k : ℕ) (S : OutChoice n k) :
    Fintype.card {f : OutInjChoice n k // forgetOrder f = S} = (k.factorial) ^ n := by
  let e : {f : OutInjChoice n k // forgetOrder f = S} ≃
      ∀ v : Fin n, {g : Fin k ↪ {u : Fin n // u ≠ v} //
        Finset.univ.image (fun j ↦ (g j).1) = (S v).1} :=
    { toFun := fun ⟨f, hf⟩ v ↦ ⟨f v, congrArg (fun T : OutChoice n k ↦ (T v).1) hf⟩
      invFun := fun g ↦ ⟨fun v ↦ (g v).1, funext fun v ↦ Subtype.ext (g v).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp_rw [card_fiber_forgetOrder_vertex, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pushing forward `kOutInjProb n k` along `forgetOrder` yields `kOutProb n k`. -/
theorem map_forgetOrder_kOutInjProb {n k : ℕ} (hk : k ≤ n - 1) :
    (kOutInjProb n k).map forgetOrder = kOutProb n k := by
  classical
  have : Nonempty (OutChoice n k) := nonempty_outChoice hk
  have : Nonempty (OutInjChoice n k) := nonempty_outInjChoice hk
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  have h_real : ((kOutInjProb n k) (forgetOrder ⁻¹' A)).toReal =
      ((kOutProb n k) A).toReal := by
    rw [← measureReal_def, ← measureReal_def]
    have hpre : forgetOrder ⁻¹' A = ((Finset.univ.filter fun f ↦ forgetOrder f ∈ A : Finset _) :
        Set (OutInjChoice n k)) := by ext f; simp
    have hA_fin : A = ((Finset.univ.filter fun S ↦ S ∈ A : Finset _) : Set (OutChoice n k)) := by
      ext S; simp
    conv_lhs => rw [hpre]
    conv_rhs => rw [hA_fin]
    dsimp [kOutInjProb, kOutProb]
    rw [Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset]
    have hcard_pre :
        (Finset.univ.filter fun f : OutInjChoice n k ↦ forgetOrder f ∈ A).card =
          (Finset.univ.filter fun S : OutChoice n k ↦ S ∈ A).card * (k.factorial) ^ n := by
      have hpart : (Finset.univ.filter fun f : OutInjChoice n k ↦ forgetOrder f ∈ A).card =
          ∑ S ∈ Finset.univ.filter (fun S : OutChoice n k ↦ S ∈ A),
            (Finset.univ.filter fun f : OutInjChoice n k ↦ forgetOrder f = S).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := forgetOrder) (fun f hf ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)]
        refine Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card ?_
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hS).2, h⟩⟩
      rw [hpart]
      have hfib : ∀ S : OutChoice n k,
          (Finset.univ.filter fun f : OutInjChoice n k ↦ forgetOrder f = S).card =
            (k.factorial) ^ n := fun S ↦ by
        rw [← Fintype.card_subtype, card_fiber_forgetOrder]
      simp_rw [hfib, Finset.sum_const, smul_eq_mul]
    have hcard_tot : Fintype.card (OutInjChoice n k) =
        Fintype.card (OutChoice n k) * (k.factorial) ^ n := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (OutInjChoice n k)))
        (t := (Finset.univ : Finset (OutChoice n k))) (f := forgetOrder)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hpart
      rw [hpart]
      have hsum : ∑ S : OutChoice n k,
            ((Finset.univ : Finset (OutInjChoice n k)).filter fun f ↦ forgetOrder f = S).card =
          ∑ _S : OutChoice n k, (k.factorial) ^ n := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hfib : (Finset.univ.filter fun f : OutInjChoice n k ↦ forgetOrder f = S).card =
            (k.factorial) ^ n := by
          rw [← Fintype.card_subtype, card_fiber_forgetOrder]
        simpa [Finset.mem_univ] using hfib
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hcard_pre, hcard_tot, Nat.cast_mul, Nat.cast_mul]
    have hfac_ne : ((k.factorial ^ n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero k))
    exact mul_div_mul_right _ _ hfac_ne
  have hfin₁ : kOutInjProb n k (forgetOrder ⁻¹' A) ≠ ⊤ :=
    have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hk
    measure_ne_top _ _
  have hfin₂ : kOutProb n k A ≠ ⊤ :=
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hk
    measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂).mp h_real

theorem forgetOrder_apply {n k : ℕ} (f : OutInjChoice n k) (v : Fin n) :
    (forgetOrder f v).1 = Finset.univ.image (fun j ↦ (f v j).1) := rfl

theorem mem_forgetOrder_iff {n k : ℕ} (f : OutInjChoice n k) (v u : Fin n) :
    u ∈ (forgetOrder f v).1 ↔ ∃ j : Fin k, (f v j).1 = u := by
  simp [forgetOrder_apply]

theorem outNeighbor_mem_iff_exists {n k : ℕ} (S : OutChoice n k) (v u : Fin n) :
    u ∈ (S v).1 ↔ ∃ j : Fin k, outNeighbor S v j = u := by
  classical
  have hs : (S v).1.card = k := (Finset.mem_powersetCard.mp (S v).2).2
  constructor
  · intro hu
    let idx := ((S v).1.orderIsoOfFin hs).symm ⟨u, hu⟩
    refine ⟨idx, ?_⟩
    dsimp [outNeighbor]
    rw [← Finset.coe_orderIsoOfFin_apply (S v).1 hs]
    exact congrArg Subtype.val (((S v).1.orderIsoOfFin hs).apply_symm_apply ⟨u, hu⟩)
  · rintro ⟨j, rfl⟩
    exact outNeighbor_mem S v j

/-- Between any two vertices of `outGraph S`, there are at most two parallel edges. -/
theorem outGraph_multiplicity_le_two {n k : ℕ} (S : OutChoice n k) {x y : Fin n}
    {e₁ e₂ e₃ : Fin n × Fin k} (h₁ : (outGraph S).IsLink e₁ x y)
    (h₂ : (outGraph S).IsLink e₂ x y) (h₃ : (outGraph S).IsLink e₃ x y) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  have heq_of_fst : ∀ {a b : Fin n × Fin k},
      (outGraph S).IsLink a x y → (outGraph S).IsLink b x y → a.1 = b.1 → a = b := by
    intro a b ha hb hfst
    rcases ha with ⟨hx₁, hy₁⟩ | ⟨hy₁, hx₁⟩ <;> rcases hb with ⟨hx₂, hy₂⟩ | ⟨hy₂, hx₂⟩
    · have hnb : outNeighbor S a.1 a.2 = outNeighbor S b.1 b.2 := hy₁.symm.trans hy₂
      rw [hfst] at hnb
      exact Prod.ext hfst (outNeighbor_injective S b.1 hnb)
    · exact absurd (hy₁.symm.trans (hy₂.trans hfst.symm)) (outNeighbor_ne S a.1 a.2)
    · exact absurd (hx₁.symm.trans (hx₂.trans hfst.symm)) (outNeighbor_ne S a.1 a.2)
    · have hnb : outNeighbor S a.1 a.2 = outNeighbor S b.1 b.2 := hx₁.symm.trans hx₂
      rw [hfst] at hnb
      exact Prod.ext hfst (outNeighbor_injective S b.1 hnb)
  have hfst_mem : ∀ {a : Fin n × Fin k}, (outGraph S).IsLink a x y → a.1 = x ∨ a.1 = y := by
    intro a ha
    rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hfst_mem h₁ with h1x | h1y <;> rcases hfst_mem h₂ with h2x | h2y <;>
    rcases hfst_mem h₃ with h3x | h3y
  · exact Or.inl (heq_of_fst h₁ h₂ (h1x.trans h2x.symm))
  · exact Or.inl (heq_of_fst h₁ h₂ (h1x.trans h2x.symm))
  · exact Or.inr (Or.inl (heq_of_fst h₁ h₃ (h1x.trans h3x.symm)))
  · exact Or.inr (Or.inr (heq_of_fst h₂ h₃ (h2y.trans h3y.symm)))
  · exact Or.inr (Or.inr (heq_of_fst h₂ h₃ (h2x.trans h3x.symm)))
  · exact Or.inr (Or.inl (heq_of_fst h₁ h₃ (h1y.trans h3y.symm)))
  · exact Or.inl (heq_of_fst h₁ h₂ (h1y.trans h2y.symm))
  · exact Or.inl (heq_of_fst h₁ h₂ (h1y.trans h2y.symm))

theorem kOutProb_def (n k : ℕ) :
    kOutProb n k = ProbabilityTheory.uniformOn Set.univ := rfl

theorem kOutInjProb_def (n k : ℕ) :
    kOutInjProb n k = ProbabilityTheory.uniformOn Set.univ := rfl

theorem kOutProb_real_finset {n k : ℕ} (hk : k ≤ n - 1) (s : Finset (OutChoice n k)) :
    (kOutProb n k).real (s : Set (OutChoice n k)) =
      (s.card : ℝ) / (Fintype.card (OutChoice n k) : ℝ) := by
  have : Nonempty (OutChoice n k) := nonempty_outChoice hk
  rw [kOutProb_def, Finset.uniformOn_univ_real_finset]

theorem kOutInjProb_real_finset {n k : ℕ} (hk : k ≤ n - 1) (s : Finset (OutInjChoice n k)) :
    (kOutInjProb n k).real (s : Set (OutInjChoice n k)) =
      (s.card : ℝ) / (Fintype.card (OutInjChoice n k) : ℝ) := by
  have : Nonempty (OutInjChoice n k) := nonempty_outInjChoice hk
  rw [kOutInjProb_def, Finset.uniformOn_univ_real_finset]

theorem kOutProb_real_setOf {n k : ℕ} (hk : k ≤ n - 1) (P : OutChoice n k → Prop)
    [DecidablePred P] :
    (kOutProb n k).real {S | P S} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (OutChoice n k) : ℝ) := by
  have hset : {S : OutChoice n k | P S} = ((Finset.univ.filter P : Finset _) : Set _) := by
    ext S; simp
  rw [hset, kOutProb_real_finset hk]

theorem kOutInjProb_real_setOf {n k : ℕ} (hk : k ≤ n - 1) (P : OutInjChoice n k → Prop)
    [DecidablePred P] :
    (kOutInjProb n k).real {f | P f} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (OutInjChoice n k) : ℝ) := by
  have hset : {f : OutInjChoice n k | P f} = ((Finset.univ.filter P : Finset _) : Set _) := by
    ext f; simp
  rw [hset, kOutInjProb_real_finset hk]

end OutGraph

/-! ### Equitable Colourings and Randomly Coloured $G_{k,q}(n)$ -/

section ColouredOutGraph

/-- Canonical equitable colouring of `N` tokens into `q` colours (`0 < q`), assigning token `i`
colour `i % q`. Colours `< N % q` appear `N / q + 1` times and remaining colours appear `N / q`
times. -/
def equitableColor (N q : ℕ) (hq : 0 < q) (i : Fin N) : Fin q :=
  ⟨i.1 % q, Nat.mod_lt i.1 hq⟩

/-- Unfolding of `equitableColor`. -/
@[simp]
theorem equitableColor_val (N q : ℕ) (hq : 0 < q) (i : Fin N) :
    (equitableColor N q hq i).1 = i.1 % q := rfl

/-- Exact multiplicity of colour `c` under `equitableColor N q hq`. -/
theorem card_filter_equitableColor (N q : ℕ) (hq : 0 < q) (c : Fin q) :
    (Finset.univ.filter fun i : Fin N ↦ equitableColor N q hq i = c).card =
      if c.1 < N % q then N / q + 1 else N / q := by
  have hbij :
      (Finset.univ.filter fun i : Fin N ↦ equitableColor N q hq i = c).card =
        (Finset.range (if c.1 < N % q then N / q + 1 else N / q)).card := by
    refine Finset.card_bij (fun i _ ↦ i.1 / q) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hdiv ↦ ?_)
      (fun t ht ↦ ?_)
    · have hc : i.1 % q = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
      have hdiv_lt : i.1 = q * (i.1 / q) + c.1 := by rw [← hc]; exact (Nat.div_add_mod i.1 q).symm
      have hN : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
      rw [Finset.mem_range]
      split_ifs with hlt
      · by_contra hge
        have h1 : N / q + 1 ≤ i.1 / q := not_lt.mp hge
        have : q * (N / q + 1) ≤ q * (i.1 / q) := Nat.mul_le_mul_left q h1
        have : N < i.1 := by nlinarith [Nat.mod_lt N hq]
        exact absurd this (not_lt.mpr i.2.le)
      · by_contra hge
        have h1 : N / q ≤ i.1 / q := not_lt.mp hge
        have h2 : N % q ≤ c.1 := not_lt.mp hlt
        have : q * (N / q) + N % q ≤ q * (i.1 / q) + c.1 :=
          Nat.add_le_add (Nat.mul_le_mul_left q h1) h2
        omega
    · have hc₁ : i₁.1 % q = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have hc₂ : i₂.1 % q = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      ext
      rw [← Nat.div_add_mod i₁.1 q, ← Nat.div_add_mod i₂.1 q, hdiv, hc₁, hc₂]
    · rw [Finset.mem_range] at ht
      have hN : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
      have hltN : q * t + c.1 < N := by
        split_ifs at ht with hlt
        · have : t ≤ N / q := Nat.lt_succ_iff.mp ht
          have : q * t ≤ q * (N / q) := Nat.mul_le_mul_left q this
          omega
        · have : t + 1 ≤ N / q := ht
          have : q * (t + 1) ≤ q * (N / q) := Nat.mul_le_mul_left q this
          have hc_lt : c.1 < q := c.2
          have hmul : q * t + q = q * (t + 1) := by ring
          linarith [Nat.zero_le (N % q)]
      refine ⟨⟨q * t + c.1, hltN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, ?_⟩
      · change (q * t + c.1) % q = c.1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
      · dsimp only
        rw [Nat.mul_add_div hq, Nat.div_eq_of_lt c.2, add_zero]
  rw [hbij, Finset.card_range]

theorem card_filter_equitableColor_ge (N q : ℕ) (hq : 0 < q) (c : Fin q) :
    N / q ≤ (Finset.univ.filter fun i : Fin N ↦ equitableColor N q hq i = c).card := by
  rw [card_filter_equitableColor]; split_ifs <;> omega

theorem card_filter_equitableColor_le (N q : ℕ) (hq : 0 < q) (c : Fin q) :
    (Finset.univ.filter fun i : Fin N ↦ equitableColor N q hq i = c).card ≤ N / q + 1 := by
  rw [card_filter_equitableColor]; split_ifs <;> omega

/-- When `N ≤ q`, `equitableColor N q hq` is injective (each token receives a unique colour). -/
theorem equitableColor_injective_of_le {N q : ℕ} (hq : 0 < q) (hNq : N ≤ q) :
    Function.Injective (equitableColor N q hq) := by
  intro i₁ i₂ heq
  have h1 : i₁.1 % q = i₂.1 % q := congrArg Fin.val heq
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i₁.2 hNq),
    Nat.mod_eq_of_lt (lt_of_lt_of_le i₂.2 hNq)] at h1
  exact Fin.ext h1

/-- Wrapper type for token-to-edge bijections `Fin (k * n) ≃ Fin n × Fin k`. -/
abbrev ColorAssign (n k : ℕ) : Type :=
  Fin (k * n) ≃ Fin n × Fin k

/-- Discrete measurable space on `ColorAssign n k`. -/
scoped instance instMeasurableSpaceColorAssign (n k : ℕ) :
    MeasurableSpace (ColorAssign n k) := ⊤

scoped instance instMeasurableSingletonClassColorAssign (n k : ℕ) :
    MeasurableSingletonClass (ColorAssign n k) :=
  ⟨fun _ ↦ trivial⟩

/-- Configuration space for the randomly coloured multigraph $G_{k,q}(n)$: an out-choice graph
`S : OutChoice n k` paired with a token-to-edge bijection `Fin (k * n) ≃ Fin n × Fin k`. -/
abbrev ColouredOutConfig (n k : ℕ) : Type :=
  OutChoice n k × ColorAssign n k

/-- Ordered-injection configuration space for $G_{k,q}(n)$. -/
abbrev ColouredOutInjConfig (n k : ℕ) : Type :=
  OutInjChoice n k × ColorAssign n k

/-- Edge colouring of `Fin n × Fin k` induced by `ω : ColouredOutConfig n k`. -/
def colouredOutColoring {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k) :
    Fin n × Fin k → Fin q :=
  fun e ↦ equitableColor (k * n) q hq (ω.2.symm e)

/-- Edge colouring of `Fin n × Fin k` induced by `ω : ColouredOutInjConfig n k`. -/
def colouredOutInjColoring {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutInjConfig n k) :
    Fin n × Fin k → Fin q :=
  fun e ↦ equitableColor (k * n) q hq (ω.2.symm e)

/-- Uniform probability measure on `ColouredOutConfig n k` representing $G_{k,q}(n)$. -/
noncomputable def colouredOutProb (n k : ℕ) : Measure (ColouredOutConfig n k) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Uniform probability measure on `ColouredOutInjConfig n k`. -/
noncomputable def colouredOutInjProb (n k : ℕ) : Measure (ColouredOutInjConfig n k) :=
  ProbabilityTheory.uniformOn Set.univ

theorem nonempty_colorAssign (n k : ℕ) : Nonempty (ColorAssign n k) :=
  ⟨Fintype.equivOfCardEq (by simp [Nat.mul_comm])⟩

theorem nonempty_colouredOutConfig {n k : ℕ} (hk : k ≤ n - 1) :
    Nonempty (ColouredOutConfig n k) :=
  ⟨(Classical.choice (nonempty_outChoice hk), Classical.choice (nonempty_colorAssign n k))⟩

theorem nonempty_colouredOutInjConfig {n k : ℕ} (hk : k ≤ n - 1) :
    Nonempty (ColouredOutInjConfig n k) :=
  ⟨(Classical.choice (nonempty_outInjChoice hk), Classical.choice (nonempty_colorAssign n k))⟩

theorem isProbabilityMeasure_colouredOutProb {n k : ℕ} (hk : k ≤ n - 1) :
    IsProbabilityMeasure (colouredOutProb n k) := by
  have : Nonempty (ColouredOutConfig n k) := nonempty_colouredOutConfig hk
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

theorem isProbabilityMeasure_colouredOutInjProb {n k : ℕ} (hk : k ≤ n - 1) :
    IsProbabilityMeasure (colouredOutInjProb n k) := by
  have : Nonempty (ColouredOutInjConfig n k) := nonempty_colouredOutInjConfig hk
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

/-- Canonical coupling map from `ColouredOutInjConfig n k` to `ColouredOutConfig n k`,
relabelling edges at each vertex via `injEdgePerm f`. -/
noncomputable def forgetOrderConfig {n k : ℕ} (ω : ColouredOutInjConfig n k) :
    ColouredOutConfig n k :=
  (forgetOrder ω.1, ω.2.trans (injEdgePerm ω.1))

@[simp]
theorem colouredOutColoring_forgetOrderConfig {n k q : ℕ} (hq : 0 < q)
    (ω : ColouredOutInjConfig n k) (e : Fin n × Fin k) :
    colouredOutColoring hq (forgetOrderConfig ω) (injEdgePerm ω.1 e) =
      colouredOutInjColoring hq ω e := by
  change equitableColor (k * n) q hq
      ((ω.2.trans (injEdgePerm ω.1)).symm (injEdgePerm ω.1 e)) =
    equitableColor (k * n) q hq (ω.2.symm e)
  simp

/-- Pushing forward `colouredOutInjProb n k` along `forgetOrderConfig` yields
`colouredOutProb n k`. -/
theorem map_forgetOrderConfig_colouredOutInjProb {n k : ℕ} (hk : k ≤ n - 1) :
    (colouredOutInjProb n k).map (forgetOrderConfig (n := n) (k := k)) =
      colouredOutProb n k := by
  classical
  have : Nonempty (OutChoice n k) := nonempty_outChoice hk
  have : Nonempty (OutInjChoice n k) := nonempty_outInjChoice hk
  have : Nonempty (ColorAssign n k) := nonempty_colorAssign n k
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  have hcard_fib : ∀ ω : ColouredOutConfig n k,
      (Finset.univ.filter fun ω' : ColouredOutInjConfig n k ↦
          forgetOrderConfig ω' = ω).card = (k.factorial) ^ n := by
    rintro ⟨S, π⟩
    let e : {ω' : ColouredOutInjConfig n k // forgetOrderConfig ω' = (S, π)} ≃
        {f : OutInjChoice n k // forgetOrder f = S} :=
      { toFun := fun ⟨⟨f, π'⟩, h⟩ ↦ ⟨f, congrArg Prod.fst h⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨⟨f, π.trans (injEdgePerm f).symm⟩, by
          ext : 1
          · exact hf
          · change (π.trans (injEdgePerm f).symm).trans (injEdgePerm f) = π
            rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]⟩
        left_inv := fun ⟨⟨f, π'⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
          have h2 : π'.trans (injEdgePerm f) = π := congrArg Prod.snd h
          change π.trans (injEdgePerm f).symm = π'
          calc π.trans (injEdgePerm f).symm
              = (π'.trans (injEdgePerm f)).trans (injEdgePerm f).symm := by rw [← h2]
            _ = π' := by rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, card_fiber_forgetOrder]
  have h_real : ((colouredOutInjProb n k) (forgetOrderConfig ⁻¹' A)).toReal =
      ((colouredOutProb n k) A).toReal := by
    rw [← measureReal_def, ← measureReal_def]
    have hpre : forgetOrderConfig (n := n) (k := k) ⁻¹' A =
        ((Finset.univ.filter fun ω' ↦ forgetOrderConfig ω' ∈ A : Finset _) :
          Set (ColouredOutInjConfig n k)) := by ext ω'; simp
    have hA_fin : A = ((Finset.univ.filter fun ω ↦ ω ∈ A : Finset _) :
        Set (ColouredOutConfig n k)) := by ext ω; simp
    conv_lhs => rw [hpre]
    conv_rhs => rw [hA_fin]
    dsimp [colouredOutInjProb, colouredOutProb]
    rw [Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset]
    have hcard_pre :
        (Finset.univ.filter fun ω' : ColouredOutInjConfig n k ↦
            forgetOrderConfig ω' ∈ A).card =
          (Finset.univ.filter fun ω : ColouredOutConfig n k ↦ ω ∈ A).card *
            (k.factorial) ^ n := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun ω' : ColouredOutInjConfig n k ↦ forgetOrderConfig ω' ∈ A)
        (t := Finset.univ.filter fun ω : ColouredOutConfig n k ↦ ω ∈ A)
        (f := forgetOrderConfig)
        (fun ω' hω' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω').2⟩)
      rw [hpart]
      have hsum : ∑ ω ∈ Finset.univ.filter (fun ω : ColouredOutConfig n k ↦ ω ∈ A),
            ((Finset.univ.filter fun ω' : ColouredOutInjConfig n k ↦
              forgetOrderConfig ω' ∈ A).filter fun ω' ↦ forgetOrderConfig ω' = ω).card =
          ∑ ω ∈ Finset.univ.filter (fun ω : ColouredOutConfig n k ↦ ω ∈ A),
            (k.factorial) ^ n := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [← hcard_fib ω]
        congr 1; ext ω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hω).2, h⟩⟩
      rw [hsum, Finset.sum_const, smul_eq_mul]
    have hcard_tot : Fintype.card (ColouredOutInjConfig n k) =
        Fintype.card (ColouredOutConfig n k) * (k.factorial) ^ n := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (ColouredOutInjConfig n k)))
        (t := (Finset.univ : Finset (ColouredOutConfig n k)))
        (f := forgetOrderConfig) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hpart
      rw [hpart]
      have hsum : ∑ ω : ColouredOutConfig n k,
            (Finset.univ.filter fun ω' : ColouredOutInjConfig n k ↦
              forgetOrderConfig ω' = ω).card =
          ∑ _ω : ColouredOutConfig n k, (k.factorial) ^ n :=
        Finset.sum_congr rfl fun ω _ ↦ hcard_fib ω
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hcard_pre, hcard_tot, Nat.cast_mul, Nat.cast_mul]
    have hfac_ne : ((k.factorial ^ n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero k))
    exact mul_div_mul_right _ _ hfac_ne
  have hfin₁ : colouredOutInjProb n k (forgetOrderConfig ⁻¹' A) ≠ ⊤ :=
    have : IsProbabilityMeasure (colouredOutInjProb n k) :=
      isProbabilityMeasure_colouredOutInjProb hk
    measure_ne_top _ _
  have hfin₂ : colouredOutProb n k A ≠ ⊤ :=
    have : IsProbabilityMeasure (colouredOutProb n k) := isProbabilityMeasure_colouredOutProb hk
    measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂).mp h_real

theorem colouredOutColoring_def {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k)
    (e : Fin n × Fin k) :
    colouredOutColoring hq ω e = equitableColor (k * n) q hq (ω.2.symm e) := rfl

theorem colouredOutInjColoring_def {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutInjConfig n k)
    (e : Fin n × Fin k) :
    colouredOutInjColoring hq ω e = equitableColor (k * n) q hq (ω.2.symm e) := rfl

@[simp]
theorem forgetOrderConfig_fst {n k : ℕ} (ω : ColouredOutInjConfig n k) :
    (forgetOrderConfig ω).1 = forgetOrder ω.1 := rfl

@[simp]
theorem forgetOrderConfig_snd {n k : ℕ} (ω : ColouredOutInjConfig n k) :
    (forgetOrderConfig ω).2 = ω.2.trans (injEdgePerm ω.1) := rfl

/-- Uniform probability measure on `ColorAssign n k`. -/
noncomputable def colorAssignProb (n k : ℕ) : Measure (ColorAssign n k) :=
  ProbabilityTheory.uniformOn Set.univ

theorem isProbabilityMeasure_colorAssignProb (n k : ℕ) :
    IsProbabilityMeasure (colorAssignProb n k) := by
  have : Nonempty (ColorAssign n k) := nonempty_colorAssign n k
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

theorem colorAssignProb_def (n k : ℕ) :
    colorAssignProb n k = ProbabilityTheory.uniformOn Set.univ := rfl

theorem colouredOutProb_def (n k : ℕ) :
    colouredOutProb n k = ProbabilityTheory.uniformOn Set.univ := rfl

theorem colouredOutInjProb_def (n k : ℕ) :
    colouredOutInjProb n k = ProbabilityTheory.uniformOn Set.univ := rfl

theorem colorAssignProb_real_finset (n k : ℕ) (s : Finset (ColorAssign n k)) :
    (colorAssignProb n k).real (s : Set (ColorAssign n k)) =
      (s.card : ℝ) / (Fintype.card (ColorAssign n k) : ℝ) := by
  have : Nonempty (ColorAssign n k) := nonempty_colorAssign n k
  rw [colorAssignProb_def, Finset.uniformOn_univ_real_finset]

theorem colouredOutProb_real_finset {n k : ℕ} (hk : k ≤ n - 1)
    (s : Finset (ColouredOutConfig n k)) :
    (colouredOutProb n k).real (s : Set (ColouredOutConfig n k)) =
      (s.card : ℝ) / (Fintype.card (ColouredOutConfig n k) : ℝ) := by
  have : Nonempty (ColouredOutConfig n k) := nonempty_colouredOutConfig hk
  rw [colouredOutProb_def, Finset.uniformOn_univ_real_finset]

theorem colouredOutInjProb_real_finset {n k : ℕ} (hk : k ≤ n - 1)
    (s : Finset (ColouredOutInjConfig n k)) :
    (colouredOutInjProb n k).real (s : Set (ColouredOutInjConfig n k)) =
      (s.card : ℝ) / (Fintype.card (ColouredOutInjConfig n k) : ℝ) := by
  have : Nonempty (ColouredOutInjConfig n k) := nonempty_colouredOutInjConfig hk
  rw [colouredOutInjProb_def, Finset.uniformOn_univ_real_finset]

theorem colouredOutProb_real_setOf {n k : ℕ} (hk : k ≤ n - 1)
    (P : ColouredOutConfig n k → Prop) [DecidablePred P] :
    (colouredOutProb n k).real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (ColouredOutConfig n k) : ℝ) := by
  have hset : {ω : ColouredOutConfig n k | P ω} = ((Finset.univ.filter P : Finset _) : Set _) := by
    ext ω; simp
  rw [hset, colouredOutProb_real_finset hk]

theorem colouredOutInjProb_real_setOf {n k : ℕ} (hk : k ≤ n - 1)
    (P : ColouredOutInjConfig n k → Prop) [DecidablePred P] :
    (colouredOutInjProb n k).real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (ColouredOutInjConfig n k) : ℝ) := by
  have hset : {ω : ColouredOutInjConfig n k | P ω} =
      ((Finset.univ.filter P : Finset _) : Set _) := by
    ext ω; simp
  rw [hset, colouredOutInjProb_real_finset hk]

/-- Conditioning on a fixed `π : ColorAssign n k` gives a conditional bound over `OutInjChoice`. -/
theorem colouredOutInjProb_real_le_of_forall_colorAssign {n k : ℕ} (hk : k ≤ n - 1)
    (P : ColouredOutInjConfig n k → Prop) (p : ℝ)
    (hbound : ∀ π : ColorAssign n k,
      (kOutInjProb n k).real {f | P (f, π)} ≤ p) :
    (colouredOutInjProb n k).real {ω | P ω} ≤ p := by
  classical
  have hnon : 0 < (Fintype.card (OutInjChoice n k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_outInjChoice hk))
  have hpi_non : 0 < (Fintype.card (ColorAssign n k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_colorAssign n k))
  rw [colouredOutInjProb_real_setOf hk]
  have hcard : (Finset.univ.filter P).card =
      ∑ π : ColorAssign n k, (Finset.univ.filter fun f : OutInjChoice n k ↦ P (f, π)).card := by
    have h1 : (Finset.univ.filter P).card =
        (Finset.univ.sigma fun π : ColorAssign n k ↦
          Finset.univ.filter fun f : OutInjChoice n k ↦ P (f, π)).card := by
      refine Finset.card_bij (fun ω _ ↦ ⟨ω.2, ω.1⟩) (fun ω hω ↦ ?_)
        (fun ω₁ _ ω₂ _ h ↦ Prod.ext (eq_of_heq (Sigma.ext_iff.mp h).2) (Sigma.ext_iff.mp h).1)
        (fun ⟨π, f⟩ h ↦ ⟨(f, π), ?_, rfl⟩)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact (Finset.mem_filter.mp hω).2
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [h1, Finset.card_sigma]
  rw [hcard, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul,
    mul_comm (Fintype.card (OutInjChoice n k) : ℝ)]
  rw [div_le_iff₀ (mul_pos hpi_non hnon)]
  calc ∑ π : ColorAssign n k,
        ((Finset.univ.filter fun f : OutInjChoice n k ↦ P (f, π)).card : ℝ)
      ≤ ∑ _π : ColorAssign n k, p * (Fintype.card (OutInjChoice n k) : ℝ) := by
        refine Finset.sum_le_sum fun π _ ↦ ?_
        have hb := hbound π
        rw [kOutInjProb_real_setOf hk, div_le_iff₀ hnon] at hb
        exact hb
    _ = p * ((Fintype.card (ColorAssign n k) : ℝ) * (Fintype.card (OutInjChoice n k) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ColouredOutGraph

/-! ### With High Probability (`Whp`) Predicate and Non-Vacuity Witnesses -/

section Whp

/-- An asymptotic sequence of probabilities `P : ℕ → ℝ` holds *with high probability* (`Whp P`) if
`P n → 1` as `n → ∞`. -/
def Whp (P : ℕ → ℝ) : Prop :=
  Filter.Tendsto P Filter.atTop (nhds 1)

theorem whp_def (P : ℕ → ℝ) : Whp P ↔ Filter.Tendsto P Filter.atTop (nhds 1) := Iff.rfl

theorem Whp.mono {P Q : ℕ → ℝ} (hP : Whp P) (hle : ∀ᶠ n in Filter.atTop, P n ≤ Q n)
    (hQ1 : ∀ᶠ n in Filter.atTop, Q n ≤ 1) : Whp Q :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds hle hQ1

theorem Whp.of_one_sub_tendsto_zero {P : ℕ → ℝ}
    (h : Filter.Tendsto (fun n ↦ 1 - P n) Filter.atTop (nhds 0)) : Whp P := by
  have h' := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
  simpa [Whp] using h'

/-- Finite intersection of two `Whp` measurable events on a family of probability spaces is
`Whp`. -/
theorem Whp.and_prob {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (hprob : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (μ n))
    {A B : ∀ n, Set (Ω n)} (hBm : ∀ᶠ n in Filter.atTop, MeasurableSet (B n))
    (hA : Whp fun n ↦ (μ n).real (A n))
    (hB : Whp fun n ↦ (μ n).real (B n)) :
    Whp fun n ↦ (μ n).real (A n ∩ B n) := by
  apply Whp.of_one_sub_tendsto_zero
  have hle : ∀ᶠ n in Filter.atTop,
      0 ≤ 1 - (μ n).real (A n ∩ B n) ∧
      1 - (μ n).real (A n ∩ B n) ≤ (1 - (μ n).real (A n)) + (1 - (μ n).real (B n)) := by
    filter_upwards [hprob, hBm] with n hn hBmn
    have h_le1 : (μ n).real (A n ∩ B n) ≤ 1 := measureReal_le_one
    have h_union : (μ n).real (A n ∪ B n) ≤ 1 := measureReal_le_one
    have h_add : (μ n).real (A n) + (μ n).real (B n) ≤ 1 + (μ n).real (A n ∩ B n) := by
      have h_inc := measureReal_union_add_inter (μ := μ n) (s := A n) hBmn
      linarith [h_union]
    exact ⟨by linarith, by linarith⟩
  have hsum : Filter.Tendsto (fun n ↦ (1 - (μ n).real (A n)) + (1 - (μ n).real (B n)))
      Filter.atTop (nhds 0) := by
    have hA0 : Filter.Tendsto (fun n ↦ 1 - (μ n).real (A n)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hA
    have hB0 : Filter.Tendsto (fun n ↦ 1 - (μ n).real (B n)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hB
    simpa using hA0.add hB0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Non-vacuity witness for `G_{2,3}(4)`: `OutChoice 4 2` is nonempty with `3^4 = 81` graphs,
and `equitableColor 8 3` produces `2` popular colours of size `3` and `1` unpopular colour of
size `2`. -/
theorem exists_outChoice_witness_four_two :
    ∃ (S : OutChoice 4 2), (outGraph S).Loopless ∧
      Fintype.card (OutChoice 4 2) = 81 ∧
      (Finset.univ.filter fun i : Fin 8 ↦ equitableColor 8 3 (by decide) i = 0).card = 3 ∧
      (Finset.univ.filter fun i : Fin 8 ↦ equitableColor 8 3 (by decide) i = 2).card = 2 := by
  obtain ⟨S⟩ := nonempty_outChoice (n := 4) (k := 2) (by decide)
  refine ⟨S, instLooplessOutGraph S, ?_, ?_, ?_⟩
  · rw [card_outChoice]; decide
  · rw [card_filter_equitableColor]; decide
  · rw [card_filter_equitableColor]; decide

end Whp

end Papers.arxiv_2210_01327
