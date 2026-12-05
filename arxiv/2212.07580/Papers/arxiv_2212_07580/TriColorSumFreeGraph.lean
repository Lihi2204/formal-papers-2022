module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_07580.TriColorSumFreeBalance

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Auxiliary Bipartite Graph and Isolated-Tuple Selection

Connected-component rank bounds and probabilistic selection of a linear functional
`f₀ : zeroOnOnesSubspace (ZMod P) n` isolating many candidate `t`-tuples in
Proposition `prop-t-color-sum-free` of Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov,
*Sharp bounds for rainbow matchings in hypergraphs* (`main.tex`,
Section 4.1).

## Main declarations

* `Papers.arxiv_2212_07580.exists_good_linear_map`: existence of a linear functional
  `f₀ : zeroOnOnesSubspace (ZMod P) n` for which at least
  `(tupleSet t m).card * R / (2 * P ^ (t - 1))` tuples `z ∈ tupleSet t m` are isolated
  candidates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open Finset
open scoped BigOperators

section PropSumFreeGraph

private def auxGraph {t m : ℕ} (z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) :
    SimpleGraph (Fin t ⊕ Fin t) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => ∃ s, z i s = 1 ∧ z' j s = 1
    | Sum.inr j, Sum.inl i => ∃ s, z i s = 1 ∧ z' j s = 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

private lemma auxGraph_adj_inl_inr_self {t m : ℕ}
    {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (hz' : z' ∈ tupleSet t m) (i : Fin t) :
    (auxGraph z z').Adj (Sum.inl i) (Sum.inr i) :=
  ⟨Sum.inl i, by simp [(mem_tupleSet.mp hz).1 i i], by simp [(mem_tupleSet.mp hz').1 i i]⟩

private lemma card_connectedComponent_ge {t m n P : ℕ} [Fact (Nat.Prime P)]
    (e : Fin n ≃ Fin t ⊕ Fin (t * m)) {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    [Fintype (auxGraph z z').ConnectedComponent]
    (hz : z ∈ tupleSet t m) (hz' : z' ∈ tupleSet t m) :
    2 * t - pairRank (P := P) e z z' ≤ Fintype.card (auxGraph z z').ConnectedComponent := by
  classical
  let L : (Fin t ⊕ Fin t → ZMod P) →ₗ[ZMod P] (Fin n → ZMod P) :=
    { toFun := fun c ↦ ∑ i : Fin t, c (Sum.inl i) • toVec (P := P) e z i -
          ∑ j : Fin t, c (Sum.inr j) • toVec (P := P) e z' j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, smul_sub] }
  have hrange : LinearMap.range L = Submodule.span (ZMod P)
      (Set.range (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z'))) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩; exact Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
        (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
    · rw [Submodule.span_le]; rintro _ ⟨i | j, rfl⟩
      · exact ⟨fun x ↦ if x = Sum.inl i then 1 else 0, by simp [L]⟩
      · exact ⟨fun x ↦ if x = Sum.inr j then -1 else 0, by simp [L]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrk
  have hsum_uniq : ∀ (w : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2), w ∈ tupleSet t m →
      ∀ (a : Fin t → ZMod P) (i : Fin t) (s : Fin t ⊕ Fin (t * m)), w i s = 1 →
        ∑ i' : Fin t, a i' * ((w i' s).val : ZMod P) = a i := fun w hw a i s hwi ↦ by
    have huniq := mem_tupleSet_unique_coord hw s
    rw [Finset.sum_eq_single i (fun i' _ hii' ↦ by
      have hne : w i' s ≠ 1 := fun h ↦ hii' (huniq.unique h hwi)
      have h0 : w i' s = 0 := by omega
      simp [h0]) (by simp)]
    simp [hwi]
  have hconst_adj : ∀ c ∈ LinearMap.ker L, ∀ u v : Fin t ⊕ Fin t,
      (auxGraph z z').Adj u v → c u = c v := fun c hc u v huv ↦ by
    rw [LinearMap.mem_ker] at hc
    have hedge : ∀ i j : Fin t, (auxGraph z z').Adj (Sum.inl i) (Sum.inr j) →
        c (Sum.inl i) = c (Sum.inr j) := fun i j ⟨s, hzi, hz'j⟩ ↦ by
      have hev := congr_fun hc (e.symm s)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, toVec_apply, e.apply_symm_apply] at hev
      rw [hsum_uniq z hz (fun i' ↦ c (Sum.inl i')) i s hzi,
        hsum_uniq z' hz' (fun j' ↦ c (Sum.inr j')) j s hz'j] at hev
      exact sub_eq_zero.mp hev
    cases u <;> cases v <;> first | exact False.elim huv | exact hedge _ _ huv |
      exact (hedge _ _ huv).symm
  have hconst_reach : ∀ c ∈ LinearMap.ker L, ∀ u v : Fin t ⊕ Fin t,
      (auxGraph z z').Reachable u v → c u = c v := by
    intro c hc u v ⟨w⟩
    induction w with | nil => rfl | cons hadj _ ih => exact (hconst_adj c hc _ _ hadj).trans ih
  let ψ : LinearMap.ker L →ₗ[ZMod P] ((auxGraph z z').ConnectedComponent → ZMod P) :=
    { toFun := fun c ↦ SimpleGraph.ConnectedComponent.lift c.1
        (fun u v p _ ↦ hconst_reach c.1 c.2 u v p.reachable)
      map_add' := fun _ _ ↦ by ext C; exact SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) C
      map_smul' := fun _ _ ↦ by ext C; exact SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) C }
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ by
    ext u; exact congr_fun h ((auxGraph z z').connectedComponentMk u)
  calc 2 * t - pairRank (P := P) e z z'
      = Module.finrank (ZMod P) (LinearMap.ker L) := by
        change 2 * t - Module.finrank (ZMod P) _ = _; omega
    _ ≤ Module.finrank (ZMod P) ((auxGraph z z').ConnectedComponent → ZMod P) :=
        LinearMap.finrank_le_finrank_of_injective hψ_inj
    _ = Fintype.card (auxGraph z z').ConnectedComponent := Module.finrank_fintype_fun_eq_card _

private noncomputable def compRep {t m : ℕ} (z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2)
    (i : Fin t) : Fin t :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun j : Fin t ↦ (auxGraph z z').Reachable (Sum.inl i) (Sum.inl j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩

private lemma compRep_eq_iff {t m : ℕ} {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    {i j : Fin t} :
    compRep z z' i = compRep z z' j ↔ (auxGraph z z').Reachable (Sum.inl i) (Sum.inl j) := by
  classical
  let S : Fin t → Finset (Fin t) := fun a ↦
    Finset.univ.filter fun b : Fin t ↦ (auxGraph z z').Reachable (Sum.inl a) (Sum.inl b)
  refine ⟨fun heq ↦ ?_, fun hreach ↦ ?_⟩
  · have hj_mem : compRep z z' j ∈ S j := Finset.min'_mem _ _
    rw [← heq] at hj_mem
    exact (Finset.mem_filter.mp (Finset.min'_mem (S i) _)).2.trans
      (Finset.mem_filter.mp hj_mem).2.symm
  · have hS : S i = S j := by
      ext b; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hreach.symm.trans h, fun h ↦ hreach.trans h⟩
    dsimp only [compRep]; congr 1

private lemma compRep_reachable {t m : ℕ} (z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2)
    (i : Fin t) : (auxGraph z z').Reachable (Sum.inl (compRep z z' i)) (Sum.inl i) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j : Fin t ↦
    (auxGraph z z').Reachable (Sum.inl i) (Sum.inl j)) _)).2.symm

private lemma compRep_eq_of_coord {t m : ℕ} {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (hz' : z' ∈ tupleSet t m) {i j : Fin t} {u : Fin (t * m)}
    (hzi : z i (Sum.inr u) = 1) (hz'j : z' j (Sum.inr u) = 1) :
    compRep z z' i = compRep z z' j :=
  compRep_eq_iff.mpr ((show (auxGraph z z').Adj (Sum.inl i) (Sum.inr j) from
    ⟨Sum.inr u, hzi, hz'j⟩).reachable.trans (auxGraph_adj_inl_inr_self hz hz' j).reachable.symm)

private noncomputable def pickCoord {t m : ℕ} (z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2)
    (u : Fin (t * m)) : Option (Fin t) :=
  let _ := Classical.propDecidable
  if h : ∃ j : Fin t, z j (Sum.inr u) = 1 then some h.choose else none

private lemma pickCoord_eq_some {t m : ℕ} {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (j : Fin t) (u : Fin (t * m)) :
    pickCoord z u = some j ↔ z j (Sum.inr u) = 1 := by
  let _ := Classical.propDecidable
  have hex := (mem_tupleSet_unique_coord hz (Sum.inr u)).exists
  dsimp only [pickCoord]; rw [dite_eq_left_of_eq_true (eq_true hex)]; simp only [Option.some.injEq]
  exact ⟨fun h ↦ h ▸ hex.choose_spec,
    fun h ↦ (mem_tupleSet_unique_coord hz (Sum.inr u)).unique hex.choose_spec h⟩

private lemma card_z'_with_compRep {t m : ℕ} {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (c : Fin t → Fin t) :
    ((tupleSet t m).filter fun z' ↦ compRep z z' = c).card ≤
      ∏ k ∈ Finset.univ.image c, balancedCount m (Finset.univ.filter fun i ↦ c i = k).card := by
  let I : Fin t → Finset (Fin t) := fun k ↦ Finset.univ.filter fun i ↦ c i = k
  let U : Fin t → Finset (Fin (t * m)) := fun k ↦
    Finset.univ.filter fun u : Fin (t * m) ↦ ∃ i ∈ I k, z i (Sum.inr u) = 1
  have hU_card : ∀ k, (U k).card = (I k).card * m := fun k ↦ by
    have hpart : U k = (I k).biUnion fun i ↦
        Finset.univ.filter fun u : Fin (t * m) ↦ z i (Sum.inr u) = 1 := by ext u; simp [U]
    rw [hpart, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun i _ ↦ mem_tupleSet_card_inr hz i,
        Finset.sum_const, smul_eq_mul]
    · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u hu₁ hu₂
      rw [Finset.mem_filter] at hu₁ hu₂
      exact hne ((mem_tupleSet_unique_coord hz (Sum.inr u)).unique hu₁.2 hu₂.2)
  let Φ : (Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) →
      Fin t → (Fin (t * m) → Option (Fin t)) :=
    fun z' k u ↦ if u ∈ U k then pickCoord z' u else none
  let target := Fintype.piFinset fun k : Fin t ↦ balancedFuns (U k) (I k) m
  have hcard_le : ((tupleSet t m).filter fun z' ↦ compRep z z' = c).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn Φ (fun z' hz' ↦ ?_) (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_)
    · obtain ⟨hz'_mem, hz'_c⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz')
      rw [Finset.mem_coe, Fintype.mem_piFinset]; intro k
      refine mem_balancedFuns.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ by simp [Φ, hu], fun j hj ↦ ?_⟩
      · have huniq := mem_tupleSet_unique_coord hz'_mem (Sum.inr u)
        obtain ⟨i, hiI, hzi⟩ := (Finset.mem_filter.mp hu).2
        have hci : c huniq.choose = k :=
          (hz'_c ▸ compRep_eq_of_coord hz hz'_mem hzi huniq.choose_spec.1).symm.trans
            (Finset.mem_filter.mp hiI).2
        refine ⟨huniq.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, ?_⟩
        simp [Φ, hu, (pickCoord_eq_some hz'_mem huniq.choose u).mpr huniq.choose_spec.1]
      · have hjc : c j = k := (Finset.mem_filter.mp hj).2
        have hfilt : ((U k).filter fun u ↦ Φ z' k u = some j) =
            Finset.univ.filter fun u : Fin (t * m) ↦ z' j (Sum.inr u) = 1 := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hu, hΦ⟩ ↦
              (pickCoord_eq_some hz'_mem j u).mp (by simpa [Φ, hu] using hΦ), fun hz'j ↦ ?_⟩
          have huniq_z := mem_tupleSet_unique_coord hz (Sum.inr u)
          have hci : c huniq_z.choose = k :=
            (hz'_c ▸ compRep_eq_of_coord hz hz'_mem huniq_z.choose_spec.1 hz'j).trans hjc
          have huU : u ∈ U k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniq_z.choose,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, huniq_z.choose_spec.1⟩
          exact ⟨huU, by simp [Φ, huU, (pickCoord_eq_some hz'_mem j u).mpr hz'j]⟩
        change ((U k).filter fun u ↦ Φ z' k u = some j).card = m
        rw [hfilt]; exact mem_tupleSet_card_inr hz'_mem j
    · obtain ⟨hz₁_mem, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)
      obtain ⟨hz₂_mem, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)
      funext j s; cases s with
      | inl a =>
        exact ((mem_tupleSet.mp hz₁_mem).1 j a).trans ((mem_tupleSet.mp hz₂_mem).1 j a).symm
      | inr u =>
        have huniq_z := mem_tupleSet_unique_coord hz (Sum.inr u)
        have huU : u ∈ U (c huniq_z.choose) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          huniq_z.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, huniq_z.choose_spec.1⟩
        have hΦ := congr_fun (congr_fun heq (c huniq_z.choose)) u
        simp only [Φ, huU, ↓reduceIte] at hΦ
        have hj_iff : z₁ j (Sum.inr u) = 1 ↔ z₂ j (Sum.inr u) = 1 := by
          rw [← pickCoord_eq_some hz₁_mem j u, ← pickCoord_eq_some hz₂_mem j u, hΦ]
        rcases (by omega : (z₁ j (Sum.inr u)).val = 0 ∨ (z₁ j (Sum.inr u)).val = 1) with
          h10 | h11
        · have hne1 : z₁ j (Sum.inr u) ≠ 1 := fun h ↦ by simp [h] at h10
          have hne2 : z₂ j (Sum.inr u) ≠ 1 := fun h ↦ hne1 (hj_iff.mpr h)
          exact Fin.ext (h10.trans (by omega : (z₂ j (Sum.inr u)).val = 0).symm)
        · exact (Fin.ext h11).trans (hj_iff.mp (Fin.ext h11)).symm
  have htarget_card : target.card = ∏ k ∈ Finset.univ.image c, balancedCount m (I k).card := by
    rw [show target.card = ∏ k : Fin t, balancedCount m (I k).card by
      dsimp only [target]; rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun k _ ↦ balancedFuns_card m (I k) (U k) (hU_card k)]
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hIk : I k = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
      hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    rw [hIk, Finset.card_empty, balancedCount_zero]
  exact hcard_le.trans_eq htarget_card

private lemma compRep_eq_self_iff_of_coord_eq {t m : ℕ}
    {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (hz' : z' ∈ tupleSet t m) {i₀ : Fin t} (hi₀ : z' i₀ = z i₀)
    {i : Fin t} : compRep z z' i = compRep z z' i₀ ↔ i = i₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hadj : ∀ u v : Fin t ⊕ Fin t, (auxGraph z z').Adj u v →
      (u = Sum.inl i₀ ∨ u = Sum.inr i₀) → (v = Sum.inl i₀ ∨ v = Sum.inr i₀) := by
    rintro (u | u) (v | v) huv (h | h) <;> first | exact False.elim huv | cases h
    · obtain ⟨s, h1, h2⟩ := huv
      exact Or.inr (congr_arg Sum.inr ((mem_tupleSet_unique_coord hz' s).unique h2 (hi₀ ▸ h1)))
    · obtain ⟨s, h1, h2⟩ := huv
      exact Or.inl (congr_arg Sum.inl ((mem_tupleSet_unique_coord hz s).unique h1 (hi₀ ▸ h2)))
  obtain ⟨w⟩ := compRep_eq_iff.mp h.symm
  have hwalk : ∀ {u v : Fin t ⊕ Fin t}, (auxGraph z z').Walk u v →
      (u = Sum.inl i₀ ∨ u = Sum.inr i₀) → (v = Sum.inl i₀ ∨ v = Sum.inr i₀) := fun w hu ↦ by
    induction w with | nil => exact hu | cons e _ ih => exact ih (hadj _ _ e hu)
  rcases hwalk w (Or.inl rfl) with h1 | h2
  · exact Sum.inl.inj h1
  · cases h2

private lemma card_z'_with_finrank {t m n P K d : ℕ} (ht : 3 ≤ t) [Fact (Nat.Prime P)]
    (e : Fin n ≃ Fin t ⊕ Fin (t * m)) {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (hK1 : 1 ≤ K)
    (hbal : ∀ a, 1 ≤ a → a ≤ t - 1 → balancedCount m a ≤ K ^ (a - 1)) :
    ((tupleSet t m).filter fun z' ↦ (∃ i₀ : Fin t, z' i₀ = z i₀) ∧
      pairRank (P := P) e z z' = d).card ≤ t ^ t * K ^ (d - t) := by
  let S := (tupleSet t m).filter fun z' ↦
    (∃ i₀ : Fin t, z' i₀ = z i₀) ∧ pairRank (P := P) e z z' = d
  let Cgood : Finset (Fin t → Fin t) := Finset.univ.filter fun c ↦
    (∀ k ∈ Finset.univ.image c, (Finset.univ.filter fun i ↦ c i = k).card ≤ t - 1) ∧
    2 * t - d ≤ (Finset.univ.image c).card
  have hmaps : ∀ z' ∈ S, compRep z z' ∈ Cgood := fun z' hz' ↦ by
    obtain ⟨hz'_mem, ⟨i₀, hi₀⟩, hd_eq⟩ := Finset.mem_filter.mp hz'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun k _ ↦ ?_, ?_⟩⟩
    · by_cases hk : k = compRep z z' i₀
      · subst hk
        rw [show (Finset.univ.filter fun i ↦ compRep z z' i = compRep z z' i₀) = {i₀} by
          ext i; simp [compRep_eq_self_iff_of_coord_eq hz hz'_mem hi₀], Finset.card_singleton]
        omega
      · have hsub : (Finset.univ.filter fun i ↦ compRep z z' i = k) ⊆ Finset.univ.erase i₀ :=
          fun i hi ↦ Finset.mem_erase.mpr
            ⟨fun hii₀ ↦ hk ((Finset.mem_filter.mp hi).2.symm.trans (hii₀ ▸ rfl)),
              Finset.mem_univ _⟩
        exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
    · classical
      let _ : Fintype (auxGraph z z').ConnectedComponent := Fintype.ofFinite _
      have hge := card_connectedComponent_ge (P := P) e hz hz'_mem; rw [hd_eq] at hge
      let g : (Finset.univ.image (compRep z z')) → (auxGraph z z').ConnectedComponent :=
        fun k ↦ (auxGraph z z').connectedComponentMk (Sum.inl k.1)
      have hsurj : Function.Surjective g := fun C ↦
        SimpleGraph.ConnectedComponent.ind (fun u ↦ by
          have hinl : ∀ i : Fin t,
              ∃ k, g k = (auxGraph z z').connectedComponentMk (Sum.inl i) := fun i ↦
            ⟨⟨compRep z z' i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
              SimpleGraph.ConnectedComponent.sound (compRep_reachable z z' i)⟩
          cases u with
          | inl i => exact hinl i
          | inr i =>
            obtain ⟨k, hk⟩ := hinl i
            exact ⟨k, hk.trans (SimpleGraph.ConnectedComponent.sound
              (auxGraph_adj_inl_inr_self hz hz'_mem i).reachable)⟩) C
      exact hge.trans ((Fintype.card_le_of_surjective g hsurj).trans_eq (by rw [Fintype.card_coe]))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ c ∈ Cgood, (S.filter fun z' ↦ compRep z z' = c).card ≤ K ^ (d - t) := by
    intro c hc; have hc' := (Finset.mem_filter.mp hc).2
    let parts := Finset.univ.image c; let I : Fin t → Finset (Fin t) := fun k ↦
      Finset.univ.filter fun i ↦ c i = k
    have hI_pos : ∀ k ∈ parts, 1 ≤ (I k).card := fun k hk ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum_add : (∑ k ∈ parts, ((I k).card - 1)) + parts.card = t := by
      have hpart_sum : ∑ k ∈ parts, (I k).card = t := by
        simpa [I] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin t)))
          (t := parts) (f := c) (fun i _ ↦ Finset.mem_image_of_mem c (Finset.mem_univ i))).symm
      suffices (∑ k ∈ parts, ((I k).card - 1)) + parts.card = ∑ k ∈ parts, (I k).card from
        this.trans hpart_sum
      rw [show parts.card = ∑ _k ∈ parts, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by have := hI_pos k hk; omega
    have hsub : S.filter (fun z' ↦ compRep z z' = c) ⊆
        (tupleSet t m).filter (fun z' ↦ compRep z z' = c) := fun z' hz' ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1,
        (Finset.mem_filter.mp hz').2⟩
    have hparts_le : parts.card ≤ t := Finset.card_image_le.trans_eq (by simp)
    have h2td : 2 * t - d ≤ parts.card := hc'.2
    calc (S.filter fun z' ↦ compRep z z' = c).card
        ≤ ∏ k ∈ parts, balancedCount m (I k).card :=
          (Finset.card_le_card hsub).trans (card_z'_with_compRep hz c)
      _ ≤ ∏ k ∈ parts, K ^ ((I k).card - 1) :=
          Finset.prod_le_prod fun k hk ↦ hbal (I k).card (hI_pos k hk) (hc'.1 k hk)
      _ = K ^ (∑ k ∈ parts, ((I k).card - 1)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ K ^ (d - t) := Nat.pow_le_pow_right hK1 (by omega)
  calc ∑ c ∈ Cgood, (S.filter fun z' ↦ compRep z z' = c).card
      ≤ ∑ _c ∈ Cgood, K ^ (d - t) := Finset.sum_le_sum hterm
    _ = Cgood.card * K ^ (d - t) := by simp
    _ ≤ t ^ t * K ^ (d - t) := Nat.mul_le_mul_right _
        ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))

private lemma card_filter_isolated {t m n P R K : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m)
    [Fact (Nat.Prime P)] [NeZero P] (hP2 : 2 < P) (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (hn : n = t * (m + 1)) {y : Fin t → Fin R → ZMod P}
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ a b : Fin t, h a = h b)
    (hy_inj : ∀ i : Fin t, Function.Injective (y i))
    {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} (hz : z ∈ tupleSet t m)
    (hK1 : 1 ≤ K) (hbal : ∀ a, 1 ≤ a → a ≤ t - 1 → balancedCount m a ≤ K ^ (a - 1))
    (hPK : 2 * t ^ (t + 1) * K < P) :
    R * P ^ (n - t) ≤ 2 * (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
      isCand e y z f ∧ (∀ z' ∈ tupleSet t m, isCand e y z' f →
        (∃ i₀ : Fin t, z' i₀ = z i₀) → z' = z)).card := by
  classical
  let Cand : (Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) →
      Finset (zeroOnOnesSubspace (ZMod P) n) :=
    fun w ↦ Finset.univ.filter fun f ↦ isCand e y w f
  let Iso := Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
    isCand e y z f ∧
      ∀ z' ∈ tupleSet t m, isCand e y z' f → (∃ i₀ : Fin t, z' i₀ = z i₀) → z' = z
  let Sd : ℕ → Finset (Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) := fun d ↦
    (tupleSet t m).filter fun z' ↦
      (∃ i₀ : Fin t, z' i₀ = z i₀) ∧ pairRank (P := P) e z z' = d
  have hcov : Cand z \ Iso ⊆ (Finset.Icc (t + 1) (2 * t - 1)).biUnion fun d ↦
      (Sd d).biUnion fun z' ↦ Cand z ∩ Cand z' := fun f hf ↦ by
    rw [Finset.mem_sdiff] at hf
    have hnot : ¬ ∀ z' ∈ tupleSet t m, f ∈ Cand z' → (∃ i₀, z' i₀ = z i₀) → z' = z :=
      fun h ↦ hf.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf.1).2,
        fun z' hz' hfz' hsh ↦ h z' hz' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz'⟩) hsh⟩)
    push Not at hnot; obtain ⟨z', hz'_mem, hfz', hsh, hne⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr
      (finrank_two_tuples_bounds (P := P) ht hP2 e hz hz'_mem hne.symm),
      Finset.mem_biUnion.mpr ⟨z', Finset.mem_filter.mpr ⟨hz'_mem, hsh, rfl⟩,
        Finset.mem_inter.mpr ⟨hf.1, hfz'⟩⟩⟩
  have hsdiff_le : (Cand z \ Iso).card ≤ ∑ d ∈ Finset.Icc (t + 1) (2 * t - 1),
      (t ^ t * K ^ (d - t)) * (R * P ^ (n - d)) := by
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun d _ ↦ ?_)
    have h1 : ∑ z' ∈ Sd d, (Cand z ∩ Cand z').card ≤ ∑ _z' ∈ Sd d, (R * P ^ (n - d)) := by
      refine Finset.sum_le_sum fun z' hz' ↦ ?_
      have hz'' := (Finset.mem_filter.mp hz').2
      have htwo := card_filter_two_candidates (R := R) (P := P) e hn ht hy hy_inj hz
        (Finset.mem_filter.mp hz').1 hz''.1
      rw [hz''.2] at htwo; convert htwo using 2; ext f; simp [Cand]
    exact h1.trans (by
      simp only [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right (R * P ^ (n - d)) (card_z'_with_finrank (P := P) ht e hz hK1 hbal))
  have hK_le_P : K ≤ P :=
    (Nat.le_mul_of_pos_left K (Nat.mul_pos (by omega) (pow_pos (by omega) _))).trans hPK.le
  have hterm_mul : ∀ d ∈ Finset.Icc (t + 1) (2 * t - 1),
      2 * t * ((t ^ t * K ^ (d - t)) * (R * P ^ (n - d))) ≤ R * P ^ (n - t) := fun d hd ↦ by
    rw [Finset.mem_Icc] at hd; have h2tn : 2 * t ≤ n := by rw [hn]; nlinarith
    have hpowK : t ^ t * K ^ (d - t) = t ^ t * K * K ^ (d - t - 1) := by
      conv_lhs => rw [show d - t = 1 + (d - t - 1) by omega, pow_add, pow_one]
      ring
    have hpowP : P ^ (n - t) = P * P ^ (d - t - 1) * P ^ (n - d) := by
      rw [show n - t = 1 + (d - t - 1) + (n - d) by omega, pow_add, pow_add, pow_one]
    calc 2 * t * ((t ^ t * K ^ (d - t)) * (R * P ^ (n - d)))
        = R * ((2 * t ^ (t + 1) * K) * K ^ (d - t - 1)) * P ^ (n - d) := by
          rw [hpowK, pow_succ]; ring
      _ ≤ R * (P * P ^ (d - t - 1)) * P ^ (n - d) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul hPK.le (Nat.pow_le_pow_left hK_le_P _)))
      _ = R * P ^ (n - t) := by rw [mul_assoc R, ← hpowP]
  have hmul_le : 2 * t * (Cand z \ Iso).card ≤ t * (R * P ^ (n - t)) :=
    (Nat.mul_le_mul_left _ hsdiff_le).trans_eq (Finset.mul_sum ..) |>.trans
      (Finset.sum_le_sum hterm_mul) |>.trans <| by
      simpa [Nat.card_Icc] using
        Nat.mul_le_mul_right (R * P ^ (n - t)) (by omega : 2 * t - 1 + 1 - (t + 1) ≤ t)
  have hsdiff_bound : 2 * (Cand z \ Iso).card ≤ R * P ^ (n - t) :=
    Nat.le_of_mul_le_mul_left
      (by linarith [hmul_le] : t * (2 * (Cand z \ Iso).card) ≤ t * (R * P ^ (n - t)))
      (by omega : 0 < t)
  have hcand_eq : (Cand z).card = R * P ^ (n - t) :=
    card_filter_candidate (R := R) (P := P) ht e hn hy hy_inj hz
  have hsplit : (Cand z).card ≤ (Cand z \ Iso).card + Iso.card := Finset.card_le_card_sdiff_add_card
  change R * P ^ (n - t) ≤ 2 * Iso.card; omega

/-- Probabilistic selection of a linear functional `f₀ : zeroOnOnesSubspace (ZMod P) n`
isolating at least `(tupleSet t m).card * R / (2 * P ^ (t - 1))` candidate `t`-tuples. -/
lemma exists_good_linear_map {t m n P R K : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m)
    [Fact (Nat.Prime P)] [NeZero P] (hP2 : 2 < P) (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (hn : n = t * (m + 1)) {y : Fin t → Fin R → ZMod P}
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ a b : Fin t, h a = h b)
    (hy_inj : ∀ i : Fin t, Function.Injective (y i))
    (hK1 : 1 ≤ K) (hbal : ∀ a, 1 ≤ a → a ≤ t - 1 → balancedCount m a ≤ K ^ (a - 1))
    (hPK : 2 * t ^ (t + 1) * K < P) :
    ∃ f₀ : zeroOnOnesSubspace (ZMod P) n,
      (tupleSet t m).card * R ≤ 2 * P ^ (t - 1) *
        ((tupleSet t m).filter fun z ↦ isCand e y z f₀ ∧
          (∀ z' ∈ tupleSet t m, isCand e y z' f₀ →
            (∃ i₀ : Fin t, z' i₀ = z i₀) → z' = z)).card := by
  classical
  let Good : (Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) →
      zeroOnOnesSubspace (ZMod P) n → Prop := fun z f ↦
    isCand e y z f ∧
      ∀ z' ∈ tupleSet t m, isCand e y z' f → (∃ i₀ : Fin t, z' i₀ = z i₀) → z' = z
  have hsum_ge : (tupleSet t m).card * (R * P ^ (n - t)) ≤
      2 * ∑ f : zeroOnOnesSubspace (ZMod P) n,
        ((tupleSet t m).filter fun z ↦ Good z f).card := by
    have h1 := (show (tupleSet t m).card * (R * P ^ (n - t)) =
        ∑ _z ∈ tupleSet t m, R * P ^ (n - t) by simp).trans_le
      (Finset.sum_le_sum fun z hz ↦
        card_filter_isolated ht hm hP2 e hn hy hy_inj hz hK1 hbal hPK)
    rw [← Finset.mul_sum] at h1
    simp only [Finset.card_filter] at h1 ⊢
    exact h1.trans_eq (congr_arg (2 * ·) Finset.sum_comm)
  by_contra hno; push Not at hno
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ ↦ hno f
  have hcard_space :
      (Finset.univ : Finset (zeroOnOnesSubspace (ZMod P) n)).card = P ^ (n - 1) := by
    rw [Finset.card_univ, card_zeroOnOnesSubspace (by nlinarith : 1 ≤ n), ZMod.card]
  have htn : t ≤ n := by rw [hn]; nlinarith
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcard_space,
    show P ^ (n - 1) = P ^ (t - 1) * P ^ (n - t) by rw [← pow_add]; congr 1; omega] at hsum_lt
  exact absurd (Nat.lt_of_mul_lt_mul_left (by linarith :
    P ^ (t - 1) * (2 * ∑ f, ((tupleSet t m).filter fun z ↦ Good z f).card) <
    P ^ (t - 1) * ((tupleSet t m).card * (R * P ^ (n - t))))) (not_lt_of_ge hsum_ge)

end PropSumFreeGraph

end Papers.arxiv_2212_07580

end
