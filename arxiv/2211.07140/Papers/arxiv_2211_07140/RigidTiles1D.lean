module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.RigidTileSystem

import Papers.arxiv_2211_07140.OneDimRigidTiles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid Tile Systems in Dimension $d = 1$

Constructs `RigidTileSystem 1 s L` for any $s \in \mathbb{N}$ and any subgroup $L \le \mathbb{Z}^1$
(Lemma 2.1 of Meyerovitch, Sanadhya, and Solomon, *A note on reduction of tiling problems*,
`arXiv:2211.07140`), distinguishing $L = \{0\}$ and $L = w \mathbb{Z}$ ($w \ge 1$).

## Main declarations

- `Papers.arxiv_2211_07140.rigidTileSystemOne`: explicit rigid tile system in dimension $d = 1$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 208–220): `rigidTileSystemOne` ($d = 1$ case).

## Formalization Notes

None.
-/

public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

section DimOne

private def coordEquivOne : (Fin 1 → ℤ) ≃+ ℤ where
  toFun v := v 0
  invFun z _ := z
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def rigidTileSystemOneBot (s : ℕ) (L : AddSubgroup (Fin 1 → ℤ))
    (hLbot : L = ⊥) : RigidTileSystem 1 s L := by
  let e1 := coordEquivOne
  let N : ℕ := 4
  let T1 : Finset ℤ := oneDimMasterSet N
  let T : Finset (Fin 1 → ℤ) := T1.map e1.symm.toEmbedding
  obtain ⟨_, hfd, htile0_T⟩ := oneDimEmbeddedMaster_props e1 (by dsimp [N]; omega : 4 ≤ N)
  refine
    { N := N
      N_pos := by dsimp [N]; omega
      T := T
      zero_mem_T := by
        simp only [T, T1, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨0, zero_mem_oneDimMasterSet (by dsimp [N]; omega), map_zero e1.symm⟩
      T_tuple := fun _ ↦ T
      zero_mem_T_tuple := fun _ ↦ by
        simp only [T, T1, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨0, zero_mem_oneDimMasterSet (by dsimp [N]; omega), map_zero e1.symm⟩
      tileZero_T_eq := htile0_T
      directSum_T_tuple_eq := fun _ ↦ by
        have hNL : (scaleSubgroup N L : Set (Fin 1 → ℤ)) = {0} := by
          rw [hLbot, scaleSubgroup_bot, AddSubgroup.coe_bot]
        rw [hNL, add_comm, isDirectSum_comm]
        rw [show ({0} : Set (Fin 1 → ℤ)) + (T : Set (Fin 1 → ℤ)) = T from zero_add _]
        exact isDirectSum_zero_left (T : Set (Fin 1 → ℤ))
      mem_tileZero_T_tuple_iff := fun C_tilde ↦ ?_ }
  have hNL_per : ∀ A : Set (Fin 1 → ℤ), IsSubgroupPeriodic (scaleSubgroup N L) A := by
    intro A h hh a ha
    have hh0 : h = 0 := by
      rw [hLbot, scaleSubgroup_bot, AddSubgroup.mem_bot] at hh
      exact hh
    simpa [hh0] using ha
  rw [mem_tileZero_iff, mem_tile_iff]
  constructor
  · rintro ⟨⟨hds, hdisj, hunion⟩, _, h0mem⟩
    have hU_disj : Pairwise (Disjoint on C_tilde) := by
      intro i j hij
      refine (hdisj hij).mono ?_ ?_
      · intro c hc; exact ⟨0, by simp only [T, Finset.coe_map, Equiv.coe_toEmbedding,
          Set.mem_image, Finset.mem_coe]; exact ⟨0, zero_mem_oneDimMasterSet (by dsimp [N]; omega),
          map_zero e1.symm⟩, c, hc, zero_add c⟩
      · intro c hc; exact ⟨0, by simp only [T, Finset.coe_map, Equiv.coe_toEmbedding,
          Set.mem_image, Finset.mem_coe]; exact ⟨0, zero_mem_oneDimMasterSet (by dsimp [N]; omega),
          map_zero e1.symm⟩, c, hc, zero_add c⟩
    let U : Set (Fin 1 → ℤ) := ⋃ j, C_tilde j
    have hTU_add : (T : Set (Fin 1 → ℤ)) + U = Set.univ := by
      ext x
      simp only [U, Set.mem_add, Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ j, (T : Set (Fin 1 → ℤ)) + C_tilde j := hunion ▸ Set.mem_univ x
      simp only [Set.mem_iUnion, Set.mem_add] at hx
      obtain ⟨j, t, ht, c, hc, rfl⟩ := hx
      exact ⟨t, ht, c, ⟨j, hc⟩, rfl⟩
    have hTU : IsDirectSum (T : Set (Fin 1 → ℤ)) U Set.univ := by
      rw [← hTU_add, isDirectSum_add_iff]
      intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
      obtain ⟨j₁, hc₁⟩ := Set.mem_iUnion.mp hu₁
      obtain ⟨j₂, hc₂⟩ := Set.mem_iUnion.mp hu₂
      by_cases hj : j₁ = j₂
      · subst hj
        exact (isDirectSum_add_iff.mp (hds j₁)) t₁ ht₁ u₁ hc₁ t₂ ht₂ u₂ hc₂ heq
      · exfalso
        exact Set.disjoint_left.mp (hdisj hj)
          (Set.add_mem_add ht₁ hc₁) (heq ▸ Set.add_mem_add ht₂ hc₂)
    have hU_mem :
        (fun _ : Fin 1 ↦ U) ∈ TileZero (fun _ : Fin 1 ↦ (T : Set (Fin 1 → ℤ))) Set.univ := by
      rw [mem_tileZero_iff, mem_tile_iff]
      refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases j; rw [hTU.add_eq]; exact hTU
      · ext x; simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
        exact hTU.add_eq.symm ▸ Set.mem_univ x
      · simp only [Set.mem_iUnion, Fin.exists_fin_one]; exact h0mem
    rw [htile0_T, Set.mem_singleton_iff] at hU_mem
    exact ⟨hU_disj, congrFun hU_mem 0, fun _ ↦ hNL_per _⟩
  · rintro ⟨hdisj, hunion, _⟩
    have hunion' : (⋃ k, C_tilde k) =
        (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := hunion
    refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩, hdisj, ?_⟩
    · rw [isDirectSum_add_iff]
      intro t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq
      have hu₁ : c₁ ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
        rw [← hunion']; exact Set.mem_iUnion.mpr ⟨j, hc₁⟩
      have hu₂ : c₂ ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
        rw [← hunion']; exact Set.mem_iUnion.mpr ⟨j, hc₂⟩
      exact (isDirectSum_iff.mp hfd).2.1 t₁ ht₁ c₁ hu₁ t₂ ht₂ c₂ hu₂ heq
    · simp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, c₁, hc₁, rfl⟩ ⟨t₂, ht₂, c₂, hc₂, heq⟩
      have hu₁ : c₁ ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
        rw [← hunion']; exact Set.mem_iUnion.mpr ⟨i, hc₁⟩
      have hu₂ : c₂ ∈ (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
        rw [← hunion']; exact Set.mem_iUnion.mpr ⟨j, hc₂⟩
      obtain ⟨rfl, rfl⟩ := (isDirectSum_iff.mp hfd).2.1 t₁ ht₁ c₁ hu₁ t₂ ht₂ c₂ hu₂ heq.symm
      exact Set.disjoint_left.mp (hdisj hij) hc₁ hc₂
    · ext x
      simp only [Set.mem_iUnion, Set.mem_add, Set.mem_univ, iff_true]
      obtain ⟨t, ht, u, hu, rfl⟩ := (isDirectSum_iff.mp hfd).2.2 x (Set.mem_univ x)
      rw [← hunion, Set.mem_iUnion] at hu
      obtain ⟨j, hcj⟩ := hu
      exact ⟨j, t, ht, u, hcj, rfl⟩
    · rw [hunion]; exact (scaleSubgroup N ⊤).zero_mem

private noncomputable def rigidTileSystemOnePos (s w : ℕ) (hw_pos : 1 ≤ w)
    (L : AddSubgroup (Fin 1 → ℤ))
    (hNL_iff : ∀ v : Fin 1 → ℤ,
      v ∈ scaleSubgroup (6 * s + 14) L ↔
        ∃ q : ℤ, coordEquivOne v = ((6 * s + 14 : ℕ) : ℤ) * (w : ℤ) * q) :
    RigidTileSystem 1 s L := by
  let e1 := coordEquivOne
  let N : ℕ := 6 * s + 14
  have hN : 4 ≤ N := by dsimp [N]; omega
  let T1 : Finset ℤ := oneDimSplitMasterSet N
  let T : Finset (Fin 1 → ℤ) := T1.map e1.symm.toEmbedding
  let Tj1 : Fin s → Finset ℤ := fun j ↦ oneDimAuxTile s w j.1
  let T_tuple : Fin s → Finset (Fin 1 → ℤ) := fun j ↦ (Tj1 j).map e1.symm.toEmbedding
  have hTcoe : (T : Set (Fin 1 → ℤ)) = e1.symm '' (T1 : Set ℤ) := by ext v; simp [T]
  have hTjcoe : ∀ j : Fin s, (T_tuple j : Set (Fin 1 → ℤ)) = e1.symm '' (Tj1 j : Set ℤ) := by
    intro j; ext v; simp [T_tuple]
  obtain ⟨htop, hfd, htile0_T⟩ := oneDimEmbeddedSplitMaster_props e1 hN
  have hprop_b : ∀ j : Fin s,
      IsDirectSum (T_tuple j : Set (Fin 1 → ℤ)) (scaleSubgroup N L : Set (Fin 1 → ℤ))
        ((T : Set (Fin 1 → ℤ)) + (scaleSubgroup N L : Set (Fin 1 → ℤ))) := by
    intro j
    have hfd_j1 := oneDimAuxTile_isFundamentalDomain j.2 hw_pos
    have hfd_j : IsDirectSum (T_tuple j : Set (Fin 1 → ℤ))
        (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) Set.univ := by
      rw [hTjcoe j, htop]
      simpa [Set.image_univ_of_surjective e1.symm.surjective] using hfd_j1.map_addEquiv e1.symm
    have hNL_le : (scaleSubgroup N L : Set (Fin 1 → ℤ)) ⊆
        (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
      intro x hx; rw [coe_scaleSubgroup] at hx ⊢; obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, trivial, rfl⟩
    have hds_add : IsDirectSum (T_tuple j : Set (Fin 1 → ℤ)) (scaleSubgroup N L : Set (Fin 1 → ℤ))
        ((T_tuple j : Set (Fin 1 → ℤ)) + (scaleSubgroup N L : Set (Fin 1 → ℤ))) := by
      rw [isDirectSum_add_iff]
      intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
      exact (isDirectSum_iff.mp hfd_j).2.1 t₁ ht₁ u₁ (hNL_le hu₁) t₂ ht₂ u₂ (hNL_le hu₂) heq
    have hsum_eq : (T_tuple j : Set (Fin 1 → ℤ)) + (scaleSubgroup N L : Set (Fin 1 → ℤ)) =
        (T : Set (Fin 1 → ℤ)) + (scaleSubgroup N L : Set (Fin 1 → ℤ)) := by
      have hj1 : (j.1 : ℤ) + 1 ≤ s := by exact_mod_cast j.2
      have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg j.1
      ext v
      simp only [Set.mem_add]
      constructor
      · rintro ⟨t, ht, u, hu, rfl⟩
        rw [hTjcoe j, Set.mem_image] at ht
        obtain ⟨t1, ht1, rfl⟩ := ht
        rw [Finset.mem_coe, mem_oneDimAuxTile_iff'] at ht1
        rcases ht1 with rfl | rfl | ⟨ht1T, _⟩
        · refine ⟨e1.symm ((s : ℤ) + 2 + (j.1 : ℤ)), ?_,
            e1.symm ((3 * (j.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ))) + u, ?_, ?_⟩
          · rw [hTcoe]; refine ⟨_, ?_, rfl⟩
            rw [Finset.mem_coe]; dsimp [T1]; rw [mem_oneDimSplitMasterSet_iff hN]
            left; dsimp [N]; omega
          · exact (scaleSubgroup N L).add_mem
              ((hNL_iff _).mpr ⟨3 * (j.1 : ℤ) + 3,
                by dsimp [e1, coordEquivOne, N]; ring⟩) hu
          · ext i; fin_cases i; dsimp [e1, coordEquivOne, N]; ring
        · refine ⟨e1.symm (2 * (s : ℤ) + 4 + 2 * (j.1 : ℤ)), ?_,
            e1.symm ((3 * (j.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ))) + u, ?_, ?_⟩
          · rw [hTcoe]; refine ⟨_, ?_, rfl⟩
            rw [Finset.mem_coe]; dsimp [T1]; rw [mem_oneDimSplitMasterSet_iff hN]
            left; dsimp [N]; omega
          · exact (scaleSubgroup N L).add_mem
              ((hNL_iff _).mpr ⟨3 * (j.1 : ℤ) + 4,
                by dsimp [e1, coordEquivOne, N]; ring⟩) hu
          · ext i; fin_cases i; dsimp [e1, coordEquivOne, N]; ring
        · exact ⟨e1.symm t1, by rw [hTcoe]; exact ⟨t1, ht1T, rfl⟩, u, hu, rfl⟩
      · rintro ⟨t, ht, u, hu, rfl⟩
        rw [hTcoe, Set.mem_image] at ht
        obtain ⟨t1, ht1T, rfl⟩ := ht
        by_cases hta : t1 = (s : ℤ) + 2 + (j.1 : ℤ)
        · rw [hta]
          refine ⟨e1.symm ((s : ℤ) + 2 + (j.1 : ℤ) +
              (3 * (j.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ))), ?_,
            u - e1.symm ((3 * (j.1 : ℤ) + 3) * ((N : ℤ) * (w : ℤ))), ?_, ?_⟩
          · rw [hTjcoe j]; refine ⟨_, ?_, rfl⟩
            rw [Finset.mem_coe, mem_oneDimAuxTile_iff']; left; dsimp [N]
          · exact (scaleSubgroup N L).sub_mem hu
              ((hNL_iff _).mpr ⟨3 * (j.1 : ℤ) + 3,
                by dsimp [e1, coordEquivOne, N]; ring⟩)
          · ext i; fin_cases i; dsimp [e1, coordEquivOne, N]; ring
        · by_cases htb : t1 = 2 * (s : ℤ) + 4 + 2 * (j.1 : ℤ)
          · rw [htb]
            refine ⟨e1.symm (2 * (s : ℤ) + 4 + 2 * (j.1 : ℤ) +
                (3 * (j.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ))), ?_,
              u - e1.symm ((3 * (j.1 : ℤ) + 4) * ((N : ℤ) * (w : ℤ))), ?_, ?_⟩
            · rw [hTjcoe j]; refine ⟨_, ?_, rfl⟩
              rw [Finset.mem_coe, mem_oneDimAuxTile_iff']; right; left; dsimp [N]
            · exact (scaleSubgroup N L).sub_mem hu
                ((hNL_iff _).mpr ⟨3 * (j.1 : ℤ) + 4,
                  by dsimp [e1, coordEquivOne, N]; ring⟩)
            · ext i; fin_cases i; dsimp [e1, coordEquivOne, N]; ring
          · refine ⟨e1.symm t1, ?_, u, hu, rfl⟩
            rw [hTjcoe j]; refine ⟨t1, ?_, rfl⟩
            rw [Finset.mem_coe, mem_oneDimAuxTile_iff', mem_oneDimDentPair_iff, not_or]
            right; right; exact ⟨ht1T, hta, htb⟩
    rwa [hsum_eq] at hds_add
  refine
    { N := N
      N_pos := by omega
      T := T
      zero_mem_T := by
        simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨0, zero_mem_oneDimSplitMasterSet hN, map_zero e1.symm⟩
      T_tuple := T_tuple
      zero_mem_T_tuple := fun j ↦ by
        simp only [T_tuple, Tj1, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨0, zero_mem_oneDimAuxTile, map_zero e1.symm⟩
      tileZero_T_eq := htile0_T
      directSum_T_tuple_eq := hprop_b
      mem_tileZero_T_tuple_iff := fun C_tilde ↦ ?_ }
  have hfd_T_NL : IsDirectSum (T : Set (Fin 1 → ℤ)) (scaleSubgroup N L : Set (Fin 1 → ℤ))
      ((T : Set (Fin 1 → ℤ)) + (scaleSubgroup N L : Set (Fin 1 → ℤ))) := by
    rw [isDirectSum_add_iff]
    intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
    have hNL_le : (scaleSubgroup N L : Set (Fin 1 → ℤ)) ⊆
        (scaleSubgroup N (⊤ : AddSubgroup (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
      intro x hx; rw [coe_scaleSubgroup] at hx ⊢; obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, trivial, rfl⟩
    exact (isDirectSum_iff.mp hfd).2.1 t₁ ht₁ u₁ (hNL_le hu₁) t₂ ht₂ u₂ (hNL_le hu₂) heq
  rw [mem_tileZero_iff, mem_tile_iff]
  constructor
  · rintro ⟨⟨hds, hdisj, hunion⟩, _, h0mem⟩
    let C1 : Fin s → Set ℤ := fun j ↦ e1 '' C_tilde j
    have hC1_mem : C1 ∈ TileZero (fun j : Fin s ↦ (Tj1 j : Set ℤ)) Set.univ := by
      rw [mem_tileZero_iff, mem_tile_iff]
      refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
      · have hj := (hds j).map_addEquiv e1
        have heT : e1 '' (T_tuple j : Set (Fin 1 → ℤ)) = (Tj1 j : Set ℤ) := by
          rw [hTjcoe j, ← Set.image_comp]; simp
        have hesum : e1 '' ((T_tuple j : Set (Fin 1 → ℤ)) + C_tilde j) =
            (Tj1 j : Set ℤ) + C1 j := by
          rw [← heT]; ext z; simp only [Set.mem_image, Set.mem_add, C1]
          constructor
          · rintro ⟨_, ⟨t, ht, c, hc, htc⟩, rfl⟩
            rw [← htc]
            exact ⟨e1 t, ⟨t, ht, rfl⟩, e1 c, ⟨c, hc, rfl⟩, (map_add e1 t c).symm⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨c, hc, rfl⟩, htc⟩
            exact ⟨t + c, ⟨t, ht, c, hc, rfl⟩, by rw [map_add, htc]⟩
        rw [heT, hesum] at hj; exact hj
      · rw [Function.onFun, Set.disjoint_left]
        rintro z ⟨t₁, ht₁, c₁, ⟨v₁, hv₁, rfl⟩, rfl⟩ ⟨t₂, ht₂, c₂, ⟨v₂, hv₂, rfl⟩, heq⟩
        have hv₁_mem : e1.symm t₁ + v₁ ∈ (T_tuple i : Set (Fin 1 → ℤ)) + C_tilde i :=
          ⟨e1.symm t₁, (hTjcoe i).symm ▸ ⟨t₁, ht₁, rfl⟩, v₁, hv₁, rfl⟩
        have hv₂_mem : e1.symm t₂ + v₂ ∈ (T_tuple j : Set (Fin 1 → ℤ)) + C_tilde j :=
          ⟨e1.symm t₂, (hTjcoe j).symm ▸ ⟨t₂, ht₂, rfl⟩, v₂, hv₂, rfl⟩
        have heq_vec : e1.symm t₁ + v₁ = e1.symm t₂ + v₂ := by
          apply e1.injective
          rw [map_add, map_add, e1.apply_symm_apply, e1.apply_symm_apply]; exact heq.symm
        exact Set.disjoint_left.mp (hdisj hij) hv₁_mem (heq_vec ▸ hv₂_mem)
      · ext z
        simp only [Set.mem_iUnion, Set.mem_add, Set.mem_univ, iff_true, C1]
        have hz : e1.symm z ∈ ⋃ j, (T_tuple j : Set (Fin 1 → ℤ)) + C_tilde j :=
          hunion ▸ Set.mem_univ _
        simp only [Set.mem_iUnion, Set.mem_add] at hz
        obtain ⟨j, t, ht, c, hc, htc⟩ := hz
        rw [hTjcoe j, Set.mem_image] at ht
        obtain ⟨t1, ht1, rfl⟩ := ht
        refine ⟨j, t1, ht1, e1 c, ⟨c, hc, rfl⟩, ?_⟩
        have := congrArg e1 htc; simpa [e1] using this
      · rw [Function.onFun, Set.disjoint_left]
        rintro z ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, heq⟩
        have hv_eq : v₂ = v₁ := e1.injective heq
        subst hv_eq
        exact Set.disjoint_left.mp (hdisj hij)
          ⟨0, (hTjcoe i).symm ▸ ⟨0, zero_mem_oneDimAuxTile, map_zero e1.symm⟩, v₂, hv₁, zero_add v₂⟩
          ⟨0, (hTjcoe j).symm ▸ ⟨0, zero_mem_oneDimAuxTile, map_zero e1.symm⟩, v₂, hv₂, zero_add v₂⟩
      · obtain ⟨j0, hj0⟩ := Set.mem_iUnion.mp h0mem
        exact Set.mem_iUnion.mpr ⟨j0, ⟨0, hj0, map_zero e1⟩⟩
    obtain ⟨hC1_disj, hU1_eq, hC1_per⟩ := oneDimAuxTile_tileZero_forward hC1_mem
    refine ⟨fun i j hij ↦ ?_, ?_, fun j h hh c hc ↦ ?_⟩
    · rw [Function.onFun, Set.disjoint_left]
      intro v hvi hvj
      exact Set.disjoint_left.mp (hC1_disj hij) ⟨v, hvi, rfl⟩ ⟨v, hvj, rfl⟩
    · ext v
      rw [htop]
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · intro ⟨j, hvj⟩
        have : e1 v ∈ ⋃ l, C1 l := Set.mem_iUnion.mpr ⟨j, ⟨v, hvj, rfl⟩⟩
        rw [hU1_eq] at this
        exact ⟨e1 v, this, e1.symm_apply_apply v⟩
      · rintro ⟨z, hz, rfl⟩
        rw [← hU1_eq, Set.mem_iUnion] at hz
        obtain ⟨j, u, hu, huz⟩ := hz
        have : u = e1.symm z := e1.injective (huz.trans (e1.apply_symm_apply z).symm)
        exact ⟨j, this ▸ hu⟩
    · obtain ⟨q, hq⟩ := (hNL_iff h).mp hh
      have hmem := hC1_per j q (e1 c) ⟨c, hc, rfl⟩
      obtain ⟨u, hu, hu_eq⟩ := hmem
      have huc : u = c + h := by
        apply e1.injective
        rw [hu_eq, map_add, hq]
      rwa [← huc]
  · rintro ⟨hdisj, hunion, hper⟩
    have hrep : ∀ j : Fin s,
        (IsDirectSum (T_tuple j : Set (Fin 1 → ℤ)) (C_tilde j)
            ((T_tuple j : Set (Fin 1 → ℤ)) + C_tilde j) ↔
          IsDirectSum (T : Set (Fin 1 → ℤ)) (C_tilde j)
            ((T : Set (Fin 1 → ℤ)) + C_tilde j)) ∧
        ((T_tuple j : Set (Fin 1 → ℤ)) + C_tilde j =
          (T : Set (Fin 1 → ℤ)) + C_tilde j) := fun j ↦
      (hprop_b j).replace_of_periodic hfd_T_NL (hper j)
    have hU_mem : (fun _ : Fin 1 ↦ (⋃ j, C_tilde j)) ∈
        TileZero (fun _ : Fin 1 ↦ (T : Set (Fin 1 → ℤ))) Set.univ := by
      rw [htile0_T, Set.mem_singleton_iff]
      ext i x; fin_cases i; exact Set.ext_iff.mp hunion x
    rw [mem_tileZero_iff, mem_tile_iff] at hU_mem
    have hdisj_add :
        Pairwise (Disjoint on fun j ↦ (T_tuple j : Set (Fin 1 → ℤ)) + C_tilde j) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro x hxi hxj
      rw [(hrep i).2] at hxi
      rw [(hrep j).2] at hxj
      obtain ⟨ti, hti, ci, hci, rfl⟩ := hxi
      obtain ⟨tj, htj, cj, hcj, heq⟩ := hxj
      have hui : ci ∈ ⋃ l, C_tilde l := Set.mem_iUnion.mpr ⟨i, hci⟩
      have huj : cj ∈ ⋃ l, C_tilde l := Set.mem_iUnion.mpr ⟨j, hcj⟩
      obtain ⟨_, rfl⟩ := (isDirectSum_iff.mp hfd).2.1 ti hti ci (hunion ▸ hui)
        tj htj cj (hunion ▸ huj) heq.symm
      exact Set.disjoint_left.mp (hdisj hij) hci hcj
    refine ⟨⟨fun j ↦ ?_, hdisj_add, ?_⟩, hdisj, ?_⟩
    · refine (hrep j).1.mpr ?_
      rw [isDirectSum_add_iff]
      intro t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq
      exact (isDirectSum_add_iff.mp (hU_mem.1.1 0)) t₁ ht₁ c₁ (Set.mem_iUnion.mpr ⟨j, hc₁⟩)
        t₂ ht₂ c₂ (Set.mem_iUnion.mpr ⟨j, hc₂⟩) heq
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ _ : Fin 1, (T : Set (Fin 1 → ℤ)) + ⋃ j, C_tilde j :=
        hU_mem.1.2.2 ▸ Set.mem_univ x
      simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_add] at hx
      obtain ⟨t, ht, _, ⟨j, hcj⟩, rfl⟩ := hx
      refine ⟨j, ?_⟩
      rw [(hrep j).2]
      exact ⟨t, ht, _, hcj, rfl⟩
    · rw [hunion]; exact (scaleSubgroup N ⊤).zero_mem

/-- Rigid tile system in dimension $d = 1$. -/
noncomputable def rigidTileSystemOne (s : ℕ) (L : AddSubgroup (Fin 1 → ℤ)) :
    RigidTileSystem 1 s L := by
  classical
  let e1 := coordEquivOne
  let L0 : AddSubgroup ℤ := L.map e1.toAddMonoidHom
  have hL_eq : L = L0.comap e1.toAddMonoidHom := by
    ext v
    simp only [L0, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_map]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨u, hu, huv⟩ ↦ e1.injective huv ▸ hu⟩
  by_cases hbot : L0 = ⊥
  · exact rigidTileSystemOneBot s L (by rw [hL_eq, hbot]; ext v; simp)
  · have hL0_pos : ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) ∈ L0 := by
      have hex : ∃ z ∈ L0, z ≠ 0 := by
        by_contra h; push Not at h; apply hbot
        ext z; simp only [AddSubgroup.mem_bot]
        exact ⟨fun hz ↦ h z hz, fun hz ↦ hz ▸ L0.zero_mem⟩
      obtain ⟨z, hz, hzne⟩ := hex
      refine ⟨z.natAbs, Int.natAbs_pos.mpr hzne, ?_⟩
      rcases Int.natAbs_eq z with h | h
      · exact h ▸ hz
      · have : (z.natAbs : ℤ) = -z := by omega
        rw [this]; exact L0.neg_mem hz
    let w : ℕ := Nat.find hL0_pos
    have hw_pos : 1 ≤ w := (Nat.find_spec hL0_pos).1
    have hw_mem : (w : ℤ) ∈ L0 := (Nat.find_spec hL0_pos).2
    have hw_min : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∈ L0 → w ≤ n := fun n hn1 hnL ↦
      Nat.find_min' hL0_pos ⟨hn1, hnL⟩
    have hL0_iff : ∀ z : ℤ, z ∈ L0 ↔ ∃ q : ℤ, z = (w : ℤ) * q := by
      intro z
      refine ⟨fun hz ↦ ?_, fun ⟨q, hq⟩ ↦ by
        rw [hq]; simpa [mul_comm] using L0.zsmul_mem hw_mem q⟩
      have hwZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw_pos
      let q : ℤ := z / (w : ℤ)
      let r : ℤ := z % (w : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg z hwZ.ne'
      have hr_lt : r < (w : ℤ) := Int.emod_lt_of_pos z hwZ
      have hr_eq : r = z - (q • (w : ℤ)) := by dsimp [r, q]; rw [mul_comm q, ← Int.emod_def]
      have hr_mem : r ∈ L0 := by rw [hr_eq]; exact L0.sub_mem hz (L0.zsmul_mem hw_mem q)
      have hr_zero : r = 0 := by
        by_contra hrne
        have h1 : 1 ≤ r.toNat := by omega
        have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
        exact Nat.not_le_of_lt (by omega : r.toNat < w) (hw_min r.toNat h1 (hcast ▸ hr_mem))
      refine ⟨q, ?_⟩
      rw [smul_eq_mul, mul_comm] at hr_eq; linarith
    refine rigidTileSystemOnePos s w hw_pos L fun v ↦ ?_
    rw [mem_scaleSubgroup_iff]
    constructor
    · rintro ⟨u, huL, rfl⟩
      have hu0 : e1 u ∈ L0 := by
        simpa only [hL_eq, SetLike.mem_coe, AddSubgroup.mem_comap,
          AddEquiv.coe_toAddMonoidHom] using huL
      obtain ⟨q, hq⟩ := (hL0_iff (e1 u)).mp hu0
      simp only [e1, coordEquivOne, AddEquiv.coe_mk, Equiv.coe_fn_mk] at hq ⊢
      exact ⟨q, by simp [hq, mul_assoc]⟩
    · rintro ⟨q, hq⟩
      refine ⟨e1.symm ((w : ℤ) * q), ?_, ?_⟩
      · simp only [hL_eq, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
          e1.apply_symm_apply]
        exact (hL0_iff _).mpr ⟨q, rfl⟩
      · ext i; fin_cases i
        simp only [coordEquivOne, AddEquiv.coe_mk, Equiv.coe_fn_mk] at hq
        simp [e1, coordEquivOne, hq, mul_assoc]

end DimOne

end Papers.arxiv_2211_07140
