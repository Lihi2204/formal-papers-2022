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

public import Papers.arxiv_2211_07140.TilingLogicModelHelpers

import Mathlib.Tactic.Abel

/-!
# Model-Level Reduction for Zero-Containing Finite Tiles

Formalizes the core model-level tiling reduction `tiling_reduction_in_model_of_zero_mem` inside any
model $M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$ for finite tiles containing $0 \in \Gamma$,
internalizing the proof of Theorem 1.1 (`\eqref{eq:tiling_reduction1}`) of Meyerovitch, Sanadhya,
and Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.tiling_reduction_in_model_of_zero_mem`: model-level equivalence between
  `tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)` and `tilingSentenceG π hsurj hD F`
  whenever $0 \in F_j$ for all $j$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446) and Theorem 1.1
    (`\eqref{eq:tiling_reduction1}`, lines 166–181, proof lines 340–424): internal proof of
    `\eqref{eq:tiling_reduction1}` inside any model of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Model-Level Tiling Reduction for Zero-Containing Tiles -/

section ModelReduction

/-- Model-level equivalence of tiling sentences for $0$-containing tiles: in every model
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$,
`tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)` holds if and only if
`tilingSentenceG π hsurj hD F` holds. -/
theorem tiling_reduction_in_model_of_zero_mem {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    M' ⊨ tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F) ↔
      M' ⊨ tilingSentenceG π hsurj hD F := by
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let S : Fin k → Set (ZVec d M') :=
    fun j ↦ scaleSet R.N (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)))
  let TM : Set (ZVec d M') := castVec hM '' (R.T : Set (Fin d → ℤ))
  let FtildeM : Fin k → Set (ZVec d M') :=
    fun j ↦ castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ))
  let F_M : Fin k → Set (Grp d M') :=
    fun j ↦ piM hM '' (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)))
  obtain ⟨d₀, ⟨hd₀D, hd₀L⟩, _⟩ := unique_domain_ker_mem' hD
  let d₀M : ZVec d M' := castVec hM d₀
  have hd₀M_ker : d₀M ∈ (piM hM).ker := by
    rw [AddMonoidHom.mem_ker, ← (piM hM).map_zero, ← map_zero (castVec hM),
      piM_castVec_eq_iff hM, map_zero]
    exact AddMonoidHom.mem_ker.mp hd₀L
  have hpre_FM : ∀ j : Fin k,
      (piM hM) ⁻¹' F_M j ∩ memDSet hM =
        castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)) := by
    intro j
    ext x
    simp only [F_M, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨_, ⟨u, hu, rfl⟩, hpi_eq⟩, hxD⟩
      have huD : u ∈ D := by
        have hu_coe : u ∈ (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)) := hu
        rw [coe_cosetLiftFinset] at hu_coe
        exact hu_coe.2
      have hcastD : castVec hM u ∈ memDSet hM := castVec_mem_memDSet hM huD
      have hker : x - castVec hM u ∈ (piM hM).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hpi_eq, sub_self]
      have heq_sum : castVec hM u + (x - castVec hM u) = x + (0 : ZVec d M') := by abel
      have hfd := (isDirectSum_iff.mp (memD_isFundamentalDomain hM)).2.1
        (castVec hM u) hcastD (x - castVec hM u) hker x hxD 0 (piM hM).ker.zero_mem heq_sum
      exact ⟨u, hu, hfd.1⟩
    · rintro ⟨u, hu, rfl⟩
      have huD : u ∈ D := by
        have hu_coe : u ∈ (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)) := hu
        rw [coe_cosetLiftFinset] at hu_coe
        exact hu_coe.2
      exact ⟨⟨castVec hM u, ⟨u, hu, rfl⟩, rfl⟩, castVec_mem_memDSet hM huD⟩
  have hZ := realize_tilingSentenceZ_iff hM (reducedTile π hsurj hD R.N R.T_tuple F)
  have hG := realize_tilingSentenceG_iff π hsurj hD hM F
  dsimp only at hZ hG
  rw [hZ, hG]
  constructor
  · rintro ⟨A_tilde, hA_tilde⟩
    have huniv_0 : (0 : ZVec d M') ∈ ⋃ j : Fin k, FtildeM j + (A_tilde j).carrier :=
      (mem_tile_iff.mp hA_tilde).2.2 ▸ Set.mem_univ 0
    obtain ⟨_, ⟨j₀, rfl⟩, _, _, v, hv, _⟩ := huniv_0
    let φShift : (TilingLang d).BoundedFormula Empty 3 :=
      memZSetF (vecAddT bv2 bv1) bv0
    have hShift_exists : ∀ j : Fin k, ∃ A : InternalZSet d M',
        A.carrier = (-v) +ᵥ (A_tilde j).carrier := by
      intro j
      obtain ⟨A, hA⟩ := InternalZSet.comp hM φShift ![(A_tilde j).rep, v.val]
      refine ⟨A, ?_⟩
      ext x
      rw [hA]
      let w : Empty ⊕ Fin 3 → M' :=
        Sum.elim Empty.elim (Fin.snoc ![(A_tilde j).rep, v.val] x.val)
      have hb0 : (bv0 (d := d) (n := 2)).realize w = (A_tilde j).rep := by
        simp [w]
      have hb1 : (bv1 (d := d) (n := 1)).realize w = v.val := by
        simp [w]
      have hb2 : (bv2 (d := d) (n := 0)).realize w = x.val := by
        simp [w]
      have hadd := realize_vecAddT hM w bv2 bv1 x v hb2 hb1
      have hmem := realize_memZSetF_iff Empty.elim (Fin.snoc ![(A_tilde j).rep, v.val] x.val)
        (vecAddT bv2 bv1) bv0 (x + v) (A_tilde j) hadd hb0
      dsimp only [φShift]
      rw [hmem, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm]
    choose A_shift hA_shift_eq using hShift_exists
    have hA_shift_tile : (fun j ↦ (A_shift j).carrier) ∈ Tile FtildeM Set.univ := by
      have h := Tile.vadd_univ hA_tilde (-v)
      simpa only [hA_shift_eq] using h
    have h0_shift : (0 : ZVec d M') ∈ (A_shift j₀).carrier := by
      rw [hA_shift_eq j₀, Set.mem_vadd_set]
      exact ⟨v, hv, neg_add_cancel v⟩
    rw [mem_tile_iff] at hA_shift_tile
    obtain ⟨hds, hdisj, hunion⟩ := hA_shift_tile
    have hC_exists : ∀ l : Fin (2 * k), ∃ C : InternalZSet d M',
        C.carrier =
          if hl : l.1 < k then
            scaleSet R.N (castVec hM '' (π ⁻¹' ((F ⟨l.1, hl⟩ : Set Γ) \ {0}) ∩ D)) +
              (A_shift ⟨l.1, hl⟩).carrier
          else
            (A_shift ⟨l.1 - k, by omega⟩).carrier := by
      intro l
      by_cases hl : l.1 < k
      · let _ : DecidableEq Γ := Classical.decEq Γ
        let j : Fin k := ⟨l.1, hl⟩
        let K : Finset (Fin d → ℤ) := cosetLiftFinset π hsurj hD (F j \ {0})
        have hK_coe : (K : Set (Fin d → ℤ)) = π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D := by
          rw [coe_cosetLiftFinset, Finset.coe_sdiff, Finset.coe_singleton]
        let φC : (TilingLang d).BoundedFormula Empty 2 :=
          listDisj (K.toList.map fun u ↦
            memZSetF (vecAddT (bv1 (n := 0)) (vecTerm (-((R.N : ℤ) • u)))) (bv0 (n := 1)))
        obtain ⟨C, hC⟩ := InternalZSet.comp hM φC ![(A_shift j).rep]
        refine ⟨C, ?_⟩
        simp only [hl, ↓reduceDIte]
        ext x
        rw [hC]
        simp only [φC, realize_listDisj, List.mem_map, Finset.mem_toList]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, hmem⟩
          have hu_coe : u ∈ π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D :=
            hK_coe ▸ Finset.mem_coe.mpr hu
          let w : Empty ⊕ Fin 2 → M' :=
            Sum.elim Empty.elim (Fin.snoc ![(A_shift j).rep] x.val)
          have hb0 : (bv0 (d := d) (n := 1)).realize w = (A_shift j).rep := by
            simp [w]
          have hb1 : (bv1 (d := d) (n := 0)).realize w = x.val := by
            simp [w]
          have hut : (vecTerm (d := d) (-((R.N : ℤ) • u))).realize w =
              (-(R.N • castVec hM u)).val := by
            rw [realize_vecTerm hM, map_neg (castVec hM), natCast_zsmul, map_nsmul (castVec hM)]
          have hadd := realize_vecAddT hM w bv1 (vecTerm (-((R.N : ℤ) • u)))
            x (-(R.N • castVec hM u)) hb1 hut
          have hmem' := (realize_memZSetF_iff Empty.elim (Fin.snoc ![(A_shift j).rep] x.val)
            _ bv0 (x + -(R.N • castVec hM u)) (A_shift j) hadd hb0).mp hmem
          refine ⟨R.N • castVec hM u, ⟨castVec hM u, ⟨u, hu_coe, rfl⟩, rfl⟩,
            x + -(R.N • castVec hM u), hmem',
            by dsimp only; rw [add_comm x, add_neg_cancel_left]⟩
        · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, a, ha, rfl⟩
          have huK : u ∈ K := Finset.mem_coe.mp (hK_coe.symm ▸ hu)
          refine ⟨_, ⟨u, huK, rfl⟩, ?_⟩
          let w : Empty ⊕ Fin 2 → M' := Sum.elim Empty.elim
            (Fin.snoc ![(A_shift j).rep] (R.N • castVec hM u + a).val)
          have hb0 : (bv0 (d := d) (n := 1)).realize w = (A_shift j).rep := by
            simp [w]
          have hb1 : (bv1 (d := d) (n := 0)).realize w = (R.N • castVec hM u + a).val := by
            simp [w]
          have hut : (vecTerm (d := d) (-((R.N : ℤ) • u))).realize w =
              (-(R.N • castVec hM u)).val := by
            rw [realize_vecTerm hM, map_neg (castVec hM), natCast_zsmul, map_nsmul (castVec hM)]
          have hadd := realize_vecAddT hM w bv1 (vecTerm (-((R.N : ℤ) • u)))
            (R.N • castVec hM u + a) (-(R.N • castVec hM u)) hb1 hut
          have ha_eq : (R.N • castVec hM u + a) + -(R.N • castVec hM u) = a := by abel
          dsimp only at hadd
          rw [ha_eq] at hadd
          exact (realize_memZSetF_iff Empty.elim _ _ bv0 a (A_shift j) hadd hb0).mpr ha
      · refine ⟨A_shift ⟨l.1 - k, by omega⟩, ?_⟩
        simp only [hl, ↓reduceDIte]
    choose C_tilde hC_tilde_eq using hC_exists
    have hCj : ∀ j : Fin k, (C_tilde ⟨j.1, by omega⟩).carrier =
        scaleSet R.N (castVec hM '' (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D)) +
          (A_shift j).carrier := fun j ↦ by
      rw [hC_tilde_eq ⟨j.1, by omega⟩]
      simp only [j.2, ↓reduceDIte]
    have hCkj : ∀ j : Fin k, (C_tilde ⟨k + j.1, by omega⟩).carrier = (A_shift j).carrier :=
      fun j ↦ by
        rw [hC_tilde_eq ⟨k + j.1, by omega⟩]
        simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte]
        congr 1; ext; simp
    have hC_mem : (fun l ↦ (C_tilde l).carrier) ∈
        TileZero (fun l ↦ castVec hM '' (R.T_tuple l : Set (Fin d → ℤ))) Set.univ := by
      have h0T : ∀ l : Fin (2 * k),
          (0 : ZVec d M') ∈ castVec hM '' (R.T_tuple l : Set (Fin d → ℤ)) :=
        fun l ↦ ⟨0, R.zero_mem_T_tuple l, map_zero (castVec hM)⟩
      rw [mem_tileZero_iff_of_zero_mem h0T, mem_tile_iff]
      let S0M : Fin k → Set (ZVec d M') := fun j ↦
        scaleSet R.N (castVec hM '' (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D))
      let TjM : Fin k → Set (ZVec d M') :=
        fun j ↦ castVec hM '' (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))
      let TkjM : Fin k → Set (ZVec d M') :=
        fun j ↦ castVec hM '' (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ))
      have hsplit_j : ∀ j : Fin k,
          IsDirectSum (TjM j) (C_tilde ⟨j.1, by omega⟩).carrier
            (TjM j + (C_tilde ⟨j.1, by omega⟩).carrier) ∧
          IsDirectSum (TkjM j) (C_tilde ⟨k + j.1, by omega⟩).carrier
            (TkjM j + (C_tilde ⟨k + j.1, by omega⟩).carrier) ∧
          (TjM j + (C_tilde ⟨j.1, by omega⟩).carrier =
            (S0M j + TjM j) + (A_shift j).carrier) ∧
          (TkjM j + (C_tilde ⟨k + j.1, by omega⟩).carrier = TkjM j + (A_shift j).carrier) ∧
          Disjoint (TjM j + (C_tilde ⟨j.1, by omega⟩).carrier)
            (TkjM j + (C_tilde ⟨k + j.1, by omega⟩).carrier) := by
        intro j
        have hdj := hds j
        change IsDirectSum (FtildeM j) (A_shift j).carrier (FtildeM j + (A_shift j).carrier) at hdj
        dsimp only [FtildeM] at hdj
        rw [castVec_reducedTile_eq π hsurj hD R F hM j] at hdj
        obtain ⟨h1, h2, h3, _⟩ :=
          hdj.split_union_left (reducedTile_parts_disjointM π hsurj hD R F hM j)
        have hS0_Tj := scaleSet_add_left_directSum_of_injective (nsmul_zvec_injective hM R.N_pos)
          (A := castVec hM '' (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D))
          (castVec_T_tuple_fundamentalDomain hM R ⟨j.1, by omega⟩)
        have hTj_ne : (TjM j).Nonempty :=
          ⟨0, 0, R.zero_mem_T_tuple ⟨j.1, by omega⟩, map_zero (castVec hM)⟩
        obtain ⟨_, hTj_S0A⟩ := hS0_Tj.assoc_of_left hTj_ne h1
        have hadd_eq := hTj_S0A.add_eq
        have hTjC : IsDirectSum (TjM j) (C_tilde ⟨j.1, by omega⟩).carrier
            (TjM j + (C_tilde ⟨j.1, by omega⟩).carrier) := by
          rw [hCj j]
          rwa [← hadd_eq] at hTj_S0A
        have hTkjC : IsDirectSum (TkjM j) (C_tilde ⟨k + j.1, by omega⟩).carrier
            (TkjM j + (C_tilde ⟨k + j.1, by omega⟩).carrier) := by
          rwa [hCkj j]
        have hsumL : TjM j + (C_tilde ⟨j.1, by omega⟩).carrier =
            (S0M j + TjM j) + (A_shift j).carrier := by
          rw [hCj j, ← hadd_eq]
        have hsumR : TkjM j + (C_tilde ⟨k + j.1, by omega⟩).carrier =
            TkjM j + (A_shift j).carrier := by
          rw [hCkj j]
        refine ⟨hTjC, hTkjC, hsumL, hsumR, ?_⟩
        rw [hsumL, hsumR]
        exact h3
      have hpiece_eq : ∀ j : Fin k,
          FtildeM j + (A_shift j).carrier =
            (TjM j + (C_tilde ⟨j.1, by omega⟩).carrier) ∪
            (TkjM j + (C_tilde ⟨k + j.1, by omega⟩).carrier) := fun j ↦ by
        change castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) +
          (A_shift j).carrier = _
        rw [castVec_reducedTile_eq π hsurj hD R F hM j, Set.union_add,
          (hsplit_j j).2.2.1, (hsplit_j j).2.2.2.1]
      let idxL (j : Fin k) : Fin (2 * k) := ⟨j.1, by omega⟩
      let idxR (j : Fin k) : Fin (2 * k) := ⟨k + j.1, by omega⟩
      have hidx_cases : ∀ l : Fin (2 * k),
          (∃ j : Fin k, l = idxL j) ∨ (∃ j : Fin k, l = idxR j) := fun l ↦ by
        by_cases hl : l.1 < k
        · exact Or.inl ⟨⟨l.1, hl⟩, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨l.1 - k, by omega⟩, Fin.ext (by dsimp [idxR]; omega)⟩
      refine ⟨⟨fun l ↦ ?_, fun l₁ l₂ hl12 ↦ ?_, ?_⟩, ?_⟩
      · rcases hidx_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact (hsplit_j j).1
        · exact (hsplit_j j).2.1
      · rw [Function.onFun]
        rcases hidx_cases l₁ with ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
          rcases hidx_cases l₂ with ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
        · have hj12 : j₁ ≠ j₂ := fun h ↦ hl12 (congrArg idxL h)
          refine (hdisj hj12).mono ?_ ?_
          · change _ ⊆ FtildeM j₁ + (A_shift j₁).carrier
            rw [hpiece_eq j₁]; exact Set.subset_union_left
          · change _ ⊆ FtildeM j₂ + (A_shift j₂).carrier
            rw [hpiece_eq j₂]; exact Set.subset_union_left
        · by_cases hj12 : j₁ = j₂
          · subst hj12; exact (hsplit_j j₁).2.2.2.2
          · refine (hdisj hj12).mono ?_ ?_
            · change _ ⊆ FtildeM j₁ + (A_shift j₁).carrier
              rw [hpiece_eq j₁]; exact Set.subset_union_left
            · change _ ⊆ FtildeM j₂ + (A_shift j₂).carrier
              rw [hpiece_eq j₂]; exact Set.subset_union_right
        · by_cases hj12 : j₁ = j₂
          · subst hj12; exact ((hsplit_j j₁).2.2.2.2).symm
          · refine (hdisj hj12).mono ?_ ?_
            · change _ ⊆ FtildeM j₁ + (A_shift j₁).carrier
              rw [hpiece_eq j₁]; exact Set.subset_union_right
            · change _ ⊆ FtildeM j₂ + (A_shift j₂).carrier
              rw [hpiece_eq j₂]; exact Set.subset_union_left
        · have hj12 : j₁ ≠ j₂ := fun h ↦ hl12 (congrArg idxR h)
          refine (hdisj hj12).mono ?_ ?_
          · change _ ⊆ FtildeM j₁ + (A_shift j₁).carrier
            rw [hpiece_eq j₁]; exact Set.subset_union_right
          · change _ ⊆ FtildeM j₂ + (A_shift j₂).carrier
            rw [hpiece_eq j₂]; exact Set.subset_union_right
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j : Fin k, FtildeM j + (A_shift j).carrier :=
          hunion ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        change x ∈ FtildeM j + (A_shift j).carrier at hxj
        rw [hpiece_eq j] at hxj
        rcases hxj with hxl | hxr
        · exact ⟨idxL j, hxl⟩
        · exact ⟨idxR j, hxr⟩
      · refine Set.mem_iUnion.mpr ⟨idxR j₀, ?_⟩
        change (0 : ZVec d M') ∈ (C_tilde ⟨k + j₀.1, by omega⟩).carrier
        rwa [hCkj j₀]
    obtain ⟨_, hC_union, hC_per⟩ := (castVec_T_tuple_directSum hM R C_tilde).mp hC_mem
    have hA_sub_N : ∀ j : Fin k,
        (A_shift j).carrier ⊆
          (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
      intro j x hx
      rw [← hC_union]
      exact Set.mem_iUnion.mpr ⟨⟨k + j.1, by omega⟩, (hCkj j).symm ▸ hx⟩
    have hA_per : ∀ j : Fin k,
        IsSubgroupPeriodic (scaleSubgroup R.N (piM hM).ker) (A_shift j).carrier := by
      intro j
      rw [← hCkj j]
      exact hC_per ⟨k + j.1, by omega⟩
    let φG : (TilingLang d).BoundedFormula Empty 2 :=
      ∃' (isZVecF (bv2 (n := 0)) ⊓ (piT bv2 =' bv1) ⊓
        memZSetF (vecSmulT (intTerm (R.N : ℤ)) bv2) bv0)
    have hAG_exists : ∀ j : Fin k, ∃ A : InternalGSet d M',
        A.carrier = piM hM '' ((nsmulAddMonoidHom R.N) ⁻¹' (A_shift j).carrier) := by
      intro j
      obtain ⟨A, hA⟩ := InternalGSet.comp hM φG ![(A_shift j).rep]
      refine ⟨A, ?_⟩
      ext g
      rw [hA, Set.mem_image]
      simp only [Set.mem_preimage, nsmulAddMonoidHom_apply]
      dsimp only [φG]
      rw [BoundedFormula.realize_ex]
      constructor
      · rintro ⟨w_val, hw⟩
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual] at hw
        obtain ⟨⟨hw_zvec, hw_pi⟩, hw_mem⟩ := hw
        obtain ⟨w, hw_eq⟩ := (realize_isZVecF_iff Empty.elim _ (bv2 (n := 0))).mp hw_zvec
        let env : Empty ⊕ Fin 3 → M' :=
          Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![(A_shift j).rep] g.val) w_val)
        have hb0 : (bv0 (d := d) (n := 2)).realize env = (A_shift j).rep := by
          simp [env]
        have hb1 : (bv1 (d := d) (n := 1)).realize env = g.val := by
          simp [env]
        have hb2 : (bv2 (d := d) (n := 0)).realize env = w.val := hw_eq
        have hpi_eq : piM hM w = g := by
          apply Grp.ext
          rw [← realize_piT_val hM env bv2 w hb2, ← hb1]
          exact hw_pi
        have hN_eq : (vecSmulT (d := d) (intTerm (R.N : ℤ)) bv2).realize env =
            (R.N • w).val := by
          have hc : (intTerm (d := d) (R.N : ℤ)).realize env = (R.N : ZRing d M').val := by
            simpa only [Int.cast_natCast] using realize_intTerm hM env (R.N : ℤ)
          rw [realize_vecSmulT hM env _ _ (R.N : ZRing d M') w hc hb2,
            ← nsmul_zvec_eq_zvecSmul hM]
        have hmem_w : R.N • w ∈ (A_shift j).carrier :=
          (realize_memZSetF_iff Empty.elim _ _ bv0 (R.N • w) (A_shift j) hN_eq hb0).mp hw_mem
        exact ⟨w, hmem_w, hpi_eq⟩
      · rintro ⟨w, hw_mem, rfl⟩
        refine ⟨w.val, ?_⟩
        let env : Empty ⊕ Fin 3 → M' :=
          Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![(A_shift j).rep] (piM hM w).val) w.val)
        have hb0 : (bv0 (d := d) (n := 2)).realize env = (A_shift j).rep := by
          simp [env]
        have hb1 : (bv1 (d := d) (n := 1)).realize env = (piM hM w).val := by
          simp [env]
        have hb2 : (bv2 (d := d) (n := 0)).realize env = w.val := by
          simp [env]
        have hN_eq : (vecSmulT (d := d) (intTerm (R.N : ℤ)) bv2).realize env =
            (R.N • w).val := by
          have hc : (intTerm (d := d) (R.N : ℤ)).realize env = (R.N : ZRing d M').val := by
            simpa only [Int.cast_natCast] using realize_intTerm hM env (R.N : ℤ)
          rw [realize_vecSmulT hM env _ _ (R.N : ZRing d M') w hc hb2,
            ← nsmul_zvec_eq_zvecSmul hM]
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
        refine ⟨⟨(realize_isZVecF_iff Empty.elim _ _).mpr ⟨w, hb2⟩, ?_⟩, ?_⟩
        · rw [realize_piT_val hM env bv2 w hb2, hb1]
        · exact (realize_memZSetF_iff Empty.elim _ _ bv0 (R.N • w) (A_shift j) hN_eq hb0).mpr
            hw_mem
    choose A_G hAG_eq using hAG_exists
    have hA_shift_eq_AG : ∀ j : Fin k,
        (A_shift j).carrier = scaleSet R.N ((piM hM) ⁻¹' (A_G j).carrier) := by
      intro j
      ext x
      simp only [mem_scaleSet_iff, Set.mem_preimage, hAG_eq j, Set.mem_image]
      constructor
      · intro hx
        obtain ⟨u, _, rfl⟩ := hA_sub_N j hx
        exact ⟨u, ⟨u, hx, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨w, hw, hwu⟩, rfl⟩
        have hker : u - w ∈ (piM hM).ker := by rw [AddMonoidHom.mem_ker, map_sub, hwu, sub_self]
        have hNker : nsmulAddMonoidHom R.N (u - w) ∈ scaleSubgroup R.N (piM hM).ker :=
          ⟨u - w, hker, rfl⟩
        have hadd := hA_per j _ hNker _ hw
        have heq : nsmulAddMonoidHom R.N w + nsmulAddMonoidHom R.N (u - w) =
            nsmulAddMonoidHom R.N u := by rw [← map_add, add_sub_cancel]
        rwa [heq] at hadd
    have hrep := fun j ↦ reducedTileM_add_of_periodic π hsurj hD R F h0 hM hA_per j
    have hST_ds : ∀ j, IsDirectSum (S j + TM) (A_shift j).carrier
        ((S j + TM) + (A_shift j).carrier) := fun j ↦ (hrep j).1.mp (hds j)
    have hST_disj : Pairwise (Disjoint on fun j ↦ (S j + TM) + (A_shift j).carrier) := by
      intro i j hij
      rw [Function.onFun, ← (hrep i).2, ← (hrep j).2]
      exact hdisj hij
    have hST_union : (⋃ j, (S j + TM) + (A_shift j).carrier) = Set.univ := by
      have hunion' : (⋃ j, (S j + TM) + (A_shift j).carrier) =
          ⋃ j, FtildeM j + (A_shift j).carrier :=
        Set.iUnion_congr fun j ↦ (hrep j).2.symm
      rw [hunion', hunion]
    have hS_TM : ∀ j : Fin k, IsDirectSum (S j) TM (S j + TM) := fun j ↦
      scaleSet_add_left_directSum_of_injective (nsmul_zvec_injective hM R.N_pos)
        (castVec_T_fundamentalDomain hM R)
    have hassoc_j : ∀ j : Fin k,
        IsDirectSum (S j) (A_shift j).carrier (S j + (A_shift j).carrier) ∧
        IsDirectSum TM (S j + (A_shift j).carrier) ((S j + TM) + (A_shift j).carrier) :=
      fun j ↦ (hS_TM j).assoc_of_left ⟨0, 0, R.zero_mem_T, map_zero (castVec hM)⟩ (hST_ds j)
    let φU : (TilingLang d).BoundedFormula Empty (k + 1) :=
      listDisj (List.ofFn fun j : Fin k ↦
        listDisj ((cosetLiftFinset π hsurj hD (F j)).toList.map fun u ↦
          memZSetF (vecAddT (vecAddT (vecTerm ((R.N : ℤ) • d₀)) (bvTerm (Fin.last k)))
            (vecTerm (-((R.N : ℤ) • u)))) (bvTerm j.castSucc)))
    obtain ⟨U, hU⟩ := InternalZSet.comp hM φU (fun j ↦ (A_shift j).rep)
    have hU_eq : U.carrier = (-(nsmulAddMonoidHom R.N d₀M)) +ᵥ
        (⋃ j : Fin k, S j + (A_shift j).carrier) := by
      ext x
      rw [hU, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, Set.mem_iUnion]
      simp only [φU, realize_listDisj, List.mem_ofFn]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hmem⟩
        rw [realize_listDisj] at hmem
        simp only [List.mem_map, Finset.mem_toList] at hmem
        obtain ⟨_, ⟨u, hu, rfl⟩, hmem⟩ := hmem
        let w : Empty ⊕ Fin (k + 1) → M' :=
          Sum.elim Empty.elim (Fin.snoc (fun j ↦ (A_shift j).rep) x.val)
        have hbj : (bvTerm (d := d) j.castSucc).realize w = (A_shift j).rep := by
          simp [w]
        have hbx : (bvTerm (d := d) (Fin.last k)).realize w = x.val := by
          simp [w]
        have hd₀t : (vecTerm (d := d) ((R.N : ℤ) • d₀)).realize w =
            (nsmulAddMonoidHom R.N d₀M).val := by
          rw [realize_vecTerm hM, natCast_zsmul, map_nsmul (castVec hM)]; rfl
        have hut : (vecTerm (d := d) (-((R.N : ℤ) • u))).realize w =
            (-(R.N • castVec hM u)).val := by
          rw [realize_vecTerm hM, map_neg (castVec hM), natCast_zsmul, map_nsmul (castVec hM)]
        have hadd1 := realize_vecAddT hM w (vecTerm ((R.N : ℤ) • d₀)) (bvTerm (Fin.last k))
          (nsmulAddMonoidHom R.N d₀M) x hd₀t hbx
        have hadd2 := realize_vecAddT hM w _ (vecTerm (-((R.N : ℤ) • u)))
          (nsmulAddMonoidHom R.N d₀M + x) (-(R.N • castVec hM u)) hadd1 hut
        have hmem' := (realize_memZSetF_iff Empty.elim _ _ _ _ (A_shift j) hadd2 hbj).mp hmem
        exact ⟨j, R.N • castVec hM u, ⟨castVec hM u, ⟨u, hu, rfl⟩, rfl⟩,
          (nsmulAddMonoidHom R.N d₀M + x) + -(R.N • castVec hM u), hmem',
          by dsimp only; rw [add_comm (_ + x), add_neg_cancel_left]⟩
      · rintro ⟨j, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, a, ha, haeq⟩
        refine ⟨_, ⟨j, rfl⟩, ?_⟩
        rw [realize_listDisj]
        simp only [List.mem_map, Finset.mem_toList]
        refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
        let w : Empty ⊕ Fin (k + 1) → M' :=
          Sum.elim Empty.elim (Fin.snoc (fun j ↦ (A_shift j).rep) x.val)
        have hbj : (bvTerm (d := d) j.castSucc).realize w = (A_shift j).rep := by
          simp [w]
        have hbx : (bvTerm (d := d) (Fin.last k)).realize w = x.val := by
          simp [w]
        have hd₀t : (vecTerm (d := d) ((R.N : ℤ) • d₀)).realize w =
            (nsmulAddMonoidHom R.N d₀M).val := by
          rw [realize_vecTerm hM, natCast_zsmul, map_nsmul (castVec hM)]; rfl
        have hut : (vecTerm (d := d) (-((R.N : ℤ) • u))).realize w =
            (-(R.N • castVec hM u)).val := by
          rw [realize_vecTerm hM, map_neg (castVec hM), natCast_zsmul, map_nsmul (castVec hM)]
        have hadd1 := realize_vecAddT hM w (vecTerm ((R.N : ℤ) • d₀)) (bvTerm (Fin.last k))
          (nsmulAddMonoidHom R.N d₀M) x hd₀t hbx
        have hadd2 := realize_vecAddT hM w _ (vecTerm (-((R.N : ℤ) • u)))
          (nsmulAddMonoidHom R.N d₀M + x) (-(R.N • castVec hM u)) hadd1 hut
        have ha_eq : (nsmulAddMonoidHom R.N d₀M + x) + -(R.N • castVec hM u) = a := by
          dsimp only at haeq; rw [← haeq]; abel
        dsimp only at hadd2
        rw [ha_eq] at hadd2
        exact (realize_memZSetF_iff Empty.elim _ _ _ _ (A_shift j) hadd2 hbj).mpr ha
    have hT_single : (fun _ : Fin 1 ↦ ⋃ j : Fin k, S j + (A_shift j).carrier) ∈
        Tile (fun _ : Fin 1 ↦ TM) Set.univ := by
      rw [mem_tile_iff]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases i
        rw [isDirectSum_add_iff]
        intro t₁ ht₁ x₁ hx₁ t₂ ht₂ x₂ hx₂ heq
        obtain ⟨_, ⟨j₁, rfl⟩, hx₁j⟩ := hx₁
        obtain ⟨_, ⟨j₂, rfl⟩, hx₂j⟩ := hx₂
        change x₁ ∈ S j₁ + (A_shift j₁).carrier at hx₁j
        change x₂ ∈ S j₂ + (A_shift j₂).carrier at hx₂j
        by_cases hj12 : j₁ = j₂
        · subst hj12
          exact (isDirectSum_iff.mp (hassoc_j j₁).2).2.1
            t₁ ht₁ x₁ hx₁j t₂ ht₂ x₂ hx₂j heq
        · exfalso
          have hmem1 : t₁ + x₁ ∈ (S j₁ + TM) + (A_shift j₁).carrier := by
            rw [← (hassoc_j j₁).2.add_eq]
            exact Set.add_mem_add ht₁ hx₁j
          have hmem2 : t₁ + x₁ ∈ (S j₂ + TM) + (A_shift j₂).carrier := by
            rw [heq, ← (hassoc_j j₂).2.add_eq]
            exact Set.add_mem_add ht₂ hx₂j
          exact Set.disjoint_left.mp (hST_disj hj12) hmem1 hmem2
      · ext x
        simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j : Fin k, (S j + TM) + (A_shift j).carrier :=
          hST_union ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        change x ∈ (S j + TM) + (A_shift j).carrier at hxj
        rw [← (hassoc_j j).2.add_eq] at hxj
        obtain ⟨t, ht, y, hy, rfl⟩ := hxj
        exact ⟨t, ht, y, Set.mem_iUnion.mpr ⟨j, hy⟩, rfl⟩
    have hU_tile : (fun _ : Fin 1 ↦ U.carrier) ∈ TileZero (fun _ : Fin 1 ↦ TM) Set.univ := by
      have h0T : ∀ _ : Fin 1, (0 : ZVec d M') ∈ TM :=
        fun _ ↦ ⟨0, R.zero_mem_T, map_zero (castVec hM)⟩
      rw [mem_tileZero_iff_of_zero_mem h0T]
      have hU_fun : (fun _ : Fin 1 ↦ U.carrier) =
          fun j : Fin 1 ↦ (-(nsmulAddMonoidHom R.N d₀M)) +ᵥ
            (fun _ : Fin 1 ↦ ⋃ j' : Fin k, S j' + (A_shift j').carrier) j := by
        ext j x; simp [hU_eq]
      rw [hU_fun]
      refine ⟨Tile.vadd_univ hT_single (-(nsmulAddMonoidHom R.N d₀M)), ?_⟩
      simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_vadd_set, vadd_eq_add]
      have hs₀ : nsmulAddMonoidHom R.N d₀M ∈ S j₀ := by
        refine ⟨d₀M, ⟨d₀, ?_, rfl⟩, rfl⟩
        rw [coe_cosetLiftFinset]
        exact ⟨by change π d₀ ∈ F j₀; rw [AddMonoidHom.mem_ker.mp hd₀L]; exact h0 j₀, hd₀D⟩
      have hmem_j₀ : nsmulAddMonoidHom R.N d₀M ∈ S j₀ + (A_shift j₀).carrier :=
        ⟨nsmulAddMonoidHom R.N d₀M, hs₀, 0, h0_shift, add_zero _⟩
      exact ⟨nsmulAddMonoidHom R.N d₀M, ⟨j₀, hmem_j₀⟩, neg_add_cancel _⟩
    have hU_eq_NZ := castVec_T_isDirectSum hM R U hU_tile
    have hSA_union : (⋃ j : Fin k, S j + (A_shift j).carrier) =
        (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
      rw [hU_eq] at hU_eq_NZ
      ext x
      constructor
      · intro hx
        have hx' : -(nsmulAddMonoidHom R.N d₀M) + x ∈
            (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
          hU_eq_NZ ▸ ⟨x, hx, rfl⟩
        obtain ⟨u, _, hu⟩ := hx'
        refine ⟨d₀M + u, AddSubgroup.mem_top _, ?_⟩
        rw [map_add, hu]; abel
      · rintro ⟨u, _, rfl⟩
        have hmem : nsmulAddMonoidHom R.N (u - d₀M) ∈
            (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
          ⟨u - d₀M, AddSubgroup.mem_top _, rfl⟩
        rw [← hU_eq_NZ] at hmem
        obtain ⟨y, hy, hyx⟩ := hmem
        have hy_eq : y = nsmulAddMonoidHom R.N u := by
          dsimp only at hyx
          rw [vadd_eq_add, map_sub] at hyx
          calc y = nsmulAddMonoidHom R.N d₀M + (-(nsmulAddMonoidHom R.N d₀M) + y) := by abel
            _ = nsmulAddMonoidHom R.N d₀M +
                (nsmulAddMonoidHom R.N u - nsmulAddMonoidHom R.N d₀M) := by rw [hyx]
            _ = nsmulAddMonoidHom R.N u := by abel
        rwa [← hy_eq]
    have hSA_tile : (fun j ↦ (A_shift j).carrier) ∈ Tile S (scaleSet R.N Set.univ) := by
      have huniv_eq : scaleSet R.N Set.univ =
          (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
        ext x; simp [coe_scaleSubgroup, mem_scaleSet_iff]
      rw [huniv_eq, mem_tile_iff]
      refine ⟨fun j ↦ (hassoc_j j).1, fun i j hij ↦ ?_, hSA_union⟩
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨s₁, hs₁, a₁, ha₁, rfl⟩ ⟨s₂, hs₂, a₂, ha₂, heq⟩
      exact Set.disjoint_left.mp (hST_disj hij)
        ⟨s₁ + 0, ⟨s₁, hs₁, 0, ⟨0, R.zero_mem_T, map_zero (castVec hM)⟩, rfl⟩, a₁, ha₁, by abel⟩
        ⟨s₂ + 0, ⟨s₂, hs₂, 0, ⟨0, R.zero_mem_T, map_zero (castVec hM)⟩, rfl⟩, a₂, ha₂, by
          calc s₂ + 0 + a₂ = s₂ + a₂ := by abel
            _ = s₁ + a₁ := heq
            _ = s₁ + 0 + a₁ := by abel⟩
    have hSA_tile' : scaleTuple R.N (fun j ↦ (piM hM) ⁻¹' (A_G j).carrier) ∈
        Tile S (scaleSet R.N Set.univ) := by
      simpa only [scaleTuple_def, ← hA_shift_eq_AG] using hSA_tile
    have hpre_tile := (scaleTuple_mem_tile_iff_of_injective (nsmul_zvec_injective hM R.N_pos)).mp
      hSA_tile'
    rw [mem_tile_iff] at hpre_tile
    refine ⟨A_G, ?_⟩
    rw [mem_tile_iff]
    have hpre_per : ∀ j, IsSubgroupPeriodic (piM hM).ker ((piM hM) ⁻¹' (A_G j).carrier) :=
      fun j ↦ isSubgroupPeriodic_ker_preimage (piM hM) (A_G j).carrier
    have hpi_A : ∀ j, piM hM '' ((piM hM) ⁻¹' (A_G j).carrier) = (A_G j).carrier :=
      fun j ↦ Set.image_preimage_eq (A_G j).carrier (piM_surjective hM)
    have hset_eq : ∀ j,
        piM hM '' (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)) +
          (piM hM) ⁻¹' (A_G j).carrier) = F_M j + (A_G j).carrier := fun j ↦ by
      have h1 := (hpre_tile.1 j).image_of_surjective_of_periodic (piM hM) (hpre_per j)
      rw [← h1.add_eq, hpi_A j]
    obtain ⟨hdisj_G, hunion_G⟩ :=
      pairwiseDisjoint_image_of_surjective_of_periodic (piM hM) hpre_tile.2.1 hpre_tile.2.2
        (fun j ↦ isSubgroupPeriodic_add_left' (hpre_per j))
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · have h1 := (hpre_tile.1 j).image_of_surjective_of_periodic (piM hM) (hpre_per j)
      rwa [hpi_A j, hset_eq j] at h1
    · rw [Function.onFun, ← hset_eq i, ← hset_eq j]
      exact hdisj_G hij
    · rw [Set.iUnion_congr fun j ↦ (hset_eq j).symm]
      rw [hunion_G, Set.image_univ_of_surjective (piM_surjective hM)]
  · rintro ⟨A, hA⟩
    rw [mem_tile_iff] at hA
    let φB : (TilingLang d).BoundedFormula Empty 2 :=
      ∃' (isZVecF (bv2 (n := 0)) ⊓ (vecSmulT (intTerm (R.N : ℤ)) bv2 =' bv1) ⊓
        memGSetF (piT bv2) bv0)
    have hB_exists : ∀ j : Fin k, ∃ B : InternalZSet d M',
        B.carrier = scaleSet R.N ((piM hM) ⁻¹' (A j).carrier) := by
      intro j
      obtain ⟨B, hB⟩ := InternalZSet.comp hM φB ![(A j).rep]
      refine ⟨B, ?_⟩
      ext x
      rw [hB, mem_scaleSet_iff]
      simp only [Set.mem_preimage]
      dsimp only [φB]
      rw [BoundedFormula.realize_ex]
      constructor
      · rintro ⟨w_val, hw⟩
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual] at hw
        obtain ⟨⟨hw_zvec, hw_smul⟩, hw_mem⟩ := hw
        obtain ⟨w, hw_eq⟩ := (realize_isZVecF_iff Empty.elim _ (bv2 (n := 0))).mp hw_zvec
        let env : Empty ⊕ Fin 3 → M' :=
          Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![(A j).rep] x.val) w_val)
        have hb0 : (bv0 (d := d) (n := 2)).realize env = (A j).rep := by
          simp [env]
        have hb1 : (bv1 (d := d) (n := 1)).realize env = x.val := by
          simp [env]
        have hb2 : (bv2 (d := d) (n := 0)).realize env = w.val := hw_eq
        have hN_eq : (vecSmulT (d := d) (intTerm (R.N : ℤ)) bv2).realize env =
            (R.N • w).val := by
          have hc : (intTerm (d := d) (R.N : ℤ)).realize env = (R.N : ZRing d M').val := by
            simpa only [Int.cast_natCast] using realize_intTerm hM env (R.N : ℤ)
          rw [realize_vecSmulT hM env _ _ (R.N : ZRing d M') w hc hb2,
            ← nsmul_zvec_eq_zvecSmul hM]
        have hwx : R.N • w = x := ZVec.ext (hN_eq.symm.trans (hw_smul.trans hb1))
        have hpi_eq : (piT (d := d) bv2).realize env = (piM hM w).val :=
          realize_piT_val hM env bv2 w hb2
        have hwA : piM hM w ∈ (A j).carrier :=
          (realize_memGSetF_iff Empty.elim _ _ bv0 (piM hM w) (A j) hpi_eq hb0).mp hw_mem
        exact ⟨w, hwA, hwx⟩
      · rintro ⟨w, hwA, rfl⟩
        refine ⟨w.val, ?_⟩
        let env : Empty ⊕ Fin 3 → M' :=
          Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![(A j).rep] (R.N • w).val) w.val)
        have hb0 : (bv0 (d := d) (n := 2)).realize env = (A j).rep := by
          simp [env]
        have hb1 : (bv1 (d := d) (n := 1)).realize env = (R.N • w).val := by
          simp [env]
        have hb2 : (bv2 (d := d) (n := 0)).realize env = w.val := by
          simp [env]
        have hN_eq : (vecSmulT (d := d) (intTerm (R.N : ℤ)) bv2).realize env =
            (R.N • w).val := by
          have hc : (intTerm (d := d) (R.N : ℤ)).realize env = (R.N : ZRing d M').val := by
            simpa only [Int.cast_natCast] using realize_intTerm hM env (R.N : ℤ)
          rw [realize_vecSmulT hM env _ _ (R.N : ZRing d M') w hc hb2,
            ← nsmul_zvec_eq_zvecSmul hM]
        have hpi_eq : (piT (d := d) bv2).realize env = (piM hM w).val :=
          realize_piT_val hM env bv2 w hb2
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
        refine ⟨⟨(realize_isZVecF_iff Empty.elim _ _).mpr ⟨w, hb2⟩, hN_eq.trans hb1.symm⟩, ?_⟩
        exact (realize_memGSetF_iff Empty.elim _ _ bv0 (piM hM w) (A j) hpi_eq hb0).mpr hwA
    choose B_tilde hB_eq using hB_exists
    have hB_per : ∀ j : Fin k,
        IsSubgroupPeriodic (scaleSubgroup R.N (piM hM).ker) (B_tilde j).carrier := by
      rintro j _ ⟨w, hw, rfl⟩ x hx
      rw [hB_eq j] at hx ⊢
      obtain ⟨v', hv', rfl⟩ := hx
      refine ⟨v' + w, ?_, by dsimp only; rw [nsmulAddMonoidHom_apply, smul_add]⟩
      change piM hM (v' + w) ∈ (A j).carrier
      rw [map_add, AddMonoidHom.mem_ker.mp hw, add_zero]
      exact hv'
    have hpre_tile : (fun j ↦ (piM hM) ⁻¹' (A j).carrier) ∈
        Tile (fun j ↦ castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)))
          Set.univ := by
      rw [mem_tile_iff]
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · have h1 := preimage_directSum_eq (piM hM) (piM_surjective hM) (memD_isFundamentalDomain hM)
          (hA.1 j)
        rw [hpre_FM j] at h1
        rwa [h1.add_eq]
      · rw [Function.onFun, Set.disjoint_left]
        rintro x ⟨d₁, hd₁, a₁, ha₁, rfl⟩ ⟨d₂, hd₂, a₂, ha₂, heq⟩
        have hd₁' : piM hM d₁ ∈ F_M i := (hpre_FM i ▸ hd₁).1
        have hd₂' : piM hM d₂ ∈ F_M j := (hpre_FM j ▸ hd₂).1
        have hpi : piM hM d₂ + piM hM a₂ = piM hM d₁ + piM hM a₁ := by
          rw [← map_add (piM hM), ← map_add (piM hM)]
          exact congrArg (piM hM) heq
        exact Set.disjoint_left.mp (hA.2.1 hij)
          ⟨piM hM d₁, hd₁', piM hM a₁, ha₁, rfl⟩
          ⟨piM hM d₂, hd₂', piM hM a₂, ha₂, hpi⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : piM hM x ∈ ⋃ j : Fin k, F_M j + (A j).carrier :=
          hA.2.2 ▸ Set.mem_univ (piM hM x)
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        have h1 := preimage_directSum_eq (piM hM) (piM_surjective hM) (memD_isFundamentalDomain hM)
          (hA.1 j)
        rw [hpre_FM j] at h1
        obtain ⟨d, hd, a, ha, hda⟩ := (isDirectSum_iff.mp h1).2.2 x hxj
        exact ⟨j, d, hd, a, ha, hda⟩
    have hscale_tile := (scaleTuple_mem_tile_iff_of_injective
      (nsmul_zvec_injective hM R.N_pos)).mpr hpre_tile
    have hscale_eq : (scaleTuple R.N fun j ↦ (piM hM) ⁻¹' (A j).carrier) =
        fun j ↦ (B_tilde j).carrier := by
      ext j x; simp [hB_eq j]
    have huniv_eq : scaleSet R.N Set.univ =
        (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
      ext x; simp [coe_scaleSubgroup, mem_scaleSet_iff]
    rw [hscale_eq, huniv_eq, mem_tile_iff] at hscale_tile
    have hrep := fun j ↦ reducedTileM_add_of_periodic π hsurj hD R F h0 hM hB_per j
    have hS_TM : ∀ j : Fin k, IsDirectSum (S j) TM (S j + TM) := fun j ↦
      scaleSet_add_left_directSum_of_injective (nsmul_zvec_injective hM R.N_pos)
        (castVec_T_fundamentalDomain hM R)
    have hT_fd := isDirectSum_iff.mp (castVec_T_fundamentalDomain hM R)
    refine ⟨B_tilde, ?_⟩
    rw [mem_tile_iff]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [(hrep j).1]
      have hT_SB : IsDirectSum TM (S j + (B_tilde j).carrier)
          ((S j + TM) + (B_tilde j).carrier) := by
        have hsum : TM + (S j + (B_tilde j).carrier) = (S j + TM) + (B_tilde j).carrier := by
          rw [add_comm (S j) TM, add_assoc]
        rw [← hsum, isDirectSum_add_iff]
        intro t₁ ht₁ x₁ hx₁ t₂ ht₂ x₂ hx₂ heq
        have hx₁' : x₁ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
          hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨j, hx₁⟩
        have hx₂' : x₂ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
          hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨j, hx₂⟩
        exact hT_fd.2.1 t₁ ht₁ x₁ hx₁' t₂ ht₂ x₂ hx₂' heq
      exact (hS_TM j).assoc_to_mid (hscale_tile.1 j) hT_SB
    · rw [Function.onFun]
      change Disjoint (FtildeM i + (B_tilde i).carrier) (FtildeM j + (B_tilde j).carrier)
      rw [(hrep i).2, (hrep j).2, Set.disjoint_left]
      rintro x ⟨_, ⟨si, hsi, ti, hti, rfl⟩, bi, hbi, rfl⟩
        ⟨_, ⟨sj, hsj, tj, htj, rfl⟩, bj, hbj, heq⟩
      have heq' : tj + (sj + bj) = ti + (si + bi) := by
        calc tj + (sj + bj) = sj + tj + bj := by abel
          _ = si + ti + bi := heq
          _ = ti + (si + bi) := by abel
      obtain ⟨rfl, hsbeq⟩ := hT_fd.2.1
        tj htj (sj + bj) (hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨j, sj, hsj, bj, hbj, rfl⟩)
        ti hti (si + bi) (hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨i, si, hsi, bi, hbi, rfl⟩) heq'
      exact Set.disjoint_left.mp (hscale_tile.2.1 hij)
        ⟨si, hsi, bi, hbi, rfl⟩ ⟨sj, hsj, bj, hbj, hsbeq⟩
    · change (⋃ j : Fin k, FtildeM j + (B_tilde j).carrier) = Set.univ
      rw [Set.iUnion_congr fun j ↦ (hrep j).2]
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨t, ht, y, hy, rfl⟩ := hT_fd.2.2 x (Set.mem_univ x)
      rw [← hscale_tile.2.2] at hy
      obtain ⟨_, ⟨j, rfl⟩, s, hs, b, hb, rfl⟩ := hy
      exact ⟨j, s + t, ⟨s, hs, t, ht, rfl⟩, b, hb, (add_assoc s t b).trans (add_left_comm s t b)⟩

end ModelReduction

end Papers.arxiv_2211_07140
