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

public import Papers.arxiv_2211_07140.TilingLogicModelReduction
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.ModelTheory.Semantics

/-!
# First-Order Logical Decidability Reduction (Corollary 1.4)

Formalizes Corollary 1.4 of Meyerovitch, Sanadhya, and
Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`).

Extending `tiling_reduction_in_model_of_zero_mem` to arbitrary finite tile tuples
$F : \mathrm{Fin}\,k \to \mathrm{Finset}\,\Gamma$ (by translating nonempty tiles to contain $0$
and keeping empty tiles empty) yields `tiling_reduction_in_model`:
$$M' \models \mathrm{tilingSentenceZ}(\tilde F) \iff
  M' \models \mathrm{tilingSentenceG}(F).$$
Via completeness/soundness (`Theory.provable_iff_models`) and relative syntactic interpretations
(`Theory.InterpretsVia`), this gives Corollary 1.4 for any first-order theory proving or
interpreting `tilingBaseTheory`. We also construct the standard 5-sorted model
`StandardTilingModel`, proving `tilingBaseTheory_isSatisfiable` (consistency/non-vacuity) and
exact semantic faithfulness of `tilingSentenceZ` and `tilingSentenceG`.

## Main declarations

- `Papers.arxiv_2211_07140.reducedTilingTuple`,
  `Papers.arxiv_2211_07140.tiling_reduction_in_model`: general reduction sentence equivalence
  for arbitrary finite tile tuples $F : \mathrm{Fin}\,k \to \mathrm{Finset}\,\Gamma$.
- `Papers.arxiv_2211_07140.logical_decidability_of_zero_mem`,
  `Papers.arxiv_2211_07140.logical_decidability`,
  `Papers.arxiv_2211_07140.logical_decidability_of_interprets_of_zero_mem`,
  `logical_decidability_of_interprets`: **Corollary 1.4**, transferring Hilbert provability of
  tiling sentences in
  any theory expressing or interpreting `tilingBaseTheory`.
- `Papers.arxiv_2211_07140.StandardTilingModel`,
  `Papers.arxiv_2211_07140.standardTilingStructure`,
  `Papers.arxiv_2211_07140.standardTilingModel_models_tilingBaseTheory`,
  `Papers.arxiv_2211_07140.tilingBaseTheory_isSatisfiable`,
  `Papers.arxiv_2211_07140.standardTilingModel_models_tilingSentenceZ_iff`,
  `Papers.arxiv_2211_07140.standardTilingModel_models_tilingSentenceG_iff`: standard-model
  satisfiability and semantic faithfulness of `tilingBaseTheory`, `tilingSentenceZ`, and
  `tilingSentenceG`.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446):
    `tiling_reduction_in_model`, `logical_decidability`, `logical_decidability_of_interprets`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### General Tile Reduction and Corollary 1.4 -/

section LogicalDecidability

/-- General reduced tile tuple $\tilde F = (\tilde F_1, \dots, \tilde F_k)$ in $\mathbb{Z}^d$ for
an arbitrary tuple $(F_1, \dots, F_k)$ of finite subsets of $\Gamma$: nonempty components are
shifted to contain $0$ and reduced via Theorem 1.1, while empty components remain empty. -/
noncomputable def reducedTilingTuple {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F : Fin k → Finset Γ) : Fin k → Finset (Fin d → ℤ) :=
  let _ : DecidablePred (fun j : Fin k ↦ (F j).Nonempty) := Classical.decPred _
  let _ : DecidableEq Γ := Classical.decEq Γ
  let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ (F j).Nonempty)
  let m : ℕ := S_ne.card
  let e : Fin m ≃ S_ne := (Fintype.equivFinOfCardEq (Fintype.card_coe S_ne)).symm
  let R : RigidTileSystem d (2 * m) π.ker := (exists_rigidTileSystem d (2 * m) π.ker).some
  let F_shift : Fin m → Finset Γ := fun i ↦
    let hne : (F (e i).1).Nonempty := (Finset.mem_filter.mp (e i).2).2
    (F (e i).1).image (fun g ↦ g - hne.choose)
  fun j ↦
    if hj : j ∈ S_ne then reducedTile π hsurj hD R.N R.T_tuple F_shift (e.symm ⟨j, hj⟩) else ∅

/-- General model-level reduction equivalence for arbitrary finite tile tuples
$F : \mathrm{Fin}\,k \to \mathrm{Finset}\,\Gamma$: in every model
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$,
`tilingSentenceZ (reducedTilingTuple π hsurj hD F)` holds if and only if
`tilingSentenceG π hsurj hD F` holds. -/
theorem tiling_reduction_in_model {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F : Fin k → Finset Γ)
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    M' ⊨ tilingSentenceZ (reducedTilingTuple π hsurj hD F) ↔
      M' ⊨ tilingSentenceG π hsurj hD F := by
  let _ : DecidablePred (fun j : Fin k ↦ (F j).Nonempty) := Classical.decPred _
  let _ : DecidableEq Γ := Classical.decEq Γ
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
  let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ (F j).Nonempty)
  let m : ℕ := S_ne.card
  let e : Fin m ≃ S_ne := (Fintype.equivFinOfCardEq (Fintype.card_coe S_ne)).symm
  let R : RigidTileSystem d (2 * m) π.ker := (exists_rigidTileSystem d (2 * m) π.ker).some
  let c : Fin m → Γ := fun i ↦ ((Finset.mem_filter.mp (e i).2).2).choose
  let F_shift : Fin m → Finset Γ := fun i ↦ (F (e i).1).image (fun g ↦ g - c i)
  have hc_mem : ∀ i : Fin m, c i ∈ F (e i).1 :=
    fun i ↦ ((Finset.mem_filter.mp (e i).2).2).choose_spec
  have hF_shift_0 : ∀ i : Fin m, (0 : Γ) ∈ F_shift i := fun i ↦
    Finset.mem_image.mpr ⟨c i, hc_mem i, sub_self (c i)⟩
  let F_tilde_sub : Fin m → Finset (Fin d → ℤ) := reducedTile π hsurj hD R.N R.T_tuple F_shift
  have hred_eq : ∀ j : Fin k, reducedTilingTuple π hsurj hD F j =
      if hj : j ∈ S_ne then F_tilde_sub (e.symm ⟨j, hj⟩) else ∅ := fun _ ↦ rfl
  have hZ_sub : M' ⊨ tilingSentenceZ (reducedTilingTuple π hsurj hD F) ↔
      M' ⊨ tilingSentenceZ F_tilde_sub := by
    have hZ1 := realize_tilingSentenceZ_iff hM (reducedTilingTuple π hsurj hD F)
    have hZ2 := realize_tilingSentenceZ_iff hM F_tilde_sub
    dsimp only at hZ1 hZ2
    rw [hZ1, hZ2]
    constructor
    · rintro ⟨A, hA⟩
      rw [mem_tile_iff] at hA
      refine ⟨fun i ↦ A (e i).1, ?_⟩
      rw [mem_tile_iff]
      refine ⟨fun i ↦ ?_, fun i₁ i₂ h12 ↦ ?_, ?_⟩
      · have h1 := hA.1 (e i).1
        rwa [hred_eq (e i).1, dite_eq_left (e i).2, e.symm_apply_apply] at h1
      · have h2 := hA.2.1 (fun heq ↦ h12 (e.injective (Subtype.ext heq)))
        dsimp only [Function.onFun] at h2 ⊢
        rwa [hred_eq (e i₁).1, dite_eq_left (e i₁).2, e.symm_apply_apply,
          hred_eq (e i₂).1, dite_eq_left (e i₂).2, e.symm_apply_apply] at h2
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j : Fin k,
            castVec hM '' (reducedTilingTuple π hsurj hD F j : Set (Fin d → ℤ)) +
              (A j).carrier := hA.2.2 ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, f, hf, a, ha, rfl⟩ := hx
        by_cases hj : j ∈ S_ne
        · have hej : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
          refine ⟨e.symm ⟨j, hj⟩, f, ?_, a, ?_, rfl⟩
          · rw [hred_eq j, dite_eq_left hj] at hf
            exact hf
          · rwa [hej]
        · exfalso
          rw [hred_eq j, dite_eq_right hj] at hf
          simp at hf
    · rintro ⟨A_sub, hA_sub⟩
      obtain ⟨E_set, hE⟩ :=
        InternalZSet.comp hM (⊥ : (TilingLang d).BoundedFormula Empty 1) Fin.elim0
      have hE_empty : E_set.carrier = ∅ := by
        ext x; simp [hE]
      refine ⟨fun j ↦ if hj : j ∈ S_ne then A_sub (e.symm ⟨j, hj⟩) else E_set, ?_⟩
      rw [mem_tile_iff] at hA_sub ⊢
      refine ⟨fun j ↦ ?_, fun j₁ j₂ hj12 ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hj
        · have h1 := hA_sub.1 (e.symm ⟨j, hj⟩)
          rwa [hred_eq j, dite_eq_left hj]
        · rw [hred_eq j, dite_eq_right hj, Finset.coe_empty, Set.image_empty, hE_empty,
            Set.empty_add]
          exact isDirectSum_empty_left _
      · rw [Function.onFun]
        dsimp only
        split_ifs with hj₁ hj₂
        · have h2 := hA_sub.2.1 (i := e.symm ⟨j₁, hj₁⟩) (j := e.symm ⟨j₂, hj₂⟩)
            (fun heq ↦ hj12 (congrArg Subtype.val (e.symm.injective heq)))
          dsimp only [Function.onFun] at h2
          rwa [hred_eq j₁, dite_eq_left hj₁, hred_eq j₂, dite_eq_left hj₂]
        · rw [hred_eq j₂, dite_eq_right hj₂]; simp
        · rw [hred_eq j₁, dite_eq_right hj₁]; simp
        · rw [hred_eq j₁, dite_eq_right hj₁]; simp
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ i : Fin m, castVec hM '' (F_tilde_sub i : Set (Fin d → ℤ)) +
            (A_sub i).carrier := hA_sub.2.2 ▸ Set.mem_univ x
        obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := hx
        refine ⟨(e i).1, ?_⟩
        rw [hred_eq (e i).1, dite_eq_left (e i).2, dite_eq_left (e i).2, e.symm_apply_apply]
        exact hxi
  have hG_sub : M' ⊨ tilingSentenceG π hsurj hD (fun i ↦ F (e i).1) ↔
      M' ⊨ tilingSentenceG π hsurj hD F := by
    have hG1 := realize_tilingSentenceG_iff π hsurj hD hM (fun i ↦ F (e i).1)
    have hG2 := realize_tilingSentenceG_iff π hsurj hD hM F
    dsimp only at hG1 hG2
    rw [hG1, hG2]
    constructor
    · rintro ⟨A_sub, hA_sub⟩
      obtain ⟨E_set, _⟩ :=
        InternalGSet.comp hM (⊥ : (TilingLang d).BoundedFormula Empty 1) Fin.elim0
      refine ⟨fun j ↦ if hj : j ∈ S_ne then A_sub (e.symm ⟨j, hj⟩) else E_set, ?_⟩
      rw [mem_tile_iff] at hA_sub ⊢
      refine ⟨fun j ↦ ?_, fun j₁ j₂ hj12 ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hj
        · have h1 := hA_sub.1 (e.symm ⟨j, hj⟩)
          have hej : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
          rwa [hej] at h1
        · have hFj : F j = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
          simp [hFj, cosetLiftFinset_def, isDirectSum_empty_left]
      · rw [Function.onFun]
        dsimp only
        split_ifs with hj₁ hj₂
        · have h2 := hA_sub.2.1 (i := e.symm ⟨j₁, hj₁⟩) (j := e.symm ⟨j₂, hj₂⟩)
            (fun heq ↦ hj12 (congrArg Subtype.val (e.symm.injective heq)))
          dsimp only [Function.onFun] at h2
          have hej₁ : (e (e.symm ⟨j₁, hj₁⟩)).1 = j₁ :=
            congrArg Subtype.val (e.apply_symm_apply _)
          have hej₂ : (e (e.symm ⟨j₂, hj₂⟩)).1 = j₂ :=
            congrArg Subtype.val (e.apply_symm_apply _)
          rwa [hej₁, hej₂] at h2
        · have hFj₂ : F j₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (fun hne ↦ hj₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hne⟩))
          simp [hFj₂, cosetLiftFinset_def]
        · have hFj₁ : F j₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (fun hne ↦ hj₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hne⟩))
          simp [hFj₁, cosetLiftFinset_def]
        · have hFj₁ : F j₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (fun hne ↦ hj₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hne⟩))
          simp [hFj₁, cosetLiftFinset_def]
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ i : Fin m,
            piM hM '' (castVec hM '' (cosetLiftFinset π hsurj hD (F (e i).1) : Set (Fin d → ℤ))) +
              (A_sub i).carrier := hA_sub.2.2 ▸ Set.mem_univ x
        obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := hx
        refine ⟨(e i).1, ?_⟩
        simp only [(e i).2, ↓reduceDIte, e.symm_apply_apply]
        exact hxi
    · rintro ⟨A, hA⟩
      rw [mem_tile_iff] at hA
      refine ⟨fun i ↦ A (e i).1, ?_⟩
      rw [mem_tile_iff]
      refine ⟨fun i ↦ hA.1 (e i).1, fun i₁ i₂ h12 ↦
        hA.2.1 (fun heq ↦ h12 (e.injective (Subtype.ext heq))), ?_⟩
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ j : Fin k,
          piM hM '' (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ))) +
            (A j).carrier := hA.2.2 ▸ Set.mem_univ x
      obtain ⟨_, ⟨j, rfl⟩, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, a, ha, rfl⟩ := hx
      have hne : (F j).Nonempty := by
        rw [Finset.mem_coe, mem_cosetLiftFinset_iff] at hu
        obtain ⟨g, hg, _⟩ := hu
        exact ⟨g, hg⟩
      have hj : j ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hej : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
      refine ⟨e.symm ⟨j, hj⟩, piM hM (castVec hM u), ?_, a, ?_, rfl⟩
      · rw [hej]
        exact ⟨castVec hM u, ⟨u, hu, rfl⟩, rfl⟩
      · rwa [hej]
  let c_rep : Fin m → Fin d → ℤ := fun i ↦ cosetRep π hsurj hD (c i)
  let cM : Fin m → Grp d M' := fun i ↦ piM hM (castVec hM (c_rep i))
  have hF_shift_M : ∀ i : Fin m,
      piM hM '' (castVec hM '' (cosetLiftFinset π hsurj hD (F_shift i) : Set (Fin d → ℤ))) =
        (-cM i) +ᵥ
          (piM hM '' (castVec hM ''
            (cosetLiftFinset π hsurj hD (F (e i).1) : Set (Fin d → ℤ)))) := by
    intro i
    ext g
    simp only [Set.mem_image, Finset.mem_coe, mem_cosetLiftFinset_iff, Set.mem_vadd_set,
      vadd_eq_add, F_shift, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨piM hM (castVec hM (cosetRep π hsurj hD g')),
        ⟨castVec hM (cosetRep π hsurj hD g'),
          ⟨cosetRep π hsurj hD g', ⟨g', hg', rfl⟩, rfl⟩, rfl⟩, ?_⟩
      have hpi_eq : π (cosetRep π hsurj hD (g' - c i)) =
          π (cosetRep π hsurj hD g' - c_rep i) := by
        rw [map_sub π, map_cosetRep, map_cosetRep, map_cosetRep]
      dsimp only [cM]
      rw [neg_add_eq_sub, ← map_sub (piM hM), ← map_sub (castVec hM)]
      exact (piM_castVec_eq_iff hM).mpr hpi_eq.symm
    · rintro ⟨_, ⟨_, ⟨_, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨castVec hM (cosetRep π hsurj hD (g' - c i)),
        ⟨cosetRep π hsurj hD (g' - c i), ⟨g' - c i, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩, ?_⟩
      have hpi_eq : π (cosetRep π hsurj hD (g' - c i)) =
          π (cosetRep π hsurj hD g' - c_rep i) := by
        rw [map_sub π, map_cosetRep, map_cosetRep, map_cosetRep]
      dsimp only [cM]
      rw [neg_add_eq_sub, ← map_sub (piM hM), ← map_sub (castVec hM)]
      exact (piM_castVec_eq_iff hM).mpr hpi_eq
  have hG_shift : M' ⊨ tilingSentenceG π hsurj hD F_shift ↔
      M' ⊨ tilingSentenceG π hsurj hD (fun i ↦ F (e i).1) := by
    have hG1 := realize_tilingSentenceG_iff π hsurj hD hM F_shift
    have hG2 := realize_tilingSentenceG_iff π hsurj hD hM (fun i ↦ F (e i).1)
    dsimp only at hG1 hG2
    rw [hG1, hG2]
    constructor
    · rintro ⟨A, hA⟩
      have hA' : ∀ i : Fin m, ∃ A' : InternalGSet d M',
          A'.carrier = (-cM i) +ᵥ (A i).carrier := by
        intro i
        let φ : (TilingLang d).BoundedFormula Empty 2 :=
          memGSetF (addGrpT (bv1 (n := 0)) (grpTerm (c_rep i))) (bv0 (n := 1))
        obtain ⟨A', hA'⟩ := InternalGSet.comp hM φ ![(A i).rep]
        refine ⟨A', ?_⟩
        ext g
        rw [hA']
        let w : Empty ⊕ Fin 2 → M' := Sum.elim Empty.elim (Fin.snoc ![(A i).rep] g.val)
        have hb0 : (bv0 (d := d) (n := 1)).realize w = (A i).rep := by simp [w]
        have hb1 : (bv1 (d := d) (n := 0)).realize w = g.val := by simp [w]
        have hcr : (grpTerm (d := d) (c_rep i)).realize w = (cM i).val :=
          realize_grpTerm hM w (c_rep i)
        have hadd := realize_addGrpT hM w bv1 (grpTerm (c_rep i)) g (cM i) hb1 hcr
        have hmem := realize_memGSetF_iff Empty.elim _ _ bv0 (g + cM i) (A i) hadd hb0
        dsimp only [φ]
        rw [hmem, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm]
      choose A' hA'_eq using hA'
      refine ⟨A', ?_⟩
      have hv := (vadd_mem_tile_iff cM).mpr
        (by simpa only [hF_shift_M] using hA :
          (fun i ↦ (A i).carrier) ∈
            Tile (fun i ↦ (-cM i) +ᵥ
              (piM hM '' (castVec hM ''
                (cosetLiftFinset π hsurj hD (F (e i).1) : Set (Fin d → ℤ))))) Set.univ)
      simpa only [vadd_vadd, add_neg_cancel, zero_vadd, hA'_eq] using hv
    · rintro ⟨A, hA⟩
      have hA' : ∀ i : Fin m, ∃ A' : InternalGSet d M',
          A'.carrier = cM i +ᵥ (A i).carrier := by
        intro i
        let φ : (TilingLang d).BoundedFormula Empty 2 :=
          memGSetF (addGrpT (bv1 (n := 0)) (negGrpT (grpTerm (c_rep i)))) (bv0 (n := 1))
        obtain ⟨A', hA'⟩ := InternalGSet.comp hM φ ![(A i).rep]
        refine ⟨A', ?_⟩
        ext g
        rw [hA']
        let w : Empty ⊕ Fin 2 → M' := Sum.elim Empty.elim (Fin.snoc ![(A i).rep] g.val)
        have hb0 : (bv0 (d := d) (n := 1)).realize w = (A i).rep := by simp [w]
        have hb1 : (bv1 (d := d) (n := 0)).realize w = g.val := by simp [w]
        have hcr : (negGrpT (d := d) (grpTerm (c_rep i))).realize w = (-cM i).val :=
          realize_negGrpT_val hM w (grpTerm (c_rep i)) (cM i) (realize_grpTerm hM w (c_rep i))
        have hadd := realize_addGrpT hM w bv1 (negGrpT (grpTerm (c_rep i))) g (-cM i) hb1 hcr
        have hmem := realize_memGSetF_iff Empty.elim _ _ bv0 (g + -cM i) (A i) hadd hb0
        dsimp only [φ]
        rw [hmem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
      choose A' hA'_eq using hA'
      refine ⟨A', ?_⟩
      have hv := (vadd_mem_tile_iff (-cM)).mpr hA
      simpa only [hF_shift_M, Pi.neg_apply, neg_neg, hA'_eq] using hv
  have hmid := tiling_reduction_in_model_of_zero_mem π hsurj hD R hF_shift_0 hM
  exact hZ_sub.trans (hmid.trans (hG_shift.trans hG_sub))

/-- **Corollary 1.4 (, zero-containing tiles)**: let
$F_1, \dots, F_k \subset \Gamma$ be finite subsets with $0 \in F_j$ for all $j$, and let
$\mathcal{T}$ be any first-order theory over `TilingLang d` proving every axiom of
`tilingBaseTheory d π hD`. Then `tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)` is
provable in $\mathcal{T}$ if and only if `tilingSentenceG π hsurj hD F` is provable in
$\mathcal{T}$. -/
theorem logical_decidability_of_zero_mem {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    {T : (TilingLang d).Theory}
    (hT : ∀ σ ∈ tilingBaseTheory d π hD, T.Provable σ) :
    T.Provable (tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)) ↔
      T.Provable (tilingSentenceG π hsurj hD F) := by
  rw [Theory.provable_iff_models, Theory.provable_iff_models]
  have hmod : ∀ M : T.ModelType, (M : Type) ⊨ tilingBaseTheory d π hD := fun M ↦ by
    rw [Theory.model_iff]
    intro σ hσ
    exact (Theory.provable_iff_models T σ).mp (hT σ hσ) |>.realize_sentence (M : Type)
  simp only [Theory.models_sentence_iff]
  exact ⟨fun h M ↦ (tiling_reduction_in_model_of_zero_mem π hsurj hD R h0 (hmod M)).mp (h M),
    fun h M ↦ (tiling_reduction_in_model_of_zero_mem π hsurj hD R h0 (hmod M)).mpr (h M)⟩

/-- **Corollary 1.4 (, arbitrary tiles)**: let
$F_1, \dots, F_k \subset \Gamma$ be arbitrary finite subsets and let $\mathcal{T}$ be any
first-order theory over `TilingLang d` proving every axiom of `tilingBaseTheory d π hD`. If
$\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d) \neq \emptyset$ is provable in
$\mathcal{T}$, then $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq \emptyset$ is provable in
$\mathcal{T}$ (and conversely). -/
theorem logical_decidability {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F : Fin k → Finset Γ)
    {T : (TilingLang d).Theory}
    (hT : ∀ σ ∈ tilingBaseTheory d π hD, T.Provable σ) :
    T.Provable (tilingSentenceZ (reducedTilingTuple π hsurj hD F)) ↔
      T.Provable (tilingSentenceG π hsurj hD F) := by
  rw [Theory.provable_iff_models, Theory.provable_iff_models]
  have hmod : ∀ M : T.ModelType, (M : Type) ⊨ tilingBaseTheory d π hD := fun M ↦ by
    rw [Theory.model_iff]
    intro σ hσ
    exact (Theory.provable_iff_models T σ).mp (hT σ hσ) |>.realize_sentence (M : Type)
  simp only [Theory.models_sentence_iff]
  exact ⟨fun h M ↦ (tiling_reduction_in_model π hsurj hD F (hmod M)).mp (h M),
    fun h M ↦ (tiling_reduction_in_model π hsurj hD F (hmod M)).mpr (h M)⟩

/-- **Corollary 1.4 (, relative interpretation for
$0$-containing tiles)**: for any first-order theory $\mathcal{T}$ in any language $L$ that
interprets `tilingBaseTheory d π hD` via a syntactic interpretation $I$, provability in
$\mathcal{T}$ transfers between the interpreted sentences for $\tilde F$ and $F$. -/
theorem logical_decidability_of_interprets_of_zero_mem {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j)
    {L : Language.{0, 0}} {T : L.Theory} {I : L.SyntacticInterpretation (TilingLang d)}
    (hI : T.InterpretsVia (tilingBaseTheory d π hD) I) :
    T.Provable (I.translateSentence (tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F))) ↔
      T.Provable (I.translateSentence (tilingSentenceG π hsurj hD F)) := by
  rw [Theory.provable_iff_models, Theory.provable_iff_models]
  simp only [Theory.models_sentence_iff]
  have hq : ∀ M : T.ModelType,
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)) ↔
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceG π hsurj hD F) := fun M ↦ by
    let _ : (TilingLang d).Structure
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence) :=
      (hI.validIn_of_models (M : Type)).quotientStructure
    exact tiling_reduction_in_model_of_zero_mem π hsurj hD R h0 (hI.models_quotient (M : Type))
  have htrZ : ∀ M : T.ModelType,
      (M : Type) ⊨
        I.translateSentence (tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)) ↔
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceZ (reducedTile π hsurj hD R.N R.T_tuple F)) := fun M ↦ by
    let hV := hI.validIn_of_models (M : Type)
    let _ : (TilingLang d).Structure (I.InterpretedQuotient (M : Type) hV.equivalence) :=
      hV.quotientStructure
    exact I.realize_translateSentence_iff hV.interprets_quotient _
  have htrG : ∀ M : T.ModelType,
      (M : Type) ⊨ I.translateSentence (tilingSentenceG π hsurj hD F) ↔
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceG π hsurj hD F) := fun M ↦ by
    let hV := hI.validIn_of_models (M : Type)
    let _ : (TilingLang d).Structure (I.InterpretedQuotient (M : Type) hV.equivalence) :=
      hV.quotientStructure
    exact I.realize_translateSentence_iff hV.interprets_quotient _
  exact ⟨fun h M ↦ (htrG M).mpr ((hq M).mp ((htrZ M).mp (h M))),
    fun h M ↦ (htrZ M).mpr ((hq M).mpr ((htrG M).mp (h M)))⟩

/-- **Corollary 1.4 (, relative interpretation)**: for any
first-order theory $\mathcal{T}$ in any language $L$ that interprets `tilingBaseTheory d π hD`
via a syntactic interpretation $I$ (for example, $L = \mathcal{L}_\in$ and $\mathcal{T} =
\mathrm{ZFC}$), if the translated sentence $\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k;
\mathbb{Z}^d) \neq \emptyset$ is provable in $\mathcal{T}$, then the translated sentence
$\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq \emptyset$ is provable in $\mathcal{T}$ (and
conversely). -/
theorem logical_decidability_of_interprets {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F : Fin k → Finset Γ)
    {L : Language.{0, 0}} {T : L.Theory} {I : L.SyntacticInterpretation (TilingLang d)}
    (hI : T.InterpretsVia (tilingBaseTheory d π hD) I) :
    T.Provable (I.translateSentence (tilingSentenceZ (reducedTilingTuple π hsurj hD F))) ↔
      T.Provable (I.translateSentence (tilingSentenceG π hsurj hD F)) := by
  rw [Theory.provable_iff_models, Theory.provable_iff_models]
  simp only [Theory.models_sentence_iff]
  have hq : ∀ M : T.ModelType,
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceZ (reducedTilingTuple π hsurj hD F)) ↔
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceG π hsurj hD F) := fun M ↦ by
    let _ : (TilingLang d).Structure
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence) :=
      (hI.validIn_of_models (M : Type)).quotientStructure
    exact tiling_reduction_in_model π hsurj hD F (hI.models_quotient (M : Type))
  have htrZ : ∀ M : T.ModelType,
      (M : Type) ⊨ I.translateSentence (tilingSentenceZ (reducedTilingTuple π hsurj hD F)) ↔
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceZ (reducedTilingTuple π hsurj hD F)) := fun M ↦ by
    let hV := hI.validIn_of_models (M : Type)
    let _ : (TilingLang d).Structure (I.InterpretedQuotient (M : Type) hV.equivalence) :=
      hV.quotientStructure
    exact I.realize_translateSentence_iff hV.interprets_quotient _
  have htrG : ∀ M : T.ModelType,
      (M : Type) ⊨ I.translateSentence (tilingSentenceG π hsurj hD F) ↔
      @Sentence.Realize (TilingLang d)
        (I.InterpretedQuotient (M : Type) (hI.validIn_of_models (M : Type)).equivalence)
        (hI.validIn_of_models (M : Type)).quotientStructure
        (tilingSentenceG π hsurj hD F) := fun M ↦ by
    let hV := hI.validIn_of_models (M : Type)
    let _ : (TilingLang d).Structure (I.InterpretedQuotient (M : Type) hV.equivalence) :=
      hV.quotientStructure
    exact I.realize_translateSentence_iff hV.interprets_quotient _
  exact ⟨fun h M ↦ (htrG M).mpr ((hq M).mp ((htrZ M).mp (h M))),
    fun h M ↦ (htrZ M).mpr ((hq M).mpr ((htrG M).mp (h M)))⟩

end LogicalDecidability

/-! ### Standard Model, Consistency, and Semantic Faithfulness -/

section StandardModel

/-- Concrete 5-sorted standard universe for `TilingLang d` over $\mathbb{Z}$, $\mathbb{Z}^d$,
$\Gamma$, $\mathcal{P}(\mathbb{Z}^d)$, and $\mathcal{P}(\Gamma)$. -/
inductive StandardTilingModel (d : ℕ) (Γ : Type*) where
  | int : ℤ → StandardTilingModel d Γ
  | zvec : (Fin d → ℤ) → StandardTilingModel d Γ
  | grp : Γ → StandardTilingModel d Γ
  | zset : Set (Fin d → ℤ) → StandardTilingModel d Γ
  | gset : Set Γ → StandardTilingModel d Γ

/-- Standard `TilingLang d`-structure on `StandardTilingModel d Γ` interpreting all operations and
predicates by the genuine algebraic operations on $\mathbb{Z}$, $\mathbb{Z}^d$, $\Gamma$,
fundamental domain $D \subseteq \mathbb{Z}^d$, and subset membership. -/
@[instance_reducible]
def standardTilingStructure {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) :
    (TilingLang d).Structure (StandardTilingModel d Γ) where
  funMap
    | .zeroInt, _ => .int 0
    | .oneInt, _ => .int 1
    | .negInt, f => match f 0 with
      | .int z => .int (-z)
      | _ => .int 0
    | .addInt, f => match f 0, f 1 with
      | .int a, .int b => .int (a + b)
      | _, _ => .int 0
    | .mulInt, f => match f 0, f 1 with
      | .int a, .int b => .int (a * b)
      | _, _ => .int 0
    | .mkVec, f => .zvec fun i ↦ match f i with
      | .int z => z
      | _ => 0
    | .coord i, f => match f 0 with
      | .zvec v => .int (v i)
      | _ => .int 0
    | .zeroGrp, _ => .grp 0
    | .negGrp, f => match f 0 with
      | .grp g => .grp (-g)
      | _ => .grp 0
    | .addGrp, f => match f 0, f 1 with
      | .grp g₁, .grp g₂ => .grp (g₁ + g₂)
      | _, _ => .grp 0
    | .pi, f => match f 0 with
      | .zvec v => .grp (π v)
      | _ => .grp 0
  RelMap
    | .isInt, f => ∃ z : ℤ, f 0 = .int z
    | .leInt, f => ∃ a b : ℤ, f 0 = .int a ∧ f 1 = .int b ∧ a ≤ b
    | .isZVec, f => ∃ v : Fin d → ℤ, f 0 = .zvec v
    | .isGrp, f => ∃ g : Γ, f 0 = .grp g
    | .memD, f => ∃ v : Fin d → ℤ, f 0 = .zvec v ∧ v ∈ D
    | .isZSet, f => ∃ S : Set (Fin d → ℤ), f 0 = .zset S
    | .memZSet, f => ∃ (v : Fin d → ℤ) (S : Set (Fin d → ℤ)),
        f 0 = .zvec v ∧ f 1 = .zset S ∧ v ∈ S
    | .isGSet, f => ∃ A : Set Γ, f 0 = .gset A
    | .memGSet, f => ∃ (g : Γ) (A : Set Γ), f 0 = .grp g ∧ f 1 = .gset A ∧ g ∈ A

private lemma mem_tile_image_addEquiv_iff {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (e : Γ₁ ≃+ Γ₂) {k : ℕ} {F : Fin k → Set Γ₁} {E : Set Γ₁} {A : Fin k → Set Γ₁} :
    (fun j ↦ e '' A j) ∈ Tile (fun j ↦ e '' F j) (e '' E) ↔ A ∈ Tile F E := by
  have him : ∀ j, e '' F j + e '' A j = e '' (F j + A j) := fun j ↦ by
    ext x
    simp only [Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨f + a, ⟨f, hf, a, ha, rfl⟩, map_add e f a⟩
    · rintro ⟨_, ⟨f, hf, a, ha, rfl⟩, rfl⟩
      exact ⟨e f, ⟨f, hf, rfl⟩, e a, ⟨a, ha, rfl⟩, (map_add e f a).symm⟩
  simp only [mem_tile_iff]
  constructor
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · have hj := hds j
      rw [him j] at hj
      simpa only [← Set.image_comp, AddEquiv.symm_comp_self, Set.image_id] using
        hj.map_addEquiv e.symm
    · dsimp only [Function.onFun] at hdisj ⊢
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hx1 : e x ∈ e '' F i + e '' A i := by
        rw [him i]
        exact Set.mem_image_of_mem e hxi
      have hx2 : e x ∈ e '' F j + e '' A j := by
        rw [him j]
        exact Set.mem_image_of_mem e hxj
      exact Set.disjoint_left.mp (hdisj hij) hx1 hx2
    · apply Set.image_injective.mpr e.injective
      rw [Set.image_iUnion]
      exact (Set.iUnion_congr fun j ↦ (him j).symm).trans hunion
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [him j]
      exact (hds j).map_addEquiv e
    · rw [Function.onFun, him i, him j, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      exact Set.disjoint_left.mp (hdisj hij) hx (e.injective heq ▸ hy)
    · simp only [him, ← Set.image_iUnion, hunion]

private lemma realize_fun0_std {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 0) :
    (@Term.func (TilingLang d) α 0 f Fin.elim0).realize w =
      Structure.funMap (L := TilingLang d) f Fin.elim0 := by
  change Structure.funMap (L := TilingLang d) f
      (fun i ↦ (Fin.elim0 i : (TilingLang d).Term α).realize w) = _
  congr 1; ext i; exact Fin.elim0 i

private lemma realize_fun1_std {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 1) (t : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 1 f ![t]).realize w =
      Structure.funMap (L := TilingLang d) f ![t.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t] i).realize w) = _
  congr 1; ext i; fin_cases i; rfl

private lemma realize_fun2_std {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 2) (t₁ t₂ : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 2 f ![t₁, t₂]).realize w =
      Structure.funMap (L := TilingLang d) f ![t₁.realize w, t₂.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t₁, t₂] i).realize w) = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_piT_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} (w : α → StandardTilingModel d Γ) (t : (TilingLang d).Term α)
    (v : Fin d → ℤ)
    (hv : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w t = .zvec v) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (piT t) = .grp (π v) := by
  let _ := standardTilingStructure π D
  change (@Term.func (TilingLang d) α 1 .pi ![t]).realize w = .grp (π v)
  rw [realize_fun1_std, hv]
  rfl

private lemma realize_addGrpT_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} (w : α → StandardTilingModel d Γ) (t₁ t₂ : (TilingLang d).Term α) (g₁ g₂ : Γ)
    (h₁ : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w t₁ = .grp g₁)
    (h₂ : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w t₂ = .grp g₂) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (addGrpT t₁ t₂) = .grp (g₁ + g₂) := by
  let _ := standardTilingStructure π D
  change (@Term.func (TilingLang d) α 2 .addGrp ![t₁, t₂]).realize w = .grp (g₁ + g₂)
  rw [realize_fun2_std, h₁, h₂]
  rfl

private lemma realize_isIntF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (isIntF t) v xs ↔
      ∃ z : ℤ, @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
        _ (Sum.elim v xs) t = .int z :=
  Iff.rfl

private lemma realize_leIntF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (leIntF t₁ t₂) v xs ↔
      ∃ a b : ℤ,
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t₁ = .int a ∧
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t₂ = .int b ∧
        a ≤ b :=
  Iff.rfl

private lemma realize_isZVecF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (isZVecF t) v xs ↔
      ∃ u : Fin d → ℤ,
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t = .zvec u :=
  Iff.rfl

private lemma realize_isGrpF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (isGrpF t) v xs ↔
      ∃ g : Γ, @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
        _ (Sum.elim v xs) t = .grp g :=
  Iff.rfl

private lemma realize_memDF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (memDF t) v xs ↔
      ∃ u : Fin d → ℤ,
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t = .zvec u ∧ u ∈ D :=
  Iff.rfl

private lemma realize_isZSetF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (isZSetF t) v xs ↔
      ∃ S : Set (Fin d → ℤ),
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t = .zset S :=
  Iff.rfl

private lemma realize_memZSetF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (memZSetF t₁ t₂) v xs ↔
      ∃ (u : Fin d → ℤ) (S : Set (Fin d → ℤ)),
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t₁ = .zvec u ∧
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t₂ = .zset S ∧
        u ∈ S :=
  Iff.rfl

private lemma realize_isGSetF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (isGSetF t) v xs ↔
      ∃ A : Set Γ,
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t = .gset A :=
  Iff.rfl

private lemma realize_memGSetF_std {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ))
    {α : Type*} {n : ℕ} (v : α → StandardTilingModel d Γ) (xs : Fin n → StandardTilingModel d Γ)
    (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α n (memGSetF t₁ t₂) v xs ↔
      ∃ (g : Γ) (A : Set Γ),
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t₁ = .grp g ∧
        @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
          _ (Sum.elim v xs) t₂ = .gset A ∧
        g ∈ A :=
  Iff.rfl

private lemma realize_natTerm_standard {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) {α : Type*}
    (w : α → StandardTilingModel d Γ) (n : ℕ) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (natTerm (d := d) n) = .int (n : ℤ) := by
  let _ := standardTilingStructure π D
  induction n with
  | zero =>
    rw [natTerm_zero]
    change (@Term.func (TilingLang d) α 0 .zeroInt Fin.elim0).realize w = .int 0
    rw [realize_fun0_std]
    rfl
  | succ n ih =>
    rw [natTerm_succ]
    change (@Term.func (TilingLang d) α 2 .addInt ![natTerm n, oneIntT]).realize w =
      .int ((n + 1 : ℕ) : ℤ)
    rw [realize_fun2_std, ih]
    have h1 : (oneIntT (d := d)).realize w = .int 1 := by
      change (@Term.func (TilingLang d) α 0 .oneInt Fin.elim0).realize w = .int 1
      rw [realize_fun0_std]; rfl
    rw [h1]
    change StandardTilingModel.int ((n : ℤ) + 1) = StandardTilingModel.int ((n + 1 : ℕ) : ℤ)
    push_cast
    rfl

private lemma realize_intTerm_standard {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) {α : Type*}
    (w : α → StandardTilingModel d Γ) (z : ℤ) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (intTerm (d := d) z) = .int z := by
  let _ := standardTilingStructure π D
  cases z with
  | ofNat n =>
    rw [intTerm_ofNat]
    exact realize_natTerm_standard π D w n
  | negSucc n =>
    rw [intTerm_negSucc]
    change (@Term.func (TilingLang d) α 1 .negInt ![natTerm (n + 1)]).realize w =
      .int (Int.negSucc n)
    rw [realize_fun1_std, realize_natTerm_standard π D w (n + 1)]
    rfl

private lemma realize_vecTerm_standard {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) {α : Type*}
    (w : α → StandardTilingModel d Γ) (v : Fin d → ℤ) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (vecTerm (d := d) v) = .zvec v := by
  let _ := standardTilingStructure π D
  change StandardTilingModel.zvec (fun i ↦ match (intTerm (d := d) (v i)).realize w with
    | .int z => z | _ => 0) = .zvec v
  congr 1
  ext i
  rw [realize_intTerm_standard π D w (v i)]

private lemma realize_vecAddT_standard {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) {α : Type*}
    (w : α → StandardTilingModel d Γ) (t₁ t₂ : (TilingLang d).Term α) (u v : Fin d → ℤ)
    (h₁ : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w t₁ = .zvec u)
    (h₂ : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w t₂ = .zvec v) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (vecAddT t₁ t₂) = .zvec (u + v) := by
  let _ := standardTilingStructure π D
  change StandardTilingModel.zvec (fun i ↦
    match (@Term.func (TilingLang d) α 2 .addInt ![coordT i t₁, coordT i t₂]).realize w with
    | .int z => z | _ => 0) = .zvec (u + v)
  congr 1
  ext i
  rw [realize_fun2_std]
  have hc₁ : (coordT i t₁).realize w = .int (u i) := by
    change (@Term.func (TilingLang d) α 1 (.coord i) ![t₁]).realize w = .int (u i)
    rw [realize_fun1_std, h₁]; rfl
  have hc₂ : (coordT i t₂).realize w = .int (v i) := by
    change (@Term.func (TilingLang d) α 1 (.coord i) ![t₂]).realize w = .int (v i)
    rw [realize_fun1_std, h₂]; rfl
  rw [hc₁, hc₂]
  rfl

private lemma realize_vecSmulT_standard {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) {α : Type*}
    (w : α → StandardTilingModel d Γ) (tc tv : (TilingLang d).Term α) (c : ℤ) (v : Fin d → ℤ)
    (hc : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w tc = .int c)
    (hv : @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w tv = .zvec v) :
    @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
      α w (vecSmulT tc tv) = .zvec (c • v) := by
  let _ := standardTilingStructure π D
  change StandardTilingModel.zvec (fun i ↦
    match (@Term.func (TilingLang d) α 2 .mulInt ![tc, coordT i tv]).realize w with
    | .int z => z | _ => 0) = .zvec (c • v)
  congr 1
  ext i
  rw [realize_fun2_std, hc]
  have hcv : (coordT i tv).realize w = .int (v i) := by
    change (@Term.func (TilingLang d) α 1 (.coord i) ![tv]).realize w = .int (v i)
    rw [realize_fun1_std, hv]; rfl
  rw [hcv]
  rfl

private lemma realize_vecSumT_standard {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (D : Set (Fin d → ℤ)) {α : Type*}
    (w : α → StandardTilingModel d Γ) :
    ∀ {r : ℕ} (ts : Fin r → (TilingLang d).Term α) (vs : Fin r → (Fin d → ℤ)),
      (∀ l, @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
        α w (ts l) = .zvec (vs l)) →
      @Term.realize (TilingLang d) (StandardTilingModel d Γ) (standardTilingStructure π D)
        α w (vecSumT ts) = .zvec (∑ l, vs l)
  | 0, _, vs, _ => by
    let _ := standardTilingStructure π D
    rw [vecSumT_zero, realize_vecTerm_standard π D, Fin.sum_univ_zero]
  | r + 1, ts, vs, hts => by
    let _ := standardTilingStructure π D
    rw [vecSumT_succ]
    have ih := realize_vecSumT_standard π D w (fun l : Fin r ↦ ts l.castSucc)
      (fun l : Fin r ↦ vs l.castSucc) (fun l ↦ hts l.castSucc)
    have hadd := realize_vecAddT_standard π D w (vecSumT fun l : Fin r ↦ ts l.castSucc)
      (ts (Fin.last r)) (∑ l : Fin r, vs l.castSucc) (vs (Fin.last r)) ih (hts (Fin.last r))
    simpa only [← Fin.sum_univ_castSucc] using hadd

/-- Any surjective quotient $\pi' : \mathbb{Z}^d \to+ \Gamma'$ sharing $\ker(\pi') = \ker(\pi)$
makes `StandardTilingModel d Γ'` a model of `tilingBaseTheory d π hD`. -/
theorem standardTilingModel_models_tilingBaseTheory_of_ker_eq {d : ℕ}
    {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (π' : (Fin d → ℤ) →+ Γ') (hsurj' : Surjective π') (hker : π'.ker = π.ker) :
    @Theory.Model (TilingLang d) (StandardTilingModel d Γ')
      (standardTilingStructure π' D) (tilingBaseTheory d π hD) := by
  let _ := standardTilingStructure π' D
  rw [Theory.model_iff]
  intro σ hσ
  rw [tilingBaseTheory_def] at hσ
  rcases hσ with (((((hσ | hσ) | hσ) | hσ) | hσ) | hσ) | hσ
  · -- `intRingAxioms`
    rw [intRingAxioms_def] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · intro x ⟨z, hx⟩; subst hx; exact ⟨-z, rfl⟩
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩; subst hx hy; exact ⟨a + b, rfl⟩
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩; subst hx hy; exact ⟨a * b, rfl⟩
    · intro x y z ⟨a, hx⟩ ⟨b, hy⟩ ⟨c, hz⟩
      subst hx hy hz; exact congrArg StandardTilingModel.int (add_assoc a b c)
    · intro x ⟨a, hx⟩; subst hx; exact congrArg StandardTilingModel.int (zero_add a)
    · intro x ⟨a, hx⟩; subst hx; exact congrArg StandardTilingModel.int (neg_add_cancel a)
    · intro x y z ⟨a, hx⟩ ⟨b, hy⟩ ⟨c, hz⟩
      subst hx hy hz; exact congrArg StandardTilingModel.int (mul_assoc a b c)
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩
      subst hx hy; exact congrArg StandardTilingModel.int (mul_comm a b)
    · intro x ⟨a, hx⟩; subst hx; exact congrArg StandardTilingModel.int (one_mul a)
    · intro x y z ⟨a, hx⟩ ⟨b, hy⟩ ⟨c, hz⟩
      subst hx hy hz; exact congrArg StandardTilingModel.int (mul_add a b c)
  · -- `intOrderAxioms`
    rw [intOrderAxioms_def] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro x ⟨a, hx⟩; subst hx; exact ⟨a, a, rfl, rfl, le_rfl⟩
    · intro x y z ⟨a, hx⟩ ⟨b, hy⟩ ⟨c, hz⟩ h1 h2
      subst hx hy hz
      rcases h1 with ⟨a₁, b₁, ha₁, hb₁, hab⟩
      rcases h2 with ⟨b₂, c₂, hb₂, hc₂, hbc⟩
      cases ha₁; cases hb₁; cases hb₂; cases hc₂
      exact ⟨a, c, rfl, rfl, le_trans hab hbc⟩
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩ h1 h2
      subst hx hy
      rcases h1 with ⟨a₁, b₁, ha₁, hb₁, hab⟩
      rcases h2 with ⟨b₂, a₂, hb₂, ha₂, hba⟩
      cases ha₁; cases hb₁; cases hb₂; cases ha₂
      exact congrArg StandardTilingModel.int (le_antisymm hab hba)
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩
      subst hx hy
      rw [BoundedFormula.realize_sup, realize_leIntF_std π' D, realize_leIntF_std π' D]
      rcases le_total a b with h | h
      · exact Or.inl ⟨a, b, rfl, rfl, h⟩
      · exact Or.inr ⟨b, a, rfl, rfl, h⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      cases ha; cases hb; omega
    · intro x y z ⟨a, hx⟩ ⟨b, hy⟩ ⟨c, hz⟩ h1
      subst hx hy hz
      rcases h1 with ⟨a₁, b₁, ha₁, hb₁, hab⟩
      cases ha₁; cases hb₁
      exact ⟨c + a, c + b, rfl, rfl, by omega⟩
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩
      subst hx hy
      simp only [BoundedFormula.realize_imp, ltIntF_def, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, realize_leIntF_std π' D]
      rintro ⟨h0a, hna⟩ ⟨h0b, hnb⟩
      rcases h0a with ⟨_, _, h1, h2, hle1⟩; cases h1; cases h2
      rcases h0b with ⟨_, _, h1, h2, hle2⟩; cases h1; cases h2
      have ha : 0 < a := lt_of_le_of_ne hle1 fun h ↦
        hna ⟨a, 0, rfl, rfl, h ▸ le_rfl⟩
      have hb : 0 < b := lt_of_le_of_ne hle2 fun h ↦
        hnb ⟨b, 0, rfl, rfl, h ▸ le_rfl⟩
      refine ⟨⟨0, a * b, rfl, rfl, (Int.mul_pos ha hb).le⟩, ?_⟩
      rintro ⟨_, _, h1, h2, hle⟩; cases h1; cases h2
      exact (not_le_of_gt (Int.mul_pos ha hb)) hle
    · intro x ⟨a, hx⟩
      subst hx
      simp only [BoundedFormula.realize_imp, ltIntF_def, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, realize_leIntF_std π' D]
      rintro ⟨h0a, hna⟩
      rcases h0a with ⟨_, _, h1, h2, hle⟩; cases h1; cases h2
      have ha : 0 < a := lt_of_le_of_ne hle fun h ↦
        hna ⟨a, 0, rfl, rfl, h ▸ le_rfl⟩
      exact ⟨1, a, rfl, rfl, by omega⟩
    · intro x y ⟨a, hx⟩ ⟨b, hy⟩
      subst hx hy
      simp only [BoundedFormula.realize_imp, ltIntF_def, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        realize_isIntF_std π' D, realize_leIntF_std π' D]
      rintro ⟨h0b, hnb⟩
      rcases h0b with ⟨_, _, h1, h2, hle⟩; cases h1; cases h2
      have hb : 0 < b := lt_of_le_of_ne hle fun h ↦
        hnb ⟨b, 0, rfl, rfl, h ▸ le_rfl⟩
      refine ⟨.int (a / b), .int (a % b),
        ⟨⟨⟨⟨⟨a / b, rfl⟩, ⟨a % b, rfl⟩⟩,
            congrArg StandardTilingModel.int (Int.mul_ediv_add_emod a b).symm⟩,
          ⟨0, a % b, rfl, rfl, Int.emod_nonneg a (by omega)⟩⟩,
          ⟨⟨a % b, b, rfl, rfl, (Int.emod_lt_of_pos a hb).le⟩, ?_⟩⟩⟩
      rintro ⟨_, _, h1, h2, hle'⟩; cases h1; cases h2
      exact (not_le_of_gt (Int.emod_lt_of_pos a hb)) hle'
  · -- `intIndAxioms`
    rw [intIndAxioms_def] at hσ
    rcases hσ with ⟨n, φ, rfl⟩
    rw [Sentence.realize_alls]
    intro xs h0 hstep x hx hx0
    have hx' : ∃ z : ℤ, x = .int z := by
      have hr := (realize_isIntF_std π' D Empty.elim (Fin.snoc xs x)
        (bvTerm (Fin.last n))).mp hx
      rwa [realize_bvTerm, Fin.snoc_last] at hr
    rcases hx' with ⟨z, rfl⟩
    have hx0' : 0 ≤ z := by
      have hr := (realize_leIntF_std π' D Empty.elim (Fin.snoc xs (.int z))
        zeroIntT (bvTerm (Fin.last n))).mp hx0
      rcases hr with ⟨_, _, h1, h2, hab⟩
      have h0_val : (zeroIntT (d := d)).realize
          (Sum.elim Empty.elim (Fin.snoc xs (.int z))) = .int 0 := rfl
      rw [h0_val] at h1
      rw [realize_bvTerm, Fin.snoc_last] at h2
      cases h1; cases h2
      exact hab
    lift z to ℕ using hx0'
    induction z with
    | zero =>
      rw [BoundedFormula.realize_substLast] at h0
      have hzero : (zeroIntT (d := d)).realize (Sum.elim Empty.elim xs) =
          StandardTilingModel.int (0 : ℕ) := rfl
      rwa [hzero] at h0
    | succ k ih =>
      have hk_int : (isIntF (bvTerm (d := d) (Fin.last n))).Realize Empty.elim
          (Fin.snoc xs (StandardTilingModel.int (k : ℤ))) := by
        rw [realize_isIntF_std π' D]
        exact ⟨(k : ℤ), by simp⟩
      have hk_le : (leIntF zeroIntT (bvTerm (d := d) (Fin.last n))).Realize Empty.elim
          (Fin.snoc xs (StandardTilingModel.int (k : ℤ))) := by
        rw [realize_leIntF_std π' D]
        have h0_val : (zeroIntT (d := d)).realize
            (Sum.elim Empty.elim (Fin.snoc xs (StandardTilingModel.int (k : ℤ)))) =
            StandardTilingModel.int 0 := rfl
        rw [h0_val]
        exact ⟨0, (k : ℤ), rfl, by simp, Int.natCast_nonneg k⟩
      have hs := hstep (.int (k : ℤ)) hk_int hk_le (ih hk_int hk_le)
      rw [BoundedFormula.realize_substLast] at hs
      have hterm : (addIntT (d := d) (bvTerm (Fin.last n)) oneIntT).realize
          (Sum.elim Empty.elim (Fin.snoc xs (StandardTilingModel.int (k : ℤ)))) =
          StandardTilingModel.int (((k + 1 : ℕ) : ℤ)) := by
        change (@Term.func (TilingLang d) _ 2 .addInt
          ![bvTerm (Fin.last n), oneIntT]).realize _ =
          StandardTilingModel.int (((k + 1 : ℕ) : ℤ))
        rw [realize_fun2_std]
        have h1_val : (oneIntT (d := d)).realize
            (Sum.elim Empty.elim (Fin.snoc xs (StandardTilingModel.int (k : ℤ)))) =
            StandardTilingModel.int 1 := rfl
        rw [realize_bvTerm, Fin.snoc_last, h1_val]
        change StandardTilingModel.int ((k : ℤ) + 1) = StandardTilingModel.int (((k + 1 : ℕ) : ℤ))
        push_cast; rfl
      rw [hterm, realize_liftAt_one_snoc_snoc] at hs
      exact hs
  · -- `zvecAxioms`
    rw [zvecAxioms_def] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · rw [Sentence.realize_alls]
      intro xs _
      exact ⟨_, rfl⟩
    · intro x ⟨v, hx⟩
      subst hx
      rw [realize_listConj]
      intro ψ hψ
      rw [List.mem_ofFn] at hψ
      rcases hψ with ⟨i, rfl⟩
      rw [realize_isIntF_std π' D]
      exact ⟨v i, rfl⟩
    · rw [Sentence.realize_alls]
      intro xs hxs
      rw [realize_listConj] at hxs ⊢
      intro ψ hψ
      rw [List.mem_ofFn] at hψ
      rcases hψ with ⟨i, rfl⟩
      have hi : (isIntF (d := d) (bvTerm i)).Realize Empty.elim xs :=
        hxs _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [realize_isIntF_std π' D, realize_bvTerm] at hi
      rcases hi with ⟨z, hz⟩
      rw [BoundedFormula.realize_bdEqual, realize_bvTerm]
      change StandardTilingModel.int (match xs i with | .int z => z | _ => 0) = xs i
      rw [hz]
    · intro x y ⟨u, hx⟩ ⟨v, hy⟩ hcoords
      subst hx hy
      rw [realize_listConj] at hcoords
      rw [BoundedFormula.realize_bdEqual]
      change StandardTilingModel.zvec u = StandardTilingModel.zvec v
      congr 1
      ext i
      have hi := hcoords _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [BoundedFormula.realize_bdEqual] at hi
      change StandardTilingModel.int (u i) = StandardTilingModel.int (v i) at hi
      exact StandardTilingModel.int.inj hi
  · -- `grpAxioms`
    rw [grpAxioms_def] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · intro x ⟨g, hx⟩; subst hx; exact ⟨-g, rfl⟩
    · intro x y ⟨g₁, hx⟩ ⟨g₂, hy⟩; subst hx hy; exact ⟨g₁ + g₂, rfl⟩
    · intro x ⟨v, hx⟩; subst hx; exact ⟨π' v, rfl⟩
    · intro x y z ⟨g₁, hx⟩ ⟨g₂, hy⟩ ⟨g₃, hz⟩
      subst hx hy hz; exact congrArg StandardTilingModel.grp (add_assoc g₁ g₂ g₃)
    · intro x ⟨g, hx⟩; subst hx; exact congrArg StandardTilingModel.grp (zero_add g)
    · intro x ⟨g, hx⟩; subst hx; exact congrArg StandardTilingModel.grp (neg_add_cancel g)
    · intro x y ⟨g₁, hx⟩ ⟨g₂, hy⟩
      subst hx hy; exact congrArg StandardTilingModel.grp (add_comm g₁ g₂)
    · intro x y ⟨u, hx⟩ ⟨v, hy⟩
      subst hx hy
      rw [BoundedFormula.realize_bdEqual]
      have h1 := realize_piT_std π' D
        (Sum.elim default (Fin.snoc (Fin.snoc default (StandardTilingModel.zvec u))
          (StandardTilingModel.zvec v)))
        (vecAddT (bv0 (d := d) (n := 1)) bv1) (u + v)
        (realize_vecAddT_standard π' D _ (bv0 (d := d) (n := 1)) (bv1 (d := d) (n := 0))
          u v rfl rfl)
      have h2 := realize_addGrpT_std π' D
        (Sum.elim default (Fin.snoc (Fin.snoc default (StandardTilingModel.zvec u))
          (StandardTilingModel.zvec v)))
        (piT (bv0 (d := d) (n := 1))) (piT bv1) (π' u) (π' v)
        (realize_piT_std π' D _ (bv0 (d := d) (n := 1)) u rfl)
        (realize_piT_std π' D _ (bv1 (d := d) (n := 0)) v rfl)
      rw [h1, h2, map_add]
    · intro x ⟨g, hx⟩
      subst hx
      obtain ⟨v, hv⟩ := hsurj' g
      rw [BoundedFormula.realize_ex]
      refine ⟨.zvec v, ?_⟩
      rw [BoundedFormula.realize_inf, realize_isZVecF_std π' D, BoundedFormula.realize_bdEqual]
      refine ⟨⟨v, rfl⟩, ?_⟩
      change StandardTilingModel.grp (π' v) = .grp g
      exact congrArg StandardTilingModel.grp hv
  · -- `compAxioms`
    rw [compAxioms_def] at hσ
    rcases hσ with ⟨n, φ, rfl⟩ | ⟨n, φ, rfl⟩
    · rw [Sentence.realize_alls]
      intro xs
      rw [BoundedFormula.realize_ex]
      refine ⟨.zset {v : Fin d → ℤ | φ.Realize Empty.elim (Fin.snoc xs (.zvec v))}, ?_⟩
      rw [BoundedFormula.realize_inf, realize_isZSetF_std π' D, BoundedFormula.realize_all]
      refine ⟨⟨{v : Fin d → ℤ | φ.Realize Empty.elim (Fin.snoc xs (.zvec v))}, by simp⟩,
        fun x hx ↦ ?_⟩
      have hx' : ∃ v : Fin d → ℤ, x = .zvec v := by
        have hr := (realize_isZVecF_std π' D Empty.elim _
          (bvTerm (Fin.last (n + 1)))).mp hx
        rwa [realize_bvTerm, Fin.snoc_last] at hr
      rcases hx' with ⟨v, rfl⟩
      rw [BoundedFormula.realize_iff, realize_memZSetF_std π' D, realize_liftAt_one_snoc_snoc]
      simp only [realize_bvTerm, Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun ⟨v', S', hv', hS', hmem⟩ ↦ by cases hv'; cases hS'; exact hmem,
        fun h ↦ ⟨v, _, rfl, rfl, h⟩⟩
    · rw [Sentence.realize_alls]
      intro xs
      rw [BoundedFormula.realize_ex]
      refine ⟨.gset {g : Γ' | φ.Realize Empty.elim (Fin.snoc xs (.grp g))}, ?_⟩
      rw [BoundedFormula.realize_inf, realize_isGSetF_std π' D, BoundedFormula.realize_all]
      refine ⟨⟨{g : Γ' | φ.Realize Empty.elim (Fin.snoc xs (.grp g))}, by simp⟩,
        fun x hx ↦ ?_⟩
      have hx' : ∃ g : Γ', x = .grp g := by
        have hr := (realize_isGrpF_std π' D Empty.elim _
          (bvTerm (Fin.last (n + 1)))).mp hx
        rwa [realize_bvTerm, Fin.snoc_last] at hr
      rcases hx' with ⟨g, rfl⟩
      rw [BoundedFormula.realize_iff, realize_memGSetF_std π' D, realize_liftAt_one_snoc_snoc]
      simp only [realize_bvTerm, Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun ⟨g', A', hg', hA', hmem⟩ ↦ by cases hg'; cases hA'; exact hmem,
        fun h ↦ ⟨g, _, rfl, rfl, h⟩⟩
  · -- `kerDomainAxioms`
    rw [kerDomainAxioms_def] at hσ
    rcases hσ with (⟨l, rfl⟩ | (rfl | rfl | rfl | rfl)) | ⟨v, hv, rfl⟩
    · have hmem : kerBasis π l ∈ π'.ker := by rw [hker]; exact kerBasis_mem π l
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        realize_piT_std π' D _ _ (kerBasis π l) (realize_vecTerm_standard π' D _ _)]
      exact congrArg StandardTilingModel.grp hmem
    · intro x ⟨v, hx⟩ hpi
      subst hx
      have hv_ker' : v ∈ π'.ker := StandardTilingModel.grp.inj hpi
      have hv_ker : v ∈ π.ker := hker ▸ hv_ker'
      obtain ⟨c, hc⟩ := kerBasis_span π hv_ker
      rw [show (default : Empty → StandardTilingModel d Γ') = Empty.elim from Subsingleton.elim _ _,
        show Fin.snoc (default : Fin 0 → StandardTilingModel d Γ') (.zvec v) = ![.zvec v] from
          funext fun i ↦ by fin_cases i; rfl,
        realize_exsLoop]
      refine ⟨fun l ↦ .int (c l), ?_⟩
      rw [BoundedFormula.realize_inf, realize_listConj]
      refine ⟨fun ψ hψ ↦ ?_, ?_⟩
      · rw [List.mem_ofFn] at hψ
        rcases hψ with ⟨l, rfl⟩
        rw [realize_isIntF_std π' D]
        exact ⟨c l, by simp [Fin.append_right]⟩
      · rw [BoundedFormula.realize_bdEqual]
        have hsum := realize_vecSumT_standard π' D
          (Sum.elim Empty.elim
            (Fin.append ![StandardTilingModel.zvec v] fun l ↦ .int (c l)))
          (fun l ↦ vecSmulT (bvTerm (Fin.natAdd 1 l)) (vecTerm (kerBasis π l)))
          (fun l ↦ c l • kerBasis π l)
          (fun l ↦ realize_vecSmulT_standard π' D _ _ _ (c l) (kerBasis π l)
            (by simp [Fin.append_right])
            (realize_vecTerm_standard π' D _ (kerBasis π l)))
        have hleft : (bvTerm (d := d) (Fin.castAdd (kerRank π) 0)).realize
            (Sum.elim Empty.elim
              (Fin.append ![StandardTilingModel.zvec v] fun l ↦ .int (c l))) =
            (StandardTilingModel.zvec v : StandardTilingModel d Γ') := by
          simp [Fin.append_left]
        rw [hleft, hsum, hc]
    · intro x ⟨v, hx, _⟩; exact ⟨v, hx⟩
    · intro d₁ d₂ k₁ k₂ ⟨v₁, hd₁, hv₁D⟩ ⟨v₂, hd₂, hv₂D⟩ ⟨u₁, hk₁⟩ ⟨u₂, hk₂⟩ hp₁ hp₂ heq
      subst hd₁ hd₂ hk₁ hk₂
      have hu₁ : u₁ ∈ π.ker := hker ▸ StandardTilingModel.grp.inj hp₁
      have hu₂ : u₂ ∈ π.ker := hker ▸ StandardTilingModel.grp.inj hp₂
      have hadd₁ := realize_vecAddT_standard π' D
        (Sum.elim Empty.elim ![StandardTilingModel.zvec v₁, StandardTilingModel.zvec v₂,
          StandardTilingModel.zvec u₁, StandardTilingModel.zvec u₂])
        (bv0 (d := d) (n := 3)) (bv2 (d := d) (n := 1)) v₁ u₁ rfl rfl
      have hadd₂ := realize_vecAddT_standard π' D
        (Sum.elim Empty.elim ![StandardTilingModel.zvec v₁, StandardTilingModel.zvec v₂,
          StandardTilingModel.zvec u₁, StandardTilingModel.zvec u₂])
        (bv1 (d := d) (n := 2)) (bv3 (d := d) (n := 0)) v₂ u₂ rfl rfl
      change (vecAddT (bv0 (n := 3)) (bv2 (n := 1))).realize
          (Sum.elim Empty.elim ![StandardTilingModel.zvec v₁, StandardTilingModel.zvec v₂,
            StandardTilingModel.zvec u₁, StandardTilingModel.zvec u₂]) =
        (vecAddT (bv1 (n := 2)) (bv3 (n := 0))).realize
          (Sum.elim Empty.elim ![StandardTilingModel.zvec v₁, StandardTilingModel.zvec v₂,
            StandardTilingModel.zvec u₁, StandardTilingModel.zvec u₂]) at heq
      rw [hadd₁, hadd₂] at heq
      have hsum_eq : v₁ + u₁ = v₂ + u₂ := StandardTilingModel.zvec.inj heq
      obtain ⟨hv_eq, hu_eq⟩ := (isDirectSum_iff.mp hD).2.1
        v₁ hv₁D u₁ hu₁ v₂ hv₂D u₂ hu₂ hsum_eq
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual]
      change StandardTilingModel.zvec v₁ = .zvec v₂ ∧
        StandardTilingModel.zvec u₁ = .zvec u₂
      exact ⟨congrArg StandardTilingModel.zvec hv_eq, congrArg StandardTilingModel.zvec hu_eq⟩
    · intro x ⟨v, hx⟩
      subst hx
      have hv_mem : v ∈ D + (π.ker : Set (Fin d → ℤ)) := by
        rw [hD.add_eq]; exact Set.mem_univ v
      obtain ⟨w, hwD, u, hu, hwu⟩ := hv_mem
      have hu' : π' u = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hu
      rw [BoundedFormula.realize_ex]
      refine ⟨.zvec w, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨.zvec u, ?_⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
        realize_memDF_std π' D, realize_isZVecF_std π' D,
        BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual]
      have hpi := realize_piT_std π' D
        (Sum.elim Empty.elim
          ![(StandardTilingModel.zvec v : StandardTilingModel d Γ'), .zvec w, .zvec u])
        (bv2 (d := d) (n := 0)) u rfl
      rw [hu'] at hpi
      have hadd := realize_vecAddT_standard π' D
        (Sum.elim Empty.elim ![StandardTilingModel.zvec v,
          StandardTilingModel.zvec w, StandardTilingModel.zvec u])
        (bv1 (d := d) (n := 1)) (bv2 (d := d) (n := 0)) w u rfl rfl
      refine ⟨⟨⟨⟨w, rfl, hwD⟩, ⟨u, rfl⟩⟩, hpi⟩, ?_⟩
      change StandardTilingModel.zvec v =
        (vecAddT (bv1 (n := 1)) (bv2 (n := 0))).realize
          (Sum.elim Empty.elim ![StandardTilingModel.zvec v,
            StandardTilingModel.zvec w, StandardTilingModel.zvec u])
      rw [hadd]
      exact congrArg StandardTilingModel.zvec hwu.symm
    · rw [Sentence.Realize, Formula.Realize, realize_memDF_std π' D]
      exact ⟨v, realize_vecTerm_standard π' D _ v, hv⟩

/-- The standard 5-sorted structure `standardTilingStructure π D` on `StandardTilingModel d Γ`
models `tilingBaseTheory d π hD`. -/
theorem standardTilingModel_models_tilingBaseTheory {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) :
    @Theory.Model (TilingLang d) (StandardTilingModel d Γ)
      (standardTilingStructure π D) (tilingBaseTheory d π hD) :=
  standardTilingModel_models_tilingBaseTheory_of_ker_eq π hD π hsurj rfl

/-- `tilingBaseTheory d π hD` is satisfiable (consistent) in `Type` for every surjective
homomorphism $\pi : \mathbb{Z}^d \to+ \Gamma$ and fundamental domain $D$ for $\ker(\pi)$. -/
theorem tilingBaseTheory_isSatisfiable {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) :
    (tilingBaseTheory d π hD).IsSatisfiable := by
  let _ : Nonempty (StandardTilingModel d ((Fin d → ℤ) ⧸ π.ker)) := ⟨.int 0⟩
  let _ := standardTilingStructure (QuotientAddGroup.mk' π.ker) D
  have hmod : StandardTilingModel d ((Fin d → ℤ) ⧸ π.ker) ⊨ tilingBaseTheory d π hD :=
    standardTilingModel_models_tilingBaseTheory_of_ker_eq π hD
      (QuotientAddGroup.mk' π.ker) (QuotientAddGroup.mk'_surjective π.ker)
      (QuotientAddGroup.ker_mk' π.ker)
  exact ⟨Theory.ModelType.of (tilingBaseTheory d π hD)
    (StandardTilingModel d ((Fin d → ℤ) ⧸ π.ker))⟩

/-- In the standard model `StandardTilingModel d Γ`, `tilingSentenceZ F_tilde` holds if and only
if $\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d)$ is nonempty. -/
theorem standardTilingModel_models_tilingSentenceZ_iff {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F_tilde : Fin k → Finset (Fin d → ℤ)) :
    let _ := standardTilingStructure π D
    StandardTilingModel d Γ ⊨ tilingSentenceZ F_tilde ↔
      (Tile (fun j ↦ (F_tilde j : Set (Fin d → ℤ))) Set.univ).Nonempty := by
  let _ := standardTilingStructure π D
  have hM : StandardTilingModel d Γ ⊨ tilingBaseTheory d π hD :=
    standardTilingModel_models_tilingBaseTheory π hsurj hD
  let _ : AddCommGroup (ZVec d (StandardTilingModel d Γ)) := zvecAddCommGroup hM
  have hcast_val : ∀ v : Fin d → ℤ, (castVec hM v).val = .zvec v := fun v ↦ by
    have h := realize_vecTerm hM (Sum.elim Empty.elim Fin.elim0) v
    rw [realize_vecTerm_standard π D] at h
    exact h.symm
  have hcast_bij : Bijective (castVec hM) := by
    refine ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩
    · have h := congrArg ZVec.val huv
      rw [hcast_val u, hcast_val v] at h
      exact StandardTilingModel.zvec.inj h
    · obtain ⟨v, hv⟩ := x.mem
      exact ⟨v, ZVec.ext ((hcast_val v).trans hv.symm)⟩
  let eZ : (Fin d → ℤ) ≃+ ZVec d (StandardTilingModel d Γ) :=
    AddEquiv.ofBijective (castVec hM) hcast_bij
  have hsent := realize_tilingSentenceZ_iff hM F_tilde
  dsimp only at hsent
  change StandardTilingModel d Γ ⊨ tilingSentenceZ F_tilde ↔
    (Tile (fun j ↦ (F_tilde j : Set (Fin d → ℤ))) Set.univ).Nonempty
  rw [hsent]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun j ↦ eZ.symm '' (A j).carrier, ?_⟩
    have h := (mem_tile_image_addEquiv_iff eZ.symm
      (F := fun j ↦ eZ '' (F_tilde j : Set (Fin d → ℤ))) (E := Set.univ)
      (A := fun j ↦ (A j).carrier)).mpr hA
    simpa only [← Set.image_comp, AddEquiv.symm_comp_self, Set.image_id,
      Set.image_univ_of_surjective eZ.symm.surjective] using h
  · rintro ⟨A, hA⟩
    let A_int : Fin k → InternalZSet d (StandardTilingModel d Γ) :=
      fun j ↦ ⟨.zset (A j), ⟨A j, rfl⟩⟩
    have hA_carr : ∀ j, (A_int j).carrier = eZ '' A j := fun j ↦ by
      ext x
      obtain ⟨v, hv⟩ := eZ.surjective x
      subst hv
      rw [InternalZSet.mem_carrier]
      dsimp only [A_int, standardTilingStructure]
      change (∃ (v' : Fin d → ℤ) (S' : Set (Fin d → ℤ)),
        (castVec hM v).val = .zvec v' ∧
        StandardTilingModel.zset (A j) = .zset S' ∧ v' ∈ S') ↔ eZ v ∈ eZ '' A j
      rw [hcast_val v, eZ.injective.mem_set_image]
      constructor
      · rintro ⟨v', S', hv', hS', hmem⟩; cases hv'; cases hS'; exact hmem
      · intro hv; exact ⟨v, A j, rfl, rfl, hv⟩
    refine ⟨A_int, ?_⟩
    have h := (mem_tile_image_addEquiv_iff eZ
      (F := fun j ↦ (F_tilde j : Set (Fin d → ℤ))) (E := Set.univ) (A := A)).mpr hA
    rw [Set.image_univ_of_surjective eZ.surjective] at h
    have heZ_im : ∀ S : Set (Fin d → ℤ), eZ '' S = castVec hM '' S := fun _ ↦ rfl
    simp only [← hA_carr, heZ_im] at h
    exact h

/-- In the standard model `StandardTilingModel d Γ`, `tilingSentenceG π hsurj hD F` holds if and
only if $\mathrm{Tile}(F_1, \dots, F_k; \Gamma)$ is nonempty. -/
theorem standardTilingModel_models_tilingSentenceG_iff {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F : Fin k → Finset Γ) :
    let _ := standardTilingStructure π D
    StandardTilingModel d Γ ⊨ tilingSentenceG π hsurj hD F ↔
      (Tile (fun j ↦ (F j : Set Γ)) Set.univ).Nonempty := by
  let _ := standardTilingStructure π D
  have hM : StandardTilingModel d Γ ⊨ tilingBaseTheory d π hD :=
    standardTilingModel_models_tilingBaseTheory π hsurj hD
  let _ : AddCommGroup (ZVec d (StandardTilingModel d Γ)) := zvecAddCommGroup hM
  let _ : AddCommGroup (Grp d (StandardTilingModel d Γ)) := grpAddCommGroup hM
  have hcast_val : ∀ v : Fin d → ℤ, (castVec hM v).val = .zvec v := fun v ↦ by
    have h := realize_vecTerm hM (Sum.elim Empty.elim Fin.elim0) v
    rw [realize_vecTerm_standard π D] at h
    exact h.symm
  have hpi_val : ∀ v : Fin d → ℤ, (piM hM (castVec hM v)).val = .grp (π v) := fun v ↦ by
    rw [← realize_grpTerm hM (Sum.elim Empty.elim Fin.elim0) v, grpTerm_def]
    change (@Term.func (TilingLang d) _ 1 .pi ![vecTerm v]).realize
      (Sum.elim Empty.elim Fin.elim0) = StandardTilingModel.grp (π v)
    rw [realize_fun1_std, realize_vecTerm_standard π D]
    rfl
  let eG : Γ ≃+ Grp d (StandardTilingModel d Γ) :=
    { toFun := fun g ↦ ⟨.grp g, ⟨g, rfl⟩⟩
      invFun := fun x ↦ x.mem.choose
      left_inv := fun g ↦ StandardTilingModel.grp.inj (Exists.choose_spec (⟨g, rfl⟩ :
        ∃ g' : Γ, StandardTilingModel.grp g = .grp g')).symm
      right_inv := fun x ↦ Grp.ext x.mem.choose_spec.symm
      map_add' := fun g₁ g₂ ↦ Grp.ext <| by
        have hadd := realize_addGrpT hM (Sum.elim Empty.elim ![.grp g₁, .grp g₂])
          (bv0 (n := 1)) bv1 ⟨.grp g₁, ⟨g₁, rfl⟩⟩ ⟨.grp g₂, ⟨g₂, rfl⟩⟩ rfl rfl
        dsimp only at hadd
        rw [← hadd]
        change _ = (@Term.func (TilingLang d) _ 2 .addGrp ![bv0 (n := 1), bv1]).realize _
        rw [realize_fun2_std]
        rfl }
  have hpi_eq : ∀ v : Fin d → ℤ, piM hM (castVec hM v) = eG (π v) := fun v ↦
    Grp.ext (hpi_val v)
  have hF_im : ∀ j : Fin k,
      piM hM '' (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ))) =
        eG '' (F j : Set Γ) := fun j ↦ by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, mem_cosetLiftFinset_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨g, hg, by rw [hpi_eq, map_cosetRep]⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨castVec hM (cosetRep π hsurj hD g),
        ⟨cosetRep π hsurj hD g, ⟨g, hg, rfl⟩, rfl⟩, by rw [hpi_eq, map_cosetRep]⟩
  have hsent := realize_tilingSentenceG_iff π hsurj hD hM F
  dsimp only at hsent
  change StandardTilingModel d Γ ⊨ tilingSentenceG π hsurj hD F ↔
    (Tile (fun j ↦ (F j : Set Γ)) Set.univ).Nonempty
  rw [hsent]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun j ↦ eG.symm '' (A j).carrier, ?_⟩
    have hA' : (fun j ↦ (A j).carrier) ∈ Tile (fun j ↦ eG '' (F j : Set Γ)) Set.univ := by
      simpa only [hF_im] using hA
    have h := (mem_tile_image_addEquiv_iff eG.symm
      (F := fun j ↦ eG '' (F j : Set Γ)) (E := Set.univ) (A := fun j ↦ (A j).carrier)).mpr hA'
    simpa only [← Set.image_comp, AddEquiv.symm_comp_self, Set.image_id,
      Set.image_univ_of_surjective eG.symm.surjective] using h
  · rintro ⟨A, hA⟩
    let A_int : Fin k → InternalGSet d (StandardTilingModel d Γ) :=
      fun j ↦ ⟨.gset (A j), ⟨A j, rfl⟩⟩
    have hA_carr : ∀ j, (A_int j).carrier = eG '' A j := fun j ↦ by
      ext x
      obtain ⟨g, hg⟩ := eG.surjective x
      subst hg
      rw [InternalGSet.mem_carrier]
      dsimp only [A_int, standardTilingStructure]
      change (∃ (g' : Γ) (A' : Set Γ),
        StandardTilingModel.grp g = .grp g' ∧
        StandardTilingModel.gset (A j) = .gset A' ∧ g' ∈ A') ↔ eG g ∈ eG '' A j
      rw [eG.injective.mem_set_image]
      constructor
      · rintro ⟨g', A', hg', hA', hmem⟩; cases hg'; cases hA'; exact hmem
      · intro hg; exact ⟨g, A j, rfl, rfl, hg⟩
    refine ⟨A_int, ?_⟩
    have h := (mem_tile_image_addEquiv_iff eG
      (F := fun j ↦ (F j : Set Γ)) (E := Set.univ) (A := A)).mpr hA
    simpa only [hF_im, hA_carr, Set.image_univ_of_surjective eG.surjective] using h

end StandardModel

end Papers.arxiv_2211_07140
