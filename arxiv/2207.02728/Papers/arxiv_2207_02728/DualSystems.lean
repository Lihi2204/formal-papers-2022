module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chelsea Edmonds and Lawrence C. Paulson, "Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics", arXiv:2207.02728 (v1, ITP 2022, DOI 10.4230/LIPIcs.ITP.2022.11),
https://arxiv.org/abs/2207.02728. Original paper copyright (c) 2022 Chelsea Edmonds and
Lawrence C. Paulson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_02728.IncidenceMatrices

/-!
# Dual Incidence Systems (`arXiv:2207.02728v1`, Section 3.6)

Properties, incidence matrices, replication numbers, pairwise indices, and design duality for the
dual ordered incidence system `(dualPoints Bs, dualBlocks Vs Bs)` from Section 3.6 of Edmonds and
Paulson (2022).
-/

public section

namespace Papers.arxiv_2207_02728

open Matrix
open scoped Matrix

/-! ### Dual incidence systems (Section 3.6) -/

section DualSystems

variable {α : Type*}

@[simp, grind =] lemma dualPoints_length (Bs : List (Finset α)) :
    (dualPoints Bs).length = Bs.length := by simp [dualPoints_def]

@[simp] lemma mem_dualPoints (Bs : List (Finset α)) (j : Fin Bs.length) : j ∈ dualPoints Bs := by
  rw [dualPoints_def]; exact List.mem_finRange j

@[simp, grind =] lemma dualBlocks_length (Vs : List α) (Bs : List (Finset α)) :
    (dualBlocks Vs Bs).length = Vs.length := by rw [dualBlocks_def, List.length_map]

@[simp, grind =] lemma mem_dualBlocks_getElem {Vs : List α} {Bs : List (Finset α)}
    {i : ℕ} (hi : i < Vs.length) (j : Fin Bs.length) :
    j ∈ (dualBlocks Vs Bs)[i]'(by simp [hi]) ↔ Vs[i] ∈ Bs[j] := by
  classical simp [dualBlocks_def]

/-- The dual system `(dualPoints Bs, dualBlocks Vs Bs)` is always an ordered incidence system
(`dual_design.tex`). -/
instance isOrderedIncidence_dual (Vs : List α) (Bs : List (Finset α)) :
    IsOrderedIncidence (dualPoints Bs) (dualBlocks Vs Bs) where
  nodup_points := by rw [dualPoints_def]; exact List.nodup_finRange Bs.length
  subset_points _ _ j _ := by rw [dualPoints_def]; exact List.mem_finRange j

/-- The incidence matrix of the dual system equals `(incMatOf R Vs Bs)ᵀ`
(`dual_design_inc_mat.tex`). -/
theorem dual_incidence_mat_eq_trans (R : Type*) [Zero R] [One R]
    (Vs : List α) (Bs : List (Finset α)) :
    (incMatOf R (dualPoints Bs) (dualBlocks Vs Bs)).submatrix
        (Fin.cast (dualPoints_length Bs).symm) (Fin.cast (dualBlocks_length Vs Bs).symm) =
      (incMatOf R Vs Bs)ᵀ := by
  ext j i; rw [Matrix.submatrix_apply, Matrix.transpose_apply]
  have h1 : (dualPoints Bs)[(j.cast (dualPoints_length Bs).symm : Fin _)] = j := by
    simp only [dualPoints_def, Fin.getElem_fin, List.getElem_finRange]; exact Fin.ext rfl
  have h2 : (dualBlocks Vs Bs)[(i.cast (dualBlocks_length Vs Bs).symm : Fin _)] =
      by classical exact Finset.univ.filter fun k : Fin Bs.length ↦ Vs[i] ∈ Bs[k] := by
    classical
    simp only [dualBlocks_def, Fin.getElem_fin, List.getElem_map]; rfl
  have hmem : (dualPoints Bs)[(j.cast (dualPoints_length Bs).symm : Fin _)] ∈
      (dualBlocks Vs Bs)[(i.cast (dualBlocks_length Vs Bs).symm : Fin _)] ↔ Vs[i] ∈ Bs[j] := by
    rw [h1, h2]; simp
  by_cases h : Vs[i] ∈ Bs[j]
  · rw [incMatOf_apply_of_mem (hmem.mpr h), incMatOf_apply_of_mem h]
  · rw [incMatOf_apply_of_notMem (mt hmem.mp h), incMatOf_apply_of_notMem h]

/-- Cardinality of the `i`-th dual block equals the replication number of `Vs[i]`. -/
theorem dualBlocks_card_eq_repNumber (Vs : List α) (Bs : List (Finset α)) (i : Fin Vs.length) :
    ((dualBlocks Vs Bs)[i.1]'(by simp [i.isLt])).card = repNumber Bs Vs[i] := by
  classical rw [repNumber_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by
    simp [dualBlocks_def])

private lemma card_filter_dualBlocks_reindex (Vs : List α) (Bs : List (Finset α))
    (p : Fin Vs.length → Prop) (q : Fin (dualBlocks Vs Bs).length → Prop)
    (hpq : ∀ i : Fin Vs.length, p i ↔ q (i.cast (dualBlocks_length Vs Bs).symm)) :
    (by classical exact (Finset.univ.filter q).card) =
      (by classical exact (Finset.univ.filter p).card) := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ⟨fun i ↦ ⟨i.1.cast (dualBlocks_length Vs Bs), (hpq (i.1.cast (dualBlocks_length Vs Bs))).mpr
        (by simpa using i.2)⟩,
      fun i ↦ ⟨i.1.cast (dualBlocks_length Vs Bs).symm, (hpq i.1).mp i.2⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Subtype.ext (Fin.ext rfl)⟩

/-- Replication number of block index `j` in `dualBlocks Vs Bs` equals `Bs[j].card`. -/
theorem repNumber_dualBlocks_eq_card {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] (j : Fin Bs.length) :
    repNumber (dualBlocks Vs Bs) j = Bs[j].card := by
  have hmem : Bs[j] ∈ Bs := List.getElem_mem j.isLt
  rw [repNumber_def]
  refine Eq.trans ?_ (card_filter_mem_eq_card ‹IsOrderedIncidence Vs Bs›.nodup_points
    fun x hx ↦ IsOrderedIncidence.mem_points_of_mem hmem hx)
  convert card_filter_dualBlocks_reindex Vs Bs (fun i ↦ Vs[i] ∈ Bs[j])
    (fun i ↦ j ∈ (dualBlocks Vs Bs)[i]) (fun i ↦ by simp [Fin.val_cast])

/-- Pairwise index of block indices `j₁, j₂` in the dual system equals `interSize Bs[j₁] Bs[j₂]`. -/
theorem pairIndex_dualBlocks_eq_inter {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] (j₁ j₂ : Fin Bs.length) :
    pairIndex (dualBlocks Vs Bs) j₁ j₂ = interSize Bs[j₁] Bs[j₂] := by
  have hmem : Bs[j₁] ∈ Bs := List.getElem_mem j₁.isLt
  rw [pairIndex_def]
  refine Eq.trans ?_
    (card_filter_mem_inter_eq_interSize (Vs := Vs) (Bs := Bs) (B₂ := Bs[j₂]) hmem)
  convert card_filter_dualBlocks_reindex Vs Bs (fun i ↦ Vs[i] ∈ Bs[j₁] ∧ Vs[i] ∈ Bs[j₂])
    (fun i ↦ j₁ ∈ (dualBlocks Vs Bs)[i] ∧ j₂ ∈ (dualBlocks Vs Bs)[i])
    (fun i ↦ by simp [Fin.val_cast])

/-- Intersection size of dual blocks at indices `i₁, i₂` equals `pairIndex Bs Vs[i₁] Vs[i₂]`. -/
theorem dualBlocks_inter_eq_pairIndex (Vs : List α) (Bs : List (Finset α))
    (i₁ i₂ : Fin Vs.length) :
    interSize ((dualBlocks Vs Bs)[i₁.1]'(by simp [i₁.isLt]))
        ((dualBlocks Vs Bs)[i₂.1]'(by simp [i₂.isLt])) = pairIndex Bs Vs[i₁] Vs[i₂] := by
  classical rw [interSize_eq, pairIndex_def]
  exact congrArg Finset.card (Finset.ext fun j ↦ by simp [dualBlocks_def])

/-- If every point of `Vs` occurs in at least one block, the dual system is an ordered design. -/
theorem dual_isOrderedDesign_of_pos_rep (Vs : List α) (Bs : List (Finset α))
    (hpos : ∀ x ∈ Vs, 0 < repNumber Bs x) :
    IsOrderedDesign (dualPoints Bs) (dualBlocks Vs Bs) where
  nodup_points := by rw [dualPoints_def]; exact List.nodup_finRange Bs.length
  subset_points _ _ j _ := by rw [dualPoints_def]; exact List.mem_finRange j
  nonempty_blocks B hB := by
    classical
    rw [dualBlocks_def, List.mem_map] at hB
    obtain ⟨x, hx, rfl⟩ := hB
    have hcard : (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j]).card = repNumber Bs x := by
      rw [repNumber_def]
    exact Finset.card_pos.mp (hcard ▸ hpos x hx)

/-- The dual of a constant-intersection system (with positive replication numbers) is pairwise
balanced (`dual_intersect_balance.tex`). -/
theorem dual_isPairwiseBalanced_of_isConstIntersect {Vs : List α} {Bs : List (Finset α)} {m : ℕ}
    [IsOrderedIncidence Vs Bs] [IsConstIntersect Bs m]
    (hpos : ∀ x ∈ Vs, 0 < repNumber Bs x) :
    IsPairwiseBalanced (dualPoints Bs) (dualBlocks Vs Bs) m where
  toIsOrderedDesign := dual_isOrderedDesign_of_pos_rep Vs Bs hpos
  pairIndex_eq {j₁ j₂} _ _ hne := by
    rw [pairIndex_dualBlocks_eq_inter]; exact ‹IsConstIntersect Bs m›.inter_card_eq hne

/-- The dual of a pairwise balanced design has constant block-intersection number `lam`. -/
theorem dual_isConstIntersect_of_isPairwiseBalanced {Vs : List α} {Bs : List (Finset α)} {lam : ℕ}
    [IsPairwiseBalanced Vs Bs lam] : IsConstIntersect (dualBlocks Vs Bs) lam where
  inter_card_eq {i₁ i₂} hne := by
    have hinj := List.nodup_iff_injective_getElem.mp ‹IsPairwiseBalanced Vs Bs lam›.nodup_points
    let k₁ : Fin Vs.length := i₁.cast (dualBlocks_length Vs Bs)
    let k₂ : Fin Vs.length := i₂.cast (dualBlocks_length Vs Bs)
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (Fin.ext (by simpa [k₁, k₂] using congrArg Fin.val h))
    have hpair : pairIndex Bs Vs[k₁] Vs[k₂] = lam :=
      ‹IsPairwiseBalanced Vs Bs lam›.pairIndex_eq
        (List.getElem_mem k₁.isLt) (List.getElem_mem k₂.isLt) (hinj.ne hkne)
    simpa [k₁, k₂] using (dualBlocks_inter_eq_pairIndex Vs Bs k₁ k₂).trans hpair

/-- The dual of an incomplete pairwise balanced design with `0 < lam` has simple blocks. -/
theorem dual_isSimpleBlocks_of_incomplete_pbd {Vs : List α} {Bs : List (Finset α)} {lam : ℕ}
    [IsPairwiseBalanced Vs Bs lam] (hlam : 0 < lam) [IsIncompleteBlocks Vs Bs] :
    IsSimpleBlocks (dualBlocks Vs Bs) := by
  classical
  rw [isSimpleBlocks_iff, List.nodup_iff_injective_getElem]
  intro i₁ i₂ heq; by_contra hne
  let k₁ : Fin Vs.length := i₁.cast (dualBlocks_length Vs Bs)
  let k₂ : Fin Vs.length := i₂.cast (dualBlocks_length Vs Bs)
  have hkne : k₁ ≠ k₂ := fun h ↦ hne (Fin.ext (by simpa [k₁, k₂] using congrArg Fin.val h))
  have hxne : Vs[k₁] ≠ Vs[k₂] :=
    (List.nodup_iff_injective_getElem.mp ‹IsPairwiseBalanced Vs Bs lam›.nodup_points).ne hkne
  have hmem_iff : ∀ j : Fin Bs.length, Vs[k₁] ∈ Bs[j] ↔ Vs[k₂] ∈ Bs[j] := fun j ↦ by
    have h1 := mem_dualBlocks_getElem k₁.isLt j; have h2 := mem_dualBlocks_getElem k₂.isLt j
    have h12 : (dualBlocks Vs Bs)[k₁.1]'(by simp) = (dualBlocks Vs Bs)[k₂.1]'(by simp) := heq
    change Vs[k₁.1] ∈ Bs[j] ↔ Vs[k₂.1] ∈ Bs[j]; rw [← h1, ← h2, h12]
  have hpair₁₂ : pairIndex Bs Vs[k₁] Vs[k₂] = lam :=
    ‹IsPairwiseBalanced Vs Bs lam›.pairIndex_eq
      (List.getElem_mem k₁.isLt) (List.getElem_mem k₂.isLt) hxne
  have hrep₁ : repNumber Bs Vs[k₁] = lam := by
    rw [← hpair₁₂, repNumber_def, pairIndex_def]
    exact congrArg Finset.card (Finset.ext fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h, (hmem_iff j).mp h⟩, fun h ↦ h.1⟩)
  have hpos_pair : 0 < pairIndex Bs Vs[k₁] Vs[k₂] := hpair₁₂.symm ▸ hlam
  rw [pairIndex_def, Finset.card_pos] at hpos_pair
  obtain ⟨j₀, hj₀⟩ := hpos_pair
  have hj₀₁ : Vs[k₁] ∈ Bs[j₀] := (Finset.mem_filter.mp hj₀).2.1
  have hsub : Vs.toFinset ⊆ Bs[j₀] := by
    intro z hz; rw [List.mem_toFinset] at hz
    by_cases hzx : z = Vs[k₁]
    · exact hzx ▸ hj₀₁
    · have hpair₁z : pairIndex Bs Vs[k₁] z = lam :=
        ‹IsPairwiseBalanced Vs Bs lam›.pairIndex_eq (List.getElem_mem k₁.isLt) hz (Ne.symm hzx)
      have hfil_sub :
          (Finset.univ.filter fun j : Fin Bs.length ↦ Vs[k₁] ∈ Bs[j] ∧ z ∈ Bs[j]) ⊆
            Finset.univ.filter fun j : Fin Bs.length ↦ Vs[k₁] ∈ Bs[j] :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
      have hfil_eq :
          (Finset.univ.filter fun j : Fin Bs.length ↦ Vs[k₁] ∈ Bs[j] ∧ z ∈ Bs[j]) =
            Finset.univ.filter fun j : Fin Bs.length ↦ Vs[k₁] ∈ Bs[j] := by
        refine Finset.eq_of_subset_of_card_le hfil_sub ?_
        have hle : repNumber Bs Vs[k₁] ≤ pairIndex Bs Vs[k₁] z := by rw [hrep₁, hpair₁z]
        simpa [repNumber_def, pairIndex_def] using hle
      have hj₀_in : j₀ ∈ Finset.univ.filter fun j : Fin Bs.length ↦ Vs[k₁] ∈ Bs[j] :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀₁⟩
      rw [← hfil_eq, Finset.mem_filter] at hj₀_in; exact hj₀_in.2.2
  have hcard_le : Vs.length ≤ Bs[j₀].card := by
    rw [← List.toFinset_card_of_nodup ‹IsPairwiseBalanced Vs Bs lam›.nodup_points]
    exact Finset.card_le_card hsub
  have hcard_lt : Bs[j₀].card < Vs.length :=
    ‹IsIncompleteBlocks Vs Bs›.card_lt_length Bs[j₀] (List.getElem_mem j₀.isLt)
  omega

end DualSystems

end Papers.arxiv_2207_02728

end
