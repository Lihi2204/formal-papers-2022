module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.BlobGraph
public import Papers.arxiv_2209_12869.ThreePartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Blob-Graph Reduction Equivalence (`prop:hard-2D`)

This module proves the soundness and completeness of the planar 2D blob-graph reduction from
`3-PARTITION` to `PROBLEM GGD` (**Proposition 6 (`prop:hard-2D`)**, `main.tex:941-1165`) of
Sushovan Majhi and Carola Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`).

## Main results

- `blobReduction_iff`: unified soundness and completeness of the planar blob reduction under any
  valid parameter tuple `(C_V, C_E, δ, L, x, τ)`.
- `prop_hard_2D_reduction_real`: exact real-parameter reduction for arbitrary `C_V, C_E, τ > 0`
  (`main.tex:1017`).
-/

public section

namespace Papers.arxiv_2209_12869

/-! ### Master planar reduction theorem (`prop:hard-2D`, `main.tex:949-1165`) -/

private theorem blobReduction_mp {I : ThreePartitionInstance} (hI : I.IsValid)
    {C_V C_E δ L x τ : ℝ} (hCV : 0 < C_V)
    (hδ : 0 < δ) (hL : 0 < L) (hτ : 0 < τ)
    (hwidth : ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) * δ ≤ x)
    (hyes : 2 * C_E * (I.N : ℝ) * L + 2 * C_V * ((I.N * I.B : ℕ) : ℝ) * x ≤ τ)
    (hpart : I.HasPartition) :
    ProblemGGD C_V C_E
      (blobCollectionGraph I.items 0 δ L hδ hL)
      (blobCollectionGraph (List.replicate I.N I.B)
        (((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ) δ L hδ hL) τ := by
    classical
    set G := blobCollectionGraph I.items 0 δ L hδ hL
    set sizesH := List.replicate I.N I.B
    set xH : ℝ := ((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ
    set H := blobCollectionGraph sizesH xH δ L hδ hL
    have hN1 : 1 < I.N := hI.1
    have hlenG : I.items.length = 3 * I.N := hI.2.1
    have hrange : ∀ a ∈ I.items, I.B < 4 * a ∧ 2 * a < I.B := hI.2.2.1
    have hsumG : I.items.sum = I.N * I.B := hI.2.2.2
    have hposG : ∀ a ∈ I.items, 0 < a := fun a ha ↦ hI.pos_of_mem ha
    have hBpos : 0 < I.B := hI.B_pos
    have hBge3 : 3 ≤ I.B := by
      have hne : I.items ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases List.exists_mem_of_ne_nil _ hne with ⟨a, ha⟩
      have ha_pos := hposG a ha
      have := hrange a ha
      omega
    have hposH : ∀ b ∈ sizesH, 0 < b := fun b hb ↦ by
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩; exact hBpos
    have hlenH : sizesH.length = I.N := List.length_replicate
    have hsumH : sizesH.sum = I.N * I.B := by simp [sizesH]
    rw [I.hasPartition_iff_assign] at hpart
    rw [problemGGD_iff_ggd_le]
    refine ⟨hτ.le, ?_⟩
    -- Forward direction (Completeness, `main.tex:1104-1129`).
    rcases hpart with ⟨f, hf⟩
    -- For each `j : Fin I.N`, list the 3 blobs `r ∈ fiber j` in increasing order; compute each
    -- blob `r`'s prefix offset `subOff r` inside blob `H_{f r}`!
    let fiber (j : Fin I.N) : List (Fin I.items.length) :=
      (List.finRange I.items.length).filter fun r ↦ f r == j
    have hfib_nd : ∀ j, (fiber j).Nodup := fun j ↦ (List.nodup_finRange _).filter _
    have hfib_mem : ∀ j r, r ∈ fiber j ↔ f r = j := fun j r ↦ by
      simp [fiber, List.mem_finRange]
    have hfib_sum : ∀ j, ((fiber j).map fun r ↦ I.items[r]).sum = I.B := fun j ↦ by
      rw [← List.sum_toFinset _ (hfib_nd j)]
      have hset : (fiber j).toFinset = Finset.univ.filter (fun r ↦ f r = j) := by
        ext r; simp [hfib_mem]
      rw [hset]
      exact (hf j).2
    let subOff (r : Fin I.items.length) : ℕ :=
      (((fiber (f r)).take ((fiber (f r)).idxOf r)).map fun r' ↦ I.items[r']).sum
    have hsubOff_lt : ∀ (r : Fin I.items.length) (t : ℕ), t < I.items[r] →
        subOff r + t < I.B := by
      intro r t ht
      have hr_mem : r ∈ fiber (f r) := (hfib_mem (f r) r).mpr rfl
      have hidx : (fiber (f r)).idxOf r < (fiber (f r)).length :=
        List.idxOf_lt_length_iff.mpr hr_mem
      have hsum_split :
          (((fiber (f r)).take ((fiber (f r)).idxOf r + 1)).map fun r' ↦ I.items[r']).sum ≤
          ((fiber (f r)).map fun r' ↦ I.items[r']).sum := by
        have hdrop := List.take_append_drop ((fiber (f r)).idxOf r + 1) (fiber (f r))
        have := congrArg (fun l : List (Fin I.items.length) ↦ (l.map fun r' ↦ I.items[r']).sum)
          hdrop
        simp only [List.map_append, List.sum_append] at this
        omega
      have htake1 :
          (((fiber (f r)).take ((fiber (f r)).idxOf r + 1)).map fun r' ↦ I.items[r']).sum =
          subOff r + I.items[r] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
        simp [subOff]
      rw [hfib_sum (f r)] at hsum_split
      omega
    -- Define the vertex bijection `(r, t, isUpper) ↦ (f r, subOff r + t, isUpper)`!
    let mapIdx : ℕ × ℕ → ℕ × ℕ := fun p ↦
      if hr : p.1 < I.items.length then ((f ⟨p.1, hr⟩).1, subOff ⟨p.1, hr⟩ + p.2) else (0, 0)
    have hmapIdx_mem : ∀ p ∈ blobIndices I.items, mapIdx p ∈ blobIndices sizesH := by
      intro p hp
      rcases mem_blobIndices_iff.mp hp with ⟨hr, ht⟩
      rw [mem_blobIndices_iff]
      simp only [mapIdx, hr, ↓reduceDIte]
      refine ⟨by rw [hlenH]; exact (f ⟨p.1, hr⟩).2, ?_⟩
      have hget : sizesH[(f ⟨p.1, hr⟩).1]'(by rw [hlenH]; exact (f ⟨p.1, hr⟩).2) = I.B := by
        simp [sizesH]
      rw [hget]
      exact hsubOff_lt ⟨p.1, hr⟩ p.2 ht
    have hmapIdx_inj : Set.InjOn mapIdx (blobIndices I.items) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      rcases mem_blobIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
      rcases mem_blobIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
      simp only [mapIdx, hr₁, hr₂, ↓reduceDIte, Prod.mk.injEq] at hEq
      have hfj : f ⟨p₁.1, hr₁⟩ = f ⟨p₂.1, hr₂⟩ := Fin.ext hEq.1
      set j := f ⟨p₁.1, hr₁⟩
      have hidx_eq : (fiber j).idxOf ⟨p₁.1, hr₁⟩ = (fiber j).idxOf ⟨p₂.1, hr₂⟩ := by
        by_contra hne
        have hlt_case : ∀ (a b : Fin I.items.length), f a = j → f b = j →
            (fiber j).idxOf a < (fiber j).idxOf b → subOff a + I.items[a] ≤ subOff b := by
          intro a b ha hb hlt
          have ha_mem : a ∈ fiber j := (hfib_mem j a).mpr ha
          have ha_lt : (fiber j).idxOf a < (fiber j).length := List.idxOf_lt_length_iff.mpr ha_mem
          have htake_le : ∀ m₁ d : ℕ,
              (((fiber j).take m₁).map fun r' ↦ I.items[r']).sum ≤
              (((fiber j).take (m₁ + d)).map fun r' ↦ I.items[r']).sum := by
            intro m₁ d
            induction d with
            | zero => simp
            | succ d ih =>
              refine ih.trans ?_
              rw [← Nat.add_assoc, List.take_add_one]
              cases hget : (fiber j)[m₁ + d]? with
              | none => simp
              | some v => simp
          have htake1 :
              (((fiber j).take ((fiber j).idxOf a + 1)).map fun r' ↦ I.items[r']).sum =
              (((fiber j).take ((fiber j).idxOf a)).map fun r' ↦ I.items[r']).sum + I.items[a] := by
            rw [List.take_add_one, List.getElem?_eq_getElem ha_lt, List.getElem_idxOf ha_lt]
            simp
          have hstep := htake_le ((fiber j).idxOf a + 1)
            ((fiber j).idxOf b - ((fiber j).idxOf a + 1))
          rw [Nat.add_sub_cancel' (by omega), htake1] at hstep
          simpa [subOff, ha, hb] using hstep
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hlt_case ⟨p₁.1, hr₁⟩ ⟨p₂.1, hr₂⟩ rfl hfj.symm hlt
          have heq1 : I.items[(⟨p₁.1, hr₁⟩ : Fin I.items.length)] = I.items[p₁.1] := rfl
          omega
        · have h2 := hlt_case ⟨p₂.1, hr₂⟩ ⟨p₁.1, hr₁⟩ hfj.symm rfl hgt
          have heq2 : I.items[(⟨p₂.1, hr₂⟩ : Fin I.items.length)] = I.items[p₂.1] := rfl
          omega
      have h1 : (fiber j).idxOf ⟨p₁.1, hr₁⟩ < (fiber j).length :=
        List.idxOf_lt_length_iff.mpr ((hfib_mem j _).mpr rfl)
      have h2 : (fiber j).idxOf ⟨p₂.1, hr₂⟩ < (fiber j).length :=
        List.idxOf_lt_length_iff.mpr ((hfib_mem j _).mpr hfj.symm)
      have hr_eq : (⟨p₁.1, hr₁⟩ : Fin I.items.length) = ⟨p₂.1, hr₂⟩ := by
        rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
        congr 1
      have hp1_eq : p₁.1 = p₂.1 := congrArg Fin.val hr_eq
      have hsub_eq : subOff ⟨p₁.1, hr₁⟩ = subOff ⟨p₂.1, hr₂⟩ := by rw [hr_eq]
      exact Prod.ext hp1_eq (by omega)
    -- `mapIdx` is a bijection `blobIndices I.items → blobIndices sizesH`!
    have hmapIdx_surj : (blobIndices I.items).image mapIdx = blobIndices sizesH := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hmapIdx_mem p hp
      · rw [Finset.card_image_of_injOn hmapIdx_inj, card_blobIndices, card_blobIndices,
          hsumG, hsumH]
    -- Lift `mapIdx` to a vertex bijection `G.vertices ≃ H.vertices`, yielding `π : InexactMatching
    -- G H`.
    have hV_G_dec : ∀ v ∈ G.vertices,
        (∃ p ∈ blobIndices I.items, v = blobU 0 δ L I.items p.1 p.2) ∨
        (∃ p ∈ blobIndices I.items, v = blobL 0 δ I.items p.1 p.2) := fun v hv ↦ by
      rcases mem_vertices_blobCollectionGraph.mp hv with
        ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
      · exact Or.inl ⟨(r, t), mem_blobIndices_iff.mpr ⟨hr, ht⟩, rfl⟩
      · exact Or.inr ⟨(r, t), mem_blobIndices_iff.mpr ⟨hr, ht⟩, rfl⟩
    let fwdPt (v : Point 2) : Point 2 :=
      if hu : ∃ p ∈ blobIndices I.items, v = blobU 0 δ L I.items p.1 p.2 then
        let q := mapIdx hu.choose
        blobU xH δ L sizesH q.1 q.2
      else if hl : ∃ p ∈ blobIndices I.items, v = blobL 0 δ I.items p.1 p.2 then
        let q := mapIdx hl.choose
        blobL xH δ sizesH q.1 q.2
      else v
    have hfwdU : ∀ (r : ℕ) (hr : r < I.items.length) (t : ℕ) (ht : t < I.items[r]),
        fwdPt (blobU 0 δ L I.items r t) =
          blobU xH δ L sizesH (f ⟨r, hr⟩).1 (subOff ⟨r, hr⟩ + t) := by
      intro r hr t ht
      have hex : ∃ p ∈ blobIndices I.items, blobU 0 δ L I.items r t = blobU 0 δ L I.items p.1 p.2 :=
        ⟨(r, t), mem_blobIndices_iff.mpr ⟨hr, ht⟩, rfl⟩
      simp only [fwdPt, hex, ↓reduceDIte]
      rcases mem_blobIndices_iff.mp hex.choose_spec.1 with ⟨hr', ht'⟩
      have heq := blobU_inj hδ hr ht hr' ht' hex.choose_spec.2
      have hch : hex.choose = (r, t) := Prod.ext heq.1.symm heq.2.symm
      rw [hch]
      simp [mapIdx, hr]
    have hfwdL : ∀ (r : ℕ) (hr : r < I.items.length) (t : ℕ) (ht : t < I.items[r]),
        fwdPt (blobL 0 δ I.items r t) =
          blobL xH δ sizesH (f ⟨r, hr⟩).1 (subOff ⟨r, hr⟩ + t) := by
      intro r hr t ht
      have hnotU : ¬∃ p ∈ blobIndices I.items,
          blobL 0 δ I.items r t = blobU 0 δ L I.items p.1 p.2 := by
        rintro ⟨p, _, hEq⟩; exact blobU_ne_blobL hL.ne' I.items p.1 p.2 r t hEq.symm
      have hex : ∃ p ∈ blobIndices I.items, blobL 0 δ I.items r t = blobL 0 δ I.items p.1 p.2 :=
        ⟨(r, t), mem_blobIndices_iff.mpr ⟨hr, ht⟩, rfl⟩
      simp only [fwdPt, hnotU, hex, ↓reduceDIte]
      rcases mem_blobIndices_iff.mp hex.choose_spec.1 with ⟨hr', ht'⟩
      have heq := blobL_inj hδ hr ht hr' ht' hex.choose_spec.2
      have hch : hex.choose = (r, t) := Prod.ext heq.1.symm heq.2.symm
      rw [hch]
      simp [mapIdx, hr]
    have hfwd_mem : ∀ v ∈ G.vertices, fwdPt v ∈ H.vertices := by
      intro v hv
      rcases mem_vertices_blobCollectionGraph.mp hv with
        ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
      · rw [hfwdU r hr t ht, mem_vertices_blobCollectionGraph]
        left; refine ⟨(f ⟨r, hr⟩).1, by rw [hlenH]; exact (f ⟨r, hr⟩).2, subOff ⟨r, hr⟩ + t, ?_,
          rfl⟩
        have hget : sizesH[(f ⟨r, hr⟩).1]'(by rw [hlenH]; exact (f ⟨r, hr⟩).2) = I.B := by
          simp [sizesH]
        rw [hget]; exact hsubOff_lt ⟨r, hr⟩ t ht
      · rw [hfwdL r hr t ht, mem_vertices_blobCollectionGraph]
        right; refine ⟨(f ⟨r, hr⟩).1, by rw [hlenH]; exact (f ⟨r, hr⟩).2, subOff ⟨r, hr⟩ + t, ?_,
          rfl⟩
        have hget : sizesH[(f ⟨r, hr⟩).1]'(by rw [hlenH]; exact (f ⟨r, hr⟩).2) = I.B := by
          simp [sizesH]
        rw [hget]; exact hsubOff_lt ⟨r, hr⟩ t ht
    have hfwd_inj : Set.InjOn fwdPt G.vertices := by
      intro v₁ hv₁ v₂ hv₂ hEq
      rcases mem_vertices_blobCollectionGraph.mp hv₁ with
        ⟨r₁, hr₁, t₁, ht₁, rfl⟩ | ⟨r₁, hr₁, t₁, ht₁, rfl⟩ <;>
        rcases mem_vertices_blobCollectionGraph.mp hv₂ with
        ⟨r₂, hr₂, t₂, ht₂, rfl⟩ | ⟨r₂, hr₂, t₂, ht₂, rfl⟩
      · rw [hfwdU r₁ hr₁ t₁ ht₁, hfwdU r₂ hr₂ t₂ ht₂] at hEq
        have hget1 : sizesH[(f ⟨r₁, hr₁⟩).1]'(by rw [hlenH]; exact (f ⟨r₁, hr₁⟩).2) = I.B := by
          simp [sizesH]
        have hget2 : sizesH[(f ⟨r₂, hr₂⟩).1]'(by rw [hlenH]; exact (f ⟨r₂, hr₂⟩).2) = I.B := by
          simp [sizesH]
        have h := blobU_inj hδ (by rw [hlenH]; exact (f ⟨r₁, hr₁⟩).2)
          (hget1.symm ▸ hsubOff_lt ⟨r₁, hr₁⟩ t₁ ht₁) (by rw [hlenH]; exact (f ⟨r₂, hr₂⟩).2)
          (hget2.symm ▸ hsubOff_lt ⟨r₂, hr₂⟩ t₂ ht₂) hEq
        have hmp : mapIdx (r₁, t₁) = mapIdx (r₂, t₂) := by
          simp only [mapIdx, hr₁, hr₂, ↓reduceDIte, Prod.mk.injEq]; exact h
        have hp := hmapIdx_inj (mem_blobIndices_iff.mpr ⟨hr₁, ht₁⟩)
          (mem_blobIndices_iff.mpr ⟨hr₂, ht₂⟩) hmp
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
      · rw [hfwdU r₁ hr₁ t₁ ht₁, hfwdL r₂ hr₂ t₂ ht₂] at hEq
        exact absurd hEq (blobU_ne_blobL hL.ne' sizesH _ _ _ _)
      · rw [hfwdL r₁ hr₁ t₁ ht₁, hfwdU r₂ hr₂ t₂ ht₂] at hEq
        exact absurd hEq.symm (blobU_ne_blobL hL.ne' sizesH _ _ _ _)
      · rw [hfwdL r₁ hr₁ t₁ ht₁, hfwdL r₂ hr₂ t₂ ht₂] at hEq
        have hget1 : sizesH[(f ⟨r₁, hr₁⟩).1]'(by rw [hlenH]; exact (f ⟨r₁, hr₁⟩).2) = I.B := by
          simp [sizesH]
        have hget2 : sizesH[(f ⟨r₂, hr₂⟩).1]'(by rw [hlenH]; exact (f ⟨r₂, hr₂⟩).2) = I.B := by
          simp [sizesH]
        have h := blobL_inj hδ (by rw [hlenH]; exact (f ⟨r₁, hr₁⟩).2)
          (hget1.symm ▸ hsubOff_lt ⟨r₁, hr₁⟩ t₁ ht₁) (by rw [hlenH]; exact (f ⟨r₂, hr₂⟩).2)
          (hget2.symm ▸ hsubOff_lt ⟨r₂, hr₂⟩ t₂ ht₂) hEq
        have hmp : mapIdx (r₁, t₁) = mapIdx (r₂, t₂) := by
          simp only [mapIdx, hr₁, hr₂, ↓reduceDIte, Prod.mk.injEq]; exact h
        have hp := hmapIdx_inj (mem_blobIndices_iff.mpr ⟨hr₁, ht₁⟩)
          (mem_blobIndices_iff.mpr ⟨hr₂, ht₂⟩) hmp
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
    -- Build the `InexactMatching G H` from `fwdPt`.
    let π : InexactMatching G H :=
      { toFun := fun u ↦ some ⟨fwdPt u.1, hfwd_mem u.1 u.2⟩
        invFun := fun v ↦
          if h : ∃ u ∈ G.vertices, fwdPt u = v.1 then some ⟨h.choose, h.choose_spec.1⟩ else none
        map_iff := fun u v ↦ by
          constructor
          · intro h
            have heq : fwdPt u.1 = v.1 := congrArg Subtype.val (Option.some.inj h)
            have hex : ∃ u' ∈ G.vertices, fwdPt u' = v.1 := ⟨u.1, u.2, heq⟩
            simp only [hex, ↓reduceDIte, Option.some.injEq]
            exact Subtype.ext (hfwd_inj hex.choose_spec.1 u.2 (hex.choose_spec.2.trans heq.symm))
          · intro h
            split_ifs at h with hex
            have hu_eq : hex.choose = u.1 := congrArg Subtype.val (Option.some.inj h)
            exact congrArg some (Subtype.ext
              (show fwdPt u.1 = v.1 by rw [← hu_eq]; exact hex.choose_spec.2)) }
    have hπ_mapPt : ∀ u ∈ G.vertices, π.mapPt u = some (fwdPt u) := fun u hu ↦ by
      rw [InexactMatching.mapPt_eq_some_iff]
      exact ⟨hu, hfwd_mem u hu, rfl⟩
    -- Every edge of `G` maps to an edge of `H` of the EXACT same length!
    have hπ_edges : ∀ e ∈ G.edges, ∃ f' ∈ H.edges, π.mapEdge e = some f' ∧
      edgeLen e = edgeLen f' := by
      intro e he
      rcases mem_edges_blobCollectionGraph.mp he with
        ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
      · let j := (f ⟨r, hr⟩).1
        have hj : j < sizesH.length := by rw [hlenH]; exact (f ⟨r, hr⟩).2
        have hget : sizesH[j]'hj = I.B := by simp [sizesH]
        have ht' : subOff ⟨r, hr⟩ + t < sizesH[j]'hj := hget.symm ▸ hsubOff_lt ⟨r, hr⟩ t ht
        refine ⟨blobSlantedEdge xH δ L sizesH j (subOff ⟨r, hr⟩ + t),
          mem_edges_blobCollectionGraph.mpr (Or.inl ⟨j, hj, subOff ⟨r, hr⟩ + t, ht', rfl⟩), ?_, ?_⟩
        · rw [InexactMatching.mapEdge_blobSlantedEdge_eq_some_iff]
          refine ⟨blobU xH δ L sizesH j (subOff ⟨r, hr⟩ + t),
            blobL xH δ sizesH j (subOff ⟨r, hr⟩ + t), ?_, ?_,
            mem_edges_blobCollectionGraph.mpr (Or.inl ⟨j, hj, subOff ⟨r, hr⟩ + t, ht', rfl⟩), rfl⟩
          · rw [hπ_mapPt _ (mem_vertices_blobCollectionGraph.mpr (Or.inl ⟨r, hr, t, ht, rfl⟩)),
            hfwdU r hr t ht]
          · rw [hπ_mapPt _ (mem_vertices_blobCollectionGraph.mpr (Or.inr ⟨r, hr, t, ht, rfl⟩)),
              hfwdL r hr t ht]
        · rw [edgeLen_blobSlantedEdge, edgeLen_blobSlantedEdge]
      · let j := (f ⟨r, hr⟩).1
        have hj : j < sizesH.length := by rw [hlenH]; exact (f ⟨r, hr⟩).2
        have hget : sizesH[j]'hj = I.B := by simp [sizesH]
        have ht' : subOff ⟨r, hr⟩ + t + 1 < sizesH[j]'hj := by
          rw [hget]; have := hsubOff_lt ⟨r, hr⟩ (t + 1) ht; omega
        refine ⟨blobVerticalEdge xH δ L sizesH j (subOff ⟨r, hr⟩ + t),
          mem_edges_blobCollectionGraph.mpr (Or.inr ⟨j, hj, subOff ⟨r, hr⟩ + t, ht', rfl⟩), ?_, ?_⟩
        · rw [InexactMatching.mapEdge_blobVerticalEdge_eq_some_iff]
          refine ⟨blobU xH δ L sizesH j (subOff ⟨r, hr⟩ + t + 1),
            blobL xH δ sizesH j (subOff ⟨r, hr⟩ + t), ?_, ?_,
            mem_edges_blobCollectionGraph.mpr (Or.inr ⟨j, hj, subOff ⟨r, hr⟩ + t, ht', rfl⟩), rfl⟩
          · rw [hπ_mapPt _ (mem_vertices_blobCollectionGraph.mpr (Or.inl ⟨r, hr, t +
            1, ht, rfl⟩)), hfwdU r hr (t + 1) ht, Nat.add_assoc]
          · rw [hπ_mapPt _ (mem_vertices_blobCollectionGraph.mpr (Or.inr ⟨r, hr, t, by omega,
            rfl⟩)),
              hfwdL r hr t (by omega)]
        · rw [edgeLen_blobVerticalEdge _ _ hL.le, edgeLen_blobVerticalEdge _ _ hL.le]
    -- Bound `π.cost C_V C_E ≤ 2 C_V N B x + 2 C_E N L ≤ τ`!
    refine (ggd_le_cost C_V C_E π).trans ?_
    rw [InexactMatching.cost_eq_sums]
    -- 1. Every matched vertex moves horizontally by at most `x`!
    have hV_cost : (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) ≤
        2 * C_V * ((I.N * I.B : ℕ) : ℝ) * x := by
      have hdist_le : ∀ u ∈ G.vertices, dist u (fwdPt u) ≤ x := by
        intro u hu
        have hxu := vertex_x_bounds_blobCollectionGraph hu
        have hxv := vertex_x_bounds_blobCollectionGraph (hfwd_mem u hu)
        have hy_eq : u 1 = (fwdPt u) 1 := by
          rcases mem_vertices_blobCollectionGraph.mp hu with
            ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
          · rw [hfwdU r hr t ht, blobU_apply_one, blobU_apply_one]
          · rw [hfwdL r hr t ht, blobL_apply_one, blobL_apply_one]
        have hdist_x : dist u (fwdPt u) = |u 0 - (fwdPt u) 0| := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, hy_eq,
            sub_self, abs_zero, zero_pow (by norm_num), add_zero, sq_abs, Real.sqrt_sq_eq_abs]
        rw [hdist_x]
        have hmax_H : xH + ((sizesH.sum + sizesH.length - 1 : ℕ) : ℝ) * δ ≤ x := by
          have hsum_cast : ((I.N * I.B + 3 * I.N : ℕ) : ℝ) +
              ((sizesH.sum + sizesH.length - 1 : ℕ) : ℝ) ≤
              ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) := by
            rw [hsumH, hlenH]
            have h2NB : 2 * I.N * I.B = I.N * I.B + I.N * I.B := by ring
            have : (I.N * I.B + 3 * I.N) + (I.N * I.B + I.N - 1) ≤ 2 * I.N * I.B + 4 * I.N := by
              omega
            exact_mod_cast this
          dsimp only [xH]
          nlinarith
        have h0_H : 0 ≤ (fwdPt u) 0 := by
          have : 0 ≤ xH := by positivity
          linarith [hxv.1]
        have hmax_G : u 0 ≤ x := by
          have hsum_cast : ((I.items.sum + I.items.length - 1 : ℕ) : ℝ) ≤
              ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) := by
            rw [hsumG, hlenG]
            have h2NB : 2 * I.N * I.B = I.N * I.B + I.N * I.B := by ring
            have : I.N * I.B + 3 * I.N - 1 ≤ 2 * I.N * I.B + 4 * I.N := by omega
            exact_mod_cast this
          nlinarith [hxu.2]
        rw [abs_le]
        constructor <;> linarith [hxu.1, hxv.2]
      calc (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u))
          ≤ ∑ _u ∈ G.vertices, C_V * x := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rw [hπ_mapPt u hu, optDist_some_some]
            exact mul_le_mul_of_nonneg_left (hdist_le u hu) hCV.le
        _ = (G.vertices.card : ℝ) * (C_V * x) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * C_V * ((I.N * I.B : ℕ) : ℝ) * x := by
            rw [card_vertices_blobCollectionGraph, hsumG]; push_cast; ring
    -- 2. G-edge term is 0 (all G-edges matched with identical length!).
    have hG_cost :
        (∑ e ∈ G.edges, match π.mapEdge e with
          | some f' => C_E * |edgeLen e - edgeLen f'|
          | none => C_E * edgeLen e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rcases hπ_edges e he with ⟨f', _, hmap, hlen⟩
      rw [hmap]
      dsimp only
      rw [hlen, sub_self, abs_zero, mul_zero]
    -- 3. Unmatched H-edges sum to exactly `C_E * (H.volume - G.volume) = 2 * C_E * N * L`!
    have hH_cost :
        (∑ f' ∈ H.edges, match π.invEdge f' with | some _ => 0 | none => C_E * edgeLen f') =
        2 * C_E * (I.N : ℝ) * L := by
      let fMap : Sym2 (Point 2) → Sym2 (Point 2) := fun e ↦ (π.mapEdge e).getD s(0, 0)
      have hsub : G.edges.image fMap ⊆ H.edges := by
        intro f' hf'
        rcases Finset.mem_image.mp hf' with ⟨e, he, rfl⟩
        rcases hπ_edges e he with ⟨f'', hf'', hmap, _⟩
        simpa [fMap, hmap] using hf''
      have hinj : Set.InjOn fMap G.edges := by
        intro e₁ he₁ e₂ he₂ heq
        rcases hπ_edges e₁ he₁ with ⟨f₁, _, hm₁, _⟩
        rcases hπ_edges e₂ he₂ with ⟨f₂, _, hm₂, _⟩
        have h1 : fMap e₁ = f₁ := by simp [fMap, hm₁]
        have h2 : fMap e₂ = f₂ := by simp [fMap, hm₂]
        rw [h1, h2] at heq
        exact π.mapEdge_injective he₁ he₂ hm₁ (heq ▸ hm₂)
      have hmatched_eq : H.edges.filter (fun f' ↦ (π.invEdge f').isSome) = G.edges.image fMap := by
        ext f'
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hf'H, hs⟩
          rcases Option.isSome_iff_exists.mp hs with ⟨e, he⟩
          have he' : π.symm.mapEdge f' = some e := by rwa [InexactMatching.mapEdge_symm]
          have heG := π.symm.mem_edges_of_mapEdge_eq_some he'
          have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hf'H).mpr he
          exact ⟨e, heG, by simp [fMap, hfwd]⟩
        · rintro ⟨e, heG, rfl⟩
          rcases hπ_edges e heG with ⟨f'', hf'', hmap, _⟩
          have hfMap : fMap e = f'' := by simp [fMap, hmap]
          rw [hfMap]
          exact ⟨hf'', by simp [(π.mapEdge_eq_some_iff_invEdge heG hf'').mp hmap]⟩
      have hmatched_vol : ∑ f' ∈ H.edges.filter (fun f' ↦ (π.invEdge f').isSome), edgeLen f' =
          G.volume := by
        rw [hmatched_eq, Finset.sum_image hinj, GeometricGraph.volume_eq_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rcases hπ_edges e he with ⟨f'', _, hmap, hlen⟩
        simp [fMap, hmap, hlen]
      have hH_split := Finset.sum_filter_add_sum_filter_not H.edges
        (fun f' ↦ (π.invEdge f').isSome) edgeLen
      have hH_sum :
          (∑ f' ∈ H.edges, match π.invEdge f' with | some _ => 0 | none => C_E * edgeLen f') =
          C_E * (∑ f' ∈ H.edges.filter (fun f' ↦ ¬(π.invEdge f').isSome = true), edgeLen f') := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun f' _ ↦ ?_
        rcases Option.eq_none_or_eq_some (π.invEdge f') with h | ⟨e, h⟩ <;> simp [h]
      rw [hH_sum]
      have hunm_vol :
          ∑ f' ∈ H.edges.filter (fun f' ↦ ¬(π.invEdge f').isSome = true), edgeLen f' =
          H.volume - G.volume := by
        rw [GeometricGraph.volume_eq_sum]
        linarith
      rw [hunm_vol, volume_blobCollectionGraph hposH, volume_blobCollectionGraph hposG,
        hsumH, hlenH, hsumG, hlenG]
      have hge1 : 3 * I.N ≤ I.N * I.B := by nlinarith
      have hge2 : I.N ≤ I.N * I.B := by nlinarith
      have hsub1 : ((I.N * I.B - I.N : ℕ) : ℝ) = ((I.N * I.B : ℕ) : ℝ) - (I.N : ℝ) :=
        Nat.cast_sub hge2
      have hsub2 : ((I.N * I.B - 3 * I.N : ℕ) : ℝ) = ((I.N * I.B : ℕ) : ℝ) - (3 * I.N : ℕ) :=
        Nat.cast_sub hge1
      rw [hsub1, hsub2]
      push_cast
      ring
    refine le_trans (add_le_add (add_le_add hV_cost
      (le_of_eq ((Finset.sum_congr rfl fun e _ ↦ by cases π.mapEdge e <;> rfl).trans hG_cost)))
      (le_of_eq ((Finset.sum_congr rfl fun f' _ ↦ by cases π.invEdge f' <;> rfl).trans hH_cost)))
      (by linarith)

private theorem blobReduction_mpr {I : ThreePartitionInstance} (hI : I.IsValid)
    {C_V C_E δ L τ : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    (hδ : 0 < δ) (hL : 0 < L)
    (hno : τ ≤ 2 * C_E * ((I.N : ℝ) + 1) * L)
    (hprob : ProblemGGD C_V C_E
      (blobCollectionGraph I.items 0 δ L hδ hL)
      (blobCollectionGraph (List.replicate I.N I.B)
        (((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ) δ L hδ hL) τ) :
    I.HasPartition := by
    classical
    set G := blobCollectionGraph I.items 0 δ L hδ hL
    set sizesH := List.replicate I.N I.B
    set xH : ℝ := ((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ
    set H := blobCollectionGraph sizesH xH δ L hδ hL
    have hN1 : 1 < I.N := hI.1
    have hlenG : I.items.length = 3 * I.N := hI.2.1
    have hrange : ∀ a ∈ I.items, I.B < 4 * a ∧ 2 * a < I.B := hI.2.2.1
    have hsumG : I.items.sum = I.N * I.B := hI.2.2.2
    have hposG : ∀ a ∈ I.items, 0 < a := fun a ha ↦ hI.pos_of_mem ha
    have hBpos : 0 < I.B := hI.B_pos
    have hBge3 : 3 ≤ I.B := by
      have hne : I.items ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases List.exists_mem_of_ne_nil _ hne with ⟨a, ha⟩
      have ha_pos := hposG a ha
      have := hrange a ha
      omega
    have hposH : ∀ b ∈ sizesH, 0 < b := fun b hb ↦ by
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩; exact hBpos
    have hlenH : sizesH.length = I.N := List.length_replicate
    have hsumH : sizesH.sum = I.N * I.B := by simp [sizesH]
    rw [I.hasPartition_iff_assign]
    rw [problemGGD_iff_ggd_le] at hprob
    -- Reverse direction (Soundness, `main.tex:1131-1164`).
    have hggd_le : ggd C_V C_E G H ≤ τ := hprob.2
    obtain ⟨π, hπ_eq⟩ := exists_matching_cost_eq_ggd C_V C_E G H
    have hcost_le : π.cost C_V C_E ≤ τ := hπ_eq.le.trans hggd_le
    -- Volume difference `H.volume - G.volume = 2 * N * L`.
    have hvol_diff : H.volume - G.volume = 2 * (I.N : ℝ) * L := by
      rw [volume_blobCollectionGraph hposH, volume_blobCollectionGraph hposG,
        hsumH, hlenH, hsumG, hlenG]
      have hge1 : 3 * I.N ≤ I.N * I.B := by nlinarith
      have hge2 : I.N ≤ I.N * I.B := by nlinarith
      rw [Nat.cast_sub hge2, Nat.cast_sub hge1]
      push_cast
      ring
    -- `G.vertices` and `H.vertices` are strictly disjoint (separated by x-coordinate).
    have hGH_disj : ∀ u ∈ G.vertices, ∀ v ∈ H.vertices, u ≠ v := by
      intro u hu v hv hEq
      subst hEq
      have hxu := vertex_x_bounds_blobCollectionGraph hu
      have hxv := vertex_x_bounds_blobCollectionGraph hv
      rw [hsumG, hlenG] at hxu
      have hlt : ((I.N * I.B + 3 * I.N - 1 : ℕ) : ℝ) < ((I.N * I.B + 3 * I.N : ℕ) : ℝ) := by
        exact_mod_cast (show I.N * I.B + 3 * I.N - 1 < I.N * I.B + 3 * I.N by omega)
      dsimp only [xH] at hxv
      nlinarith
    -- Step 1: `π` must match at least one vertex `u₀ ∈ G.vertices`.
    have hex_matched : ∃ u₀ ∈ G.vertices, (π.mapPt u₀).isSome := by
      by_contra hall_none
      push Not at hall_none
      have hmap_none : ∀ u ∈ G.vertices, π.mapPt u = none := fun u hu ↦
        Option.not_isSome_iff_eq_none.mp (by simpa using hall_none u hu)
      have hedge_none : ∀ e ∈ G.edges, π.mapEdge e = none := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          cases h : π.mapEdge s(a, b) with
          | none => rfl
          | some f' =>
            rcases π.mapEdge_mk_eq_some_iff.mp h with ⟨_, _, ha, _⟩
            rw [hmap_none a (G.edges_mem_vertices _ he a (by simp))] at ha
            exact absurd ha (by simp)
      have hinv_none : ∀ f' ∈ H.edges, π.invEdge f' = none := by
        intro f' hf'
        cases h : π.invEdge f' with
        | none => rfl
        | some e =>
          have h' : π.symm.mapEdge f' = some e := by rwa [InexactMatching.mapEdge_symm]
          have heG := π.symm.mem_edges_of_mapEdge_eq_some h'
          have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hf').mpr h
          rw [hedge_none e heG] at hfwd
          exact absurd hfwd (by simp)
      have hcost_empty : π.cost C_V C_E = C_E * (G.volume + H.volume) := by
        rw [InexactMatching.cost_eq_sums, GeometricGraph.volume_eq_sum,
          GeometricGraph.volume_eq_sum]
        have hV0 : ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by simp [hmap_none u hu]
        rw [hV0, zero_add, mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e he ↦ by rw [hedge_none e he]
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f' hf' ↦ by rw [hinv_none f' hf']
      have hvolG_ge : ((2 * I.N * I.B - 3 * I.N : ℕ) : ℝ) * L ≤ G.volume := by
        rw [volume_blobCollectionGraph hposG, hsumG, hlenG]
        have hsqrt : L ≤ Real.sqrt (δ ^ 2 + L ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hL.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hge : 3 * I.N ≤ I.N * I.B := by nlinarith
        have hge2 : 3 * I.N ≤ 2 * I.N * I.B := by nlinarith
        rw [Nat.cast_sub hge, Nat.cast_sub hge2]
        push_cast
        have hNB_nn : (0 : ℝ) ≤ (I.N : ℝ) * (I.B : ℝ) := by positivity
        nlinarith
      have hvolH_ge : ((2 * I.N * I.B - I.N : ℕ) : ℝ) * L ≤ H.volume := by
        rw [volume_blobCollectionGraph hposH, hsumH, hlenH]
        have hsqrt : L ≤ Real.sqrt (δ ^ 2 + L ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hL.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hge : I.N ≤ I.N * I.B := by nlinarith
        have hge2 : I.N ≤ 2 * I.N * I.B := by nlinarith
        rw [Nat.cast_sub hge, Nat.cast_sub hge2]
        push_cast
        have hNB_nn : (0 : ℝ) ≤ (I.N : ℝ) * (I.B : ℝ) := by positivity
        nlinarith
      have hbig : 2 * C_E * ((I.N : ℝ) + 1) * L < C_E * (G.volume + H.volume) := by
        have hge1 : 3 * I.N ≤ 2 * I.N * I.B := by nlinarith
        have hge2 : I.N ≤ 2 * I.N * I.B := by nlinarith
        have hsum_ineq : 2 * ((I.N : ℝ) + 1) <
            ((2 * I.N * I.B - 3 * I.N : ℕ) : ℝ) + ((2 * I.N * I.B - I.N : ℕ) : ℝ) := by
          rw [Nat.cast_sub hge1, Nat.cast_sub hge2]
          have hN2 : (2 : ℝ) ≤ (I.N : ℝ) := by exact_mod_cast hN1
          have hB3 : (3 : ℝ) ≤ (I.B : ℝ) := by exact_mod_cast hBge3
          push_cast
          nlinarith
        have hL_pos : 0 < C_E * L := mul_pos hCE hL
        have h1 : 2 * C_E * ((I.N : ℝ) + 1) * L <
            C_E * (((2 * I.N * I.B - 3 * I.N : ℕ) : ℝ) * L +
              ((2 * I.N * I.B - I.N : ℕ) : ℝ) * L) := by nlinarith
        have h2 : C_E * (((2 * I.N * I.B - 3 * I.N : ℕ) : ℝ) * L +
            ((2 * I.N * I.B - I.N : ℕ) : ℝ) * L) ≤ C_E * (G.volume + H.volume) :=
          mul_le_mul_of_nonneg_left (add_le_add hvolG_ge hvolH_ge) hCE.le
        linarith
      linarith
    -- Hence the vertex translation cost of `π` is strictly positive!
    have hV_pos : 0 < ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) := by
      rcases hex_matched with ⟨u₀, hu₀G, hs₀⟩
      rcases Option.isSome_iff_exists.mp hs₀ with ⟨v₀, hv₀⟩
      have hv₀H := π.mem_vertices_of_mapPt_eq_some hv₀
      have hne : u₀ ≠ v₀ := hGH_disj u₀ hu₀G v₀ hv₀H
      have hpos₀ : 0 < C_V * optDist (some u₀) (π.mapPt u₀) := by
        rw [hv₀, optDist_some_some]
        exact mul_pos hCV (dist_pos.mpr hne)
      exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (fun u _ ↦
        mul_nonneg hCV.le (optDist_nonneg _ _)) hu₀G)
    -- Step 2: NO edge of `G` can be deleted (`∀ e ∈ G.edges, (π.mapEdge e).isSome`)!
    have hall_edges : ∀ e ∈ G.edges, (π.mapEdge e).isSome := by
      intro e₀ he₀
      by_contra hnone
      have hnone' : (π.mapEdge e₀).isNone = true := by
        cases h : π.mapEdge e₀ <;> simp [h] at hnone ⊢
      have hlb := matchingCost_ge_vol_diff_add_two_deleted (C_V := C_V) hCE.le π
      rw [hvol_diff] at hlb
      have hdel_ge : L ≤ ∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone), edgeLen e :=
        le_trans (edgeLen_ge_of_mem_blobCollectionGraph he₀)
          (Finset.single_le_sum (fun e _ ↦ edgeLen_nonneg e)
            (Finset.mem_filter.mpr ⟨he₀, hnone'⟩))
      have h2CE : 2 * C_E * L ≤
          2 * C_E * (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone), edgeLen e) :=
        mul_le_mul_of_nonneg_left hdel_ge (by positivity)
      linarith
    -- Step 3: Every vertex of `G` is matched (since `G` has no isolated vertices), and since
    -- `|V^G| = 2NB = |V^H|`, `π` maps `G.vertices` bijectively onto `H.vertices`.
    have hall_verts : ∀ u ∈ G.vertices, ∃ v ∈ H.vertices, π.mapPt u = some v := by
      intro u hu
      obtain ⟨e, heG, hue⟩ := blobCollectionGraph_noIsolated I.items 0 δ L hδ hL u hu
      rcases Option.isSome_iff_exists.mp (hall_edges e heG) with ⟨f', hf'⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases π.mapEdge_mk_eq_some_iff.mp hf' with ⟨a', b', ha', hb', _, _⟩
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨a', π.mem_vertices_of_mapPt_eq_some ha', ha'⟩
        · exact ⟨b', π.mem_vertices_of_mapPt_eq_some hb', hb'⟩
    -- Helper: extract the unique blob index `j : Fin I.N` of any vertex `v ∈ H.vertices`.
    have hblob_H : ∀ v ∈ H.vertices, ∃ j : Fin I.N,
        (∃ t < I.B, v = blobU xH δ L sizesH j.1 t) ∨ (∃ t < I.B, v = blobL xH δ sizesH j.1 t) := by
      intro v hv
      rcases mem_vertices_blobCollectionGraph.mp hv with
        ⟨j, hj, t, ht, rfl⟩ | ⟨j, hj, t, ht, rfl⟩
      · have hj' : j < I.N := by rwa [hlenH] at hj
        have hget : sizesH[j]'hj = I.B := by simp [sizesH]
        exact ⟨⟨j, hj'⟩, Or.inl ⟨t, hget ▸ ht, rfl⟩⟩
      · have hj' : j < I.N := by rwa [hlenH] at hj
        have hget : sizesH[j]'hj = I.B := by simp [sizesH]
        exact ⟨⟨j, hj'⟩, Or.inr ⟨t, hget ▸ ht, rfl⟩⟩
    let blobOfH (v : Point 2) : Fin I.N :=
      if hv : v ∈ H.vertices then (hblob_H v hv).choose else ⟨0, by omega⟩
    have hblobOfH_eq_U : ∀ (j : Fin I.N) (t : ℕ) (ht : t < I.B),
        blobOfH (blobU xH δ L sizesH j.1 t) = j := by
      intro j t ht
      have hj : j.1 < sizesH.length := by rw [hlenH]; exact j.2
      have hget : sizesH[j.1]'hj = I.B := by simp [sizesH]
      have hv : blobU xH δ L sizesH j.1 t ∈ H.vertices :=
        mem_vertices_blobCollectionGraph.mpr (Or.inl ⟨j.1, hj, t, hget.symm ▸ ht, rfl⟩)
      simp only [blobOfH, hv, ↓reduceDIte]
      have hspec := (hblob_H _ hv).choose_spec
      set j' := (hblob_H _ hv).choose
      have hj' : j'.1 < sizesH.length := by rw [hlenH]; exact j'.2
      have hget' : sizesH[j'.1]'hj' = I.B := by simp [sizesH]
      rcases hspec with ⟨t', ht', hEq⟩ | ⟨t', _, hEq⟩
      · exact Fin.ext (blobU_inj hδ hj (hget.symm ▸ ht) hj' (hget'.symm ▸ ht') hEq).1.symm
      · exact absurd hEq (blobU_ne_blobL hL.ne' sizesH _ _ _ _)
    have hblobOfH_eq_L : ∀ (j : Fin I.N) (t : ℕ) (ht : t < I.B),
        blobOfH (blobL xH δ sizesH j.1 t) = j := by
      intro j t ht
      have hj : j.1 < sizesH.length := by rw [hlenH]; exact j.2
      have hget : sizesH[j.1]'hj = I.B := by simp [sizesH]
      have hv : blobL xH δ sizesH j.1 t ∈ H.vertices :=
        mem_vertices_blobCollectionGraph.mpr (Or.inr ⟨j.1, hj, t, hget.symm ▸ ht, rfl⟩)
      simp only [blobOfH, hv, ↓reduceDIte]
      have hspec := (hblob_H _ hv).choose_spec
      set j' := (hblob_H _ hv).choose
      have hj' : j'.1 < sizesH.length := by rw [hlenH]; exact j'.2
      have hget' : sizesH[j'.1]'hj' = I.B := by simp [sizesH]
      rcases hspec with ⟨t', _, hEq⟩ | ⟨t', ht', hEq⟩
      · exact absurd hEq.symm (blobU_ne_blobL hL.ne' sizesH _ _ _ _)
      · exact Fin.ext (blobL_inj hδ hj (hget.symm ▸ ht) hj' (hget'.symm ▸ ht') hEq).1.symm
    -- Adjacent vertices in `H` lie in the SAME blob!
    have hblobOfH_adj : ∀ {a b : Point 2}, s(a, b) ∈ H.edges → blobOfH a = blobOfH b := by
      intro a b hab
      have ha : a ∈ H.vertices := H.edges_mem_vertices _ hab a (by simp)
      have hb : b ∈ H.vertices := H.edges_mem_vertices _ hab b (by simp)
      rcases hblob_H a ha with ⟨ja, ⟨ta, hta, rfl⟩ | ⟨ta, hta, rfl⟩⟩ <;>
        rcases hblob_H b hb with ⟨jb, ⟨tb, htb, rfl⟩ | ⟨tb, htb, rfl⟩⟩
      · have hja : ja.1 < sizesH.length := by rw [hlenH]; exact ja.2
        have hjb : jb.1 < sizesH.length := by rw [hlenH]; exact jb.2
        have hg1 : sizesH[ja.1]'hja = I.B := by simp [sizesH]
        have hg2 : sizesH[jb.1]'hjb = I.B := by simp [sizesH]
        exact absurd hab (blob_component_of_adj hja (hg1.symm ▸ hta) hjb (hg2.symm ▸ htb)).2.1
      · have hja : ja.1 < sizesH.length := by rw [hlenH]; exact ja.2
        have hjb : jb.1 < sizesH.length := by rw [hlenH]; exact jb.2
        have hg1 : sizesH[ja.1]'hja = I.B := by simp [sizesH]
        have hg2 : sizesH[jb.1]'hjb = I.B := by simp [sizesH]
        have hEq := (blob_component_of_adj hja (hg1.symm ▸ hta) hjb (hg2.symm ▸ htb)).1 hab
        rw [hblobOfH_eq_U ja ta hta, hblobOfH_eq_L jb tb htb]; exact Fin.ext hEq
      · have hja : ja.1 < sizesH.length := by rw [hlenH]; exact ja.2
        have hjb : jb.1 < sizesH.length := by rw [hlenH]; exact jb.2
        have hg1 : sizesH[ja.1]'hja = I.B := by simp [sizesH]
        have hg2 : sizesH[jb.1]'hjb = I.B := by simp [sizesH]
        rw [Sym2.eq_swap] at hab
        have hEq := (blob_component_of_adj hjb (hg2.symm ▸ htb) hja (hg1.symm ▸ hta)).1 hab
        rw [hblobOfH_eq_L ja ta hta, hblobOfH_eq_U jb tb htb]; exact Fin.ext hEq.symm
      · have hja : ja.1 < sizesH.length := by rw [hlenH]; exact ja.2
        have hjb : jb.1 < sizesH.length := by rw [hlenH]; exact jb.2
        have hg1 : sizesH[ja.1]'hja = I.B := by simp [sizesH]
        have hg2 : sizesH[jb.1]'hjb = I.B := by simp [sizesH]
        exact absurd hab (blob_component_of_adj hja (hg1.symm ▸ hta) hjb (hg2.symm ▸ htb)).2.2
    -- Since every edge of `G` maps to an edge of `H`, every blob `G_r` maps into a SINGLE blob
    -- `H_{f r}`!
    let imgPt (u : Point 2) : Point 2 := (π.mapPt u).getD 0
    have himgPt_eq : ∀ u ∈ G.vertices, π.mapPt u = some (imgPt u) := fun u hu ↦ by
      rcases hall_verts u hu with ⟨v, _, hv⟩
      simp [imgPt, hv]
    have himgPt_adj : ∀ {a b : Point 2}, s(a, b) ∈ G.edges → s(imgPt a, imgPt b) ∈ H.edges := by
      intro a b hab
      rcases Option.isSome_iff_exists.mp (hall_edges _ hab) with ⟨f', hf'⟩
      rcases π.mapEdge_mk_eq_some_iff.mp hf' with ⟨a', b', ha', hb', hmem, _⟩
      have h1 : imgPt a = a' := by simp [imgPt, ha']
      have h2 : imgPt b = b' := by simp [imgPt, hb']
      rwa [h1, h2]
    let f : Fin I.items.length → Fin I.N := fun r ↦
      blobOfH (imgPt (blobU 0 δ L I.items r.1 0))
    have hblob_const : ∀ (r : Fin I.items.length) (t : ℕ) (ht : t < I.items[r]),
        blobOfH (imgPt (blobU 0 δ L I.items r.1 t)) = f r ∧
        blobOfH (imgPt (blobL 0 δ I.items r.1 t)) = f r := by
      intro r t
      induction t with
      | zero =>
        intro ht
        have he : blobSlantedEdge 0 δ L I.items r.1 0 ∈ G.edges :=
          mem_edges_blobCollectionGraph.mpr (Or.inl ⟨r.1, r.2, 0, ht, rfl⟩)
        have h1 : blobOfH (imgPt (blobU 0 δ L I.items r.1 0)) =
            blobOfH (imgPt (blobL 0 δ I.items r.1 0)) := hblobOfH_adj (himgPt_adj he)
        exact ⟨rfl, h1.symm⟩
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hev : blobVerticalEdge 0 δ L I.items r.1 t ∈ G.edges :=
          mem_edges_blobCollectionGraph.mpr (Or.inr ⟨r.1, r.2, t, ht, rfl⟩)
        have hes : blobSlantedEdge 0 δ L I.items r.1 (t + 1) ∈ G.edges :=
          mem_edges_blobCollectionGraph.mpr (Or.inl ⟨r.1, r.2, t + 1, ht, rfl⟩)
        have hu : blobOfH (imgPt (blobU 0 δ L I.items r.1 (t + 1))) = f r :=
          (hblobOfH_adj (himgPt_adj hev)).trans hprev.2
        have hl : blobOfH (imgPt (blobL 0 δ I.items r.1 (t + 1))) = f r :=
          (hblobOfH_adj (himgPt_adj hes)).symm.trans hu
        exact ⟨hu, hl⟩
    -- Count vertices in each blob `H_j`: `2 * I.B = ∑_{f r = j} 2 * I.items[r]`, hence
    -- `∑_{f r = j} I.items[r] = I.B`, and `B/4 < a_r < B/2` forces `|fiber j| = 3`!
    have himgPt_bij : G.vertices.image imgPt = H.vertices := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        exact π.mem_vertices_of_mapPt_eq_some (himgPt_eq u hu)
      · have hinj : Set.InjOn imgPt G.vertices := fun u₁ hu₁ u₂ hu₂ hEq ↦
          π.mapPt_injective (himgPt_eq u₁ hu₁) (hEq ▸ himgPt_eq u₂ hu₂)
        rw [Finset.card_image_of_injOn hinj, card_vertices_blobCollectionGraph,
          card_vertices_blobCollectionGraph, hsumG, hsumH]
    refine ⟨f, fun j ↦ ?_⟩
    -- Partition `G.vertices` by `blobOfH (imgPt u) = j`.
    have hcard_H_j : (H.vertices.filter fun v ↦ blobOfH v = j).card = 2 * I.B := by
      have hset : H.vertices.filter (fun v ↦ blobOfH v = j) =
          (Finset.range I.B).image (fun t ↦ blobU xH δ L sizesH j.1 t) ∪
          (Finset.range I.B).image (fun t ↦ blobL xH δ sizesH j.1 t) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hvH, hbj⟩
          rcases hblob_H v hvH with ⟨j', ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
          · rw [hblobOfH_eq_U j' t ht] at hbj; subst hbj; exact Or.inl ⟨t, ht, rfl⟩
          · rw [hblobOfH_eq_L j' t ht] at hbj; subst hbj; exact Or.inr ⟨t, ht, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · have hj : j.1 < sizesH.length := by rw [hlenH]; exact j.2
            have hg : sizesH[j.1]'hj = I.B := by simp [sizesH]
            exact ⟨mem_vertices_blobCollectionGraph.mpr
              (Or.inl ⟨j.1, hj, t, hg.symm ▸ ht, rfl⟩), hblobOfH_eq_U j t ht⟩
          · have hj : j.1 < sizesH.length := by rw [hlenH]; exact j.2
            have hg : sizesH[j.1]'hj = I.B := by simp [sizesH]
            exact ⟨mem_vertices_blobCollectionGraph.mpr
              (Or.inr ⟨j.1, hj, t, hg.symm ▸ ht, rfl⟩), hblobOfH_eq_L j t ht⟩
      rw [hset, Finset.card_union_of_disjoint]
      · have hj : j.1 < sizesH.length := by rw [hlenH]; exact j.2
        have hg : sizesH[j.1]'hj = I.B := by simp [sizesH]
        rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn, Finset.card_range]
        · ring
        · intro t₁ ht₁ t₂ ht₂ hEq
          exact (blobL_inj hδ hj (hg.symm ▸ Finset.mem_range.mp ht₁) hj
            (hg.symm ▸ Finset.mem_range.mp ht₂) hEq).2
        · intro t₁ ht₁ t₂ ht₂ hEq
          exact (blobU_inj hδ hj (hg.symm ▸ Finset.mem_range.mp ht₁) hj
            (hg.symm ▸ Finset.mem_range.mp ht₂) hEq).2
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨t₁, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨t₂, _, hEq⟩
        exact blobU_ne_blobL hL.ne' sizesH _ _ _ _ hEq.symm
    have hcard_G_j :
        (G.vertices.filter fun u ↦ blobOfH (imgPt u) = j).card =
        ∑ r ∈ Finset.univ.filter (fun r : Fin I.items.length ↦ f r = j), 2 * I.items[r] := by
      let blobVerts (r : Fin I.items.length) : Finset (Point 2) :=
        (Finset.range I.items[r]).image (fun t ↦ blobU 0 δ L I.items r.1 t) ∪
        (Finset.range I.items[r]).image (fun t ↦ blobL 0 δ I.items r.1 t)
      have hbv_card : ∀ r : Fin I.items.length, (blobVerts r).card = 2 * I.items[r] := by
        intro r
        rw [Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn, Finset.card_range]
          · ring
          · intro t₁ ht₁ t₂ ht₂ hEq
            exact (blobL_inj hδ r.2 (Finset.mem_range.mp ht₁) r.2
              (Finset.mem_range.mp ht₂) hEq).2
          · intro t₁ ht₁ t₂ ht₂ hEq
            exact (blobU_inj hδ r.2 (Finset.mem_range.mp ht₁) r.2
              (Finset.mem_range.mp ht₂) hEq).2
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨t₁, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨t₂, _, hEq⟩
          exact blobU_ne_blobL hL.ne' I.items _ _ _ _ hEq.symm
      have hset : G.vertices.filter (fun u ↦ blobOfH (imgPt u) = j) =
          (Finset.univ.filter (fun r : Fin I.items.length ↦ f r = j)).biUnion blobVerts := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, blobVerts,
          Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨huG, hbu⟩
          rcases mem_vertices_blobCollectionGraph.mp huG with
            ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
          · refine ⟨⟨r, hr⟩, ?_, Or.inl ⟨t, ht, rfl⟩⟩
            rw [← (hblob_const ⟨r, hr⟩ t ht).1, hbu]
          · refine ⟨⟨r, hr⟩, ?_, Or.inr ⟨t, ht, rfl⟩⟩
            rw [← (hblob_const ⟨r, hr⟩ t ht).2, hbu]
        · rintro ⟨r, hfr, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
          · exact ⟨mem_vertices_blobCollectionGraph.mpr (Or.inl ⟨r.1, r.2, t, ht, rfl⟩),
              (hblob_const r t ht).1.trans hfr⟩
          · exact ⟨mem_vertices_blobCollectionGraph.mpr (Or.inr ⟨r.1, r.2, t, ht, rfl⟩),
              (hblob_const r t ht).2.trans hfr⟩
      have hdisj : Set.PairwiseDisjoint
          (Finset.univ.filter (fun r : Fin I.items.length ↦ f r = j) : Set (Fin I.items.length))
          blobVerts := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [blobVerts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu1 hu2
        rcases hu1 with ⟨t₁, ht₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩ <;>
          rcases hu2 with ⟨t₂, ht₂, hEq⟩ | ⟨t₂, ht₂, hEq⟩
        · exact hne (Fin.ext (blobU_inj hδ r₁.2 ht₁ r₂.2 ht₂ hEq.symm).1)
        · exact blobU_ne_blobL hL.ne' I.items _ _ _ _ hEq.symm
        · exact blobU_ne_blobL hL.ne' I.items _ _ _ _ hEq
        · exact hne (Fin.ext (blobL_inj hδ r₁.2 ht₁ r₂.2 ht₂ hEq.symm).1)
      rw [hset, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun r _ ↦ hbv_card r
    have hcard_eq : (G.vertices.filter fun u ↦ blobOfH (imgPt u) = j).card =
        (H.vertices.filter fun v ↦ blobOfH v = j).card := by
      have hinj : Set.InjOn imgPt (G.vertices.filter fun u ↦ blobOfH (imgPt u) = j) :=
        fun u₁ hu₁ u₂ hu₂ hEq ↦ π.mapPt_injective
          (himgPt_eq u₁ (Finset.mem_filter.mp hu₁).1)
          (hEq ▸ himgPt_eq u₂ (Finset.mem_filter.mp hu₂).1)
      rw [← Finset.card_image_of_injOn hinj]
      congr 1
      ext v
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨huG, hbu⟩, rfl⟩
        exact ⟨π.mem_vertices_of_mapPt_eq_some (himgPt_eq u huG), hbu⟩
      · rintro ⟨hvH, hbv⟩
        have : v ∈ G.vertices.image imgPt := himgPt_bij.symm ▸ hvH
        rcases Finset.mem_image.mp this with ⟨u, huG, rfl⟩
        exact ⟨u, ⟨huG, hbv⟩, rfl⟩
    have hsum_j : ∑ r ∈ Finset.univ.filter (fun r : Fin I.items.length ↦ f r = j), I.items[r] =
        I.B := by
      rw [hcard_G_j, hcard_H_j, ← Finset.mul_sum] at hcard_eq
      omega
    -- Deduce `card = 3` from `I.B < 4 * a_r` and `2 * a_r < I.B`!
    set F := Finset.univ.filter (fun r : Fin I.items.length ↦ f r = j)
    have hFne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_j
      omega
    have h4 : F.card * I.B < 4 * I.B := by
      calc F.card * I.B = ∑ _r ∈ F, I.B := by rw [Finset.sum_const, smul_eq_mul]
        _ < ∑ r ∈ F, 4 * I.items[r] :=
            Finset.sum_lt_sum_of_nonempty hFne fun r _ ↦ (hrange _ (List.getElem_mem r.2)).1
        _ = 4 * ∑ r ∈ F, I.items[r] := (Finset.mul_sum ..).symm
        _ = 4 * I.B := by rw [hsum_j]
    have h2 : 2 * I.B < F.card * I.B := by
      calc 2 * I.B = 2 * ∑ r ∈ F, I.items[r] := by rw [hsum_j]
        _ = ∑ r ∈ F, 2 * I.items[r] := Finset.mul_sum ..
        _ < ∑ _r ∈ F, I.B :=
            Finset.sum_lt_sum_of_nonempty hFne fun r _ ↦ (hrange _ (List.getElem_mem r.2)).2
        _ = F.card * I.B := by rw [Finset.sum_const, smul_eq_mul]
    have hcard3 : F.card = 3 := by
      have hlt4 : F.card < 4 := Nat.lt_of_mul_lt_mul_right h4
      have hgt2 : 2 < F.card := Nat.lt_of_mul_lt_mul_right h2
      omega
    exact ⟨hcard3, hsum_j⟩

/-- **Master planar blob-graph reduction equivalence** (`prop:hard-2D`, `main.tex:949-1165`):
for any valid `3-PARTITION` instance `I`, any positive cost coefficients `C_V, C_E > 0`, and any
layout parameters `δ, L, x, τ > 0` satisfying:
- bounding-box width `((2 N B + 4 N : ℕ) : ℝ) * δ ≤ x`,
- YES-instance upper bound `2 C_E N L + 2 C_V N B x ≤ τ`, and
- NO-instance threshold `τ ≤ 2 C_E (N + 1) L`,

the planar blob graphs `G` (for `I.items`) and `H` (for `N` blobs of size `B`) satisfy
`I.HasPartition ↔ ProblemGGD C_V C_E G H τ`. -/
theorem blobReduction_iff {I : ThreePartitionInstance} (hI : I.IsValid)
    {C_V C_E δ L x τ : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    (hδ : 0 < δ) (hL : 0 < L) (hτ : 0 < τ)
    (hwidth : ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) * δ ≤ x)
    (hyes : 2 * C_E * (I.N : ℝ) * L + 2 * C_V * ((I.N * I.B : ℕ) : ℝ) * x ≤ τ)
    (hno : τ ≤ 2 * C_E * ((I.N : ℝ) + 1) * L) :
    let G := blobCollectionGraph I.items 0 δ L hδ hL
    let H := blobCollectionGraph (List.replicate I.N I.B)
      (((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ) δ L hδ hL
    I.HasPartition ↔ ProblemGGD C_V C_E G H τ :=
  ⟨blobReduction_mp hI hCV hδ hL hτ hwidth hyes,
   blobReduction_mpr hI hCV hCE hδ hL hno⟩

/-- **Proposition 6 — General real-parameter reduction** (`prop:hard-2D`, `main.tex:941-1165`):
for any arbitrary positive real cost coefficients `C_V, C_E > 0`, any threshold `τ > 0`, and any
valid `3-PARTITION` instance `I`, there exist planar geometric graphs `G, H ∈ 𝒢₀(ℝ²)` (using the
exact parameters `x = τ / (2 C_V (N+1) N B)` and `L = τ / (2 C_E (N+1))` of `main.tex:1017`)
such that `I.HasPartition ↔ ProblemGGD C_V C_E G H τ`. -/
theorem prop_hard_2D_reduction_real {I : ThreePartitionInstance} (hI : I.IsValid)
    {C_V C_E τ : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E) (hτ : 0 < τ) :
    ∃ G H : GeometricGraph 2,
      G.HasNoIsolatedVertex ∧ H.HasNoIsolatedVertex ∧
      (I.HasPartition ↔ ProblemGGD C_V C_E G H τ) := by
  have hNpos : 0 < I.N := by have := hI.1; omega
  have hBpos : 0 < I.B := hI.B_pos
  have hNBpos : (0 : ℝ) < ((I.N * I.B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hNpos hBpos)
  have hN1pos : (0 : ℝ) < (I.N : ℝ) + 1 := by positivity
  have hMpos : (0 : ℝ) < ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * I.N * I.B + 4 * I.N by nlinarith)
  let x : ℝ := τ / (2 * C_V * ((I.N : ℝ) + 1) * ((I.N * I.B : ℕ) : ℝ))
  let L : ℝ := τ / (2 * C_E * ((I.N : ℝ) + 1))
  let δ : ℝ := x / ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ)
  have hx : 0 < x := by positivity
  have hL : 0 < L := by positivity
  have hδ : 0 < δ := by positivity
  have hwidth : ((2 * I.N * I.B + 4 * I.N : ℕ) : ℝ) * δ ≤ x := by
    dsimp only [δ]; rw [mul_div_cancel₀ _ hMpos.ne']
  have hyes : 2 * C_E * (I.N : ℝ) * L + 2 * C_V * ((I.N * I.B : ℕ) : ℝ) * x ≤ τ := by
    have heq : 2 * C_E * (I.N : ℝ) * L + 2 * C_V * ((I.N * I.B : ℕ) : ℝ) * x = τ := by
      dsimp only [L, x]
      field_simp [hCV.ne', hCE.ne', hN1pos.ne', hNBpos.ne']
    exact heq.le
  have hno : τ ≤ 2 * C_E * ((I.N : ℝ) + 1) * L := by
    have heq : 2 * C_E * ((I.N : ℝ) + 1) * L = τ := by
      dsimp only [L]
      field_simp [hCE.ne', hN1pos.ne']
    exact heq.ge
  refine ⟨blobCollectionGraph I.items 0 δ L hδ hL,
    blobCollectionGraph (List.replicate I.N I.B)
      (((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ) δ L hδ hL,
    blobCollectionGraph_noIsolated I.items 0 δ L hδ hL,
    blobCollectionGraph_noIsolated (List.replicate I.N I.B)
      (((I.N * I.B + 3 * I.N : ℕ) : ℝ) * δ) δ L hδ hL,
    blobReduction_iff hI hCV hCE hδ hL hτ hwidth hyes hno⟩

end Papers.arxiv_2209_12869
