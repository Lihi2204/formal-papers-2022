module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic

/-!
# Row and Column Swap Relations and Sub-Block Swap Constructors

This module defines row swaps, column swaps, inner swaps fixing row/column `0`, sub-block invariants
(`Col0SubBlock`), and the CNM constructors for swapping rows or adjacent columns inside
`Papers.arxiv_2210_11117`, together with matrix-submatrix characterizations and determinant
sign-negation lemmas.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.IsRowSwap`, `IsColSwap`, `IsRowOrColSwap`,
  `IsInnerRowSwap`, `IsInnerColSwap`, `IsInnerSwap`: swap relations on `CNM n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.isRowSwap_iff_toMatrix`,
  `isColSwap_iff_toMatrix`, `det_toMatrix_rowSwap`, `det_toMatrix_colSwap`: submatrix
  characterizations and determinant sign negation for swaps of distinct rows or columns.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.Col0SubBlock`: predicate characterizing a
  column-`0` row/column sub-block of a CNM.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.swapRowsCNM`, `adjRowSwapCNM`, `adjColSwapCNM`,
  `adjColSwapCNM_perm`: CNM constructors for valid row and adjacent column swaps.

## Source correspondence

Supports Subsection 4.2 and the determinant sign-negation remark in
Section 4.2 (`main.tex`, line 906) of Chen and Ohlig, `arXiv:2210.11117v6`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

section Swaps

variable {n : ℕ}

/-- Two `n × n` CNMs are related by a row swap if `M₂` is obtained from `M₁` by swapping two
rows `r₁` and `r₂`. -/
def IsRowSwap (M₁ M₂ : CNM n) : Prop :=
  ∃ r₁ r₂ : Fin n, ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (Equiv.swap r₁ r₂ i, j) ∈ M₁

theorem isRowSwap_def (M₁ M₂ : CNM n) :
    M₁.IsRowSwap M₂ ↔
      ∃ r₁ r₂ : Fin n, ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (Equiv.swap r₁ r₂ i, j) ∈ M₁ := by
  rw [IsRowSwap]

/-- Two `n × n` CNMs are related by a column swap if `M₂` is obtained from `M₁` by swapping two
columns `c₁` and `c₂`. -/
def IsColSwap (M₁ M₂ : CNM n) : Prop :=
  ∃ c₁ c₂ : Fin n, ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (i, Equiv.swap c₁ c₂ j) ∈ M₁

theorem isColSwap_def (M₁ M₂ : CNM n) :
    M₁.IsColSwap M₂ ↔
      ∃ c₁ c₂ : Fin n, ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (i, Equiv.swap c₁ c₂ j) ∈ M₁ := by
  rw [IsColSwap]

/-- Two `n × n` CNMs are related by a row or column swap if one arises from the other by a row
swap or a column swap. -/
def IsRowOrColSwap (M₁ M₂ : CNM n) : Prop :=
  M₁.IsRowSwap M₂ ∨ M₁.IsColSwap M₂

theorem isRowOrColSwap_def (M₁ M₂ : CNM n) :
    M₁.IsRowOrColSwap M₂ ↔ M₁.IsRowSwap M₂ ∨ M₁.IsColSwap M₂ := by
  rw [IsRowOrColSwap]

/-- Characterization of a row swap between CNMs in terms of `toMatrix ℤ` and `Matrix.submatrix`. -/
theorem isRowSwap_iff_toMatrix (M₁ M₂ : CNM n) :
    M₁.IsRowSwap M₂ ↔
      ∃ r₁ r₂ : Fin n, M₂.toMatrix ℤ = (M₁.toMatrix ℤ).submatrix (Equiv.swap r₁ r₂) id := by
  rw [isRowSwap_def]
  refine exists₂_congr fun r₁ r₂ ↦ ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, toMatrix_apply, mem_iff]
  split_ifs with h2 h1 h1 <;> simp [h1, h2]

/-- Characterization of a column swap between CNMs in terms of `toMatrix ℤ` and
`Matrix.submatrix`. -/
theorem isColSwap_iff_toMatrix (M₁ M₂ : CNM n) :
    M₁.IsColSwap M₂ ↔
      ∃ c₁ c₂ : Fin n, M₂.toMatrix ℤ = (M₁.toMatrix ℤ).submatrix id (Equiv.swap c₁ c₂) := by
  rw [isColSwap_def]
  refine exists₂_congr fun c₁ c₂ ↦ ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, toMatrix_apply, mem_iff]
  split_ifs with h2 h1 h1 <;> simp [h1, h2]

/-- Swapping two distinct rows of a CNM multiplies its determinant over any commutative ring `R`
by `-1`. -/
theorem det_toMatrix_rowSwap {M₁ M₂ : CNM n} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (hm : ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (Equiv.swap r₁ r₂ i, j) ∈ M₁)
    (R : Type*) [CommRing R] :
    (M₂.toMatrix R).det = - (M₁.toMatrix R).det := by
  have hmat : M₂.toMatrix R = (M₁.toMatrix R).submatrix (Equiv.swap r₁ r₂) id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, toMatrix_apply]
    have hij := hm i j
    simp only [mem_iff] at hij
    simp [hij]
  rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hne]
  simp

/-- Swapping two distinct columns of a CNM multiplies its determinant over any commutative ring
`R` by `-1`. -/
theorem det_toMatrix_colSwap {M₁ M₂ : CNM n} {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂)
    (hm : ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (i, Equiv.swap c₁ c₂ j) ∈ M₁)
    (R : Type*) [CommRing R] :
    (M₂.toMatrix R).det = - (M₁.toMatrix R).det := by
  have hmat : (M₂.toMatrix R).transpose =
      (M₁.toMatrix R).transpose.submatrix (Equiv.swap c₁ c₂) id := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, toMatrix_apply]
    have hij := hm j i
    simp only [mem_iff] at hij
    simp [hij]
  rw [← Matrix.det_transpose (M₂.toMatrix R), hmat, Matrix.det_permute,
    Matrix.det_transpose, Equiv.Perm.sign_swap hne]
  simp

theorem isRowSwap_refl (M : CNM n) : M.IsRowSwap M :=
  ⟨⟨0, M.pos⟩, ⟨0, M.pos⟩, fun _ _ ↦ by simp⟩

theorem isColSwap_refl (M : CNM n) : M.IsColSwap M :=
  ⟨⟨0, M.pos⟩, ⟨0, M.pos⟩, fun _ _ ↦ by simp⟩

theorem isRowOrColSwap_refl (M : CNM n) : M.IsRowOrColSwap M :=
  Or.inl (isRowSwap_refl M)

theorem isRowSwap_symm {M₁ M₂ : CNM n} (h : M₁.IsRowSwap M₂) : M₂.IsRowSwap M₁ := by
  rw [isRowSwap_def] at h ⊢
  rcases h with ⟨r₁, r₂, hm⟩
  exact ⟨r₁, r₂, fun i j ↦ by simpa [Equiv.swap_apply_self] using (hm (Equiv.swap r₁ r₂ i) j).symm⟩

theorem isColSwap_symm {M₁ M₂ : CNM n} (h : M₁.IsColSwap M₂) : M₂.IsColSwap M₁ := by
  rw [isColSwap_def] at h ⊢
  rcases h with ⟨c₁, c₂, hm⟩
  exact ⟨c₁, c₂, fun i j ↦ by simpa [Equiv.swap_apply_self] using (hm i (Equiv.swap c₁ c₂ j)).symm⟩

theorem isRowOrColSwap_symm {M₁ M₂ : CNM n} (h : M₁.IsRowOrColSwap M₂) : M₂.IsRowOrColSwap M₁ := by
  rw [isRowOrColSwap_def] at h ⊢
  exact h.elim (fun hr ↦ Or.inl (isRowSwap_symm hr)) (fun hc ↦ Or.inr (isColSwap_symm hc))

/-- Two `n × n` CNMs are related by an inner row swap if `M₂` arises from `M₁` by swapping two
rows with positive indices (fixing row `0`). -/
def IsInnerRowSwap (M₁ M₂ : CNM n) : Prop :=
  ∃ r₁ r₂ : Fin n, 0 < r₁.val ∧ 0 < r₂.val ∧
    ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (Equiv.swap r₁ r₂ i, j) ∈ M₁

theorem isInnerRowSwap_def (M₁ M₂ : CNM n) :
    M₁.IsInnerRowSwap M₂ ↔ ∃ r₁ r₂ : Fin n, 0 < r₁.val ∧ 0 < r₂.val ∧
      ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (Equiv.swap r₁ r₂ i, j) ∈ M₁ := by
  rw [IsInnerRowSwap]

/-- Two `n × n` CNMs are related by an inner column swap if `M₂` arises from `M₁` by swapping
two columns with positive indices (fixing column `0`). -/
def IsInnerColSwap (M₁ M₂ : CNM n) : Prop :=
  ∃ c₁ c₂ : Fin n, 0 < c₁.val ∧ 0 < c₂.val ∧
    ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (i, Equiv.swap c₁ c₂ j) ∈ M₁

theorem isInnerColSwap_def (M₁ M₂ : CNM n) :
    M₁.IsInnerColSwap M₂ ↔ ∃ c₁ c₂ : Fin n, 0 < c₁.val ∧ 0 < c₂.val ∧
      ∀ i j : Fin n, (i, j) ∈ M₂ ↔ (i, Equiv.swap c₁ c₂ j) ∈ M₁ := by
  rw [IsInnerColSwap]

/-- Two `n × n` CNMs are related by an inner swap if one arises from the other by an inner row
swap or an inner column swap. -/
def IsInnerSwap (M₁ M₂ : CNM n) : Prop :=
  M₁.IsInnerRowSwap M₂ ∨ M₁.IsInnerColSwap M₂

theorem isInnerSwap_def (M₁ M₂ : CNM n) :
    M₁.IsInnerSwap M₂ ↔ M₁.IsInnerRowSwap M₂ ∨ M₁.IsInnerColSwap M₂ := by
  rw [IsInnerSwap]

theorem IsInnerRowSwap.isRowSwap {M₁ M₂ : CNM n} (h : M₁.IsInnerRowSwap M₂) : M₁.IsRowSwap M₂ := by
  rw [isInnerRowSwap_def] at h
  rw [isRowSwap_def]
  let ⟨r₁, r₂, _, _, hm⟩ := h
  exact ⟨r₁, r₂, hm⟩

theorem IsInnerColSwap.isColSwap {M₁ M₂ : CNM n} (h : M₁.IsInnerColSwap M₂) : M₁.IsColSwap M₂ := by
  rw [isInnerColSwap_def] at h
  rw [isColSwap_def]
  let ⟨c₁, c₂, _, _, hm⟩ := h
  exact ⟨c₁, c₂, hm⟩

theorem IsInnerSwap.isRowOrColSwap {M₁ M₂ : CNM n} (h : M₁.IsInnerSwap M₂) :
    M₁.IsRowOrColSwap M₂ := by
  rw [isInnerSwap_def] at h
  rw [isRowOrColSwap_def]
  exact h.elim (fun hr ↦ Or.inl hr.isRowSwap) (fun hc ↦ Or.inr hc.isColSwap)

end Swaps

section Helpers

private theorem swap_apply_zero_of_pos {n : ℕ} (hpos : 0 < n) {a b : Fin n}
    (ha : 0 < a.val) (hb : 0 < b.val) : Equiv.swap a b ⟨0, hpos⟩ = ⟨0, hpos⟩ :=
  Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

theorem swap_adj_lt_iff {n : ℕ} {a b u v : Fin n} (hadj : a.val + 1 = b.val)
    (huv : u < v) (hne : ¬ (u = a ∧ v = b)) : Equiv.swap a b u < Equiv.swap a b v := by
  rw [Fin.lt_def] at huv ⊢
  by_cases hua : u = a
  · rw [hua, Equiv.swap_apply_left]; rw [hua] at huv
    by_cases hva : v = a
    · rw [hva] at huv; omega
    · by_cases hvb : v = b
      · exact False.elim (hne ⟨hua, hvb⟩)
      · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; rw [Fin.ext_iff] at hva hvb; omega
  · by_cases hub : u = b
    · rw [hub, Equiv.swap_apply_right]; rw [hub] at huv
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ by rw [h] at huv; omega)
        (fun h ↦ by rw [h] at huv; omega)]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      by_cases hva : v = a
      · rw [hva, Equiv.swap_apply_left]; rw [hva] at huv; omega
      · by_cases hvb : v = b
        · rw [hvb, Equiv.swap_apply_right]; rw [Fin.ext_iff] at hua; rw [hvb] at huv; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact huv

theorem swap_adj_lt_iff_symm {n : ℕ} {a b u v : Fin n} (hadj : a.val + 1 = b.val)
    (h1 : ¬ (u = a ∧ v = b)) (h2 : ¬ (v = a ∧ u = b)) :
    u < v ↔ Equiv.swap a b u < Equiv.swap a b v := by
  refine ⟨fun huv ↦ swap_adj_lt_iff hadj huv h1, fun hlt ↦ ?_⟩
  have h1' : ¬ (Equiv.swap a b u = a ∧ Equiv.swap a b v = b) := fun ⟨hu, hv⟩ ↦
    h2 ⟨by simpa [Equiv.swap_apply_self] using congrArg (Equiv.swap a b) hv,
      by simpa [Equiv.swap_apply_self] using congrArg (Equiv.swap a b) hu⟩
  simpa [Equiv.swap_apply_self] using swap_adj_lt_iff hadj hlt h1'

private theorem mem_map_swap_fst {n : ℕ} (S : Finset (Fin n × Fin n)) (r₁ r₂ i j : Fin n) :
    (i, j) ∈ S.map ⟨fun p ↦ (Equiv.swap r₁ r₂ p.1, p.2), fun _ _ h ↦
      Prod.ext ((Equiv.swap r₁ r₂).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩ ↔
      (Equiv.swap r₁ r₂ i, j) ∈ S := by
  simp only [Finset.mem_map]
  refine ⟨fun ⟨⟨a, _⟩, hab, heq⟩ ↦ ?_, fun hij ↦
    ⟨(Equiv.swap r₁ r₂ i, j), hij, Prod.ext (Equiv.swap_apply_self r₁ r₂ i) rfl⟩⟩
  obtain ⟨ha, rfl⟩ := Prod.mk.inj heq
  exact ((Equiv.swap_apply_self r₁ r₂ a).symm.trans (congrArg (Equiv.swap r₁ r₂) ha)) ▸ hab

/-- A column-`0` row/column sub-block invariant on a CNM `M`: `(r, c)` is the root of an
independent sub-CNM occupying rows `R` and columns `C`, attached to `(r, 0)`. -/
structure Col0SubBlock {n : ℕ} (M : CNM n) (r c : Fin n) (R C : Finset (Fin n)) : Prop where
  /-- The block root row `r` belongs to `R`. -/
  rootRow_mem : r ∈ R
  /-- `r` is the smallest row in `R`. -/
  rootRow_min : ∀ i ∈ R, r ≤ i
  /-- The block root column `c` belongs to `C`. -/
  rootCol_mem : c ∈ C
  /-- `c` is the smallest column in `C`. -/
  rootCol_min : ∀ j ∈ C, c ≤ j
  /-- The block root column `c` is strictly positive. -/
  rootCol_pos : 0 < c.val
  /-- The block root `(r, c)` belongs to `M`. -/
  root_mem : (r, c) ∈ M.vertices
  /-- The column-`0` attachment `(r, 0)` belongs to `M`. -/
  col0_mem : (r, ⟨0, M.pos⟩) ∈ M.vertices
  /-- The only vertex in `R × (Finset.univ \ C)` is `(r, 0)`. -/
  row_outside : ∀ i ∈ R, ∀ j : Fin n, (i, j) ∈ M.vertices → j ∉ C → i = r ∧ j = ⟨0, M.pos⟩
  /-- Every vertex in column `j ∈ C` lies in row `i ∈ R`. -/
  col_inside : ∀ j ∈ C, ∀ i : Fin n, (i, j) ∈ M.vertices → i ∈ R
  /-- Every row in `R` contains at least one vertex in `C`. -/
  row_nonempty_in : ∀ i ∈ R, ∃ j ∈ C, (i, j) ∈ M.vertices

/-- Construct a CNM by swapping two positive rows `r₁` and `r₂` preserving columnwise order. -/
def swapRowsCNM {n : ℕ} (M : CNM n) (r₁ r₂ : Fin n)
    (hr₁ : 0 < r₁.val) (hr₂ : 0 < r₂.val)
    (hord : ∀ i₁ i₂ j : Fin n, (i₁, j) ∈ M.vertices → (i₂, j) ∈ M.vertices →
      i₁ < i₂ → Equiv.swap r₁ r₂ i₁ < Equiv.swap r₁ r₂ i₂) : CNM n :=
  let σ := Equiv.swap r₁ r₂
  let emb : Fin n × Fin n ↪ Fin n × Fin n :=
    ⟨fun p ↦ (σ p.1, p.2), fun _ _ h ↦ Prod.ext (σ.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  let verts := M.vertices.map emb
  have hmem := mem_map_swap_fst M.vertices r₁ r₂
  have hord_iff : ∀ i₁ i₂ j : Fin n, (i₁, j) ∈ verts → (i₂, j) ∈ verts →
      (i₁ < i₂ ↔ σ i₁ < σ i₂) := fun i₁ i₂ j hi₁ hi₂ ↦ by
    have hm₁ := (hmem i₁ j).mp hi₁
    have hm₂ := (hmem i₂ j).mp hi₂
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ by
      simpa only [σ, Equiv.swap_apply_self] using hord (σ i₁) (σ i₂) j hm₁ hm₂ hlt⟩
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt' | heq
    · have hlt'' := hord (σ i₂) (σ i₁) j hm₂ hm₁ hlt'
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at hlt''
      exact lt_asymm hlt hlt''
    · exact lt_irrefl i₁ (hlt.trans_eq (σ.injective heq))
  have hrow_map : ∀ i : Fin n, ∀ P : Fin n → Prop,
      (∃ q ∈ verts, q.1 = i ∧ P q.2) ↔ (∃ q ∈ M.vertices, q.1 = σ i ∧ P q.2) := fun i P ↦
    ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨(σ q.1, q.2), (hmem q.1 q.2).mp hq, congrArg σ h1, h2⟩,
     fun ⟨q, hq, h1, h2⟩ ↦ ⟨(σ q.1, q.2), (hmem (σ q.1) q.2).mpr
       (by simpa only [σ, Equiv.swap_apply_self] using hq),
       by rw [h1]; exact Equiv.swap_apply_self r₁ r₂ i, h2⟩⟩
  have hcol_map : ∀ p ∈ verts, ∀ R : Fin n → Fin n → Prop,
      (∀ a b, (a, p.2) ∈ verts → (b, p.2) ∈ verts → (R a b ↔ R (σ a) (σ b))) →
      ((∃ q ∈ verts, q.2 = p.2 ∧ R q.1 p.1) ↔
        (∃ q ∈ M.vertices, q.2 = p.2 ∧ R q.1 (σ p.1))) := fun p hp R hR ↦
    ⟨fun ⟨q, hq, h2, h1⟩ ↦ ⟨(σ q.1, q.2), (hmem q.1 q.2).mp hq, h2,
        (hR q.1 p.1 (h2 ▸ hq) hp).mp h1⟩,
     fun ⟨q, hq, h2, h1⟩ ↦ by
       have hq' := (hmem (σ q.1) q.2).mpr (by simpa only [σ, Equiv.swap_apply_self] using hq)
       refine ⟨(σ q.1, q.2), hq', h2, ?_⟩
       rw [hR (σ q.1) p.1 (h2 ▸ hq') hp]
       simpa only [σ, Equiv.swap_apply_self] using h1⟩
  have hroot0 : σ ⟨0, M.pos⟩ = ⟨0, M.pos⟩ := swap_apply_zero_of_pos M.pos hr₁ hr₂
  { pos := M.pos
    vertices := verts
    root_mem := (hmem ⟨0, M.pos⟩ ⟨0, M.pos⟩).mpr (by rw [hroot0]; exact M.root_mem)
    nonAmbiguous := fun p hp hne ↦ by
      have hneM : (σ p.1, p.2) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦
        hne (Prod.ext (σ.injective (hroot0.symm ▸ (Prod.mk.inj heq).1).symm).symm
          (Prod.mk.inj heq).2)
      rw [hrow_map p.1 (fun x ↦ x < p.2),
        hcol_map p hp (· < ·) (fun a b ha hb ↦ hord_iff a b p.2 ha hb)]
      exact M.nonAmbiguous (σ p.1, p.2) ((hmem p.1 p.2).mp hp) hneM
    complete := fun p hp ↦ by
      rw [hrow_map p.1 (fun x ↦ p.2 < x),
        hcol_map p hp (fun a b ↦ b < a) (fun a b ha hb ↦ hord_iff b a p.2 hb ha)]
      exact M.complete (σ p.1, p.2) ((hmem p.1 p.2).mp hp)
    row_nonempty := fun i ↦ by
      obtain ⟨j, hj⟩ := M.row_nonempty (σ i)
      exact ⟨j, (hmem i j).mpr hj⟩
    col_nonempty := fun j ↦ by
      obtain ⟨i, hi⟩ := M.col_nonempty j
      exact ⟨σ i, (hmem (σ i) j).mpr (by simpa only [σ, Equiv.swap_apply_self] using hi)⟩ }

@[simp]
theorem mem_swapRowsCNM_iff {n : ℕ} (M : CNM n) (r₁ r₂ : Fin n)
    (hr₁ : 0 < r₁.val) (hr₂ : 0 < r₂.val)
    (hord : ∀ i₁ i₂ j : Fin n, (i₁, j) ∈ M.vertices → (i₂, j) ∈ M.vertices →
      i₁ < i₂ → Equiv.swap r₁ r₂ i₁ < Equiv.swap r₁ r₂ i₂) (i j : Fin n) :
    (i, j) ∈ (swapRowsCNM M r₁ r₂ hr₁ hr₂ hord).vertices ↔
      (Equiv.swap r₁ r₂ i, j) ∈ M.vertices := by
  rw [swapRowsCNM]
  exact mem_map_swap_fst M.vertices r₁ r₂ i j

/-- Swap two adjacent positive rows `r₁` and `r₂ = r₁ + 1` sharing no occupied column. -/
def adjRowSwapCNM {n : ℕ} (M : CNM n) (r₁ r₂ : Fin n) (hr₁ : 0 < r₁.val)
    (hadj : r₁.val + 1 = r₂.val)
    (hdisj : ∀ j : Fin n, ¬ ((r₁, j) ∈ M.vertices ∧ (r₂, j) ∈ M.vertices)) : CNM n :=
  swapRowsCNM M r₁ r₂ hr₁ (by omega) fun _ _ j hi₁ hi₂ hlt ↦
    swap_adj_lt_iff hadj hlt fun ⟨h1, h2⟩ ↦ hdisj j ⟨h1 ▸ hi₁, h2 ▸ hi₂⟩

@[simp]
theorem mem_adjRowSwapCNM_iff {n : ℕ} (M : CNM n) (r₁ r₂ : Fin n) (hr₁ : 0 < r₁.val)
    (hadj : r₁.val + 1 = r₂.val)
    (hdisj : ∀ j : Fin n, ¬ ((r₁, j) ∈ M.vertices ∧ (r₂, j) ∈ M.vertices)) (i j : Fin n) :
    (i, j) ∈ (adjRowSwapCNM M r₁ r₂ hr₁ hadj hdisj).vertices ↔
      (Equiv.swap r₁ r₂ i, j) ∈ M.vertices := by
  let _ := M.vertices
  rw [adjRowSwapCNM, mem_swapRowsCNM_iff]

/-- Swap two adjacent positive columns `c₁` and `c₂ = c₁ + 1` sharing no occupied row. -/
def adjColSwapCNM {n : ℕ} (M : CNM n) (c₁ c₂ : Fin n) (hc₁ : 0 < c₁.val)
    (hadj : c₁.val + 1 = c₂.val)
    (hdisj : ∀ i : Fin n, ¬ ((i, c₁) ∈ M.vertices ∧ (i, c₂) ∈ M.vertices)) : CNM n :=
  (adjRowSwapCNM M.transpose c₁ c₂ hc₁ hadj fun i ⟨h1, h2⟩ ↦
    hdisj i ⟨(mem_transpose_iff M c₁ i).mp h1, (mem_transpose_iff M c₂ i).mp h2⟩).transpose

@[simp]
theorem mem_adjColSwapCNM_iff {n : ℕ} (M : CNM n) (c₁ c₂ : Fin n) (hc₁ : 0 < c₁.val)
    (hadj : c₁.val + 1 = c₂.val)
    (hdisj : ∀ i : Fin n, ¬ ((i, c₁) ∈ M.vertices ∧ (i, c₂) ∈ M.vertices)) (i j : Fin n) :
    (i, j) ∈ (adjColSwapCNM M c₁ c₂ hc₁ hadj hdisj).vertices ↔
      (i, Equiv.swap c₁ c₂ j) ∈ M.vertices := by
  rw [adjColSwapCNM, mem_transpose_iff, mem_adjRowSwapCNM_iff, mem_transpose_iff]

theorem adjColSwapCNM_perm {n : ℕ} (M : CNM n) (c₁ c₂ : Fin n) (hc₁ : 0 < c₁.val)
    (hadj : c₁.val + 1 = c₂.val)
    (hdisj : ∀ i : Fin n, ¬ ((i, c₁) ∈ M.vertices ∧ (i, c₂) ∈ M.vertices)) (i : Fin n) :
    (adjColSwapCNM M c₁ c₂ hc₁ hadj hdisj).perm i = Equiv.swap c₁ c₂ (M.perm i) := by
  let M' := adjColSwapCNM M c₁ c₂ hc₁ hadj hdisj
  change M'.perm i = Equiv.swap c₁ c₂ (M.perm i)
  rw [← isLeaf_iff_perm_eq]
  have hmem : (i, Equiv.swap c₁ c₂ (M.perm i)) ∈ M'.vertices := by
    rw [mem_adjColSwapCNM_iff, Equiv.swap_apply_self]
    exact M.perm_mem_vertices i
  rw [M'.isLeaf_iff_rightmost hmem]
  intro q hq hq1
  dsimp only at hq1
  have hqM : (i, Equiv.swap c₁ c₂ q.2) ∈ M.vertices :=
    hq1 ▸ (mem_adjColSwapCNM_iff M c₁ c₂ hc₁ hadj hdisj q.1 q.2).mp hq
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hne : ¬ (Equiv.swap c₁ c₂ (M.perm i) = c₁ ∧ q.2 = c₂) := fun ⟨h1, h2⟩ ↦ by
    have h1' : M.perm i = c₂ := by
      simpa [Equiv.swap_apply_self] using congrArg (Equiv.swap c₁ c₂) h1
    exact hdisj i
      ⟨(by simp [h2] : Equiv.swap c₁ c₂ q.2 = c₁) ▸ hqM, h1' ▸ M.perm_mem_vertices i⟩
  have hflip := swap_adj_lt_iff hadj hlt' hne
  rw [Equiv.swap_apply_self] at hflip
  exact not_le_of_gt hflip (M.le_perm_of_mem hqM)

end Helpers

end CNM

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
