module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Barcucci, Antonio Bernini, Stefano
   Bilotta, Renzo Pinzani, "A Construction for Variable Dimension Strong Non-Overlapping
   Matrices", arXiv:2204.09365, https://arxiv.org/abs/2204.09365, DOI:
   https://doi.org/10.4204/EPTCS.386.4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.NonOverlapping
public import Papers.arxiv_2204_09365.Overlapping

/-!
# Construction of Variable-Dimension Strong Non-Overlapping Matrices

Row-word construction of variable-dimension strong non-overlapping matrix sets from strong
non-overlapping sets of finite words (`arXiv:2204.09365`, Section 3):

1. **Unequal-width non-overlap and unconstrained vertical overlap modes
   (`isStrongNonOverlapping_of_col_ne`, `isOverlapping_of_row_submatrix`,
   `isOverlapping_of_row_prefix_suffix`)**:
   matrices with different column counts over a strong non-overlapping word set cannot overlap,
   whereas equal-width matrices without top/bottom row constraints can overlap vertically either by
   contiguous row containment or by top/bottom row prefix-suffix matching.
2. **Fixed- and variable-dimension matrix constructions (`fixedDimMatrices`, `varDimMatrices`,
   `fixedDimMatricesFinset`, `varDimMatricesFinset`)**:
   matrices with designated distinct top and bottom rows `T s ≠ B s` in `V s` excluded from all
   strict inner rows, in both `Set` and computable `Finset` forms.
3. **Strong non-overlapping theorem and sharpness (`rowWord_overlap_cases_of_windowOverlaps`,
   `isStrongNonOverlappingSet_varDimMatrices`, `isStrongNonOverlappingSet_varDimMatrices_of_le`,
   `isStrongNonOverlappingSet_fixedDimMatrices`,
   `exists_isNonOverlappingSet_not_isStrongNonOverlappingSet_varDimMatrices`)**:
   row-by-row factorization of any overlapping block into infix or prefix-suffix word overlaps,
   proof that `varDimMatrices` is a strong non-overlapping set of variable-dimension matrices,
   specialization to uniform-length plain non-overlapping word sets, and counterexample showing
   plain non-overlapping variable-length word sets do not suffice.

## Main declarations

- `Papers.arxiv_2204_09365.isStrongNonOverlapping_of_col_ne`,
  `Papers.arxiv_2204_09365.isOverlapping_of_row_submatrix`,
  `Papers.arxiv_2204_09365.isOverlapping_of_row_prefix_suffix`.
- `Papers.arxiv_2204_09365.fixedDimMatrices`, `Papers.arxiv_2204_09365.varDimMatrices`,
  `Papers.arxiv_2204_09365.fixedDimMatricesFinset`,
  `Papers.arxiv_2204_09365.varDimMatricesFinset`.
- `Papers.arxiv_2204_09365.rowWord_overlap_cases_of_windowOverlaps`,
  `Papers.arxiv_2204_09365.isStrongNonOverlappingSet_varDimMatrices`,
  `Papers.arxiv_2204_09365.isStrongNonOverlappingSet_varDimMatrices_of_le`,
  `Papers.arxiv_2204_09365.isStrongNonOverlappingSet_coe_varDimMatricesFinset`,
  `Papers.arxiv_2204_09365.isStrongNonOverlappingSet_fixedDimMatrices`,
  `exists_isNonOverlappingSet_not_isStrongNonOverlappingSet_varDimMatrices`.

## Source correspondence

Corresponds to Section 3 (`Construction of the set of matrices`, lines 381–593) of
`Revision_for_AFL_2023.tex` (`arXiv:2204.09365`):
- Distinct column counts preclude overlap (lines 409–410): `isStrongNonOverlapping_of_col_ne`.
- Same-width vertical overlap modes without top/bottom constraints (lines 412–474):
  `isOverlapping_of_row_submatrix`, `isOverlapping_of_row_prefix_suffix`.
- Def.  (lines 475–552): `fixedDimMatrices`, `varDimMatrices`,
  `fixedDimMatricesFinset`, `varDimMatricesFinset`.
- Prop.  and row-factorization proof (lines 557–585):
  `rowWord_overlap_cases_of_windowOverlaps`, `isStrongNonOverlappingSet_varDimMatrices`,
  `isStrongNonOverlappingSet_varDimMatrices_of_le`,
  `isStrongNonOverlappingSet_coe_varDimMatricesFinset`.
- Post-proof remarks on plain vs strong non-overlapping word sets and equal-length strings
  (lines 589–593):
  `exists_isNonOverlappingSet_not_isStrongNonOverlappingSet_varDimMatrices`,
  `isStrongNonOverlappingSet_fixedDimMatrices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_09365

section UnequalColumnsAndVerticalModes
variable {m₁ m₂ s t ℓ : ℕ} {α : Type*}

/-- Two matrices whose row words belong to a strong non-overlapping word set `W` and that have
different column counts (`s ≠ t`) are strong non-overlapping. -/
theorem isStrongNonOverlapping_of_col_ne {W : Set (List α)}
    {C : Matrix (Fin m₁) (Fin s) α} {D : Matrix (Fin m₂) (Fin t) α}
    (hW : List.IsStrongNonOverlappingSet W)
    (hC : ∀ i, rowWord C i ∈ W) (hD : ∀ j, rowWord D j ∈ W) (hst : s ≠ t) :
    IsStrongNonOverlapping C D := by
  rw [isStrongNonOverlapping_iff, isOverlapping_iff_exists_window]
  rintro ⟨r₀, r₁, c₀, c₁, r₀', r₁', c₀', c₁', hw⟩
  have hw' := hw
  rw [windowOverlaps_def] at hw'
  rcases hw' with ⟨hr₀, hr₁, hc₀, hc₁, hr₀', hr₁', hc₀', hc₁', _, heqw, _, _, hl, hr, _⟩
  have hi : r₀ < m₁ := by omega
  have hj : r₀' < m₂ := by omega
  have hslice := hw.take_drop_rowWord_eq (dr := 0) (by omega) hi hj
  simp only [Nat.add_zero] at hslice
  have hstrong := hW _ (hC ⟨r₀, hi⟩) _ (hD ⟨r₀', hj⟩)
  have hrig := List.eq_of_isStrongNonOverlapping_slice_overlap hstrong hc₀
    (by simpa using hc₁) hc₀' (by simpa using hc₁') heqw hslice hl (by simpa using hr)
  have hlen := congrArg List.length hrig.2.2.2.2
  simp only [length_rowWord] at hlen
  exact hst hlen

/-- Same-width vertical containment overlap: if a nonempty `m₂ × s` matrix `D` with `0 < s`
appears as `m₂` consecutive rows starting at `r₀` in `C`, then `C` and `D` overlap. -/
theorem isOverlapping_of_row_submatrix
    {C : Matrix (Fin m₁) (Fin s) α} {D : Matrix (Fin m₂) (Fin s) α}
    (hm₂ : 0 < m₂) (hs : 0 < s) {r₀ : ℕ} (hr : r₀ + m₂ ≤ m₁)
    (hrows : ∀ r : Fin m₂, C ⟨r₀ + r.1, by omega⟩ = D r) :
    IsOverlapping C D :=
  isOverlapping_of_submatrix hm₂ hs hr (c₀ := 0) (by omega) fun r c ↦ by
    have hc_eq : (⟨0 + c.1, by omega⟩ : Fin s) = c := Fin.ext (Nat.zero_add c.1)
    rw [hc_eq]
    exact congr_fun (hrows r) c

/-- Same-width vertical prefix-suffix overlap: if the last `ℓ` rows (`0 < ℓ`) of `C` equal the
first `ℓ` rows of `D` (with `0 < s`), then `C` and `D` overlap. -/
theorem isOverlapping_of_row_prefix_suffix
    {C : Matrix (Fin m₁) (Fin s) α} {D : Matrix (Fin m₂) (Fin s) α}
    (hℓ : 0 < ℓ) (hm₁ : ℓ ≤ m₁) (hm₂ : ℓ ≤ m₂) (hs : 0 < s)
    (hrows : ∀ k : Fin ℓ, C ⟨m₁ - ℓ + k.1, by omega⟩ = D ⟨k.1, by omega⟩) :
    IsOverlapping C D := by
  rw [isOverlapping_iff_exists_window]
  refine ⟨m₁ - ℓ, m₁, 0, s, 0, ℓ, 0, s, ?_⟩
  rw [windowOverlaps_def]
  refine ⟨by omega, le_rfl, hs, le_rfl, hℓ, hm₂, hs, le_rfl, by omega, rfl,
    Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun dr dc hdr hdc hdr' hdc' hdr_lt _ ↦ ?_⟩
  have h1 : (⟨0 + dc, hdc⟩ : Fin s) = ⟨dc, by omega⟩ := Fin.ext (Nat.zero_add dc)
  have h2 : (⟨0 + dr, hdr'⟩ : Fin m₂) = ⟨dr, by omega⟩ := Fin.ext (Nat.zero_add dr)
  rw [h1, h2]
  exact congr_fun (hrows ⟨dr, by omega⟩) ⟨dc, by omega⟩

end UnequalColumnsAndVerticalModes

section MatrixConstruction
variable {α : Type*}

/-- Fixed-dimension matrix slice constructed from a word set `V`, top row `T`, and bottom row `B`:
the set of `h × s` matrices (`2 ≤ h`) with top row `T ∈ V`, bottom row `B ∈ V` (`T ≠ B`), and
strict inner rows in `V \ {T, B}`. -/
def fixedDimMatrices (V : Set (List α)) (T B : List α) (h s : ℕ) :
    Set (Matrix (Fin h) (Fin s) α) :=
  {M | ∃ hh : 2 ≤ h, T ∈ V ∧ B ∈ V ∧ T ≠ B ∧
    rowWord M ⟨0, by omega⟩ = T ∧ rowWord M ⟨h - 1, by omega⟩ = B ∧
    ∀ j : Fin h, 0 < j.1 → j.1 < h - 1 →
      rowWord M j ∈ V ∧ rowWord M j ≠ T ∧ rowWord M j ≠ B}

lemma fixedDimMatrices_def (V : Set (List α)) (T B : List α) (h s : ℕ) :
    fixedDimMatrices V T B h s =
      {M | ∃ hh : 2 ≤ h, T ∈ V ∧ B ∈ V ∧ T ≠ B ∧
        rowWord M ⟨0, by omega⟩ = T ∧ rowWord M ⟨h - 1, by omega⟩ = B ∧
        ∀ j : Fin h, 0 < j.1 → j.1 < h - 1 →
          rowWord M j ∈ V ∧ rowWord M j ≠ T ∧ rowWord M j ≠ B} := by rfl

@[simp, grind =] theorem mem_fixedDimMatrices_iff {V : Set (List α)} {T B : List α} {h s : ℕ}
    {M : Matrix (Fin h) (Fin s) α} :
    M ∈ fixedDimMatrices V T B h s ↔
      ∃ hh : 2 ≤ h, T ∈ V ∧ B ∈ V ∧ T ≠ B ∧
        rowWord M ⟨0, by omega⟩ = T ∧ rowWord M ⟨h - 1, by omega⟩ = B ∧
        ∀ j : Fin h, 0 < j.1 → j.1 < h - 1 →
          rowWord M j ∈ V ∧ rowWord M j ≠ T ∧ rowWord M j ≠ B := by rfl

/-- Every row word of a matrix in `fixedDimMatrices V T B h s` belongs to `V`. -/
theorem rowWord_mem_of_mem_fixedDimMatrices {V : Set (List α)} {T B : List α} {h s : ℕ}
    {M : Matrix (Fin h) (Fin s) α} (hM : M ∈ fixedDimMatrices V T B h s) (i : Fin h) :
    rowWord M i ∈ V := by
  rcases hM with ⟨hh, hT, hB, _, htop, hbot, hinner⟩
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, htop]
    exact hT
  · by_cases hilast : i.1 = h - 1
    · have hi_eq : i = ⟨h - 1, by omega⟩ := Fin.ext hilast
      rw [hi_eq, hbot]
      exact hB
    · exact (hinner i (by omega) (by omega)).1

private lemma rowWord_eq_top_iff_of_mem_fixedDimMatrices {V : Set (List α)} {T B : List α}
    {h s : ℕ} {M : Matrix (Fin h) (Fin s) α}
    (hM : M ∈ fixedDimMatrices V T B h s) (j : Fin h) :
    rowWord M j = T ↔ j.1 = 0 := by
  rcases hM with ⟨hh, _, _, hTB, htop, hbot, hinner⟩
  constructor
  · intro hjT
    by_contra hj0
    by_cases hjlast : j.1 = h - 1
    · have hj_eq : j = ⟨h - 1, by omega⟩ := Fin.ext hjlast
      rw [hj_eq, hbot] at hjT
      exact hTB hjT.symm
    · exact (hinner j (by omega) (by omega)).2.1 hjT
  · intro hj0
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq, htop]

private lemma rowWord_eq_bottom_iff_of_mem_fixedDimMatrices {V : Set (List α)} {T B : List α}
    {h s : ℕ} {M : Matrix (Fin h) (Fin s) α}
    (hM : M ∈ fixedDimMatrices V T B h s) (j : Fin h) :
    rowWord M j = B ↔ j.1 = h - 1 := by
  rcases hM with ⟨hh, _, _, hTB, htop, hbot, hinner⟩
  constructor
  · intro hjB
    by_contra hjlast
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, htop] at hjB
      exact hTB hjB
    · exact (hinner j (by omega) (by omega)).2.2 hjB
  · intro hjlast
    have hj_eq : j = ⟨h - 1, by omega⟩ := Fin.ext hjlast
    rw [hj_eq, hbot]

/-- Variable-dimension matrix set constructed from width-indexed word sets `V s` and designated
top and bottom rows `T s`, `B s` over heights `2 ≤ h ≤ m` and widths `s₀ ≤ s ≤ n`. -/
def varDimMatrices (V : ℕ → Set (List α)) (T B : ℕ → List α) (s₀ m n : ℕ) :
    Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α) :=
  {x | x.1.1 ≤ m ∧ s₀ ≤ x.1.2 ∧ x.1.2 ≤ n ∧
    x.2 ∈ fixedDimMatrices (V x.1.2) (T x.1.2) (B x.1.2) x.1.1 x.1.2}

lemma varDimMatrices_def (V : ℕ → Set (List α)) (T B : ℕ → List α) (s₀ m n : ℕ) :
    varDimMatrices V T B s₀ m n =
      {x | x.1.1 ≤ m ∧ s₀ ≤ x.1.2 ∧ x.1.2 ≤ n ∧
        x.2 ∈ fixedDimMatrices (V x.1.2) (T x.1.2) (B x.1.2) x.1.1 x.1.2} := by rfl

@[simp, grind =] theorem mem_varDimMatrices_iff {V : ℕ → Set (List α)} {T B : ℕ → List α}
    {s₀ m n : ℕ} {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α} :
    x ∈ varDimMatrices V T B s₀ m n ↔
      x.1.1 ≤ m ∧ s₀ ≤ x.1.2 ∧ x.1.2 ≤ n ∧
        x.2 ∈ fixedDimMatrices (V x.1.2) (T x.1.2) (B x.1.2) x.1.1 x.1.2 := by rfl

section FinsetConstruction
variable [DecidableEq α]

/-- Computable `Finset` of `h × s` matrices constructed from a finite word set `V`, top row `T`,
and bottom row `B` (`2 ≤ h`, `T ∈ V`, `B ∈ V`, `T ≠ B`, and inner rows in `V \ {T, B}`). -/
@[expose]
def fixedDimMatricesFinset (V : Finset (List α)) (T B : List α) (h s : ℕ) :
    Finset (Matrix (Fin h) (Fin s) α) :=
  let Vs := V.filter fun w ↦ w.length = s
  let inner := (Vs.erase T).erase B
  if hcond : 2 ≤ h ∧ T ∈ Vs ∧ B ∈ Vs ∧ T ≠ B then
    let toMat : (Fin (h - 2) → {w // w ∈ inner}) → Matrix (Fin h) (Fin s) α := fun g ↦
      ofRowWords
        (fun i : Fin h ↦
          if hi0 : i.1 = 0 then T
          else if hi : i.1 < h - 1 then (g ⟨i.1 - 1, by omega⟩).1
          else B)
        (fun i ↦ by
          split_ifs with hi0 hi
          · exact (Finset.mem_filter.mp hcond.2.1).2
          · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (g ⟨i.1 - 1, by omega⟩).2))).2
          · exact (Finset.mem_filter.mp hcond.2.2.1).2)
    have hInj : Function.Injective toMat := fun g₁ g₂ heq ↦ by
      funext k
      apply Subtype.ext
      have hh : 2 ≤ h := hcond.1
      have hi : k.1 + 1 < h := by omega
      have hrow := congrArg (fun M ↦ rowWord M ⟨k.1 + 1, hi⟩) heq
      dsimp only [toMat] at hrow
      simp only [rowWord_ofRowWords, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte] at hrow
      have hklt : k.1 + 1 < h - 1 := by omega
      have hfin : (⟨k.1 + 1 - 1, by omega⟩ : Fin (h - 2)) = k :=
        Fin.ext (Nat.add_sub_cancel k.1 1)
      simp only [hklt, ↓reduceDIte, hfin] at hrow
      exact hrow
    (Fintype.piFinset fun _ : Fin (h - 2) ↦ inner.attach).map ⟨toMat, hInj⟩
  else ∅

/-- Coercing `fixedDimMatricesFinset V T B h s` to `Set` recovers `fixedDimMatrices`. -/
@[simp, grind =] theorem coe_fixedDimMatricesFinset (V : Finset (List α))
    (T B : List α) (h s : ℕ) :
    (fixedDimMatricesFinset V T B h s : Set (Matrix (Fin h) (Fin s) α)) =
      fixedDimMatrices (V : Set (List α)) T B h s := by
  ext M
  rw [Finset.mem_coe, mem_fixedDimMatrices_iff]
  dsimp only [fixedDimMatricesFinset]
  split_ifs with hcond
  · rw [Finset.mem_map]
    rcases hcond with ⟨hh, hTVs, hBVs, hTB⟩
    have hT : T ∈ V := (Finset.mem_filter.mp hTVs).1
    have hB : B ∈ V := (Finset.mem_filter.mp hBVs).1
    constructor
    · rintro ⟨g, _, hM⟩
      erw [Function.Embedding.coeFn_mk] at hM
      subst hM
      refine ⟨hh, hT, hB, hTB, ?_, ?_, fun j hj0 hjlast ↦ ?_⟩
      · rw [rowWord_ofRowWords]
        dsimp only
        simp only [↓reduceDIte]
      · have hne : h - 1 ≠ 0 := by omega
        have hlt : ¬ (h - 1 < h - 1) := lt_irrefl _
        rw [rowWord_ofRowWords]
        dsimp only
        simp only [hne, hlt, ↓reduceDIte]
      · have hjne : j.1 ≠ 0 := by omega
        rw [rowWord_ofRowWords]
        simp only [hjne, hjlast, ↓reduceDIte]
        have hmem := (g ⟨j.1 - 1, by omega⟩).2
        have hmem1 := Finset.mem_erase.mp hmem
        have hmem2 := Finset.mem_erase.mp hmem1.2
        exact ⟨(Finset.mem_filter.mp hmem2.2).1, hmem2.1, hmem1.1⟩
    · rintro ⟨_, _, _, _, htop, hbot, hinner⟩
      refine ⟨fun k ↦ ⟨rowWord M ⟨k.1 + 1, by omega⟩, ?_⟩,
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_attach _ _, ?_⟩
      · have hk := hinner ⟨k.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact Finset.mem_erase.mpr ⟨hk.2.2, Finset.mem_erase.mpr
          ⟨hk.2.1, Finset.mem_filter.mpr ⟨hk.1, length_rowWord M _⟩⟩⟩
      · erw [Function.Embedding.coeFn_mk]
        apply eq_of_forall_rowWord_eq
        intro i
        rw [rowWord_ofRowWords]
        split_ifs with hi0 hilast
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq, htop]
        · dsimp only
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · have hi_eq : i = ⟨h - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi_eq, hbot]
  · constructor
    · intro hmem
      exact absurd hmem (Finset.notMem_empty M)
    · rintro ⟨hh, hT, hB, hTB, htop, hbot, _⟩
      have hTlen : T.length = s := by rw [← htop, length_rowWord]
      have hBlen : B.length = s := by rw [← hbot, length_rowWord]
      exact False.elim (hcond ⟨hh, Finset.mem_filter.mpr ⟨hT, hTlen⟩,
        Finset.mem_filter.mpr ⟨hB, hBlen⟩, hTB⟩)

@[simp, grind =] theorem mem_fixedDimMatricesFinset_iff {V : Finset (List α)} {T B : List α}
    {h s : ℕ} {M : Matrix (Fin h) (Fin s) α} :
    M ∈ fixedDimMatricesFinset V T B h s ↔ M ∈ fixedDimMatrices (V : Set (List α)) T B h s := by
  rw [← Finset.mem_coe, coe_fixedDimMatricesFinset]

/-- Computable `Finset` of variable-dimension matrices across heights `2 ≤ h ≤ m` and widths
`s₀ ≤ s ≤ n`. -/
@[expose]
def varDimMatricesFinset (V : ℕ → Finset (List α)) (T B : ℕ → List α) (s₀ m n : ℕ) :
    Finset (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α) :=
  (Finset.Icc 2 m ×ˢ Finset.Icc s₀ n).sigma fun d ↦
    fixedDimMatricesFinset (V d.2) (T d.2) (B d.2) d.1 d.2

lemma varDimMatricesFinset_def (V : ℕ → Finset (List α)) (T B : ℕ → List α) (s₀ m n : ℕ) :
    varDimMatricesFinset V T B s₀ m n =
      (Finset.Icc 2 m ×ˢ Finset.Icc s₀ n).sigma fun d ↦
        fixedDimMatricesFinset (V d.2) (T d.2) (B d.2) d.1 d.2 := rfl

/-- Coercing `varDimMatricesFinset V T B s₀ m n` to `Set` recovers `varDimMatrices`. -/
@[simp, grind =] theorem coe_varDimMatricesFinset (V : ℕ → Finset (List α))
    (T B : ℕ → List α) (s₀ m n : ℕ) :
    (varDimMatricesFinset V T B s₀ m n : Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α)) =
      varDimMatrices (fun s ↦ (V s : Set (List α))) T B s₀ m n := by
  ext x
  rw [Finset.mem_coe, varDimMatricesFinset, Finset.mem_sigma, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, mem_fixedDimMatricesFinset_iff, mem_varDimMatrices_iff]
  constructor
  · rintro ⟨⟨⟨_, hhm⟩, hs₀, hsn⟩, hM⟩
    exact ⟨hhm, hs₀, hsn, hM⟩
  · rintro ⟨hhm, hs₀, hsn, hM⟩
    rcases hM with ⟨hh, hrest⟩
    exact ⟨⟨⟨hh, hhm⟩, hs₀, hsn⟩, ⟨hh, hrest⟩⟩

@[simp, grind =] theorem mem_varDimMatricesFinset_iff {V : ℕ → Finset (List α)}
    {T B : ℕ → List α} {s₀ m n : ℕ} {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α} :
    x ∈ varDimMatricesFinset V T B s₀ m n ↔
      x ∈ varDimMatrices (fun s ↦ (V s : Set (List α))) T B s₀ m n := by
  rw [← Finset.mem_coe, coe_varDimMatricesFinset]

end FinsetConstruction
end MatrixConstruction

section StrongNonOverlappingTheorem
variable {α : Type*}

private lemma list_eq_take_append_slice_append_drop {w : List α} {c₀ c₁ : ℕ}
    (hc₀ : c₀ ≤ c₁) :
    w = w.take c₀ ++ ((w.drop c₀).take (c₁ - c₀)) ++ w.drop c₁ := by
  have hdrop : w.drop c₀ = (w.drop c₀).take (c₁ - c₀) ++ w.drop c₁ := by
    have h1 := List.take_append_drop (c₁ - c₀) (w.drop c₀)
    rw [List.drop_drop, show c₀ + (c₁ - c₀) = c₁ by omega] at h1
    exact h1.symm
  rw [List.append_assoc, ← hdrop, List.take_append_drop]

/-- Row-by-row factorization of any overlapping matrix window: for every row offset
`dr < r₁ - r₀`, the shared nonempty row slice `e` decomposes the corresponding rows `rowC` of `C`
and `rowD` of `D` into one of three configurations:
1. one row equals `e` and the other has the form `u ++ e ++ v`;
2. `rowC = u ++ e` and `rowD = e ++ v` with `u ≠ []` and `v ≠ []`;
3. `rowC = e ++ v` and `rowD = u ++ e` with `u ≠ []` and `v ≠ []`. -/
theorem rowWord_overlap_cases_of_windowOverlaps {m₁ m₂ s₁ s₂ : ℕ}
    {C : Matrix (Fin m₁) (Fin s₁) α} {D : Matrix (Fin m₂) (Fin s₂) α}
    {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ}
    (hw : WindowOverlaps C D r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁')
    {dr : ℕ} (hdr_lt : dr < r₁ - r₀) (hdr : r₀ + dr < m₁) (hdr' : r₀' + dr < m₂) :
    let e := ((rowWord C ⟨r₀ + dr, hdr⟩).drop c₀).take (c₁ - c₀)
    let rowC := rowWord C ⟨r₀ + dr, hdr⟩
    let rowD := rowWord D ⟨r₀' + dr, hdr'⟩
    e ≠ [] ∧
      ((∃ u v : List α, (rowC = u ++ e ++ v ∧ rowD = e) ∨ (rowD = u ++ e ++ v ∧ rowC = e)) ∨
       (∃ u v : List α, u ≠ [] ∧ v ≠ [] ∧ rowC = u ++ e ∧ rowD = e ++ v) ∨
       (∃ u v : List α, u ≠ [] ∧ v ≠ [] ∧ rowC = e ++ v ∧ rowD = u ++ e)) := by
  have hw_slice := hw.take_drop_rowWord_eq hdr_lt hdr hdr'
  rw [windowOverlaps_def] at hw
  rcases hw with ⟨_, _, hc₀, hc₁, _, _, hc₀', hc₁', _, _, _, _, hl, hr, _⟩
  dsimp only
  have he_len : (((rowWord C ⟨r₀ + dr, hdr⟩).drop c₀).take (c₁ - c₀)).length = c₁ - c₀ := by
    rw [List.length_take, List.length_drop, length_rowWord]
    omega
  have he_ne : ((rowWord C ⟨r₀ + dr, hdr⟩).drop c₀).take (c₁ - c₀) ≠ [] :=
    List.ne_nil_of_length_pos (by omega)
  refine ⟨he_ne, ?_⟩
  have hC_dec := list_eq_take_append_slice_append_drop (w := rowWord C ⟨r₀ + dr, hdr⟩)
    (c₁ := c₁) hc₀.le
  have hD_dec := list_eq_take_append_slice_append_drop (w := rowWord D ⟨r₀' + dr, hdr'⟩)
    (c₁ := c₁') hc₀'.le
  rw [← hw_slice] at hD_dec
  have hdropC_end : (rowWord C ⟨r₀ + dr, hdr⟩).drop s₁ = [] :=
    List.drop_eq_nil_of_le (by rw [length_rowWord])
  have hdropD_end : (rowWord D ⟨r₀' + dr, hdr'⟩).drop s₂ = [] :=
    List.drop_eq_nil_of_le (by rw [length_rowWord])
  by_cases hc₀_z : c₀ = 0
  · by_cases hc₁_s : c₁ = s₁
    · subst hc₀_z hc₁_s
      rw [List.take_zero, List.nil_append, hdropC_end, List.append_nil] at hC_dec
      exact Or.inl ⟨_, _, Or.inr ⟨hD_dec, hC_dec⟩⟩
    · have hc₁'_s : c₁' = s₂ := hr.resolve_left hc₁_s
      by_cases hc₀'_z : c₀' = 0
      · subst hc₀'_z hc₁'_s
        rw [List.take_zero, List.nil_append, hdropD_end, List.append_nil] at hD_dec
        exact Or.inl ⟨_, _, Or.inl ⟨hC_dec, hD_dec⟩⟩
      · subst hc₀_z hc₁'_s
        rw [List.take_zero, List.nil_append] at hC_dec
        rw [hdropD_end, List.append_nil] at hD_dec
        refine Or.inr (Or.inr ⟨(rowWord D ⟨r₀' + dr, hdr'⟩).take c₀',
          (rowWord C ⟨r₀ + dr, hdr⟩).drop c₁, ?_, ?_, hC_dec, hD_dec⟩)
        · exact List.ne_nil_of_length_pos (by rw [List.length_take, length_rowWord]; omega)
        · exact List.ne_nil_of_length_pos (by rw [List.length_drop, length_rowWord]; omega)
  · have hc₀'_z : c₀' = 0 := hl.resolve_left hc₀_z
    by_cases hc₁'_s : c₁' = s₂
    · subst hc₀'_z hc₁'_s
      rw [List.take_zero, List.nil_append, hdropD_end, List.append_nil] at hD_dec
      exact Or.inl ⟨_, _, Or.inl ⟨hC_dec, hD_dec⟩⟩
    · have hc₁_s : c₁ = s₁ := hr.resolve_right hc₁'_s
      subst hc₀'_z hc₁_s
      rw [hdropC_end, List.append_nil] at hC_dec
      rw [List.take_zero, List.nil_append] at hD_dec
      refine Or.inr (Or.inl ⟨(rowWord C ⟨r₀ + dr, hdr⟩).take c₀,
        (rowWord D ⟨r₀' + dr, hdr'⟩).drop c₁', ?_, ?_, hC_dec, hD_dec⟩)
      · exact List.ne_nil_of_length_pos (by rw [List.length_take, length_rowWord]; omega)
      · exact List.ne_nil_of_length_pos (by rw [List.length_drop, length_rowWord]; omega)

private lemma eq_and_full_window_of_windowOverlaps_varDimMatrices
    {V : ℕ → Set (List α)} {T B : ℕ → List α} {s₀ m n : ℕ}
    (hV : List.IsStrongNonOverlappingSet (⋃ s ∈ Set.Icc s₀ n, V s))
    {x y : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α}
    (hx : x ∈ varDimMatrices V T B s₀ m n) (hy : y ∈ varDimMatrices V T B s₀ m n)
    {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ}
    (hw : WindowOverlaps x.2 y.2 r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁') :
    x = y ∧ r₀ = 0 ∧ c₀ = 0 ∧ r₀' = 0 ∧ c₀' = 0 := by
  rcases x with ⟨⟨h₁, s₁⟩, C⟩
  rcases y with ⟨⟨h₂, s₂⟩, D⟩
  rw [mem_varDimMatrices_iff] at hx hy
  dsimp only at hx hy hw ⊢
  rcases hx with ⟨_, hs₀₁, hsn₁, hC⟩
  rcases hy with ⟨_, hs₀₂, hsn₂, hD⟩
  have hw_orig := hw
  rw [windowOverlaps_def] at hw
  rcases hw with ⟨hr₀, hr₁, hc₀, hc₁, hr₀', hr₁', hc₀', hc₁', heqh, heqw, ht, hb, hl, hr, _⟩
  have hW_C : ∀ i : Fin h₁, rowWord C i ∈ ⋃ s ∈ Set.Icc s₀ n, V s := fun i ↦
    Set.mem_biUnion ⟨hs₀₁, hsn₁⟩ (rowWord_mem_of_mem_fixedDimMatrices hC i)
  have hW_D : ∀ j : Fin h₂, rowWord D j ∈ ⋃ s ∈ Set.Icc s₀ n, V s := fun j ↦
    Set.mem_biUnion ⟨hs₀₂, hsn₂⟩ (rowWord_mem_of_mem_fixedDimMatrices hD j)
  have hrow_rig : ∀ (dr : ℕ) (hdr_lt : dr < r₁ - r₀),
      c₀ = 0 ∧ c₁ = s₁ ∧ c₀' = 0 ∧ c₁' = s₂ ∧
        rowWord C ⟨r₀ + dr, by omega⟩ = rowWord D ⟨r₀' + dr, by omega⟩ := by
    intro dr hdr_lt
    have hslice := hw_orig.take_drop_rowWord_eq hdr_lt (by omega) (by omega)
    have hstrong := hV _ (hW_C ⟨r₀ + dr, by omega⟩) _ (hW_D ⟨r₀' + dr, by omega⟩)
    simpa only [length_rowWord] using
      List.eq_of_isStrongNonOverlapping_slice_overlap hstrong hc₀
        (by simpa using hc₁) hc₀' (by simpa using hc₁') heqw hslice hl (by simpa using hr)
  obtain ⟨hc₀_eq, _, hc₀'_eq, _, hrow0⟩ := hrow_rig 0 (by omega)
  have hs_eq : s₁ = s₂ := by
    have hlen := congrArg List.length hrow0
    simpa only [length_rowWord] using hlen
  subst hs_eq
  have hr₀_both : r₀ = 0 ∧ r₀' = 0 := by
    simp only [Nat.add_zero] at hrow0
    rcases ht with rfl | rfl
    · have htopC : rowWord C ⟨0, by omega⟩ = T s₁ :=
        (rowWord_eq_top_iff_of_mem_fixedDimMatrices hC ⟨0, by omega⟩).mpr rfl
      have htopD : rowWord D ⟨r₀', by omega⟩ = T s₁ := hrow0.symm.trans htopC
      exact ⟨rfl, (rowWord_eq_top_iff_of_mem_fixedDimMatrices hD ⟨r₀', by omega⟩).mp htopD⟩
    · have htopD : rowWord D ⟨0, by omega⟩ = T s₁ :=
        (rowWord_eq_top_iff_of_mem_fixedDimMatrices hD ⟨0, by omega⟩).mpr rfl
      have htopC : rowWord C ⟨r₀, by omega⟩ = T s₁ := hrow0.trans htopD
      exact ⟨(rowWord_eq_top_iff_of_mem_fixedDimMatrices hC ⟨r₀, by omega⟩).mp htopC, rfl⟩
  rcases hr₀_both with ⟨rfl, rfl⟩
  have hr₁_eq : r₁ = r₁' := by omega
  subst hr₁_eq
  have hlast := (hrow_rig (r₁ - 1) (by omega)).2.2.2.2
  simp only [Nat.zero_add] at hlast
  have hh_eq : h₁ = h₂ ∧ r₁ = h₁ := by
    have hh₁ : 2 ≤ h₁ := hC.1
    have hh₂ : 2 ≤ h₂ := hD.1
    rcases hb with rfl | rfl
    · have hbotC : rowWord C ⟨r₁ - 1, by omega⟩ = B s₁ :=
        (rowWord_eq_bottom_iff_of_mem_fixedDimMatrices hC ⟨r₁ - 1, by omega⟩).mpr rfl
      have hbotD : r₁ - 1 = h₂ - 1 := (rowWord_eq_bottom_iff_of_mem_fixedDimMatrices hD
        ⟨r₁ - 1, by omega⟩).mp (hlast.symm.trans hbotC)
      exact ⟨by omega, rfl⟩
    · have hbotD : rowWord D ⟨r₁ - 1, by omega⟩ = B s₁ :=
        (rowWord_eq_bottom_iff_of_mem_fixedDimMatrices hD ⟨r₁ - 1, by omega⟩).mpr rfl
      have hbotC : r₁ - 1 = h₁ - 1 := (rowWord_eq_bottom_iff_of_mem_fixedDimMatrices hC
        ⟨r₁ - 1, by omega⟩).mp (hlast.trans hbotD)
      exact ⟨by omega, by omega⟩
  rcases hh_eq with ⟨rfl, rfl⟩
  have hCD : C = D := eq_of_forall_rowWord_eq fun i ↦ by
    simpa only [Nat.zero_add] using (hrow_rig i.1 (by omega)).2.2.2.2
  subst hCD
  exact ⟨rfl, rfl, hc₀_eq, rfl, hc₀'_eq⟩

/-- If `⋃ s ∈ Set.Icc s₀ n, V s` is a strong non-overlapping set of words, then
`varDimMatrices V T B s₀ m n` is a strong non-overlapping set of variable-dimension matrices. -/
theorem isStrongNonOverlappingSet_varDimMatrices
    {V : ℕ → Set (List α)} {T B : ℕ → List α} {s₀ m n : ℕ}
    (hV : List.IsStrongNonOverlappingSet (⋃ s ∈ Set.Icc s₀ n, V s)) :
    IsStrongNonOverlappingSet (varDimMatrices V T B s₀ m n) := by
  rw [isStrongNonOverlappingSet_iff]
  refine ⟨fun x hx hself ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [isSelfOverlapping_iff_exists_window] at hself
    rcases hself with ⟨r₀, r₁, c₀, c₁, r₀', r₁', c₀', c₁', hw, hne⟩
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ :=
      eq_and_full_window_of_windowOverlaps_varDimMatrices hV hx hx hw
    exact hne rfl
  · rw [isStrongNonOverlapping_iff, isOverlapping_iff_exists_window]
    rintro ⟨r₀, r₁, c₀, c₁, r₀', r₁', c₀', c₁', hw⟩
    exact hxy (eq_and_full_window_of_windowOverlaps_varDimMatrices hV hx hy hw).1

/-- If `⋃ s ≤ n, V s` is a strong non-overlapping set of words, then `varDimMatrices V T B s₀ m n`
is a strong non-overlapping set of variable-dimension matrices. -/
theorem isStrongNonOverlappingSet_varDimMatrices_of_le
    {V : ℕ → Set (List α)} {T B : ℕ → List α} {s₀ m n : ℕ}
    (hV : List.IsStrongNonOverlappingSet (⋃ s ≤ n, V s)) :
    IsStrongNonOverlappingSet (varDimMatrices V T B s₀ m n) := by
  refine isStrongNonOverlappingSet_varDimMatrices (hV.mono ?_)
  intro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨s, ⟨_, hsn⟩, hws⟩
  exact Set.mem_iUnion₂.mpr ⟨s, hsn, hws⟩

/-- `Finset` specialization: if `⋃ s ∈ Set.Icc s₀ n, (V s : Set (List α))` is a strong
non-overlapping word set, then `(varDimMatricesFinset V T B s₀ m n : Set _)` is a strong
non-overlapping set of variable-dimension matrices. -/
theorem isStrongNonOverlappingSet_coe_varDimMatricesFinset [DecidableEq α]
    {V : ℕ → Finset (List α)} {T B : ℕ → List α} {s₀ m n : ℕ}
    (hV : List.IsStrongNonOverlappingSet (⋃ s ∈ Set.Icc s₀ n, (V s : Set (List α)))) :
    IsStrongNonOverlappingSet
      (varDimMatricesFinset V T B s₀ m n : Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α)) := by
  rw [coe_varDimMatricesFinset]
  exact isStrongNonOverlappingSet_varDimMatrices hV

/-- Uniform-width specialization: if `V` is a plain non-overlapping set of words all of length `s`,
then the variable-height, fixed-width `s` family of matrices constructed from `V`, `T`, and `B`
is a strong non-overlapping set of matrices. -/
theorem isStrongNonOverlappingSet_fixedDimMatrices {V : Set (List α)} {T B : List α} {m s : ℕ}
    (hV : List.IsNonOverlappingSet V) (hlen : ∀ w ∈ V, w.length = s) :
    IsStrongNonOverlappingSet
      {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α |
        x.1.1 ≤ m ∧ x.1.2 = s ∧ x.2 ∈ fixedDimMatrices V T B x.1.1 x.1.2} := by
  have hstrongV : List.IsStrongNonOverlappingSet V :=
    (List.isStrongNonOverlappingSet_of_forall_length_eq hlen).mp hV
  have hstrongU : List.IsStrongNonOverlappingSet (⋃ k ∈ Set.Icc s s, V) := by
    refine hstrongV.mono ?_
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨_, _, hwV⟩
    exact hwV
  have heq : {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α |
        x.1.1 ≤ m ∧ x.1.2 = s ∧ x.2 ∈ fixedDimMatrices V T B x.1.1 x.1.2} =
      varDimMatrices (fun _ ↦ V) (fun _ ↦ T) (fun _ ↦ B) s m s := by
    ext x
    rw [Set.mem_ofPred_eq, mem_varDimMatrices_iff]
    constructor
    · rintro ⟨hm, rfl, hM⟩
      exact ⟨hm, le_rfl, le_rfl, hM⟩
    · rintro ⟨hm, hs₁, hs₂, hM⟩
      exact ⟨hm, le_antisymm hs₂ hs₁, hM⟩
  rw [heq]
  exact isStrongNonOverlappingSet_varDimMatrices hstrongU

/-- Sharpness of the strong non-overlapping word-set hypothesis: over `Fin 3` with `s₀ = 2`,
`m = 2`, `n = 4`, there exists a plain non-overlapping word family `V` (with `V 2 = {[1, 0],
[2, 0]}`, `V 3 = ∅`, `V 4 = {[1, 1, 0, 0], [1, 2, 0, 0]}`) whose words in `V s` have length `s`,
yet `varDimMatrices V T B 2 2 4` is not strong non-overlapping because the `2 × 2` matrix occurs
as a contiguous submatrix block of the `2 × 4` matrix. -/
theorem exists_isNonOverlappingSet_not_isStrongNonOverlappingSet_varDimMatrices :
    ∃ (V : ℕ → Set (List (Fin 3))) (T B : ℕ → List (Fin 3)),
      List.IsNonOverlappingSet (⋃ s ∈ Set.Icc 2 4, V s) ∧
      (∀ s ∈ Set.Icc 2 4, ∀ w ∈ V s, w.length = s) ∧
      ¬ IsStrongNonOverlappingSet (varDimMatrices V T B 2 2 4) := by
  let F₂ : Finset (List (Fin 3)) := {[1, 0], [2, 0]}
  let F₄ : Finset (List (Fin 3)) := {[1, 1, 0, 0], [1, 2, 0, 0]}
  let V : ℕ → Set (List (Fin 3)) := fun s ↦
    if s = 2 then (F₂ : Set (List (Fin 3)))
    else if s = 4 then (F₄ : Set (List (Fin 3)))
    else ∅
  let T : ℕ → List (Fin 3) := fun s ↦ if s = 2 then [1, 0] else [1, 1, 0, 0]
  let B : ℕ → List (Fin 3) := fun s ↦ if s = 2 then [2, 0] else [1, 2, 0, 0]
  refine ⟨V, T, B, ?_, ?_, ?_⟩
  · have hnon : List.IsNonOverlappingSet
        (((F₂ ∪ F₄ : Finset (List (Fin 3))) : Set (List (Fin 3)))) := by decide
    refine hnon.mono ?_
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨s, ⟨_, _⟩, hws⟩
    dsimp only [V] at hws
    split_ifs at hws with h2 h4
    · exact Finset.mem_coe.mpr (Finset.mem_union_left F₄ (Finset.mem_coe.mp hws))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right F₂ (Finset.mem_coe.mp hws))
    · exact False.elim hws
  · intro s _ w hw
    dsimp only [V] at hw
    split_ifs at hw with h2 h4
    · subst h2
      have hw' : w ∈ F₂ := Finset.mem_coe.mp hw
      fin_cases hw' <;> rfl
    · subst h4
      have hw' : w ∈ F₄ := Finset.mem_coe.mp hw
      fin_cases hw' <;> rfl
    · exact False.elim hw
  · intro hstrong
    let M₂ : Matrix (Fin 2) (Fin 2) (Fin 3) := Matrix.of ![![1, 0], ![2, 0]]
    let M₄ : Matrix (Fin 2) (Fin 4) (Fin 3) := Matrix.of ![![1, 1, 0, 0], ![1, 2, 0, 0]]
    have hM₂ : (⟨(2, 2), M₂⟩ : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) (Fin 3)) ∈
        varDimMatrices V T B 2 2 4 := by
      rw [mem_varDimMatrices_iff, mem_fixedDimMatrices_iff]
      dsimp only
      refine ⟨le_rfl, le_rfl, by omega, le_rfl, ?_, ?_, by decide, by decide, by decide, ?_⟩
      · change ([1, 0] : List (Fin 3)) ∈ (F₂ : Set (List (Fin 3)))
        simp [F₂]
      · change ([2, 0] : List (Fin 3)) ∈ (F₂ : Set (List (Fin 3)))
        simp [F₂]
      · intro j hj0 hj1
        omega
    have hM₄ : (⟨(2, 4), M₄⟩ : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) (Fin 3)) ∈
        varDimMatrices V T B 2 2 4 := by
      rw [mem_varDimMatrices_iff, mem_fixedDimMatrices_iff]
      dsimp only
      refine ⟨le_rfl, by omega, le_rfl, le_rfl, ?_, ?_, by decide, by decide, by decide, ?_⟩
      · change ([1, 1, 0, 0] : List (Fin 3)) ∈ (F₄ : Set (List (Fin 3)))
        simp [F₄]
      · change ([1, 2, 0, 0] : List (Fin 3)) ∈ (F₄ : Set (List (Fin 3)))
        simp [F₄]
      · intro j hj0 hj1
        omega
    have hne : (⟨(2, 4), M₄⟩ : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) (Fin 3)) ≠
        ⟨(2, 2), M₂⟩ := by
      intro heq
      have hd : (2, 4) = (2, 2) := congrArg Sigma.fst heq
      simp at hd
    rw [isStrongNonOverlappingSet_iff] at hstrong
    have hno := hstrong.2 _ hM₄ _ hM₂ hne
    rw [isStrongNonOverlapping_iff] at hno
    have hover : IsOverlapping M₄ M₂ := by decide
    exact hno hover

end StrongNonOverlappingTheorem

end Papers.arxiv_2204_09365
