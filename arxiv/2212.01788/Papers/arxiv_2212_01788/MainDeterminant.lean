module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Pieter Jacob Storm, "On the
   class of matrices with rows that weakly decrease cyclicly from the diagonal",
   arXiv:2212.01788 (v2), https://arxiv.org/abs/2212.01788, DOI:
   https://doi.org/10.1016/j.laa.2023.05.013. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01788.ExistenceAndUniqueness

/-!
# Main Determinant Classification, Motzkin's Theorem, and Figure 1 Witnesses

This module formalizes Section 2.4 ("Main result") and Section 1.1 ("Statement of the main result")
of Wouter Kager and Pieter Jacob Storm, *On the class of matrices with rows that weakly decrease
cyclicly from the diagonal* (`LinAlg2.tex`, arXiv:2212.01788v2):

1. **Existence of a closed SCC**: `Papers.arxiv_2212_01788.exists_isSink_cyclicGapDigraph`
   proves that for any `n × n` real matrix (`n ≠ 0`), `cyclicGapDigraph A` admits at least one
   closed (sink) SCC.
2. **Singularity theorem**:
   `Papers.arxiv_2212_01788.det_eq_zero_of_exists_isNullClosedSCC`,
   `Papers.arxiv_2212_01788.det_eq_zero_of_two_isSink`, and
   `Papers.arxiv_2212_01788.det_eq_zero_of_two_isSink_or_isNullClosedSCC` show that `A` is
   singular whenever it satisfies `(C1)` and its gap digraph has at least two closed SCCs or a
   null closed SCC.
3. **Invertibility and determinant sign**:
   `Papers.arxiv_2212_01788.nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink` shows that under
   `(C1)`, if `cyclicGapDigraph A` has a unique closed SCC and `Aᵀ *ᵥ x = fun _ ↦ 1`, then either
   `0 ≤ x ∧ 0 < A.det` or `x ≤ 0 ∧ A.det < 0`, via block-triangular comparison matrices and
   determinant homotopy continuity.
4. **Four-way classification and Farkas specializations**:
   `Papers.arxiv_2212_01788.cyclicRowDecreasing_classification` establishes the exhaustive
   four-case classification of `(C1)` matrices (`n ≠ 0`), and the `Ae > 0` / `Ae < 0`
   determinant-sign equivalences characterize positivity, negativity, and singularity solely via
   uniqueness of the closed SCC.
5. **Motzkin's theorem**:
   `Papers.arxiv_2212_01788.det_nonneg_of_nonneg_of_isCyclicRowDecreasing` and
   `Papers.arxiv_2212_01788.det_pos_of_nonneg_of_isStrictlyCyclicRowDecreasing` (`2 ≤ n`).
6. **Row-monotonic `±1` diagonal extension**: `Papers.arxiv_2212_01788.IsCyclicRowIncreasing`
   and `Papers.arxiv_2212_01788.exists_sign_diagonal_mul_isCyclicRowDecreasing`, reducing
   matrices whose rows are each cyclically monotone (either decreasing or increasing) to `(C1)`
   via a `±1` diagonal matrix `D`.
7. **Figure 1 and classification witnesses**: concrete `5 × 5` matrices (`figOneMatrixOne`,
   `figOneGapOne`, `figOneMatrixTwo`, `figOneGapTwo`) and witnesses covering all four
   classification cases and the cyclic-increasing `DA` reduction.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_01788`:

- `exists_isSink_cyclicGapDigraph`.
- `det_eq_zero_of_exists_isNullClosedSCC`, `det_eq_zero_of_two_isSink`,
  `det_eq_zero_of_two_isSink_or_isNullClosedSCC`.
- `nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink`.
- `cyclicRowDecreasing_classification`, `det_pos_of_mulVec_one_pos_of_unique_isSink`,
  `det_pos_iff_unique_isSink_of_mulVec_one_pos`,
  `det_eq_zero_iff_not_unique_isSink_of_mulVec_one_pos`,
  `det_neg_of_mulVec_one_neg_of_unique_isSink`,
  `det_neg_iff_unique_isSink_of_mulVec_one_neg`,
  `det_eq_zero_iff_not_unique_isSink_of_mulVec_one_neg`.
- `det_pos_of_nonneg_of_isStrictlyCyclicRowDecreasing`,
  `det_nonneg_of_nonneg_of_isCyclicRowDecreasing`.
- `IsCyclicRowIncreasing`, `isCyclicRowIncreasing_def`, `isCyclicRowIncreasing_iff`,
  `isCyclicRowIncreasing_iff_neg_isCyclicRowDecreasing`,
  `exists_sign_diagonal_mul_isCyclicRowDecreasing`.
- `figOneMatrixOne`, `figOneGapOne`, `figOneMatrixTwo`, `figOneGapTwo`,
  `isCyclicRowDecreasing_figOneMatrixOne`, `cyclicGapMatrix_figOneMatrixOne`,
  `existsUnique_isSink_figOneMatrixOne`, `det_pos_figOneMatrixOne`,
  `isCyclicRowDecreasing_figOneMatrixTwo`, `cyclicGapMatrix_figOneMatrixTwo`,
  `exists_two_isSink_figOneMatrixTwo`, `two_le_natCard_isSink_figOneMatrixTwo`,
  `det_eq_zero_figOneMatrixTwo`, `exists_case2a_witness_oneByOne`,
  `exists_case2a_witness_twoByTwo`, `exists_case2c_witness_figOneShifted`,
  `exists_isCyclicRowIncreasing_figOneNeg`.

## Source correspondence

- `LinAlg2.tex`:
  - Section 1.1 (lines 133--153): `Papers.arxiv_2212_01788.exists_isSink_cyclicGapDigraph`,
    `Papers.arxiv_2212_01788.cyclicRowDecreasing_classification`, and the `Ae > 0` / `Ae < 0`
    specializations.
  - Figure 1 (, lines 155--202):
    `Papers.arxiv_2212_01788.figOneMatrixOne`, `Papers.arxiv_2212_01788.figOneGapOne`,
    `Papers.arxiv_2212_01788.figOneMatrixTwo`, `Papers.arxiv_2212_01788.figOneGapTwo`, and
    their properties.
  - Motzkin's Theorem (lines 204--210):
    `Papers.arxiv_2212_01788.det_nonneg_of_nonneg_of_isCyclicRowDecreasing`,
    `Papers.arxiv_2212_01788.det_pos_of_nonneg_of_isStrictlyCyclicRowDecreasing`.
  - Section 1.1 (lines 218--224): `Papers.arxiv_2212_01788.IsCyclicRowIncreasing`,
    `Papers.arxiv_2212_01788.exists_sign_diagonal_mul_isCyclicRowDecreasing`.
  -  (lines 786--803):
    `Papers.arxiv_2212_01788.det_eq_zero_of_exists_isNullClosedSCC`,
    `Papers.arxiv_2212_01788.det_eq_zero_of_two_isSink`,
    `Papers.arxiv_2212_01788.det_eq_zero_of_two_isSink_or_isNullClosedSCC`.
  -  (lines 805--919):
    `Papers.arxiv_2212_01788.nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink`.
  - Section 2.4 Remark (lines 921--929):
    `Papers.arxiv_2212_01788.det_pos_of_mulVec_one_pos_of_unique_isSink`,
    `Papers.arxiv_2212_01788.det_pos_iff_unique_isSink_of_mulVec_one_pos`,
    `Papers.arxiv_2212_01788.det_eq_zero_iff_not_unique_isSink_of_mulVec_one_pos`,
    `Papers.arxiv_2212_01788.det_neg_of_mulVec_one_neg_of_unique_isSink`,
    `Papers.arxiv_2212_01788.det_neg_iff_unique_isSink_of_mulVec_one_neg`,
    `Papers.arxiv_2212_01788.det_eq_zero_iff_not_unique_isSink_of_mulVec_one_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01788

open Matrix

/-! ### Private helpers: cyclic step distances, anchors, comparison matrices, and homotopies -/

section Helpers

open Fin.NatCast

private lemma neZero_of_fin {n : ℕ} (i : Fin n) : NeZero n := ⟨i.pos.ne'⟩

private lemma two_le_of_ne {n : ℕ} {i j : Fin n} (hne : i ≠ j) : 2 ≤ n := by
  by_contra hlt; push Not at hlt
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact hne (Subsingleton.elim i j)

private lemma cyclicStepDist_add_right_eq_of_le {n : ℕ} {i j k : Fin n}
    (h : cyclicStepDist i j ≤ cyclicStepDist i k) :
    cyclicStepDist i j + cyclicStepDist j k = cyclicStepDist i k := by
  have : NeZero n := neZero_of_fin i
  have hmod : ((j - i).val + (k - j).val) % n = (k - i).val := by
    rw [← Fin.val_add, show (j - i) + (k - j) = k - i by abel]
  have hlt1 := (j - i).isLt; have hlt2 := (k - j).isLt
  rcases Nat.lt_or_ge ((j - i).val + (k - j).val) n with hlt | hge
  · rw [cyclicStepDist_def, cyclicStepDist_def, cyclicStepDist_def, ← hmod,
      Nat.mod_eq_of_lt hlt]
  · have hlt_sub : (j - i).val + (k - j).val - n < n := by omega
    have hdecomp : (j - i).val + (k - j).val = n + ((j - i).val + (k - j).val - n) := by omega
    have hmod' : ((j - i).val + (k - j).val) % n = (j - i).val + (k - j).val - n := by
      conv_lhs => rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub]
    rw [cyclicStepDist_def, cyclicStepDist_def] at h; omega

private lemma cyclicStepDist_add_one_eq_sub {n : ℕ} [NeZero n] (j k : Fin n) :
    cyclicStepDist (j + 1) k = n - 1 - cyclicStepDist k j := by
  have hlt_kj := cyclicStepDist_lt k j
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    have hn : n = 1 := by have := NeZero.pos n; omega
    have h1 : k = j + 1 := Subsingleton.elim k (j + 1)
    have h2 : k = j := Subsingleton.elim k j
    rw [h1, cyclicStepDist_self, ← h1, h2, cyclicStepDist_self, hn]
  · have hsucc := cyclicStepDist_succ j hn2
    have hne1 : j + 1 ≠ j := fun h ↦ by
      rw [h, cyclicStepDist_self] at hsucc; exact one_ne_zero hsucc.symm
    by_cases hkj1 : k = j + 1
    · subst hkj1; have := cyclicStepDist_add_symm hne1; rw [cyclicStepDist_self]; omega
    · by_cases hkj : k = j
      · subst hkj; have := cyclicStepDist_add_symm hne1; rw [cyclicStepDist_self]; omega
      · have := cyclicStepDist_add_symm hkj
        have := cyclicStepDist_add_right_eq_of_le (i := j) (j := j + 1) (k := k) (by
          rw [hsucc]
          exact Nat.pos_of_ne_zero fun hz ↦ hkj ((cyclicStepDist_eq_zero_iff j k).mp hz).symm)
        omega

private lemma cyclicStepDist_add_one_lt_iff {n : ℕ} [NeZero n] {i i' : Fin n}
    (hne : i' ≠ i) (j : Fin n) :
    cyclicStepDist (j + 1) i < cyclicStepDist (j + 1) i' ↔
      cyclicStepDist i i' ≤ cyclicStepDist i j := by
  have h1 := cyclicStepDist_add_one_eq_sub j i; have h2 := cyclicStepDist_add_one_eq_sub j i'
  have := cyclicStepDist_lt i j; have := cyclicStepDist_lt i' j
  rw [show (cyclicStepDist (j + 1) i < cyclicStepDist (j + 1) i') ↔
    (cyclicStepDist i' j < cyclicStepDist i j) by rw [h1, h2]; omega]
  have hii'_pos : 0 < cyclicStepDist i i' :=
    Nat.pos_of_ne_zero fun hz ↦ hne ((cyclicStepDist_eq_zero_iff i i').mp hz).symm
  by_cases hle : cyclicStepDist i i' ≤ cyclicStepDist i j
  · have := cyclicStepDist_add_right_eq_of_le hle; exact iff_of_true (by omega) hle
  · push Not at hle
    have := cyclicStepDist_add_right_eq_of_le hle.le
    have hij_ne : i' ≠ j := fun heq ↦ by rw [heq] at hle; exact (lt_irrefl _ hle).elim
    have := cyclicStepDist_add_symm hij_ne; have := cyclicStepDist_lt i i'
    exact iff_of_false (by omega) (not_le_of_gt hle)

private noncomputable def forwardAnchor {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (j : Fin n) : Fin n :=
  Classical.choose (Finset.exists_min_image s (fun i ↦ cyclicStepDist i j) hs)

private lemma forwardAnchor_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (j : Fin n) :
    forwardAnchor s hs j ∈ s :=
  (Classical.choose_spec (Finset.exists_min_image s (fun i ↦ cyclicStepDist i j) hs)).1

private lemma forwardAnchor_le {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (j : Fin n)
    {i : Fin n} (hi : i ∈ s) :
    cyclicStepDist (forwardAnchor s hs j) j ≤ cyclicStepDist i j :=
  (Classical.choose_spec (Finset.exists_min_image s (fun i ↦ cyclicStepDist i j) hs)).2 i hi

private lemma forwardAnchor_eq_iff {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (j : Fin n)
    {i : Fin n} (hi : i ∈ s) :
    forwardAnchor s hs j = i ↔
      ∀ i' ∈ s, i' ≠ i → cyclicStepDist i j < cyclicStepDist i i' := by
  constructor
  · rintro rfl i' hi' hne; by_contra hnot; push Not at hnot
    have := cyclicStepDist_add_right_eq_of_le hnot
    have hpos : 0 < cyclicStepDist (forwardAnchor s hs j) i' :=
      Nat.pos_of_ne_zero fun hz ↦ hne ((cyclicStepDist_eq_zero_iff _ _).mp hz).symm
    have hmin := forwardAnchor_le s hs j hi'; omega
  · intro h; by_contra hne; set a := forwardAnchor s hs j
    have hlt := h a (forwardAnchor_mem s hs j) hne
    have hadd := cyclicStepDist_add_eq_of_le i j a (forwardAnchor_le s hs j hi)
    have hpos : 0 < cyclicStepDist a j := by
      have ha_ne_j : a ≠ j := fun heq ↦ (lt_irrefl _ (heq ▸ hlt)).elim
      exact Nat.pos_of_ne_zero fun hz ↦ ha_ne_j ((cyclicStepDist_eq_zero_iff a j).mp hz)
    omega

private lemma forwardAnchor_self {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) {i : Fin n}
    (hi : i ∈ s) : forwardAnchor s hs i = i := by
  refine (forwardAnchor_eq_iff s hs i hi).mpr fun i' _ hne ↦ ?_
  rw [cyclicStepDist_self]
  exact Nat.pos_of_ne_zero fun hz ↦ hne ((cyclicStepDist_eq_zero_iff i i').mp hz).symm

private noncomputable def backwardAnchor {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (j : Fin n) : Fin n :=
  Classical.choose (Finset.exists_min_image s (fun i ↦ cyclicStepDist j i) hs)

private lemma backwardAnchor_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (j : Fin n) :
    backwardAnchor s hs j ∈ s :=
  (Classical.choose_spec (Finset.exists_min_image s (fun i ↦ cyclicStepDist j i) hs)).1

private lemma backwardAnchor_le {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (j : Fin n)
    {i : Fin n} (hi : i ∈ s) :
    cyclicStepDist j (backwardAnchor s hs j) ≤ cyclicStepDist j i :=
  (Classical.choose_spec (Finset.exists_min_image s (fun i ↦ cyclicStepDist j i) hs)).2 i hi

private lemma backwardAnchor_eq_iff {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (j : Fin n)
    {i : Fin n} (hi : i ∈ s) :
    backwardAnchor s hs j = i ↔
      ∀ i' ∈ s, i' ≠ i → cyclicStepDist j i < cyclicStepDist j i' := by
  constructor
  · rintro rfl i' hi' hne
    exact lt_of_le_of_ne (backwardAnchor_le s hs j hi') fun heq ↦
      hne (cyclicStepDist_inj_right.mp heq).symm
  · intro h; by_contra hne
    have hle := backwardAnchor_le s hs j hi
    have hlt := h (backwardAnchor s hs j) (backwardAnchor_mem s hs j) hne; omega

private lemma backwardAnchor_self {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) {i : Fin n}
    (hi : i ∈ s) : backwardAnchor s hs i = i := by
  refine (backwardAnchor_eq_iff s hs i hi).mpr fun i' _ hne ↦ ?_
  rw [cyclicStepDist_self]
  exact Nat.pos_of_ne_zero fun hz ↦ hne ((cyclicStepDist_eq_zero_iff i i').mp hz).symm

private lemma backwardAnchor_finRotate_eq_iff {n : ℕ} [NeZero n] (s : Finset (Fin n))
    (hs : s.Nonempty) (j : Fin n) {i : Fin n} (hi : i ∈ s) :
    backwardAnchor s hs (finRotate n j) = i ↔
      ∀ i' ∈ s, i' ≠ i → cyclicStepDist i i' ≤ cyclicStepDist i j := by
  rw [finRotate_apply, backwardAnchor_eq_iff s hs (j + 1) hi]
  exact ⟨fun h i' hi' hne ↦ (cyclicStepDist_add_one_lt_iff hne j).mp (h i' hi' hne),
    fun h i' hi' hne ↦ (cyclicStepDist_add_one_lt_iff hne j).mpr (h i' hi' hne)⟩

private noncomputable def nextAnchor {n : ℕ} (s : Finset (Fin n)) (u : Fin n) (f : Fin n → ℕ)
    (hne : (s.erase u).Nonempty) : Fin n :=
  Classical.choose (Finset.exists_min_image (s.erase u) f hne)

private lemma nextAnchor_mem {n : ℕ} (s : Finset (Fin n)) (u : Fin n) (f : Fin n → ℕ)
    (hne : (s.erase u).Nonempty) : nextAnchor s u f hne ∈ s :=
  (Finset.mem_erase.mp
    (Classical.choose_spec (Finset.exists_min_image (s.erase u) f hne)).1).2

private lemma nextAnchor_ne {n : ℕ} (s : Finset (Fin n)) (u : Fin n) (f : Fin n → ℕ)
    (hne : (s.erase u).Nonempty) : nextAnchor s u f hne ≠ u :=
  (Finset.mem_erase.mp
    (Classical.choose_spec (Finset.exists_min_image (s.erase u) f hne)).1).1

private lemma nextAnchor_min {n : ℕ} (s : Finset (Fin n)) (u : Fin n) (f : Fin n → ℕ)
    (hne : (s.erase u).Nonempty) {y : Fin n} (hy : y ∈ s) (hny : y ≠ u) :
    f (nextAnchor s u f hne) ≤ f y :=
  (Classical.choose_spec (Finset.exists_min_image (s.erase u) f hne)).2 y
    (Finset.mem_erase.mpr ⟨hny, hy⟩)

private lemma transpose_mulVec_anchor_eq_one {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ)
    (a : Fin n → Fin n) (ha_mem : ∀ j, a j ∈ s) (hx_off : ∀ i ∉ s, x i = 0)
    (hx_ne : ∀ i ∈ s, x i ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i ∈ s, ∀ j, B i j = if a j = i then (x i)⁻¹ else 0) :
    Bᵀ *ᵥ x = fun _ ↦ 1 := by
  ext j; simp only [mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_eq_single (a j)]
  · simp only [hB (a j) (ha_mem j) j, ↓reduceIte, inv_mul_cancel₀ (hx_ne (a j) (ha_mem j))]
  · intro i _ hne
    by_cases hi : i ∈ s
    · simp [hB i hi j, hne.symm]
    · rw [hx_off i hi, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma det_anchor_comparison {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ)
    (a : Fin n → Fin n) (ha_self : ∀ i ∈ s, a i = i) (d_out : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, M i j =
      if i ∈ s then (if a j = i then (x i)⁻¹ else 0) else (if j = i then d_out else 0)) :
    M.det = (∏ r : ↥s, (x r.1)⁻¹) * d_out ^ (sᶜ).card := by
  classical
  let e : ↥s ⊕ ↥(sᶜ) ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun y ↦
        if hy : y ∈ s then Sum.inl ⟨y, hy⟩ else Sum.inr ⟨y, Finset.mem_compl.mpr hy⟩
      left_inv := fun z ↦ by
        rcases z with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [hy, Finset.mem_compl.mp]
      right_inv := fun y ↦ by by_cases hy : y ∈ s <;> simp [hy] }
  rw [← det_submatrix_equiv_self e]
  let d₁ : ↥s → ℝ := fun r ↦ (x r.1)⁻¹
  let d₂ : ↥(sᶜ) → ℝ := fun _ ↦ d_out
  let M₁₂ : Matrix ↥s ↥(sᶜ) ℝ := Matrix.of fun r c ↦ M r.1 c.1
  have hblocks : M.submatrix e e = fromBlocks (diagonal d₁) M₁₂ 0 (diagonal d₂) := by
    ext (r | r) (c | c)
    · change M r.1 c.1 = diagonal d₁ r c
      rw [hM]; simp only [r.2, ↓reduceIte, ha_self c.1 c.2, diagonal_apply, d₁]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, show c.1 ≠ r.1 from fun h ↦ hrc (Subtype.ext h.symm)]
    · rfl
    · change M r.1 c.1 = 0
      have hr_not : r.1 ∉ s := Finset.mem_compl.mp r.2
      rw [hM]; simp [hr_not, show c.1 ≠ r.1 from fun h ↦ hr_not (h ▸ c.2)]
    · change M r.1 c.1 = diagonal d₂ r c
      have hr_not : r.1 ∉ s := Finset.mem_compl.mp r.2
      rw [hM]; simp only [hr_not, ↓reduceIte, diagonal_apply, d₂]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, show c.1 ≠ r.1 from fun h ↦ hrc (Subtype.ext h.symm)]
  rw [hblocks, det_fromBlocks_zero₂₁, det_diagonal, det_diagonal]
  simp [d₁, d₂, Finset.prod_const]

private lemma reflTransGen_finset_of_step {n : ℕ} (D : Digraph (Fin n)) (s : Finset (Fin n))
    (f : Fin n → Fin n → ℕ)
    (hstep : ∀ u ∈ s, ∀ (hne : (s.erase u).Nonempty),
      D.Adj u (nextAnchor s u (fun x ↦ f u x) hne))
    (hdec : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ (hne : (s.erase u).Nonempty),
      f (nextAnchor s u (fun x ↦ f u x) hne) v < f u v) :
    ∀ u ∈ s, ∀ v ∈ s, Relation.ReflTransGen D.Adj u v := by
  have hind : ∀ (d : ℕ) (u v : Fin n), u ∈ s → v ∈ s → f u v = d →
      Relation.ReflTransGen D.Adj u v := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u v hu hv hd
      by_cases huv : u = v
      · subst huv; exact .refl
      · have hne : (s.erase u).Nonempty := ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩⟩
        have hlt : f (nextAnchor s u (fun x ↦ f u x) hne) v < d := hd ▸ hdec u hu v hv huv hne
        exact .head (hstep u hu hne) (ih _ hlt _ v (nextAnchor_mem s u _ hne) hv rfl)
  exact fun u hu v hv ↦ hind (f u v) u v hu hv rfl

private lemma reflTransGen_to_of_step {n : ℕ} (D : Digraph (Fin n)) (S : Set (Fin n))
    {i₀ : Fin n} (hstrong : ∀ u ∈ S, Relation.ReflTransGen D.Adj u i₀)
    (step : Fin n → Fin n) (meas : Fin n → ℕ)
    (hstep : ∀ u ∉ S, D.Adj u (step u)) (hdec : ∀ u ∉ S, meas (step u) < meas u)
    (u : Fin n) : Relation.ReflTransGen D.Adj u i₀ := by
  have hind : ∀ (d : ℕ) (u : Fin n), meas u = d → Relation.ReflTransGen D.Adj u i₀ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd
      by_cases hu : u ∈ S
      · exact hstrong u hu
      · have hlt : meas (step u) < d := hd ▸ hdec u hu
        exact .head (hstep u hu) (ih (meas (step u)) hlt (step u) rfl)
  exact hind (meas u) u rfl

private lemma unique_isSink_of_closed_reachable {n : ℕ} (D : Digraph (Fin n))
    (S : Set (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (hstrong : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen D.Adj u v)
    (hclosed : ∀ u ∈ S, ∀ v : Fin n, D.Adj u v → v ∈ S)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen D.Adj u i₀) :
    ∃ CB : D.SCC, CB.IsSink ∧ CB.carrier = S ∧ ∀ C' : D.SCC, C'.IsSink → C' = CB := by
  obtain ⟨hcar, hsink⟩ := Digraph.isSink_of_closed_adj hstrong hclosed hi₀
  refine ⟨D.toSCC i₀, hsink, hcar, fun C' hC' ↦ ?_⟩
  obtain ⟨u, hu⟩ := C'.carrier_nonempty
  exact (hC'.mem_carrier_of_reflTransGen hu (hreach u)).symm

private lemma unique_isSink_sup_of_same_unique_isSink {n : ℕ} {D₁ D₂ : Digraph (Fin n)}
    {C₁ : D₁.SCC} (hC₁ : C₁.IsSink) (huniq₁ : ∀ C' : D₁.SCC, C'.IsSink → C' = C₁)
    {C₂ : D₂.SCC} (hC₂ : C₂.IsSink) (hcar : C₂.carrier = C₁.carrier) :
    ∃! C : (D₁ ⊔ D₂).SCC, C.IsSink := by
  obtain ⟨i₀, hi₀⟩ := C₁.carrier_nonempty
  have hstrong : ∀ u ∈ C₁.carrier, ∀ v ∈ C₁.carrier,
      Relation.ReflTransGen (D₁ ⊔ D₂).Adj u v := fun u hu v hv ↦
    Relation.ReflTransGen.mono (le_sup_left : D₁ ≤ D₁ ⊔ D₂) u v
      (Digraph.SCC.reflTransGen_of_mem_carrier hu hv)
  have hclosed : ∀ u ∈ C₁.carrier, ∀ v : Fin n, (D₁ ⊔ D₂).Adj u v → v ∈ C₁.carrier := by
    rintro u hu v (h1 | h2)
    · exact hC₁.mem_carrier_of_adj hu h1
    · rw [← hcar] at hu ⊢; exact hC₂.mem_carrier_of_adj hu h2
  have hreach : ∀ u : Fin n, Relation.ReflTransGen (D₁ ⊔ D₂).Adj u i₀ := fun u ↦ by
    obtain ⟨S, hS, hle⟩ := D₁.exists_isSink_le (D₁.toSCC u)
    have hSC : S = C₁ := huniq₁ S hS
    have hle' : D₁.toSCC u ≤ D₁.toSCC i₀ := by
      have hi₀_scc : D₁.toSCC i₀ = C₁ := hi₀; rwa [hi₀_scc, ← hSC]
    exact Relation.ReflTransGen.mono (le_sup_left : D₁ ≤ D₁ ⊔ D₂) u i₀
      (Digraph.toSCC_le_iff.mp hle')
  obtain ⟨CB, hCB, _, huniqB⟩ :=
    unique_isSink_of_closed_reachable (D₁ ⊔ D₂) C₁.carrier hi₀ hstrong hclosed hreach
  exact ⟨CB, hCB, huniqB⟩

private lemma isFundamentalSolution_of_unique_isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) {C : (cyclicGapDigraph A).SCC} (hC : C.IsSink)
    (huniq : ∀ C' : (cyclicGapDigraph A).SCC, C'.IsSink → C' = C) {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ 1) : IsFundamentalSolution A C x := by
  have hxOut : ∀ i ∉ C.carrier, x i = 0 := fun i hi ↦ by
    have hnot : ¬ ((cyclicGapDigraph A).toSCC i).IsSink := fun hs ↦ hi (huniq _ hs)
    have hi_iness : i ∈ (cyclicGapDigraph A).inessentialSet := by
      rwa [Digraph.mem_inessentialSet_iff, Digraph.isInessential_iff_not_isSink_toSCC]
    exact eq_zero_of_mem_inessentialSet hA 1 hx hi_iness
  have hxOut_fin : ∀ i ∉ C.finset, x i = 0 := fun i hi ↦
    hxOut i fun hmem ↦ hi ((Digraph.SCC.mem_finset).mpr hmem)
  rw [isFundamentalSolution_iff]
  refine ⟨hC, ?_, hxOut⟩
  rw [transpose_mulVec_submatrixOrder_subvecOrder A C.finset hxOut_fin, hx, subvecOrder_const]

private lemma det_ne_zero_of_unique_isSink_of_transpose_mulVec_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink) {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ 1) : A.det ≠ 0 := by
  obtain ⟨C, hC, huniq⟩ := hU
  obtain ⟨i₀, _⟩ := C.carrier_nonempty
  have : NeZero n := neZero_of_fin i₀
  have hfund := isFundamentalSolution_of_unique_isSink hA hC huniq hx
  let e : Fin 1 ⊕ Fin 0 ≃ {S : (cyclicGapDigraph A).SCC // S.IsSink} :=
    { toFun := Sum.elim (fun _ ↦ ⟨C, hC⟩) Fin.elim0
      invFun := fun _ ↦ Sum.inl 0
      left_inv := fun q ↦ by
        cases q with
        | inl i => exact congrArg Sum.inl (Fin.eq_zero i).symm
        | inr j => exact Fin.elim0 j
      right_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (huniq S hS).symm }
  have hNull : ∀ j : Fin 0, IsNullClosedSCC A (e (Sum.inr j)).1 := fun j ↦ Fin.elim0 j
  have hdetT : (Aᵀ).det ≠ 0 := by
    intro h0
    obtain ⟨z, hzne, hz⟩ := exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨α, _, hsum, _, hz_eq⟩ :=
      (transpose_mulVec_eq_const_iff_fundamental_add_null_unconditional hA e hNull
        (fun _ ↦ x) (fun _ ↦ hfund) 0 z).mp hz
    rw [Fin.sum_univ_one] at hsum
    rw [hz_eq, Fin.sum_univ_one, hsum, zero_smul, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at hzne
    exact hzne rfl
  rwa [← det_transpose]

private lemma same_det_sign_of_homotopy {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hB : IsCyclicRowDecreasing B)
    {C : (cyclicGapDigraph A).SCC} (hCA : C.IsSink)
    (huniqA : ∀ C' : (cyclicGapDigraph A).SCC, C'.IsSink → C' = C)
    {CB : (cyclicGapDigraph B).SCC} (hCB : CB.IsSink)
    (huniqB : ∀ C' : (cyclicGapDigraph B).SCC, C'.IsSink → C' = CB)
    (hcar : CB.carrier = C.carrier) {x : Fin n → ℝ}
    (hxA : Aᵀ *ᵥ x = fun _ ↦ 1) (hxB : Bᵀ *ᵥ x = fun _ ↦ 1) :
    (0 < B.det → 0 < A.det) ∧ (B.det < 0 → A.det < 0) := by
  let At : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 - t) • A + t • B
  have hAt_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (At t).det ≠ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [At] using
        det_ne_zero_of_unique_isSink_of_transpose_mulVec_eq_one hA ⟨C, hCA, huniqA⟩ hxA
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [At] using
          det_ne_zero_of_unique_isSink_of_transpose_mulVec_eq_one hB ⟨CB, hCB, huniqB⟩ hxB
      · have hAt_crd := (hA.smul (sub_pos.mpr ht1).le).add (hB.smul ht0.le)
        have hAt_U : ∃! S : (cyclicGapDigraph (At t)).SCC, S.IsSink := by
          rw [cyclicGapDigraph_convex_combo hA hB ht0 ht1]
          exact unique_isSink_sup_of_same_unique_isSink hCA huniqA hCB hcar
        have hAt_mul : (At t)ᵀ *ᵥ x = fun _ ↦ 1 := by
          ext j
          simp only [At, transpose_add, transpose_smul, add_mulVec, smul_mulVec, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, congrFun hxA j, congrFun hxB j]
          ring
        exact det_ne_zero_of_unique_isSink_of_transpose_mulVec_eq_one hAt_crd hAt_U hAt_mul
  have hcont : Continuous fun t : ℝ ↦ (At t).det :=
    (continuous_matrix fun i j ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).matrix_det
  constructor
  · intro hBpos; by_contra hAle; push Not at hAle
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨by simpa [At] using hAle, by simpa [At] using hBpos.le⟩
    exact hAt_ne t ht ht0
  · intro hBneg; by_contra hAge; push Not at hAge
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨by simpa [At] using hBneg.le, by simpa [At] using hAge⟩
    exact hAt_ne t ht ht0

private lemma exists_neg_comparison_of_nonpos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {i₀ : Fin n} (hi₀ : i₀ ∈ C.carrier)
    {x : Fin n → ℝ} (hx_off : ∀ i ∉ C.finset, x i = 0) (hx_neg : ∀ i ∈ C.finset, x i < 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsCyclicRowDecreasing B ∧ (Bᵀ *ᵥ x = fun _ ↦ 1) ∧
      (∃ CB : (cyclicGapDigraph B).SCC, CB.IsSink ∧ CB.carrier = C.carrier ∧
        ∀ C' : (cyclicGapDigraph B).SCC, C'.IsSink → C' = CB) ∧
      B.det < 0 := by
  have hs := C.finset_nonempty
  have hi₀_fin : i₀ ∈ C.finset := (Digraph.SCC.mem_finset).mpr hi₀
  let Bstar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i ∈ C.finset then (if backwardAnchor C.finset hs j = i then (x i)⁻¹ else 0)
    else (if j = i then -1 else 0)
  let B : Matrix (Fin n) (Fin n) ℝ := Bstar.submatrix id (finRotate n)
  have hB_entry : ∀ i j : Fin n, B i j =
      if i ∈ C.finset then
        (if backwardAnchor C.finset hs (finRotate n j) = i then (x i)⁻¹ else 0)
      else (if finRotate n j = i then -1 else 0) := fun _ _ ↦ rfl
  have hB_crd : IsCyclicRowDecreasing B := by
    intro i j k hle; rw [hB_entry i j, hB_entry i k]
    by_cases hi : i ∈ C.finset
    · simp only [hi, ↓reduceIte]
      by_cases hj : backwardAnchor C.finset hs (finRotate n j) = i
      · have hk : backwardAnchor C.finset hs (finRotate n k) = i := by
          rw [backwardAnchor_finRotate_eq_iff C.finset hs k hi]
          have hj' := (backwardAnchor_finRotate_eq_iff C.finset hs j hi).mp hj
          exact fun i' hi' hne ↦ (hj' i' hi' hne).trans hle
        simp only [hj, hk, ↓reduceIte, le_rfl]
      · simp only [hj, ↓reduceIte]; split_ifs
        · exact (inv_lt_zero.mpr (hx_neg i hi)).le
        · exact le_rfl
    · simp only [hi, ↓reduceIte]
      by_cases hj : finRotate n j = i
      · have hj_sub : j = i - 1 := by rw [finRotate_apply] at hj; exact eq_sub_of_add_eq hj
        have hn2 : 2 ≤ n := two_le_of_ne (fun heq ↦ hi (heq ▸ hi₀_fin) : i ≠ i₀)
        have hne : j ≠ i := fun heq ↦ by
          have hsub : i - (i - 1) = i - i := congrArg (fun z ↦ i - z) (hj_sub ▸ heq)
          have h10 : (1 : Fin n) = 0 := by simpa using hsub
          have hn1 : n = 1 := Fin.one_eq_zero_iff.mp h10
          omega
        have hsym := cyclicStepDist_add_symm hne
        have hsucc := cyclicStepDist_succ (i - 1) hn2
        rw [sub_add_cancel, ← hj_sub] at hsucc
        have := cyclicStepDist_lt i j; have := cyclicStepDist_lt i k
        have hjk : j = k := cyclicStepDist_inj_right (i := i).mp (by omega)
        subst hjk; simp only [hj, ↓reduceIte, le_rfl]
      · simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  have hB_mul : Bᵀ *ᵥ x = fun _ ↦ 1 :=
    transpose_mulVec_anchor_eq_one C.finset x
      (fun j ↦ backwardAnchor C.finset hs (finRotate n j))
      (fun j ↦ backwardAnchor_mem C.finset hs (finRotate n j)) hx_off
      (fun i hi ↦ (hx_neg i hi).ne) B fun i hi j ↦ by simp only [hB_entry i j, hi, ↓reduceIte]
  have hclosed_B : ∀ u ∈ C.carrier, ∀ v : Fin n, (cyclicGapDigraph B).Adj u v → v ∈ C.carrier := by
    intro u hu v huv; rw [cyclicGapDigraph_adj_sub_one, hB_entry, hB_entry] at huv
    have hu_fin : u ∈ C.finset := (Digraph.SCC.mem_finset).mpr hu
    simp only [hu_fin, ↓reduceIte] at huv; by_contra hv_not
    have hv_not_fin : v ∉ C.finset := fun hm ↦ hv_not ((Digraph.SCC.mem_finset).mp hm)
    have h_eq : backwardAnchor C.finset hs (finRotate n v) =
        backwardAnchor C.finset hs (finRotate n (v - 1)) := by
      rw [finRotate_apply, finRotate_apply, sub_add_cancel]
      set a := backwardAnchor C.finset hs v
      have ha_mem : a ∈ C.finset := backwardAnchor_mem C.finset hs v
      refine (backwardAnchor_eq_iff C.finset hs (v + 1) ha_mem).mpr fun i' hi' hne ↦ ?_
      have hne1 : a ≠ v := fun h ↦ hv_not_fin (h ▸ ha_mem)
      have hne2 : i' ≠ v := fun h ↦ hv_not_fin (h ▸ hi')
      have hn2 : 2 ≤ n := two_le_of_ne hne1
      have := cyclicStepDist_add_right_eq_of_le (i := v) (j := v + 1) (k := a) (by
        rw [cyclicStepDist_succ v hn2]
        exact Nat.pos_of_ne_zero fun hz ↦ hne1 ((cyclicStepDist_eq_zero_iff v a).mp hz).symm)
      have := cyclicStepDist_add_right_eq_of_le (i := v) (j := v + 1) (k := i') (by
        rw [cyclicStepDist_succ v hn2]
        exact Nat.pos_of_ne_zero fun hz ↦ hne2 ((cyclicStepDist_eq_zero_iff v i').mp hz).symm)
      have := (backwardAnchor_eq_iff C.finset hs v ha_mem).mp rfl i' hi' hne; omega
    rw [h_eq] at huv; exact (lt_irrefl _ huv).elim
  have hstrong_fin : ∀ u ∈ C.finset, ∀ v ∈ C.finset,
      Relation.ReflTransGen (cyclicGapDigraph B).Adj u v := by
    refine reflTransGen_finset_of_step (cyclicGapDigraph B) C.finset (fun u v ↦ cyclicStepDist v u)
      ?_ ?_
    · intro u hu hne
      set w := nextAnchor C.finset u (fun x ↦ cyclicStepDist x u) hne
      have hwu : w ≠ u := nextAnchor_ne _ _ _ hne
      have hw_fin : w ∈ C.finset := nextAnchor_mem _ _ _ hne
      rw [cyclicGapDigraph_adj_sub_one, hB_entry, hB_entry]; simp only [hu, ↓reduceIte]
      have h_pre : backwardAnchor C.finset hs (finRotate n (w - 1)) = w := by
        rw [finRotate_apply, sub_add_cancel]; exact backwardAnchor_self C.finset hs hw_fin
      have h_cur : backwardAnchor C.finset hs (finRotate n w) = u := by
        rw [backwardAnchor_finRotate_eq_iff C.finset hs w hu]; intro i' hi' hne_i
        have hmin : cyclicStepDist w u ≤ cyclicStepDist i' u :=
          nextAnchor_min C.finset u (fun x ↦ cyclicStepDist x u) hne hi' hne_i
        have := cyclicStepDist_add_symm hwu.symm; have := cyclicStepDist_add_symm hne_i.symm
        omega
      simp only [h_cur, h_pre, hwu, ↓reduceIte]; exact inv_lt_zero.mpr (hx_neg u hu)
    · intro u _ v hv huv hne
      set w := nextAnchor C.finset u (fun x ↦ cyclicStepDist x u) hne
      have hwu : w ≠ u := nextAnchor_ne _ _ _ hne
      have : 0 < cyclicStepDist w u :=
        Nat.pos_of_ne_zero fun hz ↦ hwu ((cyclicStepDist_eq_zero_iff w u).mp hz)
      have := cyclicStepDist_add_eq_of_le v u w
        (nextAnchor_min C.finset u (fun x ↦ cyclicStepDist x u) hne hv huv.symm)
      omega
  have hstrong_B : ∀ u ∈ C.carrier, ∀ v ∈ C.carrier,
      Relation.ReflTransGen (cyclicGapDigraph B).Adj u v := fun u hu v hv ↦
    hstrong_fin u ((Digraph.SCC.mem_finset).mpr hu) v ((Digraph.SCC.mem_finset).mpr hv)
  have hreach_B : ∀ u : Fin n, Relation.ReflTransGen (cyclicGapDigraph B).Adj u i₀ := by
    refine reflTransGen_to_of_step (cyclicGapDigraph B) C.carrier
      (fun u hu ↦ hstrong_B u hu i₀ hi₀) (fun u ↦ u - 1) (fun u ↦ cyclicStepDist i₀ u) ?_ ?_
    · intro u hu
      have hu_fin : u ∉ C.finset := fun hm ↦ hu ((Digraph.SCC.mem_finset).mp hm)
      have hui₀ : u ≠ i₀ := fun heq ↦ hu (heq ▸ hi₀)
      have hn2 : 2 ≤ n := two_le_of_ne hui₀
      rw [cyclicGapDigraph_adj_sub_one, hB_entry, hB_entry]
      simp only [hu_fin, ↓reduceIte, finRotate_apply, sub_add_cancel]
      have hne_prev : u - 1 ≠ u := fun h ↦ by
        have hn1 : n = 1 := by simpa using congrArg (fun z ↦ u - z) h
        omega
      simp only [hne_prev, ↓reduceIte]; norm_num
    · intro u hu
      have hui₀ : u ≠ i₀ := fun heq ↦ hu (heq ▸ hi₀)
      have := cyclicStepDist_sub_one_add_one hui₀.symm; omega
  have hBstar_det : Bstar.det = (∏ r : ↥C.finset, (x r.1)⁻¹) * (-1 : ℝ) ^ (C.finsetᶜ).card :=
    det_anchor_comparison C.finset x (backwardAnchor C.finset hs)
      (fun _ hi ↦ backwardAnchor_self C.finset hs hi) (-1) Bstar fun _ _ ↦ rfl
  have hB_det_neg : B.det < 0 := by
    have hperm : B.det = (Equiv.Perm.sign (finRotate n) : ℝ) * Bstar.det := by
      simpa [B] using det_permute' (finRotate n) Bstar
    rw [hperm, sign_finRotate n, hBstar_det, Units.val_pow_eq_pow_val]
    have hsign_val : ((((-1 : ℤˣ) : ℤ) ^ (n - 1) : ℤ) : ℝ) = (-1 : ℝ) ^ (n - 1) := by norm_num
    rw [hsign_val]
    have hprod_C : ∏ r : ↥C.finset, (x r.1)⁻¹ =
        (-1 : ℝ) ^ C.finset.card * ∏ r : ↥C.finset, (-x r.1)⁻¹ := by
      have hterm : ∀ r : ↥C.finset, (x r.1)⁻¹ = (-1 : ℝ) * (-x r.1)⁻¹ := fun r ↦ by
        rw [inv_neg, neg_one_mul, neg_neg]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]
    have hcard_sum : C.finset.card + (C.finsetᶜ).card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hsign_pow : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ C.finset.card *
        (-1 : ℝ) ^ (C.finsetᶜ).card = -1 := by
      have hpos_n : 1 ≤ n := NeZero.pos n
      have hexp : n - 1 + C.finset.card + (C.finsetᶜ).card = 2 * n - 1 := by omega
      rw [← pow_add, ← pow_add, hexp]; exact Odd.neg_one_pow ⟨n - 1, by omega⟩
    have hpos_prod : 0 < ∏ r : ↥C.finset, (-x r.1)⁻¹ :=
      Finset.prod_pos fun r _ ↦ inv_pos.mpr (neg_pos.mpr (hx_neg r.1 r.2))
    rw [hprod_C]
    calc (-1 : ℝ) ^ (n - 1) * (((-1 : ℝ) ^ C.finset.card * ∏ r : ↥C.finset, (-x r.1)⁻¹) *
          (-1 : ℝ) ^ (C.finsetᶜ).card)
        = (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ C.finset.card * (-1 : ℝ) ^ (C.finsetᶜ).card *
            ∏ r : ↥C.finset, (-x r.1)⁻¹ := by ring
      _ = -(∏ r : ↥C.finset, (-x r.1)⁻¹) := by rw [hsign_pow, neg_one_mul]
      _ < 0 := neg_lt_zero.mpr hpos_prod
  exact ⟨B, hB_crd, hB_mul,
    unique_isSink_of_closed_reachable (cyclicGapDigraph B) C.carrier hi₀ hstrong_B hclosed_B
      hreach_B,
    hB_det_neg⟩

private lemma exists_pos_comparison_of_nonneg {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {C : (cyclicGapDigraph A).SCC} {i₀ : Fin n} (hi₀ : i₀ ∈ C.carrier)
    {x : Fin n → ℝ} (hx_off : ∀ i ∉ C.finset, x i = 0) (hx_pos : ∀ i ∈ C.finset, 0 < x i) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsCyclicRowDecreasing B ∧ (Bᵀ *ᵥ x = fun _ ↦ 1) ∧
      (∃ CB : (cyclicGapDigraph B).SCC, CB.IsSink ∧ CB.carrier = C.carrier ∧
        ∀ C' : (cyclicGapDigraph B).SCC, C'.IsSink → C' = CB) ∧
      0 < B.det := by
  have hs := C.finset_nonempty
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i ∈ C.finset then (if forwardAnchor C.finset hs j = i then (x i)⁻¹ else 0)
    else (if j = i then 1 else 0)
  have hB_entry : ∀ i j : Fin n, B i j =
      if i ∈ C.finset then (if forwardAnchor C.finset hs j = i then (x i)⁻¹ else 0)
      else (if j = i then 1 else 0) := fun _ _ ↦ rfl
  have hB_crd : IsCyclicRowDecreasing B := by
    intro i j k hle; rw [hB_entry i j, hB_entry i k]
    by_cases hi : i ∈ C.finset
    · simp only [hi, ↓reduceIte]
      by_cases hk : forwardAnchor C.finset hs k = i
      · have hj : forwardAnchor C.finset hs j = i := by
          rw [forwardAnchor_eq_iff C.finset hs j hi]
          have hk' := (forwardAnchor_eq_iff C.finset hs k hi).mp hk
          exact fun i' hi' hne ↦ lt_of_le_of_lt hle (hk' i' hi' hne)
        simp only [hj, hk, ↓reduceIte, le_rfl]
      · simp only [hk, ↓reduceIte]; split_ifs
        · exact (inv_pos.mpr (hx_pos i hi)).le
        · exact le_rfl
    · simp only [hi, ↓reduceIte]
      by_cases hk : k = i
      · subst hk; rw [cyclicStepDist_self, Nat.le_zero, cyclicStepDist_eq_zero_iff] at hle
        simp only [hle.symm, ↓reduceIte, le_rfl]
      · simp only [hk, ↓reduceIte]; split_ifs <;> norm_num
  have hB_mul : Bᵀ *ᵥ x = fun _ ↦ 1 :=
    transpose_mulVec_anchor_eq_one C.finset x (fun j ↦ forwardAnchor C.finset hs j)
      (fun j ↦ forwardAnchor_mem C.finset hs j) hx_off (fun i hi ↦ (hx_pos i hi).ne') B
      fun i hi j ↦ by simp only [hB_entry i j, hi, ↓reduceIte]
  have hclosed_B : ∀ u ∈ C.carrier, ∀ v : Fin n, (cyclicGapDigraph B).Adj u v → v ∈ C.carrier := by
    intro u hu v huv; rw [cyclicGapDigraph_adj_sub_one, hB_entry, hB_entry] at huv
    have hu_fin : u ∈ C.finset := (Digraph.SCC.mem_finset).mpr hu
    simp only [hu_fin, ↓reduceIte] at huv; by_contra hv_not
    have hv_not_fin : v ∉ C.finset := fun hm ↦ hv_not ((Digraph.SCC.mem_finset).mp hm)
    have h_eq : forwardAnchor C.finset hs v = forwardAnchor C.finset hs (v - 1) := by
      set a := forwardAnchor C.finset hs (v - 1)
      have ha_mem : a ∈ C.finset := forwardAnchor_mem C.finset hs (v - 1)
      have ha_ne_v : a ≠ v := fun h ↦ hv_not_fin (h ▸ ha_mem)
      refine (forwardAnchor_eq_iff C.finset hs v ha_mem).mpr fun i' hi' hne ↦ ?_
      have := cyclicStepDist_sub_one_add_one ha_ne_v
      have := (forwardAnchor_eq_iff C.finset hs (v - 1) ha_mem).mp rfl i' hi' hne
      have : cyclicStepDist a v ≠ cyclicStepDist a i' :=
        fun heq ↦ hv_not_fin ((cyclicStepDist_inj_right.mp heq) ▸ hi')
      omega
    rw [h_eq] at huv; exact (lt_irrefl _ huv).elim
  have hstrong_fin : ∀ u ∈ C.finset, ∀ v ∈ C.finset,
      Relation.ReflTransGen (cyclicGapDigraph B).Adj u v := by
    refine reflTransGen_finset_of_step (cyclicGapDigraph B) C.finset (fun u v ↦ cyclicStepDist u v)
      ?_ ?_
    · intro u hu hne
      set w := nextAnchor C.finset u (fun x ↦ cyclicStepDist u x) hne
      have hwu : w ≠ u := nextAnchor_ne _ _ _ hne
      have hw_fin : w ∈ C.finset := nextAnchor_mem _ _ _ hne
      rw [cyclicGapDigraph_adj_sub_one, hB_entry, hB_entry]; simp only [hu, ↓reduceIte]
      have h_cur : forwardAnchor C.finset hs w = w := forwardAnchor_self C.finset hs hw_fin
      have h_pre : forwardAnchor C.finset hs (w - 1) = u := by
        rw [forwardAnchor_eq_iff C.finset hs (w - 1) hu]; intro i' hi' hne_i
        have := cyclicStepDist_sub_one_add_one hwu.symm
        by_cases hiw : i' = w
        · subst hiw; have := cyclicStepDist_lt u w; omega
        · have hmin := nextAnchor_min C.finset u (fun x ↦ cyclicStepDist u x) hne hi' hne_i
          have : cyclicStepDist u w < cyclicStepDist u i' :=
            lt_of_le_of_ne hmin fun heq ↦ hiw (cyclicStepDist_inj_right.mp heq).symm
          omega
      simp only [h_cur, h_pre, hwu, ↓reduceIte]; exact inv_pos.mpr (hx_pos u hu)
    · intro u _ v hv huv hne
      set w := nextAnchor C.finset u (fun x ↦ cyclicStepDist u x) hne
      have hwu : w ≠ u := nextAnchor_ne _ _ _ hne
      have hpos : 0 < cyclicStepDist u w :=
        Nat.pos_of_ne_zero fun hz ↦ hwu ((cyclicStepDist_eq_zero_iff u w).mp hz).symm
      have hle : cyclicStepDist u w ≤ cyclicStepDist u v :=
        nextAnchor_min C.finset u (fun x ↦ cyclicStepDist u x) hne hv huv.symm
      have hadd : cyclicStepDist u w + cyclicStepDist w v = cyclicStepDist u v :=
        cyclicStepDist_add_right_eq_of_le hle
      omega
  have hstrong_B : ∀ u ∈ C.carrier, ∀ v ∈ C.carrier,
      Relation.ReflTransGen (cyclicGapDigraph B).Adj u v := fun u hu v hv ↦
    hstrong_fin u ((Digraph.SCC.mem_finset).mpr hu) v ((Digraph.SCC.mem_finset).mpr hv)
  have hreach_B : ∀ u : Fin n, Relation.ReflTransGen (cyclicGapDigraph B).Adj u i₀ := by
    refine reflTransGen_to_of_step (cyclicGapDigraph B) C.carrier
      (fun u hu ↦ hstrong_B u hu i₀ hi₀) (fun u ↦ u + 1) (fun u ↦ cyclicStepDist u i₀) ?_ ?_
    · intro u hu
      have hu_fin : u ∉ C.finset := fun hm ↦ hu ((Digraph.SCC.mem_finset).mp hm)
      have hui₀ : u ≠ i₀ := fun heq ↦ hu (heq ▸ hi₀)
      have hn2 : 2 ≤ n := two_le_of_ne hui₀
      rw [cyclicGapDigraph_adj_sub_one, hB_entry, hB_entry]
      simp only [hu_fin, ↓reduceIte, add_sub_cancel_right]
      have hne_succ : u + 1 ≠ u := fun h ↦ by
        have hsucc := cyclicStepDist_succ u hn2
        rw [h, cyclicStepDist_self] at hsucc; exact one_ne_zero hsucc.symm
      simp only [hne_succ, ↓reduceIte]; norm_num
    · intro u hu
      have hui₀ : u ≠ i₀ := fun heq ↦ hu (heq ▸ hi₀)
      have hn2 : 2 ≤ n := two_le_of_ne hui₀
      have hadd := cyclicStepDist_add_right_eq_of_le (i := u) (j := u + 1) (k := i₀) (by
        rw [cyclicStepDist_succ u hn2]
        exact Nat.pos_of_ne_zero fun hz ↦ hui₀ ((cyclicStepDist_eq_zero_iff u i₀).mp hz))
      rw [cyclicStepDist_succ u hn2] at hadd; omega
  have hB_det_pos : 0 < B.det := by
    rw [det_anchor_comparison C.finset x (forwardAnchor C.finset hs)
      (fun _ hi ↦ forwardAnchor_self C.finset hs hi) 1 B fun _ _ ↦ rfl, one_pow, mul_one]
    exact Finset.prod_pos fun r _ ↦ inv_pos.mpr (hx_pos r.1 r.2)
  exact ⟨B, hB_crd, hB_mul,
    unique_isSink_of_closed_reachable (cyclicGapDigraph B) C.carrier hi₀ hstrong_B hclosed_B
      hreach_B,
    hB_det_pos⟩

end Helpers

/-! ### 1. Existence of a closed SCC -/

section ClosedSCCExistence

/-- For any nonzero dimension `n` and any `n × n` real matrix `A`, the gap digraph
`cyclicGapDigraph A` has at least one closed (sink) strongly connected component. -/
theorem exists_isSink_cyclicGapDigraph {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : (cyclicGapDigraph A).SCC, C.IsSink := by
  obtain ⟨C, hC, _⟩ := (cyclicGapDigraph A).exists_isSink_le ((cyclicGapDigraph A).toSCC 0)
  exact ⟨C, hC⟩

end ClosedSCCExistence

/-! ### 2. Singularity theorem -/

section Singularity

/-- If `A` satisfies `(C1)` and `cyclicGapDigraph A` has a null closed SCC, then `A.det = 0`. -/
theorem det_eq_zero_of_exists_isNullClosedSCC {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hNull : ∃ C : (cyclicGapDigraph A).SCC, IsNullClosedSCC A C) :
    A.det = 0 := by
  obtain ⟨C, hC⟩ := hNull
  obtain ⟨y, hy_ne, hy⟩ := hC.exists_ne_zero_nullVectorFor
  rw [← det_transpose]
  exact exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, hy.transpose_mulVec_eq_zero hA⟩

/-- If `A` satisfies `(C1)` and `cyclicGapDigraph A` has at least two distinct closed SCCs, then
`A.det = 0`. -/
theorem det_eq_zero_of_two_isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A)
    (hTwo : ∃ C₁ C₂ : (cyclicGapDigraph A).SCC, C₁ ≠ C₂ ∧ C₁.IsSink ∧ C₂.IsSink) :
    A.det = 0 := by
  obtain ⟨C₁, C₂, hne, hC₁, hC₂⟩ := hTwo
  by_cases hN₁ : IsNullClosedSCC A C₁
  · exact det_eq_zero_of_exists_isNullClosedSCC hA ⟨C₁, hN₁⟩
  · by_cases hN₂ : IsNullClosedSCC A C₂
    · exact det_eq_zero_of_exists_isNullClosedSCC hA ⟨C₂, hN₂⟩
    · have hF₁ : IsFundamentalClosedSCC A C₁ := by by_contra hnot; exact hN₁ ⟨hC₁, hnot⟩
      have hF₂ : IsFundamentalClosedSCC A C₂ := by by_contra hnot; exact hN₂ ⟨hC₂, hnot⟩
      obtain ⟨x₁, hx₁⟩ := hF₁.exists_fundamentalSolution
      obtain ⟨x₂, hx₂⟩ := hF₂.exists_fundamentalSolution
      have hmul : Aᵀ *ᵥ (x₁ - x₂) = 0 := by
        rw [mulVec_sub, hx₁.transpose_mulVec_eq_one hA, hx₂.transpose_mulVec_eq_one hA, sub_self]
      obtain ⟨i₁, hi₁⟩ := C₁.carrier_nonempty
      have hi₁_not : i₁ ∉ C₂.carrier :=
        Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne) hi₁
      have hx₂_0 : x₂ i₁ = 0 := hx₂.2.2 i₁ hi₁_not
      have hx₁_ne : x₁ i₁ ≠ 0 := by
        rcases hx₁.forall_neg_or_pos hA with hneg | hpos
        · exact (hneg i₁ hi₁).ne
        · exact (hpos i₁ hi₁).ne'
      have hdiff_ne : x₁ - x₂ ≠ 0 := by
        intro h0
        have hv := congrFun h0 i₁
        rw [Pi.sub_apply, hx₂_0, sub_zero, Pi.zero_apply] at hv
        exact hx₁_ne hv
      rw [← det_transpose]
      exact exists_mulVec_eq_zero_iff.mp ⟨x₁ - x₂, hdiff_ne, hmul⟩

/-- Under `(C1)`, `A` is singular whenever `cyclicGapDigraph A` has at least two closed SCCs or a
unique closed SCC that is null. -/
theorem det_eq_zero_of_two_isSink_or_isNullClosedSCC {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A)
    (hSing : (∃ C₁ C₂ : (cyclicGapDigraph A).SCC, C₁ ≠ C₂ ∧ C₁.IsSink ∧ C₂.IsSink) ∨
      ((∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
        ∃ C : (cyclicGapDigraph A).SCC, IsNullClosedSCC A C)) :
    A.det = 0 := by
  rcases hSing with hTwo | ⟨-, hNull⟩
  · exact det_eq_zero_of_two_isSink hA hTwo
  · exact det_eq_zero_of_exists_isNullClosedSCC hA hNull

end Singularity

/-! ### 3. Invertibility and determinant sign -/

section Invertibility

/-- Under `(C1)`, if `cyclicGapDigraph A` has a unique closed SCC and `Aᵀ *ᵥ x = fun _ ↦ 1`,
then either `0 ≤ x` and `0 < A.det`, or `x ≤ 0` and `A.det < 0`. -/
theorem nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink) {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ 1) : (0 ≤ x ∧ 0 < A.det) ∨ (x ≤ 0 ∧ A.det < 0) := by
  obtain ⟨C, hC, huniq⟩ := hU
  obtain ⟨i₀, hi₀⟩ := C.carrier_nonempty
  have : NeZero n := neZero_of_fin i₀
  have hfund := isFundamentalSolution_of_unique_isSink hA hC huniq hx
  have hx_off : ∀ i ∉ C.finset, x i = 0 := fun i hi ↦
    hfund.2.2 i fun hmem ↦ hi ((Digraph.SCC.mem_finset).mpr hmem)
  rcases hfund.nonpos_or_nonneg hA with hnonpos | hnonneg
  · have hx_neg : ∀ i ∈ C.finset, x i < 0 := fun i hi ↦
      hfund.forall_neg_of_nonpos hA hnonpos i ((Digraph.SCC.mem_finset).mp hi)
    obtain ⟨B, hB_crd, hB_mul, ⟨CB, hCB, hcar, huniqB⟩, hB_neg⟩ :=
      exists_neg_comparison_of_nonpos hi₀ hx_off hx_neg
    exact Or.inr ⟨hnonpos,
      (same_det_sign_of_homotopy hA hB_crd hC huniq hCB huniqB hcar hx hB_mul).2 hB_neg⟩
  · have hx_pos : ∀ i ∈ C.finset, 0 < x i := fun i hi ↦
      hfund.forall_pos_of_nonneg hA hnonneg i ((Digraph.SCC.mem_finset).mp hi)
    obtain ⟨B, hB_crd, hB_mul, ⟨CB, hCB, hcar, huniqB⟩, hB_pos⟩ :=
      exists_pos_comparison_of_nonneg hi₀ hx_off hx_pos
    exact Or.inl ⟨hnonneg,
      (same_det_sign_of_homotopy hA hB_crd hC huniq hCB huniqB hcar hx hB_mul).1 hB_pos⟩

end Invertibility

/-! ### 4. Four-way classification and Farkas specializations (`Ae > 0`, `Ae < 0`) -/

section ClassificationAndFarkas

private lemma exists_two_isSink_of_not_unique {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hnotU : ¬ ∃! C : (cyclicGapDigraph A).SCC, C.IsSink) :
    ∃ C₁ C₂ : (cyclicGapDigraph A).SCC, C₁ ≠ C₂ ∧ C₁.IsSink ∧ C₂.IsSink := by
  obtain ⟨C₁, hC₁⟩ := exists_isSink_cyclicGapDigraph A
  have htwo : ∃ C₂ : (cyclicGapDigraph A).SCC, C₁ ≠ C₂ ∧ C₂.IsSink := by
    by_contra hno; push Not at hno
    exact hnotU ⟨C₁, hC₁, fun C₂ hC₂ ↦ by_contra fun hne ↦ hno C₂ (Ne.symm hne) hC₂⟩
  obtain ⟨C₂, hne, hC₂⟩ := htwo
  exact ⟨C₁, C₂, hne, hC₁, hC₂⟩

/-- **Four-way classification** for matrices satisfying `(C1)` in nonzero dimension:
either `cyclicGapDigraph A` has at least two closed SCCs (`A.det = 0`), or it has a unique closed
SCC and `Aᵀ *ᵥ x = fun _ ↦ 1` either has no solution (`A.det = 0`), a nonnegative solution
(`0 < A.det`), or a nonpositive solution (`A.det < 0`). -/
theorem cyclicRowDecreasing_classification {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A) :
    ((∃ C₁ C₂ : (cyclicGapDigraph A).SCC, C₁ ≠ C₂ ∧ C₁.IsSink ∧ C₂.IsSink) ∧ A.det = 0) ∨
    ((∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
      (¬ ∃ x : Fin n → ℝ, Aᵀ *ᵥ x = fun _ ↦ 1) ∧ A.det = 0) ∨
    ((∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
      (∃ x : Fin n → ℝ, (Aᵀ *ᵥ x = fun _ ↦ 1) ∧ 0 ≤ x) ∧ 0 < A.det) ∨
    ((∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
      (∃ x : Fin n → ℝ, (Aᵀ *ᵥ x = fun _ ↦ 1) ∧ x ≤ 0) ∧ A.det < 0) := by
  by_cases hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink
  · by_cases hsol : ∃ x : Fin n → ℝ, Aᵀ *ᵥ x = fun _ ↦ 1
    · obtain ⟨x, hx⟩ := hsol
      rcases nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink hA hU hx with
        ⟨hx0, hdet⟩ | ⟨hx0, hdet⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hU, ⟨x, hx, hx0⟩, hdet⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hU, ⟨x, hx, hx0⟩, hdet⟩))
    · have ⟨C, hC, _⟩ := hU
      have hNull : IsNullClosedSCC A C := by
        refine ⟨hC, fun hFund ↦ hsol ?_⟩
        obtain ⟨x, hx⟩ := hFund.exists_fundamentalSolution
        exact ⟨x, hx.transpose_mulVec_eq_one hA⟩
      exact Or.inr (Or.inl ⟨hU, hsol, det_eq_zero_of_exists_isNullClosedSCC hA ⟨C, hNull⟩⟩)
  · obtain ⟨C₁, C₂, hne, hC₁, hC₂⟩ := exists_two_isSink_of_not_unique hU
    exact Or.inl ⟨⟨C₁, C₂, hne, hC₁, hC₂⟩, det_eq_zero_of_two_isSink hA ⟨C₁, C₂, hne, hC₁, hC₂⟩⟩

/-- Under `(C1)` and strictly positive row sums (`A *ᵥ 1 > 0`), uniqueness of the closed SCC
implies `0 < A.det`. -/
theorem det_pos_of_mulVec_one_pos_of_unique_isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i)
    (hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink) : 0 < A.det := by
  obtain ⟨x, hx0, hx⟩ := exists_nonneg_transpose_mulVec_eq_one hA hAe
  rcases nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink hA hU hx with
    ⟨_, hdet⟩ | ⟨hx_le, _⟩
  · exact hdet
  · obtain ⟨C, _, _⟩ := hU; obtain ⟨i₀, _⟩ := C.carrier_nonempty
    have hx_eq0 : x = 0 := funext fun i ↦ le_antisymm (hx_le i) (hx0 i)
    have hval := congrFun hx i₀
    rw [hx_eq0, mulVec_zero, Pi.zero_apply] at hval; exact absurd hval zero_ne_one

/-- For nonzero dimension `n`, under `(C1)` and strictly positive row sums (`A *ᵥ 1 > 0`),
`0 < A.det` if and only if `cyclicGapDigraph A` has a unique closed SCC. -/
theorem det_pos_iff_unique_isSink_of_mulVec_one_pos {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) :
    0 < A.det ↔ ∃! C : (cyclicGapDigraph A).SCC, C.IsSink := by
  refine ⟨fun hdet ↦ by_contra fun hnotU ↦ ?_,
    det_pos_of_mulVec_one_pos_of_unique_isSink hA hAe⟩
  have h0 := det_eq_zero_of_two_isSink hA (exists_two_isSink_of_not_unique hnotU)
  linarith

/-- For nonzero dimension `n`, under `(C1)` and strictly positive row sums (`A *ᵥ 1 > 0`),
`A.det = 0` if and only if `cyclicGapDigraph A` does not have a unique closed SCC. -/
theorem det_eq_zero_iff_not_unique_isSink_of_mulVec_one_pos {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) :
    A.det = 0 ↔ ¬ ∃! C : (cyclicGapDigraph A).SCC, C.IsSink :=
  ⟨fun h0 hU ↦ (det_pos_of_mulVec_one_pos_of_unique_isSink hA hAe hU).ne' h0,
    fun hnotU ↦ det_eq_zero_of_two_isSink hA (exists_two_isSink_of_not_unique hnotU)⟩

/-- Under `(C1)` and strictly negative row sums (`A *ᵥ 1 < 0`), uniqueness of the closed SCC
implies `A.det < 0`. -/
theorem det_neg_of_mulVec_one_neg_of_unique_isSink {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hAe : ∀ i : Fin n, (A *ᵥ 1) i < 0)
    (hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink) : A.det < 0 := by
  obtain ⟨x, hx0, hx⟩ := exists_nonpos_transpose_mulVec_eq_one hA hAe
  rcases nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink hA hU hx with
    ⟨hx_ge, _⟩ | ⟨_, hdet⟩
  · obtain ⟨C, _, _⟩ := hU; obtain ⟨i₀, _⟩ := C.carrier_nonempty
    have hx_eq0 : x = 0 := funext fun i ↦ le_antisymm (hx0 i) (hx_ge i)
    have hval := congrFun hx i₀
    rw [hx_eq0, mulVec_zero, Pi.zero_apply] at hval; exact absurd hval zero_ne_one
  · exact hdet

/-- For nonzero dimension `n`, under `(C1)` and strictly negative row sums (`A *ᵥ 1 < 0`),
`A.det < 0` if and only if `cyclicGapDigraph A` has a unique closed SCC. -/
theorem det_neg_iff_unique_isSink_of_mulVec_one_neg {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, (A *ᵥ 1) i < 0) :
    A.det < 0 ↔ ∃! C : (cyclicGapDigraph A).SCC, C.IsSink := by
  refine ⟨fun hdet ↦ by_contra fun hnotU ↦ ?_,
    det_neg_of_mulVec_one_neg_of_unique_isSink hA hAe⟩
  have h0 := det_eq_zero_of_two_isSink hA (exists_two_isSink_of_not_unique hnotU)
  linarith

/-- For nonzero dimension `n`, under `(C1)` and strictly negative row sums (`A *ᵥ 1 < 0`),
`A.det = 0` if and only if `cyclicGapDigraph A` does not have a unique closed SCC. -/
theorem det_eq_zero_iff_not_unique_isSink_of_mulVec_one_neg {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, (A *ᵥ 1) i < 0) :
    A.det = 0 ↔ ¬ ∃! C : (cyclicGapDigraph A).SCC, C.IsSink :=
  ⟨fun h0 hU ↦ (det_neg_of_mulVec_one_neg_of_unique_isSink hA hAe hU).ne h0,
    fun hnotU ↦ det_eq_zero_of_two_isSink hA (exists_two_isSink_of_not_unique hnotU)⟩

end ClassificationAndFarkas

/-! ### 5. Motzkin's Theorem -/

section MotzkinTheorem

open Fin.NatCast

/-- **Motzkin's Theorem (strict case)**: if `2 ≤ n` and `A : Matrix (Fin n) (Fin n) ℝ` is
entrywise nonnegative and satisfies the strict cyclic row-decreasing condition, then `0 < A.det`.
-/
theorem det_pos_of_nonneg_of_isStrictlyCyclicRowDecreasing {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (h0 : A.IsEntrywiseNonneg)
    (hA : IsStrictlyCyclicRowDecreasing A) : 0 < A.det := by
  have : NeZero n := ⟨by omega⟩
  have hrow : ∀ i : Fin n, 0 < (A *ᵥ 1) i := fun i ↦ by
    have hlt_step : cyclicStepDist i i < cyclicStepDist i (i + 1) := by
      rw [cyclicStepDist_self, cyclicStepDist_succ i hn]; exact zero_lt_one
    have hdiag_pos : 0 < A i i := lt_of_le_of_lt (h0.apply i (i + 1)) (hA i i (i + 1) hlt_step)
    have hle_sum : A i i ≤ (A *ᵥ 1) i := by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.single_le_sum (fun j _ ↦ h0.apply i j) (Finset.mem_univ i)
    exact lt_of_lt_of_le hdiag_pos hle_sum
  have hAdj : ∀ i : Fin n, (cyclicGapDigraph A).Adj i (i + 1) := fun i ↦ by
    rw [cyclicGapDigraph_adj_sub_one, add_sub_cancel_right]
    refine hA i i (i + 1) ?_
    rw [cyclicStepDist_self, cyclicStepDist_succ i hn]; exact zero_lt_one
  have hSC : (cyclicGapDigraph A).IsStronglyConnected := fun u v ↦ by
    have hwalk : ∀ (k : ℕ) (x : Fin n),
        Relation.ReflTransGen (cyclicGapDigraph A).Adj x (x + (k : Fin n)) := by
      intro k; induction k with
      | zero => intro x; rw [Nat.cast_zero, add_zero]
      | succ k ih =>
        intro x; rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact (ih x).tail (hAdj (x + (k : Fin n)))
    have hcast : u + ((cyclicStepDist u v : ℕ) : Fin n) = v := by
      have h1 : ((cyclicStepDist u v : ℕ) : Fin n) = v - u := by
        apply Fin.ext; rw [Fin.val_natCast, cyclicStepDist_def, Nat.mod_eq_of_lt (v - u).isLt]
      rw [h1, add_sub_cancel]
    simpa [hcast] using hwalk (cyclicStepDist u v) u
  have hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink := by
    let C₀ : (cyclicGapDigraph A).SCC := (cyclicGapDigraph A).toSCC 0
    have hmem : ∀ i : Fin n, i ∈ C₀.carrier := fun i ↦ by
      rw [Digraph.SCC.mem_carrier]; exact Digraph.toSCC_eq_iff.mpr ⟨hSC i 0, hSC 0 i⟩
    have hsink : C₀.IsSink := Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ hmem v
    refine ⟨C₀, hsink, fun C' _ ↦ ?_⟩
    obtain ⟨v, hv⟩ := C'.carrier_nonempty
    exact (hv : (cyclicGapDigraph A).toSCC v = C').symm.trans (hmem v)
  exact det_pos_of_mulVec_one_pos_of_unique_isSink hA.isCyclicRowDecreasing hrow hU

/-- **Motzkin's Theorem (weak case)**: if `A : Matrix (Fin n) (Fin n) ℝ` is entrywise nonnegative
and satisfies `(C1)`, then `0 ≤ A.det`. -/
theorem det_nonneg_of_nonneg_of_isCyclicRowDecreasing {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : A.IsEntrywiseNonneg) (hA : IsCyclicRowDecreasing A) : 0 ≤ A.det := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [det_fin_zero]; exact zero_le_one
    · have hn : n = 1 := by omega
      subst hn; rw [det_fin_one]; exact h0.apply 0 0
  · let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (n : ℝ) - cyclicStepDist i j
    have hB0 : B.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun i j ↦ by
      dsimp only [B, of_apply]
      have hlt : (cyclicStepDist i j : ℝ) < n := Nat.cast_lt.mpr (cyclicStepDist_lt i j)
      linarith
    have hB_strict : IsStrictlyCyclicRowDecreasing B := fun i j k hlt ↦ by
      dsimp only [B, of_apply]
      have hlt' : (cyclicStepDist i j : ℝ) < cyclicStepDist i k := Nat.cast_lt.mpr hlt
      linarith
    let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A + t • B
    have hf_pos : ∀ {t : ℝ}, 0 < t → 0 < (f t).det := fun {t} ht ↦ by
      refine det_pos_of_nonneg_of_isStrictlyCyclicRowDecreasing hn2
        (isEntrywiseNonneg_iff.mpr fun i j ↦ add_nonneg (h0.apply i j) (mul_nonneg ht.le
          (hB0.apply i j)))
        fun i j k hlt ↦ ?_
      have h1 : A i k ≤ A i j := hA i j k hlt.le
      have h2 : B i k < B i j := hB_strict i j k hlt
      change A i k + t * B i k < A i j + t * B i j; nlinarith
    have hcont : Continuous fun t : ℝ ↦ (f t).det :=
      (continuous_matrix fun i j ↦
        continuous_const.add (continuous_id.mul continuous_const)).matrix_det
    by_contra hneg; push Not at hneg
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨by simpa [f] using hneg.le, (hf_pos zero_lt_one).le⟩
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp only [f, zero_smul, add_zero] at ht0; linarith
    · exact (hf_pos htpos).ne' ht0

end MotzkinTheorem

/-! ### 6. Row-monotonic `±1` diagonal extension -/

section CyclicRowIncreasing

/-- A finite square matrix `A : Matrix (Fin n) (Fin n) R` satisfies the **cyclic row-increasing
condition** if every row weakly increases in the forward cyclic order starting from the diagonal:
`cyclicStepDist i j ≤ cyclicStepDist i k → A i j ≤ A i k`. -/
def IsCyclicRowIncreasing {n : ℕ} {R : Type*} [LE R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i j ≤ A i k

/-- Definitional expansion of `Papers.arxiv_2212_01788.IsCyclicRowIncreasing`. -/
theorem isCyclicRowIncreasing_def {n : ℕ} {R : Type*} [LE R] (A : Matrix (Fin n) (Fin n) R) :
    IsCyclicRowIncreasing A ↔
      ∀ i j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i j ≤ A i k := Iff.rfl

/-- Characterization of `Papers.arxiv_2212_01788.IsCyclicRowIncreasing`. -/
@[grind =]
theorem isCyclicRowIncreasing_iff {n : ℕ} {R : Type*} [LE R] {A : Matrix (Fin n) (Fin n) R} :
    IsCyclicRowIncreasing A ↔
      ∀ i j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i j ≤ A i k := Iff.rfl

/-- Negation converts cyclic row-increasing matrices into `(C1)` cyclic row-decreasing matrices.
-/
theorem isCyclicRowIncreasing_iff_neg_isCyclicRowDecreasing {n : ℕ} {R : Type*} [AddGroup R]
    [LE R] [AddLeftMono R] [AddRightMono R] {A : Matrix (Fin n) (Fin n) R} :
    IsCyclicRowIncreasing A ↔ IsCyclicRowDecreasing (-A) := by
  rw [isCyclicRowIncreasing_iff, isCyclicRowDecreasing_iff]
  constructor <;> intro h i j k hle
  · change -A i k ≤ -A i j; exact neg_le_neg_iff.mpr (h i j k hle)
  · exact neg_le_neg_iff.mp (h i j k hle)

/-- **Diagonal `±1` reduction**: if each row of `A : Matrix (Fin n) (Fin n) ℝ` is either cyclically
weakly decreasing or cyclically weakly increasing from the diagonal, then there exists a diagonal
sign vector `d : Fin n → ℝ` with `d i ∈ {1, -1}` such that `diagonal d * A` satisfies `(C1)` and
`A.det = (∏ i, d i) * (diagonal d * A).det`. -/
theorem exists_sign_diagonal_mul_isCyclicRowDecreasing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i : Fin n,
      (∀ j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j) ∨
      (∀ j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i j ≤ A i k)) :
    ∃ d : Fin n → ℝ,
      (∀ i : Fin n, d i = 1 ∨ d i = -1) ∧
      IsCyclicRowDecreasing (diagonal d * A) ∧
      A.det = (∏ i : Fin n, d i) * (diagonal d * A).det := by
  classical
  let d : Fin n → ℝ := fun i ↦
    if ∀ j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j then 1 else -1
  refine ⟨d, fun i ↦ ?_, fun i j k hle ↦ ?_, ?_⟩
  · dsimp only [d]; split_ifs <;> simp
  · rw [diagonal_mul, diagonal_mul]
    by_cases hdec : ∀ j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j
    · have hdi : d i = 1 := by dsimp only [d]; split_ifs; rfl
      rw [hdi, one_mul, one_mul]; exact hdec j k hle
    · have hinc := (hA i).resolve_left hdec
      have hdi : d i = -1 := by dsimp only [d]; split_ifs; rfl
      rw [hdi, neg_one_mul, neg_one_mul, neg_le_neg_iff]; exact hinc j k hle
  · have hd2 : diagonal d * (diagonal d * A) = A := by
      rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
      have hsq : (fun i : Fin n ↦ d i * d i) = fun _ ↦ 1 := funext fun i ↦ by
        dsimp only [d]; split_ifs <;> ring
      rw [hsq, diagonal_one, one_mul]
    calc A.det = (diagonal d * (diagonal d * A)).det := by rw [hd2]
      _ = (diagonal d).det * (diagonal d * A).det := det_mul _ _
      _ = (∏ i : Fin n, d i) * (diagonal d * A).det := by rw [det_diagonal]

end CyclicRowIncreasing

/-! ### 7. Figure 1 matrices and non-vacuity witnesses -/

section FigureOneAndWitnesses

/-- The first `5 × 5` matrix `A` from Figure 1 of Kager–Storm,
having a unique closed SCC `{1, 2, 3}` (0-indexed) and strictly positive determinant. -/
def figOneMatrixOne : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
  match i.val with
  | 0 => ![2, 1, 1, 1, 0] j | 1 => ![0, 1, 1, 0, 0] j | 2 => ![2, 1, 2, 2, 2] j
  | 3 => ![2, 1, 0, 2, 2] j | _ => ![1, 1, 1, 0, 2] j

/-- The `5 × 5` gap adjacency matrix `K` corresponding to
`Papers.arxiv_2212_01788.figOneMatrixOne`. -/
def figOneGapOne : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
  match i.val with
  | 0 => ![0, 1, 0, 0, 1] j | 1 => ![0, 0, 0, 1, 0] j | 2 => ![0, 1, 0, 0, 0] j
  | 3 => ![0, 1, 1, 0, 0] j | _ => ![1, 0, 0, 1, 0] j

/-- The second `5 × 5` matrix `A` from Figure 1 of Kager–Storm,
having two closed SCCs `{3}` and `{2, 4}` (0-indexed) and zero determinant. -/
def figOneMatrixTwo : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
  match i.val with
  | 0 => ![2, 2, 2, 1, 1] j | 1 => ![1, 3, 3, 2, 2] j | 2 => ![0, 0, 1, 1, 0] j
  | 3 => ![2, 2, 2, 2, 2] j | _ => ![1, 1, 0, 0, 1] j

/-- The `5 × 5` gap adjacency matrix `K` corresponding to
`Papers.arxiv_2212_01788.figOneMatrixTwo`. -/
def figOneGapTwo : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
  match i.val with
  | 0 => ![0, 0, 0, 1, 0] j | 1 => ![1, 0, 0, 1, 0] j | 2 => ![0, 0, 0, 0, 1] j
  | 3 => ![0, 0, 0, 0, 0] j | _ => ![0, 0, 1, 0, 0] j

private def figOneOneNat (i j : Fin 5) : ℕ :=
  match i.val with
  | 0 => ![2, 1, 1, 1, 0] j | 1 => ![0, 1, 1, 0, 0] j | 2 => ![2, 1, 2, 2, 2] j
  | 3 => ![2, 1, 0, 2, 2] j | _ => ![1, 1, 1, 0, 2] j

private def figOneGapOneNat (i j : Fin 5) : ℕ :=
  match i.val with
  | 0 => ![0, 1, 0, 0, 1] j | 1 => ![0, 0, 0, 1, 0] j | 2 => ![0, 1, 0, 0, 0] j
  | 3 => ![0, 1, 1, 0, 0] j | _ => ![1, 0, 0, 1, 0] j

private def figOneTwoNat (i j : Fin 5) : ℕ :=
  match i.val with
  | 0 => ![2, 2, 2, 1, 1] j | 1 => ![1, 3, 3, 2, 2] j | 2 => ![0, 0, 1, 1, 0] j
  | 3 => ![2, 2, 2, 2, 2] j | _ => ![1, 1, 0, 0, 1] j

private def figOneGapTwoNat (i j : Fin 5) : ℕ :=
  match i.val with
  | 0 => ![0, 0, 0, 1, 0] j | 1 => ![1, 0, 0, 1, 0] j | 2 => ![0, 0, 0, 0, 1] j
  | 3 => ![0, 0, 0, 0, 0] j | _ => ![0, 0, 1, 0, 0] j

private lemma figOneMatrixOne_apply (i j : Fin 5) :
    figOneMatrixOne i j = (figOneOneNat i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [figOneMatrixOne, figOneOneNat]

private lemma figOneGapOne_apply (i j : Fin 5) :
    figOneGapOne i j = (figOneGapOneNat i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [figOneGapOne, figOneGapOneNat]

private lemma figOneMatrixTwo_apply (i j : Fin 5) :
    figOneMatrixTwo i j = (figOneTwoNat i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [figOneMatrixTwo, figOneTwoNat]

private lemma figOneGapTwo_apply (i j : Fin 5) :
    figOneGapTwo i j = (figOneGapTwoNat i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [figOneGapTwo, figOneGapTwoNat]

private lemma cyclicGapMatrix_eq_of_nat {A G : Matrix (Fin 5) (Fin 5) ℝ}
    {f g : Fin 5 → Fin 5 → ℕ} (hA : ∀ i j, A i j = (f i j : ℝ))
    (hG : ∀ i j, G i j = (g i j : ℝ))
    (hdec : ∀ i j : Fin 5, (if f i j < f i (j - 1) then 1 else 0) = g i j) :
    cyclicGapMatrix A = G := by
  ext i j
  rw [cyclicGapMatrix_apply, hA, hA, hG, finRotate_symm_apply, Nat.cast_lt]
  have h := hdec i j
  by_cases hlt : f i j < f i (j - 1)
  · simp only [hlt, ↓reduceIte] at h ⊢; exact_mod_cast h
  · simp only [hlt, ↓reduceIte] at h ⊢; exact_mod_cast h

/-- `Papers.arxiv_2212_01788.figOneMatrixOne` satisfies the cyclic row-decreasing condition
`(C1)`. -/
theorem isCyclicRowDecreasing_figOneMatrixOne : IsCyclicRowDecreasing figOneMatrixOne := by
  rw [isCyclicRowDecreasing_iff_step_le]; intro i j hij
  rw [figOneMatrixOne_apply, figOneMatrixOne_apply, Nat.cast_le]
  revert i j hij; decide

/-- The gap matrix of `Papers.arxiv_2212_01788.figOneMatrixOne` equals
`Papers.arxiv_2212_01788.figOneGapOne`. -/
theorem cyclicGapMatrix_figOneMatrixOne :
    cyclicGapMatrix figOneMatrixOne = figOneGapOne :=
  cyclicGapMatrix_eq_of_nat figOneMatrixOne_apply figOneGapOne_apply (by decide)

private lemma figOneMatrixOne_adj_iff (i j : Fin 5) :
    (cyclicGapDigraph figOneMatrixOne).Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ (j = 1 ∨ j = 2)) ∨ (i = 4 ∧ (j = 0 ∨ j = 3)) := by
  rw [cyclicGapDigraph_adj_iff_cyclicGapMatrix_eq_one, cyclicGapMatrix_figOneMatrixOne,
    figOneGapOne_apply, Nat.cast_eq_one]
  revert i j; decide

/-- `cyclicGapDigraph figOneMatrixOne` has a unique closed (sink) SCC (with carrier
`{1, 2, 3}`). -/
theorem existsUnique_isSink_figOneMatrixOne :
    ∃! C : (cyclicGapDigraph figOneMatrixOne).SCC, C.IsSink := by
  let S : Set (Fin 5) := {1, 2, 3}
  have h13 : Relation.ReflTransGen (cyclicGapDigraph figOneMatrixOne).Adj 1 3 :=
    .single ((figOneMatrixOne_adj_iff 1 3).mpr (by decide))
  have h32 : Relation.ReflTransGen (cyclicGapDigraph figOneMatrixOne).Adj 3 2 :=
    .single ((figOneMatrixOne_adj_iff 3 2).mpr (by decide))
  have h21 : Relation.ReflTransGen (cyclicGapDigraph figOneMatrixOne).Adj 2 1 :=
    .single ((figOneMatrixOne_adj_iff 2 1).mpr (by decide))
  have hstrong : ∀ u ∈ S, ∀ v ∈ S,
      Relation.ReflTransGen (cyclicGapDigraph figOneMatrixOne).Adj u v := by
    intro u hu v hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    exacts [.refl, h13.trans h32, h13, h21, .refl, h21.trans h13, h32.trans h21, h32, .refl]
  have hclosed : ∀ u ∈ S, ∀ v : Fin 5,
      (cyclicGapDigraph figOneMatrixOne).Adj u v → v ∈ S := by
    intro u hu v huv; rw [figOneMatrixOne_adj_iff] at huv
    rcases hu with rfl | rfl | rfl <;> (revert v huv; decide)
  have hreach : ∀ u : Fin 5, Relation.ReflTransGen (cyclicGapDigraph figOneMatrixOne).Adj u 1 := by
    intro u; fin_cases u
    · exact .single ((figOneMatrixOne_adj_iff 0 1).mpr (by decide))
    · exact .refl
    · exact h21
    · exact h32.trans h21
    · exact .head ((figOneMatrixOne_adj_iff 4 0).mpr (by decide))
        (.single ((figOneMatrixOne_adj_iff 0 1).mpr (by decide)))
  obtain ⟨CB, hCB, _, huniq⟩ :=
    unique_isSink_of_closed_reachable (cyclicGapDigraph figOneMatrixOne) S (Or.inl rfl)
      hstrong hclosed hreach
  exact ⟨CB, hCB, huniq⟩

/-- `Papers.arxiv_2212_01788.figOneMatrixOne` has strictly positive determinant. -/
theorem det_pos_figOneMatrixOne : 0 < figOneMatrixOne.det := by
  have hrow : ∀ i : Fin 5, 0 < (figOneMatrixOne *ᵥ 1) i := fun i ↦ by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, figOneMatrixOne_apply]
    exact_mod_cast (by revert i; decide : 0 < ∑ j : Fin 5, figOneOneNat i j)
  exact det_pos_of_mulVec_one_pos_of_unique_isSink isCyclicRowDecreasing_figOneMatrixOne hrow
    existsUnique_isSink_figOneMatrixOne

/-- `Papers.arxiv_2212_01788.figOneMatrixTwo` satisfies the cyclic row-decreasing condition
`(C1)`. -/
theorem isCyclicRowDecreasing_figOneMatrixTwo : IsCyclicRowDecreasing figOneMatrixTwo := by
  rw [isCyclicRowDecreasing_iff_step_le]; intro i j hij
  rw [figOneMatrixTwo_apply, figOneMatrixTwo_apply, Nat.cast_le]
  revert i j hij; decide

/-- The gap matrix of `Papers.arxiv_2212_01788.figOneMatrixTwo` equals
`Papers.arxiv_2212_01788.figOneGapTwo`. -/
theorem cyclicGapMatrix_figOneMatrixTwo :
    cyclicGapMatrix figOneMatrixTwo = figOneGapTwo :=
  cyclicGapMatrix_eq_of_nat figOneMatrixTwo_apply figOneGapTwo_apply (by decide)

private lemma figOneMatrixTwo_adj_iff (i j : Fin 5) :
    (cyclicGapDigraph figOneMatrixTwo).Adj i j ↔
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ (j = 0 ∨ j = 3)) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) := by
  rw [cyclicGapDigraph_adj_iff_cyclicGapMatrix_eq_one, cyclicGapMatrix_figOneMatrixTwo,
    figOneGapTwo_apply, Nat.cast_eq_one]
  revert i j; decide

/-- `cyclicGapDigraph figOneMatrixTwo` has at least two distinct closed (sink) SCCs, namely
`toSCC 3` (carrier `{3}`) and `toSCC 2` (carrier `{2, 4}`). -/
theorem exists_two_isSink_figOneMatrixTwo :
    ∃ C₁ C₂ : (cyclicGapDigraph figOneMatrixTwo).SCC, C₁ ≠ C₂ ∧ C₁.IsSink ∧ C₂.IsSink := by
  have h3_strong : ∀ u ∈ ({3} : Set (Fin 5)), ∀ v ∈ ({3} : Set (Fin 5)),
      Relation.ReflTransGen (cyclicGapDigraph figOneMatrixTwo).Adj u v := by
    rintro u rfl v rfl; exact .refl
  have h3_closed : ∀ u ∈ ({3} : Set (Fin 5)), ∀ v : Fin 5,
      (cyclicGapDigraph figOneMatrixTwo).Adj u v → v ∈ ({3} : Set (Fin 5)) := by
    rintro u rfl v huv; rw [figOneMatrixTwo_adj_iff] at huv
    exact absurd huv (by revert v; decide)
  obtain ⟨hcar3, hsink3⟩ := Digraph.isSink_of_closed_adj h3_strong h3_closed (v := (3 : Fin 5)) rfl
  have h24 : Relation.ReflTransGen (cyclicGapDigraph figOneMatrixTwo).Adj 2 4 :=
    .single ((figOneMatrixTwo_adj_iff 2 4).mpr (by decide))
  have h42 : Relation.ReflTransGen (cyclicGapDigraph figOneMatrixTwo).Adj 4 2 :=
    .single ((figOneMatrixTwo_adj_iff 4 2).mpr (by decide))
  have h24_strong : ∀ u ∈ ({2, 4} : Set (Fin 5)), ∀ v ∈ ({2, 4} : Set (Fin 5)),
      Relation.ReflTransGen (cyclicGapDigraph figOneMatrixTwo).Adj u v := by
    intro u hu v hv; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [.refl, h24, h42, .refl]
  have h24_closed : ∀ u ∈ ({2, 4} : Set (Fin 5)), ∀ v : Fin 5,
      (cyclicGapDigraph figOneMatrixTwo).Adj u v → v ∈ ({2, 4} : Set (Fin 5)) := by
    intro u hu v huv; rw [figOneMatrixTwo_adj_iff] at huv
    rcases hu with rfl | rfl <;> (revert v huv; decide)
  obtain ⟨_, hsink2⟩ :=
    Digraph.isSink_of_closed_adj h24_strong h24_closed (v := (2 : Fin 5)) (Or.inl rfl)
  refine ⟨(cyclicGapDigraph figOneMatrixTwo).toSCC 3, (cyclicGapDigraph figOneMatrixTwo).toSCC 2,
    ?_, hsink3, hsink2⟩
  intro heq
  have h2mem : (2 : Fin 5) ∈ ((cyclicGapDigraph figOneMatrixTwo).toSCC 3).carrier := by
    rw [Digraph.SCC.mem_carrier, heq]
  rw [hcar3] at h2mem; simp at h2mem

/-- At least two closed (sink) SCCs exist for `Papers.arxiv_2212_01788.figOneMatrixTwo`
(cardinal witness). -/
theorem two_le_natCard_isSink_figOneMatrixTwo :
    2 ≤ Nat.card {C : (cyclicGapDigraph figOneMatrixTwo).SCC // C.IsSink} := by
  classical
  obtain ⟨C₁, C₂, hne, hC₁, hC₂⟩ := exists_two_isSink_figOneMatrixTwo
  let _ : Fintype {C : (cyclicGapDigraph figOneMatrixTwo).SCC // C.IsSink} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hsub : ({⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩} :
      Finset {C : (cyclicGapDigraph figOneMatrixTwo).SCC // C.IsSink}).card ≤
      Fintype.card {C : (cyclicGapDigraph figOneMatrixTwo).SCC // C.IsSink} :=
    Finset.card_le_univ _
  have hpair : ({⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩} :
      Finset {C : (cyclicGapDigraph figOneMatrixTwo).SCC // C.IsSink}).card = 2 := by
    rw [Finset.card_pair]; exact fun h ↦ hne (congrArg Subtype.val h)
  omega

/-- `Papers.arxiv_2212_01788.figOneMatrixTwo` has zero determinant. -/
theorem det_eq_zero_figOneMatrixTwo : figOneMatrixTwo.det = 0 :=
  det_eq_zero_of_two_isSink isCyclicRowDecreasing_figOneMatrixTwo exists_two_isSink_figOneMatrixTwo

/-- Case 2(a) `1 × 1` witness: the `1 × 1` zero matrix satisfies `(C1)`, has a unique closed SCC
which is null, admits no solution to `Aᵀ *ᵥ x = fun _ ↦ 1`, and has determinant `0`. -/
theorem exists_case2a_witness_oneByOne :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      IsCyclicRowDecreasing A ∧
      (∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
      (∃ C : (cyclicGapDigraph A).SCC, IsNullClosedSCC A C) ∧
      (¬ ∃ x : Fin 1 → ℝ, Aᵀ *ᵥ x = fun _ ↦ 1) ∧
      A.det = 0 := by
  refine ⟨0, fun i j k _ ↦ by simp, ?_, ?_, ?_, det_zero⟩
  · let C₀ : (cyclicGapDigraph (0 : Matrix (Fin 1) (Fin 1) ℝ)).SCC :=
      (cyclicGapDigraph (0 : Matrix (Fin 1) (Fin 1) ℝ)).toSCC 0
    have hsink : C₀.IsSink :=
      Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ by
        rw [Digraph.SCC.mem_carrier, Subsingleton.elim v 0]
    exact ⟨C₀, hsink, fun C _ ↦ by
      obtain ⟨v, hv⟩ := C.carrier_nonempty
      exact (hv : (cyclicGapDigraph (0 : Matrix (Fin 1) (Fin 1) ℝ)).toSCC v = C).symm.trans
        (congrArg _ (Subsingleton.elim v 0))⟩
  · refine ⟨(cyclicGapDigraph (0 : Matrix (Fin 1) (Fin 1) ℝ)).toSCC 0,
      Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ by
        rw [Digraph.SCC.mem_carrier, Subsingleton.elim v 0],
      fun hFund ↦ ?_⟩
    obtain ⟨x, hx⟩ := hFund.exists_fundamentalSolution
    have hv := congrFun (hx.transpose_mulVec_eq_one fun i j k _ ↦ by simp) 0
    simp at hv
  · rintro ⟨x, hx⟩; have hv := congrFun hx 0; simp at hv

/-- Case 2(a) `2 × 2` nontrivial witness: the symmetric `2 × 2` matrix with `1` on the diagonal
and `-1` off the diagonal satisfies `(C1)`, has a unique closed SCC (all of `Fin 2`) which is
null, admits no solution to `Aᵀ *ᵥ x = fun _ ↦ 1`, and has determinant `0`. -/
theorem exists_case2a_witness_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ IsCyclicRowDecreasing A ∧
      (∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
      (∃ C : (cyclicGapDigraph A).SCC, IsNullClosedSCC A C) ∧
      (¬ ∃ x : Fin 2 → ℝ, Aᵀ *ᵥ x = fun _ ↦ 1) ∧
      A.det = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
  have hne : A ≠ 0 := fun h0 ↦ by have hv := congr_fun₂ h0 0 0; simp [A] at hv
  have hcrd : IsCyclicRowDecreasing A := by
    rw [isCyclicRowDecreasing_iff_step_le]; intro i j hij
    fin_cases i <;> fin_cases j <;> (first | exact absurd rfl hij | (dsimp [A]; norm_num))
  have h01 : (cyclicGapDigraph A).Adj 0 1 := by
    rw [cyclicGapDigraph_adj_sub_one]; dsimp [A]; norm_num
  have h10 : (cyclicGapDigraph A).Adj 1 0 := by
    rw [cyclicGapDigraph_adj_sub_one]; dsimp [A]; norm_num
  let C₀ : (cyclicGapDigraph A).SCC := (cyclicGapDigraph A).toSCC 0
  have hmem : ∀ v : Fin 2, v ∈ C₀.carrier := fun v ↦ by
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff]
    fin_cases v <;> [exact ⟨.refl, .refl⟩; exact ⟨.single h10, .single h01⟩]
  have hsink : C₀.IsSink := Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ hmem v
  have hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink := ⟨C₀, hsink, fun C _ ↦ by
    obtain ⟨v, hv⟩ := C.carrier_nonempty
    exact (hv : (cyclicGapDigraph A).toSCC v = C).symm.trans (hmem v)⟩
  have hnosol : ¬ ∃ x : Fin 2 → ℝ, Aᵀ *ᵥ x = fun _ ↦ 1 := by
    rintro ⟨x, hx⟩; have h0 := congrFun hx 0; have h1 := congrFun hx 1
    simp [mulVec, dotProduct, Fin.sum_univ_two, A] at h0 h1; linarith
  have hNull : IsNullClosedSCC A C₀ := ⟨hsink, fun hFund ↦ hnosol
    ⟨hFund.exists_fundamentalSolution.choose,
      hFund.exists_fundamentalSolution.choose_spec.transpose_mulVec_eq_one hcrd⟩⟩
  refine ⟨A, hne, hcrd, hU, ⟨C₀, hNull⟩, hnosol, ?_⟩
  simp [det_fin_two, A]

/-- Case 2(c) `5 × 5` witness: shifting `Papers.arxiv_2212_01788.figOneMatrixOne` by `-2` in
every entry preserves `(C1)` and the unique closed SCC while giving strictly negative row sums, a
nonpositive solution
to `Aᵀ *ᵥ x = fun _ ↦ 1`, and strictly negative determinant. -/
theorem exists_case2c_witness_figOneShifted :
    let A : Matrix (Fin 5) (Fin 5) ℝ := figOneMatrixOne + Matrix.of fun _ _ ↦ -2
    IsCyclicRowDecreasing A ∧
    (∃! C : (cyclicGapDigraph A).SCC, C.IsSink) ∧
    (∀ i : Fin 5, (A *ᵥ 1) i < 0) ∧
    (∃ x : Fin 5 → ℝ, (Aᵀ *ᵥ x = fun _ ↦ 1) ∧ x ≤ 0) ∧
    A.det < 0 := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := figOneMatrixOne + Matrix.of fun _ _ ↦ -2
  have hcrd : IsCyclicRowDecreasing A := isCyclicRowDecreasing_figOneMatrixOne.add_rowConst _
  have hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink := by
    rw [cyclicGapDigraph_add_rowConst figOneMatrixOne _]; exact existsUnique_isSink_figOneMatrixOne
  have hAe : ∀ i : Fin 5, (A *ᵥ 1) i < 0 := fun i ↦ by
    have hsum : (A *ᵥ 1) i = (∑ j : Fin 5, (figOneOneNat i j : ℝ)) - 10 := by
      simp only [A, mulVec, dotProduct, Pi.one_apply, mul_one]
      simp_rw [Matrix.add_apply, Matrix.of_apply, figOneMatrixOne_apply, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_fin]
      ring
    rw [hsum, sub_lt_zero]
    exact_mod_cast (by decide : ∀ k : Fin 5, ∑ j : Fin 5, figOneOneNat k j < 10) i
  obtain ⟨x, hx0, hx⟩ := exists_nonpos_transpose_mulVec_eq_one hcrd hAe
  exact ⟨hcrd, hU, hAe, ⟨x, hx, hx0⟩, det_neg_of_mulVec_one_neg_of_unique_isSink hcrd hAe hU⟩

/-- Witness for `Papers.arxiv_2212_01788.IsCyclicRowIncreasing` and the diagonal `±1` extension:
`-figOneMatrixOne` is cyclically row-increasing, multiplying on the left by `-1 = diagonal (-1)`
recovers `figOneMatrixOne` (which satisfies `(C1)` and `0 < det`), and `(-figOneMatrixOne).det < 0`.
-/
theorem exists_isCyclicRowIncreasing_figOneNeg :
    let A : Matrix (Fin 5) (Fin 5) ℝ := -figOneMatrixOne
    IsCyclicRowIncreasing A ∧
    (∃ d : Fin 5 → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧
      IsCyclicRowDecreasing (diagonal d * A) ∧
      A.det = (∏ i : Fin 5, d i) * (diagonal d * A).det) ∧
    A.det < 0 := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := -figOneMatrixOne
  have hinc : IsCyclicRowIncreasing A := by
    rw [isCyclicRowIncreasing_iff_neg_isCyclicRowDecreasing]
    simpa [A] using isCyclicRowDecreasing_figOneMatrixOne
  have hdec_or_inc : ∀ i : Fin 5,
      (∀ j k : Fin 5, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j) ∨
      (∀ j k : Fin 5, cyclicStepDist i j ≤ cyclicStepDist i k → A i j ≤ A i k) :=
    fun i ↦ Or.inr (hinc i)
  have hdet : A.det < 0 := by
    simp only [A, det_neg, Fintype.card_fin]
    have hpow : (-1 : ℝ) ^ 5 = -1 := by norm_num
    rw [hpow, neg_one_mul, neg_lt_zero]
    exact det_pos_figOneMatrixOne
  exact ⟨hinc, exists_sign_diagonal_mul_isCyclicRowDecreasing A hdec_or_inc, hdet⟩

end FigureOneAndWitnesses

end Papers.arxiv_2212_01788
