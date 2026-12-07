module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14586.Basic

/-!
# Row Splitting, Column-Height Multiplicities, and $t$-Colored Partition Conjugation

Row-splitting equivalence `splitAtRowEquiv`, column-height multiplicity equivalence `colMultEquiv`,
$m$-modular diagram representations, and colorwise conjugation `conjColorwise` on
`Combinatorics.ColoredPartition` for Hunter Waldron,
*Bijective Approaches for Schmidt-Type Theorems* (`arXiv:2207.14586v2`).

## Main declarations

- `Papers.«arxiv-2207.14586».YoungDiagram.splitAtRowEquiv`: splitting a Young diagram with
  `lam.rowLen R = n` at row `R` into upper `R` rows and lower diagram.
- `Papers.«arxiv-2207.14586».YoungDiagram.colMultEquiv`: equivalence between Young diagrams with
  `ρ.colLen 0 ≤ m` and column-height multiplicities `Fin m → ℕ`.
- `Papers.«arxiv-2207.14586».YoungDiagram.modularShape`,
  `Papers.«arxiv-2207.14586».YoungDiagram.modularEntry`: `m`-modular diagram shape and cell entries
  for `2 ≤ m`.
- `Papers.«arxiv-2207.14586».ColoredPartition.equivSortedList`,
  `Papers.«arxiv-2207.14586».ColoredPartition.card_coloredPartition_two_three`,
  `Papers.«arxiv-2207.14586».ColoredPartition.conjColorwise`: descending `(size, color)` list
  equivalence, `(t = 2, n = 3)` count check, and colorwise conjugation involution.

## Source correspondence

- `arXiv:2207.14586v2`, Section 2 (`Preliminaries`): $t$-colored partitions, `t = 2, n = 3`
  check, and $m$-modular diagrams.
- `arXiv:2207.14586v2`, Sections 3–4 (auxiliary infrastructure): row splitting, column-height
  multiplicities, and colorwise conjugation.

## Formalization notes

- Section 2 (`final_draft.tex`, lines 381–399): the caption (`lines 397–398`) states that
  $(5, 4, 2, 1)$ and $(4, 3, 2, 1, 1)$ are conjugates, whereas $(5, 4, 2, 1)' = (4, 3, 2, 2, 1) \ne
  (4, 3, 2, 1, 1)$ (`YoungDiagram.conjugate_durfee_hook_figure_example`).
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

namespace YoungDiagram

open _root_.YoungDiagram

/-- Antitonicity of `i ↦ lam.rowLen i - n` on `Fin R`. -/
theorem splitUpper_anti (R n : ℕ) (lam : _root_.YoungDiagram) :
    Antitone (fun i : Fin R ↦ lam.rowLen i - n) :=
  fun _ _ hij ↦ Nat.sub_le_sub_right (lam.rowLen_anti _ _ hij) n

/-- Upper `R` rows of `lam` after subtracting `n` columns. -/
def splitUpper (R n : ℕ) (lam : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun i : Fin R ↦ lam.rowLen i - n) (splitUpper_anti R n lam)

/-- Row lengths of `splitUpper R n lam`. -/
theorem rowLen_splitUpper (R n : ℕ) (lam : _root_.YoungDiagram) (i : ℕ) :
    (splitUpper R n lam).rowLen i = if i < R then lam.rowLen i - n else 0 := by
  by_cases hi : i < R
  · rw [ite_eq_left hi]; exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right hi]; exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)

/-- `splitUpper R n lam` has at most `R` rows. -/
theorem colLen_zero_splitUpper_le (R n : ℕ) (lam : _root_.YoungDiagram) :
    (splitUpper R n lam).colLen 0 ≤ R :=
  colLen_zero_ofRowLensFin_le _ _

/-- Antitonicity of joining `ν` (widened by `n`) above `τ` when `τ.rowLen 0 = n`. -/
theorem splitJoin_anti (R n : ℕ) (ν τ : _root_.YoungDiagram) (hτ : τ.rowLen 0 = n) :
    Antitone (fun i : Fin (R + τ.colLen 0) ↦
      if (i : ℕ) < R then ν.rowLen i + n else τ.rowLen (i - R)) := fun i j hij ↦ by
  dsimp only; have hij' : (i : ℕ) ≤ j := hij
  split_ifs with hj hi hi
  · exact Nat.add_le_add_right (ν.rowLen_anti i j hij') n
  · omega
  · have := hτ ▸ τ.rowLen_anti 0 (j - R) (Nat.zero_le _); omega
  · exact τ.rowLen_anti (i - R) (j - R) (Nat.sub_le_sub_right hij' R)

/-- Joining `ν` (widened by `n`) above `τ` (with `τ.rowLen 0 = n`). -/
def splitJoin (R n : ℕ) (ν τ : _root_.YoungDiagram) (hτ : τ.rowLen 0 = n) :
    _root_.YoungDiagram :=
  ofRowLensFin _ (splitJoin_anti R n ν τ hτ)

/-- Row lengths of `splitJoin R n ν τ hτ`. -/
theorem rowLen_splitJoin (R n : ℕ) (ν τ : _root_.YoungDiagram) (hτ : τ.rowLen 0 = n) (i : ℕ) :
    (splitJoin R n ν τ hτ).rowLen i = if i < R then ν.rowLen i + n else τ.rowLen (i - R) := by
  by_cases hi : i < R + τ.colLen 0
  · rw [splitJoin, rowLen_ofRowLensFin _ (splitJoin_anti R n ν τ hτ) ⟨i, hi⟩]
  · rw [splitJoin, rowLen_ofRowLensFin_eq_zero_of_le _ (splitJoin_anti R n ν τ hτ) (not_lt.mp hi)]
    split_ifs with hR
    · omega
    · exact (rowLen_eq_zero_of_colLen_le (by omega : τ.colLen 0 ≤ i - R)).symm

/-- Splitting `lam` with `lam.rowLen R = n` at row `R` into `(ν, τ)`. -/
def splitAtRowEquiv (R n : ℕ) :
    { lam : _root_.YoungDiagram // lam.rowLen R = n } ≃
      { ν : _root_.YoungDiagram // ν.colLen 0 ≤ R } ×
        { τ : _root_.YoungDiagram // τ.rowLen 0 = n } where
  toFun lam := (⟨splitUpper R n lam.1, colLen_zero_ofRowLensFin_le _ _⟩,
    ⟨dropRows R lam.1, by rw [rowLen_dropRows, add_zero, lam.2]⟩)
  invFun p := ⟨splitJoin R n p.1.1 p.2.1 p.2.2, by
    rw [rowLen_splitJoin]; split_ifs with hR
    · omega
    · simp [p.2.2]⟩
  left_inv lam := Subtype.ext <| rowLen_injective <| funext fun i ↦ by
    dsimp only; rw [rowLen_splitJoin]; split_ifs with hR
    · rw [rowLen_splitUpper, ite_eq_left hR]; have := lam.1.rowLen_anti i R hR.le; omega
    · rw [rowLen_dropRows, Nat.add_sub_of_le (not_lt.mp hR)]
  right_inv p := by
    rcases p with ⟨⟨ν, hν⟩, ⟨τ, hτ⟩⟩
    ext1 <;> ext1 <;> refine rowLen_injective <| funext fun i ↦ ?_
    · rw [rowLen_splitUpper]; by_cases hi : i < R
      · rw [ite_eq_left hi, rowLen_splitJoin, ite_eq_left hi]; omega
      · rw [ite_eq_right hi]; exact (rowLen_eq_zero_of_colLen_le (hν.trans (not_lt.mp hi))).symm
    · rw [rowLen_dropRows, rowLen_splitJoin]; by_cases hi : R + i < R
      · omega
      · rw [ite_eq_right hi, Nat.add_sub_cancel_left]

@[simp] theorem rowLen_splitAtRowEquiv_fst {R n : ℕ}
    (lam : { lam : _root_.YoungDiagram // lam.rowLen R = n }) {i : ℕ} (hi : i < R) :
    (splitAtRowEquiv R n lam).1.1.rowLen i = lam.1.rowLen i - n := by
  change (splitUpper R n lam.1).rowLen i = _; rw [rowLen_splitUpper, ite_eq_left hi]

theorem splitAtRowEquiv_fst_eq_splitUpper {R n : ℕ}
    (lam : { lam : _root_.YoungDiagram // lam.rowLen R = n }) :
    (splitAtRowEquiv R n lam).1.1 = splitUpper R n lam.1 := by rfl

@[simp] theorem splitAtRowEquiv_snd_eq_dropRows {R n : ℕ}
    (lam : { lam : _root_.YoungDiagram // lam.rowLen R = n }) :
    (splitAtRowEquiv R n lam).2.1 = dropRows R lam.1 := by rfl

theorem splitAtRowEquiv_symm_eq_splitJoin {R n : ℕ}
    (p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ R } ×
      { τ : _root_.YoungDiagram // τ.rowLen 0 = n }) :
    ((splitAtRowEquiv R n).symm p).1 = splitJoin R n p.1.1 p.2.1 p.2.2 := by rfl

@[simp] theorem rowLen_splitAtRowEquiv_symm_lt {R n : ℕ}
    (p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ R } ×
      { τ : _root_.YoungDiagram // τ.rowLen 0 = n }) {i : ℕ} (hi : i < R) :
    ((splitAtRowEquiv R n).symm p).1.rowLen i = p.1.1.rowLen i + n := by
  change (splitJoin R n p.1.1 p.2.1 p.2.2).rowLen i = _; rw [rowLen_splitJoin, ite_eq_left hi]

@[simp] theorem rowLen_splitAtRowEquiv_symm_ge {R n : ℕ}
    (p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ R } ×
      { τ : _root_.YoungDiagram // τ.rowLen 0 = n }) {i : ℕ} (hi : R ≤ i) :
    ((splitAtRowEquiv R n).symm p).1.rowLen i = p.2.1.rowLen (i - R) := by
  change (splitJoin R n p.1.1 p.2.1 p.2.2).rowLen i = _
  rw [rowLen_splitJoin, ite_eq_right (not_lt.mpr hi)]

/-- First row length of `lam` recovered from `splitAtRowEquiv R n lam`. -/
theorem rowLen_zero_splitAtRowEquiv {R n : ℕ}
    (lam : { lam : _root_.YoungDiagram // lam.rowLen R = n }) :
    lam.1.rowLen 0 = if R = 0 then n else (splitAtRowEquiv R n lam).1.1.rowLen 0 + n := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [lam.2]
  · rw [ite_eq_right hR.ne', rowLen_splitAtRowEquiv_fst lam hR]
    have := lam.2 ▸ lam.1.rowLen_anti 0 R (Nat.zero_le R); omega

/-- Cardinality decomposition of `lam` under `splitAtRowEquiv R n`. -/
theorem card_splitAtRowEquiv {R n : ℕ} (lam : { lam : _root_.YoungDiagram // lam.rowLen R = n }) :
    lam.1.card =
      R * n + (splitAtRowEquiv R n lam).1.1.card + (splitAtRowEquiv R n lam).2.1.card := by
  have hsum := card_add_sum_take_rowLen R lam.1
  have hν : (splitAtRowEquiv R n lam).1.1.card = ∑ i ∈ Finset.range R, (lam.1.rowLen i - n) := by
    rw [card_eq_sum_range_rowLen _ (splitAtRowEquiv R n lam).1.2]
    exact Finset.sum_congr rfl fun i hi ↦ rowLen_splitAtRowEquiv_fst lam (Finset.mem_range.mp hi)
  have htake : ∑ i ∈ Finset.range R, lam.1.rowLen i =
      R * n + (splitAtRowEquiv R n lam).1.1.card := by
    rw [hν, show R * n = ∑ _i ∈ Finset.range R, n from by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := lam.2 ▸ lam.1.rowLen_anti i R (Finset.mem_range.mp hi).le; omega
  rw [← hsum, htake, splitAtRowEquiv_snd_eq_dropRows]; omega

private theorem replicate_sum_eq_transpose_rowLens {m : ℕ}
    (ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m }) :
    (∑ h : Fin m, Multiset.replicate
      ((ρ.1.transpose.rowLens : Multiset ℕ).count (h.1 + 1)) (h.1 + 1)) =
      (ρ.1.transpose.rowLens : Multiset ℕ) := by
  rw [Multiset.ext]; intro x; rw [Multiset.count_sum']
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [Multiset.count_replicate, Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const_zero]
    exact (Multiset.count_eq_zero.mpr fun h0 ↦
      (ρ.1.transpose.pos_of_mem_rowLens 0 (Multiset.mem_coe.mp h0)).ne' rfl).symm
  · by_cases hxm : x ≤ m
    · let h₀ : Fin m := ⟨x - 1, by omega⟩
      rw [Finset.sum_eq_single h₀ (fun h _ hh ↦ by
        rw [Multiset.count_replicate, ite_eq_right]
        intro heq; apply hh; apply Fin.ext; dsimp only [h₀]; omega)
        (fun h ↦ absurd (Finset.mem_univ h₀) h)]
      simp [h₀, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)]
    · rw [Finset.sum_eq_zero fun h _ ↦ by
        rw [Multiset.count_replicate, ite_eq_right]; intro heq; have := h.isLt; omega]
      symm; refine Multiset.count_eq_zero.mpr fun hxmem ↦ ?_
      rw [Multiset.mem_coe, rowLens, List.mem_map] at hxmem
      obtain ⟨j, _, rfl⟩ := hxmem; rw [rowLen_transpose] at hxm
      exact hxm ((ρ.1.colLen_anti 0 j j.zero_le).trans ρ.2)

/-- Equivalence between Young diagrams with `ρ.colLen 0 ≤ m` and column-height multiplicities
`Fin m → ℕ`. -/
def colMultEquiv (m : ℕ) : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m } ≃ (Fin m → ℕ) where
  toFun ρ h := (ρ.1.transpose.rowLens : Multiset ℕ).count (h.1 + 1)
  invFun c :=
    let p : Nat.Partition (∑ h : Fin m, (h.1 + 1) * c h) :=
      { parts := ∑ h : Fin m, Multiset.replicate (c h) (h.1 + 1)
        parts_pos := fun hx ↦ by
          rw [Multiset.mem_sum] at hx; obtain ⟨h, _, hx⟩ := hx
          rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.succ_pos _
        parts_sum := by
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha,
              Multiset.sum_replicate, smul_eq_mul, mul_comm] }
    ⟨(ofPartition p).transpose, by
      rw [colLen_transpose, rowLen_ofPartition]
      rcases hlen : (p.parts.sort (· ≥ ·)).length with _ | k
      · simp [hlen]
      · rw [List.getD_eq_getElem _ _ (by omega)]
        have hmem : (p.parts.sort (· ≥ ·))[0] ∈ p.parts :=
          (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega))
        dsimp [p] at hmem; rw [Multiset.mem_sum] at hmem; obtain ⟨h, _, hmem⟩ := hmem
        rw [(Multiset.mem_replicate.mp hmem).2]; exact h.isLt⟩
  left_inv ρ := Subtype.ext <| by
    dsimp only; conv_rhs => rw [← transpose_transpose ρ.1]
    congr 1; refine rowLen_injective <| funext fun i ↦ ?_
    rw [← getD_rowLens, ← getD_rowLens, rowLens_ofPartition_eq_sort_parts]
    dsimp only; rw [replicate_sum_eq_transpose_rowLens ρ, sort_coe_rowLens]
  right_inv c := funext fun h ↦ by
    dsimp only; rw [transpose_transpose, rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
    rw [Multiset.count_sum', Finset.sum_eq_single h (fun h' _ hh' ↦ by
      rw [Multiset.count_replicate, ite_eq_right]; intro heq; exact hh' (Fin.ext (by omega)))
      (fun hmem ↦ absurd (Finset.mem_univ h) hmem)]
    simp

@[simp] theorem colMultEquiv_apply (m : ℕ) (ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m })
    (h : Fin m) : colMultEquiv m ρ h = (ρ.1.transpose.rowLens : Multiset ℕ).count (h.1 + 1) := by
  rfl

/-- First row length equals the total column count `∑ h, colMultEquiv m ρ h`. -/
theorem rowLen_zero_eq_sum_colMultEquiv (m : ℕ)
    (ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m }) :
    ρ.1.rowLen 0 = ∑ h : Fin m, colMultEquiv m ρ h := by
  have hcard : ρ.1.rowLen 0 = (ρ.1.transpose.rowLens : Multiset ℕ).card := by
    rw [Multiset.coe_card, length_rowLens, colLen_transpose]
  rw [hcard, ← replicate_sum_eq_transpose_rowLens ρ, Multiset.card_sum]; simp

/-- Total cell count equals `∑ h, (h + 1) * colMultEquiv m ρ h`. -/
theorem card_eq_sum_colMultEquiv (m : ℕ) (ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m }) :
    ρ.1.card = ∑ h : Fin m, (h.1 + 1) * colMultEquiv m ρ h := by
  have hsum : ρ.1.card = (ρ.1.transpose.rowLens : Multiset ℕ).sum := by
    rw [Multiset.sum_coe, sum_rowLens_eq_card, card_transpose]
  rw [hsum, ← replicate_sum_eq_transpose_rowLens ρ, Multiset.sum_sum]; simp [smul_eq_mul, mul_comm]

private theorem sum_range_even_one (H : ℕ) :
    ∑ i ∈ Finset.range H, (if Even i then 1 else 0) = (H + 1) / 2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd H with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [show Even (k + k) from ⟨k, rfl⟩]; omega
    · simp [show ¬ Even (2 * k + 1) from Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]; omega

private theorem multiset_map_finset_sum {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (g : β → ℕ) : (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

/-- The `(2, 1)`-Schmidt weight expressed in column-height multiplicities. -/
theorem schmidtWeight_two_one_eq_sum_colMultEquiv (m : ℕ)
    (ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m }) :
    schmidtWeight 2 1 ρ.1 = ∑ h : Fin m, ((h.1 + 2) / 2) * colMultEquiv m ρ h := by
  let f : ℕ × ℕ → ℕ := fun c ↦ if Even c.1 then 1 else 0
  have hrow : ∑ c ∈ ρ.1.cells, f c = schmidtWeight 2 1 ρ.1 := by
    let K := ρ.1.colLen 0
    rw [sum_cells_eq_sum_range ρ.1 (by omega : ρ.1.colLen 0 ≤ 2 * K) f,
      schmidtWeight_eq_sum_range_of_le (by decide : 1 ≤ 2) ρ.1
        (by omega : ρ.1.colLen 0 ≤ K * 2)]
    rw [Finset.sum_congr rfl fun i _ ↦ (by split_ifs <;> simp :
      ∑ _j ∈ Finset.range (ρ.1.rowLen i), (if Even i then 1 else 0) =
        if Even i then ρ.1.rowLen i else 0)]
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, show 2 * K + 0 = K * 2 from by omega,
        ite_eq_left ⟨K, by omega⟩, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨K, by omega⟩), add_zero]
      simp [mul_comm K 2]
  have hcol : ∑ c ∈ ρ.1.cells, f c = ∑ h : Fin m, ((h.1 + 2) / 2) * colMultEquiv m ρ h := by
    rw [sum_cells_eq_sum_range_col ρ.1 le_rfl f,
      Finset.sum_congr rfl fun j _ ↦ sum_range_even_one (ρ.1.colLen j), ← colLen_transpose ρ.1 0]
    simp_rw [← rowLen_transpose ρ.1]
    rw [← sum_map_coe_rowLens ρ.1.transpose (fun H ↦ (H + 1) / 2),
      ← replicate_sum_eq_transpose_rowLens ρ, multiset_map_finset_sum, Multiset.sum_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm, colMultEquiv_apply,
      show h.1 + 1 + 1 = h.1 + 2 from rfl]
  exact hrow.symm.trans hcol

/-- First row length of `(colMultEquiv m).symm c` equals `∑ h, c h`. -/
theorem rowLen_zero_colMultEquiv_symm (m : ℕ) (c : Fin m → ℕ) :
    ((colMultEquiv m).symm c).1.rowLen 0 = ∑ h : Fin m, c h := by
  rw [rowLen_zero_eq_sum_colMultEquiv]; simp only [Equiv.apply_symm_apply]

/-- `(2, 1)`-Schmidt weight of `(colMultEquiv m).symm c`. -/
theorem schmidtWeight_two_one_colMultEquiv_symm (m : ℕ) (c : Fin m → ℕ) :
    schmidtWeight 2 1 ((colMultEquiv m).symm c).1 = ∑ h : Fin m, ((h.1 + 2) / 2) * c h := by
  rw [schmidtWeight_two_one_eq_sum_colMultEquiv]; simp only [Equiv.apply_symm_apply]

/-- Antitonicity of `i ↦ (lam.rowLen i + m - 1) / m`. -/
theorem modularShape_anti (m : ℕ) (lam : _root_.YoungDiagram) :
    Antitone (fun i : Fin (lam.colLen 0) ↦ (lam.rowLen i + m - 1) / m) :=
  fun _ _ hij ↦ Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right (lam.rowLen_anti _ _ hij) m) 1)

/-- Underlying Young diagram `ν` of the `m`-modular diagram of `lam` (`ν_i = ⌈lam_i / m⌉` for
`1 ≤ m`). -/
def modularShape (m : ℕ) (lam : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun i : Fin (lam.colLen 0) ↦ (lam.rowLen i + m - 1) / m)
    (modularShape_anti m lam)

/-- Row lengths of `modularShape m lam`. -/
theorem rowLen_modularShape (m : ℕ) (lam : _root_.YoungDiagram) (i : ℕ) :
    (modularShape m lam).rowLen i = (lam.rowLen i + m - 1) / m := by
  by_cases hi : i < lam.colLen 0
  · rw [modularShape, rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
  · rw [modularShape, rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      rowLen_eq_zero_of_colLen_le (not_lt.mp hi)]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.div_eq_of_lt (by omega)).symm

/-- Cell entry at `(i, j)` in the `m`-modular diagram of `lam` (`0` outside `modularShape m lam`,
the remainder `1 ≤ r_i ≤ m` at the rightmost cell of row `i`, and `m` to its left). -/
def modularEntry (m : ℕ) (lam : _root_.YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  if (c.1, c.2 + 1) ∈ modularShape m lam then m
  else if c ∈ modularShape m lam then lam.rowLen c.1 - m * c.2 else 0

/-- Definitional unfolding of `modularEntry`. -/
theorem modularEntry_def (m : ℕ) (lam : _root_.YoungDiagram) (c : ℕ × ℕ) :
    modularEntry m lam c =
      if (c.1, c.2 + 1) ∈ modularShape m lam then m
      else if c ∈ modularShape m lam then lam.rowLen c.1 - m * c.2 else 0 := by rfl

/-- Row sum of `modularEntry m lam` recovers `lam.rowLen i` for `1 ≤ m`. -/
theorem sum_modularEntry_row {m : ℕ} (hm : 1 ≤ m) (lam : _root_.YoungDiagram) (i : ℕ) :
    ∑ j ∈ Finset.range ((modularShape m lam).rowLen i), modularEntry m lam (i, j) =
      lam.rowLen i := by
  rcases Nat.eq_zero_or_pos (lam.rowLen i) with h0 | hpos
  · have hs0 : (modularShape m lam).rowLen i = 0 := by
      rw [rowLen_modularShape, h0]; exact Nat.div_eq_of_lt (by omega)
    simp [hs0, h0]
  · have hq : 1 ≤ (modularShape m lam).rowLen i := by
      rw [rowLen_modularShape]; exact Nat.div_pos (by omega) hm
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (modularShape m lam).rowLen i ≠ 0)
    rw [hk, Finset.sum_range_succ]
    have hleft : ∑ j ∈ Finset.range k, modularEntry m lam (i, j) = m * k := by
      have hterm : ∀ j ∈ Finset.range k, modularEntry m lam (i, j) = m := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp only [modularEntry, mem_iff_lt_rowLen, hk]
        rw [ite_eq_left (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hlast : modularEntry m lam (i, k) = lam.rowLen i - m * k := by
      simp only [modularEntry, mem_iff_lt_rowLen, hk]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hle_mk : m * k < lam.rowLen i := by
      have hlt : k < (lam.rowLen i + m - 1) / m := by
        rw [← rowLen_modularShape m lam i, hk]; exact Nat.lt_succ_self k
      rw [Nat.lt_div_iff_mul_lt hm, Nat.mul_comm] at hlt; omega
    rw [hleft, hlast]; omega

/-- Antitonicity of `i ↦ (lam.rowLen i - 1) / m`. -/
theorem modularQuotientShape_anti (m : ℕ) (lam : _root_.YoungDiagram) :
    Antitone (fun i : Fin (lam.colLen 0) ↦ (lam.rowLen i - 1) / m) :=
  fun _ _ hij ↦ Nat.div_le_div_right (Nat.sub_le_sub_right (lam.rowLen_anti _ _ hij) 1)

/-- Quotient Young diagram `ν` in the `m`-modular decomposition `lam_i = m * ν_i + r_i` with
`1 ≤ r_i ≤ m` (`ν_i = (lam_i - 1) / m` for `1 ≤ m`). -/
def modularQuotientShape (m : ℕ) (lam : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun i : Fin (lam.colLen 0) ↦ (lam.rowLen i - 1) / m)
    (modularQuotientShape_anti m lam)

/-- Row lengths of `modularQuotientShape m lam`. -/
theorem rowLen_modularQuotientShape (m : ℕ) (lam : _root_.YoungDiagram) (i : ℕ) :
    (modularQuotientShape m lam).rowLen i = (lam.rowLen i - 1) / m := by
  by_cases hi : i < lam.colLen 0
  · rw [modularQuotientShape, rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
  · rw [modularQuotientShape, rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      rowLen_eq_zero_of_colLen_le (not_lt.mp hi)]
    simp

/-- For `1 ≤ m`, positive rows of `modularShape m lam` exceed those of
`modularQuotientShape m lam` by `1`. -/
theorem rowLen_modularShape_eq_succ_modularQuotientShape {m : ℕ} (hm : 1 ≤ m)
    (lam : _root_.YoungDiagram) (i : ℕ) :
    (modularShape m lam).rowLen i =
      if 0 < lam.rowLen i then (modularQuotientShape m lam).rowLen i + 1 else 0 := by
  rw [rowLen_modularShape, rowLen_modularQuotientShape]
  rcases Nat.eq_zero_or_pos (lam.rowLen i) with h0 | hpos
  · simp only [h0, lt_self_iff_false, ↓reduceIte, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · simp only [hpos, ↓reduceIte]
    have hsplit : lam.rowLen i + m - 1 = (lam.rowLen i - 1) + m := by omega
    rw [hsplit, Nat.add_div_right _ (by omega)]

/-- For `1 ≤ m` and `0 < lam.rowLen i`, `lam.rowLen i = m * ν_i + r_i` where
`ν_i = (modularQuotientShape m lam).rowLen i` and `r_i = modularEntry m lam (i, ν_i)`. -/
theorem rowLen_eq_mul_modularQuotientShape_add_modularEntry {m : ℕ} (hm : 1 ≤ m)
    (lam : _root_.YoungDiagram) {i : ℕ} (hi : 0 < lam.rowLen i) :
    lam.rowLen i =
      m * (modularQuotientShape m lam).rowLen i +
        modularEntry m lam (i, (modularQuotientShape m lam).rowLen i) := by
  have hshape : (modularShape m lam).rowLen i = (modularQuotientShape m lam).rowLen i + 1 := by
    rw [rowLen_modularShape_eq_succ_modularQuotientShape hm lam i, ite_eq_left hi]
  have hsum := sum_modularEntry_row hm lam i
  rw [hshape, Finset.sum_range_succ] at hsum
  have hleft :
      ∑ j ∈ Finset.range ((modularQuotientShape m lam).rowLen i), modularEntry m lam (i, j) =
        m * (modularQuotientShape m lam).rowLen i := by
    have hterm :
        ∀ j ∈ Finset.range ((modularQuotientShape m lam).rowLen i),
          modularEntry m lam (i, j) = m := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp only [modularEntry, mem_iff_lt_rowLen, hshape]
      rw [ite_eq_left (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [hleft] at hsum
  exact hsum.symm

/-- Concrete Section 2 verification (`(5, 4, 2, 1)` conjugate `(4, 3, 2, 2, 1)` with Durfee
square size `2`, hook length `6` at `(1, 0)` of the second tableau `(4, 3, 2, 1, 1)`, and
non-conjugacy of `(5, 4, 2, 1)` and `(4, 3, 2, 1, 1)`). -/
theorem conjugate_durfee_hook_figure_example :
    let μ := _root_.YoungDiagram.ofRowLensFin ![5, 4, 2, 1] (by decide)
    let μ_conj := _root_.YoungDiagram.ofRowLensFin ![4, 3, 2, 2, 1] (by decide)
    let μ' := _root_.YoungDiagram.ofRowLensFin ![4, 3, 2, 1, 1] (by decide)
    μ.transpose = μ_conj ∧ μ.durfeeLen = 2 ∧ μ'.hookLength (1, 0) = 6 ∧ μ.transpose ≠ μ' := by
  dsimp only
  set μ := ofRowLensFin (n := 4) ![5, 4, 2, 1] (by decide)
  set μ_conj := ofRowLensFin (n := 5) ![4, 3, 2, 2, 1] (by decide)
  set μ' := ofRowLensFin (n := 5) ![4, 3, 2, 1, 1] (by decide)
  have hμ_row : ∀ i, μ.rowLen i =
      if hi : i < 4 then (![5, 4, 2, 1] : Fin 4 → ℕ) ⟨i, hi⟩ else 0 := fun i ↦ by
    split_ifs with hi
    · exact rowLen_ofRowLensFin (n := 4) _ _ ⟨i, hi⟩
    · exact rowLen_ofRowLensFin_eq_zero_of_le (n := 4) _ _ (not_lt.mp hi)
  have hμ_conj_row : ∀ i, μ_conj.rowLen i =
      if hi : i < 5 then (![4, 3, 2, 2, 1] : Fin 5 → ℕ) ⟨i, hi⟩ else 0 := fun i ↦ by
    split_ifs with hi
    · exact rowLen_ofRowLensFin (n := 5) _ _ ⟨i, hi⟩
    · exact rowLen_ofRowLensFin_eq_zero_of_le (n := 5) _ _ (not_lt.mp hi)
  have hμ'_row : ∀ i, μ'.rowLen i =
      if hi : i < 5 then (![4, 3, 2, 1, 1] : Fin 5 → ℕ) ⟨i, hi⟩ else 0 := fun i ↦ by
    split_ifs with hi
    · exact rowLen_ofRowLensFin (n := 5) _ _ ⟨i, hi⟩
    · exact rowLen_ofRowLensFin_eq_zero_of_le (n := 5) _ _ (not_lt.mp hi)
  have htrans : μ.transpose = μ_conj := by
    refine _root_.YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
    rw [mem_cells, mem_cells, mem_transpose, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
      hμ_row, hμ_conj_row]
    dsimp only [Prod.swap]
    by_cases hj : j < 4 <;> by_cases hi : i < 5
    · rw [dite_eq_left hj, dite_eq_left hi]
      match j, i with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 => decide +revert
    · rw [dite_eq_left hj, dite_eq_right hi]
      match j with
      | 0 => change i < 5 ↔ 0 < 0; omega
      | 1 => change i < 4 ↔ 1 < 0; omega
      | 2 => change i < 2 ↔ 2 < 0; omega
      | 3 => change i < 1 ↔ 3 < 0; omega
    · rw [dite_eq_right hj, dite_eq_left hi]
      match i with
      | 0 => change 0 < 0 ↔ j < 4; omega
      | 1 => change 1 < 0 ↔ j < 3; omega
      | 2 => change 2 < 0 ↔ j < 2; omega
      | 3 => change 3 < 0 ↔ j < 2; omega
      | 4 => change 4 < 0 ↔ j < 1; omega
    · rw [dite_eq_right hj, dite_eq_right hi]
      omega
  refine ⟨htrans, ?_, ?_, ?_⟩
  · have hlt2 : 1 < μ.durfeeLen := by
      rw [← diag_mem_iff_lt_durfeeLen, mem_iff_lt_rowLen, hμ_row]
      simp only [Nat.reduceLT, ↓reduceDIte]
      decide
    have hge2 : ¬ 2 < μ.durfeeLen := by
      rw [← diag_mem_iff_lt_durfeeLen, mem_iff_lt_rowLen, hμ_row]
      simp only [Nat.reduceLT, ↓reduceDIte]
      decide
    omega
  · have hcol0 : μ'.colLen 0 = 5 := by
      have hle : μ'.colLen 0 ≤ 5 := colLen_zero_ofRowLensFin_le (n := 5) _ _
      have hgt : 4 < μ'.colLen 0 := by
        rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hμ'_row]
        simp only [Nat.reduceLT, ↓reduceDIte]
        decide
      omega
    have hrow1 : μ'.rowLen 1 = 3 := by
      rw [hμ'_row]
      simp only [Nat.reduceLT, ↓reduceDIte]
      rfl
    rw [hookLength_def, armLength_def, legLength_def, hrow1, hcol0]
    decide
  · intro h
    have h3 : μ_conj.rowLen 3 = μ'.rowLen 3 :=
      congrArg (fun d ↦ d.rowLen 3) (htrans.symm.trans h)
    rw [hμ_conj_row, hμ'_row] at h3
    simp only [Nat.reduceLT, ↓reduceDIte] at h3
    change (2 : ℕ) = 1 at h3
    omega

/-- Concrete Section 2 verification of the `2`-modular diagram of `(11, 10, 6, 3, 1)`
(`(modularShape 2 lam).rowLens = [6, 5, 3, 2, 1]` and representative cell entries). -/
theorem twoModular_figure_example :
    let lam := _root_.YoungDiagram.ofRowLensFin ![11, 10, 6, 3, 1] (by decide)
    (modularShape 2 lam).rowLens = [6, 5, 3, 2, 1] ∧
      modularEntry 2 lam (0, 0) = 2 ∧
      modularEntry 2 lam (0, 5) = 1 ∧
      modularEntry 2 lam (3, 1) = 1 ∧
      modularEntry 2 lam (4, 0) = 1 := by
  dsimp only
  set lam := ofRowLensFin (n := 5) ![11, 10, 6, 3, 1] (by decide)
  have hlam : ∀ i, lam.rowLen i =
      if hi : i < 5 then (![11, 10, 6, 3, 1] : Fin 5 → ℕ) ⟨i, hi⟩ else 0 := fun i ↦ by
    split_ifs with hi
    · exact rowLen_ofRowLensFin (n := 5) _ _ ⟨i, hi⟩
    · exact rowLen_ofRowLensFin_eq_zero_of_le (n := 5) _ _ (not_lt.mp hi)
  have hmod_row : ∀ i, (modularShape 2 lam).rowLen i = (lam.rowLen i + 1) / 2 := fun i ↦ by
    rw [rowLen_modularShape]; rfl
  have hr0 : (modularShape 2 lam).rowLen 0 = 6 := by
    rw [hmod_row, hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; decide
  have hr1 : (modularShape 2 lam).rowLen 1 = 5 := by
    rw [hmod_row, hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; decide
  have hr2 : (modularShape 2 lam).rowLen 2 = 3 := by
    rw [hmod_row, hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; decide
  have hr3 : (modularShape 2 lam).rowLen 3 = 2 := by
    rw [hmod_row, hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; decide
  have hr4 : (modularShape 2 lam).rowLen 4 = 1 := by
    rw [hmod_row, hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; decide
  have hr5 : (modularShape 2 lam).rowLen 5 = 0 := by
    rw [hmod_row, hlam]; simp only [lt_self_iff_false, ↓reduceDIte]
  have hcol0 : (modularShape 2 lam).colLen 0 = 5 := by
    have hgt : 4 < (modularShape 2 lam).colLen 0 := by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hr4]; decide
    have hle : (modularShape 2 lam).colLen 0 ≤ 5 := by
      by_contra hlt
      have h5 : (5, 0) ∈ modularShape 2 lam := mem_iff_lt_colLen.mpr (by omega)
      rw [mem_iff_lt_rowLen, hr5] at h5; omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rowLens, hcol0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, hr0, hr1, hr2, hr3, hr4]
  · simp only [modularEntry, mem_iff_lt_rowLen, hr0]
    rw [ite_eq_left (by decide : 0 + 1 < 6)]
  · have hl0 : lam.rowLen 0 = 11 := by
      rw [hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; rfl
    simp only [modularEntry, mem_iff_lt_rowLen, hr0, hl0]
    rw [ite_eq_right (by decide : ¬ 5 + 1 < 6), ite_eq_left (by decide : 5 < 6)]
  · have hl3 : lam.rowLen 3 = 3 := by
      rw [hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; rfl
    simp only [modularEntry, mem_iff_lt_rowLen, hr3, hl3]
    rw [ite_eq_right (by decide : ¬ 1 + 1 < 2), ite_eq_left (by decide : 1 < 2)]
  · have hl4 : lam.rowLen 4 = 1 := by
      rw [hlam]; simp only [Nat.reduceLT, ↓reduceDIte]; rfl
    simp only [modularEntry, mem_iff_lt_rowLen, hr4, hl4]
    rw [ite_eq_right (by decide : ¬ 0 + 1 < 1), ite_eq_left (by decide : 0 < 1)]

end YoungDiagram

namespace ColoredPartition

open Combinatorics

/-- Number of parts of `Λ` having color `c`. -/
def colorCount {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (c : ℕ) : ℕ :=
  (Λ.parts.filter (·.2 = c)).card

/-- Definitional unfolding of `colorCount`. -/
theorem colorCount_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (c : ℕ) :
    colorCount Λ c = (Λ.parts.filter (·.2 = c)).card := by rfl

@[simp] theorem colorCount_empty (α : ℕ → ℕ) (c : ℕ) :
    colorCount (ColoredPartition.empty α) c = 0 := by
  simp [colorCount_def]

/-- In a `t`-colored partition, `colorCount Λ c = 0` for `t ≤ c`. -/
theorem colorCount_eq_zero_of_le {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) {c : ℕ}
    (hc : t ≤ c) : colorCount Λ c = 0 := by
  rw [colorCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact fun p hp hpc ↦ (Λ.parts_color hp).not_ge (hpc ▸ hc)

private lemma sum_filter_snd_eq_self (s : Multiset (ℕ × ℕ)) (t : ℕ) (hs : ∀ p ∈ s, p.2 < t) :
    (∑ c ∈ Finset.range t, s.filter (·.2 = c)) = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a.2 < t := hs a (Multiset.mem_cons_self _ _)
    have hsplit : (∑ c ∈ Finset.range t, (a ::ₘ s).filter (·.2 = c)) =
        ∑ c ∈ Finset.range t, ((if c = a.2 then {a} else 0) + s.filter (·.2 = c)) :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases hca : c = a.2
        · simp [Multiset.filter_cons_of_pos, hca]
        · simp [Multiset.filter_cons_of_neg, hca, ne_comm.mp hca]
    rw [hsplit, Finset.sum_add_distrib, ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp),
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr ha), Multiset.singleton_add]

/-- The color counts over `Finset.range t` sum to the total number of parts of `Λ`. -/
theorem sum_colorCount_const {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    ∑ c ∈ Finset.range t, colorCount Λ c = Λ.parts.card := by
  simp_rw [colorCount_def]
  rw [← Multiset.card_sum, sum_filter_snd_eq_self Λ.parts t (fun _ hp ↦ Λ.parts_color hp)]

/-- Transitivity of descending `(size, color)` order on `ℕ × ℕ`. -/
theorem isTrans_partDesc :
    IsTrans (ℕ × ℕ) (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) :=
  ⟨fun _ _ _ h1 h2 ↦ by omega⟩

/-- Antisymmetry of descending `(size, color)` order on `ℕ × ℕ`. -/
theorem antisymm_partDesc :
    Std.Antisymm (fun a b : ℕ × ℕ ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) :=
  ⟨fun _ _ h1 h2 ↦ Prod.ext (by omega) (by omega)⟩

/-- Totality of descending `(size, color)` order on `ℕ × ℕ`. -/
theorem total_partDesc :
    Std.Total (fun a b : ℕ × ℕ ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) :=
  ⟨fun _ _ ↦ by omega⟩

/-- The parts of `Λ` sorted descending by size and descending by color on ties. -/
def sortedParts {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) : List (ℕ × ℕ) :=
  @Multiset.sort (ℕ × ℕ) Λ.parts (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2))
    (fun _ _ ↦ inferInstance) isTrans_partDesc antisymm_partDesc total_partDesc

@[simp] theorem coe_sortedParts {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    (sortedParts Λ : Multiset (ℕ × ℕ)) = Λ.parts :=
  @Multiset.sort_eq (ℕ × ℕ) Λ.parts _ _ isTrans_partDesc antisymm_partDesc total_partDesc

@[simp] theorem length_sortedParts {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    (sortedParts Λ).length = Λ.parts.card :=
  @Multiset.length_sort (ℕ × ℕ) Λ.parts _ _ isTrans_partDesc antisymm_partDesc total_partDesc

@[simp] theorem mem_sortedParts {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) {p : ℕ × ℕ} :
    p ∈ sortedParts Λ ↔ p ∈ Λ.parts :=
  @Multiset.mem_sort (ℕ × ℕ) p Λ.parts _ _ isTrans_partDesc antisymm_partDesc total_partDesc

/-- `sortedParts Λ` is pairwise ordered descending in size and color. -/
theorem pairwise_sortedParts {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    (sortedParts Λ).Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) :=
  @Multiset.pairwise_sort (ℕ × ℕ) Λ.parts _ _ isTrans_partDesc antisymm_partDesc total_partDesc

/-- Equivalence between `ColoredPartition (fun _ ↦ t) n` and descending `(size, color)` lists. -/
def equivSortedList (t n : ℕ) :
    ColoredPartition (fun _ ↦ t) n ≃
      { L : List (ℕ × ℕ) //
        L.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) ∧
          (∀ p ∈ L, 0 < p.1 ∧ p.2 < t) ∧ (L.map Prod.fst).sum = n } where
  toFun Λ := ⟨sortedParts Λ, pairwise_sortedParts Λ,
    fun p hp ↦ ⟨Λ.parts_pos ((mem_sortedParts Λ).mp hp), Λ.parts_color ((mem_sortedParts Λ).mp hp)⟩,
    by rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_sortedParts, Λ.parts_sum]⟩
  invFun L :=
    { parts := L.1
      parts_pos := fun hp ↦ (L.2.2.1 _ (Multiset.mem_coe.mp hp)).1
      parts_color := fun hp ↦ (L.2.2.1 _ (Multiset.mem_coe.mp hp)).2
      parts_sum := by simpa using L.2.2.2 }
  left_inv Λ := by ext1; exact coe_sortedParts Λ
  right_inv L := Subtype.ext <| by
    have : IsTrans (ℕ × ℕ) (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) := isTrans_partDesc
    have : Std.Antisymm (fun a b : ℕ × ℕ ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) := antisymm_partDesc
    have : Std.Total (fun a b : ℕ × ℕ ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) := total_partDesc
    change (L.1 : Multiset (ℕ × ℕ)).sort (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) = L.1
    rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by simpa using L.2.1)

/-- Coercion of `equivSortedList t n Λ` to `List (ℕ × ℕ)`. -/
theorem equivSortedList_apply_coe (t n : ℕ) (Λ : ColoredPartition (fun _ ↦ t) n) :
    (equivSortedList t n Λ).1 = sortedParts Λ := by rfl

@[simp] theorem equivSortedList_symm_apply_parts (t n : ℕ)
    (L : { L : List (ℕ × ℕ) //
      L.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) ∧
        (∀ p ∈ L, 0 < p.1 ∧ p.2 < t) ∧ (L.map Prod.fst).sum = n }) :
    ((equivSortedList t n).symm L).parts = L.1 := by rfl

/-- Concrete enumeration check: there are `10` `2`-colored partitions of `3`. -/
theorem card_coloredPartition_two_three :
    Fintype.card (ColoredPartition (fun _ ↦ 2) 3) = 10 := by
  rw [card_coloredPartition, weightedPartitionCount_const_two_three]

/-- Monochromatic ordinary partition formed by all parts of color `c` in `Λ`. -/
def colorSlice {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (c : ℕ) :
    Nat.Partition ((Λ.parts.filter (·.2 = c)).map Prod.fst).sum where
  parts := (Λ.parts.filter (·.2 = c)).map Prod.fst
  parts_pos hm := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
    exact Λ.parts_pos (Multiset.mem_of_mem_filter hp)
  parts_sum := rfl

@[simp] theorem colorSlice_parts {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (c : ℕ) :
    (colorSlice Λ c).parts = (Λ.parts.filter (·.2 = c)).map Prod.fst := by rfl

/-- Largest part size appearing in `Λ` (`0` if empty). -/
def maxPartSize {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) : ℕ :=
  (Λ.parts.map Prod.fst).toFinset.sup id

/-- Definitional unfolding of `maxPartSize`. -/
theorem maxPartSize_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    maxPartSize Λ = (Λ.parts.map Prod.fst).toFinset.sup id := by rfl

@[simp] theorem maxPartSize_empty (α : ℕ → ℕ) :
    maxPartSize (ColoredPartition.empty α) = 0 := by
  simp [maxPartSize_def]

/-- Largest color occurring on a part of maximal size `maxPartSize Λ` (`0` if empty). -/
def maxColorAtMaxPart {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) : ℕ :=
  ((Λ.parts.filter (·.1 = maxPartSize Λ)).map Prod.snd).toFinset.sup id

/-- Definitional unfolding of `maxColorAtMaxPart`. -/
theorem maxColorAtMaxPart_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    maxColorAtMaxPart Λ =
      ((Λ.parts.filter (·.1 = maxPartSize Λ)).map Prod.snd).toFinset.sup id := by rfl

@[simp] theorem maxColorAtMaxPart_empty (α : ℕ → ℕ) :
    maxColorAtMaxPart (ColoredPartition.empty α) = 0 := by
  simp [maxColorAtMaxPart_def]

/-- Maximum number of times any color `c < t` appears in `Λ`. -/
def maxColorCount {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) : ℕ :=
  (Finset.range t).sup (colorCount Λ)

/-- Definitional unfolding of `maxColorCount`. -/
theorem maxColorCount_def {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    maxColorCount Λ = (Finset.range t).sup (colorCount Λ) := by rfl

@[simp] theorem maxColorCount_empty (t : ℕ) :
    maxColorCount (ColoredPartition.empty (fun _ ↦ t)) = 0 := by
  simp [maxColorCount_def]

/-- Largest color `c < t` appearing `maxColorCount Λ` times in `Λ`. -/
def largestMaxColor {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) : ℕ :=
  ((Finset.range t).filter fun c ↦ colorCount Λ c = maxColorCount Λ).sup id

/-- Definitional unfolding of `largestMaxColor`. -/
theorem largestMaxColor_def {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    largestMaxColor Λ =
      ((Finset.range t).filter fun c ↦ colorCount Λ c = maxColorCount Λ).sup id := by rfl

private theorem le_maxPartSize_of_mem {α : ℕ → ℕ} {n : ℕ} {Λ : ColoredPartition α n}
    {p : ℕ × ℕ} (hp : p ∈ Λ.parts) : p.1 ≤ maxPartSize Λ :=
  Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem Prod.fst hp))

private theorem exists_mem_maxPartSize {α : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (Λ : ColoredPartition α n) : ∃ c, (maxPartSize Λ, c) ∈ Λ.parts := by
  have hne_p : Λ.parts ≠ 0 := fun h0 ↦ by
    have := Λ.parts_sum; rw [h0, Multiset.map_zero, Multiset.sum_zero] at this; omega
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne_p
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (Λ.parts.map Prod.fst).toFinset
    ⟨q.1, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem Prod.fst hq)⟩ id
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hm)
  exact ⟨p.2, by simpa [maxPartSize_def, hmax] using hp⟩

private theorem maxPartSize_eq_sup_colorSlice {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    maxPartSize Λ = (Finset.range t).sup fun c ↦ (colorSlice Λ c).largestPart := by
  refine le_antisymm ?_ (Finset.sup_le fun c _ ↦ ?_)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ColoredPartition.eq_empty Λ, maxPartSize_empty]; exact Nat.zero_le _
    · obtain ⟨c₀, hc₀⟩ := exists_mem_maxPartSize hn Λ
      have hmem : maxPartSize Λ ∈ (colorSlice Λ c₀).parts := by
        rw [colorSlice_parts, Multiset.mem_map]
        exact ⟨(maxPartSize Λ, c₀), Multiset.mem_filter.mpr ⟨hc₀, rfl⟩, rfl⟩
      exact (Nat.Partition.le_largestPart_of_mem hmem).trans
        (Finset.le_sup (f := fun c ↦ (colorSlice Λ c).largestPart)
          (Finset.mem_range.mpr (Λ.parts_color hc₀)))
  · rcases Nat.eq_zero_or_pos ((Λ.parts.filter (·.2 = c)).map Prod.fst).sum with hs0 | hspos
    · rw [Nat.Partition.largestPart_eq_zero_iff.mpr hs0]; exact Nat.zero_le _
    · have hmem := (colorSlice Λ c).largestPart_mem_parts hspos
      rw [colorSlice_parts, Multiset.mem_map] at hmem; obtain ⟨p, hp, hpf⟩ := hmem
      exact hpf ▸ le_maxPartSize_of_mem (Multiset.mem_of_mem_filter hp)

private theorem multiset_filter_finset_sum {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (p : β → Prop) [DecidablePred p] :
    (∑ x ∈ s, f x).filter p = ∑ x ∈ s, (f x).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

/-- Colorwise conjugation map on `t`-colored partitions of `n`. -/
def conjColorwiseMap {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    ColoredPartition (fun _ ↦ t) n where
  parts := ∑ c ∈ Finset.range t, (colorSlice Λ c).conjugate.parts.map (·, c)
  parts_pos hm := by
    rw [Multiset.mem_sum] at hm; obtain ⟨c, _, hc⟩ := hm
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hc; exact (colorSlice Λ c).conjugate.parts_pos hm
  parts_color hm := by
    rw [Multiset.mem_sum] at hm; obtain ⟨c, hc_mem, hc⟩ := hm
    obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hc; exact Finset.mem_range.mp hc_mem
  parts_sum := by
    classical
    have hsum : ∀ s : Finset ℕ, ∀ f : ℕ → Multiset (ℕ × ℕ),
        ((∑ c ∈ s, f c).map Prod.fst).sum = ∑ c ∈ s, ((f c).map Prod.fst).sum := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]
    have hmap : ∀ c ∈ Finset.range t,
        (((colorSlice Λ c).conjugate.parts.map (·, c)).map Prod.fst).sum =
          ((Λ.parts.filter (·.2 = c)).map Prod.fst).sum := fun c _ ↦ by
      rw [Multiset.map_map]; simp only [Function.comp_def, Multiset.map_id']
      exact (colorSlice Λ c).conjugate.parts_sum
    rw [hsum]; conv_lhs => rw [Finset.sum_congr rfl hmap]
    rw [← hsum, sum_filter_snd_eq_self Λ.parts t (fun _ hp ↦ Λ.parts_color hp), Λ.parts_sum]

private theorem colorSlice_conjColorwiseMap_parts {t n : ℕ}
    (Λ : ColoredPartition (fun _ ↦ t) n) (c : ℕ) :
    (colorSlice (conjColorwiseMap Λ) c).parts = (colorSlice Λ c).conjugate.parts := by
  classical
  rw [colorSlice_parts]
  change ((∑ c' ∈ Finset.range t, (colorSlice Λ c').conjugate.parts.map (·, c')).filter
    (·.2 = c)).map Prod.fst = _
  rw [multiset_filter_finset_sum]
  by_cases hc : c < t
  · rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by
      rw [Multiset.filter_eq_nil]; intro p hp heq
      obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp; exact hc' heq)
      (fun hmem ↦ absurd (Finset.mem_range.mpr hc) hmem),
      Multiset.filter_eq_self.mpr fun p hp ↦ by obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp; rfl,
      Multiset.map_map]; simp
  · have hnil : ∀ c' ∈ Finset.range t,
        ((colorSlice Λ c').conjugate.parts.map (·, c')).filter (·.2 = c) = 0 := fun c' hc' ↦ by
      rw [Multiset.filter_eq_nil]; intro p hp heq
      obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp; exact hc (heq ▸ Finset.mem_range.mp hc')
    rw [Finset.sum_congr rfl hnil, Finset.sum_const_zero, Multiset.map_zero]
    symm; refine Multiset.eq_zero_of_forall_notMem fun m hm ↦ ?_
    have h0 : (Λ.parts.filter (·.2 = c)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp heq ↦ by subst heq; exact hc (Λ.parts_color hp)
    have hsum := (colorSlice Λ c).conjugate.parts_sum
    simp only [h0, Multiset.map_zero, Multiset.sum_zero] at hsum
    have := (Multiset.le_sum_of_mem hm).trans_eq hsum
    have := (colorSlice Λ c).conjugate.parts_pos hm; omega

private theorem conjugate_parts_of_parts_eq {n₁ n₂ : ℕ} (h : n₁ = n₂) (p₁ : Nat.Partition n₁)
    (p₂ : Nat.Partition n₂) (hp : p₁.parts = p₂.parts) :
    p₁.conjugate.parts = p₂.conjugate.parts := by subst h; rw [Nat.Partition.ext hp]

/-- `conjColorwiseMap` is an involution. -/
theorem conjColorwiseMap_involutive (t n : ℕ) :
    Function.Involutive (conjColorwiseMap (t := t) (n := n)) := by
  intro Λ; ext1
  change (∑ c ∈ Finset.range t,
    (colorSlice (conjColorwiseMap Λ) c).conjugate.parts.map (·, c)) = Λ.parts
  have hcon : ∀ c ∈ Finset.range t,
      (colorSlice (conjColorwiseMap Λ) c).conjugate.parts.map (·, c) =
        Λ.parts.filter (·.2 = c) := fun c _ ↦ by
    have hsum : (((conjColorwiseMap Λ).parts.filter (·.2 = c)).map Prod.fst).sum =
        ((Λ.parts.filter (·.2 = c)).map Prod.fst).sum := by
      have h1 := congrArg Multiset.sum (colorSlice_conjColorwiseMap_parts Λ c)
      simpa using h1.trans (colorSlice Λ c).conjugate.parts_sum
    rw [conjugate_parts_of_parts_eq hsum (colorSlice (conjColorwiseMap Λ) c)
        (colorSlice Λ c).conjugate (colorSlice_conjColorwiseMap_parts Λ c),
      Nat.Partition.conjugate_conjugate, colorSlice_parts, Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id' (Λ.parts.filter (·.2 = c))]
    exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (Multiset.mem_filter.mp hp).2.symm
  rw [Finset.sum_congr rfl hcon, sum_filter_snd_eq_self Λ.parts t (fun _ hp ↦ Λ.parts_color hp)]

/-- Colorwise conjugation on `t`-colored partitions of `n`, conjugating each color class `0 .. t-1`
independently. -/
def conjColorwise {t n : ℕ} : ColoredPartition (fun _ ↦ t) n ≃ ColoredPartition (fun _ ↦ t) n :=
  ⟨conjColorwiseMap, conjColorwiseMap, conjColorwiseMap_involutive t n,
    conjColorwiseMap_involutive t n⟩

/-- `conjColorwise` is an involution. -/
theorem conjColorwise_involutive (t n : ℕ) :
    Function.Involutive (conjColorwise (t := t) (n := n)) := conjColorwiseMap_involutive t n

@[simp] theorem conjColorwise_symm (t n : ℕ) :
    (conjColorwise (t := t) (n := n)).symm = conjColorwise := by rfl

/-- Colorwise conjugation turns the largest part of color `c` into the count of parts of
color `c`. -/
theorem colorCount_conjColorwise {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) (c : ℕ) :
    colorCount (conjColorwise Λ) c = (colorSlice Λ c).largestPart := by
  have h1 : colorCount (conjColorwise Λ) c = (colorSlice (conjColorwise Λ) c).parts.card := by
    rw [colorCount_def, colorSlice_parts, Multiset.card_map]
  rw [h1]; change (colorSlice (conjColorwiseMap Λ) c).parts.card = _
  rw [colorSlice_conjColorwiseMap_parts, Nat.Partition.card_conjugate_parts]

/-- Largest part of color `c` in `conjColorwise Λ` equals `colorCount Λ c`. -/
theorem largestPart_colorSlice_conjColorwise {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n)
    (c : ℕ) : (colorSlice (conjColorwise Λ) c).largestPart = colorCount Λ c := by
  have h := colorCount_conjColorwise (conjColorwise Λ) c
  rw [conjColorwise_involutive t n Λ] at h; exact h.symm

@[simp] theorem maxColorCount_conjColorwise {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    maxColorCount (conjColorwise Λ) = maxPartSize Λ := by
  rw [maxColorCount_def, maxPartSize_eq_sup_colorSlice]
  exact Finset.sup_congr rfl fun c _ ↦ colorCount_conjColorwise Λ c

@[simp] theorem maxPartSize_conjColorwise {t n : ℕ} (Λ : ColoredPartition (fun _ ↦ t) n) :
    maxPartSize (conjColorwise Λ) = maxColorCount Λ := by
  have h := maxColorCount_conjColorwise (conjColorwise Λ)
  rw [conjColorwise_involutive t n Λ] at h; exact h.symm

/-- For `0 < n`, `conjColorwise` swaps `maxColorAtMaxPart` and `largestMaxColor`. -/
theorem largestMaxColor_conjColorwise {t n : ℕ} (hn : 0 < n)
    (Λ : ColoredPartition (fun _ ↦ t) n) :
    largestMaxColor (conjColorwise Λ) = maxColorAtMaxPart Λ := by
  obtain ⟨c₀, hc₀⟩ := exists_mem_maxPartSize hn Λ
  have hmax_pos : 0 < maxPartSize Λ := Λ.parts_pos hc₀
  have hset : ((Finset.range t).filter fun c ↦
      colorCount (conjColorwise Λ) c = maxColorCount (conjColorwise Λ)) =
      ((Λ.parts.filter (·.1 = maxPartSize Λ)).map Prod.snd).toFinset := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Multiset.mem_toFinset, Multiset.mem_map,
      Multiset.mem_filter]
    rw [colorCount_conjColorwise, maxColorCount_conjColorwise,
      Nat.Partition.largestPart_eq_iff hmax_pos]
    constructor
    · rintro ⟨_, hmem, _⟩
      rw [colorSlice_parts, Multiset.mem_map] at hmem; obtain ⟨p, hp, hpf⟩ := hmem
      exact ⟨p, ⟨(Multiset.mem_filter.mp hp).1, hpf⟩, (Multiset.mem_filter.mp hp).2⟩
    · rintro ⟨p, ⟨hpΛ, hp1⟩, rfl⟩
      refine ⟨Λ.parts_color hpΛ, Multiset.mem_map.mpr ⟨p, Multiset.mem_filter.mpr ⟨hpΛ, rfl⟩, hp1⟩,
        fun a ha ↦ ?_⟩
      rw [colorSlice_parts, Multiset.mem_map] at ha; obtain ⟨q, hq, rfl⟩ := ha
      exact le_maxPartSize_of_mem (Multiset.mem_of_mem_filter hq)
  rw [largestMaxColor_def, maxColorAtMaxPart_def, hset]

/-- For `0 < n`, `maxColorAtMaxPart` of `conjColorwise Λ` equals `largestMaxColor Λ`. -/
theorem maxColorAtMaxPart_conjColorwise {t n : ℕ} (hn : 0 < n)
    (Λ : ColoredPartition (fun _ ↦ t) n) :
    maxColorAtMaxPart (conjColorwise Λ) = largestMaxColor Λ := by
  have h := largestMaxColor_conjColorwise hn (conjColorwise Λ)
  rw [conjColorwise_involutive t n Λ] at h; exact h.symm

end ColoredPartition

end Papers.arxiv_2207_14586
