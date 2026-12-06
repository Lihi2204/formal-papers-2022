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

public import Papers.arxiv_2207_14586.GeneratingFunctions

/-!
# Mork's Bijection and Schmidt's Partition Theorem

Formalization of Mork's hook-length bijection $\mathrm{M} : \mathcal{P} \to \mathcal{D}$, Schmidt's
partition theorem (Theorem 1.1), the length-refined Schmidt theorem (Corollary 1.3), and the
remark polynomial refinement identity from Sections 1 and 3 of Hunter Waldron,
*Bijective Approaches for Schmidt-Type Theorems* (`arXiv:2207.14586v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2207.14586».morkRowLen`, `Papers.«arxiv-2207.14586».morkMap`,
  `Papers.«arxiv-2207.14586».morkInv`, `Papers.«arxiv-2207.14586».morkBijection`: Mork's bijection,
  Schmidt-weight and size identities, Durfee-length parity characterization, and the Figure 1
  example (`morkMap_figure_example`).
- `Papers.«arxiv-2207.14586».schmidtEquiv`, `Papers.«arxiv-2207.14586».schmidt_card_eq`,
  `Papers.«arxiv-2207.14586».schmidt_card_eq_sum_distincts`,
  `Papers.«arxiv-2207.14586».schmidt_five_example`: Schmidt's theorem and the $n = 5$ example.
- `Papers.«arxiv-2207.14586».schmidtRefinementAddEquiv`,
  `Papers.«arxiv-2207.14586».schmidt_refinement_card_eq_add`,
  `Papers.«arxiv-2207.14586».schmidt_refinement_card_eq_int`,
  `Papers.«arxiv-2207.14586».schmidt_refinement_card_eq`,
  `Papers.«arxiv-2207.14586».schmidt_refinement_partition_card_eq`,
  `Papers.«arxiv-2207.14586».schmidt_refinement_poly_eq`: length-refined Schmidt theorem and
  polynomial identity.

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (`Introduction`: Theorem 1.1, Corollary 1.3, and Remark
  eqs. (3)–(4)) & Section 3 (`Mork's bijection`, `final_draft.tex`, lines 437–459).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

/-! ### Mork's Bijection and Weight Identities -/

section MorkBijection

open _root_.YoungDiagram

/-- Row `k` of Mork's image of `μ`: for `k = 2 * i` the `(i, i)` diagonal hook length, and for
`k = 2 * i + 1` the `(i, i + 1)` hook length (`0` when the cell lies outside `μ`). -/
def morkRowLen (μ : _root_.YoungDiagram) (k : ℕ) : ℕ :=
  if (k / 2, (k + 1) / 2) ∈ μ then μ.hookLength (k / 2, (k + 1) / 2) else 0

/-- Definitional equation for `morkRowLen`. -/
theorem morkRowLen_def (μ : _root_.YoungDiagram) (k : ℕ) :
    morkRowLen μ k =
      if (k / 2, (k + 1) / 2) ∈ μ then μ.hookLength (k / 2, (k + 1) / 2) else 0 := by rfl

@[simp] theorem morkRowLen_bot (k : ℕ) : morkRowLen (⊥ : _root_.YoungDiagram) k = 0 := by
  simp [morkRowLen_def]

@[simp] theorem morkRowLen_zero (μ : _root_.YoungDiagram) :
    morkRowLen μ 0 = if (0, 0) ∈ μ then μ.hookLength (0, 0) else 0 := by rfl

@[simp] theorem morkRowLen_one (μ : _root_.YoungDiagram) :
    morkRowLen μ 1 = if (0, 1) ∈ μ then μ.hookLength (0, 1) else 0 := by rfl

@[simp] theorem morkRowLen_two_mul (μ : _root_.YoungDiagram) (i : ℕ) :
    morkRowLen μ (2 * i) = if (i, i) ∈ μ then μ.hookLength (i, i) else 0 := by
  rw [morkRowLen_def, show 2 * i / 2 = i from by omega, show (2 * i + 1) / 2 = i from by omega]

@[simp] theorem morkRowLen_two_mul_add_one (μ : _root_.YoungDiagram) (i : ℕ) :
    morkRowLen μ (2 * i + 1) = if (i, i + 1) ∈ μ then μ.hookLength (i, i + 1) else 0 := by
  rw [morkRowLen_def, show (2 * i + 1) / 2 = i from by omega,
    show (2 * i + 1 + 1) / 2 = i + 1 from by omega]

/-- `morkRowLen μ k` is positive if and only if `(k / 2, (k + 1) / 2)` belongs to `μ`. -/
theorem morkRowLen_pos_iff {μ : _root_.YoungDiagram} {k : ℕ} :
    0 < morkRowLen μ k ↔ (k / 2, (k + 1) / 2) ∈ μ := by
  rw [morkRowLen_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ hookLength_pos μ _⟩
  · simp [h]

/-- `morkRowLen μ` is strictly decreasing wherever it is positive. -/
theorem morkRowLen_succ_lt {μ : _root_.YoungDiagram} {k : ℕ} (hk : 0 < morkRowLen μ k) :
    morkRowLen μ (k + 1) < morkRowLen μ k := by
  rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show i + i = 2 * i from by omega] at hk ⊢
    rw [morkRowLen_two_mul] at hk ⊢; rw [morkRowLen_two_mul_add_one]
    split_ifs at hk with hi
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      split_ifs with hi1
      · exact hookLength_lt_hookLength_of_col_lt μ hi1 (Nat.lt_succ_self i)
      · exact hk
    · omega
  · rw [morkRowLen_two_mul_add_one] at hk ⊢
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) from by omega, morkRowLen_two_mul]
    split_ifs at hk with hi1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi1 h]
      split_ifs with hi2
      · exact hookLength_lt_hookLength_of_row_lt μ hi2 (Nat.lt_succ_self i)
      · exact hk
    · omega

/-- `morkRowLen μ` is antitone on `ℕ`. -/
theorem morkRowLen_anti (μ : _root_.YoungDiagram) : Antitone (morkRowLen μ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases Nat.eq_zero_or_pos (morkRowLen μ k) with h0 | hpos
  · rw [h0]; by_contra! hgt
    have hmem' : (k / 2, (k + 1) / 2) ∈ μ :=
      μ.up_left_mem (by omega) (by omega) (morkRowLen_pos_iff.mp hgt)
    exact (morkRowLen_pos_iff.mpr hmem').ne' h0
  · exact (morkRowLen_succ_lt hpos).le

/-- `morkRowLen μ k = 0` for `2 * μ.durfeeLen ≤ k`. -/
theorem morkRowLen_eq_zero_of_le {μ : _root_.YoungDiagram} {k : ℕ} (hk : 2 * μ.durfeeLen ≤ k) :
    morkRowLen μ k = 0 := by
  rw [morkRowLen_def, ite_eq_right_iff]; intro hmem
  have hlt := diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem le_rfl (by omega) hmem)
  omega

/-- Mork's map $\mathrm{M} : \mathcal{P} \to \mathcal{D}$ on Young diagrams. -/
def morkMap (μ : _root_.YoungDiagram) : _root_.YoungDiagram :=
  ofRowLensFin (fun k : Fin (2 * μ.durfeeLen) ↦ morkRowLen μ k)
    (show Antitone _ from fun _ _ h ↦ morkRowLen_anti μ h)

@[simp] theorem rowLen_morkMap (μ : _root_.YoungDiagram) (k : ℕ) :
    (morkMap μ).rowLen k = morkRowLen μ k := by
  rw [morkMap]
  by_cases hk : k < 2 * μ.durfeeLen
  · exact rowLen_ofRowLensFin _ _ ⟨k, hk⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk),
      morkRowLen_eq_zero_of_le (not_lt.mp hk)]

@[simp] theorem morkMap_bot : morkMap (⊥ : _root_.YoungDiagram) = ⊥ :=
  rowLen_injective <| funext fun k ↦ by simp

/-- The number of parts of `morkMap μ` is at most `2 * μ.durfeeLen`. -/
theorem colLen_zero_morkMap_le (μ : _root_.YoungDiagram) :
    (morkMap μ).colLen 0 ≤ 2 * μ.durfeeLen := by
  rw [morkMap]; exact colLen_zero_ofRowLensFin_le _ _

/-- Every image `morkMap μ` is a strict partition. -/
theorem isStrictPartition_morkMap (μ : _root_.YoungDiagram) : (morkMap μ).IsStrictPartition := by
  rw [isStrictPartition_iff_rowLen_succ_lt]; intro k hk
  rw [rowLen_morkMap] at hk; rw [rowLen_morkMap, rowLen_morkMap]; exact morkRowLen_succ_lt hk

/-- Peeling off the outer hook `(0, 0)` of `μ` shifts `morkRowLen` by `2` indices. -/
theorem morkRowLen_shiftLeft_eraseFirstRow (μ : _root_.YoungDiagram) (k : ℕ) :
    morkRowLen (YoungDiagram.shiftLeft μ.eraseFirstRow) k = morkRowLen μ (k + 2) := by
  rw [morkRowLen_def, morkRowLen_def, show (k + 2) / 2 = k / 2 + 1 from by omega,
    show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 from by omega]
  have hmem : (k / 2, (k + 1) / 2) ∈ YoungDiagram.shiftLeft μ.eraseFirstRow ↔
      (k / 2 + 1, (k + 1) / 2 + 1) ∈ μ := by simp
  by_cases h : (k / 2 + 1, (k + 1) / 2 + 1) ∈ μ
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hmem.mpr h) h',
      ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    have hr := mem_iff_lt_rowLen.mp h; have hc := mem_iff_lt_colLen.mp h
    simp only [hookLength_def, armLength_def, legLength_def, YoungDiagram.rowLen_shiftLeft,
      rowLen_eraseFirstRow, YoungDiagram.colLen_shiftLeft, colLen_eraseFirstRow]
    omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hmem.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Peeling off the outer hook `(0, 0)` corresponds to `dropRows 2` on `morkMap μ`. -/
theorem morkMap_shiftLeft_eraseFirstRow (μ : _root_.YoungDiagram) :
    morkMap (YoungDiagram.shiftLeft μ.eraseFirstRow) = dropRows 2 (morkMap μ) :=
  rowLen_injective <| funext fun k ↦ by
    rw [rowLen_morkMap, rowLen_dropRows, rowLen_morkMap, morkRowLen_shiftLeft_eraseFirstRow,
      add_comm 2 k]

/-- Explicit inductive inverse $\mathrm{M}^{-1}$ of Mork's map, reconstructing the outer hook
`(0, 0)` from the top two parts of `lam` and the inner diagram `morkInv (dropRows 2 lam)`. -/
def morkInv (lam : _root_.YoungDiagram) : _root_.YoungDiagram :=
  if lam.rowLen 0 = 0 then ⊥
  else
    let ν := morkInv (dropRows 2 lam)
    let r₀ := lam.rowLen 1 + 1 - ν.colLen 0
    ((ν.transpose.insertRow (lam.rowLen 0 - r₀)).transpose).insertRow r₀
termination_by lam.colLen 0
decreasing_by
  rename_i h0
  rw [colLen_zero_dropRows]
  have : 0 < lam.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0))
  omega

@[simp] theorem morkInv_bot : morkInv (⊥ : _root_.YoungDiagram) = ⊥ := by rw [morkInv]; simp

private lemma eq_bot_of_rowLen_zero_eq_zero {μ : _root_.YoungDiagram} (h : μ.rowLen 0 = 0) :
    μ = ⊥ :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_bot]; exact Nat.eq_zero_of_le_zero ((μ.rowLen_anti 0 i i.zero_le).trans_eq h)

/-- `morkInv` is a left inverse to `morkMap`. -/
theorem morkInv_morkMap (μ : _root_.YoungDiagram) : morkInv (morkMap μ) = μ := by
  induction hn : μ.colLen 0 using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
    subst hn; rw [morkInv]
    by_cases h0 : (morkMap μ).rowLen 0 = 0
    · rw [ite_eq_left h0]
      have hnot : (0, 0) ∉ μ := fun hm ↦ by
        have := morkRowLen_pos_iff (k := 0).mpr hm; rw [← rowLen_morkMap, h0] at this; omega
      exact (eq_bot_of_rowLen_zero_eq_zero
        (Nat.eq_zero_of_not_pos fun hp ↦ hnot (mem_iff_lt_rowLen.mpr hp))).symm
    · rw [ite_eq_right h0]
      have hmem00 : (0, 0) ∈ μ :=
        morkRowLen_pos_iff (k := 0).mp (Nat.pos_of_ne_zero (by rwa [← rowLen_morkMap]))
      have hr0_pos : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp hmem00
      have hc0_pos : 0 < μ.colLen 0 := mem_iff_lt_colLen.mp hmem00
      let ν₀ := YoungDiagram.shiftLeft μ.eraseFirstRow
      have hν_col : ν₀.colLen 0 < μ.colLen 0 := by
        simp only [ν₀, YoungDiagram.colLen_shiftLeft, colLen_eraseFirstRow, zero_add]
        have := μ.colLen_anti 0 1 (Nat.zero_le 1); omega
      have hν_eq : morkInv (dropRows 2 (morkMap μ)) = ν₀ := by
        rw [← morkMap_shiftLeft_eraseFirstRow μ]; exact ih (ν₀.colLen 0) hν_col ν₀ rfl
      dsimp only; rw [hν_eq]
      have hν0_c : ν₀.colLen 0 = μ.colLen 1 - 1 := by
        simp [ν₀, YoungDiagram.colLen_shiftLeft, colLen_eraseFirstRow]
      have hr0_eq : (morkMap μ).rowLen 1 + 1 - ν₀.colLen 0 = μ.rowLen 0 := by
        rw [rowLen_morkMap, morkRowLen_one, hν0_c]
        split_ifs with h01
        · have := mem_iff_lt_rowLen.mp h01; have := mem_iff_lt_colLen.mp h01
          simp only [hookLength_def, armLength_def, legLength_def]; omega
        · have hr1 : μ.rowLen 0 ≤ 1 := not_lt.mp fun hlt ↦ h01 (mem_iff_lt_rowLen.mpr hlt)
          have hc1 : μ.colLen 1 = 0 :=
            Nat.eq_zero_of_not_pos fun hp ↦ h01 (mem_iff_lt_colLen.mpr hp)
          omega
      have hc1_eq : (morkMap μ).rowLen 0 - μ.rowLen 0 = μ.colLen 0 - 1 := by
        rw [rowLen_morkMap, morkRowLen_zero, ite_eq_left_iff.mpr fun h ↦ absurd hmem00 h]
        simp only [hookLength_def, armLength_def, legLength_def]; omega
      rw [hr0_eq, hc1_eq]
      have htr : ν₀.transpose.insertRow (μ.colLen 0 - 1) = μ.eraseFirstRow.transpose := by
        have hνtr : ν₀.transpose = μ.eraseFirstRow.transpose.eraseFirstRow := by
          simp [ν₀, YoungDiagram.shiftLeft_def]
        have hlen : μ.eraseFirstRow.transpose.rowLen 0 = μ.colLen 0 - 1 := by
          rw [rowLen_transpose, colLen_eraseFirstRow]
        rw [hνtr, ← hlen, insertRow_eraseFirstRow]
      rw [htr, transpose_transpose, insertRow_eraseFirstRow]

/-- `morkInv` is a right inverse to `morkMap` on strict partitions. -/
theorem morkMap_morkInv {lam : _root_.YoungDiagram} (hlam : lam.IsStrictPartition) :
    morkMap (morkInv lam) = lam := by
  induction hn : lam.colLen 0 using Nat.strong_induction_on generalizing lam with
  | _ n ih =>
    subst hn; rw [morkInv]
    by_cases h0 : lam.rowLen 0 = 0
    · rw [ite_eq_left h0, morkMap_bot]; exact (eq_bot_of_rowLen_zero_eq_zero h0).symm
    · rw [ite_eq_right h0]
      have h0_pos : 0 < lam.rowLen 0 := Nat.pos_of_ne_zero h0
      have hc0_pos : 0 < lam.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h0_pos)
      have hlt01 : lam.rowLen 1 < lam.rowLen 0 :=
        (isStrictPartition_iff_rowLen_succ_lt.mp hlam) 0 h0_pos
      let lam' := dropRows 2 lam
      have hlam'_strict : lam'.IsStrictPartition := by
        rw [isStrictPartition_iff_rowLen_succ_lt]; intro k hk
        simp only [lam', rowLen_dropRows] at hk ⊢
        rw [show 2 + (k + 1) = (2 + k) + 1 from by omega]
        exact (isStrictPartition_iff_rowLen_succ_lt.mp hlam) (2 + k) hk
      have hlam'_col : lam'.colLen 0 < lam.colLen 0 := by
        simp only [lam', colLen_zero_dropRows]; omega
      let ν := morkInv lam'
      have hν_map : morkMap ν = lam' := ih (lam'.colLen 0) hlam'_col hlam'_strict rfl
      have hsum : ν.rowLen 0 + ν.colLen 0 ≤ lam.rowLen 1 := by
        rcases Nat.eq_zero_or_pos (ν.rowLen 0) with hν0 | hν0
        · rw [eq_bot_of_rowLen_zero_eq_zero hν0]; simp
        · have hmem : (0, 0) ∈ ν := mem_iff_lt_rowLen.mpr hν0
          have hνc : 0 < ν.colLen 0 := mem_iff_lt_colLen.mp hmem
          have hm0 : lam.rowLen 2 = ν.rowLen 0 + ν.colLen 0 - 1 := by
            have h := congrArg (fun d : _root_.YoungDiagram ↦ d.rowLen 0) hν_map
            simp only [lam', rowLen_dropRows, add_zero, rowLen_morkMap,
              morkRowLen_zero, ite_eq_left_iff.mpr fun h' ↦ absurd hmem h', hookLength_def,
              armLength_def, legLength_def] at h
            omega
          have hr1_pos : 0 < lam.rowLen 1 :=
            lt_of_lt_of_le (by omega : 0 < lam.rowLen 2) (lam.rowLen_anti 1 2 (by omega))
          have hlt12 : lam.rowLen 2 < lam.rowLen 1 :=
            (isStrictPartition_iff_rowLen_succ_lt.mp hlam) 1 hr1_pos
          omega
      let r₀ := lam.rowLen 1 + 1 - ν.colLen 0; let c₁ := lam.rowLen 0 - r₀
      let τ := (ν.transpose.insertRow c₁).transpose; let μ := τ.insertRow r₀
      change morkMap μ = lam
      have hνc_le : ν.transpose.rowLen 0 ≤ c₁ := by
        rw [rowLen_transpose]; dsimp only [c₁, r₀]; omega
      have hτr_le : τ.rowLen 0 ≤ r₀ := by
        simp only [τ, rowLen_transpose, colLen_insertRow, colLen_transpose]
        split_ifs <;> dsimp only [r₀] <;> omega
      have hpeel : YoungDiagram.shiftLeft μ.eraseFirstRow = ν := by
        rw [eraseFirstRow_insertRow_of_rowLen_zero_le hτr_le, YoungDiagram.shiftLeft_def]
        simp only [τ, transpose_transpose, eraseFirstRow_insertRow_of_rowLen_zero_le hνc_le]
      have hμ_r0 : μ.rowLen 0 = r₀ := rowLen_insertRow_zero_of_le hτr_le
      have hμ_c0 : μ.colLen 0 = c₁ + 1 := by
        have hr0_pos : 0 < r₀ := by dsimp only [r₀]; omega
        simp only [μ, τ, colLen_insertRow, ite_eq_left_iff.mpr fun h ↦ absurd hr0_pos h,
          colLen_transpose, rowLen_insertRow_zero_of_le hνc_le]
      have hμ_c1 : μ.colLen 1 = if 1 < r₀ then ν.colLen 0 + 1 else ν.colLen 0 := by
        simp only [μ, τ, colLen_insertRow, colLen_transpose, rowLen_insertRow_succ hνc_le 0,
          rowLen_transpose]
      refine rowLen_injective <| funext fun k ↦ ?_
      match k with
      | 0 =>
        have hmem00 : (0, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by rw [hμ_r0]; dsimp only [r₀]; omega)
        rw [rowLen_morkMap, morkRowLen_zero, ite_eq_left_iff.mpr fun h ↦ absurd hmem00 h]
        simp only [hookLength_def, armLength_def, legLength_def, hμ_r0, hμ_c0]
        dsimp only [r₀, c₁]; omega
      | 1 =>
        rw [rowLen_morkMap, morkRowLen_one]
        rcases Nat.eq_zero_or_pos (lam.rowLen 1) with hr1 | hr1
        · have hr0_one : r₀ = 1 := by dsimp only [r₀]; omega
          have hnot01 : (0, 1) ∉ μ := by rw [mem_iff_lt_rowLen, hμ_r0, hr0_one]; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot01, hr1]
        · have hr0_two : 1 < r₀ := by
            rcases Nat.eq_zero_or_pos (ν.colLen 0) with hνc0 | hνc0
            · dsimp only [r₀]; omega
            · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hνc0); dsimp only [r₀]; omega
          have hmem01 : (0, 1) ∈ μ := mem_iff_lt_rowLen.mpr (by rw [hμ_r0]; exact hr0_two)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem01 h]
          simp only [hookLength_def, armLength_def, legLength_def, hμ_r0, hμ_c1,
            ite_eq_left_iff.mpr fun h ↦ absurd hr0_two h]
          dsimp only [r₀]; omega
      | k + 2 =>
        rw [rowLen_morkMap, ← morkRowLen_shiftLeft_eraseFirstRow, hpeel, ← rowLen_morkMap, hν_map,
          rowLen_dropRows, add_comm 2 k]

/-- **Mork's bijection** $\mathrm{M} : \mathcal{P} \simeq \mathcal{D}$ between all Young diagrams
and strict Young diagrams. -/
def morkBijection : _root_.YoungDiagram ≃ { lam : _root_.YoungDiagram // lam.IsStrictPartition } :=
  ⟨fun μ ↦ ⟨morkMap μ, isStrictPartition_morkMap μ⟩, fun lam ↦ morkInv lam.1,
    morkInv_morkMap, fun lam ↦ Subtype.ext (morkMap_morkInv lam.2)⟩

@[simp] theorem morkBijection_apply_coe (μ : _root_.YoungDiagram) :
    (morkBijection μ).1 = morkMap μ := by rfl

@[simp] theorem morkBijection_symm_apply
    (lam : { lam : _root_.YoungDiagram // lam.IsStrictPartition }) :
    morkBijection.symm lam = morkInv lam.1 := by rfl

private lemma card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  exact Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

private lemma colLen_ofRowLensFin_eq {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (j : ℕ) :
    (ofRowLensFin f hf).colLen j = (Finset.univ.filter fun i : Fin n ↦ j < f i).card :=
  eq_of_forall_lt_iff fun k ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    by_cases hk : k < n
    · rw [rowLen_ofRowLensFin f hf ⟨k, hk⟩]
      refine ⟨fun hj ↦ ?_, fun hlt ↦ ?_⟩
      · exact Nat.lt_of_succ_le (card_filter_fin_lt hk ▸ Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le hj (hf (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2))⟩)
      · by_contra hle
        exact (card_filter_fin_lt hk.le ▸ Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp fun hge ↦
            hle (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (hf hge))⟩).not_gt hlt
    · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf (not_lt.mp hk)]
      simp only [not_lt_zero, false_iff, not_lt]
      exact (Finset.card_le_univ _).trans (by simp [not_lt.mp hk])

/-- If a Young diagram's row lengths match a list `L` of positive entries, then `μ.rowLens = L`. -/
theorem rowLens_eq_of_rowLen {μ : _root_.YoungDiagram} :
    ∀ (L : List ℕ), (∀ i, μ.rowLen i = L.getD i 0) → (∀ x ∈ L, 0 < x) → μ.rowLens = L := by
  intro L hL hpos
  have hcol : μ.colLen 0 = L.length := eq_of_forall_lt_iff fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hL i]
    by_cases hi : i < L.length
    · rw [List.getD_eq_getElem _ _ hi]; exact ⟨fun _ ↦ hi, fun _ ↦ hpos _ (List.getElem_mem hi)⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp [hi]
  rw [rowLens, hcol]; refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, hL i, List.getD_eq_getElem _ _ hi2]

/-- Finite-prefix formula for `morkRowLen (ofRowLensFin f hf) k` suitable for decision
procedures. -/
@[expose] def morkRowLenFin {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  let i := k / 2; let j := (k + 1) / 2
  if hi : i < n then
    if j < f ⟨i, hi⟩ then
      (f ⟨i, hi⟩ - j - 1) + ((Finset.univ.filter fun r : Fin n ↦ j < f r).card - i - 1) + 1
    else 0
  else 0

/-- Definitional equation for `morkRowLenFin`. -/
theorem morkRowLenFin_def {n : ℕ} (f : Fin n → ℕ) (k : ℕ) :
    morkRowLenFin f k =
      let i := k / 2; let j := (k + 1) / 2
      if hi : i < n then
        if j < f ⟨i, hi⟩ then
          (f ⟨i, hi⟩ - j - 1) + ((Finset.univ.filter fun r : Fin n ↦ j < f r).card - i - 1) + 1
        else 0
      else 0 := by rfl

/-- Evaluation of `morkRowLen (ofRowLensFin f hf) k` in terms of `morkRowLenFin`. -/
theorem morkRowLen_ofRowLensFin {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (k : ℕ) :
    morkRowLen (ofRowLensFin f hf) k = morkRowLenFin f k := by
  rw [morkRowLen_def, morkRowLenFin]
  by_cases hi : k / 2 < n
  · rw [dite_eq_left hi]; simp only [mem_iff_lt_rowLen, rowLen_ofRowLensFin f hf ⟨k / 2, hi⟩]
    split_ifs with hj
    · simp only [hookLength_def, armLength_def, legLength_def,
        rowLen_ofRowLensFin f hf ⟨k / 2, hi⟩, colLen_ofRowLensFin_eq f hf]
    · rfl
  · rw [dite_eq_right hi, ite_eq_right_iff]; intro hm
    rw [mem_iff_lt_rowLen, rowLen_ofRowLensFin_eq_zero_of_le f hf (not_lt.mp hi)] at hm; omega

/-- Mork's map sends `(7, 5, 4, 4, 2, 1)` to `(12, 10, 7, 5, 3, 2, 1)`. -/
theorem morkMap_figure_example :
    let μ := ofRowLensFin ![7, 5, 4, 4, 2, 1] (by decide)
    μ.rowLens = [7, 5, 4, 4, 2, 1] ∧ (morkMap μ).rowLens = [12, 10, 7, 5, 3, 2, 1] := by
  intro μ; refine ⟨rowLens_eq_of_rowLen [7, 5, 4, 4, 2, 1] (fun i ↦ ?_) (by decide),
    rowLens_eq_of_rowLen [12, 10, 7, 5, 3, 2, 1] (fun k ↦ ?_) (by decide)⟩
  · by_cases hi : i < 6
    · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩]; lift i to Fin 6 using hi; revert i; decide
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        List.getD_eq_default _ _ (by simpa using not_lt.mp hi)]
  · rw [rowLen_morkMap, morkRowLen_ofRowLensFin]
    by_cases hk : k < 12
    · lift k to Fin 12 using hk; revert k; decide
    · rw [morkRowLenFin, dite_eq_right (not_lt.mpr (by omega : 6 ≤ k / 2)),
        List.getD_eq_default _ _ (by simp; omega)]

private lemma schmidtWeight_two_one_add_two_two (lam : _root_.YoungDiagram) :
    YoungDiagram.schmidtWeight 2 1 lam + YoungDiagram.schmidtWeight 2 2 lam = lam.card := by
  let K := lam.colLen 0
  rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) lam
      (by omega : lam.colLen 0 ≤ K * 2 + (1 - 1)),
    YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) lam
      (by omega : lam.colLen 0 ≤ K * 2 + (2 - 1)),
    card_eq_sum_range_rowLen lam (by omega : lam.colLen 0 ≤ 2 * K)]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * (K + 1) = 2 * K + 2 from by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← ih]
    simp only [Nat.sub_self, add_zero, show (2 - 1 : ℕ) = 1 from rfl,
      show 2 * K + 0 = K * 2 from by omega, show 2 * K + 1 = K * 2 + 1 from by omega]; omega

/-- The `(2, 1)`-Schmidt weight (odd-indexed parts) of `morkMap μ` equals `μ.card`. -/
theorem schmidtWeight_two_one_morkMap (μ : _root_.YoungDiagram) :
    YoungDiagram.schmidtWeight 2 1 (morkMap μ) = μ.card := by
  have hcol : (morkMap μ).colLen 0 ≤ μ.durfeeLen * 2 + (1 - 1) :=
    (colLen_zero_morkMap_le μ).trans_eq (by omega)
  rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) (morkMap μ) hcol,
    ← YoungDiagram.sum_diag_hookLength μ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmem : (i, i) ∈ μ := diag_mem_iff_lt_durfeeLen.mpr (Finset.mem_range.mp hi)
  rw [rowLen_morkMap, show i * 2 + (1 - 1) = 2 * i from by omega, morkRowLen_two_mul,
    ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

/-- The `(2, 2)`-Schmidt weight (even-indexed parts) of `morkMap μ` equals `μ.card - μ.colLen 0`. -/
theorem schmidtWeight_two_two_morkMap (μ : _root_.YoungDiagram) :
    YoungDiagram.schmidtWeight 2 2 (morkMap μ) = μ.card - μ.colLen 0 := by
  let K := μ.durfeeLen
  have hdur : (YoungDiagram.shiftLeft μ).durfeeLen ≤ K := by
    by_contra! hlt
    have hmem := YoungDiagram.mem_shiftLeft.mp (diag_mem_iff_lt_durfeeLen.mpr hlt)
    exact (diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem le_rfl (Nat.le_succ K) hmem)).false
  have heq : YoungDiagram.schmidtWeight 2 2 (morkMap μ) =
      YoungDiagram.schmidtWeight 2 1 (morkMap (YoungDiagram.shiftLeft μ)) := by
    rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) _
        ((colLen_zero_morkMap_le μ).trans (by omega : 2 * K ≤ K * 2 + (2 - 1))),
      YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) _
        ((colLen_zero_morkMap_le _).trans (by omega : 2 * (YoungDiagram.shiftLeft μ).durfeeLen ≤
          K * 2 + (1 - 1)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowLen_morkMap, rowLen_morkMap, show i * 2 + (2 - 1) = 2 * i + 1 from by omega,
      show i * 2 + (1 - 1) = 2 * i from by omega, morkRowLen_two_mul_add_one, morkRowLen_two_mul]
    by_cases h : (i, i + 1) ∈ μ
    · have hs : (i, i) ∈ YoungDiagram.shiftLeft μ := YoungDiagram.mem_shiftLeft.mpr h
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', ite_eq_left_iff.mpr fun h' ↦ absurd hs h',
        YoungDiagram.hookLength_shiftLeft_diag h]
    · have hs : (i, i) ∉ YoungDiagram.shiftLeft μ := fun hm ↦ h (YoungDiagram.mem_shiftLeft.mp hm)
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, ite_eq_right_iff.mpr fun h' ↦ absurd h' hs]
  rw [heq, schmidtWeight_two_one_morkMap]
  have := YoungDiagram.card_shiftLeft_add_colLen_zero μ; omega

/-- Total size `(morkMap μ).card = 2 * μ.card - μ.colLen 0`. -/
theorem card_morkMap (μ : _root_.YoungDiagram) :
    (morkMap μ).card = 2 * μ.card - μ.colLen 0 := by
  have := YoungDiagram.card_shiftLeft_add_colLen_zero μ
  have hsum := schmidtWeight_two_one_add_two_two (morkMap μ)
  rw [schmidtWeight_two_one_morkMap, schmidtWeight_two_two_morkMap] at hsum; omega

/-- Exact number of parts `(morkMap μ).colLen 0` in terms of `μ.durfeeLen`. -/
theorem colLen_zero_morkMap (μ : _root_.YoungDiagram) :
    (morkMap μ).colLen 0 =
      if μ.durfeeLen = 0 then 0
      else if (μ.durfeeLen - 1, μ.durfeeLen) ∈ μ then 2 * μ.durfeeLen
      else 2 * μ.durfeeLen - 1 := by
  let d := μ.durfeeLen
  have hlt_iff : ∀ k, k < (morkMap μ).colLen 0 ↔ (k / 2, (k + 1) / 2) ∈ μ := fun k ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_morkMap, morkRowLen_pos_iff]
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd0 h]
    exact Nat.eq_zero_of_le_zero ((colLen_zero_morkMap_le μ).trans_eq (by dsimp [d] at hd0; omega))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdpos.ne']
    have h0 : 2 * (d - 1) / 2 = d - 1 := by omega
    have h1 : (2 * (d - 1) + 1) / 2 = d - 1 := by omega
    have h2 : (2 * (d - 1) + 1 + 1) / 2 = d := by omega
    have hmem : (d - 1, d - 1) ∈ μ := diag_mem_iff_lt_durfeeLen.mpr (by omega)
    have hge : 2 * d - 1 ≤ (morkMap μ).colLen 0 := by
      have := (hlt_iff (2 * (d - 1))).mpr (by simpa [h0, h1] using hmem); omega
    have hle : (morkMap μ).colLen 0 ≤ 2 * d := colLen_zero_morkMap_le μ
    split_ifs with hlast
    · have := (hlt_iff (2 * (d - 1) + 1)).mpr (by simpa [h1, h2] using hlast); omega
    · have := mt (hlt_iff (2 * (d - 1) + 1)).mp (by simpa [h1, h2] using hlast); omega

private lemma colLen_zero_morkMap_cases (μ : _root_.YoungDiagram) :
    ((morkMap μ).colLen 0 = 0 ∧ μ.durfeeLen = 0) ∨
      (0 < μ.durfeeLen ∧ ((morkMap μ).colLen 0 = 2 * μ.durfeeLen ∨
        (morkMap μ).colLen 0 = 2 * μ.durfeeLen - 1)) := by
  have hc := colLen_zero_morkMap μ; split_ifs at hc with h0
  · exact Or.inl ⟨hc, h0⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero h0, Or.inl hc⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero h0, Or.inr hc⟩

/-- `(morkMap μ).colLen 0 ≡ 0` or `3 (mod 4)` iff `Even μ.durfeeLen`. -/
theorem colLen_zero_morkMap_mod_four_zero_or_three_iff (μ : _root_.YoungDiagram) :
    ((morkMap μ).colLen 0 % 4 = 0 ∨ (morkMap μ).colLen 0 % 4 = 3) ↔ Even μ.durfeeLen := by
  have hc := colLen_zero_morkMap_cases μ
  rcases Nat.even_or_odd μ.durfeeLen with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨fun _ ↦ ⟨m, hm⟩, fun _ ↦ by omega⟩
  · exact ⟨fun h ↦ by omega, fun ⟨k, hk⟩ ↦ by omega⟩

/-- `(morkMap μ).colLen 0 ≡ 1` or `2 (mod 4)` iff `Odd μ.durfeeLen`. -/
theorem colLen_zero_morkMap_mod_four_one_or_two_iff (μ : _root_.YoungDiagram) :
    ((morkMap μ).colLen 0 % 4 = 1 ∨ (morkMap μ).colLen 0 % 4 = 2) ↔ Odd μ.durfeeLen := by
  have hc := colLen_zero_morkMap_cases μ
  rcases Nat.even_or_odd μ.durfeeLen with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨fun h ↦ by omega, fun ⟨k, hk⟩ ↦ by omega⟩
  · exact ⟨fun _ ↦ ⟨m, hm⟩, fun _ ↦ by omega⟩

end MorkBijection

/-! ### Schmidt's Theorem and Its Length Refinement -/

section SchmidtTheorem

open _root_.YoungDiagram

/-- Bijection between partitions of `n` and strict Young diagrams of `(2, 1)`-Schmidt weight `n`. -/
def schmidtEquiv (n : ℕ) :
    Nat.Partition n ≃
      { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n } :=
  ⟨fun p ↦ ⟨morkMap (ofPartition p), isStrictPartition_morkMap _,
      by rw [schmidtWeight_two_one_morkMap, card_ofPartition]⟩,
   fun lam ↦ (morkInv lam.1).toPartition
      (by rw [← schmidtWeight_two_one_morkMap (morkInv lam.1), morkMap_morkInv lam.2.1, lam.2.2]),
   fun p ↦ ofPartition_injective (by dsimp only; rw [ofPartition_toPartition, morkInv_morkMap]),
   fun lam ↦ Subtype.ext (by dsimp only; rw [ofPartition_toPartition, morkMap_morkInv lam.2.1])⟩

@[simp] theorem schmidtEquiv_apply_coe (n : ℕ) (p : Nat.Partition n) :
    (schmidtEquiv n p).1 = morkMap (ofPartition p) := by rfl

/-- `Fintype` instance for strict Young diagrams with `(2, 1)`-Schmidt weight `n`. -/
scoped instance instFintypeStrictSchmidtWeight (n : ℕ) :
    Fintype { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n } :=
  Fintype.ofEquiv (Nat.Partition n) (schmidtEquiv n)

/-- **Schmidt's theorem**: the number of partitions of `n` equals the number of strict partitions
`lam` with `λ₁ + λ₃ + λ₅ + ⋯ = n`. -/
theorem schmidt_card_eq (n : ℕ) :
    Fintype.card (Nat.Partition n) =
      Fintype.card { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n } :=
  Fintype.card_congr (schmidtEquiv n)

/-- `Nat.Partition.distincts` formulation of Schmidt's theorem, summing over `m ≤ 2 * n`. -/
theorem schmidt_card_eq_sum_distincts (n : ℕ) :
    Fintype.card (Nat.Partition n) = ∑ m ∈ Finset.range (2 * n + 1),
      ((Nat.Partition.distincts m).filter fun q ↦
        YoungDiagram.schmidtWeight 2 1 (ofPartition q) = n).card := by
  rw [schmidt_card_eq, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun lam : { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n } ↦ lam.1.card)
    (t := Finset.range (2 * n + 1)) fun lam _ ↦ Finset.mem_range.mpr <| by
      dsimp only; have hm := morkMap_morkInv lam.2.1
      have hw := lam.2.2; rw [← hm, schmidtWeight_two_one_morkMap] at hw
      rw [← hm, card_morkMap, hw]; omega]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.card_bij
    (fun lam hlam ↦ (YoungDiagram.equivStrictPartition m
      ⟨lam.1, (Finset.mem_filter.mp hlam).2, lam.2.1⟩).1)
    (fun lam hlam ↦ Finset.mem_filter.mpr
      ⟨(YoungDiagram.equivStrictPartition m ⟨lam.1, (Finset.mem_filter.mp hlam).2, lam.2.1⟩).2,
        by rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition, lam.2.2]⟩)
    (fun _ _ _ _ h ↦ Subtype.ext <| by
      have h' := congrArg ofPartition h
      rwa [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition,
        YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition] at h')
    (fun q hq ↦ ⟨⟨ofPartition q,
        YoungDiagram.equivStrictPartition_symm_apply_coe m ⟨q, (Finset.mem_filter.mp hq).1⟩ ▸
          ((YoungDiagram.equivStrictPartition m).symm ⟨q, (Finset.mem_filter.mp hq).1⟩).2.2,
        (Finset.mem_filter.mp hq).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_ofPartition q⟩,
      by rw [YoungDiagram.equivStrictPartition_apply_coe, toPartition_ofPartition]⟩)

/-- There are `7` partitions of `5` and `7` strict partitions with `(2, 1)`-Schmidt weight `5`. -/
theorem schmidt_five_example :
    Fintype.card (Nat.Partition 5) = 7 ∧ Fintype.card { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = 5 } = 7 := by
  have hr3_zero : ∀ {lam : _root_.YoungDiagram}, lam.IsStrictPartition →
      YoungDiagram.schmidtWeight 2 1 lam = 5 → lam.rowLen 3 = 0 := fun {lam} hs hw ↦ by
    by_contra hpos; replace hpos := Nat.pos_of_ne_zero hpos
    have hstr := isStrictPartition_iff.mp hs
    have hr2 : 0 < lam.rowLen 2 := lt_of_lt_of_le hpos (lam.rowLen_anti 2 3 (by decide))
    have hr1 : 0 < lam.rowLen 1 := lt_of_lt_of_le hr2 (lam.rowLen_anti 1 2 (by decide))
    have := hstr 2 3 (by decide) hr2; have := hstr 1 2 (by decide) hr1
    have := hstr 0 1 (by decide) (lt_of_lt_of_le hr1 (lam.rowLen_anti 0 1 (by decide)))
    have hsw := YoungDiagram.schmidtWeight_one_eq_rowLen_zero_add (by decide : 1 ≤ 2) lam
    have hsw2 := YoungDiagram.schmidtWeight_one_eq_rowLen_zero_add (by decide : 1 ≤ 2)
      (dropRows 2 lam)
    simp only [rowLen_dropRows, add_zero] at hsw2; omega
  let T := { f : Fin 3 → Fin 6 // Antitone f ∧
    (∀ i j : Fin 3, i < j → 0 < (f i).1 → (f j).1 < (f i).1) ∧ (f 0).1 + (f 2).1 = 5 }
  have heq : { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = 5 } ≃ T :=
    { toFun := fun ⟨lam, hs, hw⟩ ↦
        have hr0 : lam.rowLen 0 ≤ 5 := by
          rw [YoungDiagram.schmidtWeight_one_eq_rowLen_zero_add (by decide) lam] at hw; omega
        have hcol : lam.colLen 0 ≤ 3 := not_lt.mp fun h3 ↦
          (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h3)).ne' (hr3_zero hs hw)
        ⟨fun i ↦ ⟨lam.rowLen i, Nat.lt_succ_of_le ((lam.rowLen_anti 0 i i.zero_le).trans hr0)⟩,
          fun i j hij ↦ lam.rowLen_anti i j hij, fun i j hij hp ↦ (isStrictPartition_iff.mp hs) i j
            hij hp, by dsimp only; rw [← hw, YoungDiagram.schmidtWeight_eq_sum_range_of_le
              (by decide) lam (by omega : lam.colLen 0 ≤ 2 * 2 + (1 - 1)),
              Finset.sum_range_succ, Finset.sum_range_one]; rfl⟩
      invFun := fun ⟨f, hanti, hstr, hsum⟩ ↦
        ⟨ofRowLensFin (fun i : Fin 3 ↦ (f i).1) (show Antitone _ from fun _ _ h ↦ hanti h), by
          rw [isStrictPartition_iff]; intro i j hij hpi
          by_cases hi : i < 3
          · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩] at hpi ⊢
            by_cases hj : j < 3
            · rw [rowLen_ofRowLensFin _ _ ⟨j, hj⟩]; exact hstr ⟨i, hi⟩ ⟨j, hj⟩ hij hpi
            · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hj)]; exact hpi
          · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)] at hpi; omega, by
            have hcol := (colLen_zero_ofRowLensFin_le (fun i : Fin 3 ↦ (f i).1)
              (show Antitone _ from fun _ _ h ↦ hanti h)).trans (by decide : 3 ≤ 2 * 2 + (1 - 1))
            rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) _ hcol,
              Finset.sum_range_succ, Finset.sum_range_one]
            change (ofRowLensFin _ _).rowLen (0 : Fin 3) +
              (ofRowLensFin _ _).rowLen (2 : Fin 3) = 5
            rw [rowLen_ofRowLensFin, rowLen_ofRowLensFin]; exact hsum⟩
      left_inv := fun ⟨lam, hs, hw⟩ ↦ Subtype.ext <| rowLen_injective <| funext fun i ↦ by
        by_cases hi : i < 3
        · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
        · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
          exact (Nat.eq_zero_of_le_zero
            ((lam.rowLen_anti 3 i (not_lt.mp hi)).trans_eq (hr3_zero hs hw))).symm
      right_inv := fun ⟨_, _, _, _⟩ ↦ Subtype.ext <| funext fun i ↦
        Fin.ext (rowLen_ofRowLensFin _ _ i) }
  have h5 := (Fintype.card_congr heq).trans (by decide : Fintype.card T = 7)
  exact ⟨(schmidt_card_eq 5).trans h5, h5⟩

/-- Equivalence between `Nat.Partition n` of length `ℓ` and Young diagrams of size `n` and
`colLen 0 = ℓ`. -/
def partitionLengthEquivDiagram (n ℓ : ℕ) :
    { p : Nat.Partition n // p.parts.card = ℓ } ≃
      { μ : _root_.YoungDiagram // μ.card = n ∧ μ.colLen 0 = ℓ } :=
  ⟨fun p ↦ ⟨ofPartition p.1, card_ofPartition p.1, (colLen_zero_ofPartition p.1).trans p.2⟩,
   fun μ ↦ ⟨μ.1.toPartition μ.2.1, by
     rw [toPartition_parts, Multiset.coe_card, length_rowLens, μ.2.2]⟩,
   fun _ ↦ Subtype.ext toPartition_ofPartition, fun μ ↦ Subtype.ext (ofPartition_toPartition μ.2.1)⟩

/-- `Fintype` instance for Young diagrams of size `n` and length `ℓ`. -/
scoped instance instFintypeDiagramCardColLen (n ℓ : ℕ) :
    Fintype { μ : _root_.YoungDiagram // μ.card = n ∧ μ.colLen 0 = ℓ } :=
  Fintype.ofEquiv { p : Nat.Partition n // p.parts.card = ℓ } (partitionLengthEquivDiagram n ℓ)

/-- Length-refined Schmidt bijection in unconditional additive form (`lam.card + ℓ = 2 * n`). -/
def schmidtRefinementAddEquiv (n ℓ : ℕ) :
    { μ : _root_.YoungDiagram // μ.card = n ∧ μ.colLen 0 = ℓ } ≃
      { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
        YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card + ℓ = 2 * n } where
  toFun μ := ⟨morkMap μ.1, isStrictPartition_morkMap μ.1,
    (schmidtWeight_two_one_morkMap μ.1).trans μ.2.1, by
      have hcard := YoungDiagram.card_shiftLeft_add_colLen_zero μ.1
      rw [card_morkMap, μ.2.1, μ.2.2]; rw [μ.2.1, μ.2.2] at hcard; omega⟩
  invFun lam :=
    let μ := morkInv lam.1
    have hmap : morkMap μ = lam.1 := morkMap_morkInv lam.2.1
    have hμ_card : μ.card = n := by rw [← schmidtWeight_two_one_morkMap μ, hmap, lam.2.2.1]
    ⟨μ, hμ_card, by
      have hc := card_morkMap μ; have hle := YoungDiagram.card_shiftLeft_add_colLen_zero μ
      rw [hmap, hμ_card] at hc; rw [hμ_card] at hle; have := lam.2.2.2; omega⟩
  left_inv μ := Subtype.ext (morkInv_morkMap μ.1)
  right_inv lam := Subtype.ext (morkMap_morkInv lam.2.1)

/-- `Fintype` instance for strict Young diagrams with `(2, 1)`-Schmidt weight `n` and
additive size `lam.card + ℓ = 2 * n`. -/
scoped instance instFintypeStrictSchmidtAdd (n ℓ : ℕ) :
    Fintype { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
      YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card + ℓ = 2 * n } :=
  Fintype.ofEquiv _ (schmidtRefinementAddEquiv n ℓ)

/-- `Fintype` instance for strict Young diagrams with `(2, 1)`-Schmidt weight `n` and
size `2 * n - ℓ`. -/
scoped instance instFintypeStrictSchmidtSub (n ℓ : ℕ) :
    Fintype { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
      YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card = 2 * n - ℓ } :=
  Fintype.ofEquiv { lam : { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n } // lam.1.card = 2 * n - ℓ }
    ⟨fun ⟨⟨lam, hs, hw⟩, hc⟩ ↦ ⟨lam, hs, hw, hc⟩, fun ⟨lam, hs, hw, hc⟩ ↦ ⟨⟨lam, hs, hw⟩, hc⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` instance for strict Young diagrams with `(2, 1)`-Schmidt weight `n` and
integer-valued size `2 * (n : ℤ) - ℓ`. -/
scoped instance instFintypeStrictSchmidtInt (n ℓ : ℕ) :
    Fintype { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
      YoungDiagram.schmidtWeight 2 1 lam = n ∧ (lam.card : ℤ) = 2 * (n : ℤ) - (ℓ : ℤ) } :=
  Fintype.ofEquiv { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
      YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card + ℓ = 2 * n }
    ⟨fun ⟨lam, hs, hw, hc⟩ ↦ ⟨lam, hs, hw, by omega⟩,
     fun ⟨lam, hs, hw, hc⟩ ↦ ⟨lam, hs, hw, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Length refinement of Schmidt's theorem in exact additive form (`lam.card + ℓ = 2 * n`),
holding unconditionally for all `n, ℓ : ℕ`. -/
theorem schmidt_refinement_card_eq_add (n ℓ : ℕ) :
    Fintype.card { μ : _root_.YoungDiagram // μ.card = n ∧ μ.colLen 0 = ℓ } =
      Fintype.card { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
        YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card + ℓ = 2 * n } :=
  Fintype.card_congr (schmidtRefinementAddEquiv n ℓ)

/-- Length refinement of Schmidt's theorem in exact integer form
(`(lam.card : ℤ) = 2 * n - ℓ`), holding unconditionally for all `n, ℓ : ℕ`. -/
theorem schmidt_refinement_card_eq_int (n ℓ : ℕ) :
    Fintype.card { μ : _root_.YoungDiagram // μ.card = n ∧ μ.colLen 0 = ℓ } =
      Fintype.card { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
        YoungDiagram.schmidtWeight 2 1 lam = n ∧
        (lam.card : ℤ) = 2 * (n : ℤ) - (ℓ : ℤ) } := by
  rw [schmidt_refinement_card_eq_add]
  exact Fintype.card_congr ⟨fun ⟨lam, hs, hw, hc⟩ ↦ ⟨lam, hs, hw, by omega⟩,
    fun ⟨lam, hs, hw, hc⟩ ↦ ⟨lam, hs, hw, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Length refinement of Schmidt's theorem in `ℕ`-subtraction form for `ℓ ≤ 2 * n` (guarding
truncated `ℕ`-subtraction when `2 * n < ℓ`). -/
theorem schmidt_refinement_card_eq (n ℓ : ℕ) (hℓ : ℓ ≤ 2 * n) :
    Fintype.card { μ : _root_.YoungDiagram // μ.card = n ∧ μ.colLen 0 = ℓ } =
      Fintype.card { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
        YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card = 2 * n - ℓ } := by
  rw [schmidt_refinement_card_eq_add]
  exact Fintype.card_congr ⟨fun ⟨lam, hs, hw, hc⟩ ↦ ⟨lam, hs, hw, by omega⟩,
    fun ⟨lam, hs, hw, hc⟩ ↦ ⟨lam, hs, hw, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nat.Partition` form of the length refinement of Schmidt's theorem for `ℓ ≤ 2 * n`. -/
theorem schmidt_refinement_partition_card_eq (n ℓ : ℕ) (hℓ : ℓ ≤ 2 * n) :
    Fintype.card { p : Nat.Partition n // p.parts.card = ℓ } =
      Fintype.card { q : Nat.Partition.distincts (2 * n - ℓ) //
        YoungDiagram.schmidtWeight 2 1 (ofPartition q.1) = n } := by
  rw [Fintype.card_congr (partitionLengthEquivDiagram n ℓ), schmidt_refinement_card_eq n ℓ hℓ]
  exact Fintype.card_congr
    ⟨fun ⟨lam, hs, hw, hc⟩ ↦ ⟨YoungDiagram.equivStrictPartition (2 * n - ℓ) ⟨lam, hc, hs⟩,
       by rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition, hw]⟩,
     fun ⟨q, hq⟩ ↦ ⟨ofPartition q.1,
       YoungDiagram.equivStrictPartition_symm_apply_coe (2 * n - ℓ) q ▸
         ((YoungDiagram.equivStrictPartition (2 * n - ℓ)).symm q).2.2,
       hq, card_ofPartition q.1⟩,
     fun ⟨_, _, _, hc⟩ ↦ Subtype.ext (by
       dsimp only; rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition hc]),
     fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext (by
       dsimp only; rw [YoungDiagram.equivStrictPartition_apply_coe, toPartition_ofPartition]))⟩

/-- Polynomial identity equating `∑_{λ ∈ D, sw(λ) = n} z^{|λ|}` and
`∑_{μ ∈ P, |μ| = n} z^{2n - ℓ(μ)}`. -/
theorem schmidt_refinement_poly_eq {R : Type*} [CommSemiring R] (n : ℕ) :
    (∑ lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ YoungDiagram.schmidtWeight 2 1 lam = n },
      (Polynomial.X : Polynomial R) ^ lam.1.card) =
    ∑ p : Nat.Partition n, (Polynomial.X : Polynomial R) ^ (2 * n - p.parts.card) := by
  symm; refine Fintype.sum_equiv (schmidtEquiv n) _ _ fun p ↦ ?_
  rw [schmidtEquiv_apply_coe, card_morkMap, card_ofPartition, colLen_zero_ofPartition]

private lemma sigma_distincts_ext {m₁ m₂ : ℕ} {q₁ : Nat.Partition.distincts m₁}
    {q₂ : Nat.Partition.distincts m₂} (hm : m₁ = m₂) (hp : q₁.1.parts = q₂.1.parts) :
    (⟨m₁, q₁⟩ : Σ m : ℕ, Nat.Partition.distincts m) = ⟨m₂, q₂⟩ := by
  subst hm; exact congrArg (Sigma.mk m₁) (Subtype.ext (Nat.Partition.ext hp))

/-- `Fintype` instance for `Σ m, Nat.Partition.distincts m` with `m + ℓ = 2 * n` and
`(2, 1)`-Schmidt weight `n`. -/
scoped instance instFintypeDistinctsSchmidtAdd (n ℓ : ℕ) :
    Fintype { q : Σ m : ℕ, Nat.Partition.distincts m //
      q.1 + ℓ = 2 * n ∧
        YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition q.2.1) = n } :=
  Fintype.ofEquiv { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧
      YoungDiagram.schmidtWeight 2 1 lam = n ∧ lam.card + ℓ = 2 * n }
    ⟨fun lam ↦ ⟨⟨lam.1.card, YoungDiagram.equivStrictPartition lam.1.card
        ⟨lam.1, rfl, lam.2.1⟩⟩, lam.2.2.2, by
        rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition, lam.2.2.1]⟩,
     fun q ↦ ⟨ofPartition q.1.2.1,
        YoungDiagram.equivStrictPartition_symm_apply_coe q.1.1 q.1.2 ▸
          ((YoungDiagram.equivStrictPartition q.1.1).symm q.1.2).2.2,
        q.2.2, by rw [card_ofPartition]; exact q.2.1⟩,
     fun _ ↦ Subtype.ext (by
       dsimp only; rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition]),
     fun ⟨⟨m, p⟩, _, _⟩ ↦ Subtype.ext <| by
        have hm : (ofPartition p.1).card = m := card_ofPartition p.1
        have hparts : (YoungDiagram.equivStrictPartition (ofPartition p.1).card
            ⟨ofPartition p.1, rfl,
              YoungDiagram.equivStrictPartition_symm_apply_coe m p ▸
                ((YoungDiagram.equivStrictPartition m).symm p).2.2⟩).1.parts = p.1.parts := by
          rw [YoungDiagram.equivStrictPartition_apply_coe, toPartition_parts,
            rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
        exact sigma_distincts_ext hm hparts⟩

/-- `Fintype` instance for `Σ m, Nat.Partition.distincts m` with `(m : ℤ) = 2 * n - ℓ` and
`(2, 1)`-Schmidt weight `n`. -/
scoped instance instFintypeDistinctsSchmidtInt (n ℓ : ℕ) :
    Fintype { q : Σ m : ℕ, Nat.Partition.distincts m //
      (q.1 : ℤ) = 2 * (n : ℤ) - (ℓ : ℤ) ∧
        YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition q.2.1) = n } :=
  Fintype.ofEquiv { q : Σ m : ℕ, Nat.Partition.distincts m //
      q.1 + ℓ = 2 * n ∧
        YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition q.2.1) = n }
    ⟨fun ⟨q, hadd, hw⟩ ↦ ⟨q, by omega, hw⟩,
     fun ⟨q, hint, hw⟩ ↦ ⟨q, by omega, hw⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Unconditional `Nat.Partition` form of the length refinement of Schmidt's theorem in exact
additive form (`q.1 + ℓ = 2 * n`). -/
theorem schmidt_refinement_partition_card_eq_add (n ℓ : ℕ) :
    Fintype.card { p : Nat.Partition n // p.parts.card = ℓ } =
      Fintype.card { q : Σ m : ℕ, Nat.Partition.distincts m //
        q.1 + ℓ = 2 * n ∧
          YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition q.2.1) = n } := by
  rw [Fintype.card_congr (partitionLengthEquivDiagram n ℓ), schmidt_refinement_card_eq_add n ℓ]
  exact Fintype.card_congr
    ⟨fun lam ↦ ⟨⟨lam.1.card, YoungDiagram.equivStrictPartition lam.1.card
        ⟨lam.1, rfl, lam.2.1⟩⟩, lam.2.2.2, by
        rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition, lam.2.2.1]⟩,
     fun q ↦ ⟨ofPartition q.1.2.1,
        YoungDiagram.equivStrictPartition_symm_apply_coe q.1.1 q.1.2 ▸
          ((YoungDiagram.equivStrictPartition q.1.1).symm q.1.2).2.2,
        q.2.2, by rw [card_ofPartition]; exact q.2.1⟩,
     fun _ ↦ Subtype.ext (by
       dsimp only; rw [YoungDiagram.equivStrictPartition_apply_coe, ofPartition_toPartition]),
     fun ⟨⟨m, p⟩, _, _⟩ ↦ Subtype.ext <| by
        have hm : (ofPartition p.1).card = m := card_ofPartition p.1
        have hparts : (YoungDiagram.equivStrictPartition (ofPartition p.1).card
            ⟨ofPartition p.1, rfl,
              YoungDiagram.equivStrictPartition_symm_apply_coe m p ▸
                ((YoungDiagram.equivStrictPartition m).symm p).2.2⟩).1.parts = p.1.parts := by
          rw [YoungDiagram.equivStrictPartition_apply_coe, toPartition_parts,
            rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
        exact sigma_distincts_ext hm hparts⟩

/-- Unconditional `Nat.Partition` form of the length refinement of Schmidt's theorem in exact
integer form (`(q.1 : ℤ) = 2 * n - ℓ`). -/
theorem schmidt_refinement_partition_card_eq_int (n ℓ : ℕ) :
    Fintype.card { p : Nat.Partition n // p.parts.card = ℓ } =
      Fintype.card { q : Σ m : ℕ, Nat.Partition.distincts m //
        (q.1 : ℤ) = 2 * (n : ℤ) - (ℓ : ℤ) ∧
          YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition q.2.1) = n } := by
  rw [schmidt_refinement_partition_card_eq_add]
  exact Fintype.card_congr
    ⟨fun ⟨q, hadd, hw⟩ ↦ ⟨q, by omega, hw⟩,
     fun ⟨q, hint, hw⟩ ↦ ⟨q, by omega, hw⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Non-degenerate joint-hypothesis witness for the length-refined Schmidt theorem at
`n = 5, ℓ = 3`: `3 ≤ 2 * 5`, there are `2` partitions of `5` with `3` parts (`(3, 1, 1)` and
`(2, 2, 1)`), and there are `2` distinct partitions of `2 * 5 - 3 = 7` with `(2, 1)`-Schmidt
weight `5`. -/
theorem schmidt_refinement_five_three_example :
    3 ≤ 2 * 5 ∧
      Fintype.card { p : Nat.Partition 5 // p.parts.card = 3 } = 2 ∧
      Fintype.card { q : Nat.Partition.distincts (2 * 5 - 3) //
        YoungDiagram.schmidtWeight 2 1 (_root_.YoungDiagram.ofPartition q.1) = 5 } = 2 := by
  let p₁ : Nat.Partition 5 :=
    { parts := ↑[3, 1, 1]
      parts_pos := by decide
      parts_sum := by decide }
  let p₂ : Nat.Partition 5 :=
    { parts := ↑[2, 2, 1]
      parts_pos := by decide
      parts_sum := by decide }
  have hmem3 : 3 ∈ p₁.parts := by decide
  have hnot3 : 3 ∉ p₂.parts := by decide
  have hclass : ∀ p : Nat.Partition 5, p.parts.card = 3 → p = p₁ ∨ p = p₂ := fun p hcard ↦ by
    obtain ⟨L, hL⟩ := Quotient.exists_rep p.parts
    have hp : p.parts = (L : Multiset ℕ) := hL.symm
    rw [hp, Multiset.coe_card] at hcard
    match L with
    | [a, b, c] =>
      have ha : 0 < a := p.parts_pos (hp ▸ by simp)
      have hb : 0 < b := p.parts_pos (hp ▸ by simp)
      have hc : 0 < c := p.parts_pos (hp ▸ by simp)
      have hsum : a + (b + c) = 5 := by simpa [hp] using p.parts_sum
      have hcases : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
          (a = 1 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨
          (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 2) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl (Nat.Partition.ext (hp.trans (by decide)))
      · exact Or.inl (Nat.Partition.ext (hp.trans (by decide)))
      · exact Or.inl (Nat.Partition.ext (hp.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext (hp.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext (hp.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext (hp.trans (by decide)))
  let e : { p : Nat.Partition 5 // p.parts.card = 3 } ≃ Bool :=
    { toFun := fun p ↦ decide (3 ∈ p.1.parts)
      invFun := fun b ↦ if b then ⟨p₁, rfl⟩ else ⟨p₂, rfl⟩
      left_inv := fun ⟨p, hc⟩ ↦ by rcases hclass p hc with rfl | rfl <;> simp [hmem3, hnot3]
      right_inv := fun b ↦ by cases b <;> simp [hmem3, hnot3] }
  have hlhs : Fintype.card { p : Nat.Partition 5 // p.parts.card = 3 } = 2 :=
    (Fintype.card_congr e).trans (by decide)
  exact ⟨by decide, hlhs, (schmidt_refinement_partition_card_eq 5 3 (by decide)).symm.trans hlhs⟩

private lemma rowLens_morkMap_ofRowLensFin {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hlen : L.length ≤ 2 * n)
    (hL : ∀ k : Fin (2 * n), morkRowLenFin f k.1 = L.getD k.1 0) :
    (morkMap (ofRowLensFin f hf)).rowLens = L := by
  refine rowLens_eq_of_rowLen L (fun k ↦ ?_) hpos
  rw [rowLen_morkMap, morkRowLen_ofRowLensFin]
  by_cases hk : k < 2 * n
  · exact hL ⟨k, hk⟩
  · rw [morkRowLenFin_def, dite_eq_right (by omega : ¬ k / 2 < n),
      List.getD_eq_default _ _ (by omega)]

/-- Explicit verification of the `7` partitions of `5` (`final_draft.tex`, line 58) and their
`7` distinct images under Mork's bijection (`final_draft.tex`, line 78): `(5) ↦ (5, 4)`,
`(4, 1) ↦ (5, 3)`, `(3, 2) ↦ (4, 3, 1)`, `(3, 1, 1) ↦ (5, 2)`, `(2, 2, 1) ↦ (4, 2, 1)`,
`(2, 1, 1, 1) ↦ (5, 1)`, and `(1, 1, 1, 1, 1) ↦ (5)`. -/
theorem morkBijection_five_list_check :
    (morkMap (ofRowLensFin ![5] (by decide))).rowLens = [5, 4] ∧
    (morkMap (ofRowLensFin ![4, 1] (by decide))).rowLens = [5, 3] ∧
    (morkMap (ofRowLensFin ![3, 2] (by decide))).rowLens = [4, 3, 1] ∧
    (morkMap (ofRowLensFin ![3, 1, 1] (by decide))).rowLens = [5, 2] ∧
    (morkMap (ofRowLensFin ![2, 2, 1] (by decide))).rowLens = [4, 2, 1] ∧
    (morkMap (ofRowLensFin ![2, 1, 1, 1] (by decide))).rowLens = [5, 1] ∧
    (morkMap (ofRowLensFin ![1, 1, 1, 1, 1] (by decide))).rowLens = [5] :=
  ⟨rowLens_morkMap_ofRowLensFin _ _ [5, 4] (by decide) (by decide) (by decide),
   rowLens_morkMap_ofRowLensFin _ _ [5, 3] (by decide) (by decide) (by decide),
   rowLens_morkMap_ofRowLensFin _ _ [4, 3, 1] (by decide) (by decide) (by decide),
   rowLens_morkMap_ofRowLensFin _ _ [5, 2] (by decide) (by decide) (by decide),
   rowLens_morkMap_ofRowLensFin _ _ [4, 2, 1] (by decide) (by decide) (by decide),
   rowLens_morkMap_ofRowLensFin _ _ [5, 1] (by decide) (by decide) (by decide),
   rowLens_morkMap_ofRowLensFin _ _ [5] (by decide) (by decide) (by decide)⟩

end SchmidtTheorem

end Papers.arxiv_2207_14586
