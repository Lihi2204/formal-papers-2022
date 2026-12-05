module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingliang Zhu and Antal Joós, "Packing 1.35·10^{11} rectangles into a unit square",
arXiv:2211.10356 (v1), https://arxiv.org/abs/2211.10356. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Packing.RectanglePacking.Basic

/-!
# Meir–Moser Rectangle Packing Definitions and Constants

Foundational definitions, canonical packing predicates, empty-box extensions, concrete
numerical parameters, and `[0, 1]^2` non-vacuity witnesses for packing the Meir–Moser
rectangles `P_i` of dimensions `(1 / i) × (1 / (i + 1))` (`i ∈ ℕ+`).

## Main declarations

- `meirMoserWidth`, `meirMoserHeight`, `meirMoserWidth_pos`, `meirMoserHeight_pos`,
  `meirMoserHeight_lt_width`, `meirMoserWidth_mul_height`
- `HasMeirMoserPrefixPacking`, `HasMeirMoserFullPacking`, `HasMeirMoserPrefixPacking.mono`,
  `HasMeirMoserPrefixPacking.mono_box`, `HasMeirMoserFullPacking.mono_box`,
  `HasMeirMoserFullPacking.to_prefix`, `finEquivMeirMoserPrefix`,
  `hasMeirMoserPrefixPacking_iff_fin`
- `HasMeirMoserPackingWithEmptyBox`, `HasMeirMoserPackingWithEmptyBox.to_prefix`,
  `HasMeirMoserPackingWithEmptyBox.mono_emptyBox`,
  `hasMeirMoserPackingWithEmptyBox_iff_sum`
- `juliaPackedCount`, `emptyBoxWidth`, `emptyBoxHeight`, `gridSideCount`, `totalPackedTarget`,
  `corollarySide`, `corollaryEpsilonBound`
- `hasMeirMoserPrefixPacking_zero`, `hasMeirMoserPackingWithEmptyBox_one`,
  `hasMeirMoserPrefixPacking_one`

## Source correspondence

Corresponds to `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`):
- Abstract, Section 1, and area-estimation proof: `meirMoserWidth`, `meirMoserHeight`,
  `HasMeirMoserPrefixPacking`, `HasMeirMoserFullPacking`, `finEquivMeirMoserPrefix`.
- Subsection 2.1 (computer-assisted packing with an empty box): `HasMeirMoserPackingWithEmptyBox`,
  `juliaPackedCount`, `emptyBoxWidth`, `emptyBoxHeight`, `gridSideCount`, `totalPackedTarget`.
- Subsection 2.3 (final packing corollary): `corollarySide`, `corollaryEpsilonBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_10356

open PaperLib.EuclideanGeometry

/-! ### Meir–Moser rectangle sequence -/

section MeirMoserSequence

/-- Width `1 / i` of the `i`-th Meir–Moser rectangle `P_i` for `i : ℕ+`. -/
noncomputable def meirMoserWidth (i : ℕ+) : ℝ := 1 / (i : ℝ)

theorem meirMoserWidth_def (i : ℕ+) : meirMoserWidth i = 1 / (i : ℝ) := by rfl

/-- Height `1 / (i + 1)` of the `i`-th Meir–Moser rectangle `P_i` for `i : ℕ+`. -/
noncomputable def meirMoserHeight (i : ℕ+) : ℝ := 1 / ((i : ℝ) + 1)

theorem meirMoserHeight_def (i : ℕ+) : meirMoserHeight i = 1 / ((i : ℝ) + 1) := by rfl

/-- Every Meir–Moser rectangle has strictly positive width. -/
@[simp, grind .]
theorem meirMoserWidth_pos (i : ℕ+) : 0 < meirMoserWidth i := by
  rw [meirMoserWidth_def]
  positivity

/-- Every Meir–Moser rectangle has strictly positive height. -/
@[simp, grind .]
theorem meirMoserHeight_pos (i : ℕ+) : 0 < meirMoserHeight i := by
  rw [meirMoserHeight_def]
  positivity

/-- For every `i : ℕ+`, the height `1 / (i + 1)` is strictly less than the width `1 / i`. -/
@[simp, grind .]
theorem meirMoserHeight_lt_width (i : ℕ+) : meirMoserHeight i < meirMoserWidth i := by
  rw [meirMoserHeight_def, meirMoserWidth_def]
  have hi : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr i.pos
  exact one_div_lt_one_div_of_lt hi (lt_add_one (i : ℝ))

/-- Partial-fraction area identity `1 / (i * (i + 1)) = 1 / i - 1 / (i + 1)` for `P_i`. -/
@[simp, grind =]
theorem meirMoserWidth_mul_height (i : ℕ+) :
    meirMoserWidth i * meirMoserHeight i = 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) := by
  rw [meirMoserWidth_def, meirMoserHeight_def]
  have hi : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.ne_zero
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Product form `meirMoserWidth i * meirMoserHeight i = 1 / (i * (i + 1))` of the area of
`P_i`. -/
theorem meirMoserWidth_mul_height_eq_div (i : ℕ+) :
    meirMoserWidth i * meirMoserHeight i = 1 / ((i : ℝ) * ((i : ℝ) + 1)) := by
  rw [meirMoserWidth_def, meirMoserHeight_def, one_div_mul_one_div]

/-- Difference form `meirMoserWidth i * meirMoserHeight i = meirMoserWidth i - meirMoserHeight i`
of the area of `P_i`. -/
theorem meirMoserWidth_mul_height_eq_sub (i : ℕ+) :
    meirMoserWidth i * meirMoserHeight i = meirMoserWidth i - meirMoserHeight i := by
  rw [meirMoserWidth_mul_height, meirMoserWidth_def, meirMoserHeight_def]

/-- Every Meir–Moser rectangle has nonnegative width. -/
theorem meirMoserWidth_nonneg (i : ℕ+) : 0 ≤ meirMoserWidth i :=
  (meirMoserWidth_pos i).le

/-- Every Meir–Moser rectangle has nonnegative height. -/
theorem meirMoserHeight_nonneg (i : ℕ+) : 0 ≤ meirMoserHeight i :=
  (meirMoserHeight_pos i).le

/-- For every `i : ℕ+`, `meirMoserHeight i ≤ meirMoserWidth i`. -/
theorem meirMoserHeight_le_width (i : ℕ+) : meirMoserHeight i ≤ meirMoserWidth i :=
  (meirMoserHeight_lt_width i).le

end MeirMoserSequence

/-! ### Prefix and full Meir–Moser packing predicates -/

section PackingPredicates

/-- Predicate asserting that the first `N` Meir–Moser rectangles `P_1, ..., P_N` admit a rotatable
axis-parallel packing inside `[0, W] × [0, H]`. -/
def HasMeirMoserPrefixPacking (N : ℕ) (W H : ℝ) : Prop :=
  HasAxisParallelRotatableRectPacking
    (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1)
    (fun i ↦ meirMoserHeight i.1) W H

theorem hasMeirMoserPrefixPacking_def (N : ℕ) (W H : ℝ) :
    HasMeirMoserPrefixPacking N W H =
      HasAxisParallelRotatableRectPacking
        (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1)
        (fun i ↦ meirMoserHeight i.1) W H := by
  rfl

@[simp, grind =]
theorem hasMeirMoserPrefixPacking_iff {N : ℕ} {W H : ℝ} :
    HasMeirMoserPrefixPacking N W H ↔
      HasAxisParallelRotatableRectPacking
        (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1)
        (fun i ↦ meirMoserHeight i.1) W H :=
  Iff.rfl

/-- Predicate asserting that all Meir–Moser rectangles `P_i` (`i ∈ ℕ+`) admit a rotatable
axis-parallel packing inside `[0, W] × [0, H]`. -/
def HasMeirMoserFullPacking (W H : ℝ) : Prop :=
  HasAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight W H

theorem hasMeirMoserFullPacking_def (W H : ℝ) :
    HasMeirMoserFullPacking W H =
      HasAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight W H := by
  rfl

@[simp, grind =]
theorem hasMeirMoserFullPacking_iff {W H : ℝ} :
    HasMeirMoserFullPacking W H ↔
      HasAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight W H :=
  Iff.rfl

/-- A rotatable packing of `P_1, ..., P_N` restricts to a packing of `P_1, ..., P_M` whenever
`M ≤ N`. -/
theorem HasMeirMoserPrefixPacking.mono {M N : ℕ} {W H : ℝ}
    (hp : HasMeirMoserPrefixPacking N W H) (hMN : M ≤ N) :
    HasMeirMoserPrefixPacking M W H := by
  let f : {k : ℕ+ // (k : ℕ) ≤ M} → {k : ℕ+ // (k : ℕ) ≤ N} := fun i ↦ ⟨i.1, i.2.trans hMN⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {k : ℕ+ // (k : ℕ) ≤ N} ↦ x.1) h)
  exact hasMeirMoserPrefixPacking_iff.mpr ((hasMeirMoserPrefixPacking_iff.mp hp).comp_injective hf)

/-- Enlarging the container `[0, W] × [0, H]` preserves a prefix Meir–Moser packing. -/
theorem HasMeirMoserPrefixPacking.mono_box {N : ℕ} {W W' H H' : ℝ}
    (hp : HasMeirMoserPrefixPacking N W H) (hW : W ≤ W') (hH : H ≤ H') :
    HasMeirMoserPrefixPacking N W' H' :=
  hasMeirMoserPrefixPacking_iff.mpr ((hasMeirMoserPrefixPacking_iff.mp hp).mono_box hW hH)

/-- Enlarging the container `[0, W] × [0, H]` preserves a full Meir–Moser packing. -/
theorem HasMeirMoserFullPacking.mono_box {W W' H H' : ℝ}
    (hp : HasMeirMoserFullPacking W H) (hW : W ≤ W') (hH : H ≤ H') :
    HasMeirMoserFullPacking W' H' :=
  hasMeirMoserFullPacking_iff.mpr ((hasMeirMoserFullPacking_iff.mp hp).mono_box hW hH)

/-- Any full Meir–Moser packing restricts to a packing of every finite prefix `P_1, ..., P_N`. -/
theorem HasMeirMoserFullPacking.to_prefix {W H : ℝ}
    (hp : HasMeirMoserFullPacking W H) (N : ℕ) :
    HasMeirMoserPrefixPacking N W H :=
  hasMeirMoserPrefixPacking_iff.mpr
    ((hasMeirMoserFullPacking_iff.mp hp).comp_injective Subtype.coe_injective)

/-- Canonical equivalence between `Fin N` and `{k : ℕ+ // (k : ℕ) ≤ N}` sending `k` to `k + 1`.
-/
def finEquivMeirMoserPrefix (N : ℕ) : Fin N ≃ {k : ℕ+ // (k : ℕ) ≤ N} where
  toFun k := ⟨⟨k.1 + 1, Nat.succ_pos k.1⟩, k.isLt⟩
  invFun i := ⟨(i.1 : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.1.pos zero_lt_one) i.2⟩
  left_inv k := Fin.ext (Nat.add_sub_cancel k.1 1)
  right_inv i := Subtype.ext (PNat.eq (Nat.sub_add_cancel i.1.pos))

theorem finEquivMeirMoserPrefix_def (N : ℕ) :
    finEquivMeirMoserPrefix N =
      { toFun := fun k ↦ ⟨⟨k.1 + 1, Nat.succ_pos k.1⟩, k.isLt⟩
        invFun := fun i ↦
          ⟨(i.1 : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.1.pos zero_lt_one) i.2⟩
        left_inv := fun k ↦ Fin.ext (Nat.add_sub_cancel k.1 1)
        right_inv := fun i ↦ Subtype.ext (PNat.eq (Nat.sub_add_cancel i.1.pos)) } := by
  rfl

@[simp, grind =]
theorem finEquivMeirMoserPrefix_apply (N : ℕ) (k : Fin N) :
    finEquivMeirMoserPrefix N k = ⟨⟨k.1 + 1, Nat.succ_pos k.1⟩, k.isLt⟩ := by
  rfl

@[simp, grind =]
theorem finEquivMeirMoserPrefix_symm_apply (N : ℕ) (i : {k : ℕ+ // (k : ℕ) ≤ N}) :
    (finEquivMeirMoserPrefix N).symm i =
      ⟨(i.1 : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.1.pos zero_lt_one) i.2⟩ := by
  rfl

/-- Equivalence between `HasMeirMoserPrefixPacking N W H` and a `Fin N`-indexed rotatable
packing of `P_1, ..., P_N` inside `[0, W] × [0, H]`. -/
theorem hasMeirMoserPrefixPacking_iff_fin {N : ℕ} {W H : ℝ} :
    HasMeirMoserPrefixPacking N W H ↔
      HasAxisParallelRotatableRectPacking
        (fun k : Fin N ↦ meirMoserWidth ⟨k.1 + 1, Nat.succ_pos k.1⟩)
        (fun k : Fin N ↦ meirMoserHeight ⟨k.1 + 1, Nat.succ_pos k.1⟩) W H := by
  let e : {i : {k : ℕ+ // (k : ℕ) ≤ N} //
        0 < meirMoserWidth i.1 ∧ 0 < meirMoserHeight i.1} ≃
      {k : Fin N //
        0 < meirMoserWidth ⟨k.1 + 1, Nat.succ_pos k.1⟩ ∧
        0 < meirMoserHeight ⟨k.1 + 1, Nat.succ_pos k.1⟩} :=
    { toFun := fun i ↦ ⟨(finEquivMeirMoserPrefix N).symm i.1,
        ⟨meirMoserWidth_pos _, meirMoserHeight_pos _⟩⟩
      invFun := fun k ↦ ⟨finEquivMeirMoserPrefix N k.1,
        ⟨meirMoserWidth_pos _, meirMoserHeight_pos _⟩⟩
      left_inv := fun i ↦ Subtype.ext ((finEquivMeirMoserPrefix N).apply_symm_apply i.1)
      right_inv := fun k ↦ Subtype.ext ((finEquivMeirMoserPrefix N).symm_apply_apply k.1) }
  have hew : ∀ i,
      meirMoserWidth ⟨(e i).1.1 + 1, Nat.succ_pos (e i).1.1⟩ = meirMoserWidth i.1.1 := by
    intro i
    have hval : (⟨(e i).1.1 + 1, Nat.succ_pos (e i).1.1⟩ : ℕ+) = i.1.1 := by
      have h := (finEquivMeirMoserPrefix N).apply_symm_apply i.1
      change (finEquivMeirMoserPrefix N (e i).1).1 = i.1.1
      exact congrArg Subtype.val h
    rw [hval]
  have heh : ∀ i,
      meirMoserHeight ⟨(e i).1.1 + 1, Nat.succ_pos (e i).1.1⟩ = meirMoserHeight i.1.1 := by
    intro i
    have hval : (⟨(e i).1.1 + 1, Nat.succ_pos (e i).1.1⟩ : ℕ+) = i.1.1 := by
      have h := (finEquivMeirMoserPrefix N).apply_symm_apply i.1
      change (finEquivMeirMoserPrefix N (e i).1).1 = i.1.1
      exact congrArg Subtype.val h
    rw [hval]
  rw [hasMeirMoserPrefixPacking_iff]
  exact hasAxisParallelRotatableRectPacking_iff_of_pos_support_equiv e hew heh

end PackingPredicates

/-! ### Empty-box packing predicate -/

section EmptyBoxPacking

/-- Predicate asserting that the first `N` Meir–Moser rectangles `P_1, ..., P_N` pack rotatably
into the unit square `[0, 1]^2` leaving an interior-disjoint axis-parallel empty box
`[xE, xE + wE] × [yE, yE + hE] ⊆ [0, 1]^2` of strictly positive dimensions `wE × hE`. -/
def HasMeirMoserPackingWithEmptyBox (N : ℕ) (wE hE : ℝ) : Prop :=
  0 < wE ∧ 0 < hE ∧
    ∃ (x y : {k : ℕ+ // (k : ℕ) ≤ N} → ℝ) (rot : {k : ℕ+ // (k : ℕ) ≤ N} → Bool)
      (xE yE : ℝ),
      IsAxisParallelRotatableRectPacking (fun i ↦ meirMoserWidth i.1)
          (fun i ↦ meirMoserHeight i.1) 1 1 x y rot ∧
        0 ≤ xE ∧ xE + wE ≤ 1 ∧ 0 ≤ yE ∧ yE + hE ≤ 1 ∧
        ∀ i, Disjoint
          (Set.Ioo (x i) (x i + if rot i then meirMoserHeight i.1 else meirMoserWidth i.1) ×ˢ
            Set.Ioo (y i) (y i + if rot i then meirMoserWidth i.1 else meirMoserHeight i.1))
          (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE))

theorem hasMeirMoserPackingWithEmptyBox_def (N : ℕ) (wE hE : ℝ) :
    HasMeirMoserPackingWithEmptyBox N wE hE =
      (0 < wE ∧ 0 < hE ∧
        ∃ (x y : {k : ℕ+ // (k : ℕ) ≤ N} → ℝ) (rot : {k : ℕ+ // (k : ℕ) ≤ N} → Bool)
          (xE yE : ℝ),
          IsAxisParallelRotatableRectPacking (fun i ↦ meirMoserWidth i.1)
              (fun i ↦ meirMoserHeight i.1) 1 1 x y rot ∧
            0 ≤ xE ∧ xE + wE ≤ 1 ∧ 0 ≤ yE ∧ yE + hE ≤ 1 ∧
            ∀ i, Disjoint
              (Set.Ioo (x i) (x i + if rot i then meirMoserHeight i.1 else meirMoserWidth i.1) ×ˢ
                Set.Ioo (y i) (y i + if rot i then meirMoserWidth i.1 else meirMoserHeight i.1))
              (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE))) := by
  rfl

@[simp, grind =]
theorem hasMeirMoserPackingWithEmptyBox_iff {N : ℕ} {wE hE : ℝ} :
    HasMeirMoserPackingWithEmptyBox N wE hE ↔
      0 < wE ∧ 0 < hE ∧
        ∃ (x y : {k : ℕ+ // (k : ℕ) ≤ N} → ℝ) (rot : {k : ℕ+ // (k : ℕ) ≤ N} → Bool)
          (xE yE : ℝ),
          IsAxisParallelRotatableRectPacking (fun i ↦ meirMoserWidth i.1)
              (fun i ↦ meirMoserHeight i.1) 1 1 x y rot ∧
            0 ≤ xE ∧ xE + wE ≤ 1 ∧ 0 ≤ yE ∧ yE + hE ≤ 1 ∧
            ∀ i, Disjoint
              (Set.Ioo (x i) (x i + if rot i then meirMoserHeight i.1 else meirMoserWidth i.1) ×ˢ
                Set.Ioo (y i) (y i + if rot i then meirMoserWidth i.1 else meirMoserHeight i.1))
              (Set.Ioo xE (xE + wE) ×ˢ Set.Ioo yE (yE + hE)) :=
  Iff.rfl

/-- The empty-box width in a feasible `HasMeirMoserPackingWithEmptyBox` is strictly positive. -/
theorem HasMeirMoserPackingWithEmptyBox.pos_width {N : ℕ} {wE hE : ℝ}
    (hp : HasMeirMoserPackingWithEmptyBox N wE hE) : 0 < wE :=
  (hasMeirMoserPackingWithEmptyBox_iff.mp hp).1

/-- The empty-box height in a feasible `HasMeirMoserPackingWithEmptyBox` is strictly positive. -/
theorem HasMeirMoserPackingWithEmptyBox.pos_height {N : ℕ} {wE hE : ℝ}
    (hp : HasMeirMoserPackingWithEmptyBox N wE hE) : 0 < hE :=
  (hasMeirMoserPackingWithEmptyBox_iff.mp hp).2.1

/-- Forgetting the empty box yields a prefix Meir–Moser packing in `[0, 1]^2`. -/
theorem HasMeirMoserPackingWithEmptyBox.to_prefix {N : ℕ} {wE hE : ℝ}
    (hp : HasMeirMoserPackingWithEmptyBox N wE hE) :
    HasMeirMoserPrefixPacking N 1 1 := by
  obtain ⟨_, _, x, y, rot, _, _, hpack, _⟩ := hasMeirMoserPackingWithEmptyBox_iff.mp hp
  exact hasMeirMoserPrefixPacking_iff.mpr ⟨x, y, rot, hpack⟩

/-- Shrinking the empty box while keeping strictly positive dimensions preserves
`HasMeirMoserPackingWithEmptyBox`. -/
theorem HasMeirMoserPackingWithEmptyBox.mono_emptyBox {N : ℕ} {wE wE' hE hE' : ℝ}
    (hp : HasMeirMoserPackingWithEmptyBox N wE hE)
    (hw' : 0 < wE') (hw : wE' ≤ wE) (hh' : 0 < hE') (hh : hE' ≤ hE) :
    HasMeirMoserPackingWithEmptyBox N wE' hE' := by
  obtain ⟨_, _, x, y, rot, xE, yE, hpack, hx0, hx1, hy0, hy1, hdisj⟩ :=
    hasMeirMoserPackingWithEmptyBox_iff.mp hp
  refine hasMeirMoserPackingWithEmptyBox_iff.mpr
    ⟨hw', hh', x, y, rot, xE, yE, hpack, hx0, by linarith, hy0, by linarith, fun i ↦ ?_⟩
  refine (hdisj i).mono_right ?_
  exact Set.prod_mono (Set.Ioo_subset_Ioo_right (by linarith))
    (Set.Ioo_subset_Ioo_right (by linarith))

/-- Restricting to a shorter prefix `M ≤ N` preserves a packing with empty box. -/
theorem HasMeirMoserPackingWithEmptyBox.mono {M N : ℕ} {wE hE : ℝ}
    (hp : HasMeirMoserPackingWithEmptyBox N wE hE) (hMN : M ≤ N) :
    HasMeirMoserPackingWithEmptyBox M wE hE := by
  obtain ⟨hw, hh, x, y, rot, xE, yE, hpack, hx0, hx1, hy0, hy1, hdisj⟩ :=
    hasMeirMoserPackingWithEmptyBox_iff.mp hp
  let f : {k : ℕ+ // (k : ℕ) ≤ M} → {k : ℕ+ // (k : ℕ) ≤ N} := fun i ↦ ⟨i.1, i.2.trans hMN⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {k : ℕ+ // (k : ℕ) ≤ N} ↦ x.1) h)
  refine hasMeirMoserPackingWithEmptyBox_iff.mpr
    ⟨hw, hh, x ∘ f, y ∘ f, rot ∘ f, xE, yE, hpack.comp_injective hf, hx0, hx1, hy0, hy1, ?_⟩
  intro i
  exact hdisj (f i)

/-- For strictly positive `wE` and `hE`, packing `P_1, ..., P_N` in `[0, 1]^2` with an empty box
`wE × hE` is equivalent to packing the disjoint union `{k : ℕ+ // (k : ℕ) ≤ N} ⊕ Unit` into
`[0, 1]^2` with the `Unit` rectangle having dimensions `(wE, hE)`. -/
theorem hasMeirMoserPackingWithEmptyBox_iff_sum {N : ℕ} {wE hE : ℝ}
    (hw : 0 < wE) (hh : 0 < hE) :
    HasMeirMoserPackingWithEmptyBox N wE hE ↔
      HasAxisParallelRotatableRectPacking
        (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1) (fun _ : Unit ↦ wE))
        (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserHeight i.1) (fun _ : Unit ↦ hE))
        1 1 := by
  let W_sum : {k : ℕ+ // (k : ℕ) ≤ N} ⊕ Unit → ℝ :=
    Sum.elim (fun i ↦ meirMoserWidth i.1) (fun _ ↦ wE)
  let H_sum : {k : ℕ+ // (k : ℕ) ≤ N} ⊕ Unit → ℝ :=
    Sum.elim (fun i ↦ meirMoserHeight i.1) (fun _ ↦ hE)
  constructor
  · intro hp
    obtain ⟨_, _, x, y, rot, xE, yE, hpack, hx0, hx1, hy0, hy1, hdisj⟩ :=
      hasMeirMoserPackingWithEmptyBox_iff.mp hp
    obtain ⟨hcont, hpair⟩ :=
      (isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo zero_le_one zero_le_one).mp hpack
    refine hasAxisParallelRotatableRectPacking_iff.mpr
      ⟨Sum.elim x (fun _ ↦ xE), Sum.elim y (fun _ ↦ yE), Sum.elim rot (fun _ ↦ false), ?_⟩
    refine (isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo zero_le_one zero_le_one).mpr
      ⟨?_, ?_⟩
    · intro a _
      cases a with
      | inl i =>
        exact hcont i ⟨meirMoserWidth_pos i.1, meirMoserHeight_pos i.1⟩
      | inr u =>
        simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
        intro p hp'
        exact ⟨⟨hx0.trans hp'.1.1, hp'.1.2.trans hx1⟩, ⟨hy0.trans hp'.2.1, hp'.2.2.trans hy1⟩⟩
    · intro a b hab _ _
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
          exact hpair i j hij ⟨meirMoserWidth_pos i.1, meirMoserHeight_pos i.1⟩
            ⟨meirMoserWidth_pos j.1, meirMoserHeight_pos j.1⟩
        | inr u =>
          exact hdisj i
      | inr u =>
        cases b with
        | inl j =>
          exact (hdisj j).symm
        | inr v =>
          exact (hab (congrArg Sum.inr (Subsingleton.elim u v))).elim
  · intro hs
    obtain ⟨x', y', rot', hxy'⟩ := hasAxisParallelRotatableRectPacking_iff.mp hs
    obtain ⟨x0, y0, rot0, hxy0, hrot0⟩ :
        ∃ x0 y0 rot0, IsAxisParallelRotatableRectPacking W_sum H_sum 1 1 x0 y0 rot0 ∧
          rot0 (Sum.inr ()) = false := by
      cases hrot : rot' (Sum.inr ())
      · exact ⟨x', y', rot', hxy', hrot⟩
      · exact ⟨y', x', fun s ↦ !rot' s, hxy'.swap_axes, by simp only [hrot, Bool.not_true]⟩
    obtain ⟨hcont, hdisj⟩ :=
      (isAxisParallelRotatableRectPacking_iff_Icc_disjoint_Ioo zero_le_one zero_le_one).mp hxy0
    have hsub : Set.Icc (x0 (Sum.inr ())) (x0 (Sum.inr ()) + wE) ×ˢ
        Set.Icc (y0 (Sum.inr ())) (y0 (Sum.inr ()) + hE) ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      have hc := hcont (Sum.inr ()) ⟨hw, hh⟩
      dsimp only [W_sum, H_sum] at hc
      simpa only [Sum.elim_inr, hrot0, Bool.false_eq_true, ↓reduceIte] using hc
    have hp0 := hsub (show (x0 (Sum.inr ()), y0 (Sum.inr ())) ∈ _ from
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
    have hp1 := hsub (show (x0 (Sum.inr ()) + wE, y0 (Sum.inr ()) + hE) ∈ _ from
      ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
    refine hasMeirMoserPackingWithEmptyBox_iff.mpr
      ⟨hw, hh, x0 ∘ Sum.inl, y0 ∘ Sum.inl, rot0 ∘ Sum.inl, x0 (Sum.inr ()), y0 (Sum.inr ()),
        hxy0.comp_injective Sum.inl_injective, hp0.1.1, hp1.1.2, hp0.2.1, hp1.2.2, fun i ↦ ?_⟩
    have hdisj_i := hdisj (Sum.inl i) (Sum.inr ()) Sum.inl_ne_inr
      ⟨meirMoserWidth_pos i.1, meirMoserHeight_pos i.1⟩ ⟨hw, hh⟩
    dsimp only [W_sum, H_sum] at hdisj_i
    simpa only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hrot0,
      Bool.false_eq_true, ↓reduceIte] using hdisj_i

/-- Extracting the sum-indexed `[0, 1]^2` rotatable packing from
`HasMeirMoserPackingWithEmptyBox`. -/
theorem HasMeirMoserPackingWithEmptyBox.to_sum {N : ℕ} {wE hE : ℝ}
    (hp : HasMeirMoserPackingWithEmptyBox N wE hE) :
    HasAxisParallelRotatableRectPacking
      (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1) (fun _ : Unit ↦ wE))
      (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserHeight i.1) (fun _ : Unit ↦ hE))
      1 1 :=
  (hasMeirMoserPackingWithEmptyBox_iff_sum hp.pos_width hp.pos_height).mp hp

end EmptyBoxPacking

/-! ### Subsection 2.1 and 2.3 numerical constants -/

section NumericalConstants

/-- Number of Meir–Moser rectangles packed into `[0, 1]^2` by the Julia computer search (`10^11`).
-/
def juliaPackedCount : ℕ := 10 ^ 11

theorem juliaPackedCount_def : juliaPackedCount = 10 ^ 11 := by rfl

/-- Width `1.8888838763176668 · 10^-6` of the largest remaining empty box `E` after packing the
first `10^11` rectangles. -/
noncomputable def emptyBoxWidth : ℝ := 18888838763176668 / 10 ^ 22

theorem emptyBoxWidth_def : emptyBoxWidth = 18888838763176668 / 10 ^ 22 := by rfl

/-- Height `1.8888938763438099 · 10^-6` of the largest remaining empty box `E` after packing the
first `10^11` rectangles. -/
noncomputable def emptyBoxHeight : ℝ := 18888938763438099 / 10 ^ 22

theorem emptyBoxHeight_def : emptyBoxHeight = 18888938763438099 / 10 ^ 22 := by rfl

/-- Side count `188888` of the square grid of sub-boxes packed inside `E`. -/
def gridSideCount : ℕ := 188888

theorem gridSideCount_def : gridSideCount = 188888 := by rfl

/-- Total count `1.35 · 10^11 = 135 * 10^9` of Meir–Moser rectangles packed into `[0, 1]^2`. -/
def totalPackedTarget : ℕ := 135 * 10 ^ 9

theorem totalPackedTarget_def : totalPackedTarget = 135 * 10 ^ 9 := by rfl

/-- Container square side length `1 + 1 / (1.35 · 10^11 + 1)` in the final packing corollary. -/
noncomputable def corollarySide : ℝ := 1 + 1 / ((totalPackedTarget : ℝ) + 1)

theorem corollarySide_def : corollarySide = 1 + 1 / ((totalPackedTarget : ℝ) + 1) := by rfl

/-- Upper bound `1.49 · 10^-11 = 149 / 10^13` on the excess area `ϵ` in the final packing
corollary. -/
noncomputable def corollaryEpsilonBound : ℝ := 149 / 10 ^ 13

theorem corollaryEpsilonBound_def : corollaryEpsilonBound = 149 / 10 ^ 13 := by rfl

/-- Positivity of `emptyBoxWidth`. -/
theorem emptyBoxWidth_pos : 0 < emptyBoxWidth := by
  rw [emptyBoxWidth_def]
  positivity

/-- Positivity of `emptyBoxHeight`. -/
theorem emptyBoxHeight_pos : 0 < emptyBoxHeight := by
  rw [emptyBoxHeight_def]
  positivity

/-- Positivity of `corollarySide`. -/
theorem corollarySide_pos : 0 < corollarySide := by
  rw [corollarySide_def]
  positivity

/-- Positivity of `corollaryEpsilonBound`. -/
theorem corollaryEpsilonBound_pos : 0 < corollaryEpsilonBound := by
  rw [corollaryEpsilonBound_def]
  positivity

end NumericalConstants

/-! ### Non-vacuity instantiations in `[0, 1]^2` -/

section Witnesses

/-- Concrete non-vacuity witness: the empty prefix `N = 0` packs trivially in `[0, 1]^2`. -/
theorem hasMeirMoserPrefixPacking_zero : HasMeirMoserPrefixPacking 0 1 1 := by
  rw [hasMeirMoserPrefixPacking_iff, hasAxisParallelRotatableRectPacking_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ false, ?_⟩
  rw [isAxisParallelRotatableRectPacking_iff, isAxisParallelRectPacking_iff]
  refine ⟨zero_le_one, zero_le_one, fun i _ ↦ ?_, fun i _ _ _ _ ↦ ?_⟩
  · exact absurd i.2 (Nat.not_le_of_gt i.1.pos)
  · exact absurd i.2 (Nat.not_le_of_gt i.1.pos)

/-- Concrete non-vacuity witness: placing `P_1` (`1 × 1 / 2`) at `(0, 0)` inside `[0, 1]^2`
leaves the interior-disjoint empty box `[0, 1] × [1 / 2, 1]` of dimensions `1 × (1 / 2)`. -/
theorem hasMeirMoserPackingWithEmptyBox_one : HasMeirMoserPackingWithEmptyBox 1 1 (1 / 2) := by
  rw [hasMeirMoserPackingWithEmptyBox_iff]
  refine ⟨zero_lt_one, by norm_num, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ false, 0, 1 / 2, ?_,
    le_rfl, by norm_num, by norm_num, by norm_num, fun i ↦ ?_⟩
  · rw [isAxisParallelRotatableRectPacking_iff, isAxisParallelRectPacking_iff]
    refine ⟨zero_le_one, zero_le_one, fun i _ ↦ ?_, fun i j hij _ _ ↦ ?_⟩
    · have hi1 : i.1 = 1 :=
        PNat.eq (by have hpos := i.1.pos; have hle := i.2; rw [PNat.one_coe]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hi1]
      rw [meirMoserWidth_def, meirMoserHeight_def]
      norm_num
    · have hi1 : i.1 = 1 :=
        PNat.eq (by have hpos := i.1.pos; have hle := i.2; rw [PNat.one_coe]; omega)
      have hj1 : j.1 = 1 :=
        PNat.eq (by have hpos := j.1.pos; have hle := j.2; rw [PNat.one_coe]; omega)
      exact (hij (Subtype.ext (hi1.trans hj1.symm))).elim
  · have hi1 : i.1 = 1 :=
      PNat.eq (by have hpos := i.1.pos; have hle := i.2; rw [PNat.one_coe]; omega)
    simp only [Bool.false_eq_true, ↓reduceIte, hi1]
    rw [meirMoserWidth_def, meirMoserHeight_def]
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨_, ⟨_, hv1⟩⟩ ⟨_, ⟨hv2, _⟩⟩
    norm_num at hv1 hv2
    linarith

/-- Concrete non-vacuity witness: the first Meir–Moser rectangle `P_1` (`1 × 1 / 2`) packs inside
`[0, 1]^2`. -/
theorem hasMeirMoserPrefixPacking_one : HasMeirMoserPrefixPacking 1 1 1 :=
  hasMeirMoserPackingWithEmptyBox_one.to_prefix

end Witnesses

end Papers.arxiv_2211_10356
