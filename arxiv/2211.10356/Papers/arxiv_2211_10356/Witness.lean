module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingliang Zhu and Antal Joós, "Packing 1.35·10^{11} rectangles into a unit square",
arXiv:2211.10356 (v1), https://arxiv.org/abs/2211.10356. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2211_10356.Defs

/-!
# Explicit 999-Rectangle Packing Witness in `[0, 1]^2`

Unconditional Lean 4 witness verifying that the first 999 Meir–Moser rectangles `P_1, ..., P_999`
of dimensions `(1 / i) × (1 / (i + 1))` pack rotatably inside the unit square `[0, 1]^2` while
leaving an interior-disjoint axis-parallel empty box of dimensions `(5 / 252) × (5 / 252)`.

## Main declarations

- `hasMeirMoserPackingWithEmptyBox_999`: explicit `[0, 1]^2` rotatable packing of
  `P_1, ..., P_999` with an empty `(5 / 252) × (5 / 252)` box.
- `hasMeirMoserPrefixPacking_999`: unconditional witness that `P_1, ..., P_999` pack inside
  `[0, 1]^2`, discharging the `1000 ≤ n` and `HasMeirMoserPrefixPacking (n - 1) 1 1`
  non-vacuity hypotheses of the Section 2.3 area-estimate theorem.

## Source correspondence

Corresponds to `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`):
- Section 2 (Figure 1, 1000-rectangle packing illustration) and Subsection 2.3
  (`n ≥ 1000` prefix packing assumption in the area-estimate theorem):
  `hasMeirMoserPackingWithEmptyBox_999`, `hasMeirMoserPrefixPacking_999`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_10356

open PaperLib.EuclideanGeometry

/-! ### Integer-scaled packing tree and bitmask checker -/

section TreeEncoding

private def scaleD : ℕ := 252000000000

private lemma scaleD_pos : 0 < scaleD := by dsimp [scaleD]; norm_num

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma le_mul_ceilDiv (a b : ℕ) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  dsimp [ceilDiv]
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hb)
  omega

private lemma inv_nat_le_ceilDiv (k : ℕ) (hk : 0 < k) :
    (1 : ℝ) / (k : ℝ) ≤ (ceilDiv scaleD k : ℝ) / (scaleD : ℝ) := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD_real : (0 : ℝ) < (scaleD : ℝ) := Nat.cast_pos.mpr scaleD_pos
  rw [div_le_div_iff₀ hk_real hD_real, one_mul]
  have hnat : scaleD ≤ k * ceilDiv scaleD k := le_mul_ceilDiv scaleD k hk
  have hcast : (scaleD : ℝ) ≤ (k : ℝ) * (ceilDiv scaleD k : ℝ) := by exact_mod_cast hnat
  linarith

private def rectDims (i : ℕ) (rot : Bool) : ℕ × ℕ :=
  let a := ceilDiv scaleD i
  let b := ceilDiv scaleD (i + 1)
  if rot then (b, a) else (a, b)

private inductive PackTree : Type
  | empty : PackTree
  | node (i : ℕ) (rot splitRight : Bool) (c1 c2 : PackTree) : PackTree

private def checkTree (t : PackTree) (w h : ℕ) : Bool :=
  match t with
  | .empty => true
  | .node i rot splitRight c1 c2 =>
    let d := rectDims i rot
    0 < i && d.1 ≤ w && d.2 ≤ h &&
      if splitRight then
        checkTree c1 (w - d.1) d.2 && checkTree c2 w (h - d.2)
      else
        checkTree c1 d.1 (h - d.2) && checkTree c2 (w - d.1) h

private structure Mask5 where
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ

private def maskEmpty : Mask5 := ⟨0, 0, 0, 0, 0⟩

private def maskBit (i : ℕ) : Mask5 :=
  if i < 1000 then
    let b := 1 <<< (i % 200)
    match i / 200 with
    | 0 => ⟨b, 0, 0, 0, 0⟩
    | 1 => ⟨0, b, 0, 0, 0⟩
    | 2 => ⟨0, 0, b, 0, 0⟩
    | 3 => ⟨0, 0, 0, b, 0⟩
    | _ => ⟨0, 0, 0, 0, b⟩
  else maskEmpty

private def maskOr (a b : Mask5) : Mask5 :=
  ⟨a.m0 ||| b.m0, a.m1 ||| b.m1, a.m2 ||| b.m2, a.m3 ||| b.m3, a.m4 ||| b.m4⟩

private def treeMask : PackTree → Mask5
  | .empty => maskEmpty
  | .node i _ _ c1 c2 => maskOr (maskBit i) (maskOr (treeMask c1) (treeMask c2))

private def checkMask (t : PackTree) : Bool :=
  let m := treeMask t
  let full := (1 <<< 200) - 1
  m.m0 == (1 <<< 200) - 2 && m.m1 == full && m.m2 == full && m.m3 == full && m.m4 == full

private def maskGet (m : Mask5) : ℕ → ℕ
  | 0 => m.m0
  | 1 => m.m1
  | 2 => m.m2
  | 3 => m.m3
  | 4 => m.m4
  | _ => 0

private def maskTest (m : Mask5) (k : ℕ) : Bool :=
  if k < 1000 then (maskGet m (k / 200)).testBit (k % 200) else false

private lemma maskGet_maskOr (a b : Mask5) (q : ℕ) :
    maskGet (maskOr a b) q = maskGet a q ||| maskGet b q := by
  rcases q with _ | _ | _ | _ | _ | q <;> simp [maskGet, maskOr]

private lemma maskTest_maskEmpty (k : ℕ) : maskTest maskEmpty k = false := by
  dsimp [maskTest, maskEmpty]
  split_ifs with hk
  · rcases k / 200 with _ | _ | _ | _ | _ | q <;> exact Nat.zero_testBit _
  · rfl

private lemma maskTest_maskOr (a b : Mask5) (k : ℕ) :
    maskTest (maskOr a b) k = (maskTest a k || maskTest b k) := by
  by_cases hk : k < 1000 <;> simp [maskTest, hk, maskGet_maskOr, Nat.testBit_or]

private lemma testBit_one_shiftLeft (i j : ℕ) : (1 <<< i).testBit j = true → i = j := by
  rw [Nat.testBit_shiftLeft]
  intro h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have hj : i ≤ j := of_decide_eq_true h1
  have hsub : j - i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h2
  omega

private lemma maskGet_maskBit {i q : ℕ} (hi : i < 1000) :
    maskGet (maskBit i) q = if i / 200 = q then 1 <<< (i % 200) else 0 := by
  rcases hqi : i / 200 with _ | _ | _ | _ | _ | qi <;>
    rcases q with _ | _ | _ | _ | _ | q <;>
    simp [maskBit, hi, hqi, maskGet]
  all_goals omega

private lemma maskTest_maskBit {i k : ℕ} (h : maskTest (maskBit i) k = true) : i = k := by
  by_cases hi : i < 1000
  · by_cases hk : k < 1000
    · dsimp [maskTest] at h
      simp only [hk, ↓reduceIte, maskGet_maskBit hi] at h
      split_ifs at h with hq
      · have hmod := testBit_one_shiftLeft (i % 200) (k % 200) h
        omega
      · rw [Nat.zero_testBit] at h
        exact absurd h Bool.false_ne_true
    · dsimp [maskTest] at h
      simp only [hk, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
  · have hmt : maskBit i = maskEmpty := by simp [maskBit, hi]
    rw [hmt, maskTest_maskEmpty] at h
    exact absurd h Bool.false_ne_true

private lemma maskTest_of_checkMask {t : PackTree} (hchk : checkMask t = true)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 999) :
    maskTest (treeMask t) k = true := by
  unfold checkMask at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩
  have hpow : (1 <<< 200 : ℕ) = 2 ^ 200 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hm0 hm1 hm2 hm3 hm4
  have hk1000 : k < 1000 := by omega
  have hk200 : k % 200 < 200 := Nat.mod_lt _ (by omega)
  dsimp [maskTest]
  simp only [hk1000, ↓reduceIte]
  rcases hq_eq : k / 200 with _ | _ | _ | _ | _ | q
  · simp only [maskGet, hm0]
    have htb := Nat.testBit_two_pow_sub_succ (Nat.one_lt_two_pow (n := 200) (by omega)) (k % 200)
    have h1tb : (1 : ℕ).testBit (k % 200) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hc
      omega
    simpa [Nat.reduceAdd, hk200, h1tb] using htb
  · simp only [maskGet, hm1, Nat.testBit_two_pow_sub_one, hk200, decide_true]
  · simp only [maskGet, hm2, Nat.testBit_two_pow_sub_one, hk200, decide_true]
  · simp only [maskGet, hm3, Nat.testBit_two_pow_sub_one, hk200, decide_true]
  · simp only [maskGet, hm4, Nat.testBit_two_pow_sub_one, hk200, decide_true]
  · omega

end TreeEncoding

/-! ### Extraction functions and structural induction invariants -/

section TreeExtraction

private def InBox (rx ry rw rh bx by_ bw bh : ℕ) : Prop :=
  bx ≤ rx ∧ rx + rw ≤ bx + bw ∧ by_ ≤ ry ∧ ry + rh ≤ by_ + bh

private def SepRect (x1 y1 w1 h1 x2 y2 w2 h2 : ℕ) : Prop :=
  x1 + w1 ≤ x2 ∨ x2 + w2 ≤ x1 ∨ y1 + h1 ≤ y2 ∨ y2 + h2 ≤ y1

private lemma SepRect.symm {x1 y1 w1 h1 x2 y2 w2 h2 : ℕ}
    (h : SepRect x1 y1 w1 h1 x2 y2 w2 h2) : SepRect x2 y2 w2 h2 x1 y1 w1 h1 := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

private lemma SepRect.mono {rx1 ry1 rw1 rh1 rx2 ry2 rw2 rh2 bx1 by1 bw1 bh1 bx2 by2 bw2 bh2 : ℕ}
    (hsep : SepRect bx1 by1 bw1 bh1 bx2 by2 bw2 bh2)
    (h1 : InBox rx1 ry1 rw1 rh1 bx1 by1 bw1 bh1)
    (h2 : InBox rx2 ry2 rw2 rh2 bx2 by2 bw2 bh2) :
    SepRect rx1 ry1 rw1 rh1 rx2 ry2 rw2 rh2 := by
  rcases h1 with ⟨_, _, _, _⟩; rcases h2 with ⟨_, _, _, _⟩
  rcases hsep with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private lemma InBox.trans {rx ry rw rh bx1 by1 bw1 bh1 bx2 by2 bw2 bh2 : ℕ}
    (h1 : InBox rx ry rw rh bx1 by1 bw1 bh1)
    (h2 : InBox bx1 by1 bw1 bh1 bx2 by2 bw2 bh2) :
    InBox rx ry rw rh bx2 by2 bw2 bh2 := by
  rcases h1 with ⟨_, _, _, _⟩; rcases h2 with ⟨_, _, _, _⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

private def childBox1 (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if splitRight then (x + d.1, y, w - d.1, d.2) else (x, y + d.2, d.1, h - d.2)

private def childBox2 (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if splitRight then (x, y + d.2, w, h - d.2) else (x + d.1, y, w - d.1, h)

private lemma childBox1_inBox {d : ℕ × ℕ} {splitRight : Bool} {x y w h : ℕ}
    (hw : d.1 ≤ w) (hh : d.2 ≤ h) :
    let b := childBox1 d splitRight x y w h
    InBox b.1 b.2.1 b.2.2.1 b.2.2.2 x y w h := by
  cases splitRight <;> simp [childBox1, InBox] <;> omega

private lemma childBox2_inBox {d : ℕ × ℕ} {splitRight : Bool} {x y w h : ℕ}
    (hw : d.1 ≤ w) (hh : d.2 ≤ h) :
    let b := childBox2 d splitRight x y w h
    InBox b.1 b.2.1 b.2.2.1 b.2.2.2 x y w h := by
  cases splitRight <;> simp [childBox2, InBox] <;> omega

private lemma rect_sep_childBox1 (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) :
    let b := childBox1 d splitRight x y w h
    SepRect x y d.1 d.2 b.1 b.2.1 b.2.2.1 b.2.2.2 := by
  cases splitRight <;> simp [childBox1, SepRect]

private lemma rect_sep_childBox2 (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) :
    let b := childBox2 d splitRight x y w h
    SepRect x y d.1 d.2 b.1 b.2.1 b.2.2.1 b.2.2.2 := by
  cases splitRight <;> simp [childBox2, SepRect]

private lemma childBox1_sep_childBox2 (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) :
    let b1 := childBox1 d splitRight x y w h
    let b2 := childBox2 d splitRight x y w h
    SepRect b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 b2.1 b2.2.1 b2.2.2.1 b2.2.2.2 := by
  cases splitRight <;> simp [childBox1, childBox2, SepRect]

private def findInTree (k : ℕ) (t : PackTree) (x y w h : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ × Bool) :=
  match t with
  | .empty => none
  | .node i rot splitRight c1 c2 =>
    let d := rectDims i rot
    if i == k then
      some (x, y, d.1, d.2, rot)
    else
      let b1 := childBox1 d splitRight x y w h
      match findInTree k c1 b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 with
      | some res => some res
      | none =>
        let b2 := childBox2 d splitRight x y w h
        findInTree k c2 b2.1 b2.2.1 b2.2.2.1 b2.2.2.2

private def findBigEmpty (minW minH : ℕ) (t : PackTree) (x y w h : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  match t with
  | .empty => if minW ≤ w && minH ≤ h then some (x, y, w, h) else none
  | .node i rot splitRight c1 c2 =>
    let d := rectDims i rot
    let b1 := childBox1 d splitRight x y w h
    match findBigEmpty minW minH c1 b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 with
    | some res => some res
    | none =>
      let b2 := childBox2 d splitRight x y w h
      findBigEmpty minW minH c2 b2.1 b2.2.1 b2.2.2.1 b2.2.2.2

private lemma checkTree_node_iff {i : ℕ} {rot splitRight : Bool} {c1 c2 : PackTree} {w h : ℕ} :
    checkTree (.node i rot splitRight c1 c2) w h = true ↔
      0 < i ∧ (rectDims i rot).1 ≤ w ∧ (rectDims i rot).2 ≤ h ∧
        checkTree c1 (childBox1 (rectDims i rot) splitRight 0 0 w h).2.2.1
          (childBox1 (rectDims i rot) splitRight 0 0 w h).2.2.2 = true ∧
        checkTree c2 (childBox2 (rectDims i rot) splitRight 0 0 w h).2.2.1
          (childBox2 (rectDims i rot) splitRight 0 0 w h).2.2.2 = true := by
  cases splitRight <;> simp [checkTree, childBox1, childBox2, Bool.and_eq_true, and_assoc]

private lemma childBox1_dims_indep (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) :
    (childBox1 d splitRight x y w h).2.2 = (childBox1 d splitRight 0 0 w h).2.2 := by
  cases splitRight <;> rfl

private lemma childBox2_dims_indep (d : ℕ × ℕ) (splitRight : Bool) (x y w h : ℕ) :
    (childBox2 d splitRight x y w h).2.2 = (childBox2 d splitRight 0 0 w h).2.2 := by
  cases splitRight <;> rfl

private lemma findInTree_node_ne {k i : ℕ} {rot splitRight : Bool} {c1 c2 : PackTree}
    {x y w h : ℕ} {res : ℕ × ℕ × ℕ × ℕ × Bool} (hne : i ≠ k)
    (hfind : findInTree k (.node i rot splitRight c1 c2) x y w h = some res) :
    let b1 := childBox1 (rectDims i rot) splitRight x y w h
    let b2 := childBox2 (rectDims i rot) splitRight x y w h
    findInTree k c1 b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 = some res ∨
      findInTree k c2 b2.1 b2.2.1 b2.2.2.1 b2.2.2.2 = some res := by
  dsimp [findInTree] at hfind
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hfind
  cases hr1 : findInTree k c1 _ _ _ _ with
  | some r =>
    rw [hr1] at hfind; dsimp only at hfind
    rcases Option.some.inj hfind with rfl; exact Or.inl hr1
  | none =>
    rw [hr1] at hfind; exact Or.inr hfind

private lemma findBigEmpty_node {minW minH i : ℕ} {rot splitRight : Bool} {c1 c2 : PackTree}
    {x y w h : ℕ} {res : ℕ × ℕ × ℕ × ℕ}
    (hfind : findBigEmpty minW minH (.node i rot splitRight c1 c2) x y w h = some res) :
    let b1 := childBox1 (rectDims i rot) splitRight x y w h
    let b2 := childBox2 (rectDims i rot) splitRight x y w h
    findBigEmpty minW minH c1 b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 = some res ∨
      findBigEmpty minW minH c2 b2.1 b2.2.1 b2.2.2.1 b2.2.2.2 = some res := by
  dsimp [findBigEmpty] at hfind
  cases he1 : findBigEmpty minW minH c1 _ _ _ _ with
  | some r =>
    rw [he1] at hfind; dsimp only at hfind
    rcases Option.some.inj hfind with rfl; exact Or.inl he1
  | none =>
    rw [he1] at hfind; exact Or.inr hfind

private lemma findInTree_isSome_of_maskTest {k : ℕ} {t : PackTree} {x y w h : ℕ}
    (ht : maskTest (treeMask t) k = true) :
    (findInTree k t x y w h).isSome = true := by
  induction t generalizing x y w h with
  | empty =>
    dsimp [treeMask] at ht
    rw [maskTest_maskEmpty] at ht
    exact absurd ht Bool.false_ne_true
  | node i rot splitRight c1 c2 ih1 ih2 =>
    dsimp [findInTree]
    by_cases hik : i = k
    · simp [hik]
    · rw [beq_false_of_ne hik]
      dsimp [treeMask] at ht
      rw [maskTest_maskOr, maskTest_maskOr, Bool.or_eq_true, Bool.or_eq_true] at ht
      rcases ht with hbit | hc1 | hc2
      · exact absurd (maskTest_maskBit hbit) hik
      · set b1 := childBox1 (rectDims i rot) splitRight x y w h
        have his := ih1 (x := b1.1) (y := b1.2.1) (w := b1.2.2.1) (h := b1.2.2.2) hc1
        cases hr1 : findInTree k c1 b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 with
        | some _ => rfl
        | none => simp [hr1] at his
      · cases hr1 : findInTree k c1 _ _ _ _ with
        | some _ => rfl
        | none => exact ih2 hc2

private lemma findInTree_bounds {k : ℕ} {t : PackTree} {x y w h rx ry rw rh : ℕ} {rot : Bool}
    (hchk : checkTree t w h = true)
    (hfind : findInTree k t x y w h = some (rx, ry, rw, rh, rot)) :
    InBox rx ry rw rh x y w h ∧ (rw, rh) = rectDims k rot := by
  induction t generalizing x y w h with
  | empty => simp [findInTree] at hfind
  | node i rot' splitRight c1 c2 ih1 ih2 =>
    obtain ⟨_, hw, hh, hchk1, hchk2⟩ := checkTree_node_iff.mp hchk
    rw [← childBox1_dims_indep (rectDims i rot') splitRight x y w h] at hchk1
    rw [← childBox2_dims_indep (rectDims i rot') splitRight x y w h] at hchk2
    by_cases hik : i = k
    · subst hik
      dsimp [findInTree] at hfind
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨le_rfl, Nat.add_le_add_left hw x, le_rfl, Nat.add_le_add_left hh y⟩, rfl⟩
    · rcases findInTree_node_ne hik hfind with h1 | h2
      · obtain ⟨hin, hdims⟩ := ih1 hchk1 h1
        exact ⟨hin.trans (childBox1_inBox hw hh), hdims⟩
      · obtain ⟨hin, hdims⟩ := ih2 hchk2 h2
        exact ⟨hin.trans (childBox2_inBox hw hh), hdims⟩

private lemma findBigEmpty_bounds {minW minH : ℕ} {t : PackTree} {x y w h ex ey ew eh : ℕ}
    (hchk : checkTree t w h = true)
    (hfind : findBigEmpty minW minH t x y w h = some (ex, ey, ew, eh)) :
    InBox ex ey ew eh x y w h ∧ minW ≤ ew ∧ minH ≤ eh := by
  induction t generalizing x y w h with
  | empty =>
    dsimp [findBigEmpty] at hfind
    by_cases hfit : minW ≤ w ∧ minH ≤ h
    · have hb : (decide (minW ≤ w) && decide (minH ≤ h)) = true := by simp [hfit.1, hfit.2]
      rw [hb] at hfind
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, hfit.1, hfit.2⟩
    · have hb : (decide (minW ≤ w) && decide (minH ≤ h)) = false := by
        simp only [Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not]
        exact not_and_or.mp hfit
      rw [hb] at hfind; simp at hfind
  | node i rot' splitRight c1 c2 ih1 ih2 =>
    obtain ⟨_, hw, hh, hchk1, hchk2⟩ := checkTree_node_iff.mp hchk
    rw [← childBox1_dims_indep (rectDims i rot') splitRight x y w h] at hchk1
    rw [← childBox2_dims_indep (rectDims i rot') splitRight x y w h] at hchk2
    rcases findBigEmpty_node hfind with h1 | h2
    · obtain ⟨hin, h1', h2'⟩ := ih1 hchk1 h1
      exact ⟨hin.trans (childBox1_inBox hw hh), h1', h2'⟩
    · obtain ⟨hin, h1', h2'⟩ := ih2 hchk2 h2
      exact ⟨hin.trans (childBox2_inBox hw hh), h1', h2'⟩

private lemma findInTree_disj {k1 k2 : ℕ} {t : PackTree} {x y w h : ℕ}
    {rx1 ry1 rw1 rh1 rx2 ry2 rw2 rh2 : ℕ} {rot1 rot2 : Bool}
    (hne : k1 ≠ k2) (hchk : checkTree t w h = true)
    (hf1 : findInTree k1 t x y w h = some (rx1, ry1, rw1, rh1, rot1))
    (hf2 : findInTree k2 t x y w h = some (rx2, ry2, rw2, rh2, rot2)) :
    SepRect rx1 ry1 rw1 rh1 rx2 ry2 rw2 rh2 := by
  induction t generalizing x y w h with
  | empty => simp [findInTree] at hf1
  | node i rot splitRight c1 c2 ih1 ih2 =>
    obtain ⟨_, hw, hh, hchk1, hchk2⟩ := checkTree_node_iff.mp hchk
    rw [← childBox1_dims_indep (rectDims i rot) splitRight x y w h] at hchk1
    rw [← childBox2_dims_indep (rectDims i rot) splitRight x y w h] at hchk2
    have hself : InBox x y (rectDims i rot).1 (rectDims i rot).2 x y (rectDims i rot).1
        (rectDims i rot).2 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    by_cases hi1 : i = k1
    · have hik2 : i ≠ k2 := fun h ↦ hne (hi1.symm.trans h)
      subst hi1; dsimp [findInTree] at hf1
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf1
      rcases hf1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases findInTree_node_ne hik2 hf2 with h21 | h22
      · exact (rect_sep_childBox1 _ _ _ _ _ _).mono hself (findInTree_bounds hchk1 h21).1
      · exact (rect_sep_childBox2 _ _ _ _ _ _).mono hself (findInTree_bounds hchk2 h22).1
    · by_cases hi2 : i = k2
      · subst hi2; dsimp [findInTree] at hf2
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf2
        rcases hf2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases findInTree_node_ne hi1 hf1 with h11 | h12
        · exact ((rect_sep_childBox1 _ _ _ _ _ _).mono hself
            (findInTree_bounds hchk1 h11).1).symm
        · exact ((rect_sep_childBox2 _ _ _ _ _ _).mono hself
            (findInTree_bounds hchk2 h12).1).symm
      · rcases findInTree_node_ne hi1 hf1 with h11 | h12 <;>
          rcases findInTree_node_ne hi2 hf2 with h21 | h22
        · exact ih1 hchk1 h11 h21
        · exact (childBox1_sep_childBox2 _ _ _ _ _ _).mono
            (findInTree_bounds hchk1 h11).1 (findInTree_bounds hchk2 h22).1
        · exact ((childBox1_sep_childBox2 _ _ _ _ _ _).mono
            (findInTree_bounds hchk1 h21).1 (findInTree_bounds hchk2 h12).1).symm
        · exact ih2 hchk2 h12 h22

private lemma findInTree_disj_empty {k minW minH : ℕ} {t : PackTree} {x y w h : ℕ}
    {rx ry rw rh ex ey ew eh : ℕ} {rot : Bool}
    (hchk : checkTree t w h = true)
    (hfr : findInTree k t x y w h = some (rx, ry, rw, rh, rot))
    (hfe : findBigEmpty minW minH t x y w h = some (ex, ey, ew, eh)) :
    SepRect rx ry rw rh ex ey ew eh := by
  induction t generalizing x y w h with
  | empty => simp [findInTree] at hfr
  | node i rot' splitRight c1 c2 ih1 ih2 =>
    obtain ⟨_, _, _, hchk1, hchk2⟩ := checkTree_node_iff.mp hchk
    rw [← childBox1_dims_indep (rectDims i rot') splitRight x y w h] at hchk1
    rw [← childBox2_dims_indep (rectDims i rot') splitRight x y w h] at hchk2
    have hself : InBox x y (rectDims i rot').1 (rectDims i rot').2 x y (rectDims i rot').1
        (rectDims i rot').2 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    by_cases hik : i = k
    · subst hik; dsimp [findInTree] at hfr
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfr
      rcases hfr with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases findBigEmpty_node hfe with he1 | he2
      · exact (rect_sep_childBox1 _ _ _ _ _ _).mono hself (findBigEmpty_bounds hchk1 he1).1
      · exact (rect_sep_childBox2 _ _ _ _ _ _).mono hself (findBigEmpty_bounds hchk2 he2).1
    · rcases findInTree_node_ne hik hfr with hr1 | hr2 <;>
        rcases findBigEmpty_node hfe with he1 | he2
      · exact ih1 hchk1 hr1 he1
      · exact (childBox1_sep_childBox2 _ _ _ _ _ _).mono
          (findInTree_bounds hchk1 hr1).1 (findBigEmpty_bounds hchk2 he2).1
      · exact ((childBox1_sep_childBox2 _ _ _ _ _ _).mono
          (findBigEmpty_bounds hchk1 he1).1 (findInTree_bounds hchk2 hr2).1).symm
      · exact ih2 hchk2 hr2 he2

end TreeExtraction

/-! ### Explicit 999-rectangle packing tree and kernel checks -/

section ConcreteWitness

private def tree999 : PackTree := (
  .node 1 true true (.node 2 true true (.node 5 true true .empty (.node 6 true true (.node
  46 true true (.node 394 true true .empty (.node 409 true true .empty (.node 410 true true
  .empty (.node 411 true true .empty (.node 414 true true .empty (.node 415 true true .empty
  (.node 416 true true .empty (.node 417 true true .empty (.node 443 false false .empty
  .empty))))))))) (.node 49 true true (.node 262 true true .empty (.node 263 true true
  .empty (.node 264 true true .empty (.node 265 true true .empty (.node 266 true true .empty
  (.node 681 false false .empty (.node 682 true false .empty .empty))))))) (.node 55 true
  true (.node 167 true true .empty (.node 168 true true .empty (.node 169 true true .empty
  .empty))) (.node 56 true true (.node 159 true true .empty (.node 160 true true .empty
  (.node 188 false false .empty .empty))) (.node 60 true true (.node 134 true true .empty
  (.node 135 true true .empty (.node 556 false false .empty (.node 557 true false .empty
  (.node 558 true false .empty (.node 559 true false .empty .empty)))))) (.node 61 true true
  (.node 131 true true .empty (.node 132 true true .empty (.node 844 false false .empty
  (.node 845 true false .empty (.node 846 true false .empty (.node 847 true false .empty
  (.node 848 true false .empty (.node 849 true false .empty .empty)))))))) (.node 62 true
  true (.node 125 true true .empty (.node 127 true true .empty .empty)) (.node 63 true true
  (.node 122 true true .empty (.node 130 false false .empty .empty)) (.node 65 true false
  (.node 124 false false .empty (.node 141 true true .empty .empty)) (.node 115 true true
  .empty (.node 116 true true .empty (.node 163 false false .empty (.node 396 true true
  .empty (.node 397 true true .empty (.node 945 false false .empty (.node 946 true false
  .empty .empty)))))))))))))))) (.node 7 false false (.node 119 false false .empty (.node
  120 true false .empty (.node 121 true false .empty (.node 123 true false .empty (.node 128
  true false .empty (.node 129 true false .empty (.node 133 true false .empty (.node 136
  true false .empty (.node 137 true false (.node 967 false false .empty (.node 968 true
  false .empty (.node 969 true false .empty (.node 970 true false .empty (.node 971 true
  false .empty (.node 972 true false .empty (.node 973 true false .empty .empty)))))))
  (.node 138 true false (.node 920 false false .empty (.node 921 true false .empty (.node
  922 true false .empty (.node 923 true false .empty (.node 961 true false .empty (.node 962
  true false .empty .empty)))))) (.node 139 true false (.node 877 false false .empty (.node
  878 true false .empty (.node 879 true false .empty (.node 880 true false .empty (.node 882
  true false .empty (.node 883 true false .empty .empty)))))) (.node 140 true false (.node
  839 false false .empty (.node 840 true false .empty (.node 841 true false .empty (.node
  842 true false .empty (.node 976 true false .empty (.node 977 true false .empty
  .empty)))))) (.node 142 true false (.node 774 false false .empty (.node 775 true false
  .empty (.node 776 true false .empty (.node 777 true false .empty (.node 778 true false
  .empty .empty))))) (.node 143 true false (.node 746 false false .empty (.node 747 true
  false .empty (.node 748 true false .empty (.node 758 true false .empty (.node 800 true
  false .empty .empty))))) (.node 144 true false (.node 719 false false .empty (.node 720
  true false .empty (.node 721 true false .empty (.node 722 true false .empty (.node 740
  true true .empty .empty))))) (.node 147 true false (.node 653 false false .empty (.node
  660 true false .empty (.node 661 true false .empty (.node 663 true false .empty .empty))))
  (.node 148 true false (.node 634 false false .empty (.node 635 true false .empty (.node
  636 true false .empty (.node 637 true false .empty .empty)))) (.node 180 true false (.node
  359 false false .empty (.node 365 true true .empty .empty)) (.node 181 true false (.node
  357 true false .empty (.node 370 true true .empty .empty)) (.node 182 true true .empty
  (.node 352 false false .empty (.node 353 true false .empty .empty))))))))))))))))))))))
  (.node 41 true true .empty (.node 42 true true .empty (.node 43 true true (.node 924 true
  true .empty (.node 925 true true .empty (.node 926 true true .empty (.node 927 true true
  .empty (.node 928 true true .empty (.node 930 true true .empty (.node 931 true true .empty
  (.node 938 true true .empty (.node 939 true true .empty (.node 944 true true .empty (.node
  947 true true .empty (.node 951 true true .empty (.node 952 true true .empty (.node 953
  true true .empty (.node 954 true true .empty (.node 955 true true .empty (.node 956 true
  true .empty (.node 957 true true .empty (.node 958 true true .empty (.node 959 true true
  .empty (.node 960 true true .empty .empty))))))))))))))))))))) (.node 44 true true (.node
  629 true true .empty (.node 630 true true .empty (.node 631 true true .empty (.node 632
  true true .empty (.node 633 true true .empty (.node 638 true true .empty (.node 639 true
  true .empty (.node 640 true true .empty (.node 641 true true .empty (.node 642 true true
  .empty (.node 643 true true .empty (.node 644 true true .empty (.node 645 true true .empty
  (.node 646 true true .empty .empty)))))))))))))) (.node 45 true true (.node 483 true true
  .empty (.node 484 true true .empty (.node 485 true true .empty (.node 486 true true .empty
  (.node 487 true true .empty (.node 488 true true .empty (.node 489 true true .empty (.node
  490 true true .empty (.node 491 true true .empty (.node 492 true true .empty (.node 585
  false false .empty .empty))))))))))) (.node 59 false false .empty (.node 145 true true
  .empty (.node 146 true true .empty (.node 314 false false .empty (.node 315 true false
  .empty .empty))))))))))))) (.node 3 true true (.node 4 true true (.node 19 true true
  .empty (.node 20 true true (.node 419 true true .empty (.node 420 true true .empty (.node
  421 true true .empty (.node 422 true true .empty (.node 423 true true .empty (.node 424
  true true .empty (.node 425 true true .empty (.node 426 true true .empty (.node 427 true
  true .empty (.node 428 true true .empty (.node 429 true true .empty (.node 431 true true
  .empty (.node 432 true true .empty (.node 433 true true .empty (.node 434 true true .empty
  (.node 435 true true .empty (.node 436 true true .empty (.node 437 true true .empty (.node
  438 true true .empty (.node 439 true true .empty (.node 440 true true .empty (.node 915
  false false .empty (.node 916 true false .empty .empty))))))))))))))))))))))) (.node 21
  true true (.node 220 true true .empty (.node 221 true true .empty (.node 222 true true
  .empty (.node 223 true true .empty (.node 233 true true .empty (.node 234 true true .empty
  (.node 235 true true .empty (.node 236 true true .empty (.node 237 true true .empty (.node
  238 true true .empty (.node 245 false false .empty .empty))))))))))) (.node 22 true true
  (.node 153 true true .empty (.node 154 true true .empty (.node 155 true true .empty (.node
  175 true true .empty (.node 176 true true .empty (.node 177 true true .empty (.node 178
  true true .empty (.node 302 false false .empty (.node 311 true true .empty .empty)))))))))
  (.node 27 true true (.node 69 true true .empty (.node 75 true true (.node 886 true true
  .empty (.node 887 true true .empty (.node 888 true true .empty (.node 889 true true .empty
  (.node 890 true true .empty (.node 891 true true .empty (.node 892 true true .empty (.node
  893 true true .empty (.node 894 true true .empty (.node 895 true true .empty (.node 896
  true true .empty .empty))))))))))) (.node 108 false false .empty (.node 198 true true
  .empty (.node 240 false false .empty .empty))))) (.node 57 false false .empty (.node 58
  true false .empty (.node 64 true true .empty (.node 612 false false .empty (.node 613 true
  false .empty (.node 614 true false .empty (.node 616 true false .empty (.node 617 true
  false .empty (.node 618 true false .empty (.node 619 true false .empty (.node 620 true
  false .empty (.node 621 true false .empty .empty))))))))))))))))) (.node 11 false false
  .empty (.node 12 true false .empty (.node 13 true true (.node 93 true true .empty (.node
  94 true true .empty (.node 95 true true .empty (.node 96 true true .empty (.node 97 true
  true .empty (.node 98 true true .empty (.node 99 true true .empty (.node 251 false false
  .empty (.node 252 true false .empty (.node 356 true true .empty (.node 857 false false
  .empty (.node 858 true false .empty .empty)))))))))))) (.node 156 false false .empty
  (.node 157 true false .empty (.node 158 true false .empty (.node 161 true false .empty
  (.node 162 true false .empty (.node 164 true false .empty (.node 165 true false .empty
  (.node 166 true false .empty (.node 170 true false .empty (.node 171 true false .empty
  (.node 172 true false .empty (.node 173 true false .empty (.node 174 true false .empty
  (.node 259 true true .empty (.node 392 false false .empty (.node 766 true true .empty
  (.node 804 false false .empty .empty))))))))))))))))))))) (.node 8 true false (.node 23
  false false .empty (.node 25 true false (.node 599 false false .empty (.node 600 true
  false .empty (.node 601 true false .empty (.node 602 true false .empty (.node 603 true
  false .empty (.node 604 true false .empty (.node 605 true false .empty (.node 606 true
  false .empty (.node 607 true false .empty (.node 608 true false .empty (.node 609 true
  false .empty (.node 610 true false .empty (.node 611 true false .empty (.node 622 true
  false .empty (.node 623 true false .empty (.node 624 true false .empty (.node 625 true
  false .empty (.node 626 true false .empty (.node 627 true false .empty (.node 628 true
  false .empty (.node 649 true false .empty (.node 650 true false .empty (.node 651 true
  false .empty (.node 822 true true .empty .empty)))))))))))))))))))))))) (.node 34 true
  true .empty (.node 81 false false .empty (.node 83 true false .empty (.node 203 true true
  .empty (.node 204 true true .empty (.node 412 false false .empty (.node 413 true false
  .empty .empty))))))))) (.node 9 true false (.node 17 false false .empty (.node 24 true
  true (.node 850 true true .empty (.node 851 true true .empty (.node 852 true true .empty
  (.node 853 true true .empty (.node 854 true true .empty (.node 855 true true .empty (.node
  856 true true .empty (.node 859 true true .empty (.node 860 true true .empty (.node 861
  true true .empty (.node 862 true true .empty (.node 863 true true .empty (.node 864 true
  true .empty (.node 865 true true .empty (.node 867 true true .empty (.node 868 true true
  .empty (.node 869 true true .empty (.node 870 true true .empty (.node 872 true true .empty
  (.node 874 true true .empty (.node 875 true true .empty (.node 876 true true .empty (.node
  884 true true .empty (.node 885 true true .empty (.node 901 true true .empty (.node 902
  true true .empty (.node 903 true true .empty (.node 904 true true .empty (.node 905 true
  true .empty (.node 906 true true .empty (.node 910 true true .empty (.node 919 true true
  .empty (.node 963 true true .empty (.node 964 true true .empty (.node 965 true true .empty
  (.node 966 true true .empty .empty)))))))))))))))))))))))))))))))))))) (.node 71 false
  false .empty (.node 72 true false .empty (.node 74 true true .empty .empty))))) (.node 10
  true false (.node 14 false false .empty (.node 51 true true .empty (.node 53 true true
  .empty (.node 54 true true (.node 769 true true .empty (.node 770 true true .empty (.node
  771 true true .empty (.node 772 true true .empty (.node 773 true true .empty (.node 779
  true true .empty (.node 780 true true .empty (.node 781 true true .empty (.node 782 true
  true .empty (.node 783 true true .empty (.node 784 true true .empty (.node 785 true true
  .empty (.node 786 true true .empty (.node 787 true true .empty .empty)))))))))))))) (.node
  103 false false .empty (.node 105 true false .empty .empty)))))) (.node 15 true false
  (.node 16 true true (.node 272 true true .empty (.node 277 true true .empty (.node 278
  true true .empty (.node 279 true true .empty (.node 280 true true .empty (.node 281 true
  true .empty (.node 282 true true .empty (.node 283 true true .empty (.node 287 true true
  .empty (.node 288 true true .empty (.node 289 true true .empty (.node 290 true true .empty
  (.node 291 true true .empty (.node 292 true true .empty (.node 293 true true .empty (.node
  294 true true .empty (.node 295 true true .empty (.node 345 false false .empty
  .empty)))))))))))))))))) (.node 26 false false .empty (.node 68 true true (.node 104 true
  true .empty (.node 196 false false .empty (.node 225 true true .empty .empty))) (.node 77
  true false (.node 101 false false .empty (.node 342 true true .empty (.node 343 true true
  .empty (.node 344 true true .empty (.node 942 false false .empty (.node 943 true false
  .empty .empty)))))) (.node 89 true true .empty (.node 91 true true .empty .empty))))))
  (.node 18 true true (.node 28 true false (.node 50 false false .empty (.node 76 true true
  (.node 668 true true .empty (.node 669 true true .empty (.node 670 true true .empty (.node
  671 true true .empty (.node 672 true true .empty (.node 673 true true .empty (.node 674
  true true .empty (.node 675 true true .empty (.node 803 false false .empty .empty)))))))))
  (.node 152 true false .empty (.node 179 true false (.node 912 true false .empty (.node 913
  true false .empty (.node 914 true false .empty (.node 917 true false .empty (.node 918
  true false .empty .empty))))) (.node 441 true true .empty (.node 442 true true .empty
  (.node 464 false false .empty .empty))))))) (.node 29 true true (.node 66 true true .empty
  (.node 67 true true .empty (.node 226 false false .empty (.node 227 true false .empty
  (.node 228 true false .empty (.node 539 true true .empty (.node 540 true true .empty
  .empty))))))) (.node 47 false false .empty (.node 48 true false .empty (.node 149 true
  true .empty (.node 150 true true .empty (.node 151 true true .empty (.node 932 false false
  .empty (.node 933 true false .empty (.node 934 true false .empty (.node 935 true false
  .empty (.node 936 true false .empty (.node 937 true false .empty .empty)))))))))))))
  (.node 30 true false (.node 31 true true (.node 991 true true .empty (.node 992 true true
  .empty (.node 993 true true .empty (.node 994 true true .empty (.node 995 true true .empty
  (.node 996 true true .empty (.node 997 true true .empty (.node 998 true true .empty (.node
  999 true true .empty .empty))))))))) (.node 32 true true (.node 511 true true .empty
  (.node 512 true true .empty (.node 513 true true .empty (.node 514 true true .empty (.node
  515 true true .empty (.node 516 true true .empty (.node 517 true true .empty (.node 518
  true true .empty (.node 519 true true .empty (.node 520 true true .empty (.node 521 true
  true .empty (.node 522 true true .empty (.node 523 true true .empty (.node 524 true true
  .empty (.node 525 true true .empty (.node 526 true true .empty .empty))))))))))))))))
  (.node 70 false false .empty (.node 73 true false .empty (.node 224 true true .empty
  (.node 229 true true .empty (.node 232 true true .empty (.node 897 true false .empty
  (.node 898 true false .empty (.node 899 true false .empty (.node 900 true true .empty
  .empty))))))))))) (.node 33 true true (.node 35 true false (.node 577 false false .empty
  (.node 578 true false .empty (.node 579 true false .empty (.node 580 true false .empty
  (.node 581 true false .empty (.node 582 true false .empty (.node 584 true false .empty
  (.node 586 true false .empty (.node 587 true false .empty (.node 588 true false .empty
  (.node 589 true false .empty (.node 590 true false .empty (.node 591 true false .empty
  (.node 592 true false .empty (.node 593 true false .empty (.node 594 true false .empty
  .empty)))))))))))))))) (.node 36 true false (.node 395 false false .empty (.node 398 true
  false .empty (.node 399 true false .empty (.node 400 true false .empty (.node 401 true
  false .empty (.node 402 true false .empty (.node 403 true false .empty (.node 404 true
  false .empty (.node 407 true false .empty (.node 408 true false .empty (.node 457 true
  true .empty .empty))))))))))) (.node 52 true true .empty (.node 90 false false .empty
  (.node 126 true true .empty (.node 318 false false .empty (.node 319 true false .empty
  (.node 615 true true .empty (.node 662 false false .empty .empty))))))))) (.node 37 true
  false (.node 38 true true .empty (.node 39 true true (.node 759 true true .empty (.node
  760 true true .empty (.node 761 true true .empty (.node 763 true true .empty (.node 764
  true true .empty (.node 765 true true .empty (.node 767 true true .empty (.node 768 true
  true .empty (.node 788 true true .empty (.node 789 true true .empty (.node 790 true true
  .empty (.node 791 true true .empty (.node 792 true true .empty (.node 793 true true .empty
  (.node 794 true true .empty (.node 795 true true .empty (.node 796 true true .empty (.node
  797 true true .empty (.node 798 true true .empty (.node 799 true false .empty
  .empty)))))))))))))))))))) (.node 548 false false .empty (.node 549 true false .empty
  (.node 550 true false .empty (.node 551 true false .empty (.node 552 true false .empty
  (.node 553 true false .empty (.node 554 true false .empty (.node 555 true false .empty
  (.node 560 true false .empty (.node 561 true false .empty (.node 562 true false .empty
  (.node 563 true false .empty (.node 564 true false .empty (.node 565 true false .empty
  (.node 974 true true .empty .empty))))))))))))))))) (.node 40 true true (.node 78 true
  false (.node 82 false false .empty .empty) (.node 79 true false (.node 84 true false
  .empty .empty) (.node 80 true false (.node 85 true true .empty .empty) (.node 86 true true
  (.node 284 true true .empty (.node 285 true true .empty (.node 286 true true .empty (.node
  907 false false .empty (.node 908 true false .empty (.node 909 true false .empty
  .empty)))))) (.node 87 true false (.node 532 false false .empty (.node 533 true false
  .empty (.node 534 true false .empty (.node 535 true false .empty (.node 536 true false
  .empty (.node 537 true false .empty .empty)))))) (.node 274 true true .empty (.node 275
  true true .empty (.node 276 true true .empty (.node 406 false false .empty (.node 843 true
  true .empty (.node 975 true true .empty .empty))))))))))) (.node 88 true false (.node 92
  true true .empty (.node 100 true true (.node 749 true true .empty (.node 750 true true
  .empty (.node 751 true true .empty (.node 752 true true .empty (.node 753 true true .empty
  (.node 754 true true .empty (.node 756 true true .empty .empty))))))) (.node 102 true true
  (.node 654 true true .empty (.node 655 true true .empty (.node 656 true true .empty (.node
  657 true true .empty (.node 658 true true .empty (.node 659 true true .empty .empty))))))
  (.node 106 true true (.node 529 true true .empty (.node 530 true true .empty (.node 531
  true true .empty (.node 538 true true .empty (.node 541 true true .empty .empty)))))
  (.node 230 false false .empty (.node 231 true false .empty (.node 387 true true .empty
  (.node 570 false false .empty .empty)))))))) (.node 107 true false (.node 109 true true
  .empty (.node 110 true true .empty (.node 111 true true .empty (.node 112 true true .empty
  (.node 113 true true .empty (.node 709 false false .empty (.node 710 true false .empty
  (.node 711 true false .empty (.node 712 true false .empty (.node 713 true false .empty
  (.node 714 true false .empty .empty))))))))))) (.node 114 true false (.node 117 true true
  .empty (.node 118 true true .empty (.node 183 true true (.node 306 true true .empty (.node
  455 false false .empty (.node 940 true true .empty (.node 941 true true .empty .empty))))
  (.node 184 true true (.node 303 true true .empty (.node 468 false false .empty (.node 866
  true true .empty .empty))) (.node 185 true true (.node 301 true true .empty (.node 480
  false false .empty (.node 809 true true .empty .empty))) (.node 186 true true (.node 298
  true true .empty (.node 494 false false .empty (.node 755 true true .empty .empty)))
  (.node 187 true false (.node 334 false false .empty (.node 430 true true .empty .empty))
  (.node 296 true true .empty (.node 297 true true .empty (.node 647 true false .empty
  (.node 648 true false .empty .empty))))))))))) (.node 189 true true (.node 190 true false
  .empty (.node 191 true false .empty (.node 192 true false .empty (.node 193 true false
  .empty (.node 194 true false .empty (.node 195 true false .empty (.node 197 true false
  .empty (.node 199 true false .empty (.node 718 true true .empty (.node 723 true true
  .empty (.node 724 true true .empty (.node 881 false false .empty .empty)))))))))))) (.node
  200 true true (.node 201 true false .empty (.node 202 true false .empty (.node 205 true
  false .empty (.node 206 true false .empty (.node 207 true false .empty (.node 208 true
  false .empty (.node 209 true false .empty (.node 210 true false .empty (.node 244 true
  true .empty .empty))))))))) (.node 211 true false (.node 212 true true .empty (.node 213
  true true .empty (.node 214 true true .empty (.node 215 true true .empty (.node 216 true
  true .empty (.node 217 true true .empty (.node 218 true true .empty (.node 219 true true
  .empty (.node 273 false false .empty (.node 948 true true .empty (.node 949 true true
  .empty (.node 950 true true .empty .empty)))))))))))) (.node 239 true true (.node 241 true
  false .empty (.node 242 true false .empty (.node 243 true false .empty (.node 246 true
  false .empty (.node 247 true false .empty (.node 248 true false .empty (.node 249 true
  false .empty (.node 250 true false .empty (.node 253 true false .empty (.node 405 true
  true .empty (.node 583 false false .empty .empty))))))))))) (.node 254 true false (.node
  255 true true .empty (.node 256 true true .empty (.node 257 true true .empty (.node 258
  true true .empty (.node 260 true true .empty (.node 261 true true .empty (.node 267 true
  true .empty (.node 268 true true .empty (.node 269 true true .empty (.node 341 false false
  .empty .empty)))))))))) (.node 270 true true (.node 271 true false .empty (.node 299 true
  false .empty (.node 300 true false .empty (.node 304 true false .empty (.node 305 true
  false .empty (.node 307 true false .empty (.node 308 true false .empty (.node 309 true
  false .empty (.node 310 true false .empty (.node 312 true false .empty (.node 418 true
  true .empty (.node 762 false false .empty (.node 929 true true .empty .empty)))))))))))))
  (.node 313 true false (.node 316 true true .empty (.node 317 true true .empty (.node 320
  true true .empty (.node 321 true true .empty (.node 322 true true .empty (.node 323 true
  true .empty (.node 324 true true .empty (.node 325 true true .empty (.node 326 true true
  .empty (.node 327 true true .empty (.node 328 true true .empty .empty))))))))))) (.node
  329 true true (.node 330 true false .empty (.node 331 true false .empty (.node 332 true
  false .empty (.node 333 true false .empty (.node 335 true false .empty (.node 336 true
  false .empty (.node 337 true false .empty (.node 338 true false .empty (.node 339 true
  false .empty (.node 340 true false .empty (.node 346 true false .empty .empty)))))))))))
  (.node 347 true false (.node 348 true true .empty (.node 349 true true .empty (.node 350
  true true .empty (.node 351 true true .empty (.node 354 true true .empty (.node 355 true
  true .empty (.node 358 true true .empty (.node 360 true true .empty (.node 361 true true
  .empty (.node 362 true true .empty (.node 363 true true .empty .empty))))))))))) (.node
  364 true true (.node 366 true false .empty (.node 367 true false .empty (.node 368 true
  false .empty (.node 369 true false .empty (.node 371 true false .empty (.node 372 true
  false .empty (.node 373 true false .empty (.node 374 true false .empty (.node 375 true
  false .empty (.node 376 true false .empty (.node 377 true false .empty .empty)))))))))))
  (.node 378 true false (.node 379 true true .empty (.node 380 true true .empty (.node 381
  true true .empty (.node 382 true true .empty (.node 383 true true .empty (.node 384 true
  true .empty (.node 385 true true .empty (.node 386 true true .empty (.node 388 true true
  .empty (.node 389 true true .empty (.node 390 true true .empty .empty))))))))))) (.node
  391 true true (.node 393 true false .empty (.node 444 true false .empty (.node 445 true
  false .empty (.node 446 true false .empty (.node 447 true false .empty (.node 448 true
  false .empty (.node 449 true false .empty (.node 450 true false .empty (.node 451 true
  false .empty (.node 452 true false .empty (.node 453 true false .empty (.node 454 true
  false .empty .empty)))))))))))) (.node 456 true false (.node 458 true true .empty (.node
  459 true true .empty (.node 460 true true .empty (.node 461 true true .empty (.node 462
  true true .empty (.node 463 true true .empty (.node 465 true true .empty (.node 466 true
  true .empty (.node 467 true true .empty (.node 469 true true .empty (.node 470 true true
  .empty (.node 471 true true .empty (.node 805 false false .empty .empty)))))))))))))
  (.node 472 true true (.node 473 true false .empty (.node 474 true false .empty (.node 475
  true false .empty (.node 476 true false .empty (.node 477 true false .empty (.node 478
  true false .empty (.node 479 true false .empty (.node 481 true false .empty (.node 482
  true false .empty (.node 493 true false .empty (.node 495 true false .empty (.node 496
  true false .empty (.node 830 true true .empty .empty))))))))))))) (.node 497 true false
  (.node 498 true true .empty (.node 499 true true .empty (.node 500 true true .empty (.node
  501 true true .empty (.node 502 true true .empty (.node 503 true true .empty (.node 504
  true true .empty (.node 505 true true .empty (.node 506 true true .empty (.node 507 true
  true .empty (.node 508 true true .empty (.node 509 true true .empty (.node 757 false false
  .empty .empty))))))))))))) (.node 510 true true (.node 527 true false .empty (.node 528
  true false .empty (.node 542 true false .empty (.node 543 true false .empty (.node 544
  true false .empty (.node 545 true false .empty (.node 546 true false .empty (.node 547
  true false .empty (.node 566 true false .empty (.node 567 true false .empty (.node 568
  true false .empty (.node 569 true false .empty (.node 571 true false .empty
  .empty))))))))))))) (.node 572 true false (.node 573 true true .empty (.node 574 true true
  .empty (.node 575 true true .empty (.node 576 true true .empty (.node 595 true true .empty
  (.node 596 true true .empty (.node 597 true true .empty (.node 598 true true .empty (.node
  652 true true .empty (.node 664 true true .empty (.node 665 true true .empty (.node 666
  true true .empty (.node 667 true true .empty (.node 676 true true .empty
  .empty)))))))))))))) (.node 677 true true (.node 678 true false .empty (.node 679 true
  false .empty (.node 680 true false .empty (.node 683 true false .empty (.node 684 true
  false .empty (.node 685 true false .empty (.node 686 true false .empty (.node 687 true
  false .empty (.node 688 true false .empty (.node 689 true false .empty (.node 690 true
  false .empty (.node 691 true false .empty (.node 692 true false .empty (.node 693 true
  false .empty (.node 694 true false .empty (.node 871 true true .empty
  .empty)))))))))))))))) (.node 695 true false (.node 696 true true .empty (.node 697 true
  true .empty (.node 698 true true .empty (.node 699 true true .empty (.node 700 true true
  .empty (.node 701 true true .empty (.node 702 true true .empty (.node 703 true true .empty
  (.node 704 true true .empty (.node 705 true true .empty (.node 706 true true .empty (.node
  707 true true .empty (.node 708 true true .empty (.node 715 true true .empty (.node 716
  true true .empty .empty))))))))))))))) (.node 717 true true (.node 725 true false .empty
  (.node 726 true false .empty (.node 727 true false .empty (.node 728 true false .empty
  (.node 729 true false .empty (.node 730 true false .empty (.node 731 true false .empty
  (.node 732 true false .empty (.node 733 true false .empty (.node 734 true false .empty
  (.node 735 true false .empty (.node 736 true false .empty (.node 737 true false .empty
  (.node 738 true false .empty (.node 739 true false .empty (.node 873 true true .empty
  .empty)))))))))))))))) (.node 741 true false (.node 742 true true .empty (.node 743 true
  true .empty (.node 744 true true .empty (.node 745 true true .empty (.node 801 true true
  .empty (.node 802 true true .empty (.node 806 true true .empty (.node 807 true true .empty
  (.node 808 true true .empty (.node 810 true true .empty (.node 811 true true .empty (.node
  812 true true .empty (.node 813 true true .empty (.node 814 true true .empty (.node 815
  true true .empty (.node 816 true true .empty .empty)))))))))))))))) (.node 817 true true
  (.node 818 true false .empty (.node 819 true false .empty (.node 820 true false .empty
  (.node 821 true false .empty (.node 823 true false .empty (.node 824 true false .empty
  (.node 825 true false .empty (.node 826 true false .empty (.node 827 true false .empty
  (.node 828 true false .empty (.node 829 true false .empty (.node 831 true false .empty
  (.node 832 true false .empty (.node 833 true false .empty (.node 834 true false .empty
  (.node 835 true false .empty (.node 911 true true .empty .empty))))))))))))))))) (.node
  836 true false (.node 837 true true .empty (.node 838 true true .empty (.node 978 true
  true .empty (.node 979 true true .empty (.node 980 true true .empty (.node 981 true true
  .empty (.node 982 true true .empty (.node 983 true true .empty (.node 984 true true .empty
  (.node 985 true true .empty (.node 986 true true .empty (.node 987 true true .empty (.node
  988 true true .empty (.node 989 true true .empty (.node 990 true true .empty
  .empty))))))))))))))) .empty))))))))))))))))))))))))))))))))))))) .empty
  )

private lemma tree999_checkTree : checkTree tree999 scaleD scaleD = true := by rfl

private lemma tree999_checkMask : checkMask tree999 = true := by rfl

private lemma tree999_hasBigEmpty :
    (findBigEmpty 5000000000 5000000000 tree999 0 0 scaleD scaleD).isSome = true := by rfl

private lemma inBox_div_scaleD {rx ry rw rh : ℕ}
    (h : InBox rx ry rw rh 0 0 scaleD scaleD) :
    0 ≤ (rx : ℝ) / (scaleD : ℝ) ∧ (rx : ℝ) / (scaleD : ℝ) + (rw : ℝ) / (scaleD : ℝ) ≤ 1 ∧
      0 ≤ (ry : ℝ) / (scaleD : ℝ) ∧ (ry : ℝ) / (scaleD : ℝ) + (rh : ℝ) / (scaleD : ℝ) ≤ 1 := by
  have hD : (0 : ℝ) < (scaleD : ℝ) := Nat.cast_pos.mpr scaleD_pos
  rcases h with ⟨_, hx, _, hy⟩
  simp only [Nat.zero_add] at hx hy
  have hrx : (rx : ℝ) + (rw : ℝ) ≤ (scaleD : ℝ) := by exact_mod_cast hx
  have hry : (ry : ℝ) + (rh : ℝ) ≤ (scaleD : ℝ) := by exact_mod_cast hy
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [← add_div, div_le_one hD]; exact hrx
  · rw [← add_div, div_le_one hD]; exact hry

private lemma sepRect_div_scaleD {x1 y1 w1 h1 x2 y2 w2 h2 : ℕ}
    (h : SepRect x1 y1 w1 h1 x2 y2 w2 h2) :
    (x1 : ℝ) / (scaleD : ℝ) + (w1 : ℝ) / (scaleD : ℝ) ≤ (x2 : ℝ) / (scaleD : ℝ) ∨
      (x2 : ℝ) / (scaleD : ℝ) + (w2 : ℝ) / (scaleD : ℝ) ≤ (x1 : ℝ) / (scaleD : ℝ) ∨
      (y1 : ℝ) / (scaleD : ℝ) + (h1 : ℝ) / (scaleD : ℝ) ≤ (y2 : ℝ) / (scaleD : ℝ) ∨
      (y2 : ℝ) / (scaleD : ℝ) + (h2 : ℝ) / (scaleD : ℝ) ≤ (y1 : ℝ) / (scaleD : ℝ) := by
  have hD : (0 : ℝ) ≤ (scaleD : ℝ) := (Nat.cast_pos.mpr scaleD_pos).le
  rcases h with h1 | h2 | h3 | h4
  · left; rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hD
  · right; left; rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hD
  · right; right; left; rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) hD
  · right; right; right; rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h4) hD

/-- Explicit `[0, 1]^2` rotatable packing of the first 999 Meir–Moser rectangles `P_1, ..., P_999`
leaving an interior-disjoint axis-parallel empty box of dimensions `(5 / 252) × (5 / 252)`. -/
theorem hasMeirMoserPackingWithEmptyBox_999 :
    HasMeirMoserPackingWithEmptyBox 999 (5 / 252) (5 / 252) := by
  let ι := {k : ℕ+ // (k : ℕ) ≤ 999}
  let place (i : ι) : ℕ × ℕ × ℕ × ℕ × Bool :=
    (findInTree i.1 tree999 0 0 scaleD scaleD).get
      (findInTree_isSome_of_maskTest (maskTest_of_checkMask tree999_checkMask i.1.pos i.2))
  let emptyBox : ℕ × ℕ × ℕ × ℕ :=
    (findBigEmpty 5000000000 5000000000 tree999 0 0 scaleD scaleD).get tree999_hasBigEmpty
  have hplace : ∀ i : ι, findInTree i.1 tree999 0 0 scaleD scaleD = some (place i) :=
    fun i ↦ (Option.some_get _).symm
  have hempty : findBigEmpty 5000000000 5000000000 tree999 0 0 scaleD scaleD = some emptyBox :=
    (Option.some_get _).symm
  have hplace_b : ∀ i : ι,
      InBox (place i).1 (place i).2.1 (place i).2.2.1 (place i).2.2.2.1 0 0 scaleD scaleD ∧
        ((place i).2.2.1, (place i).2.2.2.1) = rectDims i.1 (place i).2.2.2.2 :=
    fun i ↦ findInTree_bounds tree999_checkTree (hplace i)
  have hempty_b : InBox emptyBox.1 emptyBox.2.1 emptyBox.2.2.1 emptyBox.2.2.2 0 0 scaleD scaleD ∧
      5000000000 ≤ emptyBox.2.2.1 ∧ 5000000000 ≤ emptyBox.2.2.2 :=
    findBigEmpty_bounds tree999_checkTree hempty
  let wCeil : ι → ℝ := fun i ↦ (ceilDiv scaleD i.1 : ℝ) / (scaleD : ℝ)
  let hCeil : ι → ℝ := fun i ↦ (ceilDiv scaleD (i.1 + 1) : ℝ) / (scaleD : ℝ)
  let wOr : ι → ℝ := fun i ↦ ((place i).2.2.1 : ℝ) / (scaleD : ℝ)
  let hOr : ι → ℝ := fun i ↦ ((place i).2.2.2.1 : ℝ) / (scaleD : ℝ)
  let wEBox : ℝ := (emptyBox.2.2.1 : ℝ) / (scaleD : ℝ)
  let hEBox : ℝ := (emptyBox.2.2.2 : ℝ) / (scaleD : ℝ)
  let x : ι → ℝ := fun i ↦ ((place i).1 : ℝ) / (scaleD : ℝ)
  let y : ι → ℝ := fun i ↦ ((place i).2.1 : ℝ) / (scaleD : ℝ)
  let rot : ι → Bool := fun i ↦ (place i).2.2.2.2
  let xE : ℝ := (emptyBox.1 : ℝ) / (scaleD : ℝ)
  let yE : ℝ := (emptyBox.2.1 : ℝ) / (scaleD : ℝ)
  have hdims : ∀ i : ι,
      (if rot i then hCeil i else wCeil i) = wOr i ∧
      (if rot i then wCeil i else hCeil i) = hOr i := by
    intro i
    have hd := (hplace_b i).2
    have hrw : (place i).2.2.1 = (rectDims i.1 (rot i)).1 := congrArg Prod.fst hd
    have hrh : (place i).2.2.2.1 = (rectDims i.1 (rot i)).2 := congrArg Prod.snd hd
    cases hrot : rot i <;> simp [wCeil, hCeil, wOr, hOr, hrw, hrh, rectDims, hrot]
  have h1 : (fun a : ι ⊕ Unit ↦ if Sum.elim rot (fun _ ↦ false) a then
      Sum.elim hCeil (fun _ ↦ hEBox) a else Sum.elim wCeil (fun _ ↦ wEBox) a) =
      Sum.elim wOr (fun _ ↦ wEBox) := by
    ext a; rcases a with i | ⟨⟩
    · exact (hdims i).1
    · simp
  have h2 : (fun a : ι ⊕ Unit ↦ if Sum.elim rot (fun _ ↦ false) a then
      Sum.elim wCeil (fun _ ↦ wEBox) a else Sum.elim hCeil (fun _ ↦ hEBox) a) =
      Sum.elim hOr (fun _ ↦ hEBox) := by
    ext a; rcases a with i | ⟨⟩
    · exact (hdims i).2
    · simp
  have hpackCeil : IsAxisParallelRotatableRectPacking
      (Sum.elim wCeil (fun _ : Unit ↦ wEBox)) (Sum.elim hCeil (fun _ : Unit ↦ hEBox))
      1 1 (Sum.elim x (fun _ : Unit ↦ xE)) (Sum.elim y (fun _ : Unit ↦ yE))
      (Sum.elim rot (fun _ : Unit ↦ false)) := by
    rw [isAxisParallelRotatableRectPacking_iff, h1, h2, isAxisParallelRectPacking_iff]
    refine ⟨zero_le_one, zero_le_one, ?_, ?_⟩
    · rintro (i | ⟨⟩) _
      · exact inBox_div_scaleD (hplace_b i).1
      · exact inBox_div_scaleD hempty_b.1
    · rintro (i | ⟨⟩) (j | ⟨⟩) hij _ _
      · have hij' : (i.1 : ℕ) ≠ (j.1 : ℕ) :=
          fun h ↦ hij (congrArg Sum.inl (Subtype.ext (PNat.coe_injective h)))
        exact sepRect_div_scaleD (findInTree_disj hij' tree999_checkTree (hplace i) (hplace j))
      · exact sepRect_div_scaleD (findInTree_disj_empty tree999_checkTree (hplace i) hempty)
      · exact sepRect_div_scaleD (findInTree_disj_empty tree999_checkTree (hplace j) hempty).symm
      · exact (hij rfl).elim
  have hD : (0 : ℝ) ≤ (scaleD : ℝ) := (Nat.cast_pos.mpr scaleD_pos).le
  have hwMono : ∀ a : ι ⊕ Unit,
      Sum.elim (fun i : ι ↦ meirMoserWidth i.1) (fun _ : Unit ↦ (5 / 252 : ℝ)) a ≤
        Sum.elim wCeil (fun _ : Unit ↦ wEBox) a := by
    rintro (i | ⟨⟩)
    · rw [Sum.elim_inl, Sum.elim_inl, meirMoserWidth_def]
      exact inv_nat_le_ceilDiv i.1 i.1.pos
    · rw [Sum.elim_inr, Sum.elim_inr]
      have h5 : (5 / 252 : ℝ) = (5000000000 : ℝ) / (scaleD : ℝ) := by norm_num [scaleD]
      rw [h5]; exact div_le_div_of_nonneg_right (by exact_mod_cast hempty_b.2.1) hD
  have hhMono : ∀ a : ι ⊕ Unit,
      Sum.elim (fun i : ι ↦ meirMoserHeight i.1) (fun _ : Unit ↦ (5 / 252 : ℝ)) a ≤
        Sum.elim hCeil (fun _ : Unit ↦ hEBox) a := by
    rintro (i | ⟨⟩)
    · rw [Sum.elim_inl, Sum.elim_inl, meirMoserHeight_def]
      simpa [Nat.cast_add, Nat.cast_one] using inv_nat_le_ceilDiv (i.1 + 1) (Nat.succ_pos _)
    · rw [Sum.elim_inr, Sum.elim_inr]
      have h5 : (5 / 252 : ℝ) = (5000000000 : ℝ) / (scaleD : ℝ) := by norm_num [scaleD]
      rw [h5]; exact div_le_div_of_nonneg_right (by exact_mod_cast hempty_b.2.2) hD
  exact (hasMeirMoserPackingWithEmptyBox_iff_sum (by norm_num) (by norm_num)).mpr
    ⟨_, _, _, hpackCeil.mono_dims hwMono hhMono⟩

/-- Unconditional `[0, 1]^2` rotatable packing witness for the first 999 Meir–Moser rectangles
`P_1, ..., P_999`. -/
theorem hasMeirMoserPrefixPacking_999 : HasMeirMoserPrefixPacking 999 1 1 :=
  hasMeirMoserPackingWithEmptyBox_999.to_prefix

end ConcreteWitness

end Papers.arxiv_2211_10356
