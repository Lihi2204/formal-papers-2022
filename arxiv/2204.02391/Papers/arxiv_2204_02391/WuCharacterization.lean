module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_02391.ChineseRemainder
public import Papers.arxiv_2204_02391.CycleCoverTorus
public import Papers.arxiv_2204_02391.TorusSurgery

import Mathlib.Tactic.Ring

/-!
# Wu's Rectangle Theorem, Cycle-Cover Characterization, and Section 3 (`arXiv:2204.02391v1`)

This module formalizes Wu's cycle-cover and Hamiltonicity characterizations for rectangle-deleted
directed tori `puncturedTorus m n a b`, the `(2, 2)` spanning cycle-cover criterion (`SpanIff`),
and the derivation of `WuThm2` from `WuThm` in Dave Witte Morris, *Hamiltonicity after reversing
the directed edges at a vertex of a Cartesian product* (`arXiv:2204.02391v1`). All declarations
live in `namespace Papers.arxiv_2204_02391` under standard Lean axioms.

## Main declarations

- **Arithmetic conditions**: `WuCycleCoverCond`, `SpanCycleCoverCond`, `spanCycleCoverCond_comm`,
  `spanCycleCoverCond_iff_gcd`, `floor_div_eq_ediv`, `WuFloorCond`,
  `wuArithCond_iff_wuFloorCond`.
- **General cycle-cover & travel-count theorems (`1 ≤ a < m, 1 ≤ b < n`)**:
  `travelUpCount_puncturedTorus_of_wuCycleCoverCond`, `exists_cycleCover_puncturedTorus_iff`.
- **General Wu Theorem 2.3**: `wuRectangleTheorem`,
  `wuRectangleTheorem_floor`, `counterexample_wuRectangleTheorem_boundary`.
- **Lemma 4.5, counterexample/sharp repair & Section 3**:
  `exists_cycleCover_puncturedTorus_two_two_iff`,
  `travelCount_puncturedTorus_two_two_of_lt`, `travelCount_puncturedTorus_two_two`,
  `counterexample_spanIff_travelRightCount`, `nonvacuity_spanIff_two_two`, `wuThm2_of_wuThm`.

## Source correspondence

- Theorem 2.3 (`\label{WuThm}`, `HCPushedVertex.tex`, lines 390–399): `WuFloorCond`,
  `wuRectangleTheorem`, `wuRectangleTheorem_floor`, `counterexample_wuRectangleTheorem_boundary`.
- Section 3 (`\label{DerivePfSect}`, `HCPushedVertex.tex`, lines 434–494): `wuThm2_of_wuThm`.
- Lemma 4.5 (`\label{SpanIff}`, `HCPushedVertex.tex`, lines 567–674): `SpanCycleCoverCond`,
  `exists_cycleCover_puncturedTorus_two_two_iff`, `travelCount_puncturedTorus_two_two_of_lt`,
  `travelCount_puncturedTorus_two_two`, `counterexample_spanIff_travelRightCount`,
  `nonvacuity_spanIff_two_two`.

## Formalization Notes

- **Travel-direction swap in Lemma 4.5 (`\label{SpanIff}`, `HCPushedVertex.tex`, lines 572–573)**:
  The final sentence of Lemma 4.5 states that the number of vertices traveling by `(1, 0)` is
  `2 * min (crtRep m n (-2) 0) (crtRep m n 0 (-2))`. When `crtRep m n 0 (-2) < crtRep m n (-2) 0`
  (e.g. `(m, n) = (3, 5)`), this holds (`travelRightCount H = 6`); however, when
  `crtRep m n (-2) 0 < crtRep m n 0 (-2)` (e.g. `(m, n) = (5, 3)`), it is instead
  `travelUpCount H` that equals `2 * crtRep m n (-2) 0 = 6`, while `travelRightCount H = 5 ≠ 6`
  (`counterexample_spanIff_travelRightCount`, sharp dichotomy `travelCount_puncturedTorus_two_two`).
-/

public section

open Finset Function

namespace Papers.arxiv_2204_02391

/-! ### Arithmetic cycle-cover and floor conditions -/

section ArithConditions

/-- Wu's direct cycle-cover condition for `(m, n, a, b)` (before swapping `(m, a)` and `(n, b)`):
`crtRepTop m n (-a) 0` exists (`≠ ⊤`) and attains `wuMinTop m n a b`. -/
def WuCycleCoverCond (m n a b : ℕ) : Prop :=
  crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧ crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b

/-- Unfolding equation for `WuCycleCoverCond`. -/
theorem wuCycleCoverCond_def (m n a b : ℕ) :
    WuCycleCoverCond m n a b =
      (crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧ crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b) := (rfl)

/-- Characterization of `WuCycleCoverCond`. -/
@[simp, grind =]
theorem wuCycleCoverCond_iff {m n a b : ℕ} :
    WuCycleCoverCond m n a b ↔
      crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧ crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b := Iff.rfl

/-- Morris's spanning cycle-cover condition for `(m, n)` at `a = b = 2`: both `crtRepTop m n (-2) 0`
and `crtRepTop m n 0 (-2)` exist (`≠ ⊤`) and their minimum is strictly less than
`min (crtRepTop m n 0 (-1)) (crtRepTop m n (-1) 0)` in `WithTop ℤ`. -/
def SpanCycleCoverCond (m n : ℕ) : Prop :=
  crtRepTop m n (-2) 0 ≠ ⊤ ∧ crtRepTop m n 0 (-2) ≠ ⊤ ∧
  min (crtRepTop m n (-2) 0) (crtRepTop m n 0 (-2)) <
    min (crtRepTop m n 0 (-1)) (crtRepTop m n (-1) 0)

/-- Unfolding equation for `SpanCycleCoverCond`. -/
theorem spanCycleCoverCond_def (m n : ℕ) :
    SpanCycleCoverCond m n =
      (crtRepTop m n (-2) 0 ≠ ⊤ ∧ crtRepTop m n 0 (-2) ≠ ⊤ ∧
        min (crtRepTop m n (-2) 0) (crtRepTop m n 0 (-2)) <
          min (crtRepTop m n 0 (-1)) (crtRepTop m n (-1) 0)) := (rfl)

/-- Characterization of `SpanCycleCoverCond`. -/
@[simp, grind =]
theorem spanCycleCoverCond_iff {m n : ℕ} :
    SpanCycleCoverCond m n ↔
      crtRepTop m n (-2) 0 ≠ ⊤ ∧ crtRepTop m n 0 (-2) ≠ ⊤ ∧
      min (crtRepTop m n (-2) 0) (crtRepTop m n 0 (-2)) <
        min (crtRepTop m n 0 (-1)) (crtRepTop m n (-1) 0) := Iff.rfl

/-- Symmetry of `SpanCycleCoverCond` under swapping `m` and `n`. -/
theorem spanCycleCoverCond_comm (m n : ℕ) : SpanCycleCoverCond m n ↔ SpanCycleCoverCond n m := by
  rw [spanCycleCoverCond_iff, spanCycleCoverCond_iff, crtRepTop_swap m n (-2) 0,
    crtRepTop_swap m n 0 (-2), min_comm (crtRepTop m n (-2) 0),
    crtRepTop_swap m n (-1) 0, crtRepTop_swap m n 0 (-1), min_comm (crtRepTop m n (-1) 0)]
  tauto

private lemma crtRepTop_neg_two_ne_top_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    crtRepTop m n (-2) 0 ≠ ⊤ ↔ Nat.gcd m n = 1 ∨ Nat.gcd m n = 2 := by
  rw [crtRepTop_ne_top_iff (by lia) (by lia), Int.modEq_zero_iff_dvd, Int.dvd_neg,
    show ((Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2) ↔ Nat.gcd m n ∣ 2 from by
      rw [Int.gcd_natCast_natCast]; exact Int.natCast_dvd_natCast]
  have hpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n (by omega)
  refine ⟨fun hd ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
  have hle := Nat.le_of_dvd (by decide) hd; omega

/-- For `3 ≤ m` and `3 ≤ n`, `SpanCycleCoverCond m n` holds if and only if either `Nat.gcd m n = 1`
and `min (crtRep m n (-2) 0) (crtRep m n 0 (-2)) < min (crtRep m n 0 (-1)) (crtRep m n (-1) 0)`,
or `Nat.gcd m n = 2`. -/
theorem spanCycleCoverCond_iff_gcd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    SpanCycleCoverCond m n ↔
      (Nat.gcd m n = 1 ∧ min (crtRep m n (-2) 0) (crtRep m n 0 (-2)) <
        min (crtRep m n 0 (-1)) (crtRep m n (-1) 0)) ∨ Nat.gcd m n = 2 := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have h02_ne : crtRepTop m n 0 (-2) ≠ ⊤ ↔ Nat.gcd m n = 1 ∨ Nat.gcd m n = 2 := by
    rw [← crtRepTop_swap, crtRepTop_neg_two_ne_top_iff hn hm, Nat.gcd_comm]
  rw [spanCycleCoverCond_iff, crtRepTop_neg_two_ne_top_iff hm hn, h02_ne]
  constructor
  · rintro ⟨h1 | h2, _, hlt⟩
    · refine .inl ⟨h1, ?_⟩
      have hgcd : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast, h1]
      rwa [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd, crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd,
        crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd, crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd,
        ← WithTop.coe_min, ← WithTop.coe_min, WithTop.coe_lt_coe] at hlt
    · exact .inr h2
  · rintro (⟨h1, hlt⟩ | h2)
    · have hgcd : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast, h1]
      refine ⟨.inl h1, .inl h1, ?_⟩
      rwa [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd, crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd,
        crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd, crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd,
        ← WithTop.coe_min, ← WithTop.coe_min, WithTop.coe_lt_coe]
    · have hgcd : Int.gcd (m : ℤ) (n : ℤ) = 2 := by rw [Int.gcd_natCast_natCast, h2]
      have htop (i j : ℤ) (hnot : ¬ (i ≡ j [ZMOD 2])) : crtRepTop m n i j = ⊤ :=
        by_contra fun hne ↦ hnot (by simpa [hgcd] using (crtRepTop_ne_top_iff hm0 hn0).mp hne)
      refine ⟨.inr h2, .inr h2, ?_⟩
      rw [crtRepTop_eq_coe_of_modEq hm0 hn0 (by rw [hgcd]; decide),
        crtRepTop_eq_coe_of_modEq hm0 hn0 (by rw [hgcd]; decide),
        htop 0 (-1) (by decide), htop (-1) 0 (by decide), min_self, ← WithTop.coe_min]
      exact WithTop.coe_lt_top _

/-- Real floor division `⌊(z : ℝ) / (m : ℝ)⌋` agrees with integer Euclidean division `z / (m : ℤ)`
for positive natural denominators `0 < m`. -/
theorem floor_div_eq_ediv (z : ℤ) {m : ℕ} (_hm : 0 < m) :
    ⌊(z : ℝ) / (m : ℝ)⌋ = z / (m : ℤ) := by rw [Int.floor_div_natCast, Int.floor_intCast]

/-- Literal real-floor formulation of Wu's direct arithmetic condition. -/
def WuFloorCond (m n a b : ℕ) : Prop :=
  crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧ crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b ∧
  Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * ⌊(crtRep m n (-(a : ℤ)) 0 : ℝ) / (m : ℝ)⌋)
    ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) = 1

/-- Unfolding equation for `WuFloorCond`. -/
theorem wuFloorCond_def (m n a b : ℕ) :
    WuFloorCond m n a b =
      (crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧ crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b ∧
        Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * ⌊(crtRep m n (-(a : ℤ)) 0 : ℝ) / (m : ℝ)⌋)
          ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) = 1) := (rfl)

/-- Characterization of `WuFloorCond`. -/
@[simp, grind =]
theorem wuFloorCond_iff {m n a b : ℕ} :
    WuFloorCond m n a b ↔
      crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧ crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b ∧
      Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * ⌊(crtRep m n (-(a : ℤ)) 0 : ℝ) / (m : ℝ)⌋)
        ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) = 1 := Iff.rfl

/-- `WuArithCond` and `WuFloorCond` are equivalent for all `m n a b : ℕ`. -/
theorem wuArithCond_iff_wuFloorCond (m n a b : ℕ) :
    WuArithCond m n a b ↔ WuFloorCond m n a b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [wuArithCond_iff, wuFloorCond_iff]
  · rw [wuArithCond_iff, wuFloorCond_iff, floor_div_eq_ediv _ hm]

end ArithConditions

/-! ### Cycle-cover construction and uniqueness-based travel-count formulas -/

section GeneralCycleCover

private lemma wuMinTop_le_of_puncturedBox {m n a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n)
    {i j k : ℤ} (hi_lo : -(a : ℤ) ≤ i) (hi_hi : i ≤ 0)
    (hj_lo : -(b : ℤ) ≤ j) (hj_hi : j ≤ 0) (hne0 : ¬ (i = 0 ∧ j = 0))
    (hk1 : 1 ≤ k) (hkL : k ≤ (Int.lcm (m : ℤ) (n : ℤ) : ℤ))
    (hkm : k ≡ i [ZMOD (m : ℤ)]) (hkn : k ≡ j [ZMOD (n : ℤ)]) :
    wuMinTop m n a b ≤ (k : WithTop ℤ) := by
  have hmem : (i, j) ∈ (Icc (-(a : ℤ)) 0 ×ˢ Icc (-(b : ℤ)) 0).erase (0, 0) :=
    mem_erase.mpr ⟨fun h ↦ hne0 (Prod.ext_iff.mp h),
      mem_product.mpr ⟨mem_Icc.mpr ⟨hi_lo, hi_hi⟩, mem_Icc.mpr ⟨hj_lo, hj_hi⟩⟩⟩
  have hinf := (inf_puncturedBox_eq_wuMinTop ha1 ham hb1 hbn) ▸ Finset.inf_le hmem
  have hrep : IsCrtRep m n i j k := isCrtRep_iff.mpr ⟨hkm, hkn, hk1, hkL⟩
  rw [← (by rw [crtRepTop_eq_coe_of_modEq (by lia) (by lia) hrep.modEq,
    crtRep_eq_of_isCrtRep (by lia) (by lia) hrep] : crtRepTop m n i j = (k : WithTop ℤ))]
  exact hinf

private lemma puncturedBox_contradiction {m n a b : ℕ} (j₀ : ℕ)
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n)
    {x k i' j'' : ℤ} (hmin : wuMinTop m n a b = (x : WithTop ℤ))
    (hxL : x ≤ (Int.lcm (m : ℤ) (n : ℤ) : ℤ))
    (hxm : x ≡ -(a : ℤ) [ZMOD (m : ℤ)]) (hxn : x ≡ -(j₀ : ℤ) [ZMOD (n : ℤ)])
    (hk1 : 1 ≤ k) (hkx : k < x) (hi_lo : -(a : ℤ) ≤ i') (hi_hi : i' ≤ 0)
    (hj_lo : -(b : ℤ) ≤ j'') (hj_hi : j'' ≤ (b : ℤ) - (j₀ : ℤ))
    (hne0 : ¬ (i' = 0 ∧ j'' = 0)) (hkm : k ≡ i' [ZMOD (m : ℤ)]) (hkn : k ≡ j'' [ZMOD (n : ℤ)]) :
    False := by
  rcases le_or_gt j'' 0 with hj0 | hjpos
  · have hle := wuMinTop_le_of_puncturedBox ha1 ham hb1 hbn hi_lo hi_hi hj_lo hj0 hne0
      hk1 (by lia) hkm hkn
    rw [hmin, WithTop.coe_le_coe] at hle; lia
  · have hle := wuMinTop_le_of_puncturedBox ha1 ham hb1 hbn (i := -(a : ℤ) - i')
      (j := -(j₀ : ℤ) - j'') (k := x - k) (by lia) (by lia) (by lia) (by lia)
      (fun h ↦ by lia) (by lia) (by lia) (hxm.sub hkm) (hxn.sub hkn)
    rw [hmin, WithTop.coe_le_coe] at hle; lia

private def antiDiagPt (m n : ℕ) [NeZero m] [NeZero n] (j k : ℕ) : Fin m × Fin n :=
  ((-1 : Fin m), (j : ℤ) • (1 : Fin n)) - k • ((1 : Fin m), (-1 : Fin n))

private lemma antiDiagPt_fst {m n : ℕ} [NeZero m] [NeZero n] (j k : ℕ) :
    (antiDiagPt m n j k).1 = (-1 : ℤ) • (1 : Fin m) - (k : ℤ) • (1 : Fin m) := by
  simp [antiDiagPt, Prod.smul_mk, natCast_zsmul]

private lemma antiDiagPt_snd {m n : ℕ} [NeZero m] [NeZero n] (j k : ℕ) :
    (antiDiagPt m n j k).2 = ((j : ℤ) + (k : ℤ)) • (1 : Fin n) := by
  simp [antiDiagPt, Prod.smul_mk, sub_eq_add_neg, natCast_zsmul, add_zsmul]

private lemma antiDiagPt_fst_modEq {m n : ℕ} [NeZero m] [NeZero n] (j k : ℕ) :
    (k : ℤ) ≡ -1 - ((antiDiagPt m n j k).1.val : ℤ) [ZMOD (m : ℤ)] := by
  have h1 : ((-1 : ℤ) - (k : ℤ)) • (1 : Fin m) = ((antiDiagPt m n j k).1.val : ℤ) • 1 := by
    rw [natCast_zsmul, nsmul_one_eq_self, antiDiagPt_fst, sub_zsmul, sub_eq_add_neg]
  have hmod := (zsmul_one_eq_iff ((-1 : ℤ) - (k : ℤ)) ((antiDiagPt m n j k).1.val : ℤ)).mp h1
  rw [Int.modEq_iff_dvd] at hmod ⊢
  exact Int.dvd_neg.mp (by rwa [show -(-1 - ((antiDiagPt m n j k).1.val : ℤ) - (k : ℤ)) =
    ((antiDiagPt m n j k).1.val : ℤ) - (-1 - (k : ℤ)) by ring])

private lemma antiDiagPt_snd_modEq {m n : ℕ} [NeZero m] [NeZero n] (j k : ℕ) :
    (k : ℤ) ≡ ((antiDiagPt m n j k).2.val : ℤ) - (j : ℤ) [ZMOD (n : ℤ)] := by
  have h1 : ((j : ℤ) + (k : ℤ)) • (1 : Fin n) = ((antiDiagPt m n j k).2.val : ℤ) • 1 := by
    rw [natCast_zsmul, nsmul_one_eq_self, antiDiagPt_snd]
  have hmod := (zsmul_one_eq_iff ((j : ℤ) + (k : ℤ)) ((antiDiagPt m n j k).2.val : ℤ)).mp h1
  rw [Int.modEq_iff_dvd] at hmod ⊢
  rwa [show ((antiDiagPt m n j k).2.val : ℤ) - (j : ℤ) - (k : ℤ) =
    ((antiDiagPt m n j k).2.val : ℤ) - ((j : ℤ) + (k : ℤ)) by ring]

private lemma antiDiagPt_shift_notMem {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n)
    {x : ℤ} (hmin : wuMinTop m n a b = (x : WithTop ℤ))
    (hxL : x ≤ (Int.lcm (m : ℤ) (n : ℤ) : ℤ))
    (hxm : x ≡ -(a : ℤ) [ZMOD (m : ℤ)]) (hxn : x ≡ 0 [ZMOD (n : ℤ)])
    {j k s : ℕ} (hj : j < b) (hk : (k : ℤ) < x) (hs : s ≤ 1) :
    antiDiagPt m n j k + (0, (s : ℤ) • (1 : Fin n)) ∉ rectSet m n a b := by
  intro hmem; rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h1 := (mem_rectSet_iff.mp hmem).1
    have hfst : (antiDiagPt m n j 0 + (0, (s : ℤ) • (1 : Fin n))).1 = (-1 : Fin m) := by
      simp [antiDiagPt]
    rw [hfst] at h1; exact fin_neg_one_not_lt ham h1
  · obtain ⟨hi, hj'⟩ := mem_rectSet_iff.mp hmem
    have hfst : (antiDiagPt m n j k + (0, (s : ℤ) • (1 : Fin n))).1 = (antiDiagPt m n j k).1 :=
      by simp
    have hsnd : (antiDiagPt m n j k + (0, (s : ℤ) • (1 : Fin n))).2 =
        (antiDiagPt m n (j + s) k).2 := by
      simp [antiDiagPt_snd, Nat.cast_add, add_zsmul]; abel
    have hkm := hfst ▸ antiDiagPt_fst_modEq j k
    have hkn : (k : ℤ) ≡ ((antiDiagPt m n j k + (0, (s : ℤ) • (1 : Fin n))).2.val : ℤ) -
        ((j + s : ℕ) : ℤ) [ZMOD (n : ℤ)] := hsnd ▸ antiDiagPt_snd_modEq (j + s) k
    exact puncturedBox_contradiction 0 ha1 ham hb1 hbn hmin hxL hxm (by simpa using hxn)
      (by lia) hk (by lia) (by lia) (by lia) (by lia) (fun h ↦ by lia) hkm hkn

private lemma antiDiagPt_inj {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n)
    {x : ℤ} (hmin : wuMinTop m n a b = (x : WithTop ℤ))
    (hxL : x ≤ (Int.lcm (m : ℤ) (n : ℤ) : ℤ))
    (hxm : x ≡ -(a : ℤ) [ZMOD (m : ℤ)]) (hxn : x ≡ 0 [ZMOD (n : ℤ)]) :
    ∀ j₁ k₁ j₂ k₂ : ℕ, j₁ < b → (k₁ : ℤ) < x → j₂ < b → (k₂ : ℤ) < x →
      antiDiagPt m n j₁ k₁ = antiDiagPt m n j₂ k₂ → j₁ = j₂ ∧ k₁ = k₂ := by
  suffices hle_case : ∀ j₁ k₁ j₂ k₂ : ℕ, j₁ < b → (k₁ : ℤ) < x → j₂ < b → (k₂ : ℤ) < x →
      k₁ ≤ k₂ → antiDiagPt m n j₁ k₁ = antiDiagPt m n j₂ k₂ → j₁ = j₂ ∧ k₁ = k₂ from
    fun j₁ k₁ j₂ k₂ hj₁ hk₁ hj₂ hk₂ heq ↦ (le_total k₁ k₂).elim
      (fun h ↦ hle_case j₁ k₁ j₂ k₂ hj₁ hk₁ hj₂ hk₂ h heq)
      (fun h ↦ (hle_case j₂ k₂ j₁ k₁ hj₂ hk₂ hj₁ hk₁ h heq.symm).imp Eq.symm Eq.symm)
  intro j₁ k₁ j₂ k₂ hj₁ hk₁ hj₂ hk₂ hk12 heq
  set k := k₂ - k₁; have hk2 : k₂ = k₁ + k := (Nat.add_sub_cancel' hk12).symm
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  rw [antiDiagPt_fst, antiDiagPt_fst, hk2, Nat.cast_add, add_zsmul, sub_add_eq_sub_sub] at h1
  have hkm : (k : ℤ) ≡ 0 [ZMOD (m : ℤ)] :=
    (zsmul_one_eq_iff (k : ℤ) 0).mp (by rw [zero_zsmul]; exact sub_eq_self.mp h1.symm)
  rw [antiDiagPt_snd, antiDiagPt_snd, hk2, Nat.cast_add, add_zsmul, add_zsmul, add_zsmul] at h2
  have hkn_raw : (k : ℤ) • (1 : Fin n) = ((j₁ : ℤ) - (j₂ : ℤ)) • (1 : Fin n) := by
    rw [sub_zsmul, ← sub_eq_add_neg]
    refine eq_sub_of_add_eq (add_left_cancel (a := (k₁ : ℤ) • (1 : Fin n)) ?_).symm
    abel_nf at h2 ⊢; exact h2
  have hkn : (k : ℤ) ≡ (j₁ : ℤ) - (j₂ : ℤ) [ZMOD (n : ℤ)] :=
    (zsmul_one_eq_iff (k : ℤ) ((j₁ : ℤ) - (j₂ : ℤ))).mp hkn_raw
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, Nat.cast_zero] at hkn
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hkn
    have hlt1 : (j₁ : ℤ) < n := by lia
    have hlt2 : (j₂ : ℤ) < n := by lia
    refine ⟨?_, by lia⟩
    rcases lt_trichotomy t 0 with htlt | rfl | htgt
    · have := Int.mul_le_mul_of_nonneg_left (by lia : t ≤ -1) (by lia : (0 : ℤ) ≤ n); lia
    · lia
    · have := Int.mul_le_mul_of_nonneg_left (by lia : (1 : ℤ) ≤ t) (by lia : (0 : ℤ) ≤ n); lia
  · exfalso; by_cases hj12 : j₁ = j₂
    · rw [hj12, sub_self] at hkn
      have hlcm : (Int.lcm (m : ℤ) (n : ℤ) : ℤ) ∣ (k : ℤ) :=
        Int.coe_lcm_dvd_iff.mpr ⟨Int.modEq_zero_iff_dvd.mp hkm, Int.modEq_zero_iff_dvd.mp hkn⟩
      have hle := Int.le_of_dvd (by lia) hlcm; lia
    · exact puncturedBox_contradiction 0 ha1 ham hb1 hbn hmin hxL hxm (by simpa using hxn)
        (by lia) (by lia) (by lia) le_rfl (by lia) (by lia) (fun ⟨_, h⟩ ↦ hj12 (by lia)) hkm hkn

private lemma antiDiagPt_k0_mem {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hbn : b < n) {k₀ : ℕ} {x : ℤ} (hk₀_eq : x = (k₀ : ℤ))
    (hxm : x ≡ -(a : ℤ) [ZMOD (m : ℤ)]) (hxn : x ≡ 0 [ZMOD (n : ℤ)])
    {j : ℕ} (hj : j < b) : antiDiagPt m n j k₀ ∈ rectSet m n a b := by
  have h1 : (antiDiagPt m n j k₀).1 = ((a - 1 : ℕ) • (1 : Fin m)) := by
    rw [antiDiagPt_fst, ← hk₀_eq, (zsmul_one_eq_iff x (-(a : ℤ))).mpr hxm, sub_eq_add_neg,
      ← neg_zsmul, ← add_zsmul, show (-1 : ℤ) + -(-(a : ℤ)) = ((a - 1 : ℕ) : ℤ) by lia,
      natCast_zsmul]
  have h2 : (antiDiagPt m n j k₀).2 = (j • (1 : Fin n)) := by
    rw [antiDiagPt_snd, add_zsmul, ← hk₀_eq, (zsmul_one_eq_iff x 0).mpr hxn, zero_zsmul, add_zero,
      natCast_zsmul]
  rw [mem_rectSet_iff, h1, h2, nsmul_one_val, Nat.mod_eq_of_lt (by omega),
    nsmul_one_val, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, hj⟩

private lemma exists_cycleCover_and_travelUpCount_of_wuCycleCoverCond
    {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n) (hwu : WuCycleCoverCond m n a b) :
    ∃ H : Digraph ↥((rectSet m n a b)ᶜ),
      (puncturedTorus m n a b).IsVertexDisjointCycleCover H ∧
      (travelUpCount H : ℤ) = (b : ℤ) * crtRep m n (-(a : ℤ)) 0 := by
  classical
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  rcases wuCycleCoverCond_iff.mp hwu with ⟨hne, hmin⟩
  set x : ℤ := crtRep m n (-(a : ℤ)) 0
  have hx : IsCrtRep m n (-(a : ℤ)) 0 x :=
    isCrtRep_crtRep hm0 hn0 ((crtRepTop_ne_top_iff hm0 hn0).mp hne)
  have hx1 : 1 ≤ x := hx.one_le
  have hmin_x : wuMinTop m n a b = (x : WithTop ℤ) := by
    rw [← hmin, crtRepTop_eq_coe_of_modEq hm0 hn0 hx.modEq]
  obtain ⟨k₀, hk₀_eq⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ x)
  have hk₀_pos : 0 < k₀ := by lia
  let U : Finset (Fin m × Fin n) := (range b ×ˢ range k₀).image (fun p ↦ antiDiagPt m n p.1 p.2)
  have hU_mem_iff : ∀ u : Fin m × Fin n, u ∈ U ↔ ∃ j < b, ∃ k < k₀, antiDiagPt m n j k = u := by
    intro u; simp only [U, mem_image, mem_product, mem_range, Prod.exists]
    exact ⟨fun ⟨j, k, ⟨hj, hk⟩, h⟩ ↦ ⟨j, hj, k, hk, h⟩, fun ⟨j, hj, k, hk, h⟩ ↦ ⟨j, k, ⟨hj, hk⟩, h⟩⟩
  have hU_notMem : ∀ {u : Fin m × Fin n}, u ∈ U → u ∉ rectSet m n a b := fun hu ↦ by
    obtain ⟨j, hj, k, hk, rfl⟩ := (hU_mem_iff _).mp hu
    simpa using antiDiagPt_shift_notMem (j := j) (k := k) (s := 0) ha1 ham hb1 hbn hmin_x
      hx.le_lcm hx.modEq_left hx.modEq_right hj (by lia) (by decide)
  have hU_up_notMem : ∀ {u : Fin m × Fin n}, u ∈ U → u + (0, 1) ∉ rectSet m n a b := fun hu ↦ by
    obtain ⟨j, hj, k, hk, rfl⟩ := (hU_mem_iff _).mp hu
    simpa using antiDiagPt_shift_notMem (j := j) (k := k) (s := 1) ha1 ham hb1 hbn hmin_x
      hx.le_lcm hx.modEq_left hx.modEq_right hj (by lia) le_rfl
  have h_right_notMem : ∀ {u : Fin m × Fin n}, u ∉ rectSet m n a b → u ∉ U →
      u + (1, 0) ∉ rectSet m n a b := by
    intro u hu huU hmem; obtain ⟨h1, h2⟩ := mem_rectSet_iff.mp hmem
    have h2' : u.2.val < b := by simpa using h2
    have hu1_ge : a ≤ u.1.val := by_contra fun hlt ↦ hu (mem_rectSet_iff.mpr ⟨by omega, h2'⟩)
    have h1' : (u.1.val + 1) % m < a := by
      simpa [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] using h1
    have hu1_val : u.1.val = m - 1 := by
      have hlt := u.1.isLt
      by_cases hltm : u.1.val + 1 < m <;> [rw [Nat.mod_eq_of_lt hltm] at h1'; skip] <;> omega
    have hu_eq : u = antiDiagPt m n u.2.val 0 := by
      simp only [antiDiagPt, zero_nsmul, sub_zero]
      exact Prod.ext (Fin.ext (by rw [hu1_val, fin_val_neg_one]))
        (by rw [natCast_zsmul, nsmul_one_eq_self])
    exact huU ((hU_mem_iff u).mpr ⟨u.2.val, h2', 0, hk₀_pos, hu_eq.symm⟩)
  let f : ↥((rectSet m n a b)ᶜ) → ↥((rectSet m n a b)ᶜ) := fun w ↦
    if hw : w.1 ∈ U then ⟨w.1 + (0, 1), hU_up_notMem hw⟩ else ⟨w.1 + (1, 0), h_right_notMem w.2 hw⟩
  have hf_step : ∀ {w₁ w₂ : ↥((rectSet m n a b)ᶜ)},
      w₁.1 ∈ U → w₂.1 ∉ U → w₁.1 + (0, 1) = w₂.1 + (1, 0) → False := by
    intro w₁ w₂ h₁ h₂ heq
    obtain ⟨j, hj, k, hk, hjkeq⟩ := (hU_mem_iff w₁.1).mp h₁
    have hw₂_eq : w₂.1 = antiDiagPt m n j (k + 1) := by
      have hsub : w₂.1 = w₁.1 - ((1 : Fin m), (-1 : Fin n)) := eq_sub_of_add_eq <| calc
        w₂.1 + ((1 : Fin m), (-1 : Fin n)) = (w₂.1 + (1, 0)) - (0, 1) := by
          ext <;> simp [sub_eq_add_neg]
        _ = (w₁.1 + (0, 1)) - (0, 1) := by rw [heq]
        _ = w₁.1 := add_sub_cancel_right w₁.1 (0, 1)
      rw [hsub, ← hjkeq]; simp only [antiDiagPt, add_nsmul, one_nsmul, sub_sub]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
    · exact h₂ ((hU_mem_iff w₂.1).mpr ⟨j, hj, k + 1, hk1, hw₂_eq.symm⟩)
    · have hk1' : k + 1 = k₀ := hk1
      rw [hk1'] at hw₂_eq
      exact w₂.2 (hw₂_eq ▸ antiDiagPt_k0_mem ha1 ham hbn hk₀_eq hx.modEq_left hx.modEq_right hj)
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq; by_cases h₁ : w₁.1 ∈ U <;> by_cases h₂ : w₂.1 ∈ U
    · simp only [f, h₁, ↓reduceDIte, h₂, Subtype.mk.injEq, add_left_inj] at heq
      exact Subtype.ext heq
    · simp only [f, h₁, ↓reduceDIte, h₂, Subtype.mk.injEq] at heq
      exact (hf_step h₁ h₂ heq).elim
    · simp only [f, h₁, ↓reduceDIte, h₂, Subtype.mk.injEq] at heq
      exact (hf_step h₂ h₁ heq.symm).elim
    · simp only [f, h₁, ↓reduceDIte, h₂, Subtype.mk.injEq, add_left_inj] at heq
      exact Subtype.ext heq
  let σ : Equiv.Perm ↥((rectSet m n a b)ᶜ) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hσ : (puncturedTorus m n a b).IsOneFactor σ := by
    intro w; rw [puncturedTorus_adj]; change (torus m n).Adj w.1 (f w).1
    by_cases hw : w.1 ∈ U <;> simp only [f, hw, ↓reduceDIte]
    exacts [torus_adj_add_up w.1, torus_adj_add_right w.1]
  let H : Digraph ↥((rectSet m n a b)ᶜ) := ⟨fun u v ↦ σ u = v⟩
  have hH : (puncturedTorus m n a b).IsVertexDisjointCycleCover H := hσ.isVertexDisjointCycleCover
  refine ⟨H, hH, ?_⟩
  have hH' : ((torus m n).induce (rectSet m n a b)ᶜ).IsVertexDisjointCycleCover H :=
    by rwa [← puncturedTorus_def]
  have hU_iff_up : ∀ w : ↥((rectSet m n a b)ᶜ), travelsUp H w ↔ w.1 ∈ U := by
    intro w; by_cases hw : w.1 ∈ U
    · exact iff_of_true ((travelsUp_iff_adj (hU_up_notMem hw)).mpr
        (Subtype.ext (by simp [σ, f, hw]) : σ w = ⟨w.1 + (0, 1), _⟩)) hw
    · have hR : travelsRight H w := (travelsRight_iff_adj (h_right_notMem w.2 hw)).mpr
        (Subtype.ext (by simp [σ, f, hw]) : σ w = ⟨w.1 + (1, 0), _⟩)
      exact iff_of_false (fun hU ↦ not_travelsRight_and_travelsUp (by omega : 2 ≤ m)
        hH' w ⟨hR, hU⟩) hw
  have hcard_up : travelUpCount H = U.card := by
    rw [travelUpCount_eq_card_filter]
    refine card_bij (fun w _ ↦ w.1) (fun w hw ↦ (hU_iff_up w).mp (mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, hU_notMem hu⟩, mem_filter.mpr ⟨mem_univ _, (hU_iff_up _).mpr hu⟩, rfl⟩)
  have hcard_U : U.card = b * k₀ := by
    dsimp only [U]
    rw [card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h ↦ by
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp₁ hp₂
      obtain ⟨hj, hk⟩ := antiDiagPt_inj ha1 ham hb1 hbn hmin_x hx.le_lcm
        hx.modEq_left hx.modEq_right p₁.1 p₁.2 p₂.1 p₂.2 hp₁.1 (by lia) hp₂.1 (by lia) h
      exact Prod.ext hj hk), card_product, card_range, card_range]
  rw [hcard_up, hcard_U, Nat.cast_mul, ← hk₀_eq]

/-- When `1 ≤ a < m`, `1 ≤ b < n`, and `WuCycleCoverCond m n a b` holds, every spanning
vertex-disjoint cycle cover `H` of `puncturedTorus m n a b` has up-travel count
`b * crtRep m n (-a) 0` and right-travel count `m * n - a * b - b * crtRep m n (-a) 0`. -/
theorem travelUpCount_puncturedTorus_of_wuCycleCoverCond {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n) (hwu : WuCycleCoverCond m n a b)
    {H : Digraph ↥((rectSet m n a b)ᶜ)}
    (hH : (puncturedTorus m n a b).IsVertexDisjointCycleCover H) :
    (travelUpCount H : ℤ) = (b : ℤ) * crtRep m n (-(a : ℤ)) 0 ∧
      (travelRightCount H : ℤ) = (m : ℤ) * n - a * b - b * crtRep m n (-(a : ℤ)) 0 := by
  obtain ⟨H₀, hH₀, hup₀⟩ :=
    exists_cycleCover_and_travelUpCount_of_wuCycleCoverCond ha1 ham hb1 hbn hwu
  obtain rfl : H = H₀ := uniqueCycleCover_puncturedTorus (by omega) (by omega) ha1 hb1 hH hH₀
  have hsum : travelRightCount H + travelUpCount H = m * n - a * b := by
    rw [← card_compl_rectSet ham.le hbn.le]
    exact travelRightCount_add_travelUpCount (by omega : 2 ≤ m) (by rwa [puncturedTorus_def] at hH)
  have hsum_z : (travelRightCount H : ℤ) + (travelUpCount H : ℤ) = (m : ℤ) * n - a * b := by
    exact_mod_cast (by rw [hsum, Int.ofNat_sub (Nat.mul_le_mul ham.le hbn.le)]; push_cast; rfl :
      ((travelRightCount H + travelUpCount H : ℕ) : ℤ) = (m : ℤ) * n - a * b)
  exact ⟨hup₀, by lia⟩

private lemma wuCycleCoverCond_of_exists_cycleCover_of_attained {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n)
    (hex : ∃ H : Digraph ↥((rectSet m n a b)ᶜ),
      (puncturedTorus m n a b).IsVertexDisjointCycleCover H)
    {j : ℤ} (hj_ge : -(b : ℤ) ≤ j) (hj_le : j ≤ 0)
    (hatt : crtRepTop m n (-(a : ℤ)) j = wuMinTop m n a b) : WuCycleCoverCond m n a b := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hmin_ne : wuMinTop m n a b ≠ ⊤ := by
    let c : ℕ := min a b
    have hmem : (-(c : ℤ), -(c : ℤ)) ∈ wuBoundaryFinset a b := by
      rw [mem_wuBoundaryFinset]
      rcases le_total a b with hab | hba
      exacts [.inr ⟨by simp [c, hab], by lia, by lia⟩, .inl ⟨by lia, by lia, by simp [c, hba]⟩]
    exact ne_of_lt ((wuMinTop_le_of_mem hmem).trans_lt (WithTop.lt_top_iff_ne_top.mpr
      ((crtRepTop_ne_top_iff hm0 hn0).mpr Int.ModEq.rfl)))
  rcases eq_or_ne j 0 with rfl | hj0
  · exact ⟨hatt ▸ hmin_ne, hatt⟩
  · exfalso; obtain ⟨H, hH⟩ := hex; rw [puncturedTorus_def] at hH
    obtain ⟨j₀, hj₀_eq⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ -j)
    have hj₀_ge : 1 ≤ j₀ := by lia
    have hj₀_le : j₀ ≤ b := by lia
    have hcrt_ne : crtRepTop m n (-(a : ℤ)) (-(j₀ : ℤ)) ≠ ⊤ := by
      rw [← (by lia : j = -(j₀ : ℤ)), hatt]; exact hmin_ne
    set M : ℤ := crtRep m n (-(a : ℤ)) (-(j₀ : ℤ))
    have hM : IsCrtRep m n (-(a : ℤ)) (-(j₀ : ℤ)) M :=
      isCrtRep_crtRep hm0 hn0 ((crtRepTop_ne_top_iff hm0 hn0).mp hcrt_ne)
    have hM1 : 1 ≤ M := hM.one_le
    have hmin_M : wuMinTop m n a b = (M : WithTop ℤ) := by
      rw [← hatt, (by lia : j = -(j₀ : ℤ)), crtRepTop_eq_coe_of_modEq hm0 hn0 hM.modEq]
    obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ M)
    have hk1 : 1 ≤ k := by lia
    let w : Fin m × Fin n := ((-1 : Fin m), ((j₀ - 1 : ℕ) : ℤ) • (1 : Fin n))
    have hw_notMem : w ∉ rectSet m n a b := fun h ↦ fin_neg_one_not_lt ham (mem_rectSet_iff.mp h).1
    have hw_up : travelsUp H ⟨w, hw_notMem⟩ := by
      rw [travelsUp_iff_not_travelsRight (by omega : 2 ≤ m) hH]; intro hR
      refine hR.mem (mem_rectSet_iff.mpr ?_)
      have h1 : (w + (1, 0)).1.val = 0 := by simp [w]
      have h2 : (w + (1, 0)).2.val = j₀ - 1 := by
        simp only [w, Prod.snd_add, add_zero, natCast_zsmul, nsmul_one_val]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; exact ⟨by omega, by omega⟩
    have hup_congr : ∀ {u v : Fin m × Fin n} (_ : u = v)
        {hu : u ∉ rectSet m n a b} {hv : v ∉ rectSet m n a b},
        travelsUp H ⟨u, hu⟩ → travelsUp H ⟨v, hv⟩ := by rintro u v rfl hu hv h; exact h
    have hup_all : ∀ t : ℕ, t ≤ k → ∃ ht : w - t • ((1 : Fin m), (-1 : Fin n)) ∉ rectSet m n a b,
        travelsUp H ⟨w - t • ((1 : Fin m), (-1 : Fin n)), ht⟩ := by
      by_contra hnot; push Not at hnot
      have hex_t : ∃ t : ℕ, t ≤ k ∧ w - t • ((1 : Fin m), (-1 : Fin n)) ∈ rectSet m n a b := by
        by_contra hall; push Not at hall
        have hrec : ∀ t : ℕ, (ht : t ≤ k) → travelsUp H
            ⟨w - t • ((1 : Fin m), (-1 : Fin n)), hall t ht⟩ := by
          intro t; induction t with
          | zero => intro _; exact hup_congr (by simp) hw_up
          | succ t ih =>
            intro ht
            have hstep : (w - t • ((1 : Fin m), (-1 : Fin n))) - (1, -1) =
                w - (t + 1) • ((1 : Fin m), (-1 : Fin n)) := by
              rw [add_nsmul, one_nsmul, sub_add_eq_sub_sub]
            exact hup_congr hstep (arcForcing_up (by omega) (by omega) hH (hall t (by omega))
              (ih (by omega)) (hstep ▸ hall (t + 1) ht))
        obtain ⟨t, htk, hbad⟩ := hnot; exact hbad (hall t htk) (hrec t htk)
      obtain ⟨t, htk, hmem⟩ := hex_t
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact hw_notMem (by simpa using hmem)
      · obtain ⟨hi₁, hj₁⟩ := mem_rectSet_iff.mp hmem
        have hwt_eq : w - t • ((1 : Fin m), (-1 : Fin n)) = antiDiagPt m n (j₀ - 1) t := rfl
        have htm := hwt_eq ▸ antiDiagPt_fst_modEq (j₀ - 1) t
        have htn' : (t : ℤ) ≡ ((w - t • ((1 : Fin m), (-1 : Fin n))).2.val : ℤ) -
            (j₀ : ℤ) + 1 [ZMOD (n : ℤ)] := by
          have htn := hwt_eq ▸ antiDiagPt_snd_modEq (j₀ - 1) t
          have hcast : ((j₀ - 1 : ℕ) : ℤ) = (j₀ : ℤ) - 1 := by lia
          simpa [hcast, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htn
        have htk_lt : (t : ℤ) < M := by
          by_contra hge
          have h0 : -(j₀ : ℤ) ≡ ((w - t • ((1 : Fin m), (-1 : Fin n))).2.val : ℤ) -
              (j₀ : ℤ) + 1 [ZMOD (n : ℤ)] :=
            hM.modEq_right.symm.trans ((by lia : (t : ℤ) = M) ▸ htn')
          have hdvd : (n : ℤ) ∣ (((w - t • ((1 : Fin m), (-1 : Fin n))).2.val : ℤ) + 1) := by
            have hd := Int.modEq_iff_dvd.mp h0
            rwa [show ((w - t • ((1 : Fin m), (-1 : Fin n))).2.val : ℤ) - (j₀ : ℤ) + 1 -
              -(j₀ : ℤ) = ((w - t • ((1 : Fin m), (-1 : Fin n))).2.val : ℤ) + 1 by ring] at hd
          have hle := Int.le_of_dvd (by lia) hdvd; lia
        exact puncturedBox_contradiction j₀ ha1 ham hb1 hbn hmin_M hM.le_lcm
          hM.modEq_left hM.modEq_right (by lia) htk_lt
          (by lia) (by lia) (by lia) (by lia) (fun h ↦ by lia) htm htn'
    obtain ⟨hk_notMem, hk_up⟩ := hup_all k le_rfl
    have hwk1 : (w - k • ((1 : Fin m), (-1 : Fin n))).1 = ((a - 1 : ℕ) • (1 : Fin m)) := by
      have hfst : (w - k • ((1 : Fin m), (-1 : Fin n))).1 =
          (-1 : ℤ) • (1 : Fin m) - (k : ℤ) • (1 : Fin m) := by simp [w, natCast_zsmul]
      rw [hfst, ← hk_eq, (zsmul_one_eq_iff M (-(a : ℤ))).mpr hM.modEq_left, sub_eq_add_neg,
        ← neg_zsmul, ← add_zsmul, show (-1 : ℤ) + -(-(a : ℤ)) = ((a - 1 : ℕ) : ℤ) by lia,
        natCast_zsmul]
    have hwk2 : (w - k • ((1 : Fin m), (-1 : Fin n))).2 = (-1 : Fin n) := by
      have hsnd : (w - k • ((1 : Fin m), (-1 : Fin n))).2 =
          ((j₀ - 1 : ℕ) : ℤ) • (1 : Fin n) + (k : ℤ) • (1 : Fin n) := by
        simp [w, sub_eq_add_neg, natCast_zsmul]
      rw [hsnd, ← hk_eq, (zsmul_one_eq_iff M (-(j₀ : ℤ))).mpr hM.modEq_right, ← add_zsmul,
        show ((j₀ - 1 : ℕ) : ℤ) + -(j₀ : ℤ) = -1 by lia, neg_zsmul, one_zsmul]
    refine hk_up.mem (mem_rectSet_iff.mpr ?_)
    rw [Prod.fst_add, Prod.snd_add, hwk1, hwk2]
    have hf0 : (((a - 1 : ℕ) • (1 : Fin m) + 0).val) = a - 1 := by
      rw [add_zero, nsmul_one_val, Nat.mod_eq_of_lt (by omega)]
    have hs0 : (((-1 : Fin n) + 1).val) = 0 := by simp
    rw [hf0, hs0]; exact ⟨by omega, by omega⟩

/-- **General Cycle-Cover Existence Theorem**: For `1 ≤ a < m` and `1 ≤ b < n`,
`puncturedTorus m n a b` has a spanning vertex-disjoint cycle cover if and only if
`WuCycleCoverCond m n a b ∨ WuCycleCoverCond n m b a`. -/
theorem exists_cycleCover_puncturedTorus_iff {m n a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n) :
    (∃ H : Digraph ↥((rectSet m n a b)ᶜ),
      (puncturedTorus m n a b).IsVertexDisjointCycleCover H) ↔
      WuCycleCoverCond m n a b ∨ WuCycleCoverCond n m b a := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  constructor
  · intro hex
    have hne : (wuBoundaryFinset a b).Nonempty :=
      ⟨(-(a : ℤ), -(b : ℤ)), mem_wuBoundaryFinset.mpr (.inl ⟨le_rfl, by lia, rfl⟩)⟩
    obtain ⟨⟨i, j⟩, hp, hatt⟩ :=
      Finset.exists_mem_eq_inf (wuBoundaryFinset a b) hne (fun q ↦ crtRepTop m n q.1 q.2)
    rw [← wuMinTop_def] at hatt; have hatt' : crtRepTop m n i j = wuMinTop m n a b := hatt.symm
    rw [mem_wuBoundaryFinset] at hp
    rcases hp with ⟨hi_lo, hi_hi, rfl⟩ | ⟨rfl, hj_lo, hj_hi⟩
    · refine .inr (wuCycleCoverCond_of_exists_cycleCover_of_attained hb1 hbn ha1 ham
        (((puncturedTorusCommIso m n a b).exists_isVertexDisjointCycleCover_iff).mp hex)
        hi_lo hi_hi ?_)
      rw [crtRepTop_swap, hatt', wuMinTop_swap]
    · exact .inl (wuCycleCoverCond_of_exists_cycleCover_of_attained ha1 ham hb1 hbn hex
        hj_lo hj_hi hatt')
  · rintro (hwu | hwu)
    · obtain ⟨H, hH, _⟩ :=
        exists_cycleCover_and_travelUpCount_of_wuCycleCoverCond ha1 ham hb1 hbn hwu
      exact ⟨H, hH⟩
    · obtain ⟨H', hH', _⟩ :=
        exists_cycleCover_and_travelUpCount_of_wuCycleCoverCond hb1 hbn ha1 ham hwu
      exact ((puncturedTorusCommIso m n a b).exists_isVertexDisjointCycleCover_iff).mpr
        ⟨H', hH'⟩

end GeneralCycleCover

/-! ### General Wu Theorem 2.3 and boundary counterexample -/

section WuTheorem

private lemma hasDirectedHamiltonCycle_cycleCover_iff_wuArithCond
    {m n a b : ℕ} [NeZero m] [NeZero n]
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n)
    (hwu : WuCycleCoverCond m n a b) {H : Digraph ↥((rectSet m n a b)ᶜ)}
    (hH : (puncturedTorus m n a b).IsVertexDisjointCycleCover H) :
    H.HasDirectedHamiltonCycle ↔ WuArithCond m n a b := by
  have hS_ne : ((rectSet m n a b)ᶜ : Set (Fin m × Fin n)).Nonempty :=
    ⟨((-1 : Fin m), (0 : Fin n)), fun h ↦ fin_neg_one_not_lt ham (mem_rectSet_iff.mp h).1⟩
  have hham := hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one
    (by omega : 2 ≤ m) (by omega : 2 ≤ n) hS_ne (by rwa [puncturedTorus_def] at hH)
  obtain ⟨hup, hright⟩ := travelUpCount_puncturedTorus_of_wuCycleCoverCond ha1 ham hb1 hbn hwu hH
  obtain ⟨_, hdiv_m, _, hdiv_n⟩ := crtRep_neg_nat_zero_quot ha1 ham (by omega : 1 ≤ n) hwu.1
  have hgcd_eq :
      Nat.gcd (travelRightCount H / m) (travelUpCount H / n) =
        Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (m : ℤ)))
          ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) := by
    rw [← Int.gcd_natCast_natCast, Int.natCast_ediv, Int.natCast_ediv, hright, hup, hdiv_m, hdiv_n]
  rw [hham, hgcd_eq, wuArithCond_iff]
  exact ⟨fun h ↦ ⟨hwu.1, hwu.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- **Wu's Rectangle-Deletion Theorem (Theorem 2.3)**: For `1 ≤ a < m` and
`1 ≤ b < n`, `puncturedTorus m n a b` has a directed Hamilton cycle if and only if
`WuArithCond m n a b ∨ WuArithCond n m b a`. -/
theorem wuRectangleTheorem {m n a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n) :
    (puncturedTorus m n a b).HasDirectedHamiltonCycle ↔
      WuArithCond m n a b ∨ WuArithCond n m b a := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  rw [Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover]
  constructor
  · rintro ⟨H, hH, hH_ham⟩
    rcases (exists_cycleCover_puncturedTorus_iff ha1 ham hb1 hbn).mp ⟨H, hH⟩ with hwu | hwu
    · exact .inl ((hasDirectedHamiltonCycle_cycleCover_iff_wuArithCond
        ha1 ham hb1 hbn hwu hH).mp hH_ham)
    · let φ := puncturedTorusCommIso m n a b
      let H' : Digraph ↥((rectSet n m b a)ᶜ) := ⟨fun x y ↦ H.Adj (φ.symm x) (φ.symm y)⟩
      have hH_iso : ∀ u v : ↥((rectSet m n a b)ᶜ), H.Adj u v ↔ H'.Adj (φ u) (φ v) :=
        fun u v ↦ by simp [H']
      have hH' := (φ.isVertexDisjointCycleCover_iff hH_iso).mp hH
      let ψ : H.Iso H' := { toEquiv := φ.toEquiv, map_rel_iff' := fun {u v} ↦ (hH_iso u v).symm }
      exact .inr ((hasDirectedHamiltonCycle_cycleCover_iff_wuArithCond
        hb1 hbn ha1 ham hwu hH').mp (ψ.hasDirectedHamiltonCycle_iff.mp hH_ham))
  · rintro (hwu | hwu)
    · rw [wuArithCond_iff] at hwu
      obtain ⟨H, hH⟩ :=
        (exists_cycleCover_puncturedTorus_iff ha1 ham hb1 hbn).mpr (.inl ⟨hwu.1, hwu.2.1⟩)
      exact ⟨H, hH, (hasDirectedHamiltonCycle_cycleCover_iff_wuArithCond
        ha1 ham hb1 hbn ⟨hwu.1, hwu.2.1⟩ hH).mpr (wuArithCond_iff.mpr hwu)⟩
    · rw [wuArithCond_iff] at hwu
      obtain ⟨H', hH'⟩ :=
        (exists_cycleCover_puncturedTorus_iff hb1 hbn ha1 ham).mpr (.inl ⟨hwu.1, hwu.2.1⟩)
      exact Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover.mp
        ((hasDirectedHamiltonCycle_puncturedTorus_comm m n a b).mpr
          (Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover.mpr
            ⟨H', hH', (hasDirectedHamiltonCycle_cycleCover_iff_wuArithCond
              hb1 hbn ha1 ham ⟨hwu.1, hwu.2.1⟩ hH').mpr (wuArithCond_iff.mpr hwu)⟩))

/-- Real-floor form of Wu's Rectangle-Deletion Theorem. -/
theorem wuRectangleTheorem_floor {m n a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n) :
    (puncturedTorus m n a b).HasDirectedHamiltonCycle ↔
      WuFloorCond m n a b ∨ WuFloorCond n m b a := by
  rw [wuRectangleTheorem ha1 ham hb1 hbn, wuArithCond_iff_wuFloorCond,
    wuArithCond_iff_wuFloorCond]

/-- Boundary counterexample showing `a < m` is essential in `wuRectangleTheorem`:
`puncturedTorus 3 3 3 2` has a directed Hamilton cycle `[(0, 2), (1, 2), (2, 2)]`,
yet neither `WuArithCond 3 3 3 2` nor `WuArithCond 3 3 2 3` holds. -/
theorem counterexample_wuRectangleTheorem_boundary :
    (puncturedTorus 3 3 3 2).HasDirectedHamiltonCycle ∧
      ¬ WuArithCond 3 3 3 2 ∧ ¬ WuArithCond 3 3 2 3 := by
  refine ⟨?_, not_wuArithCond_three_three_three_two⟩
  let C : List ↥((rectSet 3 3 3 2)ᶜ) :=
    [⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩, ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩,
     ⟨((2 : Fin 3), (2 : Fin 3)), by decide⟩]
  have hC : (puncturedTorus 3 3 3 2).IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true,
        puncturedTorus_adj, torus_adj_iff_add]; decide
    · simp only [C, List.head_cons, puncturedTorus_adj, torus_adj_iff_add]; decide
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by decide)

end WuTheorem

/-! ### Lemma 4.5, travel-count dichotomy, counterexample & Section 3 -/

section SpanIffAndSection3

private lemma crtRep_neg_two_ne_zero_neg_two_of_le {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hdvd : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2) : crtRep m n (-2) 0 ≠ crtRep m n 0 (-2) := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hmod20 : (-2 : ℤ) ≡ 0 [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.dvd_neg.mpr hdvd)
  have hx := isCrtRep_crtRep hm0 hn0 hmod20; have hy := isCrtRep_crtRep hm0 hn0 hmod20.symm
  intro heq
  have hd : (m : ℤ) ∣ 2 :=
    Int.dvd_neg.mp (Int.modEq_iff_dvd.mp (hy.modEq_left.symm.trans (heq ▸ hx.modEq_left)))
  have hle := Int.le_of_dvd (by decide) hd; lia

private lemma wuCycleCoverCond_two_two_imp {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hwu : WuCycleCoverCond m n 2 2) : SpanCycleCoverCond m n := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  rcases wuCycleCoverCond_iff.mp hwu with ⟨hne, hmin⟩
  rcases (crtRepTop_neg_two_ne_top_iff hm hn).mp (by simpa using hne) with h1 | h2
  · rw [spanCycleCoverCond_iff_gcd hm hn]
    refine .inl ⟨h1, ?_⟩
    have hgcd1 : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast, h1]
    have hle_pt : ∀ i j : ℤ, (i, j) ∈ wuBoundaryFinset 2 2 →
        crtRep m n (-2) 0 ≤ crtRep m n i j := fun i j hij ↦ by
      have htop : crtRepTop m n (-2) 0 ≤ crtRepTop m n i j :=
        (by simpa using hmin : crtRepTop m n (-2) 0 = wuMinTop m n 2 2) ▸ wuMinTop_le_of_mem hij
      rwa [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1,
        crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1, WithTop.coe_le_coe] at htop
    have hle1 := hle_pt (-2) (-1) (by simp)
    have hsh1 := crtRep_neg_two_neg_one (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
    have hle2 := hle_pt (-1) (-2) (by simp)
    have hsh2 := crtRep_neg_one_neg_two (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
    exact lt_of_le_of_lt (min_le_left _ _) (lt_min (by lia) (by lia))
  · exact (spanCycleCoverCond_iff_gcd hm hn).mpr (.inr h2)

private lemma wuCycleCoverCond_two_two_of_lt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hsp : SpanCycleCoverCond m n) (hlt : crtRep m n (-2) 0 < crtRep m n 0 (-2)) :
    WuCycleCoverCond m n 2 2 := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  rcases spanCycleCoverCond_iff.mp hsp with ⟨hne20, hne02, _⟩
  refine ⟨by simpa using hne20, le_antisymm ?_ (wuMinTop_le_of_mem (p := (-(2 : ℕ), 0)) (by simp))⟩
  rw [le_wuMinTop_iff]; rintro ⟨i, j⟩ hij
  have hmod20 := (crtRepTop_ne_top_iff hm0 hn0).mp hne20
  have hmod02 := (crtRepTop_ne_top_iff hm0 hn0).mp hne02
  have hdvd2 : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2 :=
    Int.dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp hmod20.symm)
  have hc20 : crtRepTop m n (-(2 : ℕ)) 0 = (crtRep m n (-2) 0 : WithTop ℤ) := by
    simpa using crtRepTop_eq_coe_of_modEq hm0 hn0 hmod20
  have hc02 : crtRepTop m n 0 (-2) = (crtRep m n 0 (-2) : WithTop ℤ) :=
    crtRepTop_eq_coe_of_modEq hm0 hn0 hmod02
  have hmL : (3 : ℤ) ≤ (Int.lcm (m : ℤ) (n : ℤ) : ℤ) := by
    have hpos : (0 : ℤ) < (Int.lcm (m : ℤ) (n : ℤ) : ℤ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    exact (by lia : (3 : ℤ) ≤ m).trans (Int.le_of_dvd hpos (Int.coe_lcm_dvd_iff.mp dvd_rfl).1)
  have hc22_val := crtRep_neg_self (m := (m : ℤ)) (n := (n : ℤ)) (k := 2) hm0 hn0 (by lia) (by lia)
  have hsum := crtRep_neg_two_add_neg_two (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hdvd2
  have hy1 : 1 ≤ crtRep m n 0 (-2) := (isCrtRep_crtRep hm0 hn0 hmod02).one_le
  have hc22 : crtRepTop m n (-2) (-2) = (crtRep m n (-2) (-2) : WithTop ℤ) :=
    crtRepTop_eq_coe_of_modEq hm0 hn0 Int.ModEq.rfl
  rw [hc20]; rw [mem_wuBoundaryFinset] at hij
  rcases hij with ⟨hi1, hi2, hj⟩ | ⟨hi, hj1, hj2⟩
  · have hj' : j = -2 := by simpa using hj
    subst hj'; rcases (by lia : i = -2 ∨ i = -1 ∨ i = 0) with rfl | rfl | rfl
    · rw [hc22, WithTop.coe_le_coe]; lia
    · rcases (spanCycleCoverCond_iff_gcd hm hn).mp hsp with ⟨h1, hmin_lt⟩ | h2
      · have hgcd1 : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast, h1]
        have hsh := crtRep_neg_one_neg_two (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
        rw [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1, WithTop.coe_le_coe]
        rw [min_eq_left hlt.le] at hmin_lt; have hlt_01 := (lt_min_iff.mp hmin_lt).1; lia
      · rw [show crtRepTop m n (-1) (-2) = ⊤ from by_contra fun hne ↦ absurd
          ((Int.gcd_natCast_natCast m n ▸ h2) ▸ (crtRepTop_ne_top_iff hm0 hn0).mp hne) (by decide)]
        exact le_top
    · rw [hc02, WithTop.coe_le_coe]; exact hlt.le
  · have hi' : i = -2 := by simpa using hi
    subst hi'; rcases (by lia : j = -2 ∨ j = -1 ∨ j = 0) with rfl | rfl | rfl
    · rw [hc22, WithTop.coe_le_coe]; lia
    · rcases (spanCycleCoverCond_iff_gcd hm hn).mp hsp with ⟨h1, hmin_lt⟩ | h2
      · have hgcd1 : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast, h1]
        have hsh := crtRep_neg_two_neg_one (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
        rw [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1, WithTop.coe_le_coe]
        rw [min_eq_left hlt.le] at hmin_lt; have hlt_10 := (lt_min_iff.mp hmin_lt).2; lia
      · rw [show crtRepTop m n (-2) (-1) = ⊤ from by_contra fun hne ↦ absurd
          ((Int.gcd_natCast_natCast m n ▸ h2) ▸ (crtRepTop_ne_top_iff hm0 hn0).mp hne) (by decide)]
        exact le_top
    · rw [show crtRepTop (m : ℤ) (n : ℤ) (-2) 0 = (crtRep m n (-2) 0 : WithTop ℤ) by
        simpa using hc20]

private lemma wuCycleCoverCond_two_two_or_swap_iff_spanCycleCoverCond {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (WuCycleCoverCond m n 2 2 ∨ WuCycleCoverCond n m 2 2) ↔ SpanCycleCoverCond m n := by
  refine ⟨fun h ↦ h.elim (wuCycleCoverCond_two_two_imp hm hn)
    (fun h' ↦ (spanCycleCoverCond_comm m n).mpr (wuCycleCoverCond_two_two_imp hn hm h')),
    fun hsp ↦ ?_⟩
  have hmod20 := (crtRepTop_ne_top_iff (by lia : (m : ℤ) ≠ 0) (by lia : (n : ℤ) ≠ 0)).mp
    (spanCycleCoverCond_iff.mp hsp).1
  have hdvd2 : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2 :=
    Int.dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp hmod20.symm)
  rcases lt_or_gt_of_ne (crtRep_neg_two_ne_zero_neg_two_of_le hm hn hdvd2) with hlt | hgt
  · exact .inl (wuCycleCoverCond_two_two_of_lt hm hn hsp hlt)
  · refine .inr (wuCycleCoverCond_two_two_of_lt hn hm ((spanCycleCoverCond_comm m n).mp hsp) ?_)
    rwa [crtRep_swap m n 0 (-2), crtRep_swap m n (-2) 0]

/-- **Lemma 4.5 — Existence Part**: For `3 ≤ m` and `3 ≤ n`,
`puncturedTorus m n 2 2` has a spanning vertex-disjoint cycle cover if and only if
`SpanCycleCoverCond m n`. -/
theorem exists_cycleCover_puncturedTorus_two_two_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (∃ H : Digraph ↥((rectSet m n 2 2)ᶜ),
      (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H) ↔ SpanCycleCoverCond m n :=
  (exists_cycleCover_puncturedTorus_iff (by decide) (by omega) (by decide) (by omega)).trans
    (wuCycleCoverCond_two_two_or_swap_iff_spanCycleCoverCond hm hn)

/-- When `3 ≤ m`, `3 ≤ n`, `(puncturedTorus m n 2 2).IsVertexDisjointCycleCover H`, and
`crtRep m n 0 (-2) < crtRep m n (-2) 0`, `travelRightCount H = 2 * crtRep m n 0 (-2)` and
`travelUpCount H = m * n - 4 - 2 * crtRep m n 0 (-2)`. -/
theorem travelCount_puncturedTorus_two_two_of_lt {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H)
    (hlt : crtRep m n 0 (-2) < crtRep m n (-2) 0) :
    (travelRightCount H : ℤ) = 2 * crtRep m n 0 (-2) ∧
      (travelUpCount H : ℤ) = (m : ℤ) * n - 4 - 2 * crtRep m n 0 (-2) := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hsp : SpanCycleCoverCond m n :=
    (exists_cycleCover_puncturedTorus_two_two_iff hm hn).mp ⟨H, hH⟩
  rcases (exists_cycleCover_puncturedTorus_iff
      (by decide : 1 ≤ 2) (by omega : 2 < m) (by decide : 1 ≤ 2) (by omega : 2 < n)).mp
      ⟨H, hH⟩ with hwu | hwu
  · exfalso
    have hmod02 := (crtRepTop_ne_top_iff hm0 hn0).mp (spanCycleCoverCond_iff.mp hsp).2.1
    have hmod20 := (crtRepTop_ne_top_iff hm0 hn0).mp (spanCycleCoverCond_iff.mp hsp).1
    have hle : crtRepTop m n (-2) 0 ≤ crtRepTop m n 0 (-2) :=
      (by simpa using hwu.2 : crtRepTop m n (-2) 0 = wuMinTop m n 2 2) ▸
        wuMinTop_le_of_mem (p := (0, -2)) (by simp)
    rw [crtRepTop_eq_coe_of_modEq hm0 hn0 hmod20, crtRepTop_eq_coe_of_modEq hm0 hn0 hmod02,
      WithTop.coe_le_coe] at hle; lia
  · let φ := puncturedTorusCommIso m n 2 2
    let H' : Digraph ↥((rectSet n m 2 2)ᶜ) := ⟨fun x y ↦ H.Adj (φ.symm x) (φ.symm y)⟩
    have hH_iso : ∀ u v : ↥((rectSet m n 2 2)ᶜ), H.Adj u v ↔ H'.Adj (φ u) (φ v) :=
      fun u v ↦ by simp [H']
    have hH' := (φ.isVertexDisjointCycleCover_iff hH_iso).mp hH
    obtain ⟨hup', hright'⟩ := travelUpCount_puncturedTorus_of_wuCycleCoverCond
      (by decide) (by omega) (by decide) (by omega) hwu hH'
    rw [travelUpCount_puncturedTorusCommIso hH_iso, crtRep_swap] at hup'
    rw [travelRightCount_puncturedTorusCommIso hH_iso, crtRep_swap] at hright'
    refine ⟨by simpa using hup', ?_⟩
    rw [show ((m : ℤ) * (n : ℤ) - 4 - 2 * crtRep m n 0 (-2)) =
      (n : ℤ) * (m : ℤ) - ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) -
        ((2 : ℕ) : ℤ) * crtRep m n 0 (-2) by push_cast; ring]
    exact hright'

/-- **Sharp Travel-Count Dichotomy for `puncturedTorus m n 2 2` (`3 ≤ m, 3 ≤ n`)**:
For any spanning vertex-disjoint cycle cover `H` of `puncturedTorus m n 2 2`, either
`crtRep m n 0 (-2) < crtRep m n (-2) 0` and `travelRightCount H = 2 * crtRep m n 0 (-2)`, or
`crtRep m n (-2) 0 < crtRep m n 0 (-2)` and `travelUpCount H = 2 * crtRep m n (-2) 0`. -/
theorem travelCount_puncturedTorus_two_two {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H) :
    (crtRep m n 0 (-2) < crtRep m n (-2) 0 ∧
      (travelRightCount H : ℤ) = 2 * crtRep m n 0 (-2) ∧
      (travelUpCount H : ℤ) = (m : ℤ) * n - 4 - 2 * crtRep m n 0 (-2)) ∨
    (crtRep m n (-2) 0 < crtRep m n 0 (-2) ∧
      (travelUpCount H : ℤ) = 2 * crtRep m n (-2) 0 ∧
      (travelRightCount H : ℤ) = (m : ℤ) * n - 4 - 2 * crtRep m n (-2) 0) := by
  have hsp : SpanCycleCoverCond m n :=
    (exists_cycleCover_puncturedTorus_two_two_iff hm hn).mp ⟨H, hH⟩
  have hmod20 := (crtRepTop_ne_top_iff (by lia : (m : ℤ) ≠ 0) (by lia : (n : ℤ) ≠ 0)).mp
    (spanCycleCoverCond_iff.mp hsp).1
  have hdvd2 : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2 :=
    Int.dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp hmod20.symm)
  rcases lt_or_gt_of_ne (crtRep_neg_two_ne_zero_neg_two_of_le hm hn hdvd2) with hlt | hgt
  · have hwu : WuCycleCoverCond m n 2 2 := wuCycleCoverCond_two_two_of_lt hm hn hsp hlt
    obtain ⟨hup, hright⟩ := travelUpCount_puncturedTorus_of_wuCycleCoverCond
      (by decide) (by omega) (by decide) (by omega) hwu hH
    refine .inr ⟨hlt, by simpa using hup, ?_⟩
    rw [show ((m : ℤ) * (n : ℤ) - 4 - 2 * crtRep m n (-2) 0) =
      (m : ℤ) * (n : ℤ) - ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) -
        ((2 : ℕ) : ℤ) * crtRep m n (-(2 : ℕ)) 0 by push_cast; ring]
    exact hright
  · exact .inl ⟨hgt, travelCount_puncturedTorus_two_two_of_lt hm hn hH hgt⟩

private lemma crtRep_val_of_rem {m n i j a : ℤ}
    (h : m ≠ 0 ∧ n ≠ 0 ∧ a % m = i % m ∧ a % n = j % n ∧ 1 ≤ a ∧ a ≤ (Int.lcm m n : ℤ)) :
    crtRep m n i j = a :=
  crtRep_eq_of_isCrtRep h.1 h.2.1 (isCrtRep_iff.mpr ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)

/-- **Counterexample to the final sentence of Lemma 4.5 at `(m, n) = (5, 3)`**:
`PushedArithCond 5 3` holds and `puncturedTorus 5 3 2 2` has a unique cycle cover `H`, yet
`travelRightCount H = 5 ≠ 6 = 2 * min (crtRep 5 3 (-2) 0) (crtRep 5 3 0 (-2))`. -/
theorem counterexample_spanIff_travelRightCount :
    3 ≤ 5 ∧ 3 ≤ 3 ∧ PushedArithCond 5 3 ∧
      ∃ H : Digraph ↥((rectSet 5 3 2 2)ᶜ),
        (puncturedTorus 5 3 2 2).IsVertexDisjointCycleCover H ∧
        (travelRightCount H : ℤ) ≠ 2 * min (crtRep 5 3 (-2) 0) (crtRep 5 3 0 (-2)) := by
  have h20 : crtRep (5 : ℕ) (3 : ℕ) (-2) 0 = 3 := crtRep_val_of_rem (by decide)
  have h02 : crtRep (5 : ℕ) (3 : ℕ) 0 (-2) = 10 := crtRep_val_of_rem (by decide)
  have hsp : SpanCycleCoverCond 5 3 := by
    have h01 : crtRep (5 : ℕ) (3 : ℕ) 0 (-1) = 5 := crtRep_val_of_rem (by decide)
    have h10 : crtRep (5 : ℕ) (3 : ℕ) (-1) 0 = 9 := crtRep_val_of_rem (by decide)
    rw [spanCycleCoverCond_iff_gcd (by decide) (by decide), h20, h02, h01, h10]; decide
  obtain ⟨H, hH⟩ := (exists_cycleCover_puncturedTorus_two_two_iff (by decide) (by decide)).mpr hsp
  refine ⟨by decide, by decide, (pushedArithCond_comm 5 3).mpr pushedArithCond_three_five, H, hH,
    ?_⟩
  rcases travelCount_puncturedTorus_two_two (by decide) (by decide) hH with ⟨hlt, _, _⟩ | ⟨_, _, hr⟩
  · rw [h20, h02] at hlt; exact absurd hlt (by decide)
  · change (travelRightCount H : ℤ) ≠
      2 * min (crtRep (5 : ℕ) (3 : ℕ) (-2) 0) (crtRep (5 : ℕ) (3 : ℕ) 0 (-2))
    rw [h20] at hr; rw [h20, h02, hr]; decide

/-- **Unconditional Joint Witness for Lemma 4.5 at `(m, n) = (3, 5)`**:
`PushedArithCond 3 5` holds and `puncturedTorus 3 5 2 2` has a cycle cover `H` with
`travelRightCount H = 6 = 2 * min (crtRep 3 5 (-2) 0) (crtRep 3 5 0 (-2))`. -/
theorem nonvacuity_spanIff_two_two :
    3 ≤ 3 ∧ 3 ≤ 5 ∧ PushedArithCond 3 5 ∧
      ∃ H : Digraph ↥((rectSet 3 5 2 2)ᶜ),
        (puncturedTorus 3 5 2 2).IsVertexDisjointCycleCover H ∧
        (travelRightCount H : ℤ) = 2 * min (crtRep 3 5 (-2) 0) (crtRep 3 5 0 (-2)) := by
  have h20 : crtRep (3 : ℕ) (5 : ℕ) (-2) 0 = 10 := crtRep_val_of_rem (by decide)
  have h02 : crtRep (3 : ℕ) (5 : ℕ) 0 (-2) = 3 := crtRep_val_of_rem (by decide)
  have hsp : SpanCycleCoverCond 3 5 := by
    have h01 : crtRep (3 : ℕ) (5 : ℕ) 0 (-1) = 9 := crtRep_val_of_rem (by decide)
    have h10 : crtRep (3 : ℕ) (5 : ℕ) (-1) 0 = 5 := crtRep_val_of_rem (by decide)
    rw [spanCycleCoverCond_iff_gcd (by decide) (by decide), h20, h02, h01, h10]; decide
  obtain ⟨H, hH⟩ := (exists_cycleCover_puncturedTorus_two_two_iff (by decide) (by decide)).mpr hsp
  obtain ⟨hright, _⟩ := travelCount_puncturedTorus_two_two_of_lt (by decide) (by decide) hH
    (by rw [h02, h20]; decide)
  refine ⟨by decide, by decide, pushedArithCond_three_five, H, hH, ?_⟩
  change (travelRightCount H : ℤ) =
    2 * min (crtRep (3 : ℕ) (5 : ℕ) (-2) 0) (crtRep (3 : ℕ) (5 : ℕ) 0 (-2))
  rw [hright, h20, h02]; decide

/-- **Section 3 Derivation**: For `3 ≤ m` and `3 ≤ n`,
`(puncturedTorus m n 2 2).HasDirectedHamiltonCycle ↔ PushedArithCond m n`, derived by
combining `wuRectangleTheorem` at `(a, b) = (2, 2)` with
`wuArithCond_two_two_or_swap_iff_pushedArithCond`. -/
theorem wuThm2_of_wuThm {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (puncturedTorus m n 2 2).HasDirectedHamiltonCycle ↔ PushedArithCond m n :=
  (wuRectangleTheorem (by decide) (by omega) (by decide) (by omega)).trans
    (wuArithCond_two_two_or_swap_iff_pushedArithCond hm hn)

end SpanIffAndSection3

end Papers.arxiv_2204_02391

end
