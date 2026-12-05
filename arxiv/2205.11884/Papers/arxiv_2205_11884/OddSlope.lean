module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, and Shunsuke
Nakamura, "Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games",
arXiv:2205.11884 (v1), https://arxiv.org/abs/2205.11884. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11884.OddSlopeMoves

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# P-Position Characterization for Odd-Slope Three-Dimensional Chocolate-Bar Games

Building on `Papers.arxiv_2205_11884.OddSlopeMoves` (which formalizes Lemma 8,
, for move existence from nonzero Nim-sum positions), this module formalizes
Lemma 9 and Theorem 2 from Section 2 of
Ryohei Miyadera, Hikaru Manabe, and Shunsuke Nakamura, *"Previous Player's Positions of Impartial
Three-Dimensional Chocolate-Bar Games"* (`arXiv:2205.11884v1`) for odd inverse-slope ceilings
`f(x, z) = ⌊(x + z) / (4m + 3)⌋` (`Papers.arxiv_2205_11884.oddSlope m`):

1. **Move stability from zero Nim-sum positions (`y ≤ oddSlope m x z`)**:
   - `oddSlope_forall_xor_ne_zero_cases` and `oddSlope_forall_adj_xor_ne_zero`, proving that from
     any valid position `(x, y, z)` with `x ^^^ y ^^^ z = 0` and `y ≤ oddSlope m x z`, every
     coordinate cut (including height-clamping cuts with `v = oddSlope m u z < y` or
     `v = oddSlope m x w < y`) yields a position with nonzero Nim-sum.
2. **Odd-slope P/N-position characterizations, geometric corollaries, and height-bound analysis**:
   - `oddSlope_isPPosition_iff`, `oddSlope_isNPosition_iff`, and `oddSlope_grundy_eq_zero_iff` on
     `Digraph.chocolateBarDigraph (oddSlope m)` for `y ≤ oddSlope m x z`;
   - `oddSlope_geom_isPPosition_iff_of_le` (`y ≤ oddSlope m x z`) and the unconditional clamped
     formula `oddSlope_geom_isPPosition_iff` (`x ^^^ min (oddSlope m x z) y ^^^ z = 0`) on
     `Digraph.chocolateBarGeomDigraph`;
   - `oddSlope_unbounded_height_counterexample` (`(x, y, z) = (1, 2, 3)` at `m = 0`, `k = 3`),
     `not_forall_oddSlope_unbounded_iff` (refuting the unbounded universal equivalence in both the
     coordinate and geometric models), and `oddSlope_intended_domain_examples` (`(9, 3, 10)`,
     `(14, 3, 10)`, `(4, 3, 7)`, `(13, 6, 7)` at `m = 0`, and `(10, 2, 8)` at `m = 1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2205_11884` (and re-export
`Papers.arxiv_2205_11884.OddSlopeMoves`):
- `oddSlope_forall_xor_ne_zero_cases`
- `oddSlope_forall_adj_xor_ne_zero`
- `oddSlope_isPPosition_iff`
- `oddSlope_isNPosition_iff`
- `oddSlope_grundy_eq_zero_iff`
- `oddSlope_geom_isPPosition_iff_of_le`
- `oddSlope_geom_isPPosition_iff`
- `oddSlope_unbounded_height_counterexample`
- `not_forall_oddSlope_unbounded_iff`
- `oddSlope_intended_domain_examples`

## Source correspondence

Formalizes `mainthai.tex` (`arXiv:2205.11884v1`):
-  (Lemma 8): see `Papers.arxiv_2205_11884.OddSlopeMoves`.
-  (Lemma 9):
  `Papers.arxiv_2205_11884.oddSlope_forall_xor_ne_zero_cases`,
  `Papers.arxiv_2205_11884.oddSlope_forall_adj_xor_ne_zero`.
-  (Theorem 2):
  `Papers.arxiv_2205_11884.oddSlope_isPPosition_iff`,
  `Papers.arxiv_2205_11884.oddSlope_isNPosition_iff`,
  `Papers.arxiv_2205_11884.oddSlope_grundy_eq_zero_iff`,
  `Papers.arxiv_2205_11884.oddSlope_geom_isPPosition_iff_of_le`,
  `Papers.arxiv_2205_11884.oddSlope_geom_isPPosition_iff`,
  `Papers.arxiv_2205_11884.oddSlope_unbounded_height_counterexample`,
  `Papers.arxiv_2205_11884.not_forall_oddSlope_unbounded_iff`,
  `Papers.arxiv_2205_11884.oddSlope_intended_domain_examples`.

## Formalization Notes

In `mainthai.tex`,  omits the height-ceiling
hypothesis `y ≤ f(x, z)` that is explicitly assumed in both supporting lemmas
 and  used in its proof:
- For the raw coordinate criterion `x ⊕ y ⊕ z = 0`, the bound `y ≤ f(x, z)` is required. For
  instance, when `m = 0` (`k = 3`, `f(x, z) = ⌊(x + z) / 3⌋`), the positive-coordinate triple
  `(x, y, z) = (1, 2, 3)` satisfies `1 ⊕ 2 ⊕ 3 = 0` while `y = 2 > 1 = f(1, 3)`, and neither the
  coordinate position `(1, 2, 3)` nor the geometric bar `CB(f, 1, 2, 3)` is a P-position: cutting
  `z` from `3` to `1` truncates the height to `min(2, f(1, 1)) = 0`, reaching the P-position
  `(1, 0, 1)` (`CB(f, 1, 0, 1)`); see
  `Papers.arxiv_2205_11884.oddSlope_unbounded_height_counterexample` and
  `Papers.arxiv_2205_11884.not_forall_oddSlope_unbounded_iff`.
- Because `CB(f, x, y, z)` has column heights `min(f(u, w), y) + 1` and therefore equals
  `CB(f, x, min(f(x, z), y), z)` by monotonicity of `f`, the geometric bar `CB(f, x, y, z)` is a
  P-position unconditionally for all `x, y, z ∈ ℕ` if and only if
  `x ⊕ min(f(x, z), y) ⊕ z = 0`; see `Papers.arxiv_2205_11884.oddSlope_geom_isPPosition_iff`.
-/

public section

namespace Papers.arxiv_2205_11884

open Digraph

/-! ### 1. Move stability from zero Nim-sum positions -/

section ForallXorNeZero

private lemma lt_two_pow_succ_of_le {n x : ℕ} (hx : x ≤ n) : x < 2 ^ (n + 1) := by
  have hpow : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  exact lt_of_le_of_lt (Nat.le_succ_of_le hx) (hpow (n + 1))

private lemma xor_three_swap_xz (x y z : ℕ) : x ^^^ y ^^^ z = z ^^^ y ^^^ x := by
  rw [Nat.xor_comm (x ^^^ y) z, Nat.xor_comm x y, ← Nat.xor_assoc]

private lemma xor_ne_zero_of_lt_eq_oddSlope {m x y z u v : ℕ}
    (hxor : x ^^^ y ^^^ z = 0) (hle : y ≤ oddSlope m x z)
    (hu : u < x) (hv : v < y) (hveq : v = oddSlope m u z) :
    u ^^^ v ^^^ z ≠ 0 := by
  intro huvz
  let n := x + y + z
  have hx : x < 2 ^ (n + 1) := lt_two_pow_succ_of_le (by omega)
  have hy : y < 2 ^ (n + 1) := lt_two_pow_succ_of_le (by omega)
  have hz : z < 2 ^ (n + 1) := lt_two_pow_succ_of_le (by omega)
  have hu_pow : u < 2 ^ (n + 1) := lt_trans hu hx
  have hv_pow : v < 2 ^ (n + 1) := lt_trans hv hy
  obtain ⟨d₁, hd₁, heq₁, hu0, hx1⟩ := exists_high_bitAt_eq_and_bitAt_lt_of_lt hx hu
  obtain ⟨d₂, hd₂, heq₂, hv0, hy1⟩ := exists_high_bitAt_eq_and_bitAt_lt_of_lt hy hv
  have hbits_xyz := (xor_three_eq_zero_iff_bitAt hx hy hz).mp hxor
  have hbits_uvz := (xor_three_eq_zero_iff_bitAt hu_pow hv_pow hz).mp huvz
  have hxy_uv : ∀ i ≤ n, bitAt x i ^^^ bitAt y i = bitAt u i ^^^ bitAt v i := by
    intro i hi
    simpa only [Nat.xor_xor_cancel_right] using
      congrArg (· ^^^ bitAt z i) ((hbits_xyz i hi).trans (hbits_uvz i hi).symm)
  have hd_eq : d₁ = d₂ := by
    rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exfalso
      have h := hxy_uv d₂ hd₂
      rw [heq₁ d₂ hlt hd₂, hy1, hv0] at h
      have h10 : (1 : ℕ) = 0 := by
        simpa only [Nat.xor_xor_cancel_left] using congrArg (bitAt x d₂ ^^^ ·) h
      exact Nat.one_ne_zero h10
    · exact heq
    · exfalso
      have h := hxy_uv d₁ hd₁
      rw [heq₂ d₁ hgt hd₁, hx1, hu0] at h
      have h10 : (1 : ℕ) = 0 := by
        simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ bitAt y d₁) h
      exact Nat.one_ne_zero h10
  subst hd_eq
  have hz0 : bitAt z d₁ = 0 := by
    have h := hbits_uvz d₁ hd₁
    rw [hu0, hv0, Nat.xor_self, Nat.zero_xor] at h
    exact h
  have hsn_nonneg : 0 ≤ shiftedBitSum (4 * m + 3) n n x y z :=
    (le_oddSlope_iff_shiftedBitSum_nonneg hx hy hz).mp hle
  rcases Nat.eq_or_lt_of_le hd₁ with hd_eq_n | hd_lt
  · rw [hd_eq_n] at hx1 hy1 hz0
    have hs0_neg : shiftedBitSum (4 * m + 3) n 0 x y z < 0 := by
      rw [shiftedBitSum_zero, hx1, hy1, hz0]
      have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ n := pow_pos (by decide) n
      have hcoeff : ((1 : ℕ) + (0 : ℕ) - (4 * m + 3 : ℕ) * (1 : ℕ) : ℤ) * (2 : ℤ) ^ n =
          -(4 * (m : ℤ) + 2) * (2 : ℤ) ^ n := by
        push_cast; ring
      rw [hcoeff]
      exact mul_neg_of_neg_of_pos (by omega) hpow_pos
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0] at hs0_neg hsn_nonneg
      omega
    · have hsn_neg := shiftedBitSum_lt_zero_of_lt_of_bitAt hn_pos
        (Nat.sub_zero n ▸ hbits_xyz n le_rfl) hs0_neg
      omega
  · let s := n - d₁ - 1
    have hs : s + 1 ≤ n := by omega
    have hns_sub : n - s - 1 = d₁ := by omega
    have hns1 : n - (s + 1) = d₁ := by omega
    have hs_eq : shiftedBitSum (4 * m + 3) n s u v z = shiftedBitSum (4 * m + 3) n s x y z := by
      refine shiftedBitSum_congr_bits (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hi
        exact heq₁ i (by omega) hi.2
      · rw [Finset.mem_Icc] at hi
        exact heq₂ i (by omega) hi.2
    rcases shiftedBitSum_le_two_mul_or_two_mul_add_two_le_of_bitAt (m := m)
        (hbits_xyz (n - s) (Nat.sub_le n s)) with hle2m | hge2m2
    · have hs1_neg : shiftedBitSum (4 * m + 3) n (s + 1) x y z < 0 :=
        shiftedBitSum_succ_lt_zero_of_le_two_mul hs hle2m
          (.inl ⟨hns_sub.symm ▸ hx1, hns_sub.symm ▸ hy1, hns_sub.symm ▸ hz0⟩)
      rcases Nat.eq_or_lt_of_le hs with hs_eq_n | hs_lt_n
      · rw [hs_eq_n] at hs1_neg
        omega
      · have hsn_neg := shiftedBitSum_lt_zero_of_lt_of_bitAt hs_lt_n
          (hbits_xyz (n - (s + 1)) (Nat.sub_le n (s + 1))) hs1_neg
        omega
    · have hs1_big : (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - (s + 1)) ≤
          shiftedBitSum (4 * m + 3) n (s + 1) u v z := by
        rw [hns1, ← hns_sub]
        exact le_shiftedBitSum_succ_of_two_mul_add_two_le hs (hs_eq.symm ▸ hge2m2)
          (.inr ⟨hns_sub.symm ▸ hu0, hns_sub.symm ▸ hv0, hns_sub.symm ▸ hz0⟩)
      have hsn_uv_lt : shiftedBitSum (4 * m + 3) n n u v z < (4 * m + 3 : ℤ) :=
        ((eq_oddSlope_iff_shiftedBitSum hu_pow hv_pow hz).mp hveq).2
      rcases Nat.eq_or_lt_of_le hs with hs_eq_n | hs_lt_n
      · rw [hs_eq_n, Nat.sub_self, pow_zero, mul_one] at hs1_big
        omega
      · have hsn_big := le_shiftedBitSum_of_lt hs_lt_n hs1_big
        rw [Nat.sub_self, pow_zero, mul_one] at hsn_big
        omega

/-- If `x ^^^ y ^^^ z = 0` and `y ≤ oddSlope m x z`, none of the five coordinate-reduction shapes
can produce a position of Nim-sum `0`. -/
theorem oddSlope_forall_xor_ne_zero_cases {m x y z : ℕ}
    (hxor : x ^^^ y ^^^ z = 0) (hle : y ≤ oddSlope m x z) :
    (∀ u < x, u ^^^ y ^^^ z ≠ 0) ∧
      (∀ u < x, ∀ v < y, v = oddSlope m u z → u ^^^ v ^^^ z ≠ 0) ∧
      (∀ v < y, x ^^^ v ^^^ z ≠ 0) ∧
      (∀ w < z, y ≤ oddSlope m x w → x ^^^ y ^^^ w ≠ 0) ∧
      (∀ v < y, ∀ w < z, v = oddSlope m x w → x ^^^ v ^^^ w ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu huz
    exact hu.ne <| by
      simpa only [Nat.xor_xor_cancel_right] using
        congrArg (fun k ↦ (k ^^^ z) ^^^ y) (huz.trans hxor.symm)
  · intro u hu v hv hveq
    exact xor_ne_zero_of_lt_eq_oddSlope hxor hle hu hv hveq
  · intro v hv hvz
    exact hv.ne <| by
      simpa only [Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_left] using
        congrArg (fun k ↦ x ^^^ (k ^^^ z)) (hvz.trans hxor.symm)
  · intro w hw _ hwz
    exact hw.ne <| by
      simpa only [Nat.xor_xor_cancel_left] using
        congrArg ((x ^^^ y) ^^^ ·) (hwz.trans hxor.symm)
  · intro v hv w hw hveq hxvw
    exact xor_ne_zero_of_lt_eq_oddSlope
      (xor_three_swap_xz x y z ▸ hxor) (oddSlope_comm m x z ▸ hle) hw hv
      (oddSlope_comm m x w ▸ hveq) (xor_three_swap_xz x v w ▸ hxvw)

/-- From any valid coordinate triple `(x, y, z)` with `y ≤ oddSlope m x z` and `x ^^^ y ^^^ z = 0`,
every option `q` in `chocolateBarDigraph (oddSlope m)` satisfies `q.1 ^^^ q.2.1 ^^^ q.2.2 ≠ 0`. -/
theorem oddSlope_forall_adj_xor_ne_zero {m x y z : ℕ}
    (hxor : x ^^^ y ^^^ z = 0) (hle : y ≤ oddSlope m x z) :
    ∀ q : ℕ × ℕ × ℕ, (chocolateBarDigraph (oddSlope m)).Adj (x, y, z) q →
      q.1 ^^^ q.2.1 ^^^ q.2.2 ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := oddSlope_forall_xor_ne_zero_cases hxor hle
  intro q hadj
  rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
  · dsimp only at hu ⊢
    rcases le_or_gt y (oddSlope m u z) with hyu | huy
    · rw [Nat.min_eq_right hyu]
      exact h1 u hu
    · rw [Nat.min_eq_left huy.le]
      exact h2 u hu (oddSlope m u z) huy rfl
  · dsimp only at hv ⊢
    exact h3 v hv
  · dsimp only at hw ⊢
    rcases le_or_gt y (oddSlope m x w) with hyw | hwy
    · rw [Nat.min_eq_left hyw]
      exact h4 w hw hyw
    · rw [Nat.min_eq_right hwy.le]
      exact h5 (oddSlope m x w) hwy w hw rfl

end ForallXorNeZero

/-! ### 2. Odd-slope P/N-position characterizations, geometric corollaries, and examples -/

section MainTheoremAndExamples

private lemma isMonotoneCeiling_oddSlope (m : ℕ) : IsMonotoneCeiling (oddSlope m) :=
  isMonotoneCeiling_iff.mpr fun _ _ _ _ hu hw ↦ oddSlope_mono hu hw

/-- **Odd-slope three-dimensional chocolate-bar P-position theorem (coordinate model).** For every
`m : ℕ` (`k = 4m + 3`) and every valid coordinate triple `(x, y, z)` satisfying
`y ≤ oddSlope m x z`, `(x, y, z)` is a P-position of `chocolateBarDigraph (oddSlope m)` if and
only if `x ^^^ y ^^^ z = 0`. -/
theorem oddSlope_isPPosition_iff {m x y z : ℕ} (hy : y ≤ oddSlope m x z) :
    (chocolateBarDigraph (oddSlope m)).IsPPosition
      (chocolateBarDigraph_wellFounded_flip (oddSlope m)) (x, y, z) ↔ x ^^^ y ^^^ z = 0 :=
  isPPosition_iff_of_invariant
    (chocolateBarDigraph_wellFounded_flip (oddSlope m))
    (D := { p : ℕ × ℕ × ℕ | p.2.1 ≤ oddSlope m p.1 p.2.2 })
    (K := fun p : ℕ × ℕ × ℕ ↦ p.1 ^^^ p.2.1 ^^^ p.2.2 = 0)
    (fun {_ _} hs hadj ↦ IsMonotoneCeiling.valid_of_adj hs hadj)
    (fun ⟨_, _, _⟩ t hs hKs hadj ↦ oddSlope_forall_adj_xor_ne_zero hKs hs t hadj)
    (fun ⟨_, _, _⟩ hs hns ↦ oddSlope_exists_adj_xor_eq_zero hns hs)
    hy

/-- For every `m : ℕ` and valid coordinate triple `(x, y, z)` with `y ≤ oddSlope m x z`, `(x, y, z)`
is an N-position of `chocolateBarDigraph (oddSlope m)` if and only if `x ^^^ y ^^^ z ≠ 0`. -/
theorem oddSlope_isNPosition_iff {m x y z : ℕ} (hy : y ≤ oddSlope m x z) :
    (chocolateBarDigraph (oddSlope m)).IsNPosition
      (chocolateBarDigraph_wellFounded_flip (oddSlope m)) (x, y, z) ↔ x ^^^ y ^^^ z ≠ 0 := by
  rw [isNPosition_iff_not_isPPosition, oddSlope_isPPosition_iff hy, ne_eq]

/-- For every `m : ℕ` and valid coordinate triple `(x, y, z)` with `y ≤ oddSlope m x z`, the Grundy
value of `(x, y, z)` in `chocolateBarDigraph (oddSlope m)` vanishes if and only if
`x ^^^ y ^^^ z = 0`. -/
theorem oddSlope_grundy_eq_zero_iff {m x y z : ℕ} (hy : y ≤ oddSlope m x z) :
    (chocolateBarDigraph (oddSlope m)).grundy
      (chocolateBarDigraph_wellFounded_flip (oddSlope m))
      (chocolateBarDigraph_isOutLocallyFinite (oddSlope m)) (x, y, z) = 0 ↔ x ^^^ y ^^^ z = 0 := by
  rw [chocolateBarDigraph_grundy_eq_zero_iff_isPPosition, oddSlope_isPPosition_iff hy]

/-- **Odd-slope three-dimensional chocolate-bar P-position theorem (geometric model on valid
coordinates).** For `y ≤ oddSlope m x z`, the geometric bar `chocolateBarCells (oddSlope m) x y z`
is a P-position of `chocolateBarGeomDigraph` if and only if `x ^^^ y ^^^ z = 0`. -/
theorem oddSlope_geom_isPPosition_iff_of_le {m x y z : ℕ} (hy : y ≤ oddSlope m x z) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (oddSlope m) x y z) ↔ x ^^^ y ^^^ z = 0 :=
  ((isMonotoneCeiling_oddSlope m).geom_isPPosition_iff_of_le hy).trans
    (oddSlope_isPPosition_iff hy)

/-- **Unconditional geometric P-position characterization for `oddSlope m`.** For arbitrary
`m, x, y, z : ℕ` (without assuming `y ≤ oddSlope m x z`), the geometric chocolate bar
`chocolateBarCells (oddSlope m) x y z` is a P-position of `chocolateBarGeomDigraph` if and only if
`x ^^^ min (oddSlope m x z) y ^^^ z = 0`. -/
theorem oddSlope_geom_isPPosition_iff (m x y z : ℕ) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells (oddSlope m) x y z) ↔ x ^^^ min (oddSlope m x z) y ^^^ z = 0 :=
  ((isMonotoneCeiling_oddSlope m).geom_isPPosition_iff x y z).trans
    (oddSlope_isPPosition_iff (Nat.min_le_left _ _))

/-- Counterexample when the ceiling bound `y ≤ oddSlope m x z` is omitted: at `m = 0` (`k = 3`),
the positive-coordinate triple `(x, y, z) = (1, 2, 3)` has `1 ^^^ 2 ^^^ 3 = 0` with
`2 > 1 = oddSlope 0 1 3`, yet neither `(1, 2, 3)` in `chocolateBarDigraph (oddSlope 0)` nor
`chocolateBarCells (oddSlope 0) 1 2 3` in `chocolateBarGeomDigraph` is a P-position (cutting `z`
from `3` to `1` truncates the height to `0`, reaching the P-position `(1, 0, 1)`). -/
theorem oddSlope_unbounded_height_counterexample :
    1 ^^^ 2 ^^^ 3 = 0 ∧
      ¬ (chocolateBarDigraph (oddSlope 0)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (1, 2, 3) ∧
      ¬ chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (oddSlope 0) 1 2 3) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hP
    have hadj : (chocolateBarDigraph (oddSlope 0)).Adj (1, 2, 3) (1, 0, 1) := by
      rw [chocolateBarDigraph_adj_iff]
      refine .inr (.inr ⟨1, by decide, ?_⟩)
      rw [oddSlope_def]
      decide
    have hP101 : (chocolateBarDigraph (oddSlope 0)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (1, 0, 1) :=
      (oddSlope_isPPosition_iff (Nat.zero_le _)).mpr (by decide)
    exact isPPosition_iff.mp hP (1, 0, 1) hadj hP101
  · rw [oddSlope_geom_isPPosition_iff, oddSlope_def]
    decide

/-- Without the height-ceiling bound `y ≤ oddSlope m x z`, the raw equivalence
`IsPPosition (x, y, z) ↔ x ^^^ y ^^^ z = 0` fails for `m = 0` (`k = 3`) in both
`chocolateBarDigraph (oddSlope 0)` and `chocolateBarGeomDigraph`. -/
theorem not_forall_oddSlope_unbounded_iff :
    ¬ (∀ x y z : ℕ,
        (chocolateBarDigraph (oddSlope 0)).IsPPosition
          (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (x, y, z) ↔
          x ^^^ y ^^^ z = 0) ∧
      ¬ (∀ x y z : ℕ,
        chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
          (chocolateBarCells (oddSlope 0) x y z) ↔
          x ^^^ y ^^^ z = 0) := by
  obtain ⟨hxor, hnP, hnG⟩ := oddSlope_unbounded_height_counterexample
  exact ⟨fun h ↦ hnP ((h 1 2 3).mpr hxor), fun h ↦ hnG ((h 1 2 3).mpr hxor)⟩

/-- Concrete non-degenerate three-dimensional (`y > 0`) positions within the valid domain
`y ≤ oddSlope m x z`: for `m = 0` (`k = 3`), `(9, 3, 10)` and `(4, 3, 7)` are P-positions (in both
the coordinate and geometric models) while `(14, 3, 10)` and `(13, 6, 7)` are N-positions; for
`m = 1` (`k = 7`), `(10, 2, 8)` is a P-position in both models. -/
theorem oddSlope_intended_domain_examples :
    (chocolateBarDigraph (oddSlope 0)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (9, 3, 10) ∧
      chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (oddSlope 0) 9 3 10) ∧
      (chocolateBarDigraph (oddSlope 0)).IsNPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (14, 3, 10) ∧
      (chocolateBarDigraph (oddSlope 0)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (4, 3, 7) ∧
      chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (oddSlope 0) 4 3 7) ∧
      (chocolateBarDigraph (oddSlope 0)).IsNPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 0)) (13, 6, 7) ∧
      (chocolateBarDigraph (oddSlope 1)).IsPPosition
        (chocolateBarDigraph_wellFounded_flip (oddSlope 1)) (10, 2, 8) ∧
      chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (oddSlope 1) 10 2 8) := by
  have h9310 : 3 ≤ oddSlope 0 9 10 := by rw [oddSlope_def]; decide
  have h14310 : 3 ≤ oddSlope 0 14 10 := by rw [oddSlope_def]; decide
  have h437 : 3 ≤ oddSlope 0 4 7 := by rw [oddSlope_def]
  have h1367 : 6 ≤ oddSlope 0 13 7 := by rw [oddSlope_def]
  have h1028 : 2 ≤ oddSlope 1 10 8 := by rw [oddSlope_def]
  exact ⟨(oddSlope_isPPosition_iff h9310).mpr (by decide),
    (oddSlope_geom_isPPosition_iff_of_le h9310).mpr (by decide),
    (oddSlope_isNPosition_iff h14310).mpr (by decide),
    (oddSlope_isPPosition_iff h437).mpr (by decide),
    (oddSlope_geom_isPPosition_iff_of_le h437).mpr (by decide),
    (oddSlope_isNPosition_iff h1367).mpr (by decide),
    (oddSlope_isPPosition_iff h1028).mpr (by decide),
    (oddSlope_geom_isPPosition_iff_of_le h1028).mpr (by decide)⟩

end MainTheoremAndExamples

end Papers.arxiv_2205_11884
