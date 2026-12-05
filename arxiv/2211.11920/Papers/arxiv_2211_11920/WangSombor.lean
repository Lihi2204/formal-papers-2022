/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Marko Milošević, Dragan
   Stevanović, "A note on extremal Sombor indices of trees with a given degree sequence",
   arXiv:2211.11920, https://arxiv.org/abs/2211.11920, DOI:
   https://doi.org/10.46793/match.90-1.197D. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.WangExtremal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wang's Theorem and Extremal Sombor Indices for Trees with Given Degree Sequence

Formalization (under standard Lean axioms) of the main results of Damnjanović, Milošević, and
Stevanović (`arXiv:2211.11920`), *"A note on extremal Sombor indices of trees with a given degree
sequence"*:

1. **Negated Sombor crossing kernel**: `negSomborKernel` ($f(x, a) = -\sqrt{x^2 + a^2}$), the
   exact squaring and rearrangement chain
   `sombor_sqrt_add_le_iff_sq_prod` / `sombor_sq_prod_le_iff` (and strict variants), proving
   `isStrictCrossingKernel_negSomborKernel`, and the index identity
   `edgeDegreeSum_negSomborKernel : G.edgeDegreeSum negSomborKernel _ = -G.somborIndex`.
2. **Edge-switching monotonicity for Sombor index**: `somborIndex_treeSwitch_add`,
   `somborIndex_treeSwitch_le`, `somborIndex_treeSwitch_lt`, `somborIndex_le_treeSwitch`, and
   `somborIndex_lt_treeSwitch`.
3. **Wang's extremal tree theorem**: `wang_theorem_of_internalDegSeq`,
   `wang_theorem_sameDegreeSeq`, `wang_theorem_canonical`, and `wang_theorem_exists`.
4. **Sombor extremality and non-uniqueness**: `somborIndex_extremal_of_internalDegSeq`,
   `somborIndex_extremal_of_sameDegreeSeq`, `somborIndex_extremal_canonical`,
   `exists_sombor_extremal_trees`, `somborIndex_eq_of_isAltGreedyTree`, and
   `somborIndex_eq_of_isGreedyTree`.

Concrete strict separation and non-isomorphic Figure 1 alternating greedy tree witnesses live in
`Papers.arxiv_2211_11920.Witnesses`.

## Main declarations

- `Papers.arxiv_2211_11920.negSomborKernel`,
  `Papers.arxiv_2211_11920.isStrictCrossingKernel_negSomborKernel`,
  `Papers.arxiv_2211_11920.edgeDegreeSum_negSomborKernel`
- `Papers.arxiv_2211_11920.somborIndex_treeSwitch_add`,
  `Papers.arxiv_2211_11920.somborIndex_treeSwitch_le`,
  `Papers.arxiv_2211_11920.somborIndex_treeSwitch_lt`,
  `Papers.arxiv_2211_11920.somborIndex_le_treeSwitch`,
  `Papers.arxiv_2211_11920.somborIndex_lt_treeSwitch`
- `Papers.arxiv_2211_11920.wang_theorem_of_internalDegSeq`,
  `Papers.arxiv_2211_11920.wang_theorem_sameDegreeSeq`,
  `Papers.arxiv_2211_11920.wang_theorem_canonical`,
  `Papers.arxiv_2211_11920.wang_theorem_exists`
- `Papers.arxiv_2211_11920.somborIndex_extremal_of_internalDegSeq`,
  `Papers.arxiv_2211_11920.somborIndex_extremal_of_sameDegreeSeq`,
  `Papers.arxiv_2211_11920.somborIndex_extremal_canonical`,
  `Papers.arxiv_2211_11920.exists_sombor_extremal_trees`,
  `Papers.arxiv_2211_11920.somborIndex_eq_of_isAltGreedyTree`,
  `Papers.arxiv_2211_11920.somborIndex_eq_of_isGreedyTree`

## Source correspondence

Corresponds to `arxiv_version.tex`:
- Sombor index definition and edge-switching remark (lines 53--64)
- Theorem 1 (`\label{th-wang}`, lines 144--156)
- Negated Sombor kernel proof (`\label{eq-condition}`, lines 158--183)
- Sombor index Corollary (lines 185--188)

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2211_11920

open SimpleGraph

/-! ### 1. Negated Sombor Kernel and Algebraic Squaring Chain -/

section NegSomborKernel

/-- The negated Sombor kernel `f(x, a) = -√(x^2 + a^2)` defined in the paper so that `R_f(T)`
equals `-SO(T)`. -/
noncomputable def negSomborKernel (x a : ℕ) : ℝ :=
  -Real.sqrt ((x : ℝ) ^ 2 + (a : ℝ) ^ 2)

/-- Definitional unfolding of `negSomborKernel`. -/
theorem negSomborKernel_def (x a : ℕ) :
    negSomborKernel x a = -Real.sqrt ((x : ℝ) ^ 2 + (a : ℝ) ^ 2) := rfl

/-- Symmetry of `negSomborKernel`. -/
theorem negSomborKernel_symm (x a : ℕ) :
    negSomborKernel x a = negSomborKernel a x := by
  simp only [negSomborKernel_def, add_comm ((x : ℝ) ^ 2)]

/-- Algebraic identity
`(x^2 + a^2)(y^2 + b^2) ≤ (y^2 + a^2)(x^2 + b^2) ↔ 0 ≤ (a^2 - b^2)(x^2 - y^2)`
from the paper's proof. -/
theorem sombor_sq_prod_le_iff (x y a b : ℝ) :
    (x ^ 2 + a ^ 2) * (y ^ 2 + b ^ 2) ≤ (y ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) ↔
      0 ≤ (a ^ 2 - b ^ 2) * (x ^ 2 - y ^ 2) := by
  have hid : (a ^ 2 - b ^ 2) * (x ^ 2 - y ^ 2) =
      (y ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) - (x ^ 2 + a ^ 2) * (y ^ 2 + b ^ 2) := by ring
  rw [hid, sub_nonneg]

/-- Strict algebraic identity `(x^2 + a^2)(y^2 + b^2) < (y^2 + a^2)(x^2 + b^2) ↔
0 < (a^2 - b^2)(x^2 - y^2)`. -/
theorem sombor_sq_prod_lt_iff (x y a b : ℝ) :
    (x ^ 2 + a ^ 2) * (y ^ 2 + b ^ 2) < (y ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) ↔
      0 < (a ^ 2 - b ^ 2) * (x ^ 2 - y ^ 2) := by
  have hid : (a ^ 2 - b ^ 2) * (x ^ 2 - y ^ 2) =
      (y ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) - (x ^ 2 + a ^ 2) * (y ^ 2 + b ^ 2) := by ring
  rw [hid, sub_pos]

private lemma sqrt_add_le_iff_mul_le {u v w z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) (hsum : u + v = w + z) :
    Real.sqrt u + Real.sqrt v ≤ Real.sqrt w + Real.sqrt z ↔ u * v ≤ w * z := by
  have h1 : Real.sqrt u + Real.sqrt v ≤ Real.sqrt w + Real.sqrt z ↔
      (Real.sqrt u + Real.sqrt v) ^ 2 ≤ (Real.sqrt w + Real.sqrt z) ^ 2 := by
    rw [sq_le_sq₀ (by positivity) (by positivity)]
  have hsq1 : (Real.sqrt u + Real.sqrt v) ^ 2 = u + v + 2 * (Real.sqrt u * Real.sqrt v) := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hsq2 : (Real.sqrt w + Real.sqrt z) ^ 2 = w + z + 2 * (Real.sqrt w * Real.sqrt z) := by
    nlinarith [Real.sq_sqrt hw, Real.sq_sqrt hz]
  have h2 : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ (Real.sqrt w + Real.sqrt z) ^ 2 ↔
      Real.sqrt u * Real.sqrt v ≤ Real.sqrt w * Real.sqrt z := by
    rw [hsq1, hsq2, hsum]
    constructor <;> intro h <;> linarith
  have h3 : Real.sqrt u * Real.sqrt v ≤ Real.sqrt w * Real.sqrt z ↔
      (Real.sqrt u * Real.sqrt v) ^ 2 ≤ (Real.sqrt w * Real.sqrt z) ^ 2 := by
    rw [sq_le_sq₀ (by positivity) (by positivity)]
  have hm1 : (Real.sqrt u * Real.sqrt v) ^ 2 = u * v := by
    calc (Real.sqrt u * Real.sqrt v) ^ 2 = Real.sqrt u ^ 2 * Real.sqrt v ^ 2 := by ring
      _ = u * v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hm2 : (Real.sqrt w * Real.sqrt z) ^ 2 = w * z := by
    calc (Real.sqrt w * Real.sqrt z) ^ 2 = Real.sqrt w ^ 2 * Real.sqrt z ^ 2 := by ring
      _ = w * z := by rw [Real.sq_sqrt hw, Real.sq_sqrt hz]
  rw [h1, h2, h3, hm1, hm2]

private lemma sqrt_add_lt_iff_mul_lt {u v w z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) (hsum : u + v = w + z) :
    Real.sqrt u + Real.sqrt v < Real.sqrt w + Real.sqrt z ↔ u * v < w * z := by
  have h1 : Real.sqrt u + Real.sqrt v < Real.sqrt w + Real.sqrt z ↔
      (Real.sqrt u + Real.sqrt v) ^ 2 < (Real.sqrt w + Real.sqrt z) ^ 2 := by
    rw [sq_lt_sq₀ (by positivity) (by positivity)]
  have hsq1 : (Real.sqrt u + Real.sqrt v) ^ 2 = u + v + 2 * (Real.sqrt u * Real.sqrt v) := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hsq2 : (Real.sqrt w + Real.sqrt z) ^ 2 = w + z + 2 * (Real.sqrt w * Real.sqrt z) := by
    nlinarith [Real.sq_sqrt hw, Real.sq_sqrt hz]
  have h2 : (Real.sqrt u + Real.sqrt v) ^ 2 < (Real.sqrt w + Real.sqrt z) ^ 2 ↔
      Real.sqrt u * Real.sqrt v < Real.sqrt w * Real.sqrt z := by
    rw [hsq1, hsq2, hsum]
    constructor <;> intro h <;> linarith
  have h3 : Real.sqrt u * Real.sqrt v < Real.sqrt w * Real.sqrt z ↔
      (Real.sqrt u * Real.sqrt v) ^ 2 < (Real.sqrt w * Real.sqrt z) ^ 2 := by
    rw [sq_lt_sq₀ (by positivity) (by positivity)]
  have hm1 : (Real.sqrt u * Real.sqrt v) ^ 2 = u * v := by
    calc (Real.sqrt u * Real.sqrt v) ^ 2 = Real.sqrt u ^ 2 * Real.sqrt v ^ 2 := by ring
      _ = u * v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hm2 : (Real.sqrt w * Real.sqrt z) ^ 2 = w * z := by
    calc (Real.sqrt w * Real.sqrt z) ^ 2 = Real.sqrt w ^ 2 * Real.sqrt z ^ 2 := by ring
      _ = w * z := by rw [Real.sq_sqrt hw, Real.sq_sqrt hz]
  rw [h1, h2, h3, hm1, hm2]

/-- Squaring equivalence for the Sombor crossing inequality:
`√(x^2 + a^2) + √(y^2 + b^2) ≤ √(y^2 + a^2) + √(x^2 + b^2) ↔
(x^2 + a^2)(y^2 + b^2) ≤ (y^2 + a^2)(x^2 + b^2)`. -/
theorem sombor_sqrt_add_le_iff_sq_prod (x y a b : ℝ) :
    Real.sqrt (x ^ 2 + a ^ 2) + Real.sqrt (y ^ 2 + b ^ 2) ≤
        Real.sqrt (y ^ 2 + a ^ 2) + Real.sqrt (x ^ 2 + b ^ 2) ↔
      (x ^ 2 + a ^ 2) * (y ^ 2 + b ^ 2) ≤ (y ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) :=
  sqrt_add_le_iff_mul_le (by positivity) (by positivity) (by positivity) (by positivity) (by ring)

/-- Strict squaring equivalence for the Sombor crossing inequality. -/
theorem sombor_sqrt_add_lt_iff_sq_prod (x y a b : ℝ) :
    Real.sqrt (x ^ 2 + a ^ 2) + Real.sqrt (y ^ 2 + b ^ 2) <
        Real.sqrt (y ^ 2 + a ^ 2) + Real.sqrt (x ^ 2 + b ^ 2) ↔
      (x ^ 2 + a ^ 2) * (y ^ 2 + b ^ 2) < (y ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) :=
  sqrt_add_lt_iff_mul_lt (by positivity) (by positivity) (by positivity) (by positivity) (by ring)

/-- The negated Sombor kernel `negSomborKernel` satisfies Wang's strict crossing condition
`IsStrictCrossingKernel`. -/
theorem isStrictCrossingKernel_negSomborKernel : IsStrictCrossingKernel negSomborKernel := by
  refine ⟨⟨negSomborKernel_symm, fun x y a b hyx hba ↦ ?_⟩, fun x y a b hyx hba ↦ ?_⟩
  · simp only [negSomborKernel_def]
    have hle : Real.sqrt ((x : ℝ) ^ 2 + (a : ℝ) ^ 2) + Real.sqrt ((y : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤
        Real.sqrt ((y : ℝ) ^ 2 + (a : ℝ) ^ 2) + Real.sqrt ((x : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
      rw [sombor_sqrt_add_le_iff_sq_prod, sombor_sq_prod_le_iff]
      have hx : (y : ℝ) ≤ x := Nat.cast_le.mpr hyx
      have ha : (b : ℝ) ≤ a := Nat.cast_le.mpr hba
      have hf : ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) * ((x : ℝ) ^ 2 - (y : ℝ) ^ 2) =
          (((a : ℝ) - b) * (a + b)) * (((x : ℝ) - y) * (x + y)) := by ring
      rw [hf]
      have h1 : 0 ≤ (a : ℝ) - b := sub_nonneg.mpr ha
      have h2 : 0 ≤ (x : ℝ) - y := sub_nonneg.mpr hx
      positivity
    linarith
  · simp only [negSomborKernel_def]
    have hlt : Real.sqrt ((x : ℝ) ^ 2 + (a : ℝ) ^ 2) + Real.sqrt ((y : ℝ) ^ 2 + (b : ℝ) ^ 2) <
        Real.sqrt ((y : ℝ) ^ 2 + (a : ℝ) ^ 2) + Real.sqrt ((x : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
      rw [sombor_sqrt_add_lt_iff_sq_prod, sombor_sq_prod_lt_iff]
      have hx : (y : ℝ) < x := Nat.cast_lt.mpr hyx
      have ha : (b : ℝ) < a := Nat.cast_lt.mpr hba
      have hf : ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) * ((x : ℝ) ^ 2 - (y : ℝ) ^ 2) =
          (((a : ℝ) - b) * (a + b)) * (((x : ℝ) - y) * (x + y)) := by ring
      rw [hf]
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le b) hba
      have hx_pos : (0 : ℝ) < x := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le y) hyx
      have h1 : 0 < (a : ℝ) - b := sub_pos.mpr ha
      have h2 : 0 < (a : ℝ) + b := by positivity
      have h3 : 0 < (x : ℝ) - y := sub_pos.mpr hx
      have h4 : 0 < (x : ℝ) + y := by positivity
      positivity
    linarith

/-- Non-strict crossing kernel instance for `negSomborKernel`. -/
theorem isCrossingKernel_negSomborKernel : IsCrossingKernel negSomborKernel :=
  isStrictCrossingKernel_negSomborKernel.isCrossingKernel

/-- `R_f(G)` for `f = negSomborKernel` equals `-SO(G)` (`-G.somborIndex`). -/
theorem edgeDegreeSum_negSomborKernel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeDegreeSum negSomborKernel negSomborKernel_symm = -G.somborIndex := by
  rw [SimpleGraph.somborIndex_def, SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def,
    SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => rfl

end NegSomborKernel

/-! ### 2. Edge-Switching Monotonicity for Sombor Index -/

section TreeSwitchSombor

/-- Exact balance identity for `somborIndex` under a valid tree edge switch `T.treeSwitch x y u v`
deleting `{x, u}`, `{y, v}` and adjoining `{x, v}`, `{y, u}`. -/
theorem somborIndex_treeSwitch_add {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj]
    (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support)
    (hyv : T.Adj y v) (hv : v ∉ (hT.uniquePath x y).support) :
    (T.treeSwitch x y u v).somborIndex +
        (Real.sqrt ((T.degree x : ℝ) ^ 2 + (T.degree u : ℝ) ^ 2) +
          Real.sqrt ((T.degree y : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2)) =
      T.somborIndex +
        (Real.sqrt ((T.degree x : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2) +
          Real.sqrt ((T.degree y : ℝ) ^ 2 + (T.degree u : ℝ) ^ 2)) := by
  have h := edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv negSomborKernel
    negSomborKernel_symm
  rw [edgeDegreeSum_negSomborKernel (T.treeSwitch x y u v), edgeDegreeSum_negSomborKernel T] at h
  simp only [negSomborKernel_def] at h
  linarith

/-- Switching edges `{x, u}` and `{y, v}` to `{x, v}` and `{y, u}` decreases the Sombor index
when `T.degree y ≤ T.degree x` and `T.degree u ≤ T.degree v` (keeping all vertex degrees intact). -/
theorem somborIndex_treeSwitch_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj]
    (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support)
    (hyv : T.Adj y v) (hv : v ∉ (hT.uniquePath x y).support)
    (hdx : T.degree y ≤ T.degree x) (hdu : T.degree u ≤ T.degree v) :
    (T.treeSwitch x y u v).somborIndex ≤ T.somborIndex := by
  have h := edgeDegreeSum_le_edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv
    isCrossingKernel_negSomborKernel hdx hdu
  rw [edgeDegreeSum_negSomborKernel T, edgeDegreeSum_negSomborKernel _] at h
  linarith

/-- Strict decrease of `somborIndex` under a valid tree switch when `T.degree y < T.degree x`
and `T.degree u < T.degree v`. -/
theorem somborIndex_treeSwitch_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj]
    (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support)
    (hyv : T.Adj y v) (hv : v ∉ (hT.uniquePath x y).support)
    (hdx : T.degree y < T.degree x) (hdu : T.degree u < T.degree v) :
    (T.treeSwitch x y u v).somborIndex < T.somborIndex := by
  have h := edgeDegreeSum_lt_edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv
    isStrictCrossingKernel_negSomborKernel hdx hdu
  rw [edgeDegreeSum_negSomborKernel T, edgeDegreeSum_negSomborKernel _] at h
  linarith

/-- Reversed monotonicity: `T.somborIndex ≤ (T.treeSwitch x y u v).somborIndex` when
`T.degree y ≤ T.degree x` and `T.degree v ≤ T.degree u`. -/
theorem somborIndex_le_treeSwitch {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj]
    (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support)
    (hyv : T.Adj y v) (hv : v ∉ (hT.uniquePath x y).support)
    (hdx : T.degree y ≤ T.degree x) (hdv : T.degree v ≤ T.degree u) :
    T.somborIndex ≤ (T.treeSwitch x y u v).somborIndex := by
  have h := edgeDegreeSum_treeSwitch_le_edgeDegreeSum hT hxy hxu hu hyv hv
    isCrossingKernel_negSomborKernel hdx hdv
  rw [edgeDegreeSum_negSomborKernel T, edgeDegreeSum_negSomborKernel _] at h
  linarith

/-- Strict reversed monotonicity: `T.somborIndex < (T.treeSwitch x y u v).somborIndex` when
`T.degree y < T.degree x` and `T.degree v < T.degree u`. -/
theorem somborIndex_lt_treeSwitch {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj]
    (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support)
    (hyv : T.Adj y v) (hv : v ∉ (hT.uniquePath x y).support)
    (hdx : T.degree y < T.degree x) (hdv : T.degree v < T.degree u) :
    T.somborIndex < (T.treeSwitch x y u v).somborIndex := by
  have h := edgeDegreeSum_treeSwitch_lt_edgeDegreeSum hT hxy hxu hu hyv hv
    isStrictCrossingKernel_negSomborKernel hdx hdv
  rw [edgeDegreeSum_negSomborKernel T, edgeDegreeSum_negSomborKernel _] at h
  linarith

end TreeSwitchSombor

/-! ### 3. Wang's Extremal Tree Theorem -/

section WangTheorem

/-- **Wang's extremal tree theorem (internal degree sequence form)**: for any strict crossing
kernel `f`, alternating greedy tree `A`, greedy tree `G` for `d`, and finite tree `T` on at least
two vertices realizing `d`, `R_f(A) ≤ R_f(T) ≤ R_f(G)`. -/
theorem wang_theorem_of_internalDegSeq {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm :=
  hf.wang_extremal_edgeDegreeSum hT hcard hd hdT hA hG

/-- **Wang's extremal tree theorem (same degree sequence form)**: for any strict crossing kernel
`f`, alternating greedy tree `A` and greedy tree `G` for `d`, and any finite tree `T` with the same
degree sequence as `G`, `R_f(A) ≤ R_f(T) ≤ R_f(G)`. -/
theorem wang_theorem_sameDegreeSeq {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    (hsame : T.SameDegreeSeq G) {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm :=
  SimpleGraph.wang_extremal_edgeDegreeSum_of_sameDegreeSeq hT hd hA hG hsame hf.isCrossingKernel

/-- **Wang's extremal tree theorem (canonical realization form)** for `altGreedyTree d` and
`internalGreedyTree d`. -/
theorem wang_theorem_canonical {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) [DecidableRel (altGreedyTree d).Adj]
    {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) :
    (altGreedyTree d).edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ (internalGreedyTree d).edgeDegreeSum f hf.symm :=
  SimpleGraph.wang_extremal_edgeDegreeSum_canonical hT hcard hd hdT hf.isCrossingKernel

/-- **Wang's extremal tree theorem (existential form for arbitrary finite trees)**: every finite
tree `T` on at least two vertices has an internal degree sequence `d` whose `altGreedyTree d` and
`internalGreedyTree d` share `T`'s degree sequence and bound `R_f(T')` for all trees `T'` with the
same degree sequence and every strict crossing kernel `f`. -/
theorem wang_theorem_exists {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ d : List ℕ, IsInternalDegSeq d ∧ T.HasInternalDegSeq d ∧
      ∀ [DecidableRel (altGreedyTree d).Adj],
        (altGreedyTree d).IsTree ∧ (internalGreedyTree d).IsTree ∧
          (altGreedyTree d).SameDegreeSeq T ∧ (internalGreedyTree d).SameDegreeSeq T ∧
          ∀ {W : Type*} [Fintype W] {T' : SimpleGraph W} [DecidableRel T'.Adj],
            T'.IsTree → T'.SameDegreeSeq T →
            ∀ {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f),
              (altGreedyTree d).edgeDegreeSum f hf.symm ≤ T'.edgeDegreeSum f hf.symm ∧
                T'.edgeDegreeSum f hf.symm ≤ (internalGreedyTree d).edgeDegreeSum f hf.symm := by
  obtain ⟨d, hd, hdT, hspec⟩ := hT.exists_wang_extremal_trees hcard
  refine ⟨d, hd, hdT, fun {instA} ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := @hspec instA
  exact ⟨h1, h2, h3, h4,
    fun {W} _ {T'} _ hT' hsame {f} hf ↦ h5 hT' hsame hf.isCrossingKernel⟩

end WangTheorem

/-! ### 4. Sombor Index Extremality -/

section SomborCorollary

/-- **Sombor Corollary (internal degree sequence form)**: for any valid internal degree sequence
`d`, greedy tree `G`, alternating greedy tree `A`, and finite tree `T` on at least two vertices
realizing `d`, `SO(G) ≤ SO(T) ≤ SO(A)`. -/
theorem somborIndex_extremal_of_internalDegSeq {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G) :
    G.somborIndex ≤ T.somborIndex ∧ T.somborIndex ≤ A.somborIndex := by
  have h := wang_theorem_of_internalDegSeq hT hcard hd hdT hA hG
    isStrictCrossingKernel_negSomborKernel
  rw [edgeDegreeSum_negSomborKernel A, edgeDegreeSum_negSomborKernel T,
    edgeDegreeSum_negSomborKernel G] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Sombor Corollary (same degree sequence form)**: among all finite trees `T` having the same
degree sequence as the greedy tree `G` (and alternating greedy tree `A`) for `d`,
`SO(G) ≤ SO(T) ≤ SO(A)`. -/
theorem somborIndex_extremal_of_sameDegreeSeq {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G) (hsame : T.SameDegreeSeq G) :
    G.somborIndex ≤ T.somborIndex ∧ T.somborIndex ≤ A.somborIndex := by
  have h := wang_theorem_sameDegreeSeq hT hd hA hG hsame isStrictCrossingKernel_negSomborKernel
  rw [edgeDegreeSum_negSomborKernel A, edgeDegreeSum_negSomborKernel T,
    edgeDegreeSum_negSomborKernel G] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Sombor Corollary (canonical realization form)**:
`(internalGreedyTree d).somborIndex ≤ T.somborIndex ≤ (altGreedyTree d).somborIndex`. -/
theorem somborIndex_extremal_canonical {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hd : IsInternalDegSeq d) (hdT : T.HasInternalDegSeq d)
    [DecidableRel (altGreedyTree d).Adj] :
    (internalGreedyTree d).somborIndex ≤ T.somborIndex ∧
      T.somborIndex ≤ (altGreedyTree d).somborIndex :=
  somborIndex_extremal_of_internalDegSeq hT hcard hd hdT (isAltGreedyTree_altGreedyTree hd.2)
    (isGreedyTree_internalGreedyTree d)

/-- **Sombor Corollary (existential form for arbitrary finite trees)**: every finite tree `T` on at
least two vertices admits an internal degree sequence `d` such that `internalGreedyTree d` minimizes
and `altGreedyTree d` maximizes `somborIndex` among all trees with the same degree sequence as `T`.
-/
theorem exists_sombor_extremal_trees {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ d : List ℕ, IsInternalDegSeq d ∧ T.HasInternalDegSeq d ∧
      ∀ [DecidableRel (altGreedyTree d).Adj],
        (internalGreedyTree d).IsTree ∧ (altGreedyTree d).IsTree ∧
          (internalGreedyTree d).SameDegreeSeq T ∧ (altGreedyTree d).SameDegreeSeq T ∧
          ∀ {W : Type*} [Fintype W] {T' : SimpleGraph W} [DecidableRel T'.Adj],
            T'.IsTree → T'.SameDegreeSeq T →
            (internalGreedyTree d).somborIndex ≤ T'.somborIndex ∧
              T'.somborIndex ≤ (altGreedyTree d).somborIndex := by
  obtain ⟨d, hd, hdT, hspec⟩ := wang_theorem_exists hT hcard
  refine ⟨d, hd, hdT, fun {instA} ↦ ?_⟩
  obtain ⟨hA_tree, hG_tree, hA_same, hG_same, hbound⟩ := @hspec instA
  refine ⟨hG_tree, hA_tree, hG_same, hA_same, fun hT' hsame' ↦ ?_⟩
  have h := hbound hT' hsame' isStrictCrossingKernel_negSomborKernel
  rw [edgeDegreeSum_negSomborKernel (altGreedyTree d), edgeDegreeSum_negSomborKernel _,
    edgeDegreeSum_negSomborKernel (internalGreedyTree d)] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Any two alternating greedy trees for the same internal degree sequence `d` have the same Sombor
index. -/
theorem somborIndex_eq_of_isAltGreedyTree {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {A₁ : SimpleGraph W₁} {A₂ : SimpleGraph W₂} [DecidableRel A₁.Adj] [DecidableRel A₂.Adj]
    {d : List ℕ} (hA₁ : IsAltGreedyTree d A₁) (hA₂ : IsAltGreedyTree d A₂) :
    A₁.somborIndex = A₂.somborIndex := by
  have heq := hA₁.edgeDegreeSum_eq hA₂ negSomborKernel negSomborKernel_symm
  rw [edgeDegreeSum_negSomborKernel A₁, edgeDegreeSum_negSomborKernel A₂] at heq
  linarith

/-- Any two greedy trees for the same internal degree sequence `d` have the same Sombor index. -/
theorem somborIndex_eq_of_isGreedyTree {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {d : List ℕ} (hG₁ : IsGreedyTree d G₁) (hG₂ : IsGreedyTree d G₂) :
    G₁.somborIndex = G₂.somborIndex := by
  have heq := hG₁.edgeDegreeSum_eq hG₂ negSomborKernel negSomborKernel_symm
  rw [edgeDegreeSum_negSomborKernel G₁, edgeDegreeSum_negSomborKernel G₂] at heq
  linarith

end SomborCorollary

end Papers.arxiv_2211_11920
