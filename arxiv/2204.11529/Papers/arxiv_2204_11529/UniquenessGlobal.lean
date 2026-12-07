/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Führer, "Filling space with
   hypercubes of two sizes -- The pythagorean tiling in higher dimensions", arXiv:2204.11529v2,
   https://arxiv.org/abs/2204.11529v2, DOI: https://doi.org/10.1112/mtk.12152. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypercubeTiling.Basic
public import Papers.arxiv_2204_11529.Defs
public import Papers.arxiv_2204_11529.Existence
public import Papers.arxiv_2204_11529.UniquenessLocal
public import Papers.arxiv_2204_11529.UniquenessNeighbour

import PaperLib.Geometry.Convex.HypercubeTiling.MinkowskiHajos
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Global Neighbour Cycle and Uniqueness of Unilateral Lattice Hypercube Tilings

Formalization of the global uniqueness argument and Theorem 1 for higher-dimensional Pythagorean
lattice hypercube tilings in `arXiv:2204.11529v2`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) together with the allowlisted Minkowski–Hajós theorem
(`PaperLib.EuclideanGeometry.minkowski_hajos`, G. Hajós, *Mathematische Zeitschrift* 47 (1942),
427–467, Satz 9) invoked at the start of Section 4 (`paper.tex:889`) to exclude single-size
unilateral lattice tilings in `exists_both_sizes_of_unilateral_lattice_tiling`, `theorem1_main`,
and `remark1_bolcskei_uniqueness_implication`. All two-size local and global uniqueness theorems
— including `lemma7_nu_cycle`, `erratum_lemma7_cycle_length_ne_n`,
`abs_det_eq_of_two_size_lattice_tiling`, `uniqueness_two_size_lattice_tiling`,
`uniqueness_two_size_lattice_tiling_of_lt`, and `remark1_bolcskei_existence` — hold under
standard Lean axioms alone:

1. **Touching-facet indexing and neighbour map `ν`**: `touchingBigCenter` indexes the `2n` big
   cubes properly touching a small cube `(s, p)` by `Fin n × Bool` (`false` = minus facet,
   `true` = plus facet), and `nuStep` realizes the directed functional graph `G` (`nuGraphEdges`).
2. **Global cycle structure (Lemma 7, corrected)**: `lemma7_nu_cycle` proves `nuStep` forms a
   single directed cycle of length `2n` on `Fin n × Bool` with `nuStep^[n] u = (u.1, !u.2)`.
3. **Lattice equivalence and uniqueness (Theorem 1 and Remark 1)**: via the fundamental-domain
   volume identity `|B.det| = p^n + q^n`, unimodularity of the integer change-of-basis matrix,
   and center alignment, `uniqueness_two_size_lattice_tiling` shows every two-size lattice
   hypercube tiling in dimension `n ≥ 2` is equivalent to `standardPythagoreanTiling n p q`.
   Combining this with `exists_both_sizes_of_unilateral_lattice_tiling` yields `theorem1_main`
   and `remark1_bolcskei_uniqueness_implication`.

## Main declarations

- `Papers.arxiv_2204_11529.signBool`, `Papers.arxiv_2204_11529.flipVertex`
- `Papers.arxiv_2204_11529.touchingBigCenter`, `Papers.arxiv_2204_11529.nuStep`,
  `Papers.arxiv_2204_11529.nuGraphEdges`
- `Papers.arxiv_2204_11529.lemma7_nu_cycle`
- `Papers.arxiv_2204_11529.erratum_lemma7_cycle_length_ne_n`
- `Papers.arxiv_2204_11529.abs_det_eq_of_two_size_lattice_tiling`
- `Papers.arxiv_2204_11529.matrixLattice_eq_of_mul_int_eq_abs_det`
- `Papers.arxiv_2204_11529.uniqueness_two_size_lattice_tiling`
- `Papers.arxiv_2204_11529.uniqueness_two_size_lattice_tiling_symm`
- `Papers.arxiv_2204_11529.isUnilateral_of_two_size_lattice_tiling`
- `Papers.arxiv_2204_11529.uniqueness_two_size_lattice_tiling_of_lt`
- `Papers.arxiv_2204_11529.exists_both_sizes_of_unilateral_lattice_tiling`
- `Papers.arxiv_2204_11529.theorem1_main`
- `Papers.arxiv_2204_11529.remark1_bolcskei_existence`
- `Papers.arxiv_2204_11529.remark1_bolcskei_uniqueness_implication`

## Source correspondence

- `paper.tex`: Section 1 (Theorem 1, lines 567–570; Remark 1, lines 572–574) and Section 4
  (single-size exclusion via Hajós 1942 at line 889; directed graph `G`, Lemma 7, and lattice
  equivalence at lines 1121–1219).

## Formalization Notes

Lemma 7 in `paper.tex` (lines 1185–1200) states that the directed
graph `G` on the `2n` touching big cubes is a cycle of length `n` with `ν^n(T_i^±) = T_i^∓`;
since `T_i^+ ≠ T_i^-`, the cycle has length `2n` (`k / 2 = n` gives `k = 2n`). Verified by the
counterexample `erratum_lemma7_cycle_length_ne_n` on `standardPythagoreanTiling 2 1 2` and
proved in general in `lemma7_nu_cycle`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry MeasureTheory
open scoped Matrix Pointwise

/-! ### Facet signs and antipodal vertex involution -/

/-- Sign `±1` associated with a facet orientation (`false ↦ -1`, `true ↦ 1`). -/
@[expose] def signBool (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional equation for `signBool`. -/
theorem signBool_def (b : Bool) : signBool b = if b then 1 else -1 := rfl
/-- `signBool false = -1`. -/
@[simp, grind =] theorem signBool_false : signBool false = -1 := rfl
/-- `signBool true = 1`. -/
@[simp, grind =] theorem signBool_true : signBool true = 1 := rfl
/-- Negating a facet orientation negates `signBool`. -/
@[simp, grind =] theorem signBool_not (b : Bool) : signBool (!b) = -signBool b := by
  cases b <;> norm_num
/-- Squaring `signBool b` gives `1`. -/
@[simp] theorem signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> norm_num
/-- `signBool b` takes values in `{1, -1}`. -/
theorem signBool_eq_one_or_neg_one (b : Bool) : signBool b = 1 ∨ signBool b = -1 := by
  cases b <;> simp
/-- `signBool` is injective. -/
theorem signBool_injective : Function.Injective signBool := fun a b h ↦ by
  cases a <;> cases b <;> first | rfl | norm_num at h

/-- Antipodal involution on facet vertices `Fin n × Bool`, flipping the facet orientation. -/
@[expose] def flipVertex {n : ℕ} (u : Fin n × Bool) : Fin n × Bool := (u.1, !u.2)

/-- Definitional equation for `flipVertex`. -/
theorem flipVertex_def {n : ℕ} (u : Fin n × Bool) : flipVertex u = (u.1, !u.2) := rfl
/-- `flipVertex` preserves the coordinate axis. -/
@[simp, grind =] theorem flipVertex_fst {n : ℕ} (u : Fin n × Bool) : (flipVertex u).1 = u.1 := rfl
/-- `flipVertex` negates the facet orientation. -/
@[simp, grind =] theorem flipVertex_snd {n : ℕ} (u : Fin n × Bool) :
    (flipVertex u).2 = !u.2 := rfl
/-- `flipVertex` is an involution. -/
@[simp, grind =] theorem flipVertex_flipVertex {n : ℕ} (u : Fin n × Bool) :
    flipVertex (flipVertex u) = u := by cases u; simp [flipVertex]
/-- `flipVertex` has no fixed points. -/
theorem flipVertex_ne_self {n : ℕ} (u : Fin n × Bool) : flipVertex u ≠ u := by
  cases u with | mk i b => cases b <;> simp [flipVertex]

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp at h ⊢

private lemma abs_sign_mul_ne {p q σ : ℝ} (hp : 0 < p) (hpq : p < q) (hσ : σ = 1 ∨ σ = -1) :
    |σ * (p + q) / 2| ≠ (q - p) / 2 := by
  rcases hσ with rfl | rfl
  · rw [one_mul, abs_of_pos (by linarith)]; linarith
  · rw [neg_one_mul, neg_div, abs_neg, abs_of_pos (by linarith)]; linarith

/-! ### Touching big-cube centers and the neighbour map `ν` -/

section TouchingCenters

variable {n : ℕ} {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
variable (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
variable (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
variable {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯)

/-- Center of the unique big cube `(c, q) ∈ 𝒯` properly touching the small cube `(s, p) ∈ 𝒯`
along the facet indexed by `u = (i, b) : Fin n × Bool`. -/
@[expose] def touchingBigCenter (u : Fin n × Bool) : Fin n → ℝ :=
  (existsUnique_bigCube_touching_small_facet hlat hsides hp hpq hbig hs u.1 u.2).choose

/-- Definitional equation for `touchingBigCenter`. -/
theorem touchingBigCenter_def (u : Fin n × Bool) :
    touchingBigCenter hlat hsides hp hpq hbig hs u =
      (existsUnique_bigCube_touching_small_facet hlat hsides hp hpq hbig hs u.1 u.2).choose := rfl

/-- Defining specification of `touchingBigCenter`. -/
theorem touchingBigCenter_spec (u : Fin n × Bool) :
    (touchingBigCenter hlat hsides hp hpq hbig hs u, q) ∈ 𝒯 ∧
    HypercubesProperlyTouch s p (touchingBigCenter hlat hsides hp hpq hbig hs u) q ∧
    touchingBigCenter hlat hsides hp hpq hbig hs u u.1 - s u.1 = signBool u.2 * (p + q) / 2 :=
  (existsUnique_bigCube_touching_small_facet hlat hsides hp hpq hbig hs u.1 u.2).choose_spec.1

/-- `touchingBigCenter u` is the center of a big cube in `𝒯`. -/
theorem touchingBigCenter_mem (u : Fin n × Bool) :
    (touchingBigCenter hlat hsides hp hpq hbig hs u, q) ∈ 𝒯 :=
  (touchingBigCenter_spec hlat hsides hp hpq hbig hs u).1

/-- The big cube at `touchingBigCenter u` properly touches `(s, p)`. -/
theorem touchingBigCenter_properlyTouch (u : Fin n × Bool) :
    HypercubesProperlyTouch s p (touchingBigCenter hlat hsides hp hpq hbig hs u) q :=
  (touchingBigCenter_spec hlat hsides hp hpq hbig hs u).2.1

/-- The axis coordinate of `touchingBigCenter u - s` is `signBool u.2 * (p + q) / 2`. -/
theorem touchingBigCenter_axis_coord (u : Fin n × Bool) :
    touchingBigCenter hlat hsides hp hpq hbig hs u u.1 - s u.1 = signBool u.2 * (p + q) / 2 :=
  (touchingBigCenter_spec hlat hsides hp hpq hbig hs u).2.2

/-- Uniqueness characterization of `touchingBigCenter`. -/
theorem touchingBigCenter_eq_of_spec {b : Fin n → ℝ} {u : Fin n × Bool}
    (hb : (b, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch s p b q)
    (hcoord : b u.1 - s u.1 = signBool u.2 * (p + q) / 2) :
    b = touchingBigCenter hlat hsides hp hpq hbig hs u :=
  (existsUnique_bigCube_touching_small_facet hlat hsides hp hpq hbig hs u.1 u.2).choose_spec.2
    b ⟨hb, htouch, hcoord⟩

/-- Off-axis coordinates of `touchingBigCenter` differ from `s` by `±(q - p) / 2`. -/
theorem touchingBigCenter_other_coord (u : Fin n × Bool) {j : Fin n} (hj : j ≠ u.1) :
    |touchingBigCenter hlat hsides hp hpq hbig hs u j - s j| = (q - p) / 2 := by
  obtain ⟨k, _, hother⟩ := coords_of_small_big_properlyTouch hlat hsides hp hpq hs
    (touchingBigCenter_mem hlat hsides hp hpq hbig hs u)
    (touchingBigCenter_properlyTouch hlat hsides hp hpq hbig hs u)
  have hku : k = u.1 := by
    by_contra hne
    exact abs_sign_mul_ne hp hpq (signBool_eq_one_or_neg_one u.2)
      (touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs u ▸ hother u.1 (Ne.symm hne))
  exact hother j (hku ▸ hj)

/-- Distinct facet indices yield distinct touching big-cube centers. -/
theorem touchingBigCenter_injective :
    Function.Injective (touchingBigCenter hlat hsides hp hpq hbig hs) := fun u v huv ↦ by
  have h1 : u.1 = v.1 := by
    by_contra hne
    have ho := touchingBigCenter_other_coord hlat hsides hp hpq hbig hs v hne
    rw [← huv, touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs u] at ho
    exact abs_sign_mul_ne hp hpq (signBool_eq_one_or_neg_one u.2) ho
  have hu := touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs u
  have hv := touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs v
  rw [huv, h1] at hu; exact Prod.ext h1 (signBool_injective (by nlinarith))

/-- Every big cube properly touching `(s, p)` is indexed by a unique facet vertex `u`. -/
theorem existsUnique_touchingBigCenter_of_properlyTouch {b : Fin n → ℝ}
    (hb : (b, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch s p b q) :
    ∃! u : Fin n × Bool, b = touchingBigCenter hlat hsides hp hpq hbig hs u := by
  obtain ⟨i, hi, _⟩ := coords_of_small_big_properlyTouch hlat hsides hp hpq hs hb htouch
  suffices ∃ u, b = touchingBigCenter hlat hsides hp hpq hbig hs u by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu, fun v hv ↦
      touchingBigCenter_injective hlat hsides hp hpq hbig hs (hv.symm.trans hu)⟩
  rcases (abs_eq (by linarith : 0 ≤ (p + q) / 2)).mp hi with hpos | hneg
  · exact ⟨(i, true), touchingBigCenter_eq_of_spec hlat hsides hp hpq hbig hs hb htouch
      (by simp [hpos])⟩
  · exact ⟨(i, false), touchingBigCenter_eq_of_spec hlat hsides hp hpq hbig hs hb htouch
      (by simp; linarith)⟩

/-- Antipodal symmetry of touching big-cube centers around the small cube center `s`. -/
theorem touchingBigCenter_flipVertex (u : Fin n × Bool) :
    touchingBigCenter hlat hsides hp hpq hbig hs (flipVertex u) =
      2 • s - touchingBigCenter hlat hsides hp hpq hbig hs u := by
  let b := touchingBigCenter hlat hsides hp hpq hbig hs u
  have ⟨hb, htouch, hu⟩ := touchingBigCenter_spec hlat hsides hp hpq hbig hs u
  have hopp_mem : (2 • s - b, q) ∈ 𝒯 := by
    have h := lemma5_opposite_big_cube hlat hsides hp hpq hs
      (show (s + (b - s), q) ∈ 𝒯 by simpa using hb)
      (show HypercubesProperlyTouch s p (s + (b - s)) q by simpa using htouch)
    rwa [show s - (b - s) = 2 • s - b by rw [two_nsmul]; abel] at h
  have habs : ∀ j : Fin n, |s j - (2 • s - b) j| = |s j - b j| := fun j ↦ by
    rw [two_nsmul, show s j - (s + s - b) j = -(s j - b j) by simp; ring, abs_neg]
  have hopp_touch : HypercubesProperlyTouch s p (2 • s - b) q := by
    rcases hypercubesProperlyTouch_iff.mp htouch with ⟨i, hi, ho⟩
    exact hypercubesProperlyTouch_iff.mpr
      ⟨i, (habs i).trans hi, fun j hj ↦ (habs j).trans_lt (ho j hj)⟩
  exact (touchingBigCenter_eq_of_spec hlat hsides hp hpq hbig hs hopp_mem hopp_touch (by
    simp only [flipVertex_fst, flipVertex_snd, signBool_not, two_nsmul,
      Pi.sub_apply, Pi.add_apply]; linarith)).symm

private lemma nuStep_coords_of_isNuNeighbour {u v : Fin n × Bool}
    (hnu : IsNuNeighbour p q s
      (touchingBigCenter hlat hsides hp hpq hbig hs u)
      (touchingBigCenter hlat hsides hp hpq hbig hs v)) :
    v.1 ≠ u.1 ∧
    touchingBigCenter hlat hsides hp hpq hbig hs v -
        touchingBigCenter hlat hsides hp hpq hbig hs u =
      (-signBool u.2 * q) • Pi.single u.1 (1 : ℝ) +
        (signBool v.2 * p) • Pi.single v.1 (1 : ℝ) ∧
    touchingBigCenter hlat hsides hp hpq hbig hs v u.1 - s u.1 =
      -signBool u.2 * (q - p) / 2 := by
  let c := touchingBigCenter hlat hsides hp hpq hbig hs
  have hid : ∀ {w : Fin n × Bool} {a : Fin n} {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      c w a - s a = σ * (p + q) / 2 → a = w.1 ∧ σ = signBool w.2 := fun {w a σ} hσ hca ↦ by
    have ha : a = w.1 := by
      by_contra hne
      exact abs_sign_mul_ne hp hpq hσ
        (hca ▸ touchingBigCenter_other_coord hlat hsides hp hpq hbig hs w hne)
    subst ha
    have := hca.symm.trans (touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs w)
    exact ⟨rfl, by nlinarith⟩
  rcases isNuNeighbour_iff.mp hnu with ⟨k, j, σk, σj, hkj, hσk, hσj, hbk, hbj, _, hcv⟩
  obtain ⟨rfl, rfl⟩ := hid hσk hbk
  have hcvj : c v j - s j = σj * (p + q) / 2 := by
    have h1 := congr_fun hcv j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hkj), mul_zero, mul_one, add_zero] at h1
    linarith
  obtain ⟨rfl, rfl⟩ := hid hσj hcvj
  refine ⟨Ne.symm hkj, by rw [hcv]; abel, ?_⟩
  have h1 := congr_fun hcv u.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hkj, mul_zero, mul_one, add_zero] at h1
  linarith

end TouchingCenters

section NuStepAndGraph

variable {n : ℕ} (hn : 2 ≤ n) {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
variable (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
variable (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
variable {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯)

include hn

/-- Existence and uniqueness of the `ν`-neighbour vertex in `Fin n × Bool`. -/
theorem existsUnique_nuStep (u : Fin n × Bool) :
    ∃! u' : Fin n × Bool,
      IsNuNeighbour p q s
        (touchingBigCenter hlat hsides hp hpq hbig hs u)
        (touchingBigCenter hlat hsides hp hpq hbig hs u') := by
  obtain ⟨b', ⟨hb'_mem, hb'_nu⟩, hb'_uniq⟩ := existsUnique_nu_neighbour hn hlat hsides hp hpq hs
    (touchingBigCenter_mem hlat hsides hp hpq hbig hs u)
    (touchingBigCenter_properlyTouch hlat hsides hp hpq hbig hs u)
  obtain ⟨u', hu'_eq, _⟩ :=
    existsUnique_touchingBigCenter_of_properlyTouch hlat hsides hp hpq hbig hs hb'_mem
      (hb'_nu.properlyTouch_right hp hpq)
  refine ⟨u', by dsimp only; rwa [← hu'_eq], fun v hv ↦ ?_⟩
  have hcv : touchingBigCenter hlat hsides hp hpq hbig hs v = b' :=
    hb'_uniq _ ⟨touchingBigCenter_mem hlat hsides hp hpq hbig hs v, hv⟩
  exact touchingBigCenter_injective hlat hsides hp hpq hbig hs (hcv.trans hu'_eq)

/-- The neighbour map `ν : Fin n × Bool → Fin n × Bool` sending each facet vertex `u` to the
unique vertex `u'` with `IsNuNeighbour p q s (touchingBigCenter u) (touchingBigCenter u')`. -/
@[expose] def nuStep (u : Fin n × Bool) : Fin n × Bool :=
  (existsUnique_nuStep hn hlat hsides hp hpq hbig hs u).choose

/-- Definitional equation for `nuStep`. -/
theorem nuStep_def (u : Fin n × Bool) :
    nuStep hn hlat hsides hp hpq hbig hs u =
      (existsUnique_nuStep hn hlat hsides hp hpq hbig hs u).choose := rfl

/-- `nuStep u` satisfies `IsNuNeighbour` relative to `u`. -/
theorem nuStep_isNuNeighbour (u : Fin n × Bool) :
    IsNuNeighbour p q s
      (touchingBigCenter hlat hsides hp hpq hbig hs u)
      (touchingBigCenter hlat hsides hp hpq hbig hs
        (nuStep hn hlat hsides hp hpq hbig hs u)) :=
  (existsUnique_nuStep hn hlat hsides hp hpq hbig hs u).choose_spec.1

/-- Uniqueness characterization of `nuStep`. -/
theorem nuStep_eq_of_isNuNeighbour {u v : Fin n × Bool}
    (hnu : IsNuNeighbour p q s
      (touchingBigCenter hlat hsides hp hpq hbig hs u)
      (touchingBigCenter hlat hsides hp hpq hbig hs v)) :
    v = nuStep hn hlat hsides hp hpq hbig hs u :=
  (existsUnique_nuStep hn hlat hsides hp hpq hbig hs u).choose_spec.2 v hnu

/-- The neighbour map `nuStep` changes the coordinate axis at every step. -/
theorem nuStep_fst_ne (u : Fin n × Bool) :
    (nuStep hn hlat hsides hp hpq hbig hs u).1 ≠ u.1 :=
  (nuStep_coords_of_isNuNeighbour hlat hsides hp hpq hbig hs
    (nuStep_isNuNeighbour hn hlat hsides hp hpq hbig hs u)).1

/-- Difference vector identity along an edge `(u, ν(u))` of `G`. -/
theorem touchingBigCenter_nuStep_sub (u : Fin n × Bool) :
    touchingBigCenter hlat hsides hp hpq hbig hs (nuStep hn hlat hsides hp hpq hbig hs u) -
        touchingBigCenter hlat hsides hp hpq hbig hs u =
      (-signBool u.2 * q) • Pi.single u.1 (1 : ℝ) +
        (signBool (nuStep hn hlat hsides hp hpq hbig hs u).2 * p) •
          Pi.single (nuStep hn hlat hsides hp hpq hbig hs u).1 (1 : ℝ) :=
  (nuStep_coords_of_isNuNeighbour hlat hsides hp hpq hbig hs
    (nuStep_isNuNeighbour hn hlat hsides hp hpq hbig hs u)).2.1

/-- Coordinate of `c(ν(u)) - s` along the previous axis `u.1`. -/
theorem touchingBigCenter_nuStep_prev_coord (u : Fin n × Bool) :
    touchingBigCenter hlat hsides hp hpq hbig hs (nuStep hn hlat hsides hp hpq hbig hs u) u.1 -
        s u.1 =
      -signBool u.2 * (q - p) / 2 :=
  (nuStep_coords_of_isNuNeighbour hlat hsides hp hpq hbig hs
    (nuStep_isNuNeighbour hn hlat hsides hp hpq hbig hs u)).2.2

/-- The neighbour map `nuStep` commutes with the antipodal vertex flip. -/
theorem nuStep_flipVertex (u : Fin n × Bool) :
    nuStep hn hlat hsides hp hpq hbig hs (flipVertex u) =
      flipVertex (nuStep hn hlat hsides hp hpq hbig hs u) := by
  have href := (isNuNeighbour_pointReflection_iff p q s _ _).mpr
    (nuStep_isNuNeighbour hn hlat hsides hp hpq hbig hs u)
  rw [← touchingBigCenter_flipVertex hlat hsides hp hpq hbig hs u,
    ← touchingBigCenter_flipVertex hlat hsides hp hpq hbig hs
      (nuStep hn hlat hsides hp hpq hbig hs u)] at href
  exact (nuStep_eq_of_isNuNeighbour hn hlat hsides hp hpq hbig hs href).symm

/-- Iterates of `nuStep` commute with the antipodal vertex flip. -/
theorem nuStep_iterate_flipVertex (k : ℕ) (u : Fin n × Bool) :
    (nuStep hn hlat hsides hp hpq hbig hs)^[k] (flipVertex u) =
      flipVertex ((nuStep hn hlat hsides hp hpq hbig hs)^[k] u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      nuStep_flipVertex hn hlat hsides hp hpq hbig hs u, ih]

/-! ### Directed functional graph `G` and Lemma 7 (corrected) -/

/-- The directed edge set `{(u, ν(u)) | u ∈ Fin n × Bool}` of the functional graph `G` on the
`2n` touching big-cube facets around `(s, p)`. -/
@[expose] def nuGraphEdges : Set ((Fin n × Bool) × (Fin n × Bool)) :=
  {e | e.2 = nuStep hn hlat hsides hp hpq hbig hs e.1}

/-- Definitional equation for `nuGraphEdges`. -/
theorem nuGraphEdges_def :
    nuGraphEdges hn hlat hsides hp hpq hbig hs =
      {e | e.2 = nuStep hn hlat hsides hp hpq hbig hs e.1} := rfl

/-- Membership characterization for `nuGraphEdges`. -/
@[simp, grind =]
theorem mem_nuGraphEdges_iff {e : (Fin n × Bool) × (Fin n × Bool)} :
    e ∈ nuGraphEdges hn hlat hsides hp hpq hbig hs ↔
      e.2 = nuStep hn hlat hsides hp hpq hbig hs e.1 := Iff.rfl

/-- Every vertex of the directed graph `G` has out-degree one. -/
theorem nuGraphEdges_outDegree_one (u : Fin n × Bool) :
    ∃! v : Fin n × Bool, (u, v) ∈ nuGraphEdges hn hlat hsides hp hpq hbig hs :=
  ⟨nuStep hn hlat hsides hp hpq hbig hs u, rfl, fun _ hv ↦ hv⟩

end NuStepAndGraph

/-- Abstract cycle-structure argument for the global neighbour graph `G`, factored away from
`Classical.choose` terms so the cycle analysis runs on opaque maps `f` and `c`. -/
private lemma cycle_of_nu_props {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (f : Fin n × Bool → Fin n × Bool) (c : Fin n × Bool → Fin n → ℝ) (s : Fin n → ℝ)
    (hflip_c : ∀ u, c (flipVertex u) = 2 • s - c u)
    (hflip_f : ∀ k u, f^[k] (flipVertex u) = flipVertex (f^[k] u))
    (hsub : ∀ u, c (f u) - c u =
      (-signBool u.2 * q) • Pi.single u.1 (1 : ℝ) +
        (signBool (f u).2 * p) • Pi.single (f u).1 (1 : ℝ))
    (haxis : ∀ u, c u u.1 - s u.1 = signBool u.2 * (p + q) / 2)
    (hother : ∀ u (j : Fin n), j ≠ u.1 → |c u j - s j| = (q - p) / 2) :
    Function.Bijective f ∧
    (∀ u, f^[n] u = flipVertex u) ∧
    (∀ u, f^[2 * n] u = u) ∧
    (∀ u₀, Function.Bijective (fun k : Fin (2 * n) ↦ f^[k.val] u₀)) ∧
    (∀ u₀, Function.Bijective (fun k : Fin n ↦ (f^[k.val] u₀).1)) := by
  classical
  -- Step 1: Extract a periodic vertex `u₀` with minimal positive period `m`.
  let w₀ : Fin n × Bool := (⟨0, by omega⟩, false)
  obtain ⟨a₀, b₀, hab₀, hfab₀⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (2 * n + 1) ↦ f^[k.val] w₀) (by simp [Fintype.card_prod]; omega)
  have hex_per : ∃ u₀ : Fin n × Bool, ∃ M : ℕ, 0 < M ∧ f^[M] u₀ = u₀ := by
    wlog hlt : a₀.val < b₀.val generalizing a₀ b₀
    · exact this b₀ a₀ hab₀.symm hfab₀.symm (by have := Fin.val_ne_of_ne hab₀; omega)
    exact ⟨f^[a₀.val] w₀, b₀.val - a₀.val, by omega, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hfab₀.symm⟩
  obtain ⟨u₀, hper⟩ := hex_per
  let m : ℕ := Nat.find hper
  obtain ⟨hm_pos, hm_eq⟩ : 0 < m ∧ f^[m] u₀ = u₀ := Nat.find_spec hper
  have hm_min : ∀ k, 0 < k → k < m → f^[k] u₀ ≠ u₀ := fun k hk0 hkm h ↦
    Nat.find_min hper hkm ⟨hk0, h⟩
  let u : ℕ → Fin n × Bool := fun t ↦ f^[t] u₀
  have hu_succ : ∀ t, u (t + 1) = f (u t) := fun t ↦ Function.iterate_succ_apply' f t u₀
  have hu_inj : ∀ {i j : ℕ}, i < m → j < m → u i = u j → i = j := by
    intro i j hi hj hij; by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm (Ne.symm hne) (by omega)
    have h1 : f^[j - i] u₀ = u₀ := by
      calc f^[j - i] u₀ = f^[j - i] (f^[m] u₀) := by rw [hm_eq]
        _ = f^[m - i] (f^[j] u₀) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
                show (j - i) + m = (m - i) + j by omega]
        _ = u₀ := by
              rw [show f^[j] u₀ = f^[i] u₀ from hij.symm, ← Function.iterate_add_apply,
                show (m - i) + i = m by omega, hm_eq]
    exact hm_min (j - i) (by omega) (by omega) h1
  -- Step 2: Full-cycle telescoping implies every axis appears with both signs.
  let w : ℕ → Fin n → ℝ := fun t ↦ signBool (u t).2 • Pi.single (u t).1 (1 : ℝ)
  have hdiff_step : ∀ t, c (u (t + 1)) - c (u t) = (-q) • w t + p • w (t + 1) := fun t ↦ by
    rw [hu_succ t, hsub (u t)]
    simp only [w, smul_smul, hu_succ t]; congr 1 <;> congr 1 <;> ring
  have hw_shift : ∑ t ∈ Finset.range m, w (t + 1) = ∑ t ∈ Finset.range m, w t :=
    add_right_cancel (by
      rw [← Finset.sum_range_succ' w m, Finset.sum_range_succ w m]; simp [w, u, hm_eq])
  have hsum_w : ∑ t ∈ Finset.range m, w t = 0 := by
    have htel : ∑ t ∈ Finset.range m, (c (u (t + 1)) - c (u t)) = 0 := by
      rw [Finset.sum_range_sub (fun t ↦ c (u t)) m]; simp [u, hm_eq]
    have hcomb : ∑ t ∈ Finset.range m, (c (u (t + 1)) - c (u t)) =
        (p - q) • ∑ t ∈ Finset.range m, w t := by
      simp_rw [hdiff_step, Finset.sum_add_distrib, ← Finset.smul_sum, hw_shift, ← add_smul]
      congr 1; ring
    exact (smul_eq_zero.mp (hcomb.symm.trans htel)).resolve_left (by linarith)
  let S : Finset (Fin n × Bool) := (Finset.range m).image u
  have hsum_S : ∀ a : Fin n, ∑ v ∈ S, (if a = v.1 then signBool v.2 else 0) = 0 := fun a ↦ by
    have hcoord := congr_fun hsum_w a
    rw [Finset.sum_apply, Pi.zero_apply] at hcoord
    rw [Finset.sum_image (fun i hi j hj hij ↦
      hu_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij)]
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hcoord
    simp only [w, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> simp
  have himp_pair : ∀ (a : Fin n) (b : Bool), (a, b) ∈ S → (a, !b) ∈ S := fun a b hb ↦ by
    by_contra hnb
    have h1 := hsum_S a
    rw [Finset.sum_eq_single (a, b)] at h1
    · cases b <;> simp at h1
    · intro v hv hne; split_ifs with hav
      · exfalso; by_cases hv2 : v.2 = b
        · exact hne (Prod.ext hav.symm hv2)
        · exact hnb ((Prod.ext hav (bool_eq_not_of_ne (Ne.symm hv2)).symm : (a, !b) = v) ▸ hv)
      · rfl
    · exact fun h ↦ (h hb).elim
  -- Step 3: Antipodal half-period `m = 2 * d` and distinct axes on `0..d-1`.
  obtain ⟨d, hd_lt, (hud : u d = flipVertex u₀)⟩ := Finset.mem_image.mp
    (himp_pair u₀.1 u₀.2 (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩))
  have hdm : d < m := Finset.mem_range.mp hd_lt
  have hd_pos : 0 < d := by
    by_contra hd0; rw [show d = 0 by omega] at hud; exact flipVertex_ne_self u₀ hud.symm
  have h2d_eq : f^[2 * d] u₀ = u₀ := by
    rw [two_mul, Function.iterate_add_apply, show f^[d] u₀ = flipVertex u₀ from hud, hflip_f d u₀,
      show f^[d] u₀ = flipVertex u₀ from hud, flipVertex_flipVertex]
  have hm_eq_2d : m = 2 * d := by
    rcases lt_trichotomy (2 * d) m with hlt | heq | hgt
    · exact (hm_min (2 * d) (by omega) hlt h2d_eq).elim
    · exact heq.symm
    · have hsub' : f^[2 * d - m] u₀ = u₀ := by
        calc f^[2 * d - m] u₀ = f^[2 * d - m] (f^[m] u₀) := by rw [hm_eq]
          _ = u₀ := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, h2d_eq]
      exact (hm_min (2 * d - m) (by omega) (by omega) hsub').elim
  have hu_add_d : ∀ t, u (t + d) = flipVertex (u t) := fun t ↦ by
    change f^[t + d] u₀ = flipVertex (f^[t] u₀)
    rw [Function.iterate_add_apply, show f^[d] u₀ = flipVertex u₀ from hud, hflip_f t u₀]
  have haxis_inj : Function.Injective (fun t : Fin d ↦ (u t.val).1) := fun t₁ t₂ ht ↦ by
    by_cases h2 : (u t₁.val).2 = (u t₂.val).2
    · exact Fin.ext (hu_inj (by omega) (by omega) (Prod.ext ht h2))
    · have hflip_eq : u t₂.val = u (t₁.val + d) := by
        rw [hu_add_d t₁.val]; exact Prod.ext ht.symm (bool_eq_not_of_ne h2)
      have := hu_inj (by omega) (by omega) hflip_eq; exact (show False by omega).elim
  -- Step 4: Half-cycle telescope shows all `n` axes appear in `{0, ..., d - 1}`, so `d = n`.
  have haxis_surj : Function.Surjective (fun t : Fin d ↦ (u t.val).1) := fun a ↦ by
    by_contra ha; push Not at ha
    have hzero_a : (c (u d) - c (u 0)) a = 0 := by
      rw [← Finset.sum_range_sub (fun t ↦ c (u t)) d, Finset.sum_apply]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htd : t < d := Finset.mem_range.mp ht
      have ht_ne : a ≠ (u t).1 := fun h ↦ ha ⟨t, htd⟩ h.symm
      have ht1_ne : a ≠ (u (t + 1)).1 := by
        by_cases hlt : t + 1 < d
        · exact fun h ↦ ha ⟨t + 1, hlt⟩ h.symm
        · rw [show t + 1 = d by omega, hud, flipVertex_fst]; exact fun h ↦ ha ⟨0, hd_pos⟩ h.symm
      rw [hdiff_step t]
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        ht_ne, ht1_ne, ↓reduceIte, mul_zero, add_zero]
    have hne_s : c u₀ a - s a ≠ 0 := by
      by_cases hau : a = u₀.1
      · subst hau; rw [haxis u₀]
        rcases signBool_eq_one_or_neg_one u₀.2 with h | h <;> rw [h] <;> linarith
      · have ho := hother u₀ a hau; intro h0; rw [h0, abs_zero] at ho; linarith
    change c (u d) a - c u₀ a = 0 at hzero_a
    rw [hud, hflip_c u₀, two_nsmul] at hzero_a
    simp only [Pi.sub_apply, Pi.add_apply] at hzero_a
    exact hne_s (by linarith)
  have hd_eq_n : d = n := by simpa using Fintype.card_of_bijective ⟨haxis_inj, haxis_surj⟩
  have hm_eq_2n : m = 2 * n := by omega
  have hun : f^[n] u₀ = flipVertex u₀ := (congr_arg (fun k ↦ f^[k] u₀) hd_eq_n.symm).trans hud
  -- Step 5: Global cycle properties for every vertex `v : Fin n × Bool`.
  have hu_bij : Function.Bijective (fun k : Fin (2 * n) ↦ f^[k.val] u₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (hu_inj (by omega) (by omega) hij),
        by simp [Fintype.card_prod, mul_comm]⟩
  have hiter_n : ∀ v : Fin n × Bool, f^[n] v = flipVertex v := fun v ↦ by
    obtain ⟨k, rfl⟩ := hu_bij.2 v
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hun, hflip_f]
  have hiter_2n : ∀ v : Fin n × Bool, f^[2 * n] v = v := fun v ↦ by
    rw [two_mul, Function.iterate_add_apply, hiter_n, hiter_n, flipVertex_flipVertex]
  have hf_bij : Function.Bijective f := Function.bijective_iff_has_inverse.mpr ⟨f^[2 * n - 1],
    fun v ↦ by rw [← Function.iterate_succ_apply f, Nat.succ_eq_add_one,
      show 2 * n - 1 + 1 = 2 * n by omega, hiter_2n],
    fun v ↦ by rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one,
      show 2 * n - 1 + 1 = 2 * n by omega, hiter_2n]⟩
  have horbit_bij : ∀ v₀ : Fin n × Bool,
      Function.Bijective (fun k : Fin (2 * n) ↦ f^[k.val] v₀) := fun v₀ ↦ by
    obtain ⟨r, rfl⟩ := hu_bij.2 v₀
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ ?_, by simp [Fintype.card_prod, mul_comm]⟩
    have hcomm : ∀ t : ℕ, f^[t] (f^[r.val] u₀) = f^[r.val] (f^[t] u₀) := fun t ↦ by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    dsimp only at hij; rw [hcomm i.val, hcomm j.val] at hij
    exact hu_bij.1 (hf_bij.1.iterate r.val hij)
  have haxis_bij : ∀ v₀ : Fin n × Bool,
      Function.Bijective (fun k : Fin n ↦ (f^[k.val] v₀).1) := fun v₀ ↦ by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
    dsimp only at hij
    have horb : ∀ {a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n),
        f^[a] v₀ = f^[b] v₀ → a = b := fun {a b} ha hb heq ↦
      congr_arg Fin.val ((horbit_bij v₀).1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
    by_cases h2 : (f^[i.val] v₀).2 = (f^[j.val] v₀).2
    · exact Fin.ext (horb (by omega) (by omega) (Prod.ext hij h2))
    · have hfeq : f^[j.val] v₀ = f^[n + i.val] v₀ := by
        rw [Function.iterate_add_apply, hiter_n]; exact Prod.ext hij.symm (bool_eq_not_of_ne h2)
      have := horb (a := j.val) (b := n + i.val) (by omega) (by omega) hfeq; omega
  exact ⟨hf_bij, hiter_n, hiter_2n, horbit_bij, haxis_bij⟩

/-- **Global cycle structure of `ν` (corrected)**: the directed functional graph `G` of `nuStep`
on `Fin n × Bool` is a single directed cycle of length `2 * n` whose half-period is the antipodal
involution `u ↦ (u.1, !u.2)`. -/
theorem lemma7_nu_cycle {n : ℕ} (hn : 2 ≤ n) {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
    {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) :
    let f := nuStep hn hlat hsides hp hpq hbig hs
    Function.Bijective f ∧
    (∀ u, f^[n] u = flipVertex u) ∧
    (∀ u, f^[2 * n] u = u) ∧
    (∀ u₀, Function.Bijective (fun k : Fin (2 * n) ↦ f^[k.val] u₀)) ∧
    (∀ u₀, Function.Bijective (fun k : Fin n ↦ (f^[k.val] u₀).1)) :=
  cycle_of_nu_props hn hp hpq
    (nuStep hn hlat hsides hp hpq hbig hs)
    (touchingBigCenter hlat hsides hp hpq hbig hs) s
    (touchingBigCenter_flipVertex hlat hsides hp hpq hbig hs)
    (nuStep_iterate_flipVertex hn hlat hsides hp hpq hbig hs)
    (touchingBigCenter_nuStep_sub hn hlat hsides hp hpq hbig hs)
    (touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs)
    (fun u _ hj ↦ touchingBigCenter_other_coord hlat hsides hp hpq hbig hs u hj)

/-! ### Counterexample to the cycle-length typo (`n` vs `2n`) -/

/-- Counterexample showing that for `standardPythagoreanTiling 2 1 2` (`n = 2`, `p = 1`, `q = 2`,
a unilateral two-size lattice hypercube tiling), the directed functional graph `G` of `nuStep`
around the small cube `pythagoreanSmallCenter 2 1 2` has exact cycle length `2 * n = 4` rather
than `n = 2`: `nuStep^[2] u ≠ u`, `nuStep^[4] u = u`, and no `0 < k < 4` fixes `u`. -/
theorem erratum_lemma7_cycle_length_ne_n :
    let 𝒯 := standardPythagoreanTiling 2 1 2
    have hlat : IsLatticeHypercubeTiling 𝒯 :=
      isLatticeHypercubeTiling_standardPythagoreanTiling le_rfl one_pos (by norm_num)
    have hsides : ∀ t ∈ 𝒯, t.2 = 1 ∨ t.2 = 2 := fun t ht ↦
      (mem_standardPythagoreanTiling_iff.mp ht).elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1)
    have hbig : ∃ c, (c, (2 : ℝ)) ∈ 𝒯 :=
      ⟨pythagoreanBigCenter 2 2, mem_standardPythagoreanTiling_iff.mpr
        (Or.inl ⟨rfl, 0, (matrixLattice _).zero_mem, by simp⟩)⟩
    have hs : (pythagoreanSmallCenter 2 1 2, (1 : ℝ)) ∈ 𝒯 :=
      mem_standardPythagoreanTiling_iff.mpr (Or.inr ⟨rfl, 0, (matrixLattice _).zero_mem, by simp⟩)
    let f := nuStep (n := 2) le_rfl hlat hsides one_pos (by norm_num) hbig hs
    IsUnilateralHypercubeTiling 𝒯 ∧
    ∀ u : Fin 2 × Bool,
      f^[2] u ≠ u ∧ f^[4] u = u ∧ ∀ k : ℕ, 0 < k → k < 4 → f^[k] u ≠ u := by
  intro 𝒯 hlat hsides hbig hs f
  refine ⟨isUnilateral_standardPythagoreanTiling le_rfl one_pos (by norm_num), fun u ↦ ?_⟩
  obtain ⟨_, hiter2, hiter4, horbit, _⟩ :=
    lemma7_nu_cycle (n := 2) le_rfl hlat hsides one_pos (by norm_num) hbig hs
  refine ⟨by rw [hiter2 u]; exact flipVertex_ne_self u, hiter4 u, fun k hk0 hk4 heq ↦ ?_⟩
  have hval := congr_arg (Fin.val : Fin 4 → ℕ)
    ((horbit u).1 (a₁ := (⟨k, hk4⟩ : Fin 4)) (a₂ := (⟨0, by omega⟩ : Fin 4)) heq)
  dsimp at hval; omega

/-! ### Fundamental-domain volume identity and lattice unimodularity -/

section LatticeUniqueness

variable {n : ℕ}

private lemma vadd_coset_eq_of_mem {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    {c₀ a : G} (ha : a ∈ c₀ +ᵥ (L : Set G)) :
    a +ᵥ (L : Set G) = c₀ +ᵥ (L : Set G) := by
  rcases ha with ⟨w, hw, rfl⟩
  ext x; simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨w + u, L.add_mem hw hu, by rw [← hx]; abel⟩,
    fun ⟨u, hu, hx⟩ ↦ ⟨u - w, L.sub_mem hu hw, by rw [← hx]; abel⟩⟩

private lemma coset_of_mem_tiling {𝒯 : Set ((Fin n → ℝ) × ℝ)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hcosets : ∀ r : ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} = ∅ ∨
      ∃ c₀ : Fin n → ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} =
        c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ)))
    {a : Fin n → ℝ} {r : ℝ} (ha : (a, r) ∈ 𝒯) :
    {c : Fin n → ℝ | (c, r) ∈ 𝒯} = a +ᵥ (matrixLattice B : Set (Fin n → ℝ)) := by
  rcases hcosets r with hempty | ⟨c₀, hc₀⟩
  · exact (Set.notMem_empty a (hempty ▸ (show a ∈ {c | (c, r) ∈ 𝒯} from ha))).elim
  · rw [hc₀]
    exact (vadd_coset_eq_of_mem (matrixLattice B)
      (hc₀ ▸ (show a ∈ {c | (c, r) ∈ 𝒯} from ha))).symm

/-- Fundamental-domain volume identity: if `𝒯` is a two-size lattice hypercube tiling generated by
a nonsingular matrix `B` with side lengths `0 < p < q` (both present), then
`|B.det| = p ^ n + q ^ n`. -/
theorem abs_det_eq_of_two_size_lattice_tiling {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (hcosets : ∀ r : ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} = ∅ ∨
      ∃ c₀ : Fin n → ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} =
        c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ)))
    (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    {s b₀ : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) (hb₀ : (b₀, q) ∈ 𝒯) :
    |B.det| = p ^ n + q ^ n := by
  have hq : 0 < q := hp.trans hpq; have : Countable (matrixLattice B) := countable_matrixLattice B
  have hcp := coset_of_mem_tiling hcosets hs; have hcq := coset_of_mem_tiling hcosets hb₀
  let F : Set (Fin n → ℝ) := closedHypercube b₀ q ∪ closedHypercube s p
  have hshift_in : ∀ {x c a : Fin n → ℝ} {r : ℝ}, x ∈ closedHypercube c r →
      c ∈ a +ᵥ (matrixLattice B : Set (Fin n → ℝ)) →
      ∃ g : matrixLattice B, g +ᵥ x ∈ closedHypercube a r := by
    rintro x c a r hxc ⟨v, hv, hvc⟩
    refine ⟨⟨-v, (matrixLattice B).neg_mem hv⟩, ?_⟩
    have hmem : (-v) +ᵥ x ∈ (-v) +ᵥ closedHypercube c r := Set.vadd_mem_vadd_set hxc
    rw [vadd_closedHypercube] at hmem
    simpa [vadd_eq_add, show -v + c = a by rw [← hvc]; simp [vadd_eq_add]] using hmem
  have hF_cov : ∀ᵐ x ∂volume, ∃ g : matrixLattice B, g +ᵥ x ∈ F :=
    Filter.Eventually.of_forall fun x ↦ by
      obtain ⟨t, ht, hxt⟩ := h𝒯.covers x
      rcases hsides t ht with htp | htq
      · obtain ⟨g, hg⟩ := hshift_in (htp ▸ hxt) (hcp ▸ (htp ▸ ht : t.1 ∈ {c | (c, p) ∈ 𝒯}))
        exact ⟨g, Or.inr hg⟩
      · obtain ⟨g, hg⟩ := hshift_in (htq ▸ hxt) (hcq ▸ (htq ▸ ht : t.1 ∈ {c | (c, q) ∈ 𝒯}))
        exact ⟨g, Or.inl hg⟩
  have hF_disj : ∀ g : matrixLattice B, g ≠ 0 → AEDisjoint volume (g +ᵥ F) F := fun g hg ↦ by
    have hv0 : (g : Fin n → ℝ) ≠ 0 := fun h0 ↦ hg (Subtype.ext h0)
    have hmem_add : ∀ {a : Fin n → ℝ} {r : ℝ},
        {c | (c, r) ∈ 𝒯} = a +ᵥ (matrixLattice B : Set (Fin n → ℝ)) →
        ((g : Fin n → ℝ) + a, r) ∈ 𝒯 := fun {a r} hcos ↦ by
      change (g : Fin n → ℝ) + a ∈ {c | (c, r) ∈ 𝒯}
      rw [hcos]; exact ⟨g.1, g.2, by simp [vadd_eq_add, add_comm]⟩
    have hgb := hmem_add hcq; have hgs := hmem_add hcp
    change volume (((g : Fin n → ℝ) +ᵥ (closedHypercube b₀ q ∪ closedHypercube s p)) ∩ F) = 0
    rw [Set.vadd_set_union, vadd_closedHypercube, vadd_closedHypercube,
      Set.union_inter_distrib_right, Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    exact measure_union_null (measure_union_null
      (h𝒯.2.2 _ hgb _ hb₀ fun h ↦ hv0 (by simpa using congr_arg Prod.fst h))
      (h𝒯.2.2 _ hgb _ hs fun h ↦ hpq.ne' (congr_arg Prod.snd h)))
      (measure_union_null
        (h𝒯.2.2 _ hgs _ hb₀ fun h ↦ hpq.ne (congr_arg Prod.snd h))
        (h𝒯.2.2 _ hgs _ hs fun h ↦ hv0 (by simpa using congr_arg Prod.fst h)))
  have hF_fd : IsAddFundamentalDomain (matrixLattice B) F volume := IsAddFundamentalDomain.mk''
    ((measurableSet_closedHypercube b₀ q).union
      (measurableSet_closedHypercube s p)).nullMeasurableSet
    hF_cov hF_disj (fun v ↦ (measurePreserving_vadd v volume).quasiMeasurePreserving)
  have hvol_F : volume F = ENNReal.ofReal (p ^ n + q ^ n) := by
    have hsum := measure_union_add_inter (μ := volume)
      (closedHypercube b₀ q) (measurableSet_closedHypercube s p)
    rw [h𝒯.2.2 _ hb₀ _ hs (fun h ↦ hpq.ne' (congr_arg Prod.snd h)), add_zero,
      volume_closedHypercube b₀ hq.le, volume_closedHypercube s hp.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm (q ^ n)] at hsum
    exact hsum
  have hvol_eq := hF_fd.measure_eq (isAddFundamentalDomain_matrixLattice hB)
  rw [hvol_F, volume_fundamentalDomain_matrixLattice B] at hvol_eq
  exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (abs_nonneg _)).mp hvol_eq).symm

/-- If `C = B * M` for an integer matrix `M` and `|C.det| = |B.det| ≠ 0`, then `M` is unimodular
and `matrixLattice C = matrixLattice B`. -/
theorem matrixLattice_eq_of_mul_int_eq_abs_det {B C : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hBM : C = B * M.map (Int.castRingHom ℝ)) (hdet : |C.det| = |B.det|) :
    matrixLattice C = matrixLattice B := by
  have hMdet_abs : |M.det| = 1 := by
    have hmul : |B.det| * |(M.det : ℝ)| = |B.det| * 1 := by
      rw [mul_one, ← abs_mul, ← hdet, hBM, Matrix.det_mul, Int.cast_det M]; rfl
    exact_mod_cast mul_left_cancel₀ (abs_ne_zero.mpr hB) hmul
  have hMdet_sq : M.det * M.det = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hMdet_abs with h | h <;> rw [h] <;> norm_num
  let N : Matrix (Fin n) (Fin n) ℤ := M.det • M.adjugate
  have hMN : M * N = 1 := by
    dsimp only [N]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hMdet_sq, one_smul]
  have hCN : C * N.map (Int.castRingHom ℝ) = B := by
    rw [hBM, Matrix.mul_assoc, ← Matrix.map_mul, hMN,
      Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.mul_one]
  have hmul_cast : ∀ (K : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ),
      (fun i ↦ (((K *ᵥ z) i : ℤ) : ℝ)) =
        (K.map (Int.castRingHom ℝ)) *ᵥ fun i ↦ (z i : ℝ) := fun K z ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    push_cast; rfl
  ext x; simp only [mem_matrixLattice_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨M *ᵥ z, by rw [hmul_cast, Matrix.mulVec_mulVec, ← hBM, hz]⟩,
    fun ⟨z, hz⟩ ↦ ⟨N *ᵥ z, by rw [hmul_cast, Matrix.mulVec_mulVec, hCN, hz]⟩⟩

/-! ### Two-size lattice tiling uniqueness and Main Theorem -/

/-- **Two-size lattice hypercube tiling uniqueness**: for `n ≥ 2` and `0 < p < q`, every lattice
hypercube tiling `𝒯` of `ℝⁿ` into cubes of side length `p` or `q` (with both sizes present) is
mapped onto `standardPythagoreanTiling n p q` by a signed-permutation affine symmetry `(S, v)`. -/
theorem uniqueness_two_size_lattice_tiling {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hsmall : ∃ c, (c, p) ∈ 𝒯) (hbig : ∃ c, (c, q) ∈ 𝒯) :
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      IsSignedPermMatrix S ∧
      hypercubeTilingSymmetry S v 𝒯 = standardPythagoreanTiling n p q := by
  classical
  have hq : 0 < q := hp.trans hpq; have hn0 : 0 < n := by omega
  obtain ⟨s, hs⟩ := hsmall
  let c := touchingBigCenter hlat hsides hp hpq hbig hs
  let f := nuStep hn hlat hsides hp hpq hbig hs
  obtain ⟨_, hiter_n, _, _, haxis_bij⟩ := lemma7_nu_cycle hn hlat hsides hp hpq hbig hs
  let u₀ : Fin n × Bool := (⟨0, hn0⟩, false)
  let u : ℕ → Fin n × Bool := fun t ↦ f^[t] u₀
  have hu_succ : ∀ t, u (t + 1) = f (u t) := fun t ↦ Function.iterate_succ_apply' f t u₀
  have hu_n : u n = flipVertex u₀ := hiter_n u₀
  have hu_diff : ∀ t, c (u (t + 1)) - c (u t) =
      (-signBool (u t).2 * q) • Pi.single (u t).1 (1 : ℝ) +
        (signBool (u (t + 1)).2 * p) • Pi.single (u (t + 1)).1 (1 : ℝ) := fun t ↦ by
    rw [hu_succ t]; exact touchingBigCenter_nuStep_sub hn hlat hsides hp hpq hbig hs (u t)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun k : Fin n ↦ (u k.val).1) (haxis_bij u₀)
  have hτ_apply : ∀ k : Fin n, τ k = (u k.val).1 := fun _ ↦ rfl
  let x : Fin n → ℝ := fun k ↦ signBool (u k.val).2
  have hx_sq : ∀ k : Fin n, x k * x k = 1 := fun k ↦ signBool_mul_self (u k.val).2
  let S : Matrix (Fin n) (Fin n) ℝ := mkSignedPerm τ.symm (fun j ↦ (u (τ.symm j).val).2)
  have hS : IsSignedPermMatrix S := isSignedPermMatrix_mkSignedPerm _ _
  have hS_mulVec : ∀ (y : Fin n → ℝ) (i : Fin n), (S *ᵥ y) i = -x i * y (τ i) := fun y i ↦ by
    dsimp only [S]; rw [mkSignedPerm_mulVec_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    dsimp only [x]; cases (u i.val).2 <;> simp
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (c (u (k.val + 1)) - c (u k.val)) i
  have hSC : S * C = pythagoreanMatrix n p q := by
    ext i k
    change (S *ᵥ (c (u (k.val + 1)) - c (u k.val))) i = pythagoreanMatrix n p q i k
    rw [hS_mulVec, hu_diff k.val, pythagoreanMatrix_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add]
    have hq_term :
        -x i * (-signBool (u k.val).2 * q * (if τ i = (u k.val).1 then 1 else 0)) =
        q * (if i = k then 1 else 0) := by
      have hiff : τ i = (u k.val).1 ↔ i = k := by rw [← hτ_apply k]; exact τ.injective.eq_iff
      rw [if_congr hiff rfl rfl]; split_ifs with hik
      · subst hik; change -x i * (-x i * q * 1) = q * 1; nlinarith [hx_sq i]
      · simp
    have hp_term :
        -x i * (signBool (u (k.val + 1)).2 * p * (if τ i = (u (k.val + 1)).1 then 1 else 0)) =
        -(p * (if i.val = k.val + 1 then 1
          else if i.val = 0 ∧ k.val + 1 = n then -1 else 0)) := by
      by_cases hkl : k.val + 1 < n
      · have hiff : τ i = (u (k.val + 1)).1 ↔ i.val = k.val + 1 := by
          rw [← hτ_apply ⟨k.val + 1, hkl⟩, τ.injective.eq_iff, Fin.ext_iff]
        rw [if_congr hiff rfl rfl]; split_ifs with hi h0
        · rw [← hi]; change -x i * (x i * p * 1) = -(p * 1); nlinarith [hx_sq i]
        · omega
        · simp
      · have hkn : k.val + 1 = n := by omega
        have hiff : τ i = (u (k.val + 1)).1 ↔ i.val = 0 := by
          rw [hkn, hu_n, flipVertex_fst, show u₀.1 = τ ⟨0, hn0⟩ from rfl,
            τ.injective.eq_iff, Fin.ext_iff]
        rw [if_congr hiff rfl rfl]; simp only [hkn, i.isLt.ne, and_true, ↓reduceIte]
        split_ifs with hi0
        · rw [hu_n, flipVertex_snd, signBool_not, show u₀ = u i.val by simp [u, hi0]]
          change -x i * (-x i * p * 1) = -(p * -1); nlinarith [hx_sq i]
        · simp
    linarith
  -- Prove `matrixLattice C = matrixLattice B`.
  rcases isLatticeHypercubeTiling_iff.mp hlat with ⟨h𝒯, B, hB, hcosets⟩
  let b₀ : Fin n → ℝ := c (u (n - 1))
  have hb₀ : (b₀, q) ∈ 𝒯 := touchingBigCenter_mem hlat hsides hp hpq hbig hs (u (n - 1))
  have hcp := coset_of_mem_tiling hcosets hs; have hcq := coset_of_mem_tiling hcosets hb₀
  have hcol_mem : ∀ k : Fin n, (fun i ↦ C i k) ∈ matrixLattice B := fun k ↦ by
    have hq_mem : ∀ t, c (u t) ∈ b₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ)) := fun t ↦ by
      rw [← hcq]; exact touchingBigCenter_mem hlat hsides hp hpq hbig hs (u t)
    rcases hq_mem (k.val + 1) with ⟨w₁, hw₁, hw₁_eq⟩; rcases hq_mem k.val with ⟨w₂, hw₂, hw₂_eq⟩
    have hdiff : (fun i ↦ C i k) = w₁ - w₂ := by
      ext i; change (c (u (k.val + 1)) - c (u k.val)) i = (w₁ - w₂) i
      rw [← hw₁_eq, ← hw₂_eq]; simp [vadd_eq_add]
    rw [hdiff]; exact (matrixLattice B).sub_mem hw₁ hw₂
  choose zCol hzCol using fun k : Fin n ↦ (mem_matrixLattice_iff.mp (hcol_mem k))
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j k ↦ zCol k j
  have hBM : C = B * M.map (Int.castRingHom ℝ) := by
    ext i k; rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, M] using (congr_fun (hzCol k) i).symm
  have hdet_C : |C.det| = p ^ n + q ^ n := by
    have hSdet : |S.det| = 1 := by rcases hS.det_eq_pm_one with h | h <;> rw [h] <;> norm_num
    calc |C.det| = |S.det| * |C.det| := by rw [hSdet, one_mul]
      _ = |(pythagoreanMatrix n p q).det| := by rw [← abs_mul, ← Matrix.det_mul, hSC]
      _ = p ^ n + q ^ n := by
        rw [pythagoreanMatrix_det (by omega) p q, abs_of_pos (by positivity : 0 < q ^ n + p ^ n),
          add_comm]
  have hlat_eq := matrixLattice_eq_of_mul_int_eq_abs_det hB hBM
    (hdet_C.trans (abs_det_eq_of_two_size_lattice_tiling hp hpq h𝒯 hB hcosets hsides hs hb₀).symm)
  -- Center alignment: `S *ᵥ (b₀ - s) = pythagoreanBigCenter n q - pythagoreanSmallCenter n p q`.
  have hcoord_const : ∀ (r : Fin n) (t : ℕ), r.val + 1 ≤ t → t < n →
      c (u t) (τ r) = c (u (r.val + 1)) (τ r) := by
    intro r t hle hlt; induction t with
    | zero => omega
    | succ t ih =>
      by_cases htr : r.val + 1 = t + 1
      · rw [htr]
      · have hprev := ih (by omega) (by omega); have hstep := congr_fun (hu_diff t) (τ r)
        have hne : ∀ (m : ℕ) (hm : m < n), r.val ≠ m → τ r ≠ (u m).1 := fun m hm hrm h ↦
          hrm (congr_arg Fin.val (τ.injective (h.trans (hτ_apply ⟨m, hm⟩).symm)))
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          hne t (by omega) (by omega), hne (t + 1) hlt (by omega), ↓reduceIte, mul_zero,
          add_zero] at hstep
        linarith
  have halign : S *ᵥ (b₀ - s) = pythagoreanBigCenter n q - pythagoreanSmallCenter n p q := by
    ext r; rw [hS_mulVec]
    simp only [Pi.sub_apply, pythagoreanBigCenter_apply, pythagoreanSmallCenter_apply]
    by_cases hrl : r.val + 1 = n
    · have hcoord : b₀ (τ r) - s (τ r) = x r * (p + q) / 2 := by
        dsimp only [b₀, x]; rw [show n - 1 = r.val by omega, hτ_apply r]
        exact touchingBigCenter_axis_coord hlat hsides hp hpq hbig hs (u r.val)
      simp only [hrl, ↓reduceIte]; rw [hcoord]; nlinarith [hx_sq r]
    · have hcoord : b₀ (τ r) - s (τ r) = -x r * (q - p) / 2 := by
        dsimp only [b₀, x]; rw [hcoord_const r (n - 1) (by omega) (by omega), hu_succ, hτ_apply r]
        exact touchingBigCenter_nuStep_prev_coord hn hlat hsides hp hpq hbig hs (u r.val)
      simp only [hrl, ↓reduceIte, zero_add]; rw [hcoord]; nlinarith [hx_sq r]
  -- Final set equality `hypercubeTilingSymmetry S v 𝒯 = standardPythagoreanTiling n p q`.
  let v : Fin n → ℝ := pythagoreanSmallCenter n p q - S *ᵥ s
  have hSv_s : S *ᵥ s + v = pythagoreanSmallCenter n p q := by dsimp only [v]; abel
  have hSv_b : S *ᵥ b₀ + v = pythagoreanBigCenter n q := by
    calc S *ᵥ b₀ + v = S *ᵥ (b₀ - s) + (S *ᵥ s + v) := by rw [Matrix.mulVec_sub]; abel
      _ = pythagoreanBigCenter n q := by rw [halign, hSv_s, sub_add_cancel]
  have hS_fwd : ∀ w ∈ matrixLattice B, S *ᵥ w ∈ matrixLattice (pythagoreanMatrix n p q) := by
    intro w hw; rw [← hlat_eq, mem_matrixLattice_iff] at hw; rcases hw with ⟨z, rfl⟩
    exact mem_matrixLattice_iff.mpr ⟨z, by rw [← hSC, Matrix.mulVec_mulVec]⟩
  have hS_bwd : ∀ w' ∈ matrixLattice (pythagoreanMatrix n p q), Sᵀ *ᵥ w' ∈ matrixLattice B := by
    intro w' hw'; rcases mem_matrixLattice_iff.mp hw' with ⟨z, rfl⟩
    rw [← hlat_eq, mem_matrixLattice_iff]
    exact ⟨z, by
      rw [← hSC, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS.transpose_mul_eq_one,
        Matrix.one_mul]⟩
  have hbwd_tile : ∀ {c₀ a₀ w' : Fin n → ℝ} {r₀ : ℝ},
      {x | (x, r₀) ∈ 𝒯} = c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ)) →
      S *ᵥ c₀ + v = a₀ → w' ∈ matrixLattice (pythagoreanMatrix n p q) →
      ∃ q' ∈ 𝒯, (S *ᵥ q'.1 + v, q'.2) = (w' + a₀, r₀) := fun {c₀ a₀ w' r₀} hcos hmap hw' ↦ by
    refine ⟨(c₀ + Sᵀ *ᵥ w', r₀), ?_, Prod.ext ?_ rfl⟩
    · change c₀ + Sᵀ *ᵥ w' ∈ {x | (x, r₀) ∈ 𝒯}; rw [hcos]; exact ⟨Sᵀ *ᵥ w', hS_bwd w' hw', rfl⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hS.mul_transpose_eq_one, Matrix.one_mulVec,
        ← hmap, add_right_comm, add_comm (S *ᵥ c₀ + v)]
  refine ⟨S, v, hS, ?_⟩
  ext ⟨a, r⟩; simp only [mem_hypercubeTilingSymmetry_iff, mem_standardPythagoreanTiling_iff]
  constructor
  · rintro ⟨⟨c', r'⟩, hc', hEq⟩; rcases Prod.mk.inj hEq with ⟨ha, rfl⟩
    rcases hsides (c', r') hc' with hrp | hrq
    · refine Or.inr ⟨hrp, S *ᵥ (c' - s), ?_, by rw [← ha, ← hSv_s, Matrix.mulVec_sub]; abel⟩
      rcases (hcp ▸ (hrp ▸ hc' : c' ∈ {x | (x, p) ∈ 𝒯})) with ⟨w, hw, rfl⟩
      simpa [vadd_eq_add] using hS_fwd w hw
    · refine Or.inl ⟨hrq, S *ᵥ (c' - b₀), ?_, by rw [← ha, ← hSv_b, Matrix.mulVec_sub]; abel⟩
      rcases (hcq ▸ (hrq ▸ hc' : c' ∈ {x | (x, q) ∈ 𝒯})) with ⟨w, hw, rfl⟩
      simpa [vadd_eq_add] using hS_fwd w hw
  · rintro (⟨hrq, w', hw', rfl⟩ | ⟨hrp, w', hw', rfl⟩)
    · rw [hrq]; exact hbwd_tile hcq hSv_b hw'
    · rw [hrp]; exact hbwd_tile hcp hSv_s hw'

/-- Symmetric form of `uniqueness_two_size_lattice_tiling`: every two-size lattice hypercube
tiling `𝒯` (`n ≥ 2`, `0 < p < q`) is the image of `standardPythagoreanTiling n p q` under a
signed-permutation affine symmetry `(S, v)`. -/
theorem uniqueness_two_size_lattice_tiling_symm {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hsmall : ∃ c, (c, p) ∈ 𝒯) (hbig : ∃ c, (c, q) ∈ 𝒯) :
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      IsSignedPermMatrix S ∧
      hypercubeTilingSymmetry S v (standardPythagoreanTiling n p q) = 𝒯 := by
  obtain ⟨S, v, hS, hEq⟩ := uniqueness_two_size_lattice_tiling hn hp hpq hlat hsides hsmall hbig
  refine ⟨Sᵀ, -(Sᵀ *ᵥ v), isSignedPermMatrix_transpose hS, ?_⟩
  rw [← hEq, hypercubeTilingSymmetry_comp, hS.transpose_mul_eq_one, add_neg_cancel,
    hypercubeTilingSymmetry_one_zero]

/-- Every two-size lattice hypercube tiling of `ℝⁿ` (`n ≥ 2`, `0 < p < q`) is automatically
unilateral. -/
theorem isUnilateral_of_two_size_lattice_tiling {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hsmall : ∃ c, (c, p) ∈ 𝒯) (hbig : ∃ c, (c, q) ∈ 𝒯) :
    IsUnilateralHypercubeTiling 𝒯 := by
  obtain ⟨S, v, hS, rfl⟩ :=
    uniqueness_two_size_lattice_tiling_symm hn hp hpq hlat hsides hsmall hbig
  exact (isUnilateral_standardPythagoreanTiling hn hp hpq).symmetry hS v

/-- Two-size lattice tiling uniqueness in the `0 < q < p` parameter order: every lattice hypercube
tiling of `ℝⁿ` (`n ≥ 2`) with side lengths `p` and `q` is equivalent to
`standardPythagoreanTiling n q p`. -/
theorem uniqueness_two_size_lattice_tiling_of_lt {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hbig : ∃ c, (c, p) ∈ 𝒯) (hsmall : ∃ c, (c, q) ∈ 𝒯) :
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      IsSignedPermMatrix S ∧
      hypercubeTilingSymmetry S v (standardPythagoreanTiling n q p) = 𝒯 :=
  uniqueness_two_size_lattice_tiling_symm hn hq hqp hlat
    (fun t ht ↦ (hsides t ht).symm) hsmall hbig

/-! ### Exclusion of single-size tilings and Theorem 1 -/

/-- Every unilateral lattice hypercube tiling of `ℝⁿ` (`n ≥ 1`) whose tile side lengths lie in
`{p, q}` contains at least one tile of side length `p` and at least one tile of side length `q`
(excluding single-size unilateral lattice tilings via the Minkowski–Hajós theorem). -/
theorem exists_both_sizes_of_unilateral_lattice_tiling {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hunil : IsUnilateralHypercubeTiling 𝒯)
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) :
    (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) :=
  PaperLib.EuclideanGeometry.exists_two_sizes_of_unilateral_lattice_tiling hn hunil hlat hsides

/-- For every dimension `n ≥ 2` and real side lengths `0 < q < p`, there exists a unilateral
lattice hypercube tiling of `ℝⁿ` into hypercubes of side length `p` or `q` (realizing both
sizes), and every unilateral lattice hypercube tiling of `ℝⁿ` into hypercubes of side length `p`
or `q` is equivalent to it under a signed-permutation affine symmetry `(S, v)`. -/
theorem theorem1_main {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
      IsUnilateralHypercubeTiling 𝒯 ∧
      IsLatticeHypercubeTiling 𝒯 ∧
      (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
      (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) ∧
      ∀ 𝒯' : Set ((Fin n → ℝ) × ℝ),
        IsUnilateralHypercubeTiling 𝒯' →
        IsLatticeHypercubeTiling 𝒯' →
        (∀ t ∈ 𝒯', t.2 = p ∨ t.2 = q) →
        ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
          IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯' := by
  refine ⟨standardPythagoreanTiling n q p, isUnilateral_standardPythagoreanTiling hn hq hqp,
    isLatticeHypercubeTiling_standardPythagoreanTiling hn hq hqp,
    fun _ ht ↦ (mem_standardPythagoreanTiling_iff.mp ht).elim (fun h ↦ Or.inl h.1)
      (fun h ↦ Or.inr h.1),
    ⟨pythagoreanBigCenter n p, mem_standardPythagoreanTiling_iff.mpr
      (Or.inl ⟨rfl, 0, (matrixLattice _).zero_mem, by simp⟩)⟩,
    ⟨pythagoreanSmallCenter n q p, mem_standardPythagoreanTiling_iff.mpr
      (Or.inr ⟨rfl, 0, (matrixLattice _).zero_mem, by simp⟩)⟩,
    fun 𝒯' hunil' hlat' hsides' ↦ ?_⟩
  obtain ⟨hbig', hsmall'⟩ :=
    exists_both_sizes_of_unilateral_lattice_tiling (by omega) hunil' hlat' hsides'
  exact uniqueness_two_size_lattice_tiling_of_lt hn hq hqp hlat' hsides' hbig' hsmall'

/-! ### Comparison with Bölcskei's conjecture (Section 1, Remark 1) -/

/-- Since every lattice hypercube tiling is equitransitive, `standardPythagoreanTiling n q p`
witnesses the existence part of `BolcskeiConjectureAt n` for all `n ≥ 2` and `0 < q < p`. -/
theorem remark1_bolcskei_existence {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
      IsUnilateralHypercubeTiling 𝒯 ∧
      IsEquitransitiveHypercubeTiling 𝒯 ∧
      (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
      (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) := by
  obtain ⟨𝒯, hunil, hlat, hsides, hbig, hsmall⟩ :=
    exists_unilateral_lattice_tiling_two_sizes hn hq hqp
  exact ⟨𝒯, hunil, hlat.isEquitransitive, hsides, hbig, hsmall⟩

/-- Since lattice hypercube tilings are equitransitive and every unilateral lattice tiling in
dimension `n ≥ 1` with side lengths in `{p, q}` realizes both side lengths,
`BolcskeiConjectureAt n` implies uniqueness up to signed-permutation affine symmetry among all
unilateral lattice hypercube tilings of `ℝⁿ` into hypercubes of side length `p` or `q`. -/
theorem remark1_bolcskei_uniqueness_implication {n : ℕ} (hn : 1 ≤ n)
    (hB : BolcskeiConjectureAt n) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
      IsUnilateralHypercubeTiling 𝒯 ∧
      IsEquitransitiveHypercubeTiling 𝒯 ∧
      (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
      (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) ∧
      ∀ 𝒯' : Set ((Fin n → ℝ) × ℝ),
        IsUnilateralHypercubeTiling 𝒯' →
        IsLatticeHypercubeTiling 𝒯' →
        (∀ t ∈ 𝒯', t.2 = p ∨ t.2 = q) →
        ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
          IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯' := by
  obtain ⟨𝒯, hunil, heq, hsides, hbig, hsmall, huniq⟩ := hB p q hq hqp
  refine ⟨𝒯, hunil, heq, hsides, hbig, hsmall, fun 𝒯' hunil' hlat' hsides' ↦ ?_⟩
  obtain ⟨hbig', hsmall'⟩ :=
    exists_both_sizes_of_unilateral_lattice_tiling hn hunil' hlat' hsides'
  exact huniq 𝒯' hunil' hlat'.isEquitransitive hsides' hbig' hsmall'

end LatticeUniqueness

end Papers.arxiv_2204_11529
