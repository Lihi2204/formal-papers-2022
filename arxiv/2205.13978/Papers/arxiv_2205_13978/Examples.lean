module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco de Angelis, "Exact bounds on the
   amplitude and phase of the interval discrete Fourier transform in polynomial time",
   arXiv:2205.13978 (v1), https://arxiv.org/abs/2205.13978v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13978.MainBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Worked Examples and Non-Vacuity Witnesses for the Interval DFT

Worked planar Minkowski-addition examples from Section 4 of Marco de Angelis, *"Exact bounds on
the amplitude and phase of the interval discrete Fourier transform in polynomial time"*
(`arXiv:2205.13978`), plus a joint non-vacuity witness on a nondegenerate 6-point box in Lean
with standard axioms.

## Main declarations & source correspondence

* **Addends of the 8-point DFT (Section 4)**: `example410Box`, `example410_dftAddendDiagonals`,
  `tikzDepArithSeg0`, `tikzDepArithSeg1`, `tikzDepArithSeg2`, `tikzDepArithSeg_eq_segments`.
* **Minkowski sum of two diagonals (Section 4)**: `tikzParallelogram`,
  `tikzParallelogram_extremePoints`, `tikzParallelogram_isPolytope_and_vertices`.
* **Minkowski sum of a convex polygon and a diagonal (Section 4)**: `tikzHexagon`,
  `tikzHexagon_extremePoints`, `tikzHexagon_isPolytope_and_vertices`.
* **Joint non-vacuity witness on a nondegenerate 6-point box (Sections 3--5)**:
  `intendedDomainDFTBox`, `intendedDomainDFT_joint_witness`.

## Formalization notes

* **Sign and orientation of the second plotted diagonal in Section 4**: At harmonic `h = 1`,
  `w_{1,1} = √2 / 2 - i √2 / 2` gives `dftAddendDiagonal 1 example410Box 1` from
  `(√2 / 2, -√2 / 2)` to `(3 * √2 / 2, -3 * √2 / 2)` (`example410_dftAddendDiagonals`),
  whereas the Section 4 diagram (`tikzDepArithSeg1`) plots the positive-perfect diagonal of
  `(-√2 / 2) • [1, 3]` and `(√2 / 2) • [1, 3]` from `(-3 * √2 / 2, √2 / 2)` to
  `(-√2 / 2, 3 * √2 / 2)`. Both are formalized explicitly.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise Papers.arxiv_2205_13978

namespace Papers.arxiv_2205_13978

/-! ### Private convex-hull, segment, and radical helpers -/

private lemma linearMap_image_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (a b : E) :
    L '' segment ℝ a b = segment ℝ (L a) (L b) := by
  ext y
  simp only [segment_eq_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp [map_add, map_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, by simp [map_add, map_smul]⟩

private lemma linearMap_image_Icc (L : ℝ →ₗ[ℝ] ℂ) {a b : ℝ} (hab : a ≤ b) :
    L '' Set.Icc a b = segment ℝ (L a) (L b) := by
  rw [← segment_eq_Icc hab, linearMap_image_segment]

private lemma convexHull_insert_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {q : E} (hq : q ∈ convexHull ℝ S) :
    convexHull ℝ (insert q S) = convexHull ℝ S :=
  Subset.antisymm
    (convexHull_min (Set.insert_subset_iff.mpr ⟨hq, subset_convexHull ℝ S⟩) (convex_convexHull ℝ S))
    (convexHull_mono (Set.subset_insert q S))

private lemma mem_extremePoints_convexHull_of_linear
    {V : Finset ℂ} {v : ℂ} (hv : v ∈ V) (a b : ℝ)
    (hstrict : ∀ w ∈ V, a * w.re + b * w.im < a * v.re + b * v.im ∨ w = v) :
    v ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ := by
  let f : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ a * z.re + b * z.im
      map_add' := fun _ _ ↦ by simp only [Complex.add_re, Complex.add_im]; ring
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
  let S : Set ℂ := { z : ℂ | f z ≤ f v ∧ (f z = f v → z = v) }
  have hS_conv : Convex ℝ S := by
    intro x hx y hy c d hc hd hcd
    simp only [S, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    have hfv : (c + d) * f v = f v := by rw [hcd, one_mul]
    have hfxle : f x ≤ f v := hx.1
    have hfyle : f y ≤ f v := hy.1
    have hle1 : 0 ≤ c * (f v - f x) := mul_nonneg hc (sub_nonneg.mpr hfxle)
    have hle2 : 0 ≤ d * (f v - f y) := mul_nonneg hd (sub_nonneg.mpr hfyle)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hdiff : c * (f v - f x) + d * (f v - f y) = 0 := by linarith
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hd1 : d = 1 := by linarith
      subst hd1; simp [hy.2 (by linarith)]
    · have hfx : f x = f v := by
        have := (mul_eq_zero.mp (by linarith : c * (f v - f x) = 0)).resolve_left hc_pos.ne'
        linarith
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · have hc1 : c = 1 := by linarith
        subst hc1; simp [hx.2 hfx]
      · have hfy : f y = f v := by
          have := (mul_eq_zero.mp (by linarith : d * (f v - f y) = 0)).resolve_left hd_pos.ne'
          linarith
        rw [hx.2 hfx, hy.2 hfy, ← add_smul, hcd, one_smul]
  have hVS : (V : Set ℂ) ⊆ S := by
    intro w hw
    rcases hstrict w (Finset.mem_coe.mp hw) with hlt | rfl
    · exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
  refine ⟨subset_convexHull ℝ (V : Set ℂ) hv, fun x hx y hy ⟨c, d, hc, hd, hcd, hcomb⟩ ↦ ?_⟩
  have hxS := convexHull_min hVS hS_conv hx
  have hyS := convexHull_min hVS hS_conv hy
  have hfcomb : c * f x + d * f y = f v := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg f hcomb
  have hfv : (c + d) * f v = f v := by rw [hcd, one_mul]
  have hsub0 : c * (f v - f x) = 0 := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hxS.1), mul_nonneg hd.le (sub_nonneg.mpr hyS.1)]
  exact hxS.2 (by linarith [(mul_eq_zero.mp hsub0).resolve_left hc.ne'])

private lemma sqrt_two_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_two_lt_two : √2 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_three_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)

private lemma complex_ne_of_re_ne {z w : ℂ} (h : z.re ≠ w.re) : z ≠ w :=
  fun hzw ↦ h (congrArg Complex.re hzw)

private lemma complex_ne_of_im_ne {z w : ℂ} (h : z.im ≠ w.im) : z ≠ w :=
  fun hzw ↦ h (congrArg Complex.im hzw)

private lemma complex_add_two_I (x y : ℝ) : (⟨x, y⟩ : ℂ) + 2 * Complex.I = ⟨x, y + 2⟩ := by
  apply Complex.ext <;> simp

private lemma complex_add_four_I (x y : ℝ) : (⟨x, y⟩ : ℂ) + 4 * Complex.I = ⟨x, y + 4⟩ := by
  apply Complex.ext <;> simp

private lemma convexHull_comb_mem {S : Set ℂ} {x y z : ℂ} (hx : x ∈ convexHull ℝ S)
    (hy : y ∈ convexHull ℝ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hre : a * x.re + b * y.re = z.re) (him : a * x.im + b * y.im = z.im) :
    z ∈ convexHull ℝ S := by
  have heq : a • x + b • y = z := by apply Complex.ext <;> simp [Complex.real_smul, hre, him]
  exact heq ▸ convex_convexHull ℝ S hx hy ha hb hab

private lemma finset_card_insert_of_ne {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    (h : ∀ y ∈ s, x ≠ y) : (insert x s).card = s.card + 1 :=
  Finset.card_insert_of_notMem fun hm ↦ h x hm rfl

/-! ### Section 4: Worked example of DFT addends and planar Minkowski sums -/

/-- The 8-point real interval box with `X 0 = [-2, 0]`, `X 1 = [1, 3]`, `X 2 = [-4, -2]`, and
`X 3 = ... = X 7 = [0, 0]`. -/
def example410Box : IntervalBox 8
  | ⟨0, _⟩ => ⟨(-2, 0), by norm_num⟩
  | ⟨1, _⟩ => ⟨(1, 3), by norm_num⟩
  | ⟨2, _⟩ => ⟨(-4, -2), by norm_num⟩
  | ⟨_ + 3, _⟩ => ⟨(0, 0), le_rfl⟩

private lemma dftCoeff_8_1_1 : dftCoeff 8 1 1 = ⟨√2 / 2, -√2 / 2⟩ := by
  rw [dftCoeff_eq_cos_sub_sin_mul_I,
    show 2 * Real.pi * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp [neg_div]

private lemma dftCoeff_8_1_2 : dftCoeff 8 1 2 = -Complex.I := by
  rw [dftCoeff_eq_cos_sub_sin_mul_I,
    show 2 * Real.pi * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  apply Complex.ext <;> simp

/-- Exact segment formulas for the first three complex interval diagonals
`dftAddendDiagonal (1 : Fin 8) example410Box n` (`n = 0, 1, 2`). -/
theorem example410_dftAddendDiagonals :
    dftAddendDiagonal (1 : Fin 8) example410Box 0 = segment ℝ (-2 : ℂ) 0 ∧
      dftAddendDiagonal (1 : Fin 8) example410Box 1 =
        segment ℝ ⟨√2 / 2, -√2 / 2⟩ ⟨3 * √2 / 2, -3 * √2 / 2⟩ ∧
      dftAddendDiagonal (1 : Fin 8) example410Box 2 =
        segment ℝ (2 * Complex.I) (4 * Complex.I) := by
  have hv1 : ((1 : Fin 8) : ℕ) = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [dftAddendDiagonal_eq_segment, hv1, show ((0 : Fin 8) : ℕ) = 0 from rfl,
      dftCoeff_zero_right, mul_one, mul_one]
    congr 1; norm_num [example410Box]
  · rw [dftAddendDiagonal_eq_segment, hv1, dftCoeff_8_1_1]
    congr 1
    · change ((1 : ℝ) : ℂ) * ⟨√2 / 2, -√2 / 2⟩ = ⟨√2 / 2, -√2 / 2⟩; simp
    · change ((3 : ℝ) : ℂ) * ⟨√2 / 2, -√2 / 2⟩ = ⟨3 * √2 / 2, -3 * √2 / 2⟩
      apply Complex.ext <;> simp <;> ring
  · rw [dftAddendDiagonal_eq_segment, hv1, show ((2 : Fin 8) : ℕ) = 2 from rfl,
      dftCoeff_8_1_2, segment_symm ℝ]
    congr 1
    · change ((-2 : ℝ) : ℂ) * (-Complex.I) = 2 * Complex.I; push_cast; ring
    · change ((-4 : ℝ) : ℂ) * (-Complex.I) = 4 * Complex.I; push_cast; ring

/-- First planar interval diagonal `[-2, 0]` in the complex plane. -/
def tikzDepArithSeg0 : Set ℂ :=
  { (r : ℂ) | r ∈ Set.Icc (-2 : ℝ) 0 }

/-- Second planar interval diagonal in the complex plane, formed by the positive-perfect
oriented diagonal of `(-√2 / 2) • [1, 3]` and `(√2 / 2) • [1, 3]`. -/
def tikzDepArithSeg1 : Set ℂ :=
  let x₁ : RealInterval := ⟨(1, 3), by norm_num⟩
  { (⟨p.1, p.2⟩ : ℂ) |
    p ∈ orientedLinearDepSet .posPerfect ((-√2 / 2) • x₁) ((√2 / 2) • x₁) }

/-- Third planar interval diagonal `[2i, 4i]` in the complex plane. -/
def tikzDepArithSeg2 : Set ℂ :=
  { (y : ℂ) * Complex.I | y ∈ Set.Icc (2 : ℝ) 4 }

/-- Exact endpoint segment formulas for the three planar interval diagonals `tikzDepArithSeg0`,
`tikzDepArithSeg1`, and `tikzDepArithSeg2`. -/
theorem tikzDepArithSeg_eq_segments :
    tikzDepArithSeg0 = segment ℝ (-2 : ℂ) 0 ∧
      tikzDepArithSeg1 = segment ℝ ⟨-3 * √2 / 2, √2 / 2⟩ ⟨-√2 / 2, 3 * √2 / 2⟩ ∧
      tikzDepArithSeg2 = segment ℝ (2 * Complex.I) (4 * Complex.I) := by
  refine ⟨?_, ?_, ?_⟩
  · let L : ℝ →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap
    have himg : tikzDepArithSeg0 = L '' Set.Icc (-2 : ℝ) 0 := by
      ext z; simp [tikzDepArithSeg0, L, eq_comm]
    rw [himg, linearMap_image_Icc L (by norm_num)]
    congr 1; simp [L]
  · let x₁ : RealInterval := ⟨(1, 3), by norm_num⟩
    let L : (ℝ × ℝ) →ₗ[ℝ] ℂ := Complex.equivRealProdCLM.symm.toLinearMap
    have hLp (p : ℝ × ℝ) : L p = ⟨p.1, p.2⟩ := by apply Complex.ext <;> rfl
    have himg : tikzDepArithSeg1 =
        L '' orientedLinearDepSet .posPerfect ((-√2 / 2) • x₁) ((√2 / 2) • x₁) := by
      ext z; simp only [tikzDepArithSeg1, Set.mem_ofPred_eq, Set.mem_image, hLp, eq_comm, x₁]
    have hpos := sqrt_two_pos
    have ha : (-√2 / 2) • x₁ = ⟨(-3 * √2 / 2, -√2 / 2), by linarith⟩ := by
      rw [NonemptyInterval.smul_of_nonpos (by linarith)]; ext <;> dsimp only [x₁] <;> ring
    have hb : (√2 / 2) • x₁ = ⟨(√2 / 2, 3 * √2 / 2), by linarith⟩ := by
      rw [NonemptyInterval.smul_of_nonneg (by linarith)]; ext <;> dsimp only [x₁] <;> ring
    rw [himg, orientedLinearDepSet_eq_segment, orientedDiagonalFirstVertex_posPerfect,
      orientedDiagonalSecondVertex_posPerfect, ha, hb, linearMap_image_segment]
    rfl
  · let L : ℝ →ₗ[ℝ] ℂ := LinearMap.toSpanSingleton ℝ ℂ Complex.I
    have himg : tikzDepArithSeg2 = L '' Set.Icc (2 : ℝ) 4 := by
      ext z; simp [tikzDepArithSeg2, L, Complex.real_smul, eq_comm]
    rw [himg, linearMap_image_Icc L (by norm_num)]
    rfl

/-- Minkowski sum `tikzDepArithSeg0 + tikzDepArithSeg1` of the first two planar interval
diagonals, forming a parallelogram in `ℂ`. -/
def tikzParallelogram : Set ℂ :=
  tikzDepArithSeg0 + tikzDepArithSeg1

private lemma set_add_pair_pair {E : Type*} [Add E] (a b c d : E) :
    ({a, b} : Set E) + ({c, d} : Set E) = {b + c, a + c, a + d, b + d} := by
  ext z
  simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩ <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, by simp, _, by simp, rfl⟩

private noncomputable def pV1 : ℂ := ⟨-3 * √2 / 2, √2 / 2⟩
private noncomputable def pV2 : ℂ := ⟨-2 - 3 * √2 / 2, √2 / 2⟩
private noncomputable def pV3 : ℂ := ⟨-2 - √2 / 2, 3 * √2 / 2⟩
private noncomputable def pV4 : ℂ := ⟨-√2 / 2, 3 * √2 / 2⟩
private noncomputable def parFinset : Finset ℂ := {pV1, pV2, pV3, pV4}

private lemma parFinset_coe :
    (parFinset : Set ℂ) =
      {⟨-3 * √2 / 2, √2 / 2⟩, ⟨-2 - 3 * √2 / 2, √2 / 2⟩,
        ⟨-2 - √2 / 2, 3 * √2 / 2⟩, ⟨-√2 / 2, 3 * √2 / 2⟩} := by
  simp [parFinset, pV1, pV2, pV3, pV4]

private lemma parFinset_mem_elim {P : ℂ → Prop}
    (h1 : P pV1) (h2 : P pV2) (h3 : P pV3) (h4 : P pV4) :
    ∀ w ∈ parFinset, P w := by
  intro w hw
  rcases (by simpa [parFinset] using hw : w = pV1 ∨ w = pV2 ∨ w = pV3 ∨ w = pV4) with
    rfl | rfl | rfl | rfl <;> assumption

private lemma tikzParallelogram_eq_convexHull_finset :
    tikzParallelogram = convexHull ℝ (parFinset : Set ℂ) := by
  obtain ⟨hs0, hs1, -⟩ := tikzDepArithSeg_eq_segments
  rw [tikzParallelogram, hs0, hs1, ← convexHull_pair, ← convexHull_pair, ← convexHull_add,
    set_add_pair_pair, parFinset_coe]
  have h21 : (-2 : ℂ) + ⟨-3 * √2 / 2, √2 / 2⟩ = ⟨-2 - 3 * √2 / 2, √2 / 2⟩ := by
    apply Complex.ext <;> simp [sub_eq_add_neg, neg_div]
  have h22 : (-2 : ℂ) + ⟨-√2 / 2, 3 * √2 / 2⟩ = ⟨-2 - √2 / 2, 3 * √2 / 2⟩ := by
    apply Complex.ext <;> simp [sub_eq_add_neg, neg_div]
  rw [zero_add, zero_add, h21, h22]

private lemma tikzParallelogram_eq_convexHull :
    tikzParallelogram =
      convexHull ℝ
        ({⟨-3 * √2 / 2, √2 / 2⟩, ⟨-2 - 3 * √2 / 2, √2 / 2⟩,
          ⟨-2 - √2 / 2, 3 * √2 / 2⟩, ⟨-√2 / 2, 3 * √2 / 2⟩} : Set ℂ) :=
  tikzParallelogram_eq_convexHull_finset.trans (congrArg _ parFinset_coe)

/-- Exact extreme-point set of `tikzParallelogram`. -/
theorem tikzParallelogram_extremePoints :
    tikzParallelogram.extremePoints ℝ =
      {⟨-3 * √2 / 2, √2 / 2⟩, ⟨-2 - 3 * √2 / 2, √2 / 2⟩,
        ⟨-2 - √2 / 2, 3 * √2 / 2⟩, ⟨-√2 / 2, 3 * √2 / 2⟩} := by
  classical
  rw [tikzParallelogram_eq_convexHull_finset, ← parFinset_coe]
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  have hpos := sqrt_two_pos
  refine parFinset_mem_elim
    (mem_extremePoints_convexHull_of_linear (by simp [parFinset]) 1 (-3)
      (parFinset_mem_elim ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [parFinset]) (-1) (-1)
      (parFinset_mem_elim ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [parFinset]) (-1) 3
      (parFinset_mem_elim ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [parFinset]) 1 1
      (parFinset_mem_elim ?_ ?_ ?_ ?_))
  all_goals first | exact Or.inr rfl | exact Or.inl (by dsimp [pV1, pV2, pV3, pV4]; linarith)

/-- `tikzParallelogram` is a convex polytope in `ℂ`, equals the convex hull of its four exact
parallelogram vertices, and has `4` extreme points (saturating `2 + 2 = 4`). -/
theorem tikzParallelogram_isPolytope_and_vertices :
    Convex.IsPolytope tikzParallelogram ∧
      tikzParallelogram =
        convexHull ℝ
          ({⟨-3 * √2 / 2, √2 / 2⟩, ⟨-2 - 3 * √2 / 2, √2 / 2⟩,
            ⟨-2 - √2 / 2, 3 * √2 / 2⟩, ⟨-√2 / 2, 3 * √2 / 2⟩} : Set ℂ) ∧
      (tikzParallelogram.extremePoints ℝ).ncard = 4 := by
  classical
  have hpoly : Convex.IsPolytope tikzParallelogram :=
    tikzParallelogram_eq_convexHull_finset ▸ Convex.isPolytope_convexHull_finset parFinset
  have hpos := sqrt_two_pos
  have hcard : (tikzParallelogram.extremePoints ℝ).ncard = 4 := by
    rw [tikzParallelogram_extremePoints, ← parFinset_coe, Set.ncard_coe_finset]
    dsimp only [parFinset]
    repeat rw [finset_card_insert_of_ne]
    · rw [Finset.card_singleton]
    all_goals
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      all_goals first
        | exact complex_ne_of_re_ne (by dsimp [pV1, pV2, pV3, pV4]; linarith)
        | exact complex_ne_of_im_ne (by dsimp [pV1, pV2, pV3, pV4]; linarith)
  exact ⟨hpoly, tikzParallelogram_eq_convexHull, hcard⟩

/-- Minkowski sum `tikzParallelogram + tikzDepArithSeg2` of the parallelogram and the third
vertical interval diagonal `[2i, 4i]`, forming a convex hexagon in `ℂ`. -/
def tikzHexagon : Set ℂ :=
  tikzParallelogram + tikzDepArithSeg2

private lemma set_add_four_pair {E : Type*} [Add E] (p₁ p₂ p₃ p₄ a b : E) :
    ({p₁, p₂, p₃, p₄} : Set E) + ({a, b} : Set E) =
      insert (p₁ + b) (insert (p₃ + a) {p₁ + a, p₂ + a, p₂ + b, p₃ + b, p₄ + b, p₄ + a}) := by
  ext z
  simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨x, rfl | rfl | rfl | rfl, y, rfl | rfl, rfl⟩ <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, by simp, _, by simp, rfl⟩

private noncomputable def hV1 : ℂ := ⟨-3 * √2 / 2, 2 + √2 / 2⟩
private noncomputable def hV2 : ℂ := ⟨-2 - 3 * √2 / 2, 2 + √2 / 2⟩
private noncomputable def hV3 : ℂ := ⟨-2 - 3 * √2 / 2, 4 + √2 / 2⟩
private noncomputable def hV4 : ℂ := ⟨-2 - √2 / 2, 4 + 3 * √2 / 2⟩
private noncomputable def hV5 : ℂ := ⟨-√2 / 2, 4 + 3 * √2 / 2⟩
private noncomputable def hV6 : ℂ := ⟨-√2 / 2, 2 + 3 * √2 / 2⟩
private noncomputable def hexFinset : Finset ℂ := {hV1, hV2, hV3, hV4, hV5, hV6}

private lemma hexFinset_coe :
    (hexFinset : Set ℂ) =
      {⟨-3 * √2 / 2, 2 + √2 / 2⟩, ⟨-2 - 3 * √2 / 2, 2 + √2 / 2⟩,
        ⟨-2 - 3 * √2 / 2, 4 + √2 / 2⟩, ⟨-2 - √2 / 2, 4 + 3 * √2 / 2⟩,
        ⟨-√2 / 2, 4 + 3 * √2 / 2⟩, ⟨-√2 / 2, 2 + 3 * √2 / 2⟩} := by
  simp [hexFinset, hV1, hV2, hV3, hV4, hV5, hV6]

private lemma hexFinset_mem_elim {P : ℂ → Prop}
    (h1 : P hV1) (h2 : P hV2) (h3 : P hV3) (h4 : P hV4) (h5 : P hV5) (h6 : P hV6) :
    ∀ w ∈ hexFinset, P w := by
  intro w hw
  rcases (by simpa [hexFinset] using hw :
      w = hV1 ∨ w = hV2 ∨ w = hV3 ∨ w = hV4 ∨ w = hV5 ∨ w = hV6) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma tikzHexagon_eq_convexHull_finset :
    tikzHexagon = convexHull ℝ (hexFinset : Set ℂ) := by
  let q₁ : ℂ := ⟨-3 * √2 / 2, 4 + √2 / 2⟩
  let q₂ : ℂ := ⟨-2 - √2 / 2, 2 + 3 * √2 / 2⟩
  obtain ⟨-, -, hs2⟩ := tikzDepArithSeg_eq_segments
  have hpos := sqrt_two_pos; have hlt2 := sqrt_two_lt_two
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hden_pos : 0 < 2 + √2 := by linarith
  have hmem : ∀ v ∈ hexFinset, v ∈ convexHull ℝ (hexFinset : Set ℂ) :=
    fun _ hv ↦ subset_convexHull ℝ _ hv
  let pR : ℂ := ⟨-√2 / 2, 4 + √2 / 2⟩
  have hpR : pR ∈ convexHull ℝ (hexFinset : Set ℂ) :=
    convexHull_comb_mem (hmem hV6 (by simp [hexFinset])) (hmem hV5 (by simp [hexFinset]))
      (a := √2 / 2) (b := (2 - √2) / 2) (by linarith) (by linarith) (by ring)
      (by dsimp [hV6, hV5, pR]; ring) (by dsimp [hV6, hV5, pR]; nlinarith [hsq2])
  have hq1_mem : q₁ ∈ convexHull ℝ (hexFinset : Set ℂ) :=
    convexHull_comb_mem (hmem hV3 (by simp [hexFinset])) hpR
      (a := √2 / (2 + √2)) (b := 2 / (2 + √2))
      (div_nonneg hpos.le hden_pos.le) (div_nonneg (by norm_num) hden_pos.le)
      (by field_simp; ring) (by dsimp [hV3, pR, q₁]; field_simp; nlinarith [hsq2])
      (by dsimp [hV3, pR, q₁]; field_simp; ring)
  let pL : ℂ := ⟨-2 - 3 * √2 / 2, 2 + 3 * √2 / 2⟩
  have hpL : pL ∈ convexHull ℝ (hexFinset : Set ℂ) :=
    convexHull_comb_mem (hmem hV2 (by simp [hexFinset])) (hmem hV3 (by simp [hexFinset]))
      (a := (2 - √2) / 2) (b := √2 / 2) (by linarith) (by linarith) (by ring)
      (by dsimp [hV2, hV3, pL]; ring) (by dsimp [hV2, hV3, pL]; nlinarith [hsq2])
  have hq2_mem : q₂ ∈ convexHull ℝ (hexFinset : Set ℂ) :=
    convexHull_comb_mem hpL (hmem hV6 (by simp [hexFinset]))
      (a := 2 / (2 + √2)) (b := √2 / (2 + √2))
      (div_nonneg (by norm_num) hden_pos.le) (div_nonneg hpos.le hden_pos.le) (by field_simp)
      (by dsimp [pL, hV6, q₂]; field_simp; nlinarith [hsq2])
      (by dsimp [pL, hV6, q₂]; field_simp)
  rw [tikzHexagon, tikzParallelogram_eq_convexHull, hs2, ← convexHull_pair, ← convexHull_add,
    set_add_four_pair, ← convexHull_insert_of_mem hq2_mem,
    ← convexHull_insert_of_mem (convexHull_mono (Set.subset_insert q₂ _) hq1_mem)]
  congr 1
  simp only [hexFinset, Finset.coe_insert, Finset.coe_singleton, complex_add_two_I,
    complex_add_four_I]
  have e1 : (⟨-3 * √2 / 2, √2 / 2 + 4⟩ : ℂ) = q₁ := by
    apply Complex.ext <;> dsimp [q₁]; ring
  have e2 : (⟨-2 - √2 / 2, 3 * √2 / 2 + 2⟩ : ℂ) = q₂ := by
    apply Complex.ext <;> dsimp [q₂]; ring
  have e3 : (⟨-3 * √2 / 2, √2 / 2 + 2⟩ : ℂ) = hV1 := by
    apply Complex.ext <;> dsimp [hV1]; ring
  have e4 : (⟨-2 - 3 * √2 / 2, √2 / 2 + 2⟩ : ℂ) = hV2 := by
    apply Complex.ext <;> dsimp [hV2]; ring
  have e5 : (⟨-2 - 3 * √2 / 2, √2 / 2 + 4⟩ : ℂ) = hV3 := by
    apply Complex.ext <;> dsimp [hV3]; ring
  have e6 : (⟨-2 - √2 / 2, 3 * √2 / 2 + 4⟩ : ℂ) = hV4 := by
    apply Complex.ext <;> dsimp [hV4]; ring
  have e7 : (⟨-√2 / 2, 3 * √2 / 2 + 4⟩ : ℂ) = hV5 := by
    apply Complex.ext <;> dsimp [hV5]; ring
  have e8 : (⟨-√2 / 2, 3 * √2 / 2 + 2⟩ : ℂ) = hV6 := by
    apply Complex.ext <;> dsimp [hV6]; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

private lemma tikzHexagon_eq_convexHull :
    tikzHexagon =
      convexHull ℝ
        ({⟨-3 * √2 / 2, 2 + √2 / 2⟩, ⟨-2 - 3 * √2 / 2, 2 + √2 / 2⟩,
          ⟨-2 - 3 * √2 / 2, 4 + √2 / 2⟩, ⟨-2 - √2 / 2, 4 + 3 * √2 / 2⟩,
          ⟨-√2 / 2, 4 + 3 * √2 / 2⟩, ⟨-√2 / 2, 2 + 3 * √2 / 2⟩} : Set ℂ) :=
  tikzHexagon_eq_convexHull_finset.trans (congrArg _ hexFinset_coe)

/-- Exact extreme-point set of `tikzHexagon`. -/
theorem tikzHexagon_extremePoints :
    tikzHexagon.extremePoints ℝ =
      {⟨-3 * √2 / 2, 2 + √2 / 2⟩, ⟨-2 - 3 * √2 / 2, 2 + √2 / 2⟩,
        ⟨-2 - 3 * √2 / 2, 4 + √2 / 2⟩, ⟨-2 - √2 / 2, 4 + 3 * √2 / 2⟩,
        ⟨-√2 / 2, 4 + 3 * √2 / 2⟩, ⟨-√2 / 2, 2 + 3 * √2 / 2⟩} := by
  classical
  rw [tikzHexagon_eq_convexHull_finset, ← hexFinset_coe]
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  have hpos := sqrt_two_pos
  refine hexFinset_mem_elim
    (mem_extremePoints_convexHull_of_linear (by simp [hexFinset]) 1 (-3)
      (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [hexFinset]) (-1) (-1)
      (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [hexFinset]) (-3) 1
      (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [hexFinset]) (-1) 3
      (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [hexFinset]) 1 1
      (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_))
    (mem_extremePoints_convexHull_of_linear (by simp [hexFinset]) 3 (-1)
      (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_))
  all_goals first
    | exact Or.inr rfl
    | exact Or.inl (by dsimp [hV1, hV2, hV3, hV4, hV5, hV6]; linarith)

/-- `tikzHexagon` is a convex polytope in `ℂ`, equals the convex hull of its six exact hexagon
vertices, contains the two interior pairwise vertex sums `(-3 * √2 / 2, 4 + √2 / 2)` and
`(-2 - √2 / 2, 2 + 3 * √2 / 2)` as non-extreme points, and has `6` extreme points (saturating
`4 + 2 = 6`). -/
theorem tikzHexagon_isPolytope_and_vertices :
    Convex.IsPolytope tikzHexagon ∧
      tikzHexagon =
        convexHull ℝ
          ({⟨-3 * √2 / 2, 2 + √2 / 2⟩, ⟨-2 - 3 * √2 / 2, 2 + √2 / 2⟩,
            ⟨-2 - 3 * √2 / 2, 4 + √2 / 2⟩, ⟨-2 - √2 / 2, 4 + 3 * √2 / 2⟩,
            ⟨-√2 / 2, 4 + 3 * √2 / 2⟩, ⟨-√2 / 2, 2 + 3 * √2 / 2⟩} : Set ℂ) ∧
      ((⟨-3 * √2 / 2, 4 + √2 / 2⟩ : ℂ) ∈ tikzHexagon ∧
        (⟨-3 * √2 / 2, 4 + √2 / 2⟩ : ℂ) ∉ tikzHexagon.extremePoints ℝ) ∧
      ((⟨-2 - √2 / 2, 2 + 3 * √2 / 2⟩ : ℂ) ∈ tikzHexagon ∧
        (⟨-2 - √2 / 2, 2 + 3 * √2 / 2⟩ : ℂ) ∉ tikzHexagon.extremePoints ℝ) ∧
      (tikzHexagon.extremePoints ℝ).ncard = 6 := by
  classical
  have hpoly : Convex.IsPolytope tikzHexagon :=
    tikzHexagon_eq_convexHull_finset ▸ Convex.isPolytope_convexHull_finset hexFinset
  have hpos := sqrt_two_pos; have hlt2 := sqrt_two_lt_two
  have hcard : (tikzHexagon.extremePoints ℝ).ncard = 6 := by
    rw [tikzHexagon_extremePoints, ← hexFinset_coe, Set.ncard_coe_finset]
    dsimp only [hexFinset]
    repeat rw [finset_card_insert_of_ne]
    · rw [Finset.card_singleton]
    all_goals
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact complex_ne_of_re_ne (by dsimp [hV1, hV2, hV3, hV4, hV5, hV6]; linarith)
        | exact complex_ne_of_im_ne (by dsimp [hV1, hV2, hV3, hV4, hV5, hV6]; linarith)
  let q₁ : ℂ := ⟨-3 * √2 / 2, 4 + √2 / 2⟩
  let q₂ : ℂ := ⟨-2 - √2 / 2, 2 + 3 * √2 / 2⟩
  obtain ⟨hs0, hs1, hs2⟩ := tikzDepArithSeg_eq_segments
  have hseg_add : ∀ a ∈ segment ℝ (-2 : ℂ) 0,
      ∀ b ∈ segment ℝ (⟨-3 * √2 / 2, √2 / 2⟩ : ℂ) ⟨-√2 / 2, 3 * √2 / 2⟩,
      ∀ c ∈ segment ℝ (2 * Complex.I) (4 * Complex.I), (a + b) + c ∈ tikzHexagon :=
    fun _ ha _ hb _ hc ↦ by
      rw [tikzHexagon, tikzParallelogram, hs0, hs1, hs2]
      exact Set.add_mem_add (Set.add_mem_add ha hb) hc
  have hnot_ext : ∀ q : ℂ, (∀ w ∈ hexFinset, q ≠ w) → q ∉ tikzHexagon.extremePoints ℝ := by
    intro q hq hmem
    rw [tikzHexagon_extremePoints, ← hexFinset_coe] at hmem
    exact hq q (Finset.mem_coe.mp hmem) rfl
  have hq1_mem : q₁ ∈ tikzHexagon := by
    rw [← show ((0 : ℂ) + ⟨-3 * √2 / 2, √2 / 2⟩) + 4 * Complex.I = q₁ by
      apply Complex.ext <;> simp [q₁]; ring]
    exact hseg_add _ (right_mem_segment _ _ _) _ (left_mem_segment _ _ _) _
      (right_mem_segment _ _ _)
  have hq1_not_ext : q₁ ∉ tikzHexagon.extremePoints ℝ := by
    refine hnot_ext q₁ (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first
      | apply complex_ne_of_re_ne; dsimp [q₁, hV1, hV2, hV3, hV4, hV5, hV6]; linarith
      | apply complex_ne_of_im_ne; dsimp [q₁, hV1, hV2, hV3, hV4, hV5, hV6]; linarith
  have hq2_mem : q₂ ∈ tikzHexagon := by
    rw [← show ((-2 : ℂ) + ⟨-√2 / 2, 3 * √2 / 2⟩) + 2 * Complex.I = q₂ by
      apply Complex.ext <;> (simp [q₂]; ring)]
    exact hseg_add _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _) _
      (left_mem_segment _ _ _)
  have hq2_not_ext : q₂ ∉ tikzHexagon.extremePoints ℝ := by
    refine hnot_ext q₂ (hexFinset_mem_elim ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals first
      | apply complex_ne_of_re_ne; dsimp [q₂, hV1, hV2, hV3, hV4, hV5, hV6]; linarith
      | apply complex_ne_of_im_ne; dsimp [q₂, hV1, hV2, hV3, hV4, hV5, hV6]; linarith
  exact ⟨hpoly, tikzHexagon_eq_convexHull, ⟨hq1_mem, hq1_not_ext⟩, ⟨hq2_mem, hq2_not_ext⟩, hcard⟩

/-! ### Sections 3--5: Joint intended-domain non-vacuity witness (`N = 6, h = 1`) -/

/-- Nondegenerate 6-point real interval box with `X 0 = [10, 11]` and
`X 1 = X 2 = X 3 = X 4 = X 5 = [0, 1]`. -/
def intendedDomainDFTBox : IntervalBox 6
  | ⟨0, _⟩ => ⟨(10, 11), by norm_num⟩
  | ⟨_ + 1, _⟩ => ⟨(0, 1), by norm_num⟩

private lemma dftAngles_6_1 :
    (2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) * (((0 : Fin 6) : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 0) ∧
      (2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) * (((1 : Fin 6) : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
        Real.pi / 3) ∧
      (2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) * (((2 : Fin 6) : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
        Real.pi - Real.pi / 3) ∧
      (2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) * (((3 : Fin 6) : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
        Real.pi) ∧
      (2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) * (((4 : Fin 6) : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
        Real.pi / 3 + Real.pi) ∧
      (2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) * (((5 : Fin 6) : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
        2 * Real.pi - Real.pi / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

private lemma re_dftReal_6_1 (x : Fin 6 → ℝ) :
    (dftReal (1 : Fin 6) x).re =
      x 0 + x 1 * (1 / 2) - x 2 * (1 / 2) - x 3 - x 4 * (1 / 2) + x 5 * (1 / 2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dftAngles_6_1
  rw [re_dftReal, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5, Real.cos_zero, Real.cos_pi_sub,
    Real.cos_pi, Real.cos_add_pi, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  ring

private lemma im_dftReal_6_1 (x : Fin 6 → ℝ) :
    (dftReal (1 : Fin 6) x).im =
      -(x 1 * (√3 / 2) + x 2 * (√3 / 2) - x 4 * (√3 / 2) - x 5 * (√3 / 2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dftAngles_6_1
  rw [im_dftReal, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5, Real.sin_zero, Real.sin_pi_sub,
    Real.sin_pi, Real.sin_add_pi, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  ring

private lemma box_bounds_6_1 {x : Fin 6 → ℝ}
    (hx : x ∈ NonemptyInterval.boxSet intendedDomainDFTBox) :
    10 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 ≤ 1 ∧ x 3 ≤ 1 ∧ x 4 ≤ 1 ∧ 0 ≤ x 5 := by
  rw [NonemptyInterval.mem_boxSet_iff] at hx
  exact ⟨(hx 0).1, (hx 1).1, (hx 2).2, (hx 3).2, (hx 4).2, (hx 5).1⟩

/-- Joint non-vacuity witness for the 6-point interval DFT at harmonic `1` over
`intendedDomainDFTBox`: verifies strict nondegeneracy of all six interval coordinates,
polytopality and the `2 * 6` extreme-point bound, strict wrapping inclusion inside `dftIntervalExt`
together with exact `ComplexInterval.intervalRange` recovery, exclusion from the origin and
half-plane bound `8 ≤ z.re`, positive minimum amplitude, extreme-point and binary-endpoint maximum
amplitude attainment, and exact slit-plane argument interval and endpoint phase attainment. -/
theorem intendedDomainDFT_joint_witness :
    let Z : Set ℂ := dftUnitedSet (1 : Fin 6) intendedDomainDFTBox
    (∀ n : Fin 6, (intendedDomainDFTBox n).fst < (intendedDomainDFTBox n).snd) ∧
      Convex.IsPolytope Z ∧
      (Z.extremePoints ℝ).ncard ≤ 2 * 6 ∧
      Z ⊂ (dftIntervalExt (1 : Fin 6) intendedDomainDFTBox : Set ℂ) ∧
      ComplexInterval.intervalRange Z
          (dftUnitedSet_nonempty (1 : Fin 6) intendedDomainDFTBox)
          (dftUnitedSet_isBounded (1 : Fin 6) intendedDomainDFTBox) =
        dftIntervalExt (1 : Fin 6) intendedDomainDFTBox ∧
      (0 : ℂ) ∉ Z ∧
      (∀ z ∈ Z, 8 ≤ z.re) ∧
      (∀ z ∈ Z, 0 < z.re ∨ z.im ≠ 0) ∧
      0 < sInf (norm '' Z) ∧
      (∃ v ∈ Z.extremePoints ℝ, ‖v‖ = sSup (norm '' Z)) ∧
      (∃ x : Fin 6 → ℝ,
        (∀ n, x n ∈ ({(intendedDomainDFTBox n).fst, (intendedDomainDFTBox n).snd} : Set ℝ)) ∧
        ‖dftReal (1 : Fin 6) x‖ = sSup (norm '' Z)) ∧
      Complex.arg '' Z =
        Set.Icc (sInf (Complex.arg '' (Z.extremePoints ℝ)))
          (sSup (Complex.arg '' (Z.extremePoints ℝ))) ∧
      (∃ xMin xMax : Fin 6 → ℝ,
        (∀ n, xMin n ∈ ({(intendedDomainDFTBox n).fst, (intendedDomainDFTBox n).snd} : Set ℝ)) ∧
        (∀ n, xMax n ∈ ({(intendedDomainDFTBox n).fst, (intendedDomainDFTBox n).snd} : Set ℝ)) ∧
        Complex.arg (dftReal (1 : Fin 6) xMin) = sInf (Complex.arg '' Z) ∧
        Complex.arg (dftReal (1 : Fin 6) xMax) = sSup (Complex.arg '' Z)) := by
  intro Z
  have hnondeg : ∀ n : Fin 6, (intendedDomainDFTBox n).fst < (intendedDomainDFTBox n).snd :=
    fun n ↦ by fin_cases n <;> norm_num [intendedDomainDFTBox]
  have hsub : Z ⊆ (dftIntervalExt (1 : Fin 6) intendedDomainDFTBox : Set ℂ) :=
    dftUnitedSet_subset_dftIntervalExt (1 : Fin 6) intendedDomainDFTBox
  have hre8 : ∀ z ∈ Z, 8 ≤ z.re := by
    rintro z hz; dsimp only [Z] at hz; rw [dftUnitedSet_eq_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := box_bounds_6_1 hx
    rw [re_dftReal_6_1]
    linarith [hx0, hx1, hx2, hx3, hx4, hx5]
  have h0 : (0 : ℂ) ∉ Z := fun h0Z ↦ by have h8 := hre8 0 h0Z; norm_num at h8
  have hslit : ∀ z ∈ Z, 0 < z.re ∨ z.im ≠ 0 :=
    fun z hz ↦ Or.inl (by linarith [hre8 z hz])
  have hstrict : Z ⊂ (dftIntervalExt (1 : Fin 6) intendedDomainDFTBox : Set ℂ) := by
    refine ⟨hsub, fun hsup ↦ ?_⟩
    have hbox_mem : ∀ y : Fin 6 → ℝ, (∀ n, (intendedDomainDFTBox n).fst ≤ y n ∧
        y n ≤ (intendedDomainDFTBox n).snd) →
        dftReal (1 : Fin 6) y ∈ (dftIntervalExt (1 : Fin 6) intendedDomainDFTBox : Set ℂ) :=
      fun _ hy ↦ hsub (by
        dsimp only [Z]; rw [dftUnitedSet_eq_image]
        exact ⟨_, NonemptyInterval.mem_boxSet_iff.mpr hy, rfl⟩)
    have h8_mem : (8 : ℝ) ∈ (dftIntervalExt (1 : Fin 6) intendedDomainDFTBox).re :=
      (show (dftReal (1 : Fin 6) ![10, 0, 1, 1, 1, 0]).re = 8 by rw [re_dftReal_6_1]; norm_num) ▸
        ((ComplexInterval.mem_def _ _).mp (hbox_mem ![10, 0, 1, 1, 1, 0]
          (fun n ↦ by fin_cases n <;> norm_num [intendedDomainDFTBox]))).1
    have hrt3_mem : √3 ∈ (dftIntervalExt (1 : Fin 6) intendedDomainDFTBox).im :=
      (show (dftReal (1 : Fin 6) ![10, 0, 0, 0, 1, 1]).im = √3 by
          rw [im_dftReal_6_1]
          change -(0 * (√3 / 2) + 0 * (√3 / 2) - 1 * (√3 / 2) - 1 * (√3 / 2)) = √3; ring) ▸
        ((ComplexInterval.mem_def _ _).mp (hbox_mem ![10, 0, 0, 0, 1, 1]
          (fun n ↦ by fin_cases n <;> norm_num [intendedDomainDFTBox]))).2
    have hw_united : (⟨8, √3⟩ : ℂ) ∈ Z :=
      hsup ((ComplexInterval.mem_def _ ⟨8, √3⟩).mpr ⟨h8_mem, hrt3_mem⟩)
    dsimp only [Z] at hw_united; rw [dftUnitedSet_eq_image] at hw_united
    obtain ⟨x, hx, hxw⟩ := hw_united
    obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := box_bounds_6_1 hx
    have hre_w := congrArg Complex.re hxw
    rw [re_dftReal_6_1] at hre_w
    have hcoords : x 1 = 0 ∧ x 2 = 1 ∧ x 4 = 1 ∧ x 5 = 0 :=
      ⟨by linarith [hx0, hx1, hx2, hx3, hx4, hx5],
        by linarith [hx0, hx1, hx2, hx3, hx4, hx5],
        by linarith [hx0, hx1, hx2, hx3, hx4, hx5],
        by linarith [hx0, hx1, hx2, hx3, hx4, hx5]⟩
    have him_w := congrArg Complex.im hxw
    rw [im_dftReal_6_1, hcoords.1, hcoords.2.1, hcoords.2.2.1, hcoords.2.2.2] at him_w
    linarith [sqrt_three_pos]
  have hmin_pos : 0 < sInf (norm '' Z) := by
    obtain ⟨z₀, hz₀Z, hz₀_min⟩ := dftUnitedSet_exists_min_amplitude (1 : Fin 6) intendedDomainDFTBox
    linarith [hre8 z₀ hz₀Z, (le_abs_self z₀.re).trans (Complex.abs_re_le_norm z₀)]
  exact ⟨hnondeg,
    theorem_main_dftUnitedSet_isPolytope (1 : Fin 6) intendedDomainDFTBox,
    (corollary_dftUnitedSet_ncard_extremePoints_le (1 : Fin 6) intendedDomainDFTBox).2,
    hstrict,
    intervalRange_dftUnitedSet_eq_dftIntervalExt (1 : Fin 6) intendedDomainDFTBox,
    h0, hre8, hslit, hmin_pos,
    dftUnitedSet_exists_extremePoint_max_amplitude (1 : Fin 6) intendedDomainDFTBox,
    dftUnitedSet_exists_endpoint_max_amplitude (1 : Fin 6) intendedDomainDFTBox,
    dftUnitedSet_arg_eq_Icc_extremePoints (1 : Fin 6) intendedDomainDFTBox h0 hslit,
    dftUnitedSet_exists_endpoint_arg_bounds (1 : Fin 6) intendedDomainDFTBox h0 hslit⟩

end Papers.arxiv_2205_13978
