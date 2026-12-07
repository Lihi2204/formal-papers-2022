module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fourier Cosine Expansion and Derivative Parseval Identity on `[0, L]`

Internal helper module for `Papers.arxiv_2202_08915.LateTimeHelpers` providing the `4L`-periodic
even-odd `C²` extension, pointwise convergence of the odd-harmonic cosine series, and Parseval's
identity for `g'` on `[0, L]` when `g'(0) = 0`, `g(L) = 0`, and `g''(L) = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter MeasureTheory Set
open scoped Real Topology

private def evenOddExt (L : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -2 * L then -g 0 - (1 / 2) * deriv (deriv g) 0 * (x + 2 * L) ^ 2
  else if x ≤ -L then -g (2 * L + x)
  else if x ≤ 0 then g (-x)
  else if x ≤ L then g x
  else if x ≤ 2 * L then -g (2 * L - x)
  else -g 0 - (1 / 2) * deriv (deriv g) 0 * (x - 2 * L) ^ 2

private def evenOddExtDeriv (L : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -2 * L then -deriv (deriv g) 0 * (x + 2 * L)
  else if x ≤ -L then -deriv g (2 * L + x)
  else if x ≤ 0 then -deriv g (-x)
  else if x ≤ L then deriv g x
  else if x ≤ 2 * L then deriv g (2 * L - x)
  else -deriv (deriv g) 0 * (x - 2 * L)

private def evenOddExtDeriv2 (L : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -2 * L then -deriv (deriv g) 0
  else if x ≤ -L then -deriv (deriv g) (2 * L + x)
  else if x ≤ 0 then deriv (deriv g) (-x)
  else if x ≤ L then deriv (deriv g) x
  else if x ≤ 2 * L then -deriv (deriv g) (2 * L - x)
  else -deriv (deriv g) 0

private theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hl : HasDerivWithinAt f f' (Iic x) x) (hr : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hl.union hr

private theorem evenOddExt_eq_left {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hx : x ≤ -2 * L) :
    evenOddExt L g x = -g 0 - (1 / 2) * deriv (deriv g) 0 * (x + 2 * L) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · dsimp only [evenOddExt]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith), show 2 * L + -2 * L = 0 by ring]
    ring
  · rw [evenOddExt, ite_eq_left hlt]

private theorem evenOddExt_eq_m2L_mL {L x : ℝ} (g : ℝ → ℝ)
    (hx1 : -2 * L ≤ x) (hx2 : x ≤ -L) : evenOddExt L g x = -g (2 * L + x) := by
  rw [evenOddExt, ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

private theorem evenOddExt_eq_mL_0 {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hbcL : g L = 0)
    (hx1 : -L ≤ x) (hx2 : x ≤ 0) : evenOddExt L g x = g (-x) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [evenOddExt]
    rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show 2 * L + -L = L by ring, hbcL,
      neg_neg, hbcL, neg_zero]
  · rw [evenOddExt, ite_eq_right (by linarith), ite_eq_right hlt.not_ge, ite_eq_left hx2]

private theorem evenOddExt_eq_0_L {L x : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hx1 : 0 ≤ x) (hx2 : x ≤ L) : evenOddExt L g x = g x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [evenOddExt]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl, neg_zero]
  · rw [evenOddExt, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right hlt.not_ge, ite_eq_left hx2]

private theorem evenOddExt_eq_L_2L {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hbcL : g L = 0)
    (hx1 : L ≤ x) (hx2 : x ≤ 2 * L) : evenOddExt L g x = -g (2 * L - x) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [evenOddExt]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left le_rfl, show 2 * L - L = L by ring, hbcL, neg_zero]
  · rw [evenOddExt, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right hlt.not_ge, ite_eq_left hx2]

private theorem evenOddExt_eq_right {L x : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hx : 2 * L ≤ x) :
    evenOddExt L g x = -g 0 - (1 / 2) * deriv (deriv g) 0 * (x - 2 * L) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · dsimp only [evenOddExt]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left le_rfl, show 2 * L - 2 * L = 0 by ring]
    ring
  · rw [evenOddExt, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hlt.not_ge]

private theorem evenOddExtDeriv_eq_left {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hbc0 : deriv g 0 = 0) (hx : x ≤ -2 * L) :
    evenOddExtDeriv L g x = -deriv (deriv g) 0 * (x + 2 * L) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · dsimp only [evenOddExtDeriv]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith), show 2 * L + -2 * L = 0 by ring,
      hbc0, neg_zero, show -2 * L + 2 * L = 0 by ring, mul_zero]
  · rw [evenOddExtDeriv, ite_eq_left hlt]

private theorem evenOddExtDeriv_eq_m2L_mL {L x : ℝ} (g : ℝ → ℝ)
    (hx1 : -2 * L ≤ x) (hx2 : x ≤ -L) : evenOddExtDeriv L g x = -deriv g (2 * L + x) := by
  rw [evenOddExtDeriv, ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

private theorem evenOddExtDeriv_eq_mL_0 {L x : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hx1 : -L ≤ x) (hx2 : x ≤ 0) : evenOddExtDeriv L g x = -deriv g (-x) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [evenOddExtDeriv]
    rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show 2 * L + -L = L by ring, neg_neg]
  · rw [evenOddExtDeriv, ite_eq_right (by linarith), ite_eq_right hlt.not_ge, ite_eq_left hx2]

private theorem evenOddExtDeriv_eq_0_L {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hbc0 : deriv g 0 = 0) (hx1 : 0 ≤ x) (hx2 : x ≤ L) :
    evenOddExtDeriv L g x = deriv g x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [evenOddExtDeriv]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl, neg_zero,
      hbc0, neg_zero]
  · rw [evenOddExtDeriv, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right hlt.not_ge, ite_eq_left hx2]

private theorem evenOddExtDeriv_eq_L_2L {L x : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hx1 : L ≤ x) (hx2 : x ≤ 2 * L) : evenOddExtDeriv L g x = deriv g (2 * L - x) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · dsimp only [evenOddExtDeriv]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left le_rfl, show 2 * L - L = L by ring]
  · rw [evenOddExtDeriv, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right hlt.not_ge, ite_eq_left hx2]

private theorem evenOddExtDeriv_eq_right {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hbc0 : deriv g 0 = 0) (hx : 2 * L ≤ x) :
    evenOddExtDeriv L g x = -deriv (deriv g) 0 * (x - 2 * L) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · dsimp only [evenOddExtDeriv]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left le_rfl, show 2 * L - 2 * L = 0 by ring, hbc0,
      mul_zero]
  · rw [evenOddExtDeriv, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hlt.not_ge]

private theorem evenOddExt_neg {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hbcL : g L = 0) (x : ℝ) :
    evenOddExt L g (-x) = evenOddExt L g x := by
  rcases le_total x (-2 * L) with h1 | h1
  · rw [evenOddExt_eq_left hL h1, evenOddExt_eq_right hL g (by linarith)]; ring
  · rcases le_total x (-L) with h2 | h2
    · rw [evenOddExt_eq_m2L_mL g h1 h2, evenOddExt_eq_L_2L hL hbcL (by linarith) (by linarith)]
      ring_nf
    · rcases le_total x 0 with h3 | h3
      · rw [evenOddExt_eq_mL_0 hL hbcL h2 h3, evenOddExt_eq_0_L hL g (by linarith) (by linarith)]
      · rcases le_total x L with h4 | h4
        · rw [evenOddExt_eq_0_L hL g h3 h4, evenOddExt_eq_mL_0 hL hbcL (by linarith) (by linarith),
            neg_neg]
        · rcases le_total x (2 * L) with h5 | h5
          · rw [evenOddExt_eq_L_2L hL hbcL h4 h5,
              evenOddExt_eq_m2L_mL g (by linarith) (by linarith)]
            ring_nf
          · rw [evenOddExt_eq_right hL g h5, evenOddExt_eq_left hL (by linarith)]; ring

private theorem evenOddExtDeriv_neg {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hbc0 : deriv g 0 = 0)
    (x : ℝ) : evenOddExtDeriv L g (-x) = -evenOddExtDeriv L g x := by
  rcases le_total x (-2 * L) with h1 | h1
  · rw [evenOddExtDeriv_eq_left hL hbc0 h1, evenOddExtDeriv_eq_right hL hbc0 (by linarith)]; ring
  · rcases le_total x (-L) with h2 | h2
    · rw [evenOddExtDeriv_eq_m2L_mL g h1 h2,
        evenOddExtDeriv_eq_L_2L hL g (by linarith) (by linarith)]
      ring_nf
    · rcases le_total x 0 with h3 | h3
      · rw [evenOddExtDeriv_eq_mL_0 hL g h2 h3,
          evenOddExtDeriv_eq_0_L hL hbc0 (by linarith) (by linarith), neg_neg]
      · rcases le_total x L with h4 | h4
        · rw [evenOddExtDeriv_eq_0_L hL hbc0 h3 h4,
            evenOddExtDeriv_eq_mL_0 hL g (by linarith) (by linarith), neg_neg]
        · rcases le_total x (2 * L) with h5 | h5
          · rw [evenOddExtDeriv_eq_L_2L hL g h4 h5,
              evenOddExtDeriv_eq_m2L_mL g (by linarith) (by linarith)]
            ring_nf
          · rw [evenOddExtDeriv_eq_right hL hbc0 h5, evenOddExtDeriv_eq_left hL hbc0 (by linarith)]
            ring

private theorem hasDerivAt_evenOddExt {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ g x)
    (hbc0 : deriv g 0 = 0) (hbcL : g L = 0) (x : ℝ) :
    HasDerivAt (evenOddExt L g) (evenOddExtDeriv L g x) x := by
  have hd_left : ∀ y : ℝ, HasDerivAt
      (fun z ↦ -g 0 - (1 / 2) * deriv (deriv g) 0 * (z + 2 * L) ^ 2)
      (-deriv (deriv g) 0 * (y + 2 * L)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z + 2 * L) 1 y := (hasDerivAt_id y).add_const (2 * L)
    refine (((h1.pow 2).const_mul ((1 / 2) * deriv (deriv g) 0)).const_sub (-g 0)).congr_deriv
      (by ring)
  have hd_right : ∀ y : ℝ, HasDerivAt
      (fun z ↦ -g 0 - (1 / 2) * deriv (deriv g) 0 * (z - 2 * L) ^ 2)
      (-deriv (deriv g) 0 * (y - 2 * L)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - 2 * L) 1 y := (hasDerivAt_id y).sub_const (2 * L)
    refine (((h1.pow 2).const_mul ((1 / 2) * deriv (deriv g) 0)).const_sub (-g 0)).congr_deriv
      (by ring)
  have hd_m2L_mL : ∀ y ∈ Icc (-2 * L) (-L), HasDerivAt (fun z ↦ -g (2 * L + z))
      (-deriv g (2 * L + y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * L + z) 1 y := (hasDerivAt_id y).const_add (2 * L)
    have hc := ((hg_diff (2 * L + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩).hasDerivAt.comp
      y h1).neg
    refine hc.congr_deriv (by ring)
  have hd_mL_0 : ∀ y ∈ Icc (-L) 0, HasDerivAt (fun z ↦ g (-z)) (-deriv g (-y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have hc := (hg_diff (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt.comp y h1
    refine hc.congr_deriv (by ring)
  have hd_0_L : ∀ y ∈ Icc 0 L, HasDerivAt g (deriv g y) y := fun y hy ↦
    (hg_diff y hy).hasDerivAt
  have hd_L_2L : ∀ y ∈ Icc L (2 * L), HasDerivAt (fun z ↦ -g (2 * L - z))
      (deriv g (2 * L - y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * L - z) (-1) y := (hasDerivAt_id y).const_sub (2 * L)
    have hc := ((hg_diff (2 * L - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt.comp
      y h1).neg
    refine hc.congr_deriv (by ring)
  rcases lt_trichotomy x (-2 * L) with h1 | h1 | h1
  · have hev : evenOddExt L g =ᶠ[𝓝 x]
        fun z ↦ -g 0 - (1 / 2) * deriv (deriv g) 0 * (z + 2 * L) ^ 2 :=
      Filter.Eventually.mono (Iio_mem_nhds h1) fun z hz ↦ evenOddExt_eq_left hL hz.le
    rw [evenOddExtDeriv_eq_left hL hbc0 h1.le]
    exact (hd_left x).congr_of_eventuallyEq hev
  · rw [h1, evenOddExtDeriv_eq_left hL hbc0 le_rfl]
    simp only [show (-2 * L + 2 * L : ℝ) = 0 by ring, mul_zero]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hev : evenOddExt L g =ᶠ[𝓝[Iic (-2 * L)] (-2 * L)]
          fun z ↦ -g 0 - (1 / 2) * deriv (deriv g) 0 * (z + 2 * L) ^ 2 :=
        Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦ evenOddExt_eq_left hL hz
      simpa using (hd_left (-2 * L)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (evenOddExt_eq_left hL le_rfl)
    · have hev : evenOddExt L g =ᶠ[𝓝[Ici (-2 * L)] (-2 * L)] fun z ↦ -g (2 * L + z) :=
        Filter.Eventually.mono (Icc_mem_nhdsGE (by linarith)) fun z hz ↦
          evenOddExt_eq_m2L_mL g hz.1 hz.2
      have h0 := (hd_m2L_mL (-2 * L) ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr_of_eventuallyEq
        hev (evenOddExt_eq_m2L_mL g le_rfl (by linarith))
      simpa [hbc0] using h0
  · rcases lt_trichotomy x (-L) with h2 | h2 | h2
    · have hev : evenOddExt L g =ᶠ[𝓝 x] fun z ↦ -g (2 * L + z) :=
        Filter.Eventually.mono (Ioo_mem_nhds h1 h2) fun z hz ↦
          evenOddExt_eq_m2L_mL g hz.1.le hz.2.le
      rw [evenOddExtDeriv_eq_m2L_mL g h1.le h2.le]
      exact (hd_m2L_mL x ⟨h1.le, h2.le⟩).congr_of_eventuallyEq hev
    · rw [h2, evenOddExtDeriv_eq_m2L_mL g (by linarith) le_rfl, show 2 * L + -L = L by ring]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hev : evenOddExt L g =ᶠ[𝓝[Iic (-L)] (-L)] fun z ↦ -g (2 * L + z) :=
          Filter.Eventually.mono (Icc_mem_nhdsLE (by linarith)) fun z hz ↦
            evenOddExt_eq_m2L_mL g hz.1 hz.2
        have h0 := (hd_m2L_mL (-L) ⟨by linarith, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
          hev (evenOddExt_eq_m2L_mL g (by linarith) le_rfl)
        simpa [show 2 * L + -L = L by ring] using h0
      · have hev : evenOddExt L g =ᶠ[𝓝[Ici (-L)] (-L)] fun z ↦ g (-z) :=
          Filter.Eventually.mono (Icc_mem_nhdsGE (by linarith)) fun z hz ↦
            evenOddExt_eq_mL_0 hL hbcL hz.1 hz.2
        have h0 := (hd_mL_0 (-L) ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr_of_eventuallyEq
          hev (evenOddExt_eq_mL_0 hL hbcL le_rfl (by linarith))
        simpa using h0
    · rcases lt_trichotomy x 0 with h3 | h3 | h3
      · have hev : evenOddExt L g =ᶠ[𝓝 x] fun z ↦ g (-z) :=
          Filter.Eventually.mono (Ioo_mem_nhds h2 h3) fun z hz ↦
            evenOddExt_eq_mL_0 hL hbcL hz.1.le hz.2.le
        rw [evenOddExtDeriv_eq_mL_0 hL g h2.le h3.le]
        exact (hd_mL_0 x ⟨h2.le, h3.le⟩).congr_of_eventuallyEq hev
      · rw [h3, evenOddExtDeriv_eq_0_L hL hbc0 le_rfl hL.le, hbc0]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have hev : evenOddExt L g =ᶠ[𝓝[Iic 0] 0] fun z ↦ g (-z) :=
            Filter.Eventually.mono (Icc_mem_nhdsLE (by linarith)) fun z hz ↦
              evenOddExt_eq_mL_0 hL hbcL hz.1 hz.2
          have h0 := (hd_mL_0 0 ⟨by linarith, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
            hev (evenOddExt_eq_mL_0 hL hbcL (by linarith) le_rfl)
          simpa [hbc0] using h0
        · have hev : evenOddExt L g =ᶠ[𝓝[Ici 0] 0] g :=
            Filter.Eventually.mono (Icc_mem_nhdsGE hL) fun z hz ↦ evenOddExt_eq_0_L hL g hz.1 hz.2
          have h0 := (hd_0_L 0 ⟨le_rfl, hL.le⟩).hasDerivWithinAt.congr_of_eventuallyEq
            hev (evenOddExt_eq_0_L hL g le_rfl hL.le)
          simpa [hbc0] using h0
      · rcases lt_trichotomy x L with h4 | h4 | h4
        · have hev : evenOddExt L g =ᶠ[𝓝 x] g :=
            Filter.Eventually.mono (Ioo_mem_nhds h3 h4) fun z hz ↦
              evenOddExt_eq_0_L hL g hz.1.le hz.2.le
          rw [evenOddExtDeriv_eq_0_L hL hbc0 h3.le h4.le]
          exact (hd_0_L x ⟨h3.le, h4.le⟩).congr_of_eventuallyEq hev
        · rw [h4, evenOddExtDeriv_eq_0_L hL hbc0 hL.le le_rfl]
          refine hasDerivAt_of_Iic_Ici ?_ ?_
          · have hev : evenOddExt L g =ᶠ[𝓝[Iic L] L] g :=
              Filter.Eventually.mono (Icc_mem_nhdsLE hL) fun z hz ↦ evenOddExt_eq_0_L hL g hz.1 hz.2
            exact (hd_0_L L ⟨hL.le, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
              hev (evenOddExt_eq_0_L hL g hL.le le_rfl)
          · have hev : evenOddExt L g =ᶠ[𝓝[Ici L] L] fun z ↦ -g (2 * L - z) :=
              Filter.Eventually.mono (Icc_mem_nhdsGE (by linarith)) fun z hz ↦
                evenOddExt_eq_L_2L hL hbcL hz.1 hz.2
            have h0 := (hd_L_2L L ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr_of_eventuallyEq
              hev (evenOddExt_eq_L_2L hL hbcL le_rfl (by linarith))
            simpa [show 2 * L - L = L by ring] using h0
        · rcases lt_trichotomy x (2 * L) with h5 | h5 | h5
          · have hev : evenOddExt L g =ᶠ[𝓝 x] fun z ↦ -g (2 * L - z) :=
              Filter.Eventually.mono (Ioo_mem_nhds h4 h5) fun z hz ↦
                evenOddExt_eq_L_2L hL hbcL hz.1.le hz.2.le
            rw [evenOddExtDeriv_eq_L_2L hL g h4.le h5.le]
            exact (hd_L_2L x ⟨h4.le, h5.le⟩).congr_of_eventuallyEq hev
          · rw [h5, evenOddExtDeriv_eq_right hL hbc0 le_rfl]
            simp only [sub_self, mul_zero]
            refine hasDerivAt_of_Iic_Ici ?_ ?_
            · have hev : evenOddExt L g =ᶠ[𝓝[Iic (2 * L)] (2 * L)] fun z ↦ -g (2 * L - z) :=
                Filter.Eventually.mono (Icc_mem_nhdsLE (by linarith)) fun z hz ↦
                  evenOddExt_eq_L_2L hL hbcL hz.1 hz.2
              have h0 :=
                (hd_L_2L (2 * L) ⟨by linarith, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
                  hev (evenOddExt_eq_L_2L hL hbcL (by linarith) le_rfl)
              simpa [hbc0] using h0
            · have hev : evenOddExt L g =ᶠ[𝓝[Ici (2 * L)] (2 * L)]
                  fun z ↦ -g 0 - (1 / 2) * deriv (deriv g) 0 * (z - 2 * L) ^ 2 :=
                Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦ evenOddExt_eq_right hL g hz
              simpa using (hd_right (2 * L)).hasDerivWithinAt.congr_of_eventuallyEq hev
                (evenOddExt_eq_right hL g le_rfl)
          · have hev : evenOddExt L g =ᶠ[𝓝 x]
                fun z ↦ -g 0 - (1 / 2) * deriv (deriv g) 0 * (z - 2 * L) ^ 2 :=
              Filter.Eventually.mono (Ioi_mem_nhds h5) fun z hz ↦ evenOddExt_eq_right hL g hz.le
            rw [evenOddExtDeriv_eq_right hL hbc0 h5.le]
            exact (hd_right x).congr_of_eventuallyEq hev

private theorem hasDerivAt_evenOddExtDeriv {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_diff2 : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv g) x)
    (hbc0 : deriv g 0 = 0) (hbcL2 : deriv (deriv g) L = 0) (x : ℝ) :
    HasDerivAt (evenOddExtDeriv L g) (evenOddExtDeriv2 L g x) x := by
  have hd_left : ∀ y : ℝ, HasDerivAt
      (fun z ↦ -deriv (deriv g) 0 * (z + 2 * L)) (-deriv (deriv g) 0) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z + 2 * L) 1 y := (hasDerivAt_id y).add_const (2 * L)
    simpa using h1.const_mul (-deriv (deriv g) 0)
  have hd_right : ∀ y : ℝ, HasDerivAt
      (fun z ↦ -deriv (deriv g) 0 * (z - 2 * L)) (-deriv (deriv g) 0) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - 2 * L) 1 y := (hasDerivAt_id y).sub_const (2 * L)
    simpa using h1.const_mul (-deriv (deriv g) 0)
  have hd_m2L_mL : ∀ y ∈ Icc (-2 * L) (-L), HasDerivAt (fun z ↦ -deriv g (2 * L + z))
      (-deriv (deriv g) (2 * L + y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * L + z) 1 y := (hasDerivAt_id y).const_add (2 * L)
    have hc := ((hg_diff2 (2 * L + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩).hasDerivAt.comp
      y h1).neg
    refine hc.congr_deriv (by ring)
  have hd_mL_0 : ∀ y ∈ Icc (-L) 0, HasDerivAt (fun z ↦ -deriv g (-z))
      (deriv (deriv g) (-y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have hc := ((hg_diff2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt.comp
      y h1).neg
    refine hc.congr_deriv (by ring)
  have hd_0_L : ∀ y ∈ Icc 0 L, HasDerivAt (deriv g) (deriv (deriv g) y) y := fun y hy ↦
    (hg_diff2 y hy).hasDerivAt
  have hd_L_2L : ∀ y ∈ Icc L (2 * L), HasDerivAt (fun z ↦ deriv g (2 * L - z))
      (-deriv (deriv g) (2 * L - y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * L - z) (-1) y := (hasDerivAt_id y).const_sub (2 * L)
    have hc := (hg_diff2 (2 * L - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt.comp
      y h1
    refine hc.congr_deriv (by ring)
  rcases lt_trichotomy x (-2 * L) with h1 | h1 | h1
  · have hev : evenOddExtDeriv L g =ᶠ[𝓝 x] fun z ↦ -deriv (deriv g) 0 * (z + 2 * L) :=
      Filter.Eventually.mono (Iio_mem_nhds h1) fun z hz ↦ evenOddExtDeriv_eq_left hL hbc0 hz.le
    rw [show evenOddExtDeriv2 L g x = -deriv (deriv g) 0 from
      by dsimp only [evenOddExtDeriv2]; rw [ite_eq_left h1]]
    exact (hd_left x).congr_of_eventuallyEq hev
  · rw [h1]
    have hval2 : evenOddExtDeriv2 L g (-2 * L) = -deriv (deriv g) 0 := by
      dsimp only [evenOddExtDeriv2]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith), show 2 * L + -2 * L = 0 by ring]
    rw [hval2]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Iic (-2 * L)] (-2 * L)]
          fun z ↦ -deriv (deriv g) 0 * (z + 2 * L) :=
        Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦ evenOddExtDeriv_eq_left hL hbc0 hz
      exact (hd_left (-2 * L)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (evenOddExtDeriv_eq_left hL hbc0 le_rfl)
    · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Ici (-2 * L)] (-2 * L)]
          fun z ↦ -deriv g (2 * L + z) :=
        Filter.Eventually.mono (Icc_mem_nhdsGE (by linarith)) fun z hz ↦
          evenOddExtDeriv_eq_m2L_mL g hz.1 hz.2
      have h0 := (hd_m2L_mL (-2 * L) ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr_of_eventuallyEq
        hev (evenOddExtDeriv_eq_m2L_mL g le_rfl (by linarith))
      simpa using h0
  · rcases lt_trichotomy x (-L) with h2 | h2 | h2
    · have hev : evenOddExtDeriv L g =ᶠ[𝓝 x] fun z ↦ -deriv g (2 * L + z) :=
        Filter.Eventually.mono (Ioo_mem_nhds h1 h2) fun z hz ↦
          evenOddExtDeriv_eq_m2L_mL g hz.1.le hz.2.le
      have hval2 : evenOddExtDeriv2 L g x = -deriv (deriv g) (2 * L + x) := by
        dsimp only [evenOddExtDeriv2]; rw [ite_eq_right h1.not_gt, ite_eq_left h2.le]
      rw [hval2]
      exact (hd_m2L_mL x ⟨h1.le, h2.le⟩).congr_of_eventuallyEq hev
    · rw [h2]
      have hval2 : evenOddExtDeriv2 L g (-L) = 0 := by
        dsimp only [evenOddExtDeriv2]
        rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show 2 * L + -L = L by ring, hbcL2,
          neg_zero]
      rw [hval2]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Iic (-L)] (-L)] fun z ↦ -deriv g (2 * L + z) :=
          Filter.Eventually.mono (Icc_mem_nhdsLE (by linarith)) fun z hz ↦
            evenOddExtDeriv_eq_m2L_mL g hz.1 hz.2
        have h0 := (hd_m2L_mL (-L) ⟨by linarith, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
          hev (evenOddExtDeriv_eq_m2L_mL g (by linarith) le_rfl)
        simpa [show 2 * L + -L = L by ring, hbcL2] using h0
      · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Ici (-L)] (-L)] fun z ↦ -deriv g (-z) :=
          Filter.Eventually.mono (Icc_mem_nhdsGE (by linarith)) fun z hz ↦
            evenOddExtDeriv_eq_mL_0 hL g hz.1 hz.2
        have h0 := (hd_mL_0 (-L) ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr_of_eventuallyEq
          hev (evenOddExtDeriv_eq_mL_0 hL g le_rfl (by linarith))
        simpa [hbcL2] using h0
    · rcases lt_trichotomy x 0 with h3 | h3 | h3
      · have hev : evenOddExtDeriv L g =ᶠ[𝓝 x] fun z ↦ -deriv g (-z) :=
          Filter.Eventually.mono (Ioo_mem_nhds h2 h3) fun z hz ↦
            evenOddExtDeriv_eq_mL_0 hL g hz.1.le hz.2.le
        have hval2 : evenOddExtDeriv2 L g x = deriv (deriv g) (-x) := by
          dsimp only [evenOddExtDeriv2]
          rw [ite_eq_right (by linarith), ite_eq_right h2.not_ge, ite_eq_left h3.le]
        rw [hval2]
        exact (hd_mL_0 x ⟨h2.le, h3.le⟩).congr_of_eventuallyEq hev
      · rw [h3]
        have hval2 : evenOddExtDeriv2 L g 0 = deriv (deriv g) 0 := by
          dsimp only [evenOddExtDeriv2]
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl, neg_zero]
        rw [hval2]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Iic 0] 0] fun z ↦ -deriv g (-z) :=
            Filter.Eventually.mono (Icc_mem_nhdsLE (by linarith)) fun z hz ↦
              evenOddExtDeriv_eq_mL_0 hL g hz.1 hz.2
          have h0 := (hd_mL_0 0 ⟨by linarith, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
            hev (evenOddExtDeriv_eq_mL_0 hL g (by linarith) le_rfl)
          simpa using h0
        · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Ici 0] 0] deriv g :=
            Filter.Eventually.mono (Icc_mem_nhdsGE hL) fun z hz ↦
              evenOddExtDeriv_eq_0_L hL hbc0 hz.1 hz.2
          exact (hd_0_L 0 ⟨le_rfl, hL.le⟩).hasDerivWithinAt.congr_of_eventuallyEq
            hev (evenOddExtDeriv_eq_0_L hL hbc0 le_rfl hL.le)
      · rcases lt_trichotomy x L with h4 | h4 | h4
        · have hev : evenOddExtDeriv L g =ᶠ[𝓝 x] deriv g :=
            Filter.Eventually.mono (Ioo_mem_nhds h3 h4) fun z hz ↦
              evenOddExtDeriv_eq_0_L hL hbc0 hz.1.le hz.2.le
          have hval2 : evenOddExtDeriv2 L g x = deriv (deriv g) x := by
            dsimp only [evenOddExtDeriv2]
            rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
              ite_eq_right h3.not_ge, ite_eq_left h4.le]
          rw [hval2]
          exact (hd_0_L x ⟨h3.le, h4.le⟩).congr_of_eventuallyEq hev
        · rw [h4]
          have hval2 : evenOddExtDeriv2 L g L = 0 := by
            dsimp only [evenOddExtDeriv2]
            rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
              ite_eq_right (by linarith), ite_eq_left le_rfl, hbcL2]
          rw [hval2]
          refine hasDerivAt_of_Iic_Ici ?_ ?_
          · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Iic L] L] deriv g :=
              Filter.Eventually.mono (Icc_mem_nhdsLE hL) fun z hz ↦
                evenOddExtDeriv_eq_0_L hL hbc0 hz.1 hz.2
            have h0 := (hd_0_L L ⟨hL.le, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
              hev (evenOddExtDeriv_eq_0_L hL hbc0 hL.le le_rfl)
            simpa [hbcL2] using h0
          · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Ici L] L] fun z ↦ deriv g (2 * L - z) :=
              Filter.Eventually.mono (Icc_mem_nhdsGE (by linarith)) fun z hz ↦
                evenOddExtDeriv_eq_L_2L hL g hz.1 hz.2
            have h0 := (hd_L_2L L ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr_of_eventuallyEq
              hev (evenOddExtDeriv_eq_L_2L hL g le_rfl (by linarith))
            simpa [show 2 * L - L = L by ring, hbcL2] using h0
        · rcases lt_trichotomy x (2 * L) with h5 | h5 | h5
          · have hev : evenOddExtDeriv L g =ᶠ[𝓝 x] fun z ↦ deriv g (2 * L - z) :=
              Filter.Eventually.mono (Ioo_mem_nhds h4 h5) fun z hz ↦
                evenOddExtDeriv_eq_L_2L hL g hz.1.le hz.2.le
            have hval2 : evenOddExtDeriv2 L g x = -deriv (deriv g) (2 * L - x) := by
              dsimp only [evenOddExtDeriv2]
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (by linarith), ite_eq_right h4.not_ge, ite_eq_left h5.le]
            rw [hval2]
            exact (hd_L_2L x ⟨h4.le, h5.le⟩).congr_of_eventuallyEq hev
          · rw [h5]
            have hval2 : evenOddExtDeriv2 L g (2 * L) = -deriv (deriv g) 0 := by
              dsimp only [evenOddExtDeriv2]
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl,
                show 2 * L - 2 * L = 0 by ring]
            rw [hval2]
            refine hasDerivAt_of_Iic_Ici ?_ ?_
            · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Iic (2 * L)] (2 * L)]
                  fun z ↦ deriv g (2 * L - z) :=
                Filter.Eventually.mono (Icc_mem_nhdsLE (by linarith)) fun z hz ↦
                  evenOddExtDeriv_eq_L_2L hL g hz.1 hz.2
              have h0 :=
                (hd_L_2L (2 * L) ⟨by linarith, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq
                  hev (evenOddExtDeriv_eq_L_2L hL g (by linarith) le_rfl)
              simpa using h0
            · have hev : evenOddExtDeriv L g =ᶠ[𝓝[Ici (2 * L)] (2 * L)]
                  fun z ↦ -deriv (deriv g) 0 * (z - 2 * L) :=
                Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦
                  evenOddExtDeriv_eq_right hL hbc0 hz
              exact (hd_right (2 * L)).hasDerivWithinAt.congr_of_eventuallyEq hev
                (evenOddExtDeriv_eq_right hL hbc0 le_rfl)
          · have hev : evenOddExtDeriv L g =ᶠ[𝓝 x]
                fun z ↦ -deriv (deriv g) 0 * (z - 2 * L) :=
              Filter.Eventually.mono (Ioi_mem_nhds h5) fun z hz ↦
                evenOddExtDeriv_eq_right hL hbc0 hz.le
            have hval2 : evenOddExtDeriv2 L g x = -deriv (deriv g) 0 := by
              dsimp only [evenOddExtDeriv2]
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right h5.not_ge]
            rw [hval2]
            exact (hd_right x).congr_of_eventuallyEq hev

private theorem continuousOn_evenOddExtDeriv2 {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg''_cont : ContinuousOn (deriv (deriv g)) (Icc 0 L))
    (hbcL2 : deriv (deriv g) L = 0) :
    ContinuousOn (evenOddExtDeriv2 L g) (Icc (-2 * L) (2 * L)) := by
  have h1 : ContinuousOn (evenOddExtDeriv2 L g) (Icc (-2 * L) (-L)) := by
    refine ((hg''_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ 2 * L + x).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩).neg).congr fun x hx ↦ ?_
    dsimp only [evenOddExtDeriv2, Function.comp, Pi.neg_apply]
    rw [ite_eq_right hx.1.not_gt, ite_eq_left hx.2]
  have h2 : ContinuousOn (evenOddExtDeriv2 L g) (Icc (-L) 0) := by
    refine (hg''_cont.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · dsimp only [evenOddExtDeriv2, Function.comp]
      rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show 2 * L + -L = L by ring, hbcL2,
        neg_zero, neg_neg, hbcL2]
    · dsimp only [evenOddExtDeriv2, Function.comp]
      rw [ite_eq_right (by linarith), ite_eq_right hlt.not_ge, ite_eq_left hx.2]
  have h3 : ContinuousOn (evenOddExtDeriv2 L g) (Icc 0 L) := by
    refine hg''_cont.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · dsimp only [evenOddExtDeriv2]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl, neg_zero]
    · dsimp only [evenOddExtDeriv2]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right hlt.not_ge, ite_eq_left hx.2]
  have h4 : ContinuousOn (evenOddExtDeriv2 L g) (Icc L (2 * L)) := by
    refine ((hg''_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ 2 * L - x).continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).neg).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · dsimp only [evenOddExtDeriv2, Function.comp, Pi.neg_apply]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left le_rfl, show 2 * L - L = L by ring, hbcL2, neg_zero]
    · dsimp only [evenOddExtDeriv2, Function.comp, Pi.neg_apply]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith), ite_eq_right hlt.not_ge, ite_eq_left hx.2]
  have h12 : ContinuousOn (evenOddExtDeriv2 L g) (Icc (-2 * L) 0) := by
    rw [← @Icc_union_Icc_eq_Icc _ _ (-2 * L) (-L) 0 (by linarith) (by linarith)]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have h34 : ContinuousOn (evenOddExtDeriv2 L g) (Icc 0 (2 * L)) := by
    rw [← @Icc_union_Icc_eq_Icc _ _ 0 L (2 * L) hL.le (by linarith)]
    exact h3.union_of_isClosed h4 isClosed_Icc isClosed_Icc
  rw [← @Icc_union_Icc_eq_Icc _ _ (-2 * L) 0 (2 * L) (by linarith) (by linarith)]
  exact h12.union_of_isClosed h34 isClosed_Icc isClosed_Icc

private theorem fourier_coe_4L {L : ℝ} (hL : 0 < L) (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle (4 * L)) =
      (Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) : ℂ) -
        (Real.sin ((k : ℝ) * Real.pi * x / (2 * L)) : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(4 * L) : ℂ) =
      -((k : ℂ) * ↑Real.pi * ↑x / (2 * ↑L)) * Complex.I := by
    push_cast; have : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'; field_simp [this]; ring
  rw [harg, show -((k : ℂ) * ↑Real.pi * ↑x / (2 * ↑L)) * Complex.I =
      ↑(-((k : ℝ) * Real.pi * x / (2 * L))) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem cos_sub_pi_mul_int (k : ℤ) (θ : ℝ) :
    Real.cos ((k : ℝ) * Real.pi - θ) = (if Even k then 1 else -1) * Real.cos θ := by
  have heq : (k : ℝ) * Real.pi - θ = -(θ - (k : ℝ) * Real.pi) := by ring
  rw [heq, Real.cos_neg]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte, one_mul]
    rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_sub_int_mul_two_pi]
  · simp only [Int.not_even_two_mul_add_one, ↓reduceIte, neg_mul, one_mul]
    rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi by
        push_cast; ring,
      show θ - ((m : ℝ) * (2 * Real.pi) + Real.pi) =
        (θ - Real.pi) - (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]

private theorem fourierCoeffOn_congr_right {a b₁ b₂ : ℝ} (h₁ : a < b₁) (h₂ : a < b₂)
    (hb : b₁ = b₂) (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn h₁ f k = fourierCoeffOn h₂ f k := by
  subst hb; rfl

private theorem fourierCoeffOn_evenOddExt_eq {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ g x)
    (hbc0 : deriv g 0 = 0) (hbcL : g L = 0) (k : ℤ) :
    fourierCoeffOn (by linarith : -2 * L < 2 * L) (fun x ↦ (evenOddExt L g x : ℂ)) k =
      if Even k then 0
      else (((1 / L) * ∫ x in (0 : ℝ)..L,
        g x * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) : ℝ) : ℂ) := by
  have hF_diff : ∀ x, HasDerivAt (evenOddExt L g) (evenOddExtDeriv L g x) x :=
    hasDerivAt_evenOddExt hL hg_diff hbc0 hbcL
  have hF_cont : Continuous (evenOddExt L g) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_diff x).continuousAt
  have hsub : 2 * L - -2 * L = 4 * L := by ring
  rw [fourierCoeffOn_eq_integral, hsub]
  let h : ℝ → ℂ := fun x ↦
    fourier (-k) (x : AddCircle (4 * L)) • (evenOddExt L g x : ℂ)
  have hh_cont : Continuous h :=
    Continuous.smul ((fourier (-k)).continuous.comp (AddCircle.continuous_mk' _))
      (Complex.continuous_ofReal.comp hF_cont)
  have hi_neg : IntervalIntegrable h volume (-2 * L) 0 := hh_cont.intervalIntegrable (-2 * L) 0
  have hi_pos : IntervalIntegrable h volume 0 (2 * L) := hh_cont.intervalIntegrable 0 (2 * L)
  have hsplit1 : ∫ x in (-2 * L)..(2 * L), h x =
      (∫ x in (-2 * L)..0, h x) + ∫ x in (0 : ℝ)..(2 * L), h x :=
    (intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos).symm
  have hflip : ∫ x in (-2 * L)..0, h x = ∫ x in (0 : ℝ)..(2 * L), h (-x) := by
    have hc := (intervalIntegral.integral_comp_neg (a := 0) (b := 2 * L) h).symm
    rw [neg_zero, show -(2 * L) = -2 * L by ring] at hc
    exact hc
  have hsum_pair : ∀ x : ℝ, h (-x) + h x =
      ((2 * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) * evenOddExt L g x : ℝ) : ℂ) := fun x ↦ by
    have h1 : h (-x) = fourier (-k) ((-x : ℝ) : AddCircle (4 * L)) * (evenOddExt L g (-x) : ℂ) :=
      smul_eq_mul _ _
    have h2 : h x = fourier (-k) (x : AddCircle (4 * L)) * (evenOddExt L g x : ℂ) :=
      smul_eq_mul _ _
    rw [h1, h2, evenOddExt_neg hL hbcL, fourier_coe_4L hL k (-x), fourier_coe_4L hL k x]
    have hcos : Real.cos ((k : ℝ) * Real.pi * (-x) / (2 * L)) =
        Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) := by
      rw [show (k : ℝ) * Real.pi * (-x) / (2 * L) = -((k : ℝ) * Real.pi * x / (2 * L)) by ring,
        Real.cos_neg]
    have hsin : Real.sin ((k : ℝ) * Real.pi * (-x) / (2 * L)) =
        -Real.sin ((k : ℝ) * Real.pi * x / (2 * L)) := by
      rw [show (k : ℝ) * Real.pi * (-x) / (2 * L) = -((k : ℝ) * Real.pi * x / (2 * L)) by ring,
        Real.sin_neg]
    rw [hcos, hsin]; push_cast; ring
  have hcomb : ∫ x in (-2 * L)..(2 * L), h x =
      ∫ x in (0 : ℝ)..(2 * L),
        ((2 * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) * evenOddExt L g x : ℝ) : ℂ) := by
    have hint_neg : IntervalIntegrable (fun x ↦ h (-x)) volume 0 (2 * L) :=
      (hh_cont.comp continuous_neg).intervalIntegrable 0 (2 * L)
    rw [hsplit1, hflip, ← intervalIntegral.integral_add hint_neg hi_pos]
    exact intervalIntegral.integral_congr fun x _ ↦ hsum_pair x
  let q : ℝ → ℝ := fun x ↦ 2 * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) * evenOddExt L g x
  have hq_cont : Continuous q :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const (2 * L)))).mul hF_cont
  have hq_split : ∫ x in (0 : ℝ)..(2 * L), q x =
      (∫ x in (0 : ℝ)..L, q x) + ∫ x in L..(2 * L), q x :=
    (intervalIntegral.integral_add_adjacent_intervals (hq_cont.intervalIntegrable 0 L)
      (hq_cont.intervalIntegrable L (2 * L))).symm
  have hq_shift : ∫ x in L..(2 * L), q x = ∫ x in (0 : ℝ)..L, q (2 * L - x) := by
    have hc := (intervalIntegral.integral_comp_sub_left q (2 * L) (a := 0) (b := L)).symm
    rw [sub_zero, show 2 * L - L = L by ring] at hc
    exact hc
  have hq_pair : ∀ x ∈ Icc 0 L, q x + q (2 * L - x) =
      if Even k then 0 else 4 * (g x * Real.cos ((k : ℝ) * Real.pi * x / (2 * L))) := fun x hx ↦ by
    have hcos_eq : Real.cos ((k : ℝ) * Real.pi * (2 * L - x) / (2 * L)) =
        (if Even k then 1 else -1) * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) := by
      have harg : (k : ℝ) * Real.pi * (2 * L - x) / (2 * L) =
          (k : ℝ) * Real.pi - (k : ℝ) * Real.pi * x / (2 * L) := by
        field_simp [hL.ne']
      rw [harg, cos_sub_pi_mul_int]
    dsimp [q]
    rw [evenOddExt_eq_0_L hL g hx.1 hx.2,
      evenOddExt_eq_L_2L hL hbcL (by linarith [hx.2]) (by linarith [hx.1]),
      show 2 * L - (2 * L - x) = x by ring, hcos_eq]
    split_ifs <;> ring
  have hq_tot : ∫ x in (0 : ℝ)..(2 * L), q x =
      if Even k then 0 else 4 * ∫ x in (0 : ℝ)..L,
        g x * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)) := by
    have hint_sub : IntervalIntegrable (fun x ↦ q (2 * L - x)) volume 0 L :=
      (hq_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ 2 * L - x)).intervalIntegrable 0 L
    rw [hq_split, hq_shift,
      ← intervalIntegral.integral_add (hq_cont.intervalIntegrable 0 L) hint_sub]
    have hcongr : ∫ x in (0 : ℝ)..L, q x + q (2 * L - x) =
        ∫ x in (0 : ℝ)..L, (if Even k then 0
          else 4 * (g x * Real.cos ((k : ℝ) * Real.pi * x / (2 * L)))) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx; exact hq_pair x hx
    rw [hcongr]
    split_ifs
    · simp
    · exact intervalIntegral.integral_const_mul 4 _
  rw [hcomb,
    show (∫ x in (0 : ℝ)..(2 * L), ((q x : ℝ) : ℂ)) =
      ((∫ x in (0 : ℝ)..(2 * L), q x : ℝ) : ℂ) from intervalIntegral.integral_ofReal,
    hq_tot, Complex.real_smul]
  split_ifs with hk
  · simp
  · push_cast
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hL_ne]

private theorem summable_inv_int_sq : Summable (fun k : ℤ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by simp
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simp [hnat]⟩

private theorem tsum_int_via_odd_nat {α : Type*} [AddCommGroup α] [UniformSpace α]
    [IsUniformAddGroup α] [CompleteSpace α] [T2Space α] {f : ℤ → α} (hf : Summable f)
    (heven : ∀ m : ℤ, f (2 * m) = 0) :
    HasSum (fun n : ℕ ↦ f (2 * (n : ℤ) + 1) + f (-(2 * (n : ℤ) + 1))) (∑' k : ℤ, f k) := by
  let σ : ℕ → ℤ := fun k ↦ if Even k then (k : ℤ) + 1 else -(k : ℤ)
  have hσ_even : ∀ n : ℕ, σ (2 * n) = 2 * (n : ℤ) + 1 := fun n ↦ by
    dsimp [σ]; rw [ite_eq_left (even_two_mul n)]
  have hσ_odd : ∀ n : ℕ, σ (2 * n + 1) = -(2 * (n : ℤ) + 1) := fun n ↦ by
    dsimp [σ]; rw [ite_eq_right (Nat.not_even_two_mul_add_one n)]
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    rcases Nat.even_or_odd' a with ⟨na, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨nb, rfl | rfl⟩
    · rw [hσ_even, hσ_even] at hab; omega
    · rw [hσ_even, hσ_odd] at hab; omega
    · rw [hσ_odd, hσ_even] at hab; omega
    · rw [hσ_odd, hσ_odd] at hab; omega
  have hσ_supp : ∀ k ∉ Set.range σ, f k = 0 := by
    intro k hk
    by_cases hke : Even k
    · rcases hke with ⟨m, rfl⟩
      rw [show m + m = 2 * m by ring]
      exact heven m
    · exfalso; apply hk
      by_cases hk0 : 0 ≤ k
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
        have hn_odd : ¬ Even n := by
          intro he; apply hke; rw [hn]; rcases he with ⟨q, rfl⟩; exact ⟨q, by omega⟩
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · exact (hn_odd (even_two_mul m)).elim
        · exact ⟨2 * m, by rw [hσ_even]; omega⟩
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hn_odd : ¬ Even n := by
          intro ⟨q, hq⟩; apply hke; refine ⟨-q, ?_⟩; omega
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · exact (hn_odd (even_two_mul m)).elim
        · exact ⟨2 * m + 1, by rw [hσ_odd]; omega⟩
  have hhs_σ : HasSum (f ∘ σ) (∑' k : ℤ, f k) :=
    (hσ_inj.hasSum_iff hσ_supp).mpr hf.hasSum
  have hinj1 : Function.Injective (fun n : ℕ ↦ 2 * (n : ℤ) + 1) := by
    intro a b hab; dsimp at hab; omega
  have hinj2 : Function.Injective (fun n : ℕ ↦ -(2 * (n : ℤ) + 1)) := by
    intro a b hab; dsimp at hab; omega
  have h1 := (hf.comp_injective hinj1).hasSum
  have h2 := (hf.comp_injective hinj2).hasSum
  have h1' : HasSum (fun n : ℕ ↦ (f ∘ σ) (2 * n)) (∑' n : ℕ, f (2 * (n : ℤ) + 1)) :=
    h1.congr_fun fun n ↦ by simp [Function.comp, hσ_even]
  have h2' : HasSum (fun n : ℕ ↦ (f ∘ σ) (2 * n + 1)) (∑' n : ℕ, f (-(2 * (n : ℤ) + 1))) :=
    h2.congr_fun fun n ↦ by simp [Function.comp, hσ_odd]
  have heq : (∑' n : ℕ, f (2 * (n : ℤ) + 1)) + (∑' n : ℕ, f (-(2 * (n : ℤ) + 1))) =
      ∑' k : ℤ, f k :=
    (h1'.even_add_odd h2').unique hhs_σ
  rw [← heq]
  exact h1.add h2

/-- Pointwise Fourier cosine expansion and Parseval's identity for `g'` on `[0, L]`
for any `C²` function `g` satisfying `g'(0) = 0`, `g(L) = 0`, and `g''(L) = 0`. -/
theorem fourierCosine_hasSum_and_parseval {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg''_cont : ContinuousOn (deriv (deriv g)) (Icc 0 L))
    (hg_diff1 : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ g x)
    (hg_diff2 : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv g) x)
    (hbc0 : deriv g 0 = 0) (hbcL : g L = 0) (hbcL2 : deriv (deriv g) L = 0) :
    let a : ℕ → ℝ := fun n ↦
      (2 / L) * ∫ x in (0 : ℝ)..L, g x * Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L))
    (∀ x ∈ Icc 0 L,
      HasSum (fun n : ℕ ↦ a n * Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L))) (g x)) ∧
    HasSum (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a n ^ 2)
      ((2 / L) * ∫ x in (0 : ℝ)..L, deriv g x ^ 2) := by
  intro a
  have : Fact (0 < 4 * L) := ⟨by positivity⟩
  have hab : -2 * L < 2 * L := by linarith
  let F_R := evenOddExt L g
  let F1_R := evenOddExtDeriv L g
  let F2_R := evenOddExtDeriv2 L g
  let F : ℝ → ℂ := fun x ↦ (F_R x : ℂ)
  let F1 : ℝ → ℂ := fun x ↦ (F1_R x : ℂ)
  let F2 : ℝ → ℂ := fun x ↦ (F2_R x : ℂ)
  have hF_diff : ∀ x, HasDerivAt F (F1 x) x := fun x ↦
    (hasDerivAt_evenOddExt hL hg_diff1 hbc0 hbcL x).ofReal_comp
  have hF1_diff : ∀ x, HasDerivAt F1 (F2 x) x := fun x ↦
    (hasDerivAt_evenOddExtDeriv hL hg_diff2 hbc0 hbcL2 x).ofReal_comp
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF_diff x).continuousAt
  have hF1_cont : Continuous F1 := continuous_iff_continuousAt.mpr fun x ↦ (hF1_diff x).continuousAt
  have hF2_cont : ContinuousOn F2 (Icc (-2 * L) (2 * L)) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_evenOddExtDeriv2 hL hg''_cont hbcL2)
  have hF_bdry : F (2 * L) - F (-2 * L) = 0 := by
    have hev := evenOddExt_neg hL hbcL (2 * L)
    dsimp [F, F_R]; rw [show (-2 * L : ℝ) = -(2 * L) by ring, hev, sub_self]
  have hF1_bdry : F1 (2 * L) - F1 (-2 * L) = 0 := by
    dsimp [F1, F1_R]
    rw [evenOddExtDeriv_eq_left hL hbc0 le_rfl, evenOddExtDeriv_eq_right hL hbc0 le_rfl]
    simp
  have hfc_step1 : ∀ k : ℤ, k ≠ 0 → fourierCoeffOn hab F k =
      (4 * L : ℂ) / (2 * Real.pi * Complex.I * k) * fourierCoeffOn hab F1 k := by
    intro k hk
    have hd := fourierCoeffOn_of_hasDerivAt hab hk (fun x _ ↦ hF_diff x)
      (hF1_cont.intervalIntegrable _ _)
    rw [hF_bdry, mul_zero, zero_sub,
      show (↑(2 * L) - ↑(-2 * L) : ℂ) = 4 * L by push_cast; ring] at hd
    rw [hd]; ring
  have hfc_step2 : ∀ k : ℤ, k ≠ 0 → fourierCoeffOn hab F1 k =
      (4 * L : ℂ) / (2 * Real.pi * Complex.I * k) * fourierCoeffOn hab F2 k := by
    intro k hk
    have hd := fourierCoeffOn_of_hasDerivAt hab hk (fun x _ ↦ hF1_diff x)
      (hF2_cont.intervalIntegrable_of_Icc hab.le)
    rw [hF1_bdry, mul_zero, zero_sub,
      show (↑(2 * L) - ↑(-2 * L) : ℂ) = 4 * L by push_cast; ring] at hd
    rw [hd]; ring
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc).exists_bound_of_continuousOn hF2_cont
  have hF2_bd : ∀ k : ℤ, ‖fourierCoeffOn hab F2 k‖ ≤ M₂ := fun k ↦ by
    rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_of_nonneg (by positivity),
      show (1 : ℝ) / (2 * L - -2 * L) = (4 * L)⁻¹ by ring]
    have hi : ‖∫ x in (-2 * L)..(2 * L),
        fourier (-k) (x : AddCircle (2 * L - -2 * L)) • F2 x‖ ≤ M₂ * |2 * L - -2 * L| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hab.le] at hx
      have hmem : x ∈ Icc (-2 * L) (2 * L) := Ioc_subset_Icc_self hx
      rw [smul_eq_mul, norm_mul, fourier_coe_apply]
      have hunit :
          ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(2 * L - -2 * L))‖ = 1 := by
        have hex : (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(2 * L - -2 * L) : ℂ) =
            ↑(2 * Real.pi * (-k : ℝ) * x / (4 * L)) * Complex.I := by push_cast; ring
        rw [hex, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, one_mul]
      exact hM₂ x hmem
    have h4L_abs : |2 * L - -2 * L| = 4 * L := by
      rw [show 2 * L - -2 * L = 4 * L by ring]; exact abs_of_pos (by positivity)
    rw [h4L_abs] at hi
    calc (4 * L)⁻¹ * ‖∫ x in (-2 * L)..(2 * L), _‖
        ≤ (4 * L)⁻¹ * (M₂ * (4 * L)) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = M₂ := by field_simp [hL.ne']
  have hF_summable : Summable (fun k : ℤ ↦ fourierCoeffOn hab F k) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun k : ℤ ↦ ((4 * L / (2 * Real.pi)) ^ 2 * max M₂ 0) * ((k : ℝ) ^ 2)⁻¹)
      (summable_inv_int_sq.mul_left _) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_singleton_iff] at hk ⊢
    by_contra hk0
    rw [hfc_step1 k hk0, hfc_step2 k hk0] at hk
    have hnorm : ‖(4 * L : ℂ) / (2 * Real.pi * Complex.I * k)‖ =
        (4 * L / (2 * Real.pi)) * |(k : ℝ)|⁻¹ := by
      rw [norm_div, show (4 * (L : ℂ)) = ((4 * L : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
      ring
    have hbd : ‖(4 * L : ℂ) / (2 * Real.pi * Complex.I * k) *
        ((4 * L : ℂ) / (2 * Real.pi * Complex.I * k) * fourierCoeffOn hab F2 k)‖ ≤
        (4 * L / (2 * Real.pi)) ^ 2 * max M₂ 0 * ((k : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, norm_mul, hnorm, ← sq_abs (k : ℝ), ← inv_pow]
      calc (4 * L / (2 * Real.pi)) * |(k : ℝ)|⁻¹ *
            ((4 * L / (2 * Real.pi)) * |(k : ℝ)|⁻¹ * ‖fourierCoeffOn hab F2 k‖)
          ≤ (4 * L / (2 * Real.pi)) * |(k : ℝ)|⁻¹ *
            ((4 * L / (2 * Real.pi)) * |(k : ℝ)|⁻¹ * max M₂ 0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((hF2_bd k).trans (le_max_left _ _)) (by positivity)) (by positivity)
        _ = (4 * L / (2 * Real.pi)) ^ 2 * max M₂ 0 * (|(k : ℝ)|⁻¹ ^ 2) := by ring
    exact lt_irrefl _ (lt_of_le_of_lt hbd hk)
  have hF_bdry_lift : F (-2 * L) = F (-2 * L + 4 * L) := by
    rw [show -2 * L + 4 * L = 2 * L by ring]; exact (sub_eq_zero.mp hF_bdry).symm
  let F_circ : C(AddCircle (4 * L), ℂ) :=
    ⟨AddCircle.liftIco (4 * L) (-2 * L) F,
      AddCircle.liftIco_continuous hF_bdry_lift hF_cont.continuousOn⟩
  have hcoeff_eq : ∀ k : ℤ, fourierCoeff F_circ k = fourierCoeffOn hab F k := fun k ↦ by
    change fourierCoeff (AddCircle.liftIco (4 * L) (-2 * L) F) k = fourierCoeffOn hab F k
    rw [fourierCoeff_liftIco_eq (T := 4 * L) (a := -2 * L) F k]
    exact fourierCoeffOn_congr_right _ hab (by ring) F k
  have hF_circ_summable : Summable (fourierCoeff F_circ) := by
    change Summable (fun k : ℤ ↦ fourierCoeff F_circ k)
    simp_rw [hcoeff_eq]
    exact hF_summable
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hpt := has_pointwise_sum_fourier_series_of_summable hF_circ_summable
      (x : AddCircle (4 * L))
    have hx_ico : x ∈ Ico (-2 * L) (-2 * L + 4 * L) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hval : F_circ (x : AddCircle (4 * L)) = (g x : ℂ) := by
      change AddCircle.liftIco (4 * L) (-2 * L) F (x : AddCircle (4 * L)) = (g x : ℂ)
      rw [AddCircle.liftIco_coe_apply hx_ico]
      dsimp [F, F_R]; rw [evenOddExt_eq_0_L hL g hx.1 hx.2]
    rw [hval] at hpt
    simp_rw [hcoeff_eq, smul_eq_mul] at hpt
    have hc_even : ∀ m : ℤ,
        fourierCoeffOn hab F (2 * m) * fourier (2 * m) (x : AddCircle (4 * L)) = 0 := fun m ↦ by
      rw [fourierCoeffOn_evenOddExt_eq hL hg_diff1 hbc0 hbcL (2 * m), ite_eq_left (even_two_mul m),
        zero_mul]
    have hsum_odd := tsum_int_via_odd_nat hpt.summable hc_even
    rw [hpt.tsum_eq] at hsum_odd
    have hpair_eq : ∀ n : ℕ,
        fourierCoeffOn hab F (2 * (n : ℤ) + 1) * fourier (2 * (n : ℤ) + 1) (x : AddCircle (4 * L)) +
          fourierCoeffOn hab F (-(2 * (n : ℤ) + 1)) *
            fourier (-(2 * (n : ℤ) + 1)) (x : AddCircle (4 * L)) =
        ((a n * Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) : ℝ) : ℂ) := fun n ↦ by
      dsimp only [a]
      have hodd1 : ¬ Even (2 * (n : ℤ) + 1) := Int.not_even_two_mul_add_one n
      have hodd2 : ¬ Even (-(2 * (n : ℤ) + 1)) := fun h ↦ hodd1 (even_neg.mp h)
      rw [fourierCoeffOn_evenOddExt_eq hL hg_diff1 hbc0 hbcL (2 * (n : ℤ) + 1), ite_eq_right hodd1,
        fourierCoeffOn_evenOddExt_eq hL hg_diff1 hbc0 hbcL (-(2 * (n : ℤ) + 1)), ite_eq_right hodd2]
      have hcos_neg : ∀ y : ℝ, Real.cos ((-(2 * (n : ℤ) + 1) : ℤ) * Real.pi * y / (2 * L)) =
          Real.cos (((2 * (n : ℤ) + 1 : ℤ) : ℝ) * Real.pi * y / (2 * L)) := fun y ↦ by
        push_cast
        rw [show (-(2 * (n : ℝ) + 1)) * Real.pi * y / (2 * L) =
          -((2 * (n : ℝ) + 1) * Real.pi * y / (2 * L)) by ring, Real.cos_neg]
      simp_rw [hcos_neg]
      have hf_pos : fourier (2 * (n : ℤ) + 1) (x : AddCircle (4 * L)) =
          (Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) : ℂ) +
            (Real.sin ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) : ℂ) * Complex.I := by
        have h := fourier_coe_4L hL (-(2 * (n : ℤ) + 1)) x
        simp only [neg_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
          Int.cast_one, Int.cast_neg] at h
        rw [h]
        have hc : Real.cos (-(2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) =
            Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) := by
          rw [show -(2 * (n : ℝ) + 1) * Real.pi * x / (2 * L) =
            -((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) by ring, Real.cos_neg]
        have hs : Real.sin (-(2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) =
            -Real.sin ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) := by
          rw [show -(2 * (n : ℝ) + 1) * Real.pi * x / (2 * L) =
            -((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) by ring, Real.sin_neg]
        rw [hc, hs]; push_cast; ring
      have hf_neg : fourier (-(2 * (n : ℤ) + 1)) (x : AddCircle (4 * L)) =
          (Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) : ℂ) -
            (Real.sin ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) : ℂ) * Complex.I := by
        simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using
          fourier_coe_4L hL (2 * (n : ℤ) + 1) x
      rw [hf_pos, hf_neg]
      push_cast; ring
    simp_rw [hpair_eq] at hsum_odd
    exact Complex.reCLM.hasSum hsum_odd
  · obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF1_cont.continuousOn
    have hF1_memLp : MemLp F1 2 (volume.restrict (Ioc (-2 * L) (2 * L))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (-2 * L) (2 * L))) :=
        ⟨by simp [Real.volume_Ioc]⟩
      refine MemLp.of_bound hF1_cont.aestronglyMeasurable M₁ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hM₁ x (Ioc_subset_Icc_self hx)
    have hpar := hasSum_sq_fourierCoeffOn hab hF1_memLp
    have hd_zero : ‖fourierCoeffOn hab F1 0‖ ^ 2 = 0 := by
      rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hint0 : ∫ x in (-2 * L)..(2 * L),
          fourier (-(0 : ℤ)) (x : AddCircle (2 * L - -2 * L)) • F1 x = 0 := by
        have hcongr : ∀ x : ℝ, fourier (-(0 : ℤ)) (x : AddCircle (2 * L - -2 * L)) • F1 x =
            F1 x := fun x ↦ by simp
        simp_rw [hcongr]
        have hsplit : ∫ x in (-2 * L)..(2 * L), F1 x =
            (∫ x in (-2 * L)..0, F1 x) + ∫ x in (0 : ℝ)..(2 * L), F1 x :=
          (intervalIntegral.integral_add_adjacent_intervals (hF1_cont.intervalIntegrable _ _)
            (hF1_cont.intervalIntegrable _ _)).symm
        have hflip : ∫ x in (-2 * L)..0, F1 x = ∫ x in (0 : ℝ)..(2 * L), F1 (-x) := by
          have hc := (intervalIntegral.integral_comp_neg (a := 0) (b := 2 * L) F1).symm
          rw [neg_zero, show -(2 * L) = -2 * L by ring] at hc
          exact hc
        have hodd : ∀ x : ℝ, F1 (-x) + F1 x = 0 := fun x ↦ by
          dsimp [F1, F1_R]; rw [evenOddExtDeriv_neg hL hbc0]; push_cast; ring
        have hint_neg : IntervalIntegrable (fun x ↦ F1 (-x)) volume 0 (2 * L) :=
          (hF1_cont.comp continuous_neg).intervalIntegrable 0 (2 * L)
        rw [hsplit, hflip,
          ← intervalIntegral.integral_add hint_neg (hF1_cont.intervalIntegrable _ _)]
        simp_rw [hodd, intervalIntegral.integral_zero]
      rw [hint0, norm_zero, mul_zero, sq_eq_zero_iff]
    have hd_nz : ∀ k : ℤ, k ≠ 0 →
        ‖fourierCoeffOn hab F1 k‖ ^ 2 =
          ((k : ℝ) * Real.pi / (2 * L)) ^ 2 * ‖fourierCoeffOn hab F k‖ ^ 2 := fun k hk ↦ by
      have h1 := hfc_step1 k hk
      have hmul : fourierCoeffOn hab F1 k =
          (2 * Real.pi * Complex.I * k / (4 * L : ℂ)) * fourierCoeffOn hab F k := by
        have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
        have hpi_ne : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
        rw [h1]; field_simp [hL_ne, hpi_ne]
      rw [hmul, norm_mul, mul_pow, norm_div,
        show (4 * (L : ℂ)) = ((4 * L : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
        mul_one, Complex.norm_intCast, div_pow, mul_pow, sq_abs]
      ring
    have hd_even : ∀ m : ℤ, ‖fourierCoeffOn hab F1 (2 * m)‖ ^ 2 = 0 := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simpa using hd_zero
      · rw [hd_nz (2 * m) (mul_ne_zero two_ne_zero hm),
          fourierCoeffOn_evenOddExt_eq hL hg_diff1 hbc0 hbcL (2 * m), ite_eq_left (even_two_mul m)]
        simp
    have hsum_odd := tsum_int_via_odd_nat hpar.summable hd_even
    rw [hpar.tsum_eq] at hsum_odd
    have hrhs : (2 * L - -2 * L)⁻¹ • ∫ x in (-2 * L)..(2 * L), ‖F1 x‖ ^ 2 =
        (1 / L) * ∫ x in (0 : ℝ)..L, deriv g x ^ 2 := by
      have hsub : 2 * L - -2 * L = 4 * L := by ring
      have hnorm_sq : ∀ x : ℝ, ‖F1 x‖ ^ 2 = F1_R x ^ 2 := fun x ↦ by
        dsimp [F1]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_sq]
      let sqF1 : ℝ → ℝ := fun x ↦ F1_R x ^ 2
      have hsq_cont : Continuous sqF1 := (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_evenOddExtDeriv hL hg_diff2 hbc0 hbcL2 x).continuousAt).pow 2
      have hsplit1 : ∫ x in (-2 * L)..(2 * L), sqF1 x =
          (∫ x in (-2 * L)..0, sqF1 x) + ∫ x in (0 : ℝ)..(2 * L), sqF1 x :=
        (intervalIntegral.integral_add_adjacent_intervals (hsq_cont.intervalIntegrable _ _)
          (hsq_cont.intervalIntegrable _ _)).symm
      have hflip : ∫ x in (-2 * L)..0, sqF1 x = ∫ x in (0 : ℝ)..(2 * L), sqF1 x := by
        have hc := (intervalIntegral.integral_comp_neg (a := 0) (b := 2 * L) sqF1).symm
        have heven : ∀ x : ℝ, sqF1 (-x) = sqF1 x := fun x ↦ by
          dsimp [sqF1, F1_R]; rw [evenOddExtDeriv_neg hL hbc0]; ring
        simp_rw [neg_zero, heven, show -(2 * L) = -2 * L by ring] at hc
        exact hc
      have hsplit2 : ∫ x in (0 : ℝ)..(2 * L), sqF1 x =
          (∫ x in (0 : ℝ)..L, sqF1 x) + ∫ x in L..(2 * L), sqF1 x :=
        (intervalIntegral.integral_add_adjacent_intervals (hsq_cont.intervalIntegrable 0 L)
          (hsq_cont.intervalIntegrable L (2 * L))).symm
      have hshift : ∫ x in L..(2 * L), sqF1 x = ∫ x in (0 : ℝ)..L, sqF1 (2 * L - x) := by
        have hc := (intervalIntegral.integral_comp_sub_left sqF1 (2 * L) (a := 0) (b := L)).symm
        rw [sub_zero, show 2 * L - L = L by ring] at hc
        exact hc
      have h_0_L : ∫ x in (0 : ℝ)..L, sqF1 x = ∫ x in (0 : ℝ)..L, deriv g x ^ 2 :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hL.le] at hx
          dsimp [sqF1, F1_R]; rw [evenOddExtDeriv_eq_0_L hL hbc0 hx.1 hx.2]
      have h_L_2L : ∫ x in (0 : ℝ)..L, sqF1 (2 * L - x) = ∫ x in (0 : ℝ)..L, deriv g x ^ 2 :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hL.le] at hx
          dsimp [sqF1, F1_R]
          rw [evenOddExtDeriv_eq_L_2L hL g (by linarith [hx.2]) (by linarith [hx.1]),
            show 2 * L - (2 * L - x) = x by ring]
      rw [hsub, smul_eq_mul, hsplit1, hflip, ← two_mul, hsplit2, hshift, h_0_L, h_L_2L]
      field_simp [hL.ne']; ring
    rw [hrhs] at hsum_odd
    have hpair_d : ∀ n : ℕ,
        ‖fourierCoeffOn hab F1 (2 * (n : ℤ) + 1)‖ ^ 2 +
          ‖fourierCoeffOn hab F1 (-(2 * (n : ℤ) + 1))‖ ^ 2 =
        (1 / 2) * (((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a n ^ 2) := fun n ↦ by
      have hnz1 : (2 * (n : ℤ) + 1) ≠ 0 := by omega
      have hnz2 : -(2 * (n : ℤ) + 1) ≠ 0 := by omega
      have hodd1 : ¬ Even (2 * (n : ℤ) + 1) := Int.not_even_two_mul_add_one n
      have hodd2 : ¬ Even (-(2 * (n : ℤ) + 1)) := fun h ↦ hodd1 (even_neg.mp h)
      rw [hd_nz _ hnz1, hd_nz _ hnz2,
        fourierCoeffOn_evenOddExt_eq hL hg_diff1 hbc0 hbcL (2 * (n : ℤ) + 1), ite_eq_right hodd1,
        fourierCoeffOn_evenOddExt_eq hL hg_diff1 hbc0 hbcL (-(2 * (n : ℤ) + 1)), ite_eq_right hodd2]
      have hcos_neg : ∀ y : ℝ, Real.cos ((-(2 * (n : ℤ) + 1) : ℤ) * Real.pi * y / (2 * L)) =
          Real.cos (((2 * (n : ℤ) + 1 : ℤ) : ℝ) * Real.pi * y / (2 * L)) := fun y ↦ by
        push_cast
        rw [show (-(2 * (n : ℝ) + 1)) * Real.pi * y / (2 * L) =
          -((2 * (n : ℝ) + 1) * Real.pi * y / (2 * L)) by ring, Real.cos_neg]
      simp_rw [hcos_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [a]; push_cast; ring
    simp_rw [hpair_d] at hsum_odd
    have hmul2 : HasSum
        (fun n : ℕ ↦ 2 * (1 / 2 * (((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a n ^ 2)))
        (2 * (1 / L * ∫ x in (0 : ℝ)..L, deriv g x ^ 2)) := by
      have h := hsum_odd.const_mul (2 : ℝ)
      simp_rw [Finset.mul_sum] at h
      exact h
    rw [show (2 / L) * ∫ x in (0 : ℝ)..L, deriv g x ^ 2 =
      2 * (1 / L * ∫ x in (0 : ℝ)..L, deriv g x ^ 2) by ring]
    exact hmul2.congr_fun fun n ↦ by ring

end Papers.arxiv_2202_08915

end
