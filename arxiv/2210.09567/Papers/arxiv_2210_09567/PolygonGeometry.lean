module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.Domains

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Convex Polygon Corner-Wedge Geometry and Holomorphic Germ Gluing

Geometric and local-to-global gluing infrastructure supporting Theorem 3 (`\label{polygon}`) of
`arXiv:2210.09567v1`:
1. Planar Cramer coordinates, nonempty interior (`interior_nonempty_of_isConvexPolygon`), inward
   angle-bisector cone bounds (`vertex_cone_bound_of_isConvexPolygon`), exterior bisector ray
   disjointness (`notMem_exteriorBisectorRay_of_ne_vertex`), and vertex/open-side separation.
2. Gluing locally holomorphic extensions on a compact convex set with nonempty interior to an open
   thickening (`exists_holomorphic_thickening_extension`).
3. Concrete convex right triangle `unitTrianglePolygon` with vertices $0, 1, i$ and full
   `IsConvexPolygon` verification for the Theorem 3 non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2210.09567».interior_nonempty_of_isConvexPolygon`,
  `Papers.«arxiv-2210.09567».vertex_cone_bound_of_isConvexPolygon`,
  `Papers.«arxiv-2210.09567».notMem_exteriorBisectorRay_of_ne_vertex`,
  `Papers.«arxiv-2210.09567».vertex_injective_of_isSimple`,
  `Papers.«arxiv-2210.09567».openPolygonSide_disjoint_vertices`.
* `Papers.«arxiv-2210.09567».exists_holomorphic_thickening_extension`.
* `Papers.«arxiv-2210.09567».unitTrianglePolygon`,
  `Papers.«arxiv-2210.09567».unitTriangleSet`,
  `Papers.«arxiv-2210.09567».isConvexPolygon_unitTrianglePolygon`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 1, Theorem 3 (`\label{polygon}`, lines 107--118) and Section 5 (line 459): convex
  polygon corner-wedge geometry and holomorphic gluing preparation.

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter Metric Set Topology
open scoped Pointwise Real

/-! ### 1. Planar Cramer Coordinates and Convex Polygon Wedge Geometry -/

private def detC (e₁ e₂ : ℂ) : ℝ := e₁.re * e₂.im - e₁.im * e₂.re

private lemma detC_ne_zero_of_affineIndependent {v₀ v₁ v₂ : ℂ}
    (hind : AffineIndependent ℝ ![v₀, v₁, v₂]) : detC (v₁ - v₀) (v₂ - v₀) ≠ 0 := by
  intro hdet
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![v₀, v₁, v₂] (0 : Fin 3)).mp hind
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hi_ne : i₁ ≠ i₂ := by decide
  have hv₁_ne : v₁ - v₀ ≠ 0 := sub_ne_zero.mpr (hind.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hrel (a b : ℝ) (hre : a * (v₁ - v₀).re + b * (v₂ - v₀).re = 0)
      (him : a * (v₁ - v₀).im + b * (v₂ - v₀).im = 0) : a = 0 ∧ b = 0 := by
    have hsum : a • (v₁ - v₀) + b • (v₂ - v₀) = 0 :=
      Complex.ext (by simpa [Complex.real_smul] using hre) (by simpa [Complex.real_smul] using him)
    have hpair := linearIndependent_iff'.mp hli {i₁, i₂} (fun x ↦ if x = i₁ then a else b)
    rw [Finset.sum_pair hi_ne] at hpair; simp only [↓reduceIte, hi_ne.symm] at hpair
    have hsum' : a • (![v₀, v₁, v₂] i₁.1 -ᵥ ![v₀, v₁, v₂] 0) +
        b • (![v₀, v₁, v₂] i₂.1 -ᵥ ![v₀, v₁, v₂] 0) = 0 := hsum
    exact ⟨by simpa using hpair hsum' i₁ (by simp),
      by simpa [hi_ne.symm] using hpair hsum' i₂ (by simp)⟩
  have hdet' : (v₁ - v₀).re * (v₂ - v₀).im - (v₁ - v₀).im * (v₂ - v₀).re = 0 := hdet
  have h1 := hrel (v₂ - v₀).re (-(v₁ - v₀).re) (by ring) (by linarith)
  have h2 := hrel (v₂ - v₀).im (-(v₁ - v₀).im) (by linarith) (by ring)
  exact hv₁_ne (Complex.ext (by simp only [Complex.zero_re]; linarith [h1.2])
    (by simp only [Complex.zero_im]; linarith [h2.2]))

private lemma cramer_expand {e₁ e₂ : ℂ} (hD : detC e₁ e₂ ≠ 0) (w : ℂ) :
    (detC w e₂ / detC e₁ e₂) • e₁ + (detC e₁ w / detC e₁ e₂) • e₂ = w := by
  have hD' : e₁.re * e₂.im - e₁.im * e₂.re ≠ 0 := hD
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, detC]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD']; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, detC]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD']; ring

/-- Every convex polygon $K$ has nonempty interior. -/
theorem interior_nonempty_of_isConvexPolygon {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    {K : Set ℂ} (hpoly : IsConvexPolygon poly K) : (interior K).Nonempty := by
  obtain ⟨_, hnd, hK_eq, _⟩ := isConvexPolygon_iff.mp hpoly
  set v₀ := poly 0; set v₁ := poly 1; set v₂ := poly 2
  set e₁ := v₁ - v₀; set e₂ := v₂ - v₀
  have hD : detC e₁ e₂ ≠ 0 := detC_ne_zero_of_affineIndependent (by
    simpa [v₀, v₁, v₂] using hnd 0)
  let s : ℂ → ℝ := fun z ↦ detC (z - v₀) e₂ / detC e₁ e₂
  let t : ℂ → ℝ := fun z ↦ detC e₁ (z - v₀) / detC e₁ e₂
  have hs_cont : Continuous s := by dsimp [s, detC]; fun_prop
  have ht_cont : Continuous t := by dsimp [t, detC]; fun_prop
  let U : Set ℂ := {z : ℂ | 0 < s z ∧ 0 < t z ∧ s z + t z < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const hs_cont).inter
    ((isOpen_lt continuous_const ht_cont).inter (isOpen_lt (hs_cont.add ht_cont) continuous_const))
  have hU_sub : U ⊆ K := by
    intro z ⟨hs, ht, hst⟩
    have hv0 : v₀ ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨0, rfl⟩
    have hv1 : v₁ ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨1, rfl⟩
    have hv2 : v₂ ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨2, rfl⟩
    have hcombo : z = (1 - (s z + t z)) • v₀ + (s z + t z) •
        ((s z / (s z + t z)) • v₁ + (t z / (s z + t z)) • v₂) := by
      have hst_pos : 0 < s z + t z := add_pos hs ht
      have h1 : s z • e₁ + t z • e₂ = z - v₀ := cramer_expand hD (z - v₀)
      have h2 : z = v₀ + s z • (v₁ - v₀) + t z • (v₂ - v₀) := by linear_combination -h1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos.ne',
        mul_div_cancel₀ _ hst_pos.ne']
      simp only [Complex.real_smul] at h2 ⊢; push_cast; linear_combination h2
    have hmid : (s z / (s z + t z)) • v₁ + (t z / (s z + t z)) • v₂ ∈ K :=
      hpoly.convex hv1 hv2 (div_nonneg hs.le (add_pos hs ht).le)
        (div_nonneg ht.le (add_pos hs ht).le) (by field_simp [(add_pos hs ht).ne'])
    rw [hcombo]
    exact hpoly.convex hv0 hmid (by linarith) (add_pos hs ht).le (by ring)
  set p : ℂ := v₀ + (1 / 3 : ℝ) • e₁ + (1 / 3 : ℝ) • e₂
  have hp_mem : p ∈ U := by
    have hp_sub : p - v₀ = (1 / 3 : ℝ) • e₁ + (1 / 3 : ℝ) • e₂ := by dsimp [p]; abel
    have hD' : e₁.re * e₂.im - e₁.im * e₂.re ≠ 0 := hD
    have hsp : s p = 1 / 3 := by
      dsimp [s]; rw [hp_sub]; dsimp [detC]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rw [div_eq_iff hD']; ring
    have htp : t p = 1 / 3 := by
      dsimp [t]; rw [hp_sub]; dsimp [detC]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rw [div_eq_iff hD']; ring
    exact ⟨by rw [hsp]; norm_num, by rw [htp]; norm_num, by rw [hsp, htp]; norm_num⟩
  exact ⟨p, interior_maximal hU_sub hU_open hp_mem⟩

private lemma coord_nonneg_of_convex_midpoint_notMem_interior
    {K : Set ℂ} (hK_conv : Convex ℝ K) {v₀ v₁ v₂ z : ℂ}
    (hv₀ : v₀ ∈ K) (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ K) (hz : z ∈ K)
    (hm_not_int : v₀ + (1 / 2 : ℝ) • (v₁ - v₀) ∉ interior K)
    (hD : detC (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    0 ≤ detC (v₁ - v₀) (z - v₀) / detC (v₁ - v₀) (v₂ - v₀) := by
  by_contra! hb_neg
  set e₁ := v₁ - v₀; set e₂ := v₂ - v₀
  set a : ℝ := detC (z - v₀) e₂ / detC e₁ e₂
  set b : ℝ := detC e₁ (z - v₀) / detC e₁ e₂
  have hz_eq : z - v₀ = a • e₁ + b • e₂ := (cramer_expand hD (z - v₀)).symm
  let s : ℂ → ℝ := fun w ↦ detC (w - v₀) e₂ / detC e₁ e₂
  let t : ℂ → ℝ := fun w ↦ detC e₁ (w - v₀) / detC e₁ e₂
  have hs_cont : Continuous s := by dsimp [s, detC]; fun_prop
  have ht_cont : Continuous t := by dsimp [t, detC]; fun_prop
  set ε : ℝ := min (1 / 8) ((-b) / (8 * (|a| + 2)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (neg_pos.mpr hb_neg) (by positivity))
  let U : Set ℂ := {w : ℂ | |s w - 1 / 2| < 1 / 8 ∧ |t w| < ε}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (hs_cont.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ht_cont) continuous_const)
  have hU_sub : U ⊆ K := by
    intro w ⟨hsw, htw⟩
    have hx_lo : 3 / 8 < s w := by linarith [(abs_lt.mp hsw).1]
    have hx_hi : s w < 5 / 8 := by linarith [(abs_lt.mp hsw).2]
    have htw_le : |t w| < 1 / 8 := htw.trans_le (min_le_left _ _)
    have hw_exp : w - v₀ = s w • e₁ + t w • e₂ := (cramer_expand hD (w - v₀)).symm
    rcases le_total 0 (t w) with hty | hty
    · have hst_pos : 0 < s w + t w := by linarith
      have hst_lt : s w + t w < 1 := by linarith [(abs_lt.mp htw_le).2]
      have hmid : (s w / (s w + t w)) • v₁ + (t w / (s w + t w)) • v₂ ∈ K :=
        hK_conv hv₁ hv₂ (div_nonneg (by linarith) hst_pos.le) (div_nonneg hty hst_pos.le)
          (by field_simp [hst_pos.ne'])
      have hw_comb : w = (1 - (s w + t w)) • v₀ + (s w + t w) •
          ((s w / (s w + t w)) • v₁ + (t w / (s w + t w)) • v₂) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos.ne',
          mul_div_cancel₀ _ hst_pos.ne']
        have h2 : w = v₀ + s w • (v₁ - v₀) + t w • (v₂ - v₀) := by linear_combination hw_exp
        simp only [Complex.real_smul] at h2 ⊢; push_cast; linear_combination h2
      rw [hw_comb]
      exact hK_conv hv₀ hmid (by linarith) hst_pos.le (by ring)
    · set c₃ : ℝ := t w / b
      have hc₃_nn : 0 ≤ c₃ := div_nonneg_of_nonpos hty hb_neg.le
      have hc₃_lt : c₃ < 1 / (8 * (|a| + 2)) := by
        have h1 : -t w < (-b) / (8 * (|a| + 2)) :=
          ((neg_le_abs (t w)).trans_lt htw).trans_le (min_le_right _ _)
        rw [show c₃ = (-t w) / (-b) by dsimp [c₃]; field_simp [hb_neg.ne]]
        exact (div_lt_iff₀ (neg_pos.mpr hb_neg)).mpr (by
          calc -t w < (-b) / (8 * (|a| + 2)) := h1
            _ = 1 / (8 * (|a| + 2)) * (-b) := by ring)
      have hc₃_small : c₃ < 1 / 16 := hc₃_lt.trans_le (by
        have hpos : 0 < |a| + 2 := by positivity
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg a])
      have hc₃a : |c₃ * a| < 1 / 8 := by
        rw [abs_mul, abs_of_nonneg hc₃_nn]
        calc c₃ * |a| ≤ c₃ * (|a| + 2) := mul_le_mul_of_nonneg_left (by linarith) hc₃_nn
          _ < (1 / (8 * (|a| + 2))) * (|a| + 2) :=
              mul_lt_mul_of_pos_right hc₃_lt (by positivity)
          _ = 1 / 8 := by field_simp [show |a| + 2 ≠ 0 by positivity]
      set c₁ : ℝ := s w - c₃ * a
      have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [(abs_lt.mp hc₃a).2]
      have hc₁₃_pos : 0 < c₁ + c₃ := by linarith
      have hc₁₃_lt : c₁ + c₃ < 1 := by dsimp [c₁]; linarith [(abs_lt.mp hc₃a).1, hc₃_small]
      have hmid : (c₁ / (c₁ + c₃)) • v₁ + (c₃ / (c₁ + c₃)) • z ∈ K :=
        hK_conv hv₁ hz (div_nonneg hc₁_pos.le hc₁₃_pos.le) (div_nonneg hc₃_nn hc₁₃_pos.le)
          (by field_simp [hc₁₃_pos.ne'])
      have hw_comb : w = (1 - (c₁ + c₃)) • v₀ + (c₁ + c₃) •
          ((c₁ / (c₁ + c₃)) • v₁ + (c₃ / (c₁ + c₃)) • z) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc₁₃_pos.ne',
          mul_div_cancel₀ _ hc₁₃_pos.ne']
        have hz1 : z = v₀ + a • (v₁ - v₀) + b • (v₂ - v₀) := by linear_combination hz_eq
        have hw1 : w = v₀ + s w • (v₁ - v₀) + t w • (v₂ - v₀) := by linear_combination hw_exp
        have hc₃b : c₃ * b = t w := div_mul_cancel₀ _ hb_neg.ne
        have hc₁a : c₁ + c₃ * a = s w := by dsimp [c₁]; ring
        simp only [Complex.real_smul] at hz1 hw1 ⊢; push_cast
        linear_combination hw1 + (c₃ : ℂ) * (-hz1) +
          (by exact_mod_cast hc₁a : (c₁ : ℂ) + (c₃ : ℂ) * (a : ℂ) = (s w : ℂ)) * (v₀ - v₁) +
          (by exact_mod_cast hc₃b : (c₃ : ℂ) * (b : ℂ) = (t w : ℂ)) * (v₀ - v₂)
      rw [hw_comb]
      exact hK_conv hv₀ hmid (by linarith) hc₁₃_pos.le (by ring)
  set m : ℂ := v₀ + (1 / 2 : ℝ) • e₁
  have hm_mem : m ∈ U := by
    have hm_sub : m - v₀ = (1 / 2 : ℝ) • e₁ := by dsimp [m]; abel
    have hD' : e₁.re * e₂.im - e₁.im * e₂.re ≠ 0 := hD
    have hsm : s m = 1 / 2 := by
      dsimp [s]; rw [hm_sub]; dsimp [detC]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rw [div_eq_iff hD']; ring
    have htm : t m = 0 := by
      dsimp [t]; rw [hm_sub]; dsimp [detC]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rw [div_eq_iff hD']; ring
    exact ⟨by rw [hsm]; norm_num, by rw [htm, abs_zero]; exact hε_pos⟩
  exact hm_not_int (interior_maximal hU_sub hU_open hm_mem)

/-- At every vertex `i` of a convex polygon `K`, there exists $c \in (0, 1)$ such that
$c \|z - \omega_i\| \le \mathrm{Re}(\overline{b_i}(z - \omega_i))$ for all $z \in K$. -/
theorem vertex_cone_bound_of_isConvexPolygon {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    {K : Set ℂ} (hpoly : IsConvexPolygon poly K) (i : Fin k) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K,
      c * ‖z - poly i‖ ≤ (star (inwardBisectorUnit poly i) * (z - poly i)).re := by
  obtain ⟨_, hnd, hK_eq, hfr_eq⟩ := isConvexPolygon_iff.mp hpoly
  set j : Fin k := (finRotate k).symm i
  have hj1 : j + 1 = i := by rw [← finRotate_apply j, Equiv.apply_symm_apply]
  have hj2 : j + 2 = finRotate k i := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by have := hpoly.three_le; omega⟩
    have h11 : (1 : Fin (m + 3)) + 1 = 2 := by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_one, Fin.val_two, Nat.mod_eq_of_lt (by omega)]
    rw [← h11, ← add_assoc, hj1, ← finRotate_apply]
  have hind_j : AffineIndependent ℝ ![poly j, poly i, poly (finRotate k i)] := by
    simpa [hj1, hj2] using hnd j
  have hind_i : AffineIndependent ℝ ![poly i, poly (finRotate k i), poly j] :=
    hind_j.comm_left.comm_right
  set v₀ := poly i; set vNext := poly (finRotate k i); set vPrev := poly j
  set eNext := vNext - v₀; set ePrev := vPrev - v₀
  have hD : detC eNext ePrev ≠ 0 := detC_ne_zero_of_affineIndependent hind_i
  have heNext_pos : 0 < ‖eNext‖ := norm_pos_iff.mpr fun h0 ↦ hD (by simp [detC, h0])
  have hePrev_pos : 0 < ‖ePrev‖ := norm_pos_iff.mpr fun h0 ↦ hD (by simp [detC, h0])
  set uNext : ℂ := eNext / (‖eNext‖ : ℂ); set uPrev : ℂ := ePrev / (‖ePrev‖ : ℂ)
  have huNext_norm : ‖uNext‖ = 1 := by
    simp [uNext, Complex.norm_real, div_self heNext_pos.ne']
  have huPrev_norm : ‖uPrev‖ = 1 := by
    simp [uPrev, Complex.norm_real, div_self hePrev_pos.ne']
  have huv_ne : uNext + uPrev ≠ 0 := fun h0 ↦ by
    have hrel : eNext = -(‖eNext‖ / ‖ePrev‖ : ℝ) • ePrev := by
      have hu : uNext = -uPrev := eq_neg_of_add_eq_zero_left h0
      have hmul := congrArg (fun x : ℂ ↦ (‖eNext‖ : ℂ) * x) hu
      dsimp [uNext, uPrev] at hmul
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr heNext_pos.ne')] at hmul
      exact hmul.trans (by rw [Complex.real_smul]; push_cast; ring)
    exact hD (by
      rw [hrel]; dsimp [detC]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
  have huv_pos : 0 < ‖uNext + uPrev‖ := norm_pos_iff.mpr huv_ne
  have huv_lt2 : ‖uNext + uPrev‖ < 2 := by
    have hle : ‖uNext + uPrev‖ ≤ 2 :=
      (norm_add_le uNext uPrev).trans (by rw [huNext_norm, huPrev_norm]; norm_num)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hdot : (star uNext * uPrev).re = 1 := by
      have hsq : ‖uNext + uPrev‖ ^ 2 = ‖uNext‖ ^ 2 + 2 * (star uNext * uPrev).re + ‖uPrev‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
      rw [heq, huNext_norm, huPrev_norm] at hsq; linarith
    have hdiff : ‖uNext - uPrev‖ ^ 2 = 0 := by
      have hsq : ‖uNext - uPrev‖ ^ 2 = ‖uNext‖ ^ 2 - 2 * (star uNext * uPrev).re + ‖uPrev‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
      rw [hsq, huNext_norm, huPrev_norm, hdot]; ring
    have hu_eq : uNext = uPrev := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    have he_eq : eNext = (‖eNext‖ / ‖ePrev‖ : ℝ) • ePrev := by
      have hmul := congrArg (fun x : ℂ ↦ (‖eNext‖ : ℂ) * x) hu_eq
      dsimp [uNext, uPrev] at hmul
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr heNext_pos.ne')] at hmul
      exact hmul.trans (by rw [Complex.real_smul]; push_cast; ring)
    exact hD (by
      rw [he_eq]; dsimp [detC]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
  set c : ℝ := ‖uNext + uPrev‖ / 2
  refine ⟨c, ⟨by positivity, by dsimp [c]; linarith⟩, fun z hz ↦ ?_⟩
  have hv₀_K : v₀ ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨i, rfl⟩
  have hvNext_K : vNext ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨finRotate k i, rfl⟩
  have hvPrev_K : vPrev ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨j, rfl⟩
  have hmNext_not_int : v₀ + (1 / 2 : ℝ) • (vNext - v₀) ∉ interior K := by
    have hm_mem : v₀ + (1 / 2 : ℝ) • (vNext - v₀) ∈ openPolygonSide poly i := by
      rw [mem_openPolygonSide_iff]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, v₀, vNext, Complex.real_smul]
      push_cast; ring
    exact (hfr_eq ▸ openPolygonSide_subset_boundary poly i hm_mem).2
  have hmPrev_not_int : v₀ + (1 / 2 : ℝ) • (vPrev - v₀) ∉ interior K := by
    have hm_mem : v₀ + (1 / 2 : ℝ) • (vPrev - v₀) ∈ openPolygonSide poly j := by
      rw [mem_openPolygonSide_iff]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hrot_j : finRotate k j = i := Equiv.apply_symm_apply (finRotate k) i
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot_j, v₀, vPrev,
        Complex.real_smul]
      push_cast; ring
    exact (hfr_eq ▸ openPolygonSide_subset_boundary poly j hm_mem).2
  have ht₀_nn : 0 ≤ detC eNext (z - v₀) / detC eNext ePrev :=
    coord_nonneg_of_convex_midpoint_notMem_interior hpoly.convex hv₀_K hvNext_K hvPrev_K hz
      hmNext_not_int hD
  have hs₀_nn : 0 ≤ detC (z - v₀) ePrev / detC eNext ePrev := by
    have hD' : detC ePrev eNext ≠ 0 := fun h0 ↦ hD (by dsimp [detC] at h0 ⊢; linarith)
    have h := coord_nonneg_of_convex_midpoint_notMem_interior hpoly.convex hv₀_K hvPrev_K hvNext_K
      hz hmPrev_not_int hD'
    refine h.trans_eq ?_
    have hnum : detC ePrev (z - v₀) = -detC (z - v₀) ePrev := by dsimp [detC]; ring
    have hden : detC ePrev eNext = -detC eNext ePrev := by dsimp [detC]; ring
    rw [hnum, hden, neg_div_neg_eq]
  set s : ℝ := (detC (z - v₀) ePrev / detC eNext ePrev) * ‖eNext‖
  set t : ℝ := (detC eNext (z - v₀) / detC eNext ePrev) * ‖ePrev‖
  have hs_nn : 0 ≤ s := mul_nonneg hs₀_nn heNext_pos.le
  have ht_nn : 0 ≤ t := mul_nonneg ht₀_nn hePrev_pos.le
  have hzw : z - v₀ = s • uNext + t • uPrev := by
    have hexp := (cramer_expand hD (z - v₀)).symm
    dsimp [s, t, uNext, uPrev]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr heNext_pos.ne'),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hePrev_pos.ne')]
    simpa [Complex.real_smul] using hexp
  have hb_eq : inwardBisectorUnit poly i = (uNext + uPrev) / (‖uNext + uPrev‖ : ℂ) :=
    inwardBisectorUnit_def poly i
  have hdot_uNext : (star (inwardBisectorUnit poly i) * uNext).re = c := by
    rw [hb_eq, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.div_ofReal_re]
    have hsq : ‖uNext + uPrev‖ ^ 2 = 2 * (star (uNext + uPrev) * uNext).re := by
      have h1 : ‖uNext‖ ^ 2 = 1 := by rw [huNext_norm]; norm_num
      have h2 : ‖uPrev‖ ^ 2 = 1 := by rw [huPrev_norm]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 h2 ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      linarith
    have hnum : (star (uNext + uPrev) * uNext).re = ‖uNext + uPrev‖ ^ 2 / 2 := by linarith
    have hstar : (starRingEnd ℂ (uNext + uPrev) * uNext).re =
        (star (uNext + uPrev) * uNext).re := rfl
    rw [hstar, hnum]; dsimp [c]; field_simp [huv_pos.ne']
  have hdot_uPrev : (star (inwardBisectorUnit poly i) * uPrev).re = c := by
    rw [hb_eq, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.div_ofReal_re]
    have hsq : ‖uNext + uPrev‖ ^ 2 = 2 * (star (uNext + uPrev) * uPrev).re := by
      have h1 : ‖uNext‖ ^ 2 = 1 := by rw [huNext_norm]; norm_num
      have h2 : ‖uPrev‖ ^ 2 = 1 := by rw [huPrev_norm]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 h2 ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      linarith
    have hnum : (star (uNext + uPrev) * uPrev).re = ‖uNext + uPrev‖ ^ 2 / 2 := by linarith
    have hstar : (starRingEnd ℂ (uNext + uPrev) * uPrev).re =
        (star (uNext + uPrev) * uPrev).re := rfl
    rw [hstar, hnum]; dsimp [c]; field_simp [huv_pos.ne']
  have hnorm_le : ‖z - v₀‖ ≤ s + t := by
    rw [hzw]
    calc ‖s • uNext + t • uPrev‖ ≤ ‖s • uNext‖ + ‖t • uPrev‖ := norm_add_le _ _
      _ = s * ‖uNext‖ + t * ‖uPrev‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_nn, Real.norm_of_nonneg ht_nn]
      _ = s + t := by rw [huNext_norm, huPrev_norm, mul_one, mul_one]
  have hre_eq : (star (inwardBisectorUnit poly i) * (z - v₀)).re = c * (s + t) := by
    rw [hzw, mul_add, Complex.add_re, Complex.real_smul, Complex.real_smul,
      mul_left_comm _ (s : ℂ), mul_left_comm _ (t : ℂ),
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hdot_uNext, hdot_uPrev]
    ring
  rw [hre_eq]
  exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)

/-- Every point of a convex polygon `K` distinct from `poly i` avoids `exteriorBisectorRay poly i`.
-/
theorem notMem_exteriorBisectorRay_of_ne_vertex {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    {K : Set ℂ} (hpoly : IsConvexPolygon poly K) (i : Fin k) {z : ℂ}
    (hzK : z ∈ K) (hz_ne : z ≠ poly i) : z ∉ exteriorBisectorRay poly i := by
  intro hmem
  obtain ⟨_, hnd, _, _⟩ := isConvexPolygon_iff.mp hpoly
  obtain ⟨t, ht_nn, hz_eq⟩ := mem_exteriorBisectorRay_iff.mp hmem
  obtain ⟨c, hc, hcone⟩ := vertex_cone_bound_of_isConvexPolygon hpoly i
  have hb_norm : ‖inwardBisectorUnit poly i‖ = 1 := norm_inwardBisectorUnit_eq_one hnd i
  have hsub : z - poly i = -((t : ℂ) * inwardBisectorUnit poly i) := by rw [hz_eq]; ring
  have hnorm : ‖z - poly i‖ = t := by
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn, hb_norm, mul_one]
  have hre : (star (inwardBisectorUnit poly i) * (z - poly i)).re = -t := by
    rw [hsub, mul_neg, Complex.neg_re, mul_left_comm, Complex.re_ofReal_mul]
    have hbb : (star (inwardBisectorUnit poly i) * inwardBisectorUnit poly i).re = 1 := by
      have := Complex.normSq_apply (inwardBisectorUnit poly i)
      have hsq : Complex.normSq (inwardBisectorUnit poly i) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hb_norm]; norm_num
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linarith
    rw [hbb, mul_one]
  have hbound := hcone z hzK
  rw [hnorm, hre] at hbound
  have ht0 : t = 0 := by nlinarith [hc.1]
  exact hz_ne (by simp [hz_eq, ht0])

/-- The vertices of a simple polygon are pairwise distinct. -/
theorem vertex_injective_of_isSimple {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    (hsimple : poly.IsSimple ℝ) : Function.Injective poly := by
  intro i j hij
  have hparam : poly.boundaryParam (i : ℕ) = poly.boundaryParam (j : ℕ) := by
    rwa [Polygon.boundaryParam_natCast, Polygon.boundaryParam_natCast]
  have hi : ((i : ℕ) : ℝ) ∈ Ico (0 : ℝ) (k : ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩
  have hj : ((j : ℕ) : ℝ) ∈ Ico (0 : ℝ) (k : ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j.isLt⟩
  exact Fin.ext (Nat.cast_injective (R := ℝ) (hsimple.injOn_boundaryParam hi hj hparam))

/-- Every open polygon side of a simple polygon avoids all polygon vertices. -/
theorem openPolygonSide_disjoint_vertices {k : ℕ} {poly : Polygon ℂ k}
    (hsimple : poly.IsSimple ℝ) (j i : Fin k) {z : ℂ} (hz : z ∈ openPolygonSide poly j) :
    z ≠ poly i := by
  rw [mem_openPolygonSide_iff] at hz; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  intro heq
  by_cases hij : i = j
  · subst hij
    have hdiff : t • (poly (finRotate k i) - poly i) = 0 := by
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.real_smul] at heq ⊢
      push_cast at heq ⊢; linear_combination heq
    rw [smul_eq_zero] at hdiff
    exact (hdiff.resolve_left ht0.ne') |> sub_eq_zero.mp |> (hsimple.hasNondegenerateEdges i).symm
  · by_cases hij' : i = finRotate k j
    · subst hij'
      have hdiff : (1 - t) • (poly (finRotate k j) - poly j) = 0 := by
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.real_smul] at heq ⊢
        push_cast at heq ⊢; linear_combination -heq
      rw [smul_eq_zero] at hdiff
      exact (hdiff.resolve_left (by linarith)) |> sub_eq_zero.mp |>
        (hsimple.hasNondegenerateEdges j).symm
    · exact hsimple.apply_notMem_edgeSet hij hij'
        (heq ▸ Polygon.edgePath_mem_edgeSet j ⟨ht0.le, ht1.le⟩)

/-! ### 2. Gluing Local Holomorphic Extensions on Compact Convex Sets -/

/-- A function admitting local holomorphic extensions around every point of a compact convex set
$K \subseteq \mathbb{C}$ with nonempty interior extends holomorphically to `thickening δ K` for
some $\delta > 0$. -/
theorem exists_holomorphic_thickening_extension {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {g : ℂ → ℂ}
    (hloc : ∀ z ∈ K, ∃ r > (0 : ℝ), ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball z r) ∧ EqOn H g (ball z r ∩ K)) :
    ∃ δ > (0 : ℝ), ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (thickening δ K) ∧ EqOn G g K := by
  classical
  choose r hr_pos H hH_diff hH_eq using hloc
  let rad : ℂ → ℝ := fun z ↦ if hz : z ∈ K then r z hz else 1
  let germ : ℂ → ℂ → ℂ := fun z ↦ if hz : z ∈ K then H z hz else 0
  have hrad_eq : ∀ z (hz : z ∈ K), rad z = r z hz := fun z hz ↦ by simp [rad, hz]
  have hgerm_eq : ∀ z (hz : z ∈ K), germ z = H z hz := fun z hz ↦ by simp [germ, hz]
  have hcov : K ⊆ ⋃ z ∈ K, ball z (rad z / 2) := fun z hz ↦
    mem_biUnion hz (mem_ball_self (by rw [hrad_eq z hz]; exact half_pos (hr_pos z hz)))
  obtain ⟨s₀, hs₀K, hs₀_fin, hs₀_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball (x := z) (ε := rad z / 2)) hcov
  let s : Finset ℂ := hs₀_fin.toFinset
  have hsK : ∀ a ∈ s, a ∈ K := fun a ha ↦ hs₀K (hs₀_fin.mem_toFinset.mp ha)
  have hs_cov : K ⊆ ⋃ a ∈ s, ball a (rad a / 2) := fun z hz ↦ by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hs₀_cov hz)
    exact mem_biUnion (hs₀_fin.mem_toFinset.mpr ha) hza
  have hK_ne : K.Nonempty := hK_int.mono interior_subset
  have hs_ne : s.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨z₀, hz₀⟩ := hK_ne; have := hs_cov hz₀; simp [hempty] at this
  set U_cov : Set ℂ := ⋃ a ∈ s, ball a (rad a / 2)
  have hU_open : IsOpen U_cov := isOpen_biUnion fun a _ ↦ isOpen_ball
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hs_cov
  set r_min : ℝ := s.inf' hs_ne (fun a ↦ rad a / 2)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun a ha ↦ by
    rw [hrad_eq a (hsK a ha)]; exact half_pos (hr_pos a (hsK a ha))
  set δ : ℝ := min δ₁ (r_min / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hr_min_pos)
  have hU_sub : thickening δ K ⊆ U_cov :=
    (thickening_mono (min_le_left _ _) K).trans hδ₁_sub
  have hcompat : ∀ a ∈ s, ∀ b ∈ s, ∀ w ∈ thickening δ K,
      w ∈ ball a (rad a / 2) → w ∈ ball b (rad b / 2) → germ a w = germ b w := by
    intro a ha b hb w hw hwa hwb
    rw [mem_thickening_iff] at hw; obtain ⟨y, hyK, hwy⟩ := hw
    have haK : a ∈ K := hsK a ha; have hbK : b ∈ K := hsK b hb
    have hya : y ∈ ball a (rad a) := by
      rw [mem_ball] at hwa ⊢
      have h1 : δ ≤ rad a / 2 := (min_le_right _ _).trans
        ((half_le_self hr_min_pos.le).trans (Finset.inf'_le _ ha))
      calc dist y a ≤ dist y w + dist w a := dist_triangle y w a
        _ = dist w y + dist w a := by rw [dist_comm]
        _ < δ + rad a / 2 := add_lt_add hwy hwa
        _ ≤ rad a := by linarith
    have hyb : y ∈ ball b (rad b) := by
      rw [mem_ball] at hwb ⊢
      have h1 : δ ≤ rad b / 2 := (min_le_right _ _).trans
        ((half_le_self hr_min_pos.le).trans (Finset.inf'_le _ hb))
      calc dist y b ≤ dist y w + dist w b := dist_triangle y w b
        _ = dist w y + dist w b := by rw [dist_comm]
        _ < δ + rad b / 2 := add_lt_add hwy hwb
        _ ≤ rad b := by linarith
    set V : Set ℂ := ball a (rad a) ∩ ball b (rad b)
    have hV_open : IsOpen V := isOpen_ball.inter isOpen_ball
    have hV_conn : IsPreconnected V := ((convex_ball a _).inter (convex_ball b _)).isPreconnected
    obtain ⟨ε, hε_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open y ⟨hya, hyb⟩
    obtain ⟨z₀, hz₀_int⟩ := hK_int
    obtain ⟨ρ, hρ_pos, hball_K⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int
    set τ : ℝ := min (1 / 2) (ε / (2 * (‖z₀ - y‖ + 1)))
    have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos hε_pos (by positivity))
    have hτ_lt1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set p : ℂ := (1 - τ) • y + τ • z₀
    have hp_V : p ∈ V := hball_V (by
      rw [mem_ball_iff_norm, show p - y = τ • (z₀ - y) by dsimp [p]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg hτ_pos.le]
      calc τ * ‖z₀ - y‖ ≤ (ε / (2 * (‖z₀ - y‖ + 1))) * ‖z₀ - y‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * (‖z₀ - y‖ + 1))) * (‖z₀ - y‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε_pos (by positivity))
        _ = ε / 2 := by field_simp [show ‖z₀ - y‖ + 1 ≠ 0 by positivity]
        _ < ε := half_lt_self hε_pos)
    have hp_int : p ∈ interior K := by
      refine mem_interior.mpr ⟨ball p (τ * ρ), fun u hu ↦ ?_, isOpen_ball,
        mem_ball_self (mul_pos hτ_pos hρ_pos)⟩
      set q : ℂ := z₀ + τ⁻¹ • (u - p)
      have hq_K : q ∈ K := interior_subset (hball_K (by
        rw [mem_ball_iff_norm, show q - z₀ = τ⁻¹ • (u - p) by dsimp [q]; abel,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
        rw [mem_ball_iff_norm] at hu
        calc τ⁻¹ * ‖u - p‖ < τ⁻¹ * (τ * ρ) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hτ_pos)
          _ = ρ := inv_mul_cancel_left₀ hτ_pos.ne' ρ))
      have hu_eq : u = (1 - τ) • y + τ • q := by
        dsimp [q, p]
        have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
        push_cast; field_simp [hτC]; ring
      rw [hu_eq]; exact hK_conv hyK hq_K (by linarith) hτ_pos.le (by ring)
    have hHa_an : AnalyticOnNhd ℂ (germ a) V :=
      (analyticOnNhd_iff_differentiableOn hV_open).mpr (by
        rw [hgerm_eq a haK]
        exact (hH_diff a haK).mono (by rw [← hrad_eq a haK]; exact inter_subset_left))
    have hHb_an : AnalyticOnNhd ℂ (germ b) V :=
      (analyticOnNhd_iff_differentiableOn hV_open).mpr (by
        rw [hgerm_eq b hbK]
        exact (hH_diff b hbK).mono (by rw [← hrad_eq b hbK]; exact inter_subset_right))
    have hEq_nhd : germ a =ᶠ[𝓝 p] germ b := by
      refine Filter.Eventually.mono ((hV_open.inter isOpen_interior).mem_nhds ⟨hp_V, hp_int⟩)
        fun u ⟨huV, hu_int⟩ ↦ ?_
      rw [hgerm_eq a haK, hgerm_eq b hbK,
        hH_eq a haK ⟨by simpa [hrad_eq a haK] using huV.1, interior_subset hu_int⟩,
        hH_eq b hbK ⟨by simpa [hrad_eq b hbK] using huV.2, interior_subset hu_int⟩]
    have hEqV := hHa_an.eqOn_of_preconnected_of_eventuallyEq hHb_an hV_conn hp_V hEq_nhd
    have hwa' : w ∈ ball a (rad a) := by
      have ha_pos : 0 < rad a := by rw [hrad_eq a haK]; exact hr_pos a haK
      exact ball_subset_ball (half_le_self ha_pos.le) hwa
    have hwb' : w ∈ ball b (rad b) := by
      have hb_pos : 0 < rad b := by rw [hrad_eq b hbK]; exact hr_pos b hbK
      exact ball_subset_ball (half_le_self hb_pos.le) hwb
    exact hEqV ⟨hwa', hwb'⟩
  let G : ℂ → ℂ := fun w ↦ if h : ∃ a ∈ s, w ∈ ball a (rad a / 2) then germ h.choose w else 0
  have hG_eq_germ : ∀ a ∈ s, ∀ w ∈ thickening δ K ∩ ball a (rad a / 2), G w = germ a w := by
    intro a ha w ⟨hw_th, hwa⟩
    have hex : ∃ b ∈ s, w ∈ ball b (rad b / 2) := ⟨a, ha, hwa⟩
    simp only [G, hex, ↓reduceDIte]
    exact hcompat hex.choose hex.choose_spec.1 a ha w hw_th hex.choose_spec.2 hwa
  refine ⟨δ, hδ_pos, G, fun w hw ↦ ?_, fun z hzK ↦ ?_⟩
  · obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp (hU_sub hw)
    have hGa : G =ᶠ[𝓝 w] germ a := Filter.Eventually.mono
      ((isOpen_thickening.inter isOpen_ball).mem_nhds ⟨hw, hwa⟩) (hG_eq_germ a ha)
    have hdiff_a : DifferentiableAt ℂ (germ a) w := by
      have haK : a ∈ K := hsK a ha
      have ha_pos : 0 < rad a := by rw [hrad_eq a haK]; exact hr_pos a haK
      have hwa' : w ∈ ball a (rad a) := ball_subset_ball (half_le_self ha_pos.le) hwa
      rw [hgerm_eq a haK]
      exact (hH_diff a haK).differentiableAt
        (isOpen_ball.mem_nhds (by simpa [hrad_eq a haK] using hwa'))
    exact (hdiff_a.congr_of_eventuallyEq hGa).differentiableWithinAt
  · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hs_cov hzK)
    have haK : a ∈ K := hsK a ha
    have ha_pos : 0 < rad a := by rw [hrad_eq a haK]; exact hr_pos a haK
    rw [hG_eq_germ a ha z ⟨self_subset_thickening hδ_pos K hzK, hza⟩, hgerm_eq a haK]
    exact hH_eq a haK
      ⟨by simpa [hrad_eq a haK] using ball_subset_ball (half_le_self ha_pos.le) hza, hzK⟩

/-! ### 3. Standard Convex Right Triangle Carrier for Non-Vacuity Witness -/

/-- Standard right triangle polygon with vertices $0, 1, i \in \mathbb{C}$. -/
def unitTrianglePolygon : Polygon ℂ 3 := ⟨![0, 1, Complex.I]⟩

/-- Vertex $0$ of `unitTrianglePolygon` is $0$. -/
@[simp, grind =] theorem unitTrianglePolygon_zero : unitTrianglePolygon 0 = 0 := by rfl

/-- Vertex $1$ of `unitTrianglePolygon` is $1$. -/
@[simp, grind =] theorem unitTrianglePolygon_one : unitTrianglePolygon 1 = 1 := by rfl

/-- Vertex $2$ of `unitTrianglePolygon` is $i$. -/
@[simp, grind =] theorem unitTrianglePolygon_two : unitTrianglePolygon 2 = Complex.I := by rfl

/-- Convex hull of the vertices of `unitTrianglePolygon`. -/
noncomputable def unitTriangleSet : Set ℂ := convexHull ℝ (range unitTrianglePolygon)

private lemma affineIndependent_unitTriangle :
    AffineIndependent ℝ (![(0 : ℂ), 1, Complex.I]) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), linearIndependent_iff']
  intro s g hg j hj
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hsum : ∑ i ∈ ({i₁, i₂} : Finset {x : Fin 3 // x ≠ 0}),
      (if i ∈ s then g i else 0) • (![(0 : ℂ), 1, Complex.I] i.1 -ᵥ 0) = 0 := by
    have hsub : s ⊆ ({i₁, i₂} : Finset {x : Fin 3 // x ≠ 0}) := fun x _ ↦ by
      rcases x with ⟨x, hx⟩; fin_cases x
      · exact absurd rfl hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by simp [hx])]
    refine (Finset.sum_congr rfl fun x hx ↦ by simp [hx]).trans hg
  have hne : i₁ ≠ i₂ := by decide
  rw [Finset.sum_pair hne] at hsum
  have hre := congrArg Complex.re hsum; have him := congrArg Complex.im hsum
  simp only [i₁, i₂, vsub_eq_sub, sub_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.zero_re, Complex.zero_im] at hre him
  rcases j with ⟨j, hj0⟩; fin_cases j
  · exact absurd rfl hj0
  · have h1 : (⟨1, hj0⟩ : {x : Fin 3 // x ≠ 0}) ∈ s := hj
    by_cases h2 : (⟨2, by decide⟩ : {x : Fin 3 // x ≠ 0}) ∈ s
    · simpa [h1, h2] using hre
    · simpa [h1, h2] using hre
  · have h2 : (⟨2, hj0⟩ : {x : Fin 3 // x ≠ 0}) ∈ s := hj
    by_cases h1 : (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 0}) ∈ s
    · simpa [h1, h2] using him
    · simpa [h1, h2] using him

/-- Explicit half-plane characterization of `unitTriangleSet`. -/
theorem mem_unitTriangleSet_iff {z : ℂ} :
    z ∈ unitTriangleSet ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1 := by
  let S : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im ≤ 1}
  have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
    · nlinarith [hu.1, hv.1]
    · nlinarith [hu.2.1, hv.2.1]
    · nlinarith [hu.2.2, hv.2.2]
  refine ⟨fun hz ↦ convexHull_min (by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [S, unitTrianglePolygon]) hS_conv hz,
    fun ⟨hre, him, hsum⟩ ↦ ?_⟩
  have hv0 : (0 : ℂ) ∈ unitTriangleSet := subset_convexHull ℝ _ ⟨(0 : Fin 3), rfl⟩
  have hv1 : (1 : ℂ) ∈ unitTriangleSet := subset_convexHull ℝ _ ⟨(1 : Fin 3), rfl⟩
  have hv2 : Complex.I ∈ unitTriangleSet := subset_convexHull ℝ _ ⟨(2 : Fin 3), rfl⟩
  by_cases hs0 : z.re + z.im = 0
  · have hz0 : z = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)
    exact hz0 ▸ hv0
  · have hs_pos : 0 < z.re + z.im := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
    have hmid : (z.re / (z.re + z.im)) • (1 : ℂ) + (z.im / (z.re + z.im)) • Complex.I ∈
        unitTriangleSet :=
      (convex_convexHull ℝ _) hv1 hv2 (div_nonneg hre hs_pos.le) (div_nonneg him hs_pos.le)
        (by field_simp [hs_pos.ne'])
    have hz_eq : z = (1 - (z.re + z.im)) • (0 : ℂ) + (z.re + z.im) •
        ((z.re / (z.re + z.im)) • (1 : ℂ) + (z.im / (z.re + z.im)) • Complex.I) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
        mul_div_cancel₀ _ hs_pos.ne']
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [hz_eq]
    exact (convex_convexHull ℝ _) hv0 hmid (by linarith) hs_pos.le (by ring)

/-- Explicit interior characterization of `unitTriangleSet`. -/
theorem interior_unitTriangleSet_eq :
    interior unitTriangleSet = {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (fun z hz ↦ mem_unitTriangleSet_iff.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
      hU_open)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have h1 := mem_unitTriangleSet_iff.mp (interior_subset (hball (show z - ((ε / 2 : ℝ) : ℂ) ∈
    ball z ε by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hε).le]; exact half_lt_self hε)))
  have h2 := mem_unitTriangleSet_iff.mp (interior_subset (hball (show z - ((ε / 2 : ℝ) : ℂ) * I ∈
    ball z ε by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]; exact half_lt_self hε)))
  have h3 := mem_unitTriangleSet_iff.mp (interior_subset (hball (show z + ((ε / 2 : ℝ) : ℂ) ∈
    ball z ε by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hε).le]; exact half_lt_self hε)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero] at h1 h2 h3
  exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2]⟩

/-- `unitTrianglePolygon` and `unitTriangleSet` form a convex polygon in $\mathbb{C}$. -/
theorem isConvexPolygon_unitTrianglePolygon :
    IsConvexPolygon unitTrianglePolygon unitTriangleSet := by
  let T : Affine.Triangle ℝ ℂ := ⟨![0, 1, Complex.I], affineIndependent_unitTriangle⟩
  have hT_eq : T.toPolygon = unitTrianglePolygon := rfl
  rw [isConvexPolygon_iff]
  refine ⟨hT_eq ▸ T.toPolygon_isSimple, hT_eq ▸ T.toPolygon_hasNondegenerateVertices, rfl, ?_⟩
  have hcl : IsClosed unitTriangleSet := by
    rw [show unitTriangleSet = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1} from
      Set.ext fun _ ↦ mem_unitTriangleSet_iff]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  rw [frontier, hcl.closure_eq, interior_unitTriangleSet_eq]
  apply Set.ext; intro z
  rw [Set.mem_sdiff, mem_unitTriangleSet_iff, Polygon.mem_boundary_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hre, him, hsum⟩, hnot⟩
    by_cases him0 : z.im = 0
    · refine ⟨(0 : Fin 3), z.re, ⟨hre, by linarith⟩, ?_⟩
      apply Complex.ext <;>
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon,
          Complex.real_smul, him0]
    · by_cases hre0 : z.re = 0
      · refine ⟨(2 : Fin 3), 1 - z.im, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext <;>
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon,
            Complex.real_smul, hre0]
      · have hsum1 : z.re + z.im = 1 := by
          by_contra hne
          exact hnot ⟨lt_of_le_of_ne hre (Ne.symm hre0), lt_of_le_of_ne him (Ne.symm him0),
            lt_of_le_of_ne hsum hne⟩
        refine ⟨(1 : Fin 3), z.im, ⟨him, by linarith⟩, ?_⟩
        apply Complex.ext <;>
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon,
            Complex.real_smul]; linarith
  · rintro ⟨i, t, ⟨ht0, ht1⟩, rfl⟩
    fin_cases i
    · refine ⟨⟨?_, ?_, ?_⟩, fun h ↦ ?_⟩
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]; linarith
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]; linarith
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon] at h
    · refine ⟨⟨?_, ?_, ?_⟩, fun h ↦ ?_⟩
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]; linarith
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]; linarith
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon] at h
    · refine ⟨⟨?_, ?_, ?_⟩, fun h ↦ ?_⟩
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]; linarith
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon]; linarith
      · simp [Polygon.edgePath, AffineMap.lineMap_apply_module, unitTrianglePolygon] at h

end Papers.arxiv_2210_09567
