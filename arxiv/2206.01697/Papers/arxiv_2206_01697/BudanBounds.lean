module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.Budan
public import Papers.arxiv_2206_01697.CurveLemmas

import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Budan–Fourier Bounds and Trigonometric Estimates for Fold-Symmetric Trinomials

Higher-order Maclaurin trigonometric bounds, Budan–Fourier positivity certificates for the
comparison polynomials, analytic estimates for the Suffridge trinomial, the critical parameter
`t* = π / (3 - α)`, large-`T` parameters (`α ∈ (0, 1 / 8]`), and finite-case certificates for
`T ∈ {3, 4, 5, 6}` (`α ∈ {1 / 4, 1 / 5, 1 / 6, 1 / 7}`) supporting `arXiv:2206.01697v1`.

## Main declarations

- Alternating Maclaurin bounds (`sin_lt_sub_cube_add_pow_five`..`sub_pow_eleven_lt_sin`,
  `sin_half_sq_lt_taylor`).
- `hatR_l2`, `hatR_l2_eval_pos`, `lemma_5_2_suffridge_gt_koebeSq`, `lemma_5_2_suffridge_gt_koebe`:
  Budan certificate and Suffridge trinomial lower bound.
- `hatR_l4`, `hatR_l4_eval_pos`, `lemma_5_4_mu_tStar_gt_one`, `lemma_5_4_curve_mu_tStar_gt_one`:
  Budan certificate and `μ(t*) > 1` bound.
- `hatR_l6`, `hatR_l6_eval_pos`, `lemma_5_6_large_T_bound_halfArg`, `lemma_5_6_large_T_bound`:
  Budan certificate and large-`T` (`α ∈ (0, 1 / 8]`) bounds (plus `_sq`).
- `phiSpecial_section353_strictAntiOn`, `section353SplitBounds`, `section353SplitBounds_def`,
  `section_3_5_3_cert_alpha_*`, `section_3_5_3_finite_cases`: special-direction reduction and
  certificates for `α ∈ {1 / 4, 1 / 5, 1 / 6, 1 / 7}`.

## Source correspondence

- `koebe.tex` (`arXiv:2206.01697v1`): Appendix Lemmas 5.2, 5.4, 5.6
  (lines 608–658, 680–730, 741–781) and Section 3.5.2–3.5.3 (lines 433, 512–560).

## Formalization Notes

- Lemma 5.4: `\Phi(\alpha, G_1(\alpha)) = 800 \alpha R(\alpha) / (3 - \alpha)^6`
  (not `100 \alpha R(\alpha) / (3 - \alpha)^6`, line 715), and line 729 cites `\eqref{inl2}`.
- Lemma 5.6, Sec. 3.5.3: printed `\sin(\pi \alpha) / 2` corresponds to
  `\sin(\pi \alpha / 2)` from `A(\pi / 2)` (line 548); both hold on `(0, 1 / 8]` and are proved.
-/

public section

noncomputable section

open Polynomial Set

namespace Papers.arxiv_2206_01697

/-! ### 1. Higher-Order Maclaurin Bounds for `Real.sin` and `Real.cos` -/

private lemma lt_of_zero_hasDerivAt_lt {f g f' g' : ℝ → ℝ}
    (hdf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hdg : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (hlt : ∀ t, 0 < t → f' t < g' t) (h0 : f 0 = g 0)
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    {x : ℝ} (hx : 0 < x) : f x < g x := by
  have hmono : StrictMonoOn (fun t ↦ g t - f t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (hg.sub hf) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [((hdg t ht).fun_sub (hdf t ht)).deriv]
    exact sub_pos.mpr (hlt t ht)
  have hpos := hmono Set.self_mem_Ici hx.le hx
  simp only [h0, sub_self] at hpos; exact sub_pos.mp hpos

/-- Degree-`4` Maclaurin upper bound: `Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24` for `0 < x`. -/
theorem cos_lt_one_sub_sq_add_pow_four {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  refine lt_of_zero_hasDerivAt_lt (g := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24)
    (g' := fun s ↦ -s + s ^ 3 / 6) (fun s _ ↦ Real.hasDerivAt_cos s) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert ((hasDerivAt_const s 1).fun_sub ((h.fun_pow 2).div_const 2)).fun_add
        ((h.fun_pow 4).div_const 24) using 1; norm_num; ring)
    (fun _ hs ↦ by linarith [Real.sin_gt_sub_cube hs]) (by simp) (by fun_prop) (by fun_prop) hx

/-- Degree-`5` Maclaurin upper bound: `Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120` for `0 < x`. -/
theorem sin_lt_sub_cube_add_pow_five {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  refine lt_of_zero_hasDerivAt_lt (g := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
    (g' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24) (fun s _ ↦ Real.hasDerivAt_sin s) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert (h.fun_sub ((h.fun_pow 3).div_const 6)).fun_add
        ((h.fun_pow 5).div_const 120) using 1; norm_num; ring)
    (fun _ hs ↦ cos_lt_one_sub_sq_add_pow_four hs) (by simp) (by fun_prop) (by fun_prop) hx

/-- Degree-`6` Maclaurin lower bound:
`1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x` for `0 < x`. -/
theorem sub_pow_six_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  refine lt_of_zero_hasDerivAt_lt (f := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
    (f' := fun s ↦ -s + s ^ 3 / 6 - s ^ 5 / 120) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert (((hasDerivAt_const s 1).fun_sub ((h.fun_pow 2).div_const 2)).fun_add
        ((h.fun_pow 4).div_const 24)).fun_sub ((h.fun_pow 6).div_const 720) using 1
      norm_num; ring) (fun s _ ↦ Real.hasDerivAt_cos s)
    (fun _ hs ↦ by linarith [sin_lt_sub_cube_add_pow_five hs]) (by simp) (by fun_prop)
    (by fun_prop) hx

/-- Degree-`7` Maclaurin lower bound:
`x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 < Real.sin x` for `0 < x`. -/
theorem sub_pow_seven_lt_sin {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 < Real.sin x := by
  refine lt_of_zero_hasDerivAt_lt (f := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
    (f' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert ((h.fun_sub ((h.fun_pow 3).div_const 6)).fun_add
        ((h.fun_pow 5).div_const 120)).fun_sub ((h.fun_pow 7).div_const 5040) using 1
      norm_num; ring) (fun s _ ↦ Real.hasDerivAt_sin s) (fun _ hs ↦ sub_pow_six_lt_cos hs)
    (by simp) (by fun_prop) (by fun_prop) hx

/-- Degree-`8` Maclaurin upper bound:
`Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320` for `0 < x`. -/
theorem cos_lt_add_pow_eight {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  refine lt_of_zero_hasDerivAt_lt
    (g := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
    (g' := fun s ↦ -s + s ^ 3 / 6 - s ^ 5 / 120 + s ^ 7 / 5040)
    (fun s _ ↦ Real.hasDerivAt_cos s) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert ((((hasDerivAt_const s 1).fun_sub ((h.fun_pow 2).div_const 2)).fun_add
        ((h.fun_pow 4).div_const 24)).fun_sub ((h.fun_pow 6).div_const 720)).fun_add
        ((h.fun_pow 8).div_const 40320) using 1; norm_num; ring)
    (fun _ hs ↦ by linarith [sub_pow_seven_lt_sin hs]) (by simp) (by fun_prop) (by fun_prop) hx

/-- Degree-`9` Maclaurin upper bound:
`Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880` for `0 < x`. -/
theorem sin_lt_add_pow_nine {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  refine lt_of_zero_hasDerivAt_lt
    (g := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)
    (g' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
    (fun s _ ↦ Real.hasDerivAt_sin s) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert (((h.fun_sub ((h.fun_pow 3).div_const 6)).fun_add
        ((h.fun_pow 5).div_const 120)).fun_sub ((h.fun_pow 7).div_const 5040)).fun_add
        ((h.fun_pow 9).div_const 362880) using 1; norm_num; ring)
    (fun _ hs ↦ cos_lt_add_pow_eight hs) (by simp) (by fun_prop) (by fun_prop) hx

/-- Degree-`10` Maclaurin lower bound:
`1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 < Real.cos x`
for `0 < x`. -/
theorem sub_pow_ten_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 < Real.cos x := by
  refine lt_of_zero_hasDerivAt_lt
    (f := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800)
    (f' := fun s ↦ -s + s ^ 3 / 6 - s ^ 5 / 120 + s ^ 7 / 5040 - s ^ 9 / 362880) (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert (((((hasDerivAt_const s 1).fun_sub ((h.fun_pow 2).div_const 2)).fun_add
        ((h.fun_pow 4).div_const 24)).fun_sub ((h.fun_pow 6).div_const 720)).fun_add
        ((h.fun_pow 8).div_const 40320)).fun_sub ((h.fun_pow 10).div_const 3628800) using 1
      norm_num; ring) (fun s _ ↦ Real.hasDerivAt_cos s)
    (fun _ hs ↦ by linarith [sin_lt_add_pow_nine hs]) (by simp) (by fun_prop) (by fun_prop) hx

/-- Degree-`11` Maclaurin lower bound:
`x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 < Real.sin x`
for `0 < x`. -/
theorem sub_pow_eleven_lt_sin {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 <
      Real.sin x := by
  refine lt_of_zero_hasDerivAt_lt
    (f := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^ 11 / 39916800)
    (f' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800)
    (fun s _ ↦ by
      have h := hasDerivAt_id' s
      convert ((((h.fun_sub ((h.fun_pow 3).div_const 6)).fun_add
        ((h.fun_pow 5).div_const 120)).fun_sub ((h.fun_pow 7).div_const 5040)).fun_add
        ((h.fun_pow 9).div_const 362880)).fun_sub ((h.fun_pow 11).div_const 39916800) using 1
      norm_num; ring) (fun s _ ↦ Real.hasDerivAt_sin s) (fun _ hs ↦ sub_pow_ten_lt_cos hs)
    (by simp) (by fun_prop) (by fun_prop) hx

/-- Half-angle squared sine upper bound: for `0 < x`,
`Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2` and
`Real.sin (x / 2) ^ 2 < x ^ 2 / 4 - x ^ 4 / 48 + x ^ 6 / 1440`. -/
theorem sin_half_sq_lt_taylor {x : ℝ} (hx : 0 < x) :
    Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 ∧
      Real.sin (x / 2) ^ 2 < x ^ 2 / 4 - x ^ 4 / 48 + x ^ 6 / 1440 := by
  have heq : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring]; ring
  exact ⟨heq, by rw [heq]; linarith [sub_pow_six_lt_cos hx]⟩

/-! ### 2. Budan Variation and `ℚ[π, √3]` Certificate Infrastructure -/

private def polyFromList {R : Type*} [Semiring R] (cs : List R) : R[X] :=
  cs.foldr (fun c p ↦ C c + X * p) 0

private lemma coeff_polyFromList {R : Type*} [Semiring R] (cs : List R) (k : ℕ) :
    (polyFromList cs).coeff k = cs[k]?.getD 0 := by
  induction cs generalizing k with
  | nil => simp [polyFromList]
  | cons c cs ih =>
    cases k with | zero => simp [polyFromList] | succ k => simpa [polyFromList] using ih k

private lemma natDegree_polyFromList_le {R : Type*} [Semiring R] (cs : List R) :
    (polyFromList cs).natDegree ≤ cs.length - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_polyFromList]; simp [List.getElem?_eq_none (by omega : cs.length ≤ k)]

private lemma polyFromList_ne_zero {R : Type*} [Semiring R] {cs : List R}
    (hne : cs ≠ []) (hlast : cs.getLast hne ≠ 0) : polyFromList cs ≠ 0 := by
  intro h0; have hc := congrArg (fun P : R[X] ↦ P.coeff (cs.length - 1)) h0
  rw [coeff_polyFromList, coeff_zero] at hc
  have hlt : cs.length - 1 < cs.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, ← List.getLast_eq_getElem hne] at hc
  exact hlast hc

private def taylorSignsInt (cs : List ℤ) (p d : ℤ) : List SignType :=
  (List.range cs.length).map fun k ↦ SignType.sign <| (List.range (cs.length - k)).foldl
    (fun acc j ↦
      acc + ((j + k).choose k : ℤ) * (cs[j + k]?.getD 0) * p ^ j * d ^ (cs.length - 1 - k - j)) 0

private lemma foldl_add_range_eq_sum {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (List.range n).foldl (fun acc j ↦ acc + f j) 0 = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

private lemma budanVariations_scaled100 {cs : List ℤ} (hne : cs ≠ [])
    (hlast : cs.getLast hne ≠ 0) (p d : ℤ) (hd : 0 < d) (n : ℕ)
    (hdec : (taylorSignsInt cs p d).signVariations = n) :
    budanVariations ((polyFromList (cs.map fun z : ℤ ↦ (z : ℚ) / 100)).map (algebraMap ℚ ℝ))
      (((p : ℚ) / (d : ℚ) : ℚ) : ℝ) = n := by
  rw [show (((p : ℚ) / (d : ℚ) : ℚ) : ℝ) = algebraMap ℚ ℝ ((p : ℚ) / (d : ℚ)) by rfl,
    budanVariations_map _ (algebraMap ℚ ℝ) Rat.cast_strictMono]
  set qs : List ℚ := cs.map fun z : ℤ ↦ (z : ℚ) / 100
  have hne' : qs ≠ [] := by simp [qs, hne]
  have hlen : qs.length = cs.length := by simp [qs]
  have hlast' : qs.getLast hne' ≠ 0 := by
    rw [List.getLast_eq_getElem hne']
    have hlt : qs.length - 1 < cs.length := by
      rw [hlen]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos
    simp only [qs, List.getElem_map, List.length_map]; rw [← List.getLast_eq_getElem hne]
    exact div_ne_zero (Int.cast_ne_zero.mpr hlast) (by norm_num)
  have hdeg : (polyFromList qs).natDegree = qs.length - 1 := by
    refine le_antisymm (natDegree_polyFromList_le qs) (le_natDegree_of_ne_zero ?_)
    rw [coeff_polyFromList, List.getElem?_eq_getElem
      (Nat.sub_lt (List.length_pos_of_ne_nil hne') one_pos),
      Option.getD_some, ← List.getLast_eq_getElem hne']; exact hlast'
  have hT0 : taylor ((p : ℚ) / (d : ℚ)) (polyFromList qs) ≠ 0 :=
    (taylor_eq_zero _ (polyFromList qs)).not.mpr (polyFromList_ne_zero hne' hlast')
  rw [budanVariations_eq_signVariations_taylor, signVariations_eq_signVariations_map_coeff hT0,
    natDegree_taylor, hdeg, Nat.sub_add_cancel (List.length_pos_of_ne_nil hne'), hlen,
    ← List.signVariations_map_sign, List.map_map, ← hdec]
  congr 1; refine List.map_congr_left fun k hk ↦ ?_; rw [List.mem_range] at hk
  have hcoeff_eq : (taylor ((p : ℚ) / (d : ℚ)) (polyFromList qs)).coeff k =
      ∑ j ∈ Finset.range (cs.length - k),
        ((j + k).choose k : ℚ) * (qs[j + k]?.getD 0) * ((p : ℚ) / (d : ℚ)) ^ j := by
    rw [taylor_coeff, eval_eq_sum_range' (n := cs.length - k)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hasseDeriv_coeff, coeff_polyFromList]
    · exact (natDegree_hasseDeriv_le (polyFromList qs) k).trans_lt
        (by have := natDegree_polyFromList_le qs; omega)
  have hscale_eq :
      100 * (d : ℚ) ^ (cs.length - 1 - k) * (taylor ((p : ℚ) / (d : ℚ)) (polyFromList qs)).coeff k =
        (((List.range (cs.length - k)).foldl (fun acc j ↦ acc + ((j + k).choose k : ℤ) *
          (cs[j + k]?.getD 0) * p ^ j * d ^ (cs.length - 1 - k - j)) 0 : ℤ) : ℚ) := by
    rw [hcoeff_eq, Finset.mul_sum, foldl_add_range_eq_sum (R := ℤ), Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have hd0 : (d : ℚ) ≠ 0 := (Int.cast_pos.mpr hd).ne'
    have hpow : (d : ℚ) ^ (cs.length - 1 - k) =
        (d : ℚ) ^ j * (d : ℚ) ^ (cs.length - 1 - k - j) := by rw [← pow_add]; congr 1; omega
    have hqs : qs[j + k]?.getD 0 = (cs[j + k]?.getD 0 : ℚ) / 100 := by
      have hlt : j + k < cs.length := by omega
      simp [qs, List.getElem?_eq_getElem (by simpa [hlen] using hlt)]
    rw [hqs, hpow, div_pow]; push_cast; field_simp [hd0]
  have hsign1 : SignType.sign ((taylor ((p : ℚ) / (d : ℚ)) (polyFromList qs)).coeff k) =
      SignType.sign (100 * (d : ℚ) ^ (cs.length - 1 - k) *
        (taylor ((p : ℚ) / (d : ℚ)) (polyFromList qs)).coeff k) := by
    rw [sign_mul, sign_pos (mul_pos (by norm_num) (pow_pos (Int.cast_pos.mpr hd) _)), one_mul]
  have hsign2 : ∀ z : ℤ, SignType.sign (z : ℚ) = SignType.sign z := fun z ↦ by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [sign_neg (Int.cast_lt_zero.mpr hz), sign_neg hz]
    · simp
    · rw [sign_pos (Int.cast_pos.mpr hz), sign_pos hz]
  simp only [Function.comp_def]; rw [hsign1, hscale_eq, hsign2]

private def qpsEval (l : List (ℚ × ℕ × Bool)) : ℝ :=
  l.foldl (fun acc x ↦ acc + (x.1 : ℝ) * Real.pi ^ x.2.1 * cond x.2.2 (Real.sqrt 3) 1) 0

private def qpsLower (piLo piHi s3Lo s3Hi : ℚ) (l : List (ℚ × ℕ × Bool)) : ℚ :=
  l.foldl (fun acc x ↦ acc + if 0 ≤ x.1 then x.1 * piLo ^ x.2.1 * cond x.2.2 s3Lo 1
    else x.1 * piHi ^ x.2.1 * cond x.2.2 s3Hi 1) 0

private lemma qpsLower_le_qpsEval_aux {piLo piHi s3Lo s3Hi : ℚ}
    (hpi1 : (piLo : ℝ) ≤ Real.pi) (hpi2 : Real.pi ≤ piHi) (hpi0 : 0 ≤ piLo)
    (hs1 : (s3Lo : ℝ) ≤ Real.sqrt 3) (hs2 : Real.sqrt 3 ≤ s3Hi) (hs0 : 0 ≤ s3Lo)
    (l : List (ℚ × ℕ × Bool)) (aQ : ℚ) (aR : ℝ) (ha : (aQ : ℝ) ≤ aR) :
    ((l.foldl (fun (acc : ℚ) x ↦
        acc + if 0 ≤ x.1 then x.1 * piLo ^ x.2.1 * cond x.2.2 s3Lo 1
              else x.1 * piHi ^ x.2.1 * cond x.2.2 s3Hi 1) aQ : ℚ) : ℝ) ≤
      l.foldl (fun acc x ↦
        acc + (x.1 : ℝ) * Real.pi ^ x.2.1 * cond x.2.2 (Real.sqrt 3) 1) aR := by
  induction l generalizing aQ aR with
  | nil => exact ha
  | cons x xs ih =>
    rcases x with ⟨c, n, b⟩; simp only [List.foldl_cons]; refine ih _ _ ?_
    have hpow1 := pow_le_pow_left₀ (Rat.cast_nonneg.mpr hpi0) hpi1 n
    have hpow2 := pow_le_pow_left₀ Real.pi_pos.le hpi2 n
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
      have hc1 : ((cond b s3Lo 1 : ℚ) : ℝ) ≤ cond b (Real.sqrt 3) 1 := by cases b <;> simp [hs1]
      have hc0 : (0 : ℝ) ≤ ((cond b s3Lo 1 : ℚ) : ℝ) := by cases b <;> simp [hs0]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (Rat.cast_nonneg.mpr hc))
        hc1 hc0 (mul_nonneg (Rat.cast_nonneg.mpr hc) (pow_nonneg Real.pi_pos.le n))]
    · simp only [hc, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
      have hc2 : cond b (Real.sqrt 3) 1 ≤ ((cond b s3Hi 1 : ℚ) : ℝ) := by cases b <;> simp [hs2]
      have hprod := mul_le_mul hpow2 hc2 (by cases b <;> simp [Real.sqrt_nonneg 3])
        (pow_nonneg (by linarith [Real.pi_pos, hpi2]) n)
      rw [mul_assoc (c : ℝ), mul_assoc (c : ℝ)] at *
      linarith [mul_le_mul_of_nonpos_left hprod (Rat.cast_nonpos.mpr (le_of_not_ge hc))]

private def evalQPSPoly (ls : List (List (ℚ × ℕ × Bool))) (α : ℝ) : ℝ :=
  ls.foldr (fun l acc ↦ qpsEval l + α * acc) 0

private lemma polyFromList_map_eval_le_evalQPSPoly
    {cs : List ℚ} {ls : List (List (ℚ × ℕ × Bool))}
    (hfor : List.Forall₂ (fun h l ↦ h ≤ qpsLower (3141592 / 10 ^ 6) (3141593 / 10 ^ 6)
      (17320508 / 10 ^ 7) (17320509 / 10 ^ 7) l) cs ls)
    {α : ℝ} (hα : 0 ≤ α) :
    ((polyFromList cs).map (algebraMap ℚ ℝ)).eval α ≤ evalQPSPoly ls α := by
  have hpi1 : ((3141592 / 10 ^ 6 : ℚ) : ℝ) ≤ Real.pi := by push_cast; linarith [Real.pi_gt_d6]
  have hpi2 : Real.pi ≤ ((3141593 / 10 ^ 6 : ℚ) : ℝ) := by push_cast; linarith [Real.pi_lt_d6]
  have hs1 : ((17320508 / 10 ^ 7 : ℚ) : ℝ) ≤ Real.sqrt 3 := by
    push_cast; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hs2 : Real.sqrt 3 ≤ ((17320509 / 10 ^ 7 : ℚ) : ℝ) := by
    push_cast; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  induction hfor with
  | nil => simp [polyFromList, evalQPSPoly]
  | @cons c l cs ls hcl _ ih =>
    have hhead : (c : ℝ) ≤ qpsEval l := (Rat.cast_le.mpr hcl).trans
      (qpsLower_le_qpsEval_aux hpi1 hpi2 (by norm_num) hs1 hs2 (by norm_num) l 0 0 (by simp))
    simp only [polyFromList, List.foldr_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_C, eval_X,
      eq_ratCast, evalQPSPoly] at ih ⊢
    nlinarith

/-! ### 3. Appendix Lemma 5.2 (`hatR_l2`, Budan Positivity, and Suffridge Bound) -/

private def hatR_l2_int : List ℤ :=
  [942, -7260, 24039, -44426, 49013, -30797, 7146, 4350, -4453, 1792, -395, 46, -3]
private def hatR_l2_coeffs : List ℚ := hatR_l2_int.map fun z : ℤ ↦ (z : ℚ) / 100

/-- The comparison polynomial `\hat{R}` of degree `12` from the Suffridge vs. Koebe estimate. -/
def hatR_l2 : ℝ[X] := (polyFromList hatR_l2_coeffs).map (algebraMap ℚ ℝ)

/-- Explicit expanded form of `hatR_l2`. -/
theorem hatR_l2_def :
    hatR_l2 =
      C 9.42 - C 72.60 * X + C 240.39 * X ^ 2 - C 444.26 * X ^ 3 + C 490.13 * X ^ 4 -
        C 307.97 * X ^ 5 + C 71.46 * X ^ 6 + C 43.50 * X ^ 7 - C 44.53 * X ^ 8 +
        C 17.92 * X ^ 9 - C 3.95 * X ^ 10 + C 0.46 * X ^ 11 - C 0.03 * X ^ 12 := by
  simp only [hatR_l2, hatR_l2_coeffs, hatR_l2_int, polyFromList, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_zero, eq_ratCast]; norm_num; ring

/-- Evaluation formula for `hatR_l2` at a real parameter `α`. -/
theorem hatR_l2_eval (α : ℝ) :
    hatR_l2.eval α =
      9.42 - 72.60 * α + 240.39 * α ^ 2 - 444.26 * α ^ 3 + 490.13 * α ^ 4 - 307.97 * α ^ 5 +
        71.46 * α ^ 6 + 43.50 * α ^ 7 - 44.53 * α ^ 8 + 17.92 * α ^ 9 - 3.95 * α ^ 10 +
        0.46 * α ^ 11 - 0.03 * α ^ 12 := by
  rw [hatR_l2_def]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]

/-- Derivative sign variation count of `hatR_l2` at `0` equals `11`. -/
theorem budanVariations_hatR_l2_zero : budanVariations hatR_l2 0 = 11 := by
  simpa [hatR_l2, hatR_l2_coeffs] using budanVariations_scaled100
    (by simp [hatR_l2_int]) (by simp [hatR_l2_int]) 0 1 one_pos 11 (by decide)

/-- Derivative sign variation count of `hatR_l2` at `1 / 2` equals `11`. -/
theorem budanVariations_hatR_l2_half : budanVariations hatR_l2 (1 / 2) = 11 := by
  simpa [hatR_l2, hatR_l2_coeffs] using budanVariations_scaled100
    (by simp [hatR_l2_int]) (by simp [hatR_l2_int]) 1 2 two_pos 11 (by decide)

/-- Positivity of `hatR_l2` on the closed interval `[0, 1 / 2]` via the Budan–Fourier
certificate. -/
theorem hatR_l2_eval_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 < hatR_l2.eval α :=
  eval_pos_of_mem_Icc_of_budanVariations_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by rw [hatR_l2_eval]; norm_num)
    (budanVariations_hatR_l2_zero.trans budanVariations_hatR_l2_half.symm) α hα

private def l2QPS : List (List (ℚ × ℕ × Bool)) :=
  [ [(-1594323 / 31250, 0, false), (354294 / 15625, 1, true), (-1594323 / 250000, 2, false)],
    [(20726199 / 125000, 0, false), (-1121931 / 15625, 1, true), (964467 / 62500, 2, false)],
    [(-57927069 / 250000, 0, false), (3090231 / 31250, 1, true), (-872613 / 62500, 2, false),
      (5832 / 15625, 3, true), (531441 / 1000000, 4, false)],
    [(11396457 / 62500, 0, false), (-4835457 / 62500, 1, true), (269001 / 62500, 2, false),
      (-2916 / 3125, 3, true), (-508113 / 250000, 4, false)],
    [(-177147 / 2000, 0, false), (94041 / 2500, 1, true), (206307 / 125000, 2, false),
      (15066 / 15625, 3, true), (835191 / 250000, 4, false), (-72 / 15625, 5, true),
      (-177147 / 10000000, 6, false)],
    [(3405159 / 125000, 0, false), (-363771 / 31250, 1, true), (-114939 / 62500, 2, false),
      (-1647 / 3125, 3, true), (-763587 / 250000, 4, false), (132 / 15625, 5, true),
      (175867 / 2500000, 6, false)],
    [(-1296891 / 250000, 0, false), (34992 / 15625, 1, true), (8019 / 12500, 2, false),
      (2511 / 15625, 3, true), (848799 / 500000, 4, false), (-18 / 3125, 5, true),
      (-11733 / 100000, 6, false)],
    [(8748 / 15625, 0, false), (-15309 / 62500, 1, true), (-6561 / 62500, 2, false),
      (-81 / 3125, 3, true), (-29403 / 50000, 4, false), (27 / 15625, 5, true),
      (268041 / 2500000, 6, false)],
    [(-6561 / 250000, 0, false), (729 / 62500, 1, true), (1701 / 250000, 2, false),
      (27 / 15625, 3, true), (31023 / 250000, 4, false), (-3 / 15625, 5, true),
      (-11797 / 200000, 6, false)],
    [(-729 / 50000, 4, false), (50301 / 2500000, 6, false)], [(729 / 1000000, 4, false),
    (-10449 / 2500000, 6, false)], [(243 / 500000, 6, false)], [(-243 / 10000000, 6, false)] ]

private lemma l2_forall :
    List.Forall₂ (fun h l ↦ h ≤ qpsLower (3141592 / 10 ^ 6) (3141593 / 10 ^ 6)
      (17320508 / 10 ^ 7) (17320509 / 10 ^ 7) l) hatR_l2_coeffs l2QPS := by
  dsimp [hatR_l2_coeffs, hatR_l2_int, l2QPS]
  repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ?_ ?_
  all_goals simp only [qpsLower, List.foldl_cons, List.foldl_nil, Bool.cond_true, Bool.cond_false]
  all_goals norm_num

private lemma cos_sq_pi_div_three_sub_lt_G1 {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let θ := Real.pi * α / (3 * (3 - α))
    Real.cos (Real.pi / (3 - α)) ^ 2 <
      1 / 4 - Real.sqrt 3 / 2 * θ + 1 / 2 * θ ^ 2 + Real.sqrt 3 / 3 * θ ^ 3 := by
  intro θ
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos hα.1) (by linarith [hα.2])
  have hcos_eq : Real.cos (Real.pi / (3 - α)) =
      1 / 2 * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ := by
    have hang : Real.pi / (3 - α) = Real.pi / 3 + θ := by dsimp [θ]; field_simp [h3α]; ring
    rw [hang, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq_eq : Real.cos (Real.pi / (3 - α)) ^ 2 =
      1 / 4 + 1 / 2 * Real.sin θ ^ 2 - Real.sqrt 3 / 4 * Real.sin (2 * θ) := by
    rw [hcos_eq]
    have h1 := Real.cos_sq' θ; have h2 := Real.sin_two_mul θ
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h1 + (Real.sqrt 3 / 4) * h2 + (1 / 4 * Real.sin θ ^ 2) * h3
  rw [hsq_eq]
  nlinarith [Real.sin_sq_lt_sq hθ_pos.ne', Real.sin_gt_sub_cube (mul_pos two_pos hθ_pos),
    show (0 : ℝ) < Real.sqrt 3 by positivity]

private lemma evalQPSPoly_l2_eq {α : ℝ} (h1α : 1 - α ≠ 0) (h3α : 3 - α ≠ 0) :
    let θ := Real.pi * α / (3 * (3 - α))
    let G1 := 1 / 4 - Real.sqrt 3 / 2 * θ + 1 / 2 * θ ^ 2 + Real.sqrt 3 / 3 * θ ^ 3
    let G2 := (Real.pi * α) ^ 2 / 4 - (Real.pi * α) ^ 4 / 48 + (Real.pi * α) ^ 6 / 1440
    10 ^ 7 * α ^ 2 * evalQPSPoly l2QPS α =
      1440 * 3 ^ 5 * (3 - α) ^ 6 * (1 - α) ^ 2 *
        (α * (2 - α) * (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * G1 ^ 2) - G2) := by
  intro θ G1 G2
  have hG1_mul : 27 * (3 - α) ^ 3 * G1 =
      (27 * (3 - α) ^ 3 / 4 + 3 * (3 - α) * (Real.pi * α) ^ 2 / 2) +
        Real.sqrt 3 * (-9 * (3 - α) ^ 2 * (Real.pi * α) / 2 + (Real.pi * α) ^ 3 / 3) := by
    dsimp [G1, θ]; field_simp [h3α]; ring
  set P0 : ℝ := 27 * (3 - α) ^ 3 / 4 + 3 * (3 - α) * (Real.pi * α) ^ 2 / 2
  set P1 : ℝ := -9 * (3 - α) ^ 2 * (Real.pi * α) / 2 + (Real.pi * α) ^ 3 / 3
  have hG1_sq : (27 * (3 - α) ^ 3) ^ 2 * G1 ^ 2 =
      P0 ^ 2 + 3 * P1 ^ 2 + 2 * Real.sqrt 3 * P0 * P1 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : (27 * (3 - α) ^ 3 * G1) ^ 2 = (P0 + Real.sqrt 3 * P1) ^ 2 := by rw [hG1_mul]
    linear_combination hsq + P1 ^ 2 * hs3
  have hstep1 : 1440 * 3 ^ 5 * (3 - α) ^ 6 * (1 - α) ^ 2 *
      (α * (2 - α) * (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * G1 ^ 2) - G2) =
      1440 / 3 * (α * (2 - α) * ((1 - α) ^ 2 * (3 * (3 - α)) ^ 6 -
          4 * (2 - α) ^ 2 * ((27 * (3 - α) ^ 3) ^ 2 * G1 ^ 2)) -
        G2 * (1 - α) ^ 2 * (3 * (3 - α)) ^ 6) := by field_simp [h1α]; ring
  rw [hstep1, hG1_sq]
  simp only [evalQPSPoly, l2QPS, qpsEval, List.foldr_cons, List.foldr_nil, List.foldl_cons,
    List.foldl_nil, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Bool.cond_true, Bool.cond_false,
    mul_one, pow_zero, pow_one, zero_add]; dsimp [P0, P1, G2]; ring

/-- Suffridge trinomial lower bound (squared form): for `α ∈ (0, 1 / 2]`,
`(4 * (1 - α) ^ 2 / (2 - α) ^ 2) * (1 - 1 / (α * (2 - α)) * sin (π * α / 2) ^ 2) >
(4 * cos (π / (3 - α)) ^ 2) ^ 2`. -/
theorem lemma_5_2_suffridge_gt_koebeSq {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (4 * (1 - α) ^ 2 / (2 - α) ^ 2) *
        (1 - 1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2) >
      (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 := by
  have hα0 : 0 < α := hα.1; have h1α : 0 < 1 - α := by linarith [hα.2]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have h3α : 0 < 3 - α := by linarith [hα.2]
  set G1 : ℝ := 1 / 4 - Real.sqrt 3 / 2 * (Real.pi * α / (3 * (3 - α))) +
    1 / 2 * (Real.pi * α / (3 * (3 - α))) ^ 2 + Real.sqrt 3 / 3 * (Real.pi * α / (3 * (3 - α))) ^ 3
  set G2 : ℝ := (Real.pi * α) ^ 2 / 4 - (Real.pi * α) ^ 4 / 48 + (Real.pi * α) ^ 6 / 1440
  have hG1 : Real.cos (Real.pi / (3 - α)) ^ 2 < G1 := cos_sq_pi_div_three_sub_lt_G1 hα
  have hG2 := (sin_half_sq_lt_taylor (mul_pos Real.pi_pos hα0)).2
  have hR_pos : 0 < evalQPSPoly l2QPS α := (hatR_l2_eval_pos ⟨hα0.le, hα.2⟩).trans_le
    (by rw [hatR_l2]; exact polyFromList_map_eval_le_evalQPSPoly l2_forall hα0.le)
  have h_eq := evalQPSPoly_l2_eq h1α.ne' h3α.ne'; dsimp only at h_eq
  have h_col2 := sub_pos.mp (pos_of_mul_pos_right (by rw [← h_eq]; positivity :
    0 < 1440 * 3 ^ 5 * (3 - α) ^ 6 * (1 - α) ^ 2 *
      (α * (2 - α) * (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * G1 ^ 2) - G2)) (by positivity))
  have hstep := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hG1 (sq_nonneg _) two_ne_zero)
    (by positivity : 0 < α * (2 - α) * (4 * (2 - α) ^ 2 / (1 - α) ^ 2))
  have hdiff : α * (2 - α) * (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * G1 ^ 2) <
      α * (2 - α) * (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 *
        (Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2) :=
    by linarith [hstep, show α * (2 - α) * (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 *
        (Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2) - α * (2 - α) *
        (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * G1 ^ 2) =
      α * (2 - α) * (4 * (2 - α) ^ 2 / (1 - α) ^ 2) *
        (G1 ^ 2 - (Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2) by ring]
  have h_ineq : Real.sin (Real.pi * α / 2) ^ 2 < α * (2 - α) *
      (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * (Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2) :=
    hG2.trans (h_col2.trans hdiff)
  have hdiv_lt : 1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2 <
      1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * (Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 := by
    rw [one_div, inv_mul_lt_iff₀ (mul_pos hα0 h2α)]; exact h_ineq
  have h1 := mul_lt_mul_of_pos_left hdiv_lt (by positivity : 0 < 4 * (1 - α) ^ 2 / (2 - α) ^ 2)
  rw [show 4 * (1 - α) ^ 2 / (2 - α) ^ 2 *
      (1 - 4 * (2 - α) ^ 2 / (1 - α) ^ 2 * (Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2) =
      4 * (1 - α) ^ 2 / (2 - α) ^ 2 - (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 by
    field_simp [h1α.ne', h2α.ne']] at h1
  rw [gt_iff_lt, mul_sub, mul_one]; linarith

/-- Suffridge trinomial lower bound (square-root form): for `α ∈ (0, 1 / 2]`,
`2 * (1 - α) / (2 - α) * √(1 - 1 / (α * (2 - α)) * sin (π * α / 2) ^ 2) >
4 * cos (π / (3 - α)) ^ 2`. -/
theorem lemma_5_2_suffridge_gt_koebe {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (2 * (1 - α) / (2 - α)) *
        Real.sqrt (1 - 1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2) >
      4 * Real.cos (Real.pi / (3 - α)) ^ 2 := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hsq := lemma_5_2_suffridge_gt_koebeSq hα
  have hrad_pos : 0 < 1 - 1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2 :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt hsq) (by positivity)
  have heq : ((2 * (1 - α) / (2 - α)) * Real.sqrt
        (1 - 1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2)) ^ 2 =
      4 * (1 - α) ^ 2 / (2 - α) ^ 2 *
        (1 - 1 / (α * (2 - α)) * Real.sin (Real.pi * α / 2) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]; field_simp [h2α.ne']; ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (heq ▸ hsq)

/-! ### 4. Appendix Lemma 5.4 (`hatR_l4`, Budan Positivity, and `μ(t*) > 1`) -/

private def hatR_l4_int : List ℤ := [343, -1544, 2703, -2347, 1051, -240, 26, -2]

private def hatR_l4_coeffs : List ℚ := hatR_l4_int.map fun z : ℤ ↦ (z : ℚ) / 100

/-- The comparison polynomial `\hat{R}` of degree `7` for the critical parameter `t*`. -/
def hatR_l4 : ℝ[X] := (polyFromList hatR_l4_coeffs).map (algebraMap ℚ ℝ)

/-- Explicit expanded form of `hatR_l4`. -/
theorem hatR_l4_def :
    hatR_l4 =
      C 3.43 - C 15.44 * X + C 27.03 * X ^ 2 - C 23.47 * X ^ 3 + C 10.51 * X ^ 4 -
        C 2.40 * X ^ 5 + C 0.26 * X ^ 6 - C 0.02 * X ^ 7 := by
  simp only [hatR_l4, hatR_l4_coeffs, hatR_l4_int, polyFromList, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_zero, eq_ratCast]; norm_num; ring

/-- Evaluation formula for `hatR_l4` at a real parameter `α`. -/
theorem hatR_l4_eval (α : ℝ) :
    hatR_l4.eval α =
      3.43 - 15.44 * α + 27.03 * α ^ 2 - 23.47 * α ^ 3 + 10.51 * α ^ 4 - 2.40 * α ^ 5 +
        0.26 * α ^ 6 - 0.02 * α ^ 7 := by
  rw [hatR_l4_def]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]

/-- Derivative sign variation count of `hatR_l4` at `0` equals `7`. -/
theorem budanVariations_hatR_l4_zero : budanVariations hatR_l4 0 = 7 := by
  simpa [hatR_l4, hatR_l4_coeffs] using budanVariations_scaled100
    (by simp [hatR_l4_int]) (by simp [hatR_l4_int]) 0 1 one_pos 7 (by decide)

/-- Derivative sign variation count of `hatR_l4` at `1 / 2` equals `7`. -/
theorem budanVariations_hatR_l4_half : budanVariations hatR_l4 (1 / 2) = 7 := by
  simpa [hatR_l4, hatR_l4_coeffs] using budanVariations_scaled100
    (by simp [hatR_l4_int]) (by simp [hatR_l4_int]) 1 2 two_pos 7 (by decide)

/-- Positivity of `hatR_l4` on `[0, 1 / 2]` via the Budan–Fourier certificate. -/
theorem hatR_l4_eval_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 < hatR_l4.eval α :=
  eval_pos_of_mem_Icc_of_budanVariations_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by rw [hatR_l4_eval]; norm_num)
    (budanVariations_hatR_l4_zero.trans budanVariations_hatR_l4_half.symm) α hα

private def l4QPS : List (List (ℚ × ℕ × Bool)) :=
  [ [(-6561 / 400, 0, false), (729 / 200, 1, true)],
    [(16767 / 400, 0, false), (-1863 / 200, 1, true), (-27 / 40, 2, false)],
    [(-729 / 16, 0, false), (2133 / 200, 1, true), (153 / 100, 2, false), (-1 / 100, 3, true)],
    [(2187 / 80, 0, false), (-279 / 40, 1, true), (-57 / 40, 2, false), (1 / 60, 3, true),
      (1 / 300, 4, false)],
    [(-783 / 80, 0, false), (111 / 40, 1, true), (7 / 10, 2, false), (-1 / 50, 3, true),
      (-1 / 180, 4, false), (-1 / 6075, 5, true)],
    [(837 / 400, 0, false), (-133 / 200, 1, true), (-23 / 120, 2, false), (17 / 1350, 3, true),
      (7 / 2700, 4, false), (4 / 18225, 5, true), (-1 / 54675, 6, false)],
    [(-99 / 400, 0, false), (53 / 600, 1, true), (1 / 36, 2, false), (-29 / 8100, 3, true),
      (-1 / 2700, 4, false), (-1 / 18225, 5, true), (1 / 54675, 6, false)],
    [(1 / 80, 0, false), (-1 / 200, 1, true), (-1 / 600, 2, false), (1 / 2700, 3, true)] ]

private lemma l4_forall :
    List.Forall₂ (fun h l ↦ h ≤ qpsLower (3141592 / 10 ^ 6) (3141593 / 10 ^ 6)
      (17320508 / 10 ^ 7) (17320509 / 10 ^ 7) l) hatR_l4_coeffs l4QPS := by
  dsimp [hatR_l4_coeffs, hatR_l4_int, l4QPS]
  repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ?_ ?_
  all_goals simp only [qpsLower, List.foldl_cons, List.foldl_nil, Bool.cond_true, Bool.cond_false]
  all_goals norm_num

private lemma G1_l4_lt_sin_sq {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let θ := Real.pi * α / (3 * (3 - α))
    3 / 4 + Real.sqrt 3 / 2 * θ - 1 / 2 * θ ^ 2 - Real.sqrt 3 / 3 * θ ^ 3 <
      Real.sin (Real.pi / (3 - α)) ^ 2 := by
  intro θ
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos hα.1) (by linarith [hα.2])
  have hsin_eq : Real.sin (Real.pi / (3 - α)) =
      Real.sqrt 3 / 2 * Real.cos θ + 1 / 2 * Real.sin θ := by
    have hang : Real.pi / (3 - α) = Real.pi / 3 + θ := by dsimp [θ]; field_simp [h3α]; ring
    rw [hang, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have hsq_eq : Real.sin (Real.pi / (3 - α)) ^ 2 =
      3 / 4 - 1 / 2 * Real.sin θ ^ 2 + Real.sqrt 3 / 4 * Real.sin (2 * θ) := by
    rw [hsin_eq]
    have h1 := Real.cos_sq' θ; have h2 := Real.sin_two_mul θ
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (3 / 4 : ℝ) * h1 - (Real.sqrt 3 / 4) * h2 +
      (1 / 4 * Real.cos θ ^ 2) * h3
  rw [hsq_eq]
  nlinarith [Real.sin_sq_lt_sq hθ_pos.ne', Real.sin_gt_sub_cube (mul_pos two_pos hθ_pos),
    show (0 : ℝ) < Real.sqrt 3 by positivity]

private lemma evalQPSPoly_l4_eq {α : ℝ} (h3α : 3 - α ≠ 0) :
    let θ := Real.pi * α / (3 * (3 - α))
    let G1 := 3 / 4 + Real.sqrt 3 / 2 * θ - 1 / 2 * θ ^ 2 - Real.sqrt 3 / 3 * θ ^ 3
    100 * α * evalQPSPoly l4QPS α =
      (3 - α) ^ 6 *
        (-4 * (1 - α) * G1 ^ 2 + (3 * α ^ 2 - 14 * α + 15) * G1 - α ^ 2 + 6 * α - 9) := by
  intro θ G1
  have hG1_mul : 27 * (3 - α) ^ 3 * G1 =
      (3 * 27 * (3 - α) ^ 3 / 4 - 3 * (3 - α) * (Real.pi * α) ^ 2 / 2) +
        Real.sqrt 3 * (9 * (3 - α) ^ 2 * (Real.pi * α) / 2 - (Real.pi * α) ^ 3 / 3) := by
    dsimp [G1, θ]; field_simp [h3α]; ring
  set P0 : ℝ := 3 * 27 * (3 - α) ^ 3 / 4 - 3 * (3 - α) * (Real.pi * α) ^ 2 / 2
  set P1 : ℝ := 9 * (3 - α) ^ 2 * (Real.pi * α) / 2 - (Real.pi * α) ^ 3 / 3
  have hG1_sq : (27 * (3 - α) ^ 3) ^ 2 * G1 ^ 2 =
      P0 ^ 2 + 3 * P1 ^ 2 + 2 * Real.sqrt 3 * P0 * P1 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : (27 * (3 - α) ^ 3 * G1) ^ 2 = (P0 + Real.sqrt 3 * P1) ^ 2 := by rw [hG1_mul]
    linear_combination hsq + P1 ^ 2 * hs3
  have hstep :
      (3 - α) ^ 6 * (-4 * (1 - α) * G1 ^ 2 + (3 * α ^ 2 - 14 * α + 15) * G1 - α ^ 2 + 6 * α - 9) =
        (-4 * (1 - α) * ((27 * (3 - α) ^ 3) ^ 2 * G1 ^ 2) +
          (3 * α ^ 2 - 14 * α + 15) * (27 * (3 - α) ^ 3) * (27 * (3 - α) ^ 3 * G1) +
          (-α ^ 2 + 6 * α - 9) * (27 * (3 - α) ^ 3) ^ 2) / 3 ^ 6 := by field_simp [h3α]; ring
  rw [hstep, hG1_sq, hG1_mul]
  simp only [evalQPSPoly, l4QPS, qpsEval, List.foldr_cons, List.foldr_nil, List.foldl_cons,
    List.foldl_nil, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Bool.cond_true, Bool.cond_false,
    mul_one, pow_zero, pow_one, zero_add]; dsimp [P0, P1]; ring

/-- Critical-point bound `μ(t*) > 1` in terms of `a₁` and `b₁` for `α ∈ (0, 1 / 2]`. -/
theorem lemma_5_4_mu_tStar_gt_one {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let tStar : ℝ := Real.pi / (3 - α)
    let a₁ : ℝ := -2 + 8 / (3 - α) * Real.sin tStar ^ 2
    let b₁ : ℝ := 1 - 4 * (1 - α) / (3 - α) * Real.sin tStar ^ 2
    0 < b₁ ∧ a₁ * (1 + b₁) / (4 * b₁) > 1 := by
  intro tStar a₁ b₁
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have ht_pos : 0 < tStar := div_pos Real.pi_pos h3α
  have hb₁_pos : 0 < b₁ := by
    have h := div_pos (curveV_pos hα_Ioo ⟨ht_pos, div_le_self Real.pi_pos.le (by linarith [hα.2])⟩)
      (curveW_pos hα_Ioo ⟨ht_pos, div_le_self Real.pi_pos.le (by linarith [hα.2])⟩)
    rwa [curveV_div_curveW_tStar hα_Ioo] at h
  refine ⟨hb₁_pos, ?_⟩; rw [gt_iff_lt, one_lt_div (mul_pos four_pos hb₁_pos)]
  set z : ℝ := Real.sin tStar ^ 2
  set G1 : ℝ := 3 / 4 + Real.sqrt 3 / 2 * (Real.pi * α / (3 * (3 - α))) -
    1 / 2 * (Real.pi * α / (3 * (3 - α))) ^ 2 - Real.sqrt 3 / 3 * (Real.pi * α / (3 * (3 - α))) ^ 3
  have hz_lt1 : z ≤ 1 := Real.sin_sq_le_one tStar; have hG1_lt : G1 < z := G1_l4_lt_sin_sq hα
  have hR_pos : 0 < evalQPSPoly l4QPS α := (hatR_l4_eval_pos ⟨hα.1.le, hα.2⟩).trans_le
    (by rw [hatR_l4]; exact polyFromList_map_eval_le_evalQPSPoly l4_forall hα.1.le)
  have h_eq := evalQPSPoly_l4_eq h3α.ne'; dsimp only at h_eq
  have h_phi_G1_pos := pos_of_mul_pos_right
    (show 0 < (3 - α) ^ 6 * (-4 * (1 - α) * G1 ^ 2 + (3 * α ^ 2 - 14 * α + 15) * G1 -
        α ^ 2 + 6 * α - 9) by rw [← h_eq]; exact mul_pos (mul_pos (by norm_num) hα.1) hR_pos)
    (by positivity)
  have h_slope_pos : 0 < -4 * (1 - α) * (z + G1) + (3 * α ^ 2 - 14 * α + 15) := by
    have : 0 < 1 - α := by linarith [hα.2]
    nlinarith [hα.1, hα.2, hz_lt1, hG1_lt.trans_le hz_lt1]
  have h_phi_z_pos :
      0 < -4 * (1 - α) * z ^ 2 + (3 * α ^ 2 - 14 * α + 15) * z - α ^ 2 + 6 * α - 9 := by
    linarith [mul_pos (sub_pos.mpr hG1_lt) h_slope_pos, show (-4 * (1 - α) * z ^ 2 +
      (3 * α ^ 2 - 14 * α + 15) * z - α ^ 2 + 6 * α - 9) - (-4 * (1 - α) * G1 ^ 2 +
      (3 * α ^ 2 - 14 * α + 15) * G1 - α ^ 2 + 6 * α - 9) =
      (z - G1) * (-4 * (1 - α) * (z + G1) + (3 * α ^ 2 - 14 * α + 15)) by ring]
  have h_alg : a₁ * (1 + b₁) - 4 * b₁ = 8 / (3 - α) ^ 2 *
      (-4 * (1 - α) * z ^ 2 + (3 * α ^ 2 - 14 * α + 15) * z - α ^ 2 + 6 * α - 9) := by
    dsimp [a₁, b₁, z]; field_simp [h3α.ne']; ring
  linarith [mul_pos (by positivity : 0 < 8 / (3 - α) ^ 2) h_phi_z_pos]

/-- Critical-point bound `μ(t*) > 1` stated directly in terms of `U(α, t*) / W(α, t*)` and
`V(α, t*) / W(α, t*)` for `α ∈ (0, 1 / 2]`. -/
theorem lemma_5_4_curve_mu_tStar_gt_one {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let tStar : ℝ := Real.pi / (3 - α)
    let a₁ := (2 * Real.sin (2 * (1 - α) * tStar) - 2 * (1 - α) * Real.sin (2 * tStar)) /
      ((3 - α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((3 - α) * tStar))
    let b₁ := ((1 + α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((1 + α) * tStar)) /
      ((3 - α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((3 - α) * tStar))
    0 < b₁ ∧ a₁ * (1 + b₁) / (4 * b₁) > 1 := by
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  dsimp only; rw [curveU_div_curveW_tStar hα_Ioo, curveV_div_curveW_tStar hα_Ioo]
  exact lemma_5_4_mu_tStar_gt_one hα

/-! ### 5. Appendix Lemma 5.6 (`hatR_l6`, Budan Positivity, and Large-`T` Bounds) -/

private def hatR_l6_int : List ℤ :=
  [335, -3779, 10854, -13233, 6391, 738, -1788, 316, 211, -76, -7, 5, -1]
private def hatR_l6_coeffs : List ℚ := hatR_l6_int.map fun z : ℤ ↦ (z : ℚ) / 100

/-- The comparison polynomial `\hat{R}` of degree `12` for the `T ≥ 7` (`α ∈ (0, 1 / 8]`)
range. -/
def hatR_l6 : ℝ[X] := (polyFromList hatR_l6_coeffs).map (algebraMap ℚ ℝ)

/-- Explicit expanded form of `hatR_l6`. -/
theorem hatR_l6_def :
    hatR_l6 =
      C 3.35 - C 37.79 * X + C 108.54 * X ^ 2 - C 132.33 * X ^ 3 + C 63.91 * X ^ 4 +
        C 7.38 * X ^ 5 - C 17.88 * X ^ 6 + C 3.16 * X ^ 7 + C 2.11 * X ^ 8 - C 0.76 * X ^ 9 -
        C 0.07 * X ^ 10 + C 0.05 * X ^ 11 - C 0.01 * X ^ 12 := by
  simp only [hatR_l6, hatR_l6_coeffs, hatR_l6_int, polyFromList, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_zero, eq_ratCast]; norm_num; ring

/-- Evaluation formula for `hatR_l6` at a real parameter `α`. -/
theorem hatR_l6_eval (α : ℝ) :
    hatR_l6.eval α =
      3.35 - 37.79 * α + 108.54 * α ^ 2 - 132.33 * α ^ 3 + 63.91 * α ^ 4 + 7.38 * α ^ 5 -
        17.88 * α ^ 6 + 3.16 * α ^ 7 + 2.11 * α ^ 8 - 0.76 * α ^ 9 - 0.07 * α ^ 10 +
        0.05 * α ^ 11 - 0.01 * α ^ 12 := by
  rw [hatR_l6_def]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]

/-- Derivative sign variation count of `hatR_l6` at `0` equals `9`. -/
theorem budanVariations_hatR_l6_zero : budanVariations hatR_l6 0 = 9 := by
  simpa [hatR_l6, hatR_l6_coeffs] using budanVariations_scaled100
    (by simp [hatR_l6_int]) (by simp [hatR_l6_int]) 0 1 one_pos 9 (by decide)

/-- Derivative sign variation count of `hatR_l6` at `1 / 8` equals `9`. -/
theorem budanVariations_hatR_l6_eighth : budanVariations hatR_l6 (1 / 8) = 9 := by
  simpa [hatR_l6, hatR_l6_coeffs] using budanVariations_scaled100
    (by simp [hatR_l6_int]) (by simp [hatR_l6_int]) 1 8 (by norm_num) 9 (by decide)

/-- Positivity of `hatR_l6` on `[0, 1 / 8]` via the Budan–Fourier certificate. -/
theorem hatR_l6_eval_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 8)) : 0 < hatR_l6.eval α :=
  eval_pos_of_mem_Icc_of_budanVariations_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by rw [hatR_l6_eval]; norm_num)
    (budanVariations_hatR_l6_zero.trans budanVariations_hatR_l6_eighth.symm) α hα

private def l6QPS : List (List (ℚ × ℕ × Bool)) :=
  [ [(-81 / 2, 1, false), (24, 1, true)],
    [(243 / 4, 1, false), (-40, 1, true), (49 / 12, 2, false), (-3, 2, true)],
    [(-135 / 4, 1, false), (74 / 3, 1, true), (-115 / 36, 2, false), (7 / 2, 2, true),
      (97 / 48, 3, false), (-16 / 81, 3, true)],
    [(33 / 4, 1, false), (-20 / 3, 1, true), (25 / 36, 2, false), (-4 / 3, 2, true),
      (-809 / 288, 3, false), (16 / 81, 3, true), (-9 / 16, 4, false), (97 / 648, 4, true)],
    [(-3 / 4, 1, false), (2 / 3, 1, true), (-1 / 36, 2, false), (1 / 6, 2, true),
      (421 / 288, 3, false), (-4 / 81, 3, true), (9 / 16, 4, false), (-205 / 1296, 4, true),
      (-403 / 11520, 5, false)],
    [(-11 / 32, 3, false), (-3 / 16, 4, false), (1 / 18, 4, true), (2987 / 69120, 5, false),
      (3 / 160, 6, false), (-403 / 155520, 6, true)],
    [(1 / 32, 3, false), (1 / 48, 4, false), (-1 / 144, 4, true), (-275 / 13824, 5, false),
      (-3 / 160, 6, false), (727 / 311040, 6, true), (1 / 5760, 7, false)],
    [(11 / 2560, 5, false), (1 / 160, 6, false), (-1 / 1440, 6, true), (-1 / 6912, 7, false),
      (-3 / 10240, 8, false), (1 / 77760, 8, true)],
    [(-1 / 2560, 5, false), (-1 / 1440, 6, false), (1 / 11520, 6, true), (1 / 34560, 7, false),
      (3 / 10240, 8, false), (-1 / 155520, 8, true)],
    [(-1 / 10240, 8, false), (3 / 1638400, 10, false)],
    [(1 / 92160, 8, false), (-3 / 1638400, 10, false)],
    [(1 / 1638400, 10, false)], [(-1 / 14745600, 10, false)] ]

private lemma l6_forall :
    List.Forall₂ (fun h l ↦ h ≤ qpsLower (3141592 / 10 ^ 6) (3141593 / 10 ^ 6)
      (17320508 / 10 ^ 7) (17320509 / 10 ^ 7) l) hatR_l6_coeffs l6QPS := by
  dsimp [hatR_l6_coeffs, hatR_l6_int, l6QPS]
  repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ?_ ?_
  all_goals simp only [qpsLower, List.foldl_cons, List.foldl_nil, Bool.cond_true, Bool.cond_false]
  all_goals norm_num

private lemma evalQPSPoly_l6_eq {α : ℝ} (h3α : 3 - α ≠ 0) :
    let θ := Real.pi * α / (3 * (3 - α))
    let G1 := 1 / 4 - Real.sqrt 3 / 2 * θ + 1 / 2 * θ ^ 2 + Real.sqrt 3 / 3 * θ ^ 3
    let G2 := Real.pi * α / 2 - (Real.pi * α) ^ 3 / 48 + (Real.pi * α) ^ 5 / 3840
    α * evalQPSPoly l6QPS α =
      (3 - α) ^ 3 * ((2 - α - G2) ^ 2 - 2 * (2 - α) * (4 - 2 * α - G2) * G1) := by
  intro θ G1 G2
  have hG1_mul : 27 * (3 - α) ^ 3 * G1 =
      (27 * (3 - α) ^ 3 / 4 + 3 * (3 - α) * (Real.pi * α) ^ 2 / 2) +
        Real.sqrt 3 * (-9 * (3 - α) ^ 2 * (Real.pi * α) / 2 + (Real.pi * α) ^ 3 / 3) := by
    dsimp [G1, θ]; field_simp [h3α]; ring
  have h_rhs : (3 - α) ^ 3 * ((2 - α - G2) ^ 2 - 2 * (2 - α) * (4 - 2 * α - G2) * G1) =
      (3 - α) ^ 3 * (2 - α - G2) ^ 2 -
        2 / 27 * (2 - α) * (4 - 2 * α - G2) * (27 * (3 - α) ^ 3 * G1) := by ring
  rw [h_rhs, hG1_mul]
  simp only [evalQPSPoly, l6QPS, qpsEval, List.foldr_cons, List.foldr_nil, List.foldl_cons,
    List.foldl_nil, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Bool.cond_true, Bool.cond_false,
    pow_one, zero_add]; dsimp [G2]; ring

private lemma large_T_ratio_mono {α z₁ z₂ : ℝ} (h2α : 0 < 2 - α)
    (hz₁ : 0 < 2 - α - z₁) (hz : z₂ < z₁) :
    (2 - α - z₁) ^ 2 / (2 * (2 - α) * (4 - 2 * α - z₁)) <
      (2 - α - z₂) ^ 2 / (2 * (2 - α) * (4 - 2 * α - z₂)) := by
  rw [div_lt_div_iff₀ (mul_pos (mul_pos two_pos h2α) (by linarith))
    (mul_pos (mul_pos two_pos h2α) (by linarith))]
  have hid : (2 - α - z₂) ^ 2 * (2 * (2 - α) * (4 - 2 * α - z₁)) -
      (2 - α - z₁) ^ 2 * (2 * (2 - α) * (4 - 2 * α - z₂)) =
      2 * (2 - α) * (z₁ - z₂) *
        ((2 - α - z₁) * (2 - α - z₂) + (2 - α) * ((2 - α - z₁) + (2 - α - z₂))) := by ring
  have : 0 < 2 - α - z₂ := by linarith
  have : 0 < z₁ - z₂ := sub_pos.mpr hz
  linarith [show 0 < 2 * (2 - α) * (z₁ - z₂) *
    ((2 - α - z₁) * (2 - α - z₂) + (2 - α) * ((2 - α - z₁) + (2 - α - z₂))) by positivity]

/-- Large-`T` bound using `Real.sin (Real.pi * α / 2)` for `α ∈ (0, 1 / 8]`:
`(2 - α - sin (π * α / 2)) ^ 2 / (2 * (2 - α) * (4 - 2 * α - sin (π * α / 2))) >
cos (π / (3 - α)) ^ 2`. -/
theorem lemma_5_6_large_T_bound_halfArg {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    (2 - α - Real.sin (Real.pi * α / 2)) ^ 2 /
        (2 * (2 - α) * (4 - 2 * α - Real.sin (Real.pi * α / 2))) >
      Real.cos (Real.pi / (3 - α)) ^ 2 := by
  have hα0 : 0 < α := hα.1; have h2α : 0 < 2 - α := by linarith [hα.2]
  have h3α : 0 < 3 - α := by linarith [hα.2]
  set G2 : ℝ := Real.pi * α / 2 - (Real.pi * α) ^ 3 / 48 + (Real.pi * α) ^ 5 / 3840
  set G1 : ℝ := 1 / 4 - Real.sqrt 3 / 2 * (Real.pi * α / (3 * (3 - α))) +
    1 / 2 * (Real.pi * α / (3 * (3 - α))) ^ 2 + Real.sqrt 3 / 3 * (Real.pi * α / (3 * (3 - α))) ^ 3
  have hG1 : Real.cos (Real.pi / (3 - α)) ^ 2 < G1 :=
    cos_sq_pi_div_three_sub_lt_G1 ⟨hα0, hα.2.trans (by norm_num)⟩
  have hsin_lt_G2 : Real.sin (Real.pi * α / 2) < G2 := by
    convert sin_lt_sub_cube_add_pow_five (by positivity : 0 < Real.pi * α / 2) using 1
    dsimp [G2]; ring
  have hG2_lt : G2 < 1 / 2 := by
    have hpa : Real.pi * α < 1 / 2 := by nlinarith [Real.pi_lt_d2, hα.2]
    have hpa0 : 0 < Real.pi * α := by positivity
    dsimp [G2]; nlinarith [pow_pos hpa0 2, pow_pos hpa0 3, pow_pos hpa0 4]
  have hR_pos : 0 < evalQPSPoly l6QPS α := (hatR_l6_eval_pos ⟨hα0.le, hα.2⟩).trans_le
    (by rw [hatR_l6]; exact polyFromList_map_eval_le_evalQPSPoly l6_forall hα0.le)
  have h_eq := evalQPSPoly_l6_eq h3α.ne'; dsimp only at h_eq
  have h_num_pos : 0 < (2 - α - G2) ^ 2 - 2 * (2 - α) * (4 - 2 * α - G2) * G1 :=
    pos_of_mul_pos_right (by rw [← h_eq]; positivity :
      0 < (3 - α) ^ 3 * ((2 - α - G2) ^ 2 - 2 * (2 - α) * (4 - 2 * α - G2) * G1)) (by positivity)
  have h_den_G2 : 0 < 2 * (2 - α) * (4 - 2 * α - G2) :=
    mul_pos (mul_pos two_pos h2α) (by linarith [hα.2])
  exact hG1.trans (((lt_div_iff₀ h_den_G2).mpr (by linarith)).trans
    (large_T_ratio_mono h2α (by linarith [hα.2]) hsin_lt_G2))

private lemma sq_large_T_of_gt {α z : ℝ} (h2α : 2 - α ≠ 0) (hs : 4 - 2 * α - z ≠ 0)
    (h : (2 - α - z) ^ 2 / (2 * (2 - α) * (4 - 2 * α - z)) > Real.cos (Real.pi / (3 - α)) ^ 2) :
    ((2 * (2 - α - z) ^ 2) / ((2 - α) * (4 - 2 * α - z))) ^ 2 >
      (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 := by
  rw [show (2 * (2 - α - z) ^ 2) / ((2 - α) * (4 - 2 * α - z)) =
    4 * ((2 - α - z) ^ 2 / (2 * (2 - α) * (4 - 2 * α - z))) by field_simp [h2α, hs]; ring]
  exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero

/-- Squared large-`T` bound using `Real.sin (Real.pi * α / 2)` for `α ∈ (0, 1 / 8]`:
`((2 * (2 - α - sin (π * α / 2)) ^ 2) / ((2 - α) * (4 - 2 * α - sin (π * α / 2)))) ^ 2 >
(4 * cos (π / (3 - α)) ^ 2) ^ 2`. -/
theorem lemma_5_6_large_T_bound_halfArg_sq {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    ((2 * (2 - α - Real.sin (Real.pi * α / 2)) ^ 2) /
        ((2 - α) * (4 - 2 * α - Real.sin (Real.pi * α / 2)))) ^ 2 >
      (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 :=
  sq_large_T_of_gt (by linarith [hα.2])
    (by have := Real.sin_le_one (Real.pi * α / 2); linarith [hα.2])
    (lemma_5_6_large_T_bound_halfArg hα)

private lemma sin_pi_alpha_div_two_lt_sin_half {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    Real.sin (Real.pi * α) / 2 < Real.sin (Real.pi * α / 2) := by
  have hpos : 0 < Real.pi * α / 2 := div_pos (mul_pos Real.pi_pos hα.1) two_pos
  have hlt : Real.pi * α / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos, hα.2]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos (hlt.trans (by linarith [Real.pi_pos]))
  have hcos : Real.cos (Real.pi * α / 2) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hpos.le, hlt.le.trans (by linarith [Real.pi_pos])⟩ hpos
  have hs2 := Real.sin_two_mul (Real.pi * α / 2)
  rw [show 2 * (Real.pi * α / 2) = Real.pi * α by ring] at hs2; nlinarith

/-- Large-`T` bound for `α ∈ (0, 1 / 8]`:
`(2 - α - sin (π * α) / 2) ^ 2 / (2 * (2 - α) * (4 - 2 * α - sin (π * α) / 2)) >
cos (π / (3 - α)) ^ 2`. -/
theorem lemma_5_6_large_T_bound {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    (2 - α - Real.sin (Real.pi * α) / 2) ^ 2 /
        (2 * (2 - α) * (4 - 2 * α - Real.sin (Real.pi * α) / 2)) >
      Real.cos (Real.pi / (3 - α)) ^ 2 :=
  (lemma_5_6_large_T_bound_halfArg hα).trans (large_T_ratio_mono (by linarith [hα.2])
    (by have := Real.sin_le_one (Real.pi * α / 2); linarith [hα.2])
    (sin_pi_alpha_div_two_lt_sin_half hα))

/-- Squared large-`T` bound for `α ∈ (0, 1 / 8]`:
`((2 * (2 - α - sin (π * α) / 2) ^ 2) / ((2 - α) * (4 - 2 * α - sin (π * α) / 2))) ^ 2 >
(4 * cos (π / (3 - α)) ^ 2) ^ 2`. -/
theorem lemma_5_6_large_T_bound_sq {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    ((2 * (2 - α - Real.sin (Real.pi * α) / 2) ^ 2) /
        ((2 - α) * (4 - 2 * α - Real.sin (Real.pi * α) / 2))) ^ 2 >
      (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 :=
  sq_large_T_of_gt (by linarith [hα.2])
    (by have := Real.sin_le_one (Real.pi * α); linarith [hα.2]) (lemma_5_6_large_T_bound hα)

/-! ### 6. Section 3.5.3 General Monotonicity and Finite-Case Certificates (`T ∈ {3, 4, 5, 6}`) -/

/-- Substitution identity for `Φ(a, a / (4 * μ₀ - a))` in the special-direction reduction. -/
theorem phiSpecial_at_mu0_div_eq {μ₀ a : ℝ} (hden : 4 * μ₀ - a ≠ 0) :
    (1 - a / (4 * μ₀ - a)) ^ 2 * (1 - a ^ 2 / (4 * (a / (4 * μ₀ - a)))) =
      ((2 * μ₀ - a) / (4 * μ₀ - a)) ^ 2 * (a ^ 2 - 4 * μ₀ * a + 4) := by
  by_cases ha : a = 0
  · subst ha; have hμ : μ₀ ≠ 0 := fun h ↦ hden (by simp [h]); simp; field_simp [hμ]; norm_num
  · field_simp [ha, hden]; ring

/-- Exact derivative of the special-direction comparison function
`a ↦ ((2 * μ₀ - a) / (4 * μ₀ - a)) ^ 2 * (a ^ 2 - 4 * μ₀ * a + 4)` whenever `4 * μ₀ - a ≠ 0`. -/
theorem phiSpecial_section353_hasDerivAt {μ₀ a : ℝ} (hden : 4 * μ₀ - a ≠ 0) :
    HasDerivAt (fun x ↦ ((2 * μ₀ - x) / (4 * μ₀ - x)) ^ 2 * (x ^ 2 - 4 * μ₀ * x + 4))
      (2 * (2 * μ₀ - a) / (4 * μ₀ - a) ^ 3 *
        (-16 * μ₀ ^ 2 * (μ₀ - 7 / 4 * a) - a ^ 2 * (10 * μ₀ - a) - 8 * μ₀)) a := by
  have hid := hasDerivAt_id' a
  have hq : HasDerivAt (fun x : ℝ ↦ (2 * μ₀ - x) / (4 * μ₀ - x))
      ((-2 * μ₀) / (4 * μ₀ - a) ^ 2) a := by
    convert ((hasDerivAt_const a (2 * μ₀)).fun_sub hid).fun_div
      ((hasDerivAt_const a (4 * μ₀)).fun_sub hid) hden using 1; ring
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 4 * μ₀ * x + 4) (2 * a - 4 * μ₀) a := by
    convert ((hid.fun_pow 2).fun_sub (hid.const_mul (4 * μ₀))).fun_add
      (hasDerivAt_const a 4) using 1; norm_num
  have hq2 : HasDerivAt (fun x : ℝ ↦ ((2 * μ₀ - x) / (4 * μ₀ - x)) ^ 2)
      (2 * ((2 * μ₀ - a) / (4 * μ₀ - a)) * ((-2 * μ₀) / (4 * μ₀ - a) ^ 2)) a := by
    convert hq.fun_pow 2 using 1; norm_num
  convert hq2.fun_mul hp using 1
  have hd2 := pow_ne_zero 2 hden; have hd3 := pow_ne_zero 3 hden
  rw [show 2 * ((2 * μ₀ - a) / (4 * μ₀ - a)) * (-2 * μ₀ / (4 * μ₀ - a) ^ 2) =
    (-4 * μ₀ * (2 * μ₀ - a)) / (4 * μ₀ - a) ^ 3 by field_simp [hden, hd2, hd3]; ring]
  field_simp [hden, hd2, hd3]; ring

/-- Strict decrease of `a ↦ ((2 * μ₀ - a) / (4 * μ₀ - a)) ^ 2 * (a ^ 2 - 4 * μ₀ * a + 4)` on
`[0, μ₀ / 2]` whenever `0 < μ₀`. -/
theorem phiSpecial_section353_strictAntiOn {μ₀ : ℝ} (hμ : 0 < μ₀) :
    StrictAntiOn (fun a ↦ ((2 * μ₀ - a) / (4 * μ₀ - a)) ^ 2 * (a ^ 2 - 4 * μ₀ * a + 4))
      (Set.Icc 0 (μ₀ / 2)) := by
  have hcont : ContinuousOn (fun a ↦ ((2 * μ₀ - a) / (4 * μ₀ - a)) ^ 2 *
      (a ^ 2 - 4 * μ₀ * a + 4)) (Set.Icc 0 (μ₀ / 2)) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ha ↦ by linarith [ha.2]).pow 2 |>.mul
      (by fun_prop)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (μ₀ / 2)) hcont fun a ha ↦ ?_
  rw [interior_Icc] at ha; have hden : 4 * μ₀ - a ≠ 0 := by linarith [ha.2]
  rw [(phiSpecial_section353_hasDerivAt hden).deriv]
  have h2μ : 0 < 2 * μ₀ - a := by linarith [ha.2]
  have h4μ : 0 < 4 * μ₀ - a := by linarith [ha.2]
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [sq_nonneg μ₀, sq_nonneg a,
    (by linarith [ha.2] : 0 < μ₀ - 7 / 4 * a), (by linarith [ha.2] : 0 < 10 * μ₀ - a), ha.1.le])

private def sinTayLoQ (x : ℚ) : ℚ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800
private def sinTayHiQ (x : ℚ) : ℚ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880
private def cosTayLoQ (x : ℚ) : ℚ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800
private def cosTayHiQ (x : ℚ) : ℚ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
private def piLo8 : ℚ := 314159265 / 10 ^ 8
private def piHi8 : ℚ := 314159266 / 10 ^ 8

private lemma pi_bounds_d8 : (piLo8 : ℝ) < Real.pi ∧ Real.pi < (piHi8 : ℝ) :=
  ⟨by push_cast [piLo8]; linarith [Real.pi_gt_d20],
   by push_cast [piHi8]; linarith [Real.pi_lt_d20]⟩

private lemma sin_bounds_of_Icc {x : ℝ} {xLo xHi qLo qHi : ℚ}
    (hxLo : 0 < xLo) (hx_ge : (xLo : ℝ) ≤ x) (hx_le : x ≤ xHi) (hxHi_pi : xHi ≤ piLo8 / 2)
    (hqLo : qLo < sinTayLoQ xLo) (hqHi : sinTayHiQ xHi < qHi) :
    (qLo : ℝ) < Real.sin x ∧ Real.sin x < qHi := by
  have hxLo_pos : (0 : ℝ) < xLo := Rat.cast_pos.mpr hxLo
  have hxHi_pi' : (xHi : ℝ) ≤ Real.pi / 2 := by
    have := Rat.cast_le (K := ℝ).mpr hxHi_pi; push_cast at this; linarith [pi_bounds_d8.1]
  have h1 : (qLo : ℝ) < Real.sin (xLo : ℝ) := by
    have hq := Rat.cast_lt (K := ℝ).mpr hqLo; push_cast [sinTayLoQ] at hq
    linarith [sub_pow_eleven_lt_sin hxLo_pos]
  have h4 : Real.sin (xHi : ℝ) < (qHi : ℝ) := by
    have hq := Rat.cast_lt (K := ℝ).mpr hqHi; push_cast [sinTayHiQ] at hq
    linarith [sin_lt_add_pow_nine (hxLo_pos.trans_le (hx_ge.trans hx_le))]
  exact ⟨h1.trans_le (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos],
    hx_ge.trans (hx_le.trans hxHi_pi')⟩ ⟨by linarith [Real.pi_pos, hxLo_pos],
    hx_le.trans hxHi_pi'⟩ hx_ge),
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, hxLo_pos],
      hx_le.trans hxHi_pi'⟩ ⟨by linarith [Real.pi_pos, hxLo_pos], hxHi_pi'⟩ hx_le).trans_lt h4⟩

private lemma cos_bounds_of_Icc {x : ℝ} {xLo xHi qLo qHi : ℚ}
    (hxLo : 0 < xLo) (hx_ge : (xLo : ℝ) ≤ x) (hx_le : x ≤ xHi) (hxHi_pi : xHi ≤ piLo8 / 2)
    (hqLo : qLo < cosTayLoQ xHi) (hqHi : cosTayHiQ xLo < qHi) :
    (qLo : ℝ) < Real.cos x ∧ Real.cos x < qHi := by
  have hxLo_pos : (0 : ℝ) < xLo := Rat.cast_pos.mpr hxLo
  have hxHi_pi' : (xHi : ℝ) ≤ Real.pi := by
    have := Rat.cast_le (K := ℝ).mpr hxHi_pi; push_cast at this; linarith [pi_bounds_d8.1]
  have h1 : (qLo : ℝ) < Real.cos (xHi : ℝ) := by
    have hq := Rat.cast_lt (K := ℝ).mpr hqLo; push_cast [cosTayLoQ] at hq
    linarith [sub_pow_ten_lt_cos (hxLo_pos.trans_le (hx_ge.trans hx_le))]
  have h4 : Real.cos (xLo : ℝ) < (qHi : ℝ) := by
    have hq := Rat.cast_lt (K := ℝ).mpr hqHi; push_cast [cosTayHiQ] at hq
    linarith [cos_lt_add_pow_eight hxLo_pos]
  exact ⟨h1.trans_le (Real.strictAntiOn_cos.antitoneOn
    ⟨hxLo_pos.le.trans hx_ge, hx_le.trans hxHi_pi'⟩
    ⟨(hxLo_pos.trans_le (hx_ge.trans hx_le)).le, hxHi_pi'⟩ hx_le),
    (Real.strictAntiOn_cos.antitoneOn ⟨hxLo_pos.le, hx_ge.trans (hx_le.trans hxHi_pi')⟩
      ⟨hxLo_pos.le.trans hx_ge, hx_le.trans hxHi_pi'⟩ hx_ge).trans_lt h4⟩

private lemma div_Ioo_bounds {u uL uH w wL wH : ℝ}
    (hu1 : uL < u) (hu2 : u < uH) (hw1 : wL < w) (hw2 : w < wH) (huL : 0 < uL) (hwL : 0 < wL) :
    uL / wH < u / w ∧ u / w < uH / wL := by
  have hw_pos : 0 < w := hwL.trans hw1; have hwH_pos : 0 < wH := hw_pos.trans hw2
  exact ⟨(div_lt_div_iff₀ hwH_pos hw_pos).mpr (by nlinarith),
    (div_lt_div_iff₀ hw_pos hwL).mpr (by nlinarith)⟩

private structure Section353Cert where
  (a t0 d0Ub muLoRef muHiRef deltaLb : ℚ)
  (sU1 s2t c1m c1p c3m cts sAp : ℚ × ℚ)

private def Section353Cert.Valid (C : Section353Cert) : Prop :=
  let a := C.a; let t0 := C.t0
  let xU1_l := piLo8 - 2 * (1 - a) * t0; let xU1_h := piHi8 - 2 * (1 - a) * t0
  let x2t_l := piLo8 - 2 * t0; let x2t_h := piHi8 - 2 * t0
  let x1m_l := piLo8 / 2 - (1 - a) * t0; let x1m_h := piHi8 / 2 - (1 - a) * t0
  let x1p_l := (1 + a) * t0 - piHi8 / 2; let x1p_h := (1 + a) * t0 - piLo8 / 2
  let x3m_l := 3 * piLo8 / 2 - (3 - a) * t0; let x3m_h := 3 * piHi8 / 2 - (3 - a) * t0
  let xts_l := piLo8 * (1 - a) / (2 * (3 - a)); let xts_h := piHi8 * (1 - a) / (2 * (3 - a))
  let xAp_l := piLo8 * a / 2; let xAp_h := piHi8 * a / 2
  let W_l := (3 - a) * C.c1m.1 + (1 - a) * C.c3m.1; let W_h := (3 - a) * C.c1m.2 + (1 - a) * C.c3m.2
  let A_l := (2 * C.sU1.1 - 2 * (1 - a) * C.s2t.2) / W_h
  let A_h := (2 * C.sU1.2 - 2 * (1 - a) * C.s2t.1) / W_l
  let B_l := ((1 + a) * C.c1m.1 - (1 - a) * C.c1p.2) / W_h
  let B_h := ((1 + a) * C.c1m.2 - (1 - a) * C.c1p.1) / W_l
  let mu_l := A_l * (1 + B_h) / (4 * B_h); let mu_h := A_h * (1 + B_l) / (4 * B_l)
  let Api2_h := 2 / (2 - a) * C.sAp.2
  (0 < a ∧ a ≤ 1 / 4 ∧ 0 < t0 ∧ t0 < piLo8 / 2) ∧
  (0 < xU1_l ∧ xU1_h ≤ piLo8 / 2 ∧ C.sU1.1 < sinTayLoQ xU1_l ∧ sinTayHiQ xU1_h < C.sU1.2) ∧
  (0 < x2t_l ∧ x2t_h ≤ piLo8 / 2 ∧ C.s2t.1 < sinTayLoQ x2t_l ∧ sinTayHiQ x2t_h < C.s2t.2) ∧
  (0 < x1m_l ∧ x1m_h ≤ piLo8 / 2 ∧ C.c1m.1 < cosTayLoQ x1m_h ∧ cosTayHiQ x1m_l < C.c1m.2) ∧
  (0 < x1p_l ∧ x1p_h ≤ piLo8 / 2 ∧ C.c1p.1 < cosTayLoQ x1p_h ∧ cosTayHiQ x1p_l < C.c1p.2) ∧
  (0 < x3m_l ∧ x3m_h ≤ piLo8 / 2 ∧ C.c3m.1 < cosTayLoQ x3m_h ∧ cosTayHiQ x3m_l < C.c3m.2) ∧
  (0 < xts_l ∧ xts_h ≤ piLo8 / 2 ∧ C.cts.1 < sinTayLoQ xts_l ∧
    sinTayHiQ xts_h < C.cts.2 ∧ 0 < C.cts.1) ∧
  (0 < xAp_l ∧ xAp_h ≤ piLo8 / 2 ∧ C.sAp.1 < sinTayLoQ xAp_l ∧
    sinTayHiQ xAp_h < C.sAp.2 ∧ 0 < C.sAp.1) ∧
  (0 < 2 * C.sU1.1 - 2 * (1 - a) * C.s2t.2 ∧ 0 < (1 + a) * C.c1m.1 - (1 - a) * C.c1p.2 ∧
    0 < W_l ∧ A_h ≤ 2 ∧ 0 < A_l ∧ 0 < B_l) ∧
  (0 < (2 - A_h) ^ 2 / (4 - A_h) - 4 * C.cts.2 ^ 2 ∧
    (2 - A_l) ^ 2 / (4 - A_l) - 4 * C.cts.1 ^ 2 < C.d0Ub ∧
    C.muLoRef ≤ mu_l ∧ mu_h < C.muHiRef) ∧
  (2 * Api2_h ≤ mu_l ∧ 0 < Api2_h ∧ 4 < 7 * mu_l ^ 2 ∧
    C.deltaLb < ((2 * mu_h - Api2_h) / (4 * mu_h - Api2_h)) ^ 2 *
      (Api2_h ^ 2 - 4 * mu_h * Api2_h + 4) - (4 * C.cts.2 ^ 2) ^ 2)

private lemma quad_ratio_decreasing {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) (hx2 : x₂ ≤ 2) :
    (2 - x₂) ^ 2 / (4 - x₂) ≤ (2 - x₁) ^ 2 / (4 - x₁) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : 0 ≤ 2 - x₁ := by linarith
  have h2 : 0 ≤ 2 - x₂ := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (by nlinarith : 0 ≤ (2 - x₁) * (2 - x₂) + 2 * ((2 - x₁) + (2 - x₂))),
    show (2 - x₁) ^ 2 * (4 - x₂) - (2 - x₂) ^ 2 * (4 - x₁) =
      (x₂ - x₁) * ((2 - x₁) * (2 - x₂) + 2 * ((2 - x₁) + (2 - x₂))) by ring]

private lemma phiSpecial_mu_strictAntiOn {a μL μH : ℝ}
    (ha : 0 < a) (hμL : 2 * a ≤ μL) (h7 : 4 < 7 * μL ^ 2) :
    StrictAntiOn (fun μ ↦ ((2 * μ - a) / (4 * μ - a)) ^ 2 * (a ^ 2 - 4 * μ * a + 4))
      (Set.Icc μL μH) := by
  have hcont : ContinuousOn (fun μ ↦ ((2 * μ - a) / (4 * μ - a)) ^ 2 *
      (a ^ 2 - 4 * μ * a + 4)) (Set.Icc μL μH) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun μ hμ ↦ by linarith [hμ.1]).pow 2 |>.mul
      (by fun_prop)
  refine strictAntiOn_of_deriv_neg (convex_Icc μL μH) hcont fun μ hμ ↦ ?_
  rw [interior_Icc] at hμ; have hden : 4 * μ - a ≠ 0 := by linarith [hμ.1]
  have hid := hasDerivAt_id' μ
  have hq : HasDerivAt (fun x : ℝ ↦ (2 * x - a) / (4 * x - a))
      ((2 * a) / (4 * μ - a) ^ 2) μ := by
    convert ((hid.const_mul 2).sub_const a).fun_div ((hid.const_mul 4).sub_const a) hden using 1
    ring
  have hd : HasDerivAt (fun x ↦ ((2 * x - a) / (4 * x - a)) ^ 2 * (a ^ 2 - 4 * x * a + 4))
      (4 * a * (2 * μ - a) / (4 * μ - a) ^ 3 * (4 - 8 * μ ^ 2 + 2 * μ * a)) μ := by
    convert (show HasDerivAt (fun x : ℝ ↦ ((2 * x - a) / (4 * x - a)) ^ 2)
        (2 * ((2 * μ - a) / (4 * μ - a)) * ((2 * a) / (4 * μ - a) ^ 2)) μ by
      convert hq.fun_pow 2 using 1; norm_num).fun_mul
      (show HasDerivAt (fun x : ℝ ↦ a ^ 2 - 4 * x * a + 4) (-(4 * a)) μ by
        convert ((hasDerivAt_const μ (a ^ 2)).fun_sub ((hid.const_mul 4).mul_const a)).fun_add
          (hasDerivAt_const μ 4) using 1; norm_num) using 1
    have hd2 := pow_ne_zero 2 hden; have hd3 := pow_ne_zero 3 hden; field_simp [hden, hd2, hd3]
    ring
  rw [hd.deriv]
  have hsq : μL ^ 2 < μ ^ 2 := pow_lt_pow_left₀ hμ.1 (by linarith : 0 ≤ μL) two_ne_zero
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos (mul_pos four_pos ha) (by linarith [hμ.1]))
    (pow_pos (by linarith [hμ.1]) 3)) (by nlinarith [hμ.1])

/-- Explicit split-point numerical certificate bounds at `(α, t₀)` for finite-`T` cases. -/
@[expose] def section353SplitBounds (α t₀ d0Ub muLoRef muHiRef deltaLb : ℝ) : Prop :=
  let A0 := (2 * Real.sin (2 * (1 - α) * t₀) - 2 * (1 - α) * Real.sin (2 * t₀)) /
    ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
  let B0 := ((1 + α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((1 + α) * t₀)) /
    ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
  let μ₀ := A0 * (1 + B0) / (4 * B0); let Api2 := 2 / (2 - α) * Real.sin (Real.pi * α / 2)
  let rhs := 4 * Real.cos (Real.pi / (3 - α)) ^ 2; let δ₀ := (2 - A0) ^ 2 / (4 - A0) - rhs
  let Δ := ((2 * μ₀ - Api2) / (4 * μ₀ - Api2)) ^ 2 * (Api2 ^ 2 - 4 * μ₀ * Api2 + 4) - rhs ^ 2
  0 < δ₀ ∧ δ₀ < d0Ub ∧ muLoRef ≤ μ₀ ∧ μ₀ < muHiRef ∧ deltaLb < Δ

/-- Definitional unfolding of `section353SplitBounds`. -/
theorem section353SplitBounds_def (α t₀ d0Ub muLoRef muHiRef deltaLb : ℝ) :
    section353SplitBounds α t₀ d0Ub muLoRef muHiRef deltaLb ↔
      let A0 := (2 * Real.sin (2 * (1 - α) * t₀) - 2 * (1 - α) * Real.sin (2 * t₀)) /
        ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
      let B0 := ((1 + α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((1 + α) * t₀)) /
        ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
      let μ₀ := A0 * (1 + B0) / (4 * B0); let Api2 := 2 / (2 - α) * Real.sin (Real.pi * α / 2)
      let rhs := 4 * Real.cos (Real.pi / (3 - α)) ^ 2; let δ₀ := (2 - A0) ^ 2 / (4 - A0) - rhs
      let Δ := ((2 * μ₀ - Api2) / (4 * μ₀ - Api2)) ^ 2 * (Api2 ^ 2 - 4 * μ₀ * Api2 + 4) - rhs ^ 2
      0 < δ₀ ∧ δ₀ < d0Ub ∧ muLoRef ≤ μ₀ ∧ μ₀ < muHiRef ∧ deltaLb < Δ :=
  Iff.rfl

private lemma section353_cert_sound (C : Section353Cert) (hok : C.Valid) :
    let α : ℝ := C.a; let t₀ : ℝ := C.t0
    let A0 := (2 * Real.sin (2 * (1 - α) * t₀) - 2 * (1 - α) * Real.sin (2 * t₀)) /
      ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
    let B0 := ((1 + α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((1 + α) * t₀)) /
      ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
    let μ₀ := A0 * (1 + B0) / (4 * B0); let Api2 := 2 / (2 - α) * Real.sin (Real.pi * α / 2)
    α ∈ Set.Ioo (0 : ℝ) 1 ∧ t₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      section353SplitBounds α t₀ C.d0Ub C.muLoRef C.muHiRef C.deltaLb ∧
      2 * Api2 ≤ μ₀ ∧ 0 < A0 ∧ A0 ≤ 2 ∧ 0 < B0 := by
  rcases hok with ⟨h_base, hU1, h2t, h1m, h1p, h3m, hts, hAp, hUVW, hd_mu, hDelta⟩
  set α : ℝ := (C.a : ℝ); set t₀ : ℝ := (C.t0 : ℝ); have hpi := pi_bounds_d8
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨Rat.cast_pos.mpr h_base.1,
    by have := Rat.cast_le (K := ℝ).mpr h_base.2.1; push_cast at this; linarith⟩
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨Rat.cast_pos.mpr h_base.2.2.1,
    by have := Rat.cast_lt (K := ℝ).mpr h_base.2.2.2; push_cast at this; linarith [hpi.1]⟩
  have h_sU1 : (C.sU1.1 : ℝ) < Real.sin (2 * (1 - α) * t₀) ∧
      Real.sin (2 * (1 - α) * t₀) < (C.sU1.2 : ℝ) := by
    rw [← Real.sin_pi_sub (2 * (1 - α) * t₀)]
    exact sin_bounds_of_Icc hU1.1 (by push_cast; linarith [hpi.1])
      (by push_cast; linarith [hpi.2]) hU1.2.1 hU1.2.2.1 hU1.2.2.2
  have h_s2t : (C.s2t.1 : ℝ) < Real.sin (2 * t₀) ∧ Real.sin (2 * t₀) < (C.s2t.2 : ℝ) := by
    rw [← Real.sin_pi_sub (2 * t₀)]
    exact sin_bounds_of_Icc h2t.1 (by push_cast; linarith [hpi.1])
      (by push_cast; linarith [hpi.2]) h2t.2.1 h2t.2.2.1 h2t.2.2.2
  have h_c1m : (C.c1m.1 : ℝ) < Real.sin ((1 - α) * t₀) ∧
      Real.sin ((1 - α) * t₀) < (C.c1m.2 : ℝ) := by
    rw [show Real.sin ((1 - α) * t₀) = Real.cos (Real.pi / 2 - (1 - α) * t₀) by
      rw [← Real.sin_pi_div_two_sub]; ring_nf]
    exact cos_bounds_of_Icc h1m.1 (by push_cast; linarith [hpi.1])
      (by push_cast; linarith [hpi.2]) h1m.2.1 h1m.2.2.1 h1m.2.2.2
  have h_c1p : (C.c1p.1 : ℝ) < Real.sin ((1 + α) * t₀) ∧
      Real.sin ((1 + α) * t₀) < (C.c1p.2 : ℝ) := by
    rw [show Real.sin ((1 + α) * t₀) = Real.cos ((1 + α) * t₀ - Real.pi / 2) by
      rw [show (1 + α) * t₀ = ((1 + α) * t₀ - Real.pi / 2) + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]; ring_nf]
    exact cos_bounds_of_Icc h1p.1 (by push_cast; linarith [hpi.2])
      (by push_cast; linarith [hpi.1]) h1p.2.1 h1p.2.2.1 h1p.2.2.2
  have h_c3m : (C.c3m.1 : ℝ) < -Real.sin ((3 - α) * t₀) ∧
      -Real.sin ((3 - α) * t₀) < (C.c3m.2 : ℝ) := by
    rw [show -Real.sin ((3 - α) * t₀) = Real.cos (3 * Real.pi / 2 - (3 - α) * t₀) by
      rw [show (3 - α) * t₀ = (Real.pi / 2 - (3 * Real.pi / 2 - (3 - α) * t₀)) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two_sub, neg_neg]; ring_nf]
    exact cos_bounds_of_Icc h3m.1 (by push_cast; linarith [hpi.1])
      (by push_cast; linarith [hpi.2]) h3m.2.1 h3m.2.2.1 h3m.2.2.2
  have h_cts : (C.cts.1 : ℝ) < Real.cos (Real.pi / (3 - α)) ∧
      Real.cos (Real.pi / (3 - α)) < (C.cts.2 : ℝ) := by
    have h3α : 0 < 3 - α := by linarith [hα_Ioo.2]
    rw [show Real.cos (Real.pi / (3 - α)) = Real.sin (Real.pi * (1 - α) / (2 * (3 - α))) by
      rw [← Real.sin_pi_div_two_sub]; congr 1; field_simp [h3α.ne']; ring]
    have h23α : 0 ≤ 2 * (3 - α) := by positivity
    have h1α0 : 0 ≤ 1 - α := by linarith [hα_Ioo.2]
    have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi.1.le h1α0) h23α
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi.2.le h1α0) h23α
    exact sin_bounds_of_Icc hts.1 (by push_cast; exact hl) (by push_cast; exact hh)
      hts.2.1 hts.2.2.1 hts.2.2.2.1
  have h_sAp :=
    have hl := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi.1.le hα_Ioo.1.le) two_pos.le
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi.2.le hα_Ioo.1.le) two_pos.le
    sin_bounds_of_Icc hAp.1 (by push_cast; exact hl) (by push_cast; exact hh)
      hAp.2.1 hAp.2.2.1 hAp.2.2.2.1
  set U0 := 2 * Real.sin (2 * (1 - α) * t₀) - 2 * (1 - α) * Real.sin (2 * t₀)
  set V0 := (1 + α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((1 + α) * t₀)
  set W0 := (3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀)
  set W_lQ := (3 - C.a) * C.c1m.1 + (1 - C.a) * C.c3m.1
  set W_hQ := (3 - C.a) * C.c1m.2 + (1 - C.a) * C.c3m.2
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_Ioo.2
  have hU_bd : ((2 * C.sU1.1 - 2 * (1 - C.a) * C.s2t.2 : ℚ) : ℝ) < U0 ∧
      U0 < ((2 * C.sU1.2 - 2 * (1 - C.a) * C.s2t.1 : ℚ) : ℝ) := by
    push_cast
    exact ⟨by linarith only [h_sU1.1, mul_lt_mul_of_pos_left h_s2t.2 (mul_pos two_pos h1mα)],
      by linarith only [h_sU1.2, mul_lt_mul_of_pos_left h_s2t.1 (mul_pos two_pos h1mα)]⟩
  have hV_bd : (((1 + C.a) * C.c1m.1 - (1 - C.a) * C.c1p.2 : ℚ) : ℝ) < V0 ∧
      V0 < (((1 + C.a) * C.c1m.2 - (1 - C.a) * C.c1p.1 : ℚ) : ℝ) := by
    push_cast
    exact ⟨by linarith only [mul_lt_mul_of_pos_left h_c1m.1 (by linarith only [hα_Ioo.1] :
        0 < 1 + α), mul_lt_mul_of_pos_left h_c1p.2 h1mα],
      by linarith only [mul_lt_mul_of_pos_left h_c1m.2 (by linarith only [hα_Ioo.1] :
        0 < 1 + α), mul_lt_mul_of_pos_left h_c1p.1 h1mα]⟩
  have hW_bd : (W_lQ : ℝ) < W0 ∧ W0 < (W_hQ : ℝ) := by
    have hW0 : W0 = (3 - α) * Real.sin ((1 - α) * t₀) + (1 - α) * (-Real.sin ((3 - α) * t₀)) := by
      dsimp [W0]; ring
    push_cast [W_lQ, W_hQ]
    exact ⟨by linarith only [mul_lt_mul_of_pos_left h_c1m.1 (by linarith only [hα_Ioo.2] :
        0 < 3 - α), mul_lt_mul_of_pos_left h_c3m.1 h1mα, hW0],
      by linarith only [mul_lt_mul_of_pos_left h_c1m.2 (by linarith only [hα_Ioo.2] :
        0 < 3 - α), mul_lt_mul_of_pos_left h_c3m.2 h1mα, hW0]⟩
  set A0 := U0 / W0; set B0 := V0 / W0
  set A_lQ := (2 * C.sU1.1 - 2 * (1 - C.a) * C.s2t.2) / W_hQ
  set A_hQ := (2 * C.sU1.2 - 2 * (1 - C.a) * C.s2t.1) / W_lQ
  set B_lQ := ((1 + C.a) * C.c1m.1 - (1 - C.a) * C.c1p.2) / W_hQ
  set B_hQ := ((1 + C.a) * C.c1m.2 - (1 - C.a) * C.c1p.1) / W_lQ
  have hA_bd : (A_lQ : ℝ) < A0 ∧ A0 < (A_hQ : ℝ) := by
    have hu1 := hU_bd.1; have hu2 := hU_bd.2; have hpos := Rat.cast_pos (K := ℝ).mpr hUVW.1
    push_cast at hu1 hu2 hpos; push_cast [A_lQ, A_hQ, A0]
    exact div_Ioo_bounds hu1 hu2 hW_bd.1 hW_bd.2 hpos (Rat.cast_pos.mpr hUVW.2.2.1)
  have hB_bd : (B_lQ : ℝ) < B0 ∧ B0 < (B_hQ : ℝ) := by
    have hv1 := hV_bd.1; have hv2 := hV_bd.2; have hpos := Rat.cast_pos (K := ℝ).mpr hUVW.2.1
    push_cast at hv1 hv2 hpos; push_cast [B_lQ, B_hQ, B0]
    exact div_Ioo_bounds hv1 hv2 hW_bd.1 hW_bd.2 hpos (Rat.cast_pos.mpr hUVW.2.2.1)
  have hA0_pos : 0 < A0 := (Rat.cast_pos (K := ℝ).mpr hUVW.2.2.2.2.1).trans hA_bd.1
  have hB0_pos : 0 < B0 := (Rat.cast_pos (K := ℝ).mpr hUVW.2.2.2.2.2).trans hB_bd.1
  have hAh_le2 : (A_hQ : ℝ) ≤ 2 := Rat.cast_le.mpr hUVW.2.2.2.1
  have hA0_le2 : A0 ≤ 2 := hA_bd.2.le.trans hAh_le2
  have hrhs_bd : ((4 * C.cts.1 ^ 2 : ℚ) : ℝ) < 4 * Real.cos (Real.pi / (3 - α)) ^ 2 ∧
      4 * Real.cos (Real.pi / (3 - α)) ^ 2 < ((4 * C.cts.2 ^ 2 : ℚ) : ℝ) := by
    have hc1 := (Rat.cast_pos (K := ℝ).mpr hts.2.2.2.2).le
    push_cast; exact ⟨by linarith only [pow_lt_pow_left₀ h_cts.1 hc1 two_ne_zero],
      by linarith only [pow_lt_pow_left₀ h_cts.2 (hc1.trans h_cts.1.le) two_ne_zero]⟩
  have hd0_pos : 0 < (2 - A0) ^ 2 / (4 - A0) - 4 * Real.cos (Real.pi / (3 - α)) ^ 2 := by
    have h1 := Rat.cast_pos (K := ℝ).mpr hd_mu.1; push_cast at h1; have hr := hrhs_bd.2
    push_cast at hr; linarith only [h1, quad_ratio_decreasing hA_bd.2.le hAh_le2, hr]
  have hd0_ub : (2 - A0) ^ 2 / (4 - A0) - 4 * Real.cos (Real.pi / (3 - α)) ^ 2 < (C.d0Ub : ℝ) := by
    have h1 := Rat.cast_lt (K := ℝ).mpr hd_mu.2.1; push_cast at h1; have hr := hrhs_bd.1
    push_cast at hr; linarith only [h1, quad_ratio_decreasing hA_bd.1.le hA0_le2, hr]
  set μ₀ := A0 * (1 + B0) / (4 * B0)
  set mu_lQ := A_lQ * (1 + B_hQ) / (4 * B_hQ); set mu_hQ := A_hQ * (1 + B_lQ) / (4 * B_lQ)
  have hmu_bd : (mu_lQ : ℝ) < μ₀ ∧ μ₀ < (mu_hQ : ℝ) := by
    have hBl_pos : (0 : ℝ) < B_lQ := Rat.cast_pos.mpr hUVW.2.2.2.2.2
    have hBh_pos : (0 : ℝ) < B_hQ := hBl_pos.trans (hB_bd.1.trans hB_bd.2)
    have h1 : (1 + (B_hQ : ℝ)) / (4 * B_hQ) < (1 + B0) / (4 * B0) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_lt_mul_of_pos_left hB_bd.2 four_pos,
        (by ring : (1 + (B_hQ : ℝ)) * (4 * B0) - (1 + B0) * (4 * B_hQ) = 4 * (B0 - B_hQ))]
    have h2 : (1 + B0) / (4 * B0) < (1 + (B_lQ : ℝ)) / (4 * B_lQ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_lt_mul_of_pos_left hB_bd.1 four_pos,
        (by ring : (1 + B0) * (4 * (B_lQ : ℝ)) - (1 + B_lQ) * (4 * B0) = 4 * (B_lQ - B0))]
    have hq1 : (mu_lQ : ℝ) = (A_lQ : ℝ) * ((1 + B_hQ) / (4 * B_hQ)) := by
      dsimp [mu_lQ]; push_cast; ring
    have hq2 : (mu_hQ : ℝ) = (A_hQ : ℝ) * ((1 + B_lQ) / (4 * B_lQ)) := by
      dsimp [mu_hQ]; push_cast; ring
    have hμ0 : μ₀ = A0 * ((1 + B0) / (4 * B0)) := by dsimp [μ₀]; ring
    exact ⟨hq1 ▸ hμ0 ▸ mul_lt_mul hA_bd.1 h1.le (by positivity) hA0_pos.le,
      hq2 ▸ hμ0 ▸ mul_lt_mul hA_bd.2 h2.le (by positivity) (hA0_pos.trans hA_bd.2).le⟩
  set Api2 := 2 / (2 - α) * Real.sin (Real.pi * α / 2); set Api2_hQ := 2 / (2 - C.a) * C.sAp.2
  have h2mα : 0 < 2 - α := by linarith only [hα_Ioo.2]
  have hApi2_pos : 0 < Api2 := mul_pos (div_pos two_pos h2mα)
    ((Rat.cast_pos.mpr hAp.2.2.2.2).trans h_sAp.1)
  have hApi2_lt : Api2 < (Api2_hQ : ℝ) := by
    dsimp [Api2, Api2_hQ]; push_cast; exact mul_lt_mul_of_pos_left h_sAp.2 (div_pos two_pos h2mα)
  have hApi2_h_le_half : (Api2_hQ : ℝ) ≤ μ₀ / 2 := by
    have hle : ((2 * Api2_hQ : ℚ) : ℝ) ≤ mu_lQ := Rat.cast_le.mpr hDelta.1
    push_cast at hle; linarith only [hle, hmu_bd.1]
  have h_anti := (phiSpecial_section353_strictAntiOn (by linarith only [hApi2_pos, hApi2_lt,
    hApi2_h_le_half] : 0 < μ₀)).antitoneOn ⟨hApi2_pos.le, by linarith only [hApi2_lt,
    hApi2_h_le_half]⟩ ⟨Rat.cast_nonneg.mpr hDelta.2.1.le, hApi2_h_le_half⟩ hApi2_lt.le
  have h2a_le : 2 * (Api2_hQ : ℝ) ≤ mu_lQ := by
    have hle := Rat.cast_le (K := ℝ).mpr hDelta.1; push_cast at hle; exact hle
  have h7mu : (4 : ℝ) < 7 * (mu_lQ : ℝ) ^ 2 := by
    have h47 := Rat.cast_lt (K := ℝ).mpr hDelta.2.2.1; push_cast at h47; exact h47
  have h_mu_anti := (phiSpecial_mu_strictAntiOn (Rat.cast_pos.mpr hDelta.2.1) h2a_le
    h7mu).antitoneOn ⟨hmu_bd.1.le, hmu_bd.2.le⟩ ⟨(hmu_bd.1.trans hmu_bd.2).le, le_rfl⟩ hmu_bd.2.le
  have hDelta_lb : (C.deltaLb : ℝ) < ((2 * μ₀ - Api2) / (4 * μ₀ - Api2)) ^ 2 *
      (Api2 ^ 2 - 4 * μ₀ * Api2 + 4) - (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 := by
    have hrat : ((C.deltaLb : ℚ) : ℝ) < (((2 * mu_hQ - Api2_hQ) / (4 * mu_hQ - Api2_hQ)) ^ 2 *
      (Api2_hQ ^ 2 - 4 * mu_hQ * Api2_hQ + 4) - (4 * C.cts.2 ^ 2) ^ 2 : ℚ) :=
      Rat.cast_lt.mpr hDelta.2.2.2
    push_cast at hrat; have hr := hrhs_bd.2; push_cast at hr
    linarith only [hrat, h_mu_anti.trans h_anti, pow_lt_pow_left₀ hr (by positivity) two_ne_zero]
  exact ⟨hα_Ioo, ht₀_Ioo, ⟨hd0_pos, hd0_ub, (Rat.cast_le.mpr hd_mu.2.2.1).trans hmu_bd.1.le,
    hmu_bd.2.trans (Rat.cast_lt.mpr hd_mu.2.2.2), hDelta_lb⟩,
    by linarith only [hApi2_lt, hApi2_h_le_half], hA0_pos, hA0_le2, hB0_pos⟩

private def certQuarter : Section353Cert := ⟨1 / 4, 146 / 100, 23 / 10 ^ 6, 950 / 1000,
  951 / 1000, 19 / 10000, (81434089 / 100000000, 814340911 / 1000000000),
  (27472951 / 125000000, 219783619 / 1000000000), (888928247 / 1000000000, 3555713 / 4000000),
  (483931929 / 500000000, 48393193 / 50000000), (766521637 / 1000000000, 153304331 / 200000000),
  (103853753 / 250000000, 207707507 / 500000000), (382683431 / 1000000000, 191341717 / 500000000)⟩
private def certFifth : Section353Cert := ⟨1 / 5, 149 / 100, 54 / 10 ^ 6, 921 / 1000,
  922 / 1000, 70 / 10000, (171793629 / 250000000, 343587263 / 500000000),
  (160890311 / 1000000000, 80445161 / 500000000), (232277607 / 250000000, 929110431 / 1000000000),
  (488251937 / 500000000, 244125969 / 250000000), (428754311 / 500000000, 107188579 / 125000000),
  (216941869 / 500000000, 21694187 / 50000000), (154508497 / 500000000, 61803399 / 200000000)⟩
private def certSixth : Section353Cert := ⟨1 / 6, 152 / 100, 19 / 10 ^ 6, 890 / 1000,
  891 / 1000, 10 / 1000, (114287969 / 200000000, 285719927 / 500000000),
  (50708991 / 500000000, 101417993 / 1000000000), (954107947 / 1000000000, 954107949 / 1000000000),
  (489779699 / 500000000, 4897797 / 5000000), (229704387 / 250000000, 183763511 / 200000000),
  (89147671 / 200000000, 445738357 / 1000000000), (64704761 / 250000000, 129409523 / 500000000)⟩
private def certSeventh : Section353Cert := ⟨1 / 7, 155 / 100, 22 / 10 ^ 7, 857 / 1000,
  858 / 1000, 12 / 1000, (232860767 / 500000000, 58215193 / 125000000),
  (20790329 / 500000000, 41580669 / 1000000000), (485403353 / 500000000, 242701677 / 250000000),
  (979940773 / 1000000000, 39197631 / 40000000), (959993433 / 1000000000, 479996719 / 500000000),
  (453990499 / 1000000000, 453990501 / 1000000000), (222520933 / 1000000000, 44504187 / 200000000)⟩
private lemma section353_certs_ok :
    certQuarter.Valid ∧ certFifth.Valid ∧ certSixth.Valid ∧ certSeventh.Valid := by
  dsimp [Section353Cert.Valid, certQuarter, certFifth, certSixth, certSeventh, piLo8, piHi8,
    sinTayLoQ, sinTayHiQ, cosTayLoQ, cosTayHiQ]; norm_num
private lemma cert_sound_proj (C : Section353Cert) (hok : C.Valid) :
    section353SplitBounds C.a C.t0 C.d0Ub C.muLoRef C.muHiRef C.deltaLb :=
  (section353_cert_sound C hok).2.2.1

/-- Numerical split-point certificate for `T = 3` (`α = 1 / 4`) at `t₀ = 1.46`. -/
theorem section_3_5_3_cert_alpha_quarter :
    section353SplitBounds (1 / 4) (146 / 100) (23 / 10 ^ 6) (950 / 1000) (951 / 1000)
      (19 / 10000) := by
  simpa [certQuarter] using cert_sound_proj certQuarter section353_certs_ok.1

/-- Numerical split-point certificate for `T = 4` (`α = 1 / 5`) at `t₀ = 1.49`. -/
theorem section_3_5_3_cert_alpha_fifth :
    section353SplitBounds (1 / 5) (149 / 100) (54 / 10 ^ 6) (921 / 1000) (922 / 1000)
      (70 / 10000) := by
  simpa [certFifth] using cert_sound_proj certFifth section353_certs_ok.2.1

/-- Numerical split-point certificate for `T = 5` (`α = 1 / 6`) at `t₀ = 1.52`. -/
theorem section_3_5_3_cert_alpha_sixth :
    section353SplitBounds (1 / 6) (152 / 100) (19 / 10 ^ 6) (890 / 1000) (891 / 1000)
      (10 / 1000) := by
  simpa [certSixth] using cert_sound_proj certSixth section353_certs_ok.2.2.1

/-- Numerical split-point certificate for `T = 6` (`α = 1 / 7`) at `t₀ = 1.55`. -/
theorem section_3_5_3_cert_alpha_seventh :
    section353SplitBounds (1 / 7) (155 / 100) (22 / 10 ^ 7) (857 / 1000) (858 / 1000)
      (12 / 1000) := by
  simpa [certSeventh] using cert_sound_proj certSeventh section353_certs_ok.2.2.2

private lemma section353_case_of_cert (C : Section353Cert) (hok : C.Valid)
    (hdelta : (0 : ℝ) ≤ C.deltaLb) (hα_half : (C.a : ℝ) ≤ 1 / 2)
    {α t : ℝ} (hα_eq : α = (C.a : ℝ)) (ht : t ∈ Set.Ioc (Real.pi / (3 - α)) (Real.pi / 2))
    (hmu :
      let a := (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      let b := ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      a * (1 + b) / (4 * b) ≤ 1) :
    let a := (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
    let b := ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
    (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)) > (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 := by
  subst hα_eq
  obtain ⟨hα_Ioo, ht₀_Ioo, ⟨hδ₀_pos, -, -, -, hΔ_gt⟩, h2Api2_le, -, hA0_le2, -⟩ :=
    section353_cert_sound C hok
  set α : ℝ := (C.a : ℝ); set t₀ : ℝ := (C.t0 : ℝ)
  have ht_pos : 0 < t := (div_pos Real.pi_pos (by linarith [hα_Ioo.2])).trans ht.1
  have ht_pi : t ≤ Real.pi := ht.2.trans (by linarith [Real.pi_pos])
  set a := (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
    ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
  set b := ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
    ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
  set A0 := (2 * Real.sin (2 * (1 - α) * t₀) - 2 * (1 - α) * Real.sin (2 * t₀)) /
    ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
  set B0 := ((1 + α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((1 + α) * t₀)) /
    ((3 - α) * Real.sin ((1 - α) * t₀) - (1 - α) * Real.sin ((3 - α) * t₀))
  have ha_pos := div_pos (curveU_pos hα_Ioo ⟨ht_pos, ht.2⟩) (curveW_pos hα_Ioo ⟨ht_pos, ht_pi⟩)
  have hb_pos := div_pos (curveV_pos hα_Ioo ⟨ht_pos, ht_pi⟩) (curveW_pos hα_Ioo ⟨ht_pos, ht_pi⟩)
  have h2sqrt_le : 2 * Real.sqrt 2 * b ≤ a := by
    simpa [ht_pos.ne'] using
      two_sqrt_two_mul_curveBCont_le_curveACont ⟨hα_Ioo.1, hα_half⟩ ⟨ht_pos.le, ht.2⟩
  have ha_le_Api2 : a ≤ 2 / (2 - α) * Real.sin (Real.pi * α / 2) := by
    rw [← curveU_div_curveW_pi_div_two hα_Ioo]
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact le_rfl
    · simpa [ht_pos.ne', (div_pos Real.pi_pos two_pos).ne'] using
        ((strictMonoOn_curveACont hα_Ioo) ⟨ht_pos.le, ht.2⟩ ⟨by positivity, le_rfl⟩ ht_lt).le
  have ha_le_2sqrt : a ≤ 2 * Real.sqrt 2 := by
    have hle1 : 2 / (2 - α) * Real.sin (Real.pi * α / 2) ≤ 2 / (2 - α) := by
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one _)
        (div_nonneg zero_le_two (by linarith [hα_Ioo.2]))
    have hle2 : 2 / (2 - α) ≤ 2 / (3 / 2) := div_le_div_of_nonneg_left zero_le_two
      (by norm_num) (by linarith : (3 / 2 : ℝ) ≤ 2 - α)
    nlinarith [ha_le_Api2, show (1 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
  have hΦ_mono := phiSpecial_strictMonoOn_b ha_le_2sqrt
  have hb_mem : b ∈ Set.Ioc 0 (a / (2 * Real.sqrt 2)) :=
    ⟨hb_pos, (le_div_iff₀' (by positivity)).mpr h2sqrt_le⟩
  rcases le_or_gt t t₀ with htt₀ | htt₀
  · have ha_le_A0 : a ≤ A0 := by
      rcases eq_or_lt_of_le htt₀ with rfl | hlt
      · exact le_rfl
      · simpa [ht_pos.ne', ht₀_Ioo.1.ne'] using ((strictMonoOn_curveACont hα_Ioo)
          ⟨ht_pos.le, ht.2⟩ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ hlt).le
    have h4ma : 0 < 4 - a := by linarith [ha_le_A0, hA0_le2]
    have hb_ge : a / (4 - a) ≤ b :=
      (div_le_iff₀ h4ma).mpr (by have := (div_le_one (by positivity)).mp hmu; linarith)
    have hΦ_ge := hΦ_mono.monotoneOn ⟨div_pos ha_pos h4ma, hb_ge.trans hb_mem.2⟩ hb_mem hb_ge
    have hΦ_eq : (1 - a / (4 - a)) ^ 2 * (1 - a ^ 2 / (4 * (a / (4 - a)))) =
        ((2 - a) ^ 2 / (4 - a)) ^ 2 := by field_simp [ha_pos.ne', h4ma.ne']; ring
    have hsq_lt := pow_lt_pow_left₀ (by linarith [hδ₀_pos, quad_ratio_decreasing ha_le_A0 hA0_le2] :
      4 * Real.cos (Real.pi / (3 - α)) ^ 2 < (2 - a) ^ 2 / (4 - a)) (by positivity) two_ne_zero
    exact hsq_lt.trans_le (hΦ_eq ▸ hΦ_ge)
  · set μ₀ := A0 * (1 + B0) / (4 * B0)
    have hmu_lt := by
      simpa [ht_pos.ne', ht₀_Ioo.1.ne'] using (curveMu_strictAntiOn hα_Ioo)
        ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ ⟨ht_pos.le, ht.2⟩ htt₀
    have hmul : a * (1 + b) < 4 * μ₀ * b := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * b)).mp hmu_lt]
    have h4ma : 0 < 4 * μ₀ - a := by nlinarith
    have hb_gt : a / (4 * μ₀ - a) < b := (div_lt_iff₀ h4ma).mpr (by linarith)
    have hΦ_gt := hΦ_mono ⟨div_pos ha_pos h4ma, hb_gt.le.trans hb_mem.2⟩ hb_mem hb_gt
    dsimp only at hΦ_gt; rw [phiSpecial_at_mu0_div_eq h4ma.ne'] at hΦ_gt
    have hμ₀_pos : 0 < μ₀ := by linarith [h2Api2_le, mul_pos (div_pos two_pos
      (by linarith [hα_Ioo.2] : 0 < 2 - α)) (Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos hα_Ioo.1) two_pos) (by nlinarith [hα_Ioo.2, Real.pi_pos]))]
    have h_anti := (phiSpecial_section353_strictAntiOn hμ₀_pos).antitoneOn
      ⟨ha_pos.le, by linarith [h2Api2_le]⟩ ⟨by linarith [ha_pos, ha_le_Api2],
      by linarith [h2Api2_le]⟩ ha_le_Api2
    exact (sub_pos.mp (hdelta.trans_lt hΔ_gt) |>.trans_le h_anti).trans hΦ_gt

/-- Unified special-direction bound for `T ∈ {3, 4, 5, 6}`
(`α ∈ {1 / 4, 1 / 5, 1 / 6, 1 / 7}`): whenever `t ∈ (π / (3 - α), π / 2]` and
`μ(α, t) ≤ 1`, `(1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)) > (4 * cos (π / (3 - α)) ^ 2) ^ 2`. -/
theorem section_3_5_3_finite_cases {α t : ℝ}
    (hα : α ∈ ({1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (ht : t ∈ Set.Ioc (Real.pi / (3 - α)) (Real.pi / 2))
    (hmu :
      let a := (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      let b := ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      a * (1 + b) / (4 * b) ≤ 1) :
    let a := (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
    let b := ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
      ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
    (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)) > (4 * Real.cos (Real.pi / (3 - α)) ^ 2) ^ 2 := by
  rcases hα with rfl | rfl | rfl | rfl
  · exact section353_case_of_cert certQuarter section353_certs_ok.1 (by norm_num [certQuarter])
      (by norm_num [certQuarter]) (by norm_num [certQuarter]) ht hmu
  · exact section353_case_of_cert certFifth section353_certs_ok.2.1 (by norm_num [certFifth])
      (by norm_num [certFifth]) (by norm_num [certFifth]) ht hmu
  · exact section353_case_of_cert certSixth section353_certs_ok.2.2.1 (by norm_num [certSixth])
      (by norm_num [certSixth]) (by norm_num [certSixth]) ht hmu
  · exact section353_case_of_cert certSeventh section353_certs_ok.2.2.2 (by norm_num [certSeventh])
      (by norm_num [certSeventh]) (by norm_num [certSeventh]) ht hmu

end Papers.arxiv_2206_01697
