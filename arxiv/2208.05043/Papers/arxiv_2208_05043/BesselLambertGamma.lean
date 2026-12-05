module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quinn T. Kolt, Steven J. Kilner, David L.
   Farnsworth, "A table of Legendre-transformation pairs with methodologies for construction,
   authentication, and approximation of pairs", arXiv:2208.05043 (v1),
   https://arxiv.org/abs/2208.05043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWm1
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2208_05043.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bessel, Lambert $W$, and Incomplete Gamma Legendre-Transformation Pairs

Formalization of Entries `V.16`–`V.23` of Table 1, Part V (*Special Functions*, lines 1024–1057)
in Quinn T. Kolt, Steven J. Kilner, and David L. Farnsworth, *"A table of Legendre-transformation
pairs with methodologies for construction, authentication, and approximation of pairs"*
(`arXiv:2208.05043v1`):

* **Entry `V.16` (line 1024)**: $J_0(x)$ via $J_1^{-1}$ (`besselJ1Inv`, `besselJ1PrimeFirstZero`).
* **Entry `V.17` (lines 1026–1027)**: $(x^2/2)(\ln x - 1/2)$ via $W_{-1}, W_0$, $g(0)=1/4$.
* **Entry `V.18` (line 1029)**: $x \ln x - x + x^2/2$ (`*_mul_log_sub_self_add_half_sq`).
* **Entry `V.19` (line 1031)**: $e^x + x^2 / 2$ (`isLegendrePairOn_exp_add_half_sq`).
* **Entry `V.20` (lines 1033–1034)**: $(x - 1) e^x$ via $W_{-1}, W_0$, $g(0)=1$, antiderivatives.
* **Entry `V.21` (lines 1048–1049)**: $(x + a) e^x$ via $W_{-1}, W_0$ (`*_add_const_mul_exp_*`).
* **Entry `V.22` (lines 1051–1053)**: $\gamma(r, x)$ ($1 < r$) (`lowerIncompleteGammaDual*`).
* **Entry `V.23` (lines 1055–1056)**: $\Gamma(r, x)$ ($1 < r$) (`*_upperIncompleteGamma_*`).

## Formalization Notes

* In Entry `V.20` (`arXiv:2208.05043v1`, line 1034, second branch `-1 < x`), the first occurrence
  of the principal Lambert branch prints `W_{-0}(m)` with an extraneous minus sign for `W_{0}(m)`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Nat

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Private Convexity, Lambert Branch, Interval, Reflection, and Series Helpers -/

private lemma convexOn_of_hasDerivAt_deriv_pos {s : Set ℝ} (hs : Convex ℝ s)
    (hopen : IsOpen s) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ s, 0 < f'' x) : ConvexOn ℝ s f :=
  (StrictMonoOn.strictConvexOn_of_deriv hs (fun _ hx ↦ (hf _ hx).continuousAt.continuousWithinAt)
    fun x hx y hy hxy ↦ by
      rw [hopen.interior_eq] at hx hy; rw [(hf x hx).deriv, (hf y hy).deriv]
      exact strictMonoOn_of_deriv_pos hs (fun _ h ↦ (hf' _ h).continuousAt.continuousWithinAt)
        (fun z hz ↦ by rw [hopen.interior_eq] at hz; rw [(hf' z hz).deriv]; exact hf'' z hz)
        hx hy hxy).convexOn
private lemma concaveOn_of_hasDerivAt_deriv_neg {s : Set ℝ} (hs : Convex ℝ s)
    (hopen : IsOpen s) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ s, f'' x < 0) : ConcaveOn ℝ s f := by
  convert (convexOn_of_hasDerivAt_deriv_pos hs hopen (fun _ hx ↦ (hf _ hx).neg)
    (fun _ hx ↦ (hf' _ hx).neg) (fun _ hx ↦ neg_pos.mpr (hf'' _ hx))).neg using 1
  ext x; simp [neg_neg]
private lemma neg_exp_neg_one_lt_mul_exp_of_ne {w : ℝ} (hw : w ≠ -1) :
    -Real.exp (-1) < w * Real.exp w := by
  have h1 : -w < Real.exp (-w - 1) := by
    linarith [Real.add_one_lt_exp (show -w - 1 ≠ 0 by intro h; apply hw; linarith)]
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos w)
  rw [← Real.exp_add, show -w - 1 + w = -1 by ring] at h2; linarith
private lemma lambertW_lt_zero_of_neg {x : ℝ} (hx1 : -Real.exp (-1) ≤ x) (hx2 : x < 0) :
    Real.lambertW x < 0 := by
  by_contra! hge; linarith [(Real.lambertW_nonneg_iff hx1).mp hge, hx2]
private lemma union_Ioo_Ioi_singleton {a b : ℝ} (hab : a < b) :
    (Ioo a b ∪ Ioi b) ∪ ({b} : Set ℝ) = Ioi a := by
  ext x; simp only [mem_union, mem_Ioo, mem_Ioi, mem_singleton_iff]
  exact ⟨by rintro ((h | h) | rfl) <;> linarith, fun hx ↦ by
    rcases lt_trichotomy x b with h | rfl | h
    exacts [.inl (.inl ⟨hx, h⟩), .inr rfl, .inl (.inr h)]⟩
private lemma extend_legendre_pair_at_zero {f f' g₀ : ℝ → ℝ} {a b x₀ c : ℝ}
    (ha : a < x₀) (hb : b < 0) (hf0 : HasDerivAt f (f' x₀) x₀) (hfx₀ : f' x₀ = 0)
    (hc : -f x₀ = c)
    (h : IsLegendrePairOn f g₀ (Ioo a x₀ ∪ Ioi x₀) (Ioo b 0 ∪ Ioi 0)) :
    IsLegendrePairOn f (fun m ↦ if m = 0 then c else g₀ m) (Ioi a) (Ioi b) := by
  have hu := (h.congr_dual (g₂ := fun m ↦ if m = 0 then c else g₀ m)
    fun _ hm ↦ by simp [hm.elim (fun h ↦ h.2.ne) (fun h ↦ h.ne')]).union
    (IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := f') (xInv := fun _ ↦ x₀)
      (fun _ hx ↦ by rw [mem_singleton_iff.mp hx]; exact hf0)
      (fun _ hx ↦ by simp [mem_singleton_iff.mp hx, hfx₀]) (fun _ _ ↦ rfl)
      (fun _ hx ↦ (mem_singleton_iff.mp hx).symm) (fun _ hm ↦ by rw [hfx₀, mem_singleton_iff.mp hm])
      (fun _ hm ↦ by simp [mem_singleton_iff.mp hm, hc]) :
      IsLegendrePairOn f (fun m ↦ if m = 0 then c else g₀ m) ({x₀} : Set ℝ) ({0} : Set ℝ))
    (Set.disjoint_singleton_right.mpr fun hm ↦ hm.elim (fun h ↦ h.2.ne rfl) (fun h ↦ h.ne' rfl))
  rwa [union_Ioo_Ioi_singleton ha, union_Ioo_Ioi_singleton hb] at hu
private lemma IsLegendrePairOn.const_sub_neg_dual {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (c : ℝ) :
    IsLegendrePairOn (fun x ↦ c - f x) (fun m ↦ -g (-m) - c) U (Neg.neg ⁻¹' V) :=
  IsLegendrePairOn.of_hasDerivAt (f' := fun x ↦ -deriv f x)
    (fun _ hx ↦ (h.hasDerivAt hx).const_sub c)
    ⟨fun _ hx ↦ by simp only [mem_preimage, neg_neg]; exact h.bijOn_deriv.mapsTo hx,
     fun _ hx _ hy hxy ↦ h.bijOn_deriv.injOn hx hy (neg_inj.mp hxy),
     fun _ hm ↦ let ⟨x, hx, hfx⟩ := h.bijOn_deriv.surjOn hm; ⟨x, hx, by simp [hfx]⟩⟩
    fun _ hx ↦ by simp only [neg_neg, h.dual_deriv_eq hx]; ring
private lemma alternating_hasSum_bounds {c : ℕ → ℝ} {s : ℝ}
    (hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * c j) s) (hc_anti : Antitone c) (N : ℕ) :
    (∑ j ∈ Finset.range (2 * N), (-1 : ℝ) ^ j * c j) ≤ s ∧
      s ≤ ∑ j ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ j * c j := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * c j
  have hmono : Monotone (fun m : ℕ ↦ S (2 * m)) := monotone_nat_of_le_succ fun m ↦ by
    simp only [S, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    linarith [hc_anti (Nat.le_succ (2 * m))]
  have hanti : Antitone (fun m : ℕ ↦ S (2 * m + 1)) := antitone_nat_of_succ_le fun m ↦ by
    simp only [S, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring,
      show 2 * m + 2 = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    linarith [hc_anti (Nat.le_succ (2 * m + 1))]
  have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) fun b ↦ ⟨b, by omega⟩
  exact ⟨(hmono.ge_of_tendsto (hsum.tendsto_sum_nat.comp hmul2)) N, (hanti.le_of_tendsto
    (hsum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun m ↦ Nat.le_succ (2 * m)) hmul2))) N⟩

/-! ### Entry V.16: Bessel Function `J_0` -/

private lemma continuous_besselJ_one : Continuous (Real.besselJ 1) := by
  simpa using Real.continuous_besselJ_int 1
private lemma besselJ_zero_neg (x : ℝ) : Real.besselJ 0 (-x) = Real.besselJ 0 x := by
  simpa using Real.besselJ_int_neg 0 x
private lemma besselJ_one_neg (x : ℝ) : Real.besselJ 1 (-x) = -Real.besselJ 1 x := by
  simpa using Real.besselJ_int_neg 1 x
private lemma besselJ_two_neg (x : ℝ) : Real.besselJ 2 (-x) = Real.besselJ 2 x := by
  simpa using Real.besselJ_int_neg 2 x
private def besselJ1Term (x : ℝ) (j : ℕ) : ℝ :=
  (x / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
private def besselJ1PrimeTerm (x : ℝ) (j : ℕ) : ℝ :=
  (x / 2) ^ (2 * j) * (((j + 1 : ℝ) * (j + 2 : ℝ)) - (x / 2) ^ 2) /
    (2 * (j.factorial : ℝ) * ((j + 2).factorial : ℝ))
private lemma hasSum_besselJ_one_alternating (x : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * besselJ1Term x j) (Real.besselJ 1 x) := by
  have h := Real.hasSum_besselJ_natCast 1 x; norm_num at h
  exact h.congr_fun fun j ↦ by dsimp only [besselJ1Term]; ring
private lemma antitone_besselJ1Term {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Antitone (besselJ1Term x) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_; dsimp only [besselJ1Term]
  have hx2_nn : 0 ≤ x / 2 := by positivity
  have hpow : (x / 2) ^ (2 * (j + 1) + 1) ≤ (x / 2) ^ (2 * j + 1) := by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hx2_nn _) (pow_le_one₀ hx2_nn (by linarith))
  exact div_le_div₀ (pow_nonneg hx2_nn _) hpow (by positivity)
    (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ j)))
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (j + 1)))) (by positivity) (by positivity))
private lemma deriv_besselJ_one_eq_half_sub (x : ℝ) :
    deriv (Real.besselJ 1) x = (Real.besselJ 0 x - Real.besselJ 2 x) / 2 := by
  have h := (Real.hasDerivAt_besselJ_int 1 x).deriv; norm_num at h; exact h
private lemma continuous_deriv_besselJ_one : Continuous (deriv (Real.besselJ 1)) := by
  have hc0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
  have hc2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
  rw [funext deriv_besselJ_one_eq_half_sub]; exact (hc0.sub hc2).div_const 2
private lemma hasSum_deriv_besselJ_one_alternating (x : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * besselJ1PrimeTerm x j) (deriv (Real.besselJ 1) x) := by
  rw [deriv_besselJ_one_eq_half_sub]
  have h0 := Real.hasSum_besselJ_natCast 0 x; have h2 := Real.hasSum_besselJ_natCast 2 x
  norm_num at h0 h2
  refine ((h0.sub h2).div_const 2).congr_fun fun j ↦ ?_; dsimp only [besselJ1PrimeTerm]
  have hfac2 : (((j + 2).factorial : ℝ)) = ((j + 2 : ℝ) * (j + 1 : ℝ)) * (j.factorial : ℝ) := by
    rw [show j + 2 = (j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hfac2, show (x / 2) ^ (2 * j + 2) = (x / 2) ^ (2 * j) * (x / 2) ^ 2 by rw [pow_add]]
  field_simp [(by positivity : (j.factorial : ℝ) ≠ 0), (by positivity : (j + 1 : ℝ) ≠ 0),
    (by positivity : (j + 2 : ℝ) ≠ 0)]
private lemma antitone_besselJ1PrimeTerm_succ {x : ℝ} (hx : |x| ≤ 2) :
    Antitone (fun j : ℕ ↦ besselJ1PrimeTerm x (j + 1)) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_; dsimp only [besselJ1PrimeTerm]
  set u : ℝ := (x / 2) ^ 2; set k : ℕ := j + 1
  have hu0 : 0 ≤ u := sq_nonneg (x / 2)
  have hu1 : u ≤ 1 := by
    have habs : |x / 2| ≤ 1 := by rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith
    simpa [u, sq_abs] using (pow_le_one₀ (abs_nonneg _) habs : |x / 2| ^ 2 ≤ 1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hpow_nn : 0 ≤ (x / 2) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg hu0 k
  have hfac1 : (((k + 1).factorial : ℝ)) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac3 : (((k + 3).factorial : ℝ)) = (k + 3 : ℝ) * ((k + 2).factorial : ℝ) := by
    rw [show k + 3 = (k + 2) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [show j + 1 + 1 = k + 1 by ring, show j + 1 + 2 = k + 2 by ring,
    show k + 1 + 2 = k + 3 by ring, show (x / 2) ^ (2 * (k + 1)) = (x / 2) ^ (2 * k) * u by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add],
    hfac1, hfac3, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have h1 : u * (((k : ℝ) + 2) * ((k : ℝ) + 3) - u) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1)
      (by nlinarith : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) - u)]
  have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤
      (((k : ℝ) + 1) * ((k : ℝ) + 2) - u) * (((k : ℝ) + 1) * ((k : ℝ) + 3)) := by
    nlinarith [sq_nonneg ((k : ℝ) - 1),
      mul_nonneg (sub_nonneg.mpr hu1) (by positivity : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 3))]
  have hscale := mul_le_mul_of_nonneg_left (h1.trans h2)
    (show 0 ≤ (x / 2) ^ (2 * k) * (2 * (k.factorial : ℝ) * ((k + 2).factorial : ℝ)) by positivity)
  linarith [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring]
private lemma deriv_besselJ_one_bounds {x : ℝ} (hx : |x| ≤ 2) (N : ℕ) :
    besselJ1PrimeTerm x 0 -
        (∑ j ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ j * besselJ1PrimeTerm x (j + 1)) ≤
      deriv (Real.besselJ 1) x ∧
    deriv (Real.besselJ 1) x ≤
      besselJ1PrimeTerm x 0 -
        (∑ j ∈ Finset.range (2 * N), (-1 : ℝ) ^ j * besselJ1PrimeTerm x (j + 1)) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv_besselJ_one_alternating x)
  simp only [Finset.sum_range_one, pow_zero, one_mul] at hshift
  have hb := alternating_hasSum_bounds ((hshift.neg).congr_fun fun j ↦ by rw [pow_succ']; ring)
    (antitone_besselJ1PrimeTerm_succ hx) N
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
private lemma deriv_besselJ_one_pos_of_abs_le {x : ℝ} (hx : |x| ≤ 184 / 100) :
    0 < deriv (Real.besselJ 1) x := by
  have hlow := (deriv_besselJ_one_bounds (by linarith) 1).1
  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlow
  set u : ℝ := (x / 2) ^ 2; set U0 : ℝ := (184 / 200) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg (x / 2)
  have hu_le : u ≤ U0 := by
    have habs : |x / 2| ≤ 184 / 200 := by rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith
    simpa [u, U0, sq_abs] using
      sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 184 / 200)])
  have hU0_1 : U0 ≤ 1 := by dsimp only [U0]; norm_num
  have hu1 : u ≤ 1 := hu_le.trans hU0_1
  have hpoly : 1 / 2 - 3 / 4 * u + 5 / 24 * u ^ 2 - 7 / 288 * u ^ 3 + 1 / 1440 * u ^ 4 ≤
      deriv (Real.besselJ 1) x := by
    convert hlow using 1; dsimp only [besselJ1PrimeTerm, u]; norm_num [Nat.factorial]; ring
  have hdiff : (1 / 2 - 3 / 4 * u + 5 / 24 * u ^ 2 - 7 / 288 * u ^ 3 + 1 / 1440 * u ^ 4) -
      (1 / 2 - 3 / 4 * U0 + 5 / 24 * U0 ^ 2 - 7 / 288 * U0 ^ 3 + 1 / 1440 * U0 ^ 4) =
      (U0 - u) * ((7 / 288) * ((u + U0 / 2 - 30 / 7) ^ 2 + (3 / 4) * (U0 - 20 / 7) ^ 2) +
        13 / 84 - (1 / 1440) * (u ^ 3 + u ^ 2 * U0 + u * U0 ^ 2 + U0 ^ 3)) := by ring
  have hcub : u ^ 3 + u ^ 2 * U0 + u * U0 ^ 2 + U0 ^ 3 ≤ 4 := by
    nlinarith [sq_nonneg u, sq_nonneg U0, sq_nonneg (U0 - u)]
  have hc0 : (0 : ℝ) <
      1 / 2 - 3 / 4 * U0 + 5 / 24 * U0 ^ 2 - 7 / 288 * U0 ^ 3 + 1 / 1440 * U0 ^ 4 := by
    dsimp only [U0]; norm_num
  linarith [hpoly, hdiff, mul_nonneg (sub_nonneg.mpr hu_le) (by
    nlinarith [sq_nonneg (u + U0 / 2 - 30 / 7), sq_nonneg (U0 - 20 / 7)] :
    0 ≤ (7 / 288) * ((u + U0 / 2 - 30 / 7) ^ 2 + (3 / 4) * (U0 - 20 / 7) ^ 2) +
      13 / 84 - (1 / 1440) * (u ^ 3 + u ^ 2 * U0 + u * U0 ^ 2 + U0 ^ 3))]
private lemma deriv_besselJ_one_neg_185 : deriv (Real.besselJ 1) (185 / 100) < 0 := by
  have hup := (deriv_besselJ_one_bounds (x := 185 / 100) (by norm_num) 2).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hup
  dsimp only [besselJ1PrimeTerm] at hup; norm_num [Nat.factorial] at hup; linarith

/-- First positive zero $j'_{1,1} \approx 1.84118$ of `deriv (Real.besselJ 1)`. -/
@[expose] def besselJ1PrimeFirstZero : ℝ :=
  sInf {x : ℝ | 0 < x ∧ deriv (Real.besselJ 1) x ≤ 0}
theorem besselJ1PrimeFirstZero_def :
    besselJ1PrimeFirstZero = sInf {x : ℝ | 0 < x ∧ deriv (Real.besselJ 1) x ≤ 0} := rfl
private lemma besselJ1PrimeFirstZero_lowerBound :
    184 / 100 ∈ lowerBounds {x : ℝ | 0 < x ∧ deriv (Real.besselJ 1) x ≤ 0} := by
  intro x hx; by_contra! hlt
  linarith [deriv_besselJ_one_pos_of_abs_le (abs_le.mpr ⟨by linarith [hx.1], hlt.le⟩), hx.2]
private lemma besselJ1PrimeFirstZero_mem_Icc :
    184 / 100 ≤ besselJ1PrimeFirstZero ∧ besselJ1PrimeFirstZero ≤ 185 / 100 :=
  ⟨le_csInf ⟨185 / 100, by norm_num, deriv_besselJ_one_neg_185.le⟩
      besselJ1PrimeFirstZero_lowerBound,
   csInf_le ⟨184 / 100, besselJ1PrimeFirstZero_lowerBound⟩
     ⟨by norm_num, deriv_besselJ_one_neg_185.le⟩⟩

/-- Every `x` with `|x| < besselJ1PrimeFirstZero` satisfies `0 < deriv (Real.besselJ 1) x`. -/
theorem deriv_besselJ_one_pos_of_abs_lt {x : ℝ} (hx : |x| < besselJ1PrimeFirstZero) :
    0 < deriv (Real.besselJ 1) x := by
  have hnonneg : 0 < deriv (Real.besselJ 1) |x| := by
    rcases (abs_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; exact deriv_besselJ_one_pos_of_abs_le (by norm_num)
    · by_contra! hle
      have hle' : besselJ1PrimeFirstZero ≤ |x| :=
        csInf_le ⟨184 / 100, besselJ1PrimeFirstZero_lowerBound⟩ ⟨hpos, hle⟩
      linarith
  have heven : deriv (Real.besselJ 1) (-x) = deriv (Real.besselJ 1) x := by
    simp [deriv_besselJ_one_eq_half_sub, besselJ_zero_neg, besselJ_two_neg]
  rcases le_or_gt 0 x with hx0 | hx0
  · rwa [abs_of_nonneg hx0] at hnonneg
  · rwa [abs_of_neg hx0, heven] at hnonneg

/-- Vanishing of `deriv (Real.besselJ 1)` at `besselJ1PrimeFirstZero`. -/
theorem deriv_besselJ_one_besselJ1PrimeFirstZero :
    deriv (Real.besselJ 1) besselJ1PrimeFirstZero = 0 := by
  have hle0 : deriv (Real.besselJ 1) besselJ1PrimeFirstZero ≤ 0 := by
    by_contra! hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (continuous_deriv_besselJ_one.continuousAt (x := besselJ1PrimeFirstZero))
      (deriv (Real.besselJ 1) besselJ1PrimeFirstZero / 2) (half_pos hpos)
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt
      (s := {x : ℝ | 0 < x ∧ deriv (Real.besselJ 1) x ≤ 0})
      ⟨185 / 100, by norm_num, deriv_besselJ_one_neg_185.le⟩
      (lt_add_of_pos_right besselJ1PrimeFirstZero hδ)
    simp only [mem_ofPred_eq] at hyS
    have hy_ge : besselJ1PrimeFirstZero ≤ y := csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ hyS
    have hclose := hball (x := y) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    rw [Real.dist_eq, abs_lt] at hclose; linarith [hyS.2]
  have htend : Tendsto (fun n : ℕ ↦ besselJ1PrimeFirstZero - ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 besselJ1PrimeFirstZero) := by
    simpa [one_div] using (tendsto_const_nhds (x := besselJ1PrimeFirstZero)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hge0 : 0 ≤ deriv (Real.besselJ 1) besselJ1PrimeFirstZero := by
    refine ge_of_tendsto' (continuous_deriv_besselJ_one.continuousAt.tendsto.comp htend) fun n ↦
      (deriv_besselJ_one_pos_of_abs_lt ?_).le
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [abs_lt]; exact ⟨by linarith [besselJ1PrimeFirstZero_mem_Icc.1], by linarith⟩
  exact le_antisymm hle0 hge0

/-- Strict numerical enclosure `1.84 < besselJ1PrimeFirstZero < 1.85`. -/
theorem besselJ1PrimeFirstZero_bounds :
    184 / 100 < besselJ1PrimeFirstZero ∧ besselJ1PrimeFirstZero < 185 / 100 := by
  have h0 := deriv_besselJ_one_besselJ1PrimeFirstZero
  refine ⟨lt_of_le_of_ne besselJ1PrimeFirstZero_mem_Icc.1 fun h ↦ ?_,
    lt_of_le_of_ne besselJ1PrimeFirstZero_mem_Icc.2 fun h ↦ ?_⟩
  · rw [← h] at h0; linarith [deriv_besselJ_one_pos_of_abs_le (x := 184 / 100) (by norm_num)]
  · rw [h] at h0; linarith [deriv_besselJ_one_neg_185]

private lemma strictMonoOn_besselJ_one_Icc :
    StrictMonoOn (Real.besselJ 1) (Icc (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_besselJ_one.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx; exact deriv_besselJ_one_pos_of_abs_lt (abs_lt.mpr hx)

/-- Numerical enclosure `0.581 < Real.besselJ 1 besselJ1PrimeFirstZero < 0.583`. -/
theorem besselJ_one_besselJ1PrimeFirstZero_bounds :
    581 / 1000 < Real.besselJ 1 besselJ1PrimeFirstZero ∧
      Real.besselJ 1 besselJ1PrimeFirstZero < 583 / 1000 := by
  obtain ⟨h184, h185⟩ := besselJ1PrimeFirstZero_bounds
  have hmono_low :=
    strictMonoOn_besselJ_one_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ h184
  have hb := alternating_hasSum_bounds (hasSum_besselJ_one_alternating (184 / 100))
    (antitone_besselJ1Term (by norm_num) (by norm_num)) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselJ1Term] at hb
  norm_num [Nat.factorial] at hb
  have hdiff_le : Real.besselJ 1 besselJ1PrimeFirstZero - Real.besselJ 1 (184 / 100) ≤
      1 / 1000 := by
    have hdiff1 : Differentiable ℝ (Real.besselJ 1) := by
      simpa using (Real.contDiff_besselJ_int 1).differentiable (by decide)
    obtain ⟨c, hcIoo, hcd⟩ := exists_deriv_eq_slope (Real.besselJ 1) h184
      continuous_besselJ_one.continuousOn hdiff1.differentiableOn
    have hup_c := (deriv_besselJ_one_bounds (x := c)
      (abs_le.mpr ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩) 1).2
    simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hup_c
    have hu_low : (184 / 200 : ℝ) ^ 2 ≤ (c / 2) ^ 2 := by nlinarith [hcIoo.1]
    have hu_up : (c / 2) ^ 2 ≤ 1 := by nlinarith [hcIoo.1, hcIoo.2]
    have hpoly : deriv (Real.besselJ 1) c ≤
        1 / 2 - 3 / 4 * (c / 2) ^ 2 + 5 / 24 * ((c / 2) ^ 2) ^ 2 - 1 / 96 * ((c / 2) ^ 2) ^ 3 := by
      convert hup_c using 1; dsimp only [besselJ1PrimeTerm]; norm_num [Nat.factorial]; ring
    have hc_le : deriv (Real.besselJ 1) c ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((c / 2) ^ 2), sq_nonneg (c / 2)]
    rw [hcd, div_le_iff₀ (sub_pos.mpr h184)] at hc_le; linarith
  exact ⟨lt_trans (by linarith) hmono_low, by linarith⟩

/-- Local inverse $J_1^{-1}$ of `Real.besselJ 1` on `(-j'_{1,1}, j'_{1,1})`. -/
@[expose] def besselJ1Inv : ℝ → ℝ :=
  Function.invFunOn (Real.besselJ 1) (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero)
theorem besselJ1Inv_def : besselJ1Inv =
    Function.invFunOn (Real.besselJ 1) (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero) :=
  rfl

/-- **Entry V.16**: Legendre pair for `Real.besselJ 0` on `(-j'_{1,1}, j'_{1,1})`. -/
theorem isLegendrePairOn_besselJ_zero :
    IsLegendrePairOn (Real.besselJ 0)
      (fun m : ℝ ↦ -m * besselJ1Inv m - Real.besselJ 0 (besselJ1Inv m))
      (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero)
      (Ioo (-Real.besselJ 1 besselJ1PrimeFirstZero) (Real.besselJ 1 besselJ1PrimeFirstZero)) := by
  dsimp only [besselJ1Inv]
  have hj0 : 0 < besselJ1PrimeFirstZero := by linarith [besselJ1PrimeFirstZero_bounds.1]
  have hbij : BijOn (Real.besselJ 1) (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero)
      (Ioo (-Real.besselJ 1 besselJ1PrimeFirstZero) (Real.besselJ 1 besselJ1PrimeFirstZero)) := by
    have himg := continuous_besselJ_one.continuousOn.image_Ioo_of_strictMonoOn
      (by linarith) strictMonoOn_besselJ_one_Icc
    rw [besselJ_one_neg] at himg; rw [← himg]
    exact (strictMonoOn_besselJ_one_Icc.injOn.mono Ioo_subset_Icc_self).bijOn_image
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x : ℝ ↦ -Real.besselJ 1 x)
    (xInv := fun m : ℝ ↦ -Function.invFunOn (Real.besselJ 1)
      (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero) m)
    (fun x _ ↦ Real.hasDerivAt_besselJ_zero x)
    (fun x hx ↦ ⟨by linarith [(hbij.mapsTo hx).2], by linarith [(hbij.mapsTo hx).1]⟩)
    (fun m hm ↦ ?_)
    (fun x hx ↦ by rw [← besselJ_one_neg,
      hbij.injOn.leftInvOn_invFunOn ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg])
    (fun m hm ↦ by rw [besselJ_one_neg, hbij.surjOn.rightInvOn_invFunOn hm, neg_neg])
    (fun m _ ↦ by rw [besselJ_zero_neg]; ring)
  have hm' : -m ∈ Ioo (-Real.besselJ 1 besselJ1PrimeFirstZero)
      (Real.besselJ 1 besselJ1PrimeFirstZero) := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hneg_inv : Function.invFunOn (Real.besselJ 1)
      (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero) (-m) =
      -Function.invFunOn (Real.besselJ 1)
        (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero) m :=
    hbij.injOn (hbij.surjOn.mapsTo_invFunOn hm')
      ⟨by linarith [(hbij.surjOn.mapsTo_invFunOn hm).2],
       by linarith [(hbij.surjOn.mapsTo_invFunOn hm).1]⟩ <| by
      rw [besselJ_one_neg]
      exact (hbij.surjOn.rightInvOn_invFunOn hm').trans
        (congrArg Neg.neg (hbij.surjOn.rightInvOn_invFunOn hm)).symm
  dsimp only; rw [← hneg_inv]; exact hbij.surjOn.mapsTo_invFunOn hm'
/-- **Entry V.16 (variational concave form)**: `IsConcaveLegendreOn` for `Real.besselJ 0`. -/
theorem isConcaveLegendreOn_besselJ_zero :
    IsConcaveLegendreOn (Real.besselJ 0)
      (fun m : ℝ ↦ -m * besselJ1Inv m - Real.besselJ 0 (besselJ1Inv m))
      (Ioo (-besselJ1PrimeFirstZero) besselJ1PrimeFirstZero)
      (Ioo (-Real.besselJ 1 besselJ1PrimeFirstZero) (Real.besselJ 1 besselJ1PrimeFirstZero)) := by
  have hj0 : 0 < besselJ1PrimeFirstZero := by linarith [besselJ1PrimeFirstZero_bounds.1]
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.besselJ 1 t)
      (-((Real.besselJ 0 x - Real.besselJ 2 x) / 2)) x := fun x ↦ by
    have h := (Real.hasDerivAt_besselJ_int 1 x).neg; norm_num at h; exact h
  exact isLegendrePairOn_besselJ_zero.isConcaveLegendreOn ⟨0, by linarith, hj0⟩
    (concaveOn_of_hasDerivAt_deriv_neg (convex_Ioo _ _) isOpen_Ioo
      (fun x _ ↦ Real.hasDerivAt_besselJ_zero x) (fun x _ ↦ hd1 x) fun x hx ↦ by
        have hpos := deriv_besselJ_one_pos_of_abs_lt (abs_lt.mpr hx)
        rw [deriv_besselJ_one_eq_half_sub] at hpos; linarith)

/-! ### Entry V.17: `(x ^ 2 / 2) * (log x - 1 / 2)` -/

private lemma hasDerivAt_half_sq_mul_log_sub_half {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * (Real.log t - 1 / 2)) (x * Real.log x) x :=
  ((((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).mul
    ((Real.hasDerivAt_log hx).sub_const (1 / 2))).congr_deriv (by field_simp [hx]; ring)
private lemma hasDerivAt_id_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x :=
  ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)).congr_deriv (by field_simp [hx])
private lemma log_mul_exp_eq_self {x : ℝ} (hx : 0 < x) :
    Real.log x * Real.exp (Real.log x) = x * Real.log x := by rw [Real.exp_log hx, mul_comm]
private lemma lambertW_branch_mem {m : ℝ} (hm : m ∈ Ioo (-Real.exp (-1)) 0 ∪ Ioi 0) :
    -Real.exp (-1) ≤ m ∧ m ≠ 0 :=
  hm.elim (fun h ↦ ⟨h.1.le, h.2.ne⟩)
    (fun h ↦ ⟨by linarith [Real.exp_pos (-1), mem_Ioi.mp h], h.ne'⟩)
private lemma mul_exp_mem_Ioo_union_Ioi {y : ℝ} (hy : y ∈ Ioo (-1) 0 ∪ Ioi 0) :
    y * Real.exp y ∈ Ioo (-Real.exp (-1)) 0 ∪ Ioi 0 :=
  hy.elim (fun h ↦ Or.inl ⟨neg_exp_neg_one_lt_mul_exp_of_ne h.1.ne',
    mul_neg_of_neg_of_pos h.2 (Real.exp_pos y)⟩) (fun h ↦ Or.inr (mul_pos h (Real.exp_pos y)))
private lemma lambertW_mem_Ioo_union_Ioi {m : ℝ} (hm : m ∈ Ioo (-Real.exp (-1)) 0 ∪ Ioi 0) :
    Real.lambertW m ∈ Ioo (-1) 0 ∪ Ioi 0 :=
  hm.elim (fun h ↦ Or.inl ⟨Real.lambertW_neg_one_lt h.1, lambertW_lt_zero_of_neg h.1.le h.2⟩)
    (fun h ↦ Or.inr (Real.lambertW_pos h))
private lemma lambertW_mul_exp_self_of_mem {y : ℝ} (hy : y ∈ Ioo (-1) 0 ∪ Ioi 0) :
    Real.lambertW (y * Real.exp y) = y :=
  Real.lambertW_mul_exp_self <| hy.elim (fun h ↦ h.1.le) (fun h ↦ by linarith [mem_Ioi.mp h])
private lemma log_mem_Ioo_union_Ioi {x : ℝ} (hx : x ∈ Ioo (Real.exp (-1)) 1 ∪ Ioi 1) :
    0 < x ∧ Real.log x ∈ Ioo (-1) 0 ∪ Ioi 0 :=
  hx.elim (fun h ↦ let hx0 := lt_trans (Real.exp_pos _) h.1; ⟨hx0, Or.inl
    ⟨by rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos _) h.1,
      Real.log_neg hx0 h.2⟩⟩)
    (fun h ↦ ⟨by linarith [mem_Ioi.mp h], Or.inr (Real.log_pos h)⟩)
private lemma exp_lambertW_eq_div {m : ℝ} (hm_ge : -Real.exp (-1) ≤ m) (hm_ne : m ≠ 0) :
    Real.exp (Real.lambertW m) = m / Real.lambertW m :=
  eq_div_of_mul_eq (mt (Real.lambertW_eq_zero_iff hm_ge).mp hm_ne)
    (by rw [mul_comm]; exact Real.lambertW_mul_exp hm_ge)
private lemma isLegendrePairOn_half_sq_mul_log_sub_half_branch (W : ℝ → ℝ) (U V : Set ℝ)
    (hpos : ∀ x ∈ U, 0 < x) (hmaps : ∀ x ∈ U, Real.log x * Real.exp (Real.log x) ∈ V)
    (hinv_maps : ∀ m ∈ V, Real.exp (W m) ∈ U) (hleft : ∀ x ∈ U, W (Real.log x * x) = Real.log x)
    (hright : ∀ m ∈ V, W m * Real.exp (W m) = m) (hW_ne : ∀ m ∈ V, W m ≠ 0) :
    IsLegendrePairOn (fun x : ℝ ↦ (x ^ 2 / 2) * (Real.log x - 1 / 2))
      (fun m : ℝ ↦ (m ^ 2 / 4) * (2 * W m + 1) / (W m) ^ 2) U V :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ x * Real.log x) (xInv := fun m : ℝ ↦ Real.exp (W m))
    (fun _ hx ↦ hasDerivAt_half_sq_mul_log_sub_half (hpos _ hx).ne')
    (fun _ hx ↦ by dsimp only; rw [← log_mul_exp_eq_self (hpos _ hx)]; exact hmaps _ hx)
    hinv_maps (fun _ hx ↦ by rw [mul_comm, hleft _ hx, Real.exp_log (hpos _ hx)])
    (fun _ hm ↦ by rw [Real.log_exp, mul_comm, hright _ hm])
    (fun _ hm ↦ by
      have hexp : Real.exp (W _) = _ / W _ :=
        eq_div_of_mul_eq (hW_ne _ hm) (by rw [mul_comm, hright _ hm])
      rw [Real.log_exp, hexp]; field_simp [hW_ne _ hm]; ring)

/-- **Entry V.17 (lower branch)**: Legendre pair on `(0, Real.exp (-1))` via `Real.lambertWm1`. -/
theorem isLegendrePairOn_half_sq_mul_log_sub_half_Ioo :
    IsLegendrePairOn (fun x : ℝ ↦ (x ^ 2 / 2) * (Real.log x - 1 / 2))
      (fun m : ℝ ↦ (m ^ 2 / 4) * (2 * Real.lambertWm1 m + 1) / (Real.lambertWm1 m) ^ 2)
      (Ioo 0 (Real.exp (-1))) (Ioo (-Real.exp (-1)) 0) :=
  isLegendrePairOn_half_sq_mul_log_sub_half_branch Real.lambertWm1 _ _ (fun _ hx ↦ hx.1)
    (fun x hx ↦ by
      have hlog : Real.log x < -1 := by rw [← Real.log_exp (-1)]; exact Real.log_lt_log hx.1 hx.2
      exact ⟨neg_exp_neg_one_lt_mul_exp_of_ne hlog.ne,
        mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)⟩)
    (fun _ hm ↦ ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (Real.lambertWm1_lt_neg_one hm)⟩)
    (fun x hx ↦ by
      have hlog : Real.log x ≤ -1 := by rw [← Real.log_exp (-1)]; exact Real.log_le_log hx.1 hx.2.le
      rw [mul_comm (Real.log x) x, ← log_mul_exp_eq_self hx.1, Real.lambertWm1_mul_exp_self hlog])
    (fun _ hm ↦ Real.lambertWm1_mul_exp (Ioo_subset_Ico_self hm))
    (fun _ hm ↦ Real.lambertWm1_ne_zero (Ioo_subset_Ico_self hm))
/-- **Entry V.17 (lower branch)**: variational concave form on `(0, Real.exp (-1))`. -/
theorem isConcaveLegendreOn_half_sq_mul_log_sub_half_Ioo :
    IsConcaveLegendreOn (fun x : ℝ ↦ (x ^ 2 / 2) * (Real.log x - 1 / 2))
      (fun m : ℝ ↦ (m ^ 2 / 4) * (2 * Real.lambertWm1 m + 1) / (Real.lambertWm1 m) ^ 2)
      (Ioo 0 (Real.exp (-1))) (Ioo (-Real.exp (-1)) 0) :=
  isLegendrePairOn_half_sq_mul_log_sub_half_Ioo.isConcaveLegendreOn
    ⟨Real.exp (-2), Real.exp_pos _, Real.exp_lt_exp.mpr (by norm_num)⟩
    (concaveOn_of_hasDerivAt_deriv_neg (convex_Ioo _ _) isOpen_Ioo
      (fun _ hx ↦ hasDerivAt_half_sq_mul_log_sub_half hx.1.ne')
      (fun _ hx ↦ hasDerivAt_id_mul_log hx.1.ne') fun x hx ↦ by
        have hlog : Real.log x < -1 := by rw [← Real.log_exp (-1)]; exact Real.log_lt_log hx.1 hx.2
        linarith)
/-- **Entry V.17 (principal branch, `m ≠ 0`)**: Legendre pair on `(exp (-1), 1) ∪ (1, ∞)`. -/
theorem isLegendrePairOn_half_sq_mul_log_sub_half_Ioi_ne_one :
    IsLegendrePairOn (fun x : ℝ ↦ (x ^ 2 / 2) * (Real.log x - 1 / 2))
      (fun m : ℝ ↦ (m ^ 2 / 4) * (2 * Real.lambertW m + 1) / (Real.lambertW m) ^ 2)
      (Ioo (Real.exp (-1)) 1 ∪ Ioi 1) (Ioo (-Real.exp (-1)) 0 ∪ Ioi 0) :=
  isLegendrePairOn_half_sq_mul_log_sub_half_branch Real.lambertW _ _
    (fun _ hx ↦ (log_mem_Ioo_union_Ioi hx).1)
    (fun _ hx ↦ mul_exp_mem_Ioo_union_Ioi (log_mem_Ioo_union_Ioi hx).2)
    (fun _ hm ↦ (lambertW_mem_Ioo_union_Ioi hm).elim
      (fun h ↦ Or.inl ⟨Real.exp_lt_exp.mpr h.1, Real.exp_lt_one_iff.mpr h.2⟩)
      (fun h ↦ Or.inr (Real.one_lt_exp_iff.mpr h)))
    (fun x hx ↦ let ⟨hx0, hl⟩ := log_mem_Ioo_union_Ioi hx
      by rw [mul_comm (Real.log x) x, ← log_mul_exp_eq_self hx0,
        lambertW_mul_exp_self_of_mem hl])
    (fun _ hm ↦ Real.lambertW_mul_exp (lambertW_branch_mem hm).1)
    (fun _ hm ↦ let ⟨h1, h2⟩ := lambertW_branch_mem hm; mt (Real.lambertW_eq_zero_iff h1).mp h2)
/-- **Entry V.17 (removable limit `g(0) = 1 / 4`)**: principal-branch dual tends to `1 / 4`. -/
theorem tendsto_half_sq_mul_log_sub_half_dual_zero :
    Tendsto (fun m : ℝ ↦ (m ^ 2 / 4) * (2 * Real.lambertW m + 1) / (Real.lambertW m) ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 4)) := by
  have hcont_W : ContinuousAt Real.lambertW 0 :=
    Real.continuousAt_lambertW (by linarith [Real.exp_pos (-1)])
  have ht1 : Tendsto
      (fun m : ℝ ↦ ((Real.exp (Real.lambertW m)) ^ 2 * (2 * Real.lambertW m + 1)) / 4)
      (𝓝 0) (𝓝 (((Real.exp (Real.lambertW 0)) ^ 2 * (2 * Real.lambertW 0 + 1)) / 4)) :=
    (((Real.continuous_exp.continuousAt.comp hcont_W).pow 2).mul
      ((continuousAt_const.mul hcont_W).add continuousAt_const)).div_const 4
  rw [Real.lambertW_zero, Real.exp_zero] at ht1; norm_num at ht1
  refine (ht1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Ioi_mem_nhds (by linarith [Real.exp_pos (-1)] : -Real.exp (-1) < 0))] with m hm0 hm_gt
  rw [exp_lambertW_eq_div hm_gt.le hm0]
  field_simp [mt (Real.lambertW_eq_zero_iff hm_gt.le).mp hm0]
/-- **Entry V.17 (principal branch with `g(0) = 1 / 4`)**: Legendre pair on `(exp (-1), ∞)`. -/
theorem isLegendrePairOn_half_sq_mul_log_sub_half_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ (x ^ 2 / 2) * (Real.log x - 1 / 2))
      (fun m : ℝ ↦ if m = 0 then 1 / 4 else
        (m ^ 2 / 4) * (2 * Real.lambertW m + 1) / (Real.lambertW m) ^ 2)
      (Ioi (Real.exp (-1))) (Ioi (-Real.exp (-1))) :=
  extend_legendre_pair_at_zero (f' := fun x : ℝ ↦ x * Real.log x)
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num))
    (neg_lt_zero.mpr (Real.exp_pos _)) (hasDerivAt_half_sq_mul_log_sub_half one_ne_zero)
    (by simp) (by norm_num) isLegendrePairOn_half_sq_mul_log_sub_half_Ioi_ne_one
/-- **Entry V.17 (principal branch, variational)**: `IsConvexLegendreOn` on `(exp (-1), ∞)`. -/
theorem isConvexLegendreOn_half_sq_mul_log_sub_half_Ioi :
    IsConvexLegendreOn (fun x : ℝ ↦ (x ^ 2 / 2) * (Real.log x - 1 / 2))
      (fun m : ℝ ↦ if m = 0 then 1 / 4 else
        (m ^ 2 / 4) * (2 * Real.lambertW m + 1) / (Real.lambertW m) ^ 2)
      (Ioi (Real.exp (-1))) (Ioi (-Real.exp (-1))) :=
  isLegendrePairOn_half_sq_mul_log_sub_half_Ioi.isConvexLegendreOn
    ⟨1, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)⟩
    (convexOn_of_hasDerivAt_deriv_pos (convex_Ioi _) isOpen_Ioi
      (fun _ hx ↦ hasDerivAt_half_sq_mul_log_sub_half (lt_trans (Real.exp_pos _) hx).ne')
      (fun _ hx ↦ hasDerivAt_id_mul_log (lt_trans (Real.exp_pos _) hx).ne') fun x hx ↦ by
        have hlog : -1 < Real.log x := by
          rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos _) (mem_Ioi.mp hx)
        linarith)

/-! ### Entry V.18: `x * log x - x + x ^ 2 / 2` -/

private lemma hasDerivAt_mul_log_sub_self_add_half_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t - t + t ^ 2 / 2) (Real.log x + x) x :=
  ((((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)).sub (hasDerivAt_id' x)).add
    (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))).congr_deriv
      (by field_simp [hx]; ring)
private lemma log_lambertW_exp_eq (m : ℝ) :
    Real.log (Real.lambertW (Real.exp m)) = m - Real.lambertW (Real.exp m) := by
  have hem : -Real.exp (-1) ≤ Real.exp m := by linarith [Real.exp_pos (-1), Real.exp_pos m]
  have hlog := Real.log_mul (Real.lambertW_pos (Real.exp_pos m)).ne'
    (Real.exp_ne_zero (Real.lambertW (Real.exp m)))
  rw [Real.lambertW_mul_exp hem, Real.log_exp, Real.log_exp] at hlog; linarith

/-- **Entry V.18**: Legendre pair for `x ↦ x * Real.log x - x + x ^ 2 / 2` on `(0, ∞)`. -/
theorem isLegendrePairOn_mul_log_sub_self_add_half_sq :
    IsLegendrePairOn (fun x : ℝ ↦ x * Real.log x - x + x ^ 2 / 2)
      (fun m : ℝ ↦ (Real.lambertW (Real.exp m)) ^ 2 / 2 + Real.lambertW (Real.exp m))
      (Ioi 0) univ :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ Real.log x + x) (xInv := fun m : ℝ ↦ Real.lambertW (Real.exp m))
    (fun _ hx ↦ hasDerivAt_mul_log_sub_self_add_half_sq hx.ne')
    (fun _ _ ↦ mem_univ _) (fun m _ ↦ Real.lambertW_pos (Real.exp_pos m))
    (fun x hx ↦ by
      rw [Real.exp_add, Real.exp_log hx]
      exact Real.lambertW_mul_exp_self (w := x) (by linarith [mem_Ioi.mp hx]))
    (fun m _ ↦ by rw [log_lambertW_exp_eq]; ring) (fun m _ ↦ by rw [log_lambertW_exp_eq]; ring)
/-- **Entry V.18 (variational)**: `IsConvexLegendreOn` for `x * log x - x + x ^ 2 / 2`. -/
theorem isConvexLegendreOn_mul_log_sub_self_add_half_sq :
    IsConvexLegendreOn (fun x : ℝ ↦ x * Real.log x - x + x ^ 2 / 2)
      (fun m : ℝ ↦ (Real.lambertW (Real.exp m)) ^ 2 / 2 + Real.lambertW (Real.exp m))
      (Ioi 0) univ :=
  isLegendrePairOn_mul_log_sub_self_add_half_sq.isConvexLegendreOn ⟨1, zero_lt_one⟩
    (convexOn_of_hasDerivAt_deriv_pos (convex_Ioi 0) isOpen_Ioi
      (fun _ hx ↦ hasDerivAt_mul_log_sub_self_add_half_sq hx.ne')
      (fun _ hx ↦ (Real.hasDerivAt_log hx.ne').add (hasDerivAt_id' _))
      (fun _ hx ↦ by rw [mem_Ioi] at hx; positivity))
/-! ### Entry V.19: `exp x + x ^ 2 / 2` -/
private lemma hasDerivAt_exp_add_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t + t ^ 2 / 2) (Real.exp x + x) x :=
  (Real.hasDerivAt_exp x).add (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
private lemma exp_sub_lambertW_exp_eq (m : ℝ) :
    Real.exp (m - Real.lambertW (Real.exp m)) = Real.lambertW (Real.exp m) := by
  have hem : -Real.exp (-1) ≤ Real.exp m := by linarith [Real.exp_pos (-1), Real.exp_pos m]
  rw [Real.exp_sub, div_eq_iff (Real.exp_ne_zero _)]; exact (Real.lambertW_mul_exp hem).symm
/-- **Entry V.19**: Legendre pair for `x ↦ Real.exp x + x ^ 2 / 2` on `ℝ` onto `ℝ`. -/
theorem isLegendrePairOn_exp_add_half_sq :
    IsLegendrePairOn (fun x : ℝ ↦ Real.exp x + x ^ 2 / 2)
      (fun m : ℝ ↦ (1 / 2) * (m ^ 2 - (Real.lambertW (Real.exp m)) ^ 2 -
        2 * Real.lambertW (Real.exp m))) univ univ :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ Real.exp x + x) (xInv := fun m : ℝ ↦ m - Real.lambertW (Real.exp m))
    (fun x _ ↦ hasDerivAt_exp_add_half_sq x) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ by
      rw [show Real.exp (Real.exp x + x) = Real.exp x * Real.exp (Real.exp x) by
        rw [Real.exp_add, mul_comm], Real.lambertW_mul_exp_self (by linarith [Real.exp_pos x])]
      ring)
    (fun m _ ↦ by rw [exp_sub_lambertW_exp_eq]; ring)
    (fun m _ ↦ by rw [exp_sub_lambertW_exp_eq]; ring)
/-- **Entry V.19 (variational)**: `IsConvexLegendreOn` for `x ↦ Real.exp x + x ^ 2 / 2` on `ℝ`. -/
theorem isConvexLegendreOn_exp_add_half_sq :
    IsConvexLegendreOn (fun x : ℝ ↦ Real.exp x + x ^ 2 / 2)
      (fun m : ℝ ↦ (1 / 2) * (m ^ 2 - (Real.lambertW (Real.exp m)) ^ 2 -
        2 * Real.lambertW (Real.exp m))) univ univ := by
  have h2 : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    convert (Even.convexOn_pow (by decide) : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1; ext x; ring
  exact isLegendrePairOn_exp_add_half_sq.isConvexLegendreOn univ_nonempty
    (strictConvexOn_exp.add_convexOn h2).convexOn
/-! ### Entry V.20: `(x - 1) * exp x` -/
private lemma hasDerivAt_sub_one_mul_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t) (x * Real.exp x) x :=
  (((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
private lemma hasDerivAt_id_mul_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((x + 1) * Real.exp x) x :=
  ((hasDerivAt_id' x).mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
private lemma isLegendrePairOn_sub_one_mul_exp_branch (W : ℝ → ℝ) (U V : Set ℝ)
    (hmaps : ∀ x ∈ U, x * Real.exp x ∈ V) (hinv_maps : ∀ m ∈ V, W m ∈ U)
    (hleft : ∀ x ∈ U, W (x * Real.exp x) = x) (hright : ∀ m ∈ V, W m * Real.exp (W m) = m)
    (hW_ne : ∀ m ∈ V, W m ≠ 0) :
    IsLegendrePairOn (fun x : ℝ ↦ (x - 1) * Real.exp x)
      (fun m : ℝ ↦ m * (W m - 1 + (W m)⁻¹)) U V :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x : ℝ ↦ x * Real.exp x) (xInv := W)
    (fun x _ ↦ hasDerivAt_sub_one_mul_exp x) hmaps hinv_maps hleft hright
    (fun _ hm ↦ by
      have hexp : Real.exp (W _) = _ / W _ :=
        eq_div_of_mul_eq (hW_ne _ hm) (by rw [mul_comm, hright _ hm])
      rw [hexp]; field_simp [hW_ne _ hm]; ring)

/-- **Entry V.20 (lower branch)**: Legendre pair for `(x - 1) * exp x` on `(-∞, -1)`. -/
theorem isLegendrePairOn_sub_one_mul_exp_Iio :
    IsLegendrePairOn (fun x : ℝ ↦ (x - 1) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertWm1 m - 1 + (Real.lambertWm1 m)⁻¹))
      (Iio (-1)) (Ioo (-Real.exp (-1)) 0) :=
  isLegendrePairOn_sub_one_mul_exp_branch Real.lambertWm1 _ _
    (fun x hx ↦ ⟨neg_exp_neg_one_lt_mul_exp_of_ne (mem_Iio.mp hx).ne,
      mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hx]) (Real.exp_pos x)⟩)
    (fun _ hm ↦ Real.lambertWm1_lt_neg_one hm) (fun _ hx ↦ Real.lambertWm1_mul_exp_self hx.le)
    (fun _ hm ↦ Real.lambertWm1_mul_exp (Ioo_subset_Ico_self hm))
    (fun _ hm ↦ Real.lambertWm1_ne_zero (Ioo_subset_Ico_self hm))
/-- **Entry V.20 (lower branch, variational)**: `IsConcaveLegendreOn` on `(-∞, -1)`. -/
theorem isConcaveLegendreOn_sub_one_mul_exp_Iio :
    IsConcaveLegendreOn (fun x : ℝ ↦ (x - 1) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertWm1 m - 1 + (Real.lambertWm1 m)⁻¹))
      (Iio (-1)) (Ioo (-Real.exp (-1)) 0) :=
  isLegendrePairOn_sub_one_mul_exp_Iio.isConcaveLegendreOn ⟨-2, by norm_num⟩
    (concaveOn_of_hasDerivAt_deriv_neg (convex_Iio (-1)) isOpen_Iio
      (fun x _ ↦ hasDerivAt_sub_one_mul_exp x) (fun x _ ↦ hasDerivAt_id_mul_exp x)
      (fun x hx ↦ mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hx]) (Real.exp_pos x)))
/-- **Entry V.20 (lower branch antiderivative)**: derivative of dual equals `Real.lambertWm1`. -/
theorem hasDerivAt_dual_sub_one_mul_exp_Iio {m : ℝ} (hm : m ∈ Ioo (-Real.exp (-1)) 0) :
    HasDerivAt (fun t : ℝ ↦ t * (Real.lambertWm1 t - 1 + (Real.lambertWm1 t)⁻¹))
      (Real.lambertWm1 m) m := by
  simpa only [one_div] using Real.hasDerivAt_mul_lambertWm1_sub_one_add_inv hm
/-- **Entry V.20 (principal branch, `m ≠ 0`)**: Legendre pair on `(-1, 0) ∪ (0, ∞)`. -/
theorem isLegendrePairOn_sub_one_mul_exp_Ioi_ne_zero :
    IsLegendrePairOn (fun x : ℝ ↦ (x - 1) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertW m - 1 + (Real.lambertW m)⁻¹))
      (Ioo (-1) 0 ∪ Ioi 0) (Ioo (-Real.exp (-1)) 0 ∪ Ioi 0) :=
  isLegendrePairOn_sub_one_mul_exp_branch Real.lambertW _ _
    (fun _ hx ↦ mul_exp_mem_Ioo_union_Ioi hx) (fun _ hm ↦ lambertW_mem_Ioo_union_Ioi hm)
    (fun _ hx ↦ lambertW_mul_exp_self_of_mem hx)
    (fun _ hm ↦ Real.lambertW_mul_exp (lambertW_branch_mem hm).1)
    (fun _ hm ↦ let ⟨h1, h2⟩ := lambertW_branch_mem hm; mt (Real.lambertW_eq_zero_iff h1).mp h2)
/-- **Entry V.20 (principal branch antiderivative)**: derivative of dual equals `Real.lambertW`. -/
theorem hasDerivAt_dual_sub_one_mul_exp_Ioi_ne_zero {m : ℝ}
    (hm : m ∈ Ioo (-Real.exp (-1)) 0 ∪ Ioi 0) :
    HasDerivAt (fun t : ℝ ↦ t * (Real.lambertW t - 1 + (Real.lambertW t)⁻¹))
      (Real.lambertW m) m := by
  rcases hm with hm | hm
  · simpa only [one_div] using Real.hasDerivAt_mul_lambertW_sub_one_add_inv hm.1 hm.2.ne
  · simpa only [one_div] using Real.hasDerivAt_mul_lambertW_sub_one_add_inv
      (lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) hm) hm.ne'
/-- **Entry V.20 (principal branch with `g(0) = 1`)**: Legendre pair on `(-1, ∞)`. -/
theorem isLegendrePairOn_sub_one_mul_exp_Ioi :
    IsLegendrePairOn (fun x : ℝ ↦ (x - 1) * Real.exp x)
      (fun m : ℝ ↦ if m = 0 then 1 else m * (Real.lambertW m - 1 + (Real.lambertW m)⁻¹))
      (Ioi (-1)) (Ioi (-Real.exp (-1))) :=
  extend_legendre_pair_at_zero (f' := fun x : ℝ ↦ x * Real.exp x)
    (by norm_num) (neg_lt_zero.mpr (Real.exp_pos _)) (hasDerivAt_sub_one_mul_exp 0)
    (by simp) (by norm_num) isLegendrePairOn_sub_one_mul_exp_Ioi_ne_zero
/-- **Entry V.20 (principal branch, variational)**: `IsConvexLegendreOn` on `(-1, ∞)`. -/
theorem isConvexLegendreOn_sub_one_mul_exp_Ioi :
    IsConvexLegendreOn (fun x : ℝ ↦ (x - 1) * Real.exp x)
      (fun m : ℝ ↦ if m = 0 then 1 else m * (Real.lambertW m - 1 + (Real.lambertW m)⁻¹))
      (Ioi (-1)) (Ioi (-Real.exp (-1))) :=
  isLegendrePairOn_sub_one_mul_exp_Ioi.isConvexLegendreOn ⟨0, by norm_num⟩
    (convexOn_of_hasDerivAt_deriv_pos (convex_Ioi (-1)) isOpen_Ioi
      (fun x _ ↦ hasDerivAt_sub_one_mul_exp x) (fun x _ ↦ hasDerivAt_id_mul_exp x)
      (fun x hx ↦ mul_pos (by linarith [mem_Ioi.mp hx]) (Real.exp_pos x)))

/-! ### Entry V.21: `(x + a) * exp x` -/

private lemma hasDerivAt_add_const_mul_exp (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t + a) * Real.exp t) ((x + a + 1) * Real.exp x) x :=
  (((hasDerivAt_id' x).add_const a).mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
private lemma hasDerivAt_add_const_add_one_mul_exp (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t + a + 1) * Real.exp t) ((x + a + 2) * Real.exp x) x :=
  (((hasDerivAt_add_const_mul_exp a x).add (Real.hasDerivAt_exp x)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring)
private lemma mul_exp_add_one_eq (a x : ℝ) :
    ((x + a + 1) * Real.exp x) * Real.exp (a + 1) = (x + a + 1) * Real.exp (x + a + 1) := by
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma lambert_exp_sub_add_one_eq {a m w : ℝ} (hw : w * Real.exp w = m * Real.exp (a + 1)) :
    w * Real.exp (w - a - 1) = m := by
  rw [show w - a - 1 = w - (a + 1) by ring, Real.exp_sub, ← mul_div_assoc, hw,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
private lemma neg_exp_neg_add_two_lt_iff (a m : ℝ) :
    -Real.exp (-1) < m * Real.exp (a + 1) ↔ -Real.exp (-(a + 2)) < m := by
  have heq : Real.exp (-(a + 2)) = Real.exp (-1) / Real.exp (a + 1) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [heq, ← neg_div, ← div_lt_iff₀ (Real.exp_pos (a + 1))]
private lemma mul_exp_add_one_mem_Ioo_iff (a m : ℝ) :
    m * Real.exp (a + 1) ∈ Ioo (-Real.exp (-1)) 0 ↔ m ∈ Ioo (-Real.exp (-(a + 2))) 0 := by
  have he : 0 < Real.exp (a + 1) := Real.exp_pos (a + 1)
  rw [mem_Ioo, mem_Ioo, neg_exp_neg_add_two_lt_iff, mul_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim (fun h ↦ absurd h.2 (not_lt.mpr he.le)) (fun h ↦ h.1)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr ⟨h2, he⟩⟩⟩
private lemma isLegendrePairOn_add_const_mul_exp_branch (a : ℝ) (W : ℝ → ℝ) (U V : Set ℝ)
    (hmaps : ∀ x ∈ U, (x + a + 1) * Real.exp x ∈ V)
    (hinv_maps : ∀ m ∈ V, W (m * Real.exp (a + 1)) - a - 1 ∈ U)
    (hleft : ∀ x ∈ U, W ((x + a + 1) * Real.exp (x + a + 1)) = x + a + 1)
    (hright : ∀ m ∈ V, W (m * Real.exp (a + 1)) * Real.exp (W (m * Real.exp (a + 1))) =
      m * Real.exp (a + 1)) :
    IsLegendrePairOn (fun x : ℝ ↦ (x + a) * Real.exp x)
      (fun m : ℝ ↦ m * (W (m * Real.exp (a + 1)) - a - 2) +
        Real.exp (W (m * Real.exp (a + 1)) - a - 1)) U V :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x : ℝ ↦ (x + a + 1) * Real.exp x)
    (xInv := fun m : ℝ ↦ W (m * Real.exp (a + 1)) - a - 1)
    (fun x _ ↦ hasDerivAt_add_const_mul_exp a x) hmaps hinv_maps
    (fun x hx ↦ by rw [mul_exp_add_one_eq, hleft x hx]; ring)
    (fun m hm ↦ by convert lambert_exp_sub_add_one_eq (hright m hm) using 2; ring)
    (fun m hm ↦ by
      have hexp := lambert_exp_sub_add_one_eq (hright m hm); set w := W (m * Real.exp (a + 1))
      rw [show w - a - 1 + a = w - 1 by ring]; linear_combination hexp)

/-- **Entry V.21 (lower branch)**: Legendre pair for `(x + a) * exp x` on `(-∞, -a - 2)`. -/
theorem isLegendrePairOn_add_const_mul_exp_Iio (a : ℝ) :
    IsLegendrePairOn (fun x : ℝ ↦ (x + a) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertWm1 (m * Real.exp (a + 1)) - a - 2) +
        Real.exp (Real.lambertWm1 (m * Real.exp (a + 1)) - a - 1))
      (Iio (-a - 2)) (Ioo (-Real.exp (-(a + 2))) 0) :=
  isLegendrePairOn_add_const_mul_exp_branch a Real.lambertWm1 _ _
    (fun _ hx ↦ (mul_exp_add_one_mem_Ioo_iff a _).mp <| by
      rw [mul_exp_add_one_eq]
      exact ⟨neg_exp_neg_one_lt_mul_exp_of_ne (by linarith [mem_Iio.mp hx]),
        mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hx]) (Real.exp_pos _)⟩)
    (fun _ hm ↦ by
      have := Real.lambertWm1_lt_neg_one ((mul_exp_add_one_mem_Ioo_iff a _).mpr hm)
      rw [mem_Iio]; linarith)
    (fun _ hx ↦ Real.lambertWm1_mul_exp_self (by linarith [mem_Iio.mp hx]))
    (fun _ hm ↦ Real.lambertWm1_mul_exp
      (Ioo_subset_Ico_self ((mul_exp_add_one_mem_Ioo_iff a _).mpr hm)))
/-- **Entry V.21 (lower branch, variational)**: `IsConcaveLegendreOn` on `(-∞, -a - 2)`. -/
theorem isConcaveLegendreOn_add_const_mul_exp_Iio (a : ℝ) :
    IsConcaveLegendreOn (fun x : ℝ ↦ (x + a) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertWm1 (m * Real.exp (a + 1)) - a - 2) +
        Real.exp (Real.lambertWm1 (m * Real.exp (a + 1)) - a - 1))
      (Iio (-a - 2)) (Ioo (-Real.exp (-(a + 2))) 0) :=
  (isLegendrePairOn_add_const_mul_exp_Iio a).isConcaveLegendreOn
    ⟨-a - 3, show -a - 3 < -a - 2 by linarith⟩
    (concaveOn_of_hasDerivAt_deriv_neg (convex_Iio _) isOpen_Iio
      (fun x _ ↦ hasDerivAt_add_const_mul_exp a x)
      (fun x _ ↦ hasDerivAt_add_const_add_one_mul_exp a x)
      (fun x hx ↦ mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hx]) (Real.exp_pos x)))
/-- **Entry V.21 (principal branch)**: Legendre pair for `(x + a) * exp x` on `(-a - 2, ∞)`. -/
theorem isLegendrePairOn_add_const_mul_exp_Ioi (a : ℝ) :
    IsLegendrePairOn (fun x : ℝ ↦ (x + a) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertW (m * Real.exp (a + 1)) - a - 2) +
        Real.exp (Real.lambertW (m * Real.exp (a + 1)) - a - 1))
      (Ioi (-a - 2)) (Ioi (-Real.exp (-(a + 2)))) :=
  isLegendrePairOn_add_const_mul_exp_branch a Real.lambertW _ _
    (fun _ hx ↦ (neg_exp_neg_add_two_lt_iff a _).mp <| by
      rw [mul_exp_add_one_eq]; exact neg_exp_neg_one_lt_mul_exp_of_ne (by linarith [mem_Ioi.mp hx]))
    (fun _ hm ↦ by
      have := Real.lambertW_neg_one_lt ((neg_exp_neg_add_two_lt_iff a _).mpr hm)
      rw [mem_Ioi]; linarith)
    (fun _ hx ↦ Real.lambertW_mul_exp_self (by linarith [mem_Ioi.mp hx]))
    (fun _ hm ↦ Real.lambertW_mul_exp ((neg_exp_neg_add_two_lt_iff a _).mpr hm).le)
/-- **Entry V.21 (principal branch, variational)**: `IsConvexLegendreOn` on `(-a - 2, ∞)`. -/
theorem isConvexLegendreOn_add_const_mul_exp_Ioi (a : ℝ) :
    IsConvexLegendreOn (fun x : ℝ ↦ (x + a) * Real.exp x)
      (fun m : ℝ ↦ m * (Real.lambertW (m * Real.exp (a + 1)) - a - 2) +
        Real.exp (Real.lambertW (m * Real.exp (a + 1)) - a - 1))
      (Ioi (-a - 2)) (Ioi (-Real.exp (-(a + 2)))) :=
  (isLegendrePairOn_add_const_mul_exp_Ioi a).isConvexLegendreOn
    ⟨-a - 1, show -a - 2 < -a - 1 by linarith⟩
    (convexOn_of_hasDerivAt_deriv_pos (convex_Ioi _) isOpen_Ioi
      (fun x _ ↦ hasDerivAt_add_const_mul_exp a x)
      (fun x _ ↦ hasDerivAt_add_const_add_one_mul_exp a x)
      (fun x hx ↦ mul_pos (by linarith [mem_Ioi.mp hx]) (Real.exp_pos x)))

/-! ### Entries V.22–V.23: Lower and Upper Incomplete Gamma Functions -/

/-- Principal-branch Legendre dual of `γ(r, x)` (`1 < r`) on `(0, ((r - 1) / exp 1) ^ (r - 1))`. -/
def lowerIncompleteGammaDualW0 (r m : ℝ) : ℝ :=
  (1 - r) * m * Real.lambertW (m ^ ((1 : ℝ) / (r - 1)) / (1 - r)) -
    TauCeti.lowerIncompleteGamma r ((1 - r) * Real.lambertW (m ^ ((1 : ℝ) / (r - 1)) / (1 - r)))
/-- Lower-branch Legendre dual of `γ(r, x)` (`1 < r`) on `(0, ((r - 1) / exp 1) ^ (r - 1))`. -/
def lowerIncompleteGammaDualWm1 (r m : ℝ) : ℝ :=
  (1 - r) * m * Real.lambertWm1 (m ^ ((1 : ℝ) / (r - 1)) / (1 - r)) -
    TauCeti.lowerIncompleteGamma r ((1 - r) * Real.lambertWm1 (m ^ ((1 : ℝ) / (r - 1)) / (1 - r)))

private lemma rpow_mul_exp_neg_rpow_inv {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    (x ^ (r - 1) * Real.exp (-x)) ^ ((1 : ℝ) / (r - 1)) / (1 - r) =
      (x / (1 - r)) * Real.exp (x / (1 - r)) := by
  have hp_ne : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _), ← Real.rpow_mul hx.le,
    mul_one_div_cancel hp_ne, Real.rpow_one, ← Real.exp_mul,
    show -x * (1 / (r - 1)) = x / (1 - r) by field_simp [hp_ne, (sub_neg.mpr hr).ne]; ring]; ring
private lemma rpow_sub_one_lambert_eq {r m w : ℝ} (hr : 1 < r) (hm : 0 < m) (hw : w < 0)
    (hwe : w * Real.exp w = m ^ ((1 : ℝ) / (r - 1)) / (1 - r)) :
    ((1 - r) * w) ^ (r - 1) * Real.exp (-((1 - r) * w)) = m := by
  have h1rw : (1 - r) * w * Real.exp w = m ^ ((1 : ℝ) / (r - 1)) := by
    rw [mul_assoc, hwe, mul_div_cancel₀ _ (sub_neg.mpr hr).ne]
  have hpow := congrArg (fun t : ℝ ↦ t ^ (r - 1)) h1rw
  rwa [Real.mul_rpow (mul_pos_of_neg_of_neg (sub_neg.mpr hr) hw).le (Real.exp_nonneg _),
    ← Real.exp_mul, ← Real.rpow_mul hm.le, one_div_mul_cancel (sub_pos.mpr hr).ne', Real.rpow_one,
    show w * (r - 1) = -((1 - r) * w) by ring] at hpow
private lemma gamma_arg_mem_Ioo_iff {r m : ℝ} (hr : 1 < r) (hm_pos : 0 < m) :
    m ^ ((1 : ℝ) / (r - 1)) / (1 - r) ∈ Ioo (-Real.exp (-1)) 0 ↔
      m ∈ Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1)) := by
  have hp : 0 < r - 1 := sub_pos.mpr hr; have hp_ne : r - 1 ≠ 0 := hp.ne'
  have hm_rpow_pos : 0 < m ^ ((1 : ℝ) / (r - 1)) := Real.rpow_pos_of_pos hm_pos _
  have hrew : m ^ ((1 : ℝ) / (r - 1)) / (1 - r) = -(m ^ ((1 : ℝ) / (r - 1)) / (r - 1)) := by
    field_simp [(sub_neg.mpr hr).ne, hp_ne]; ring
  rw [mem_Ioo, mem_Ioo, hrew, neg_lt_neg_iff, Real.exp_neg, div_lt_iff₀ hp, inv_mul_eq_div]
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨hm_pos, ?_⟩,
    fun ⟨_, hm_lt⟩ ↦ ⟨?_, neg_lt_zero.mpr (div_pos hm_rpow_pos hp)⟩⟩
  · have hrp := Real.rpow_lt_rpow hm_rpow_pos.le h1 hp
    rwa [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hp_ne, Real.rpow_one] at hrp
  · have hrp := Real.rpow_lt_rpow hm_pos.le hm_lt (one_div_pos.mpr hp)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_ne, Real.rpow_one] at hrp
private lemma hasDerivAt_rpow_mul_exp_neg (r x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-t))
      (((r - 1) - x) * x ^ (r - 2) * Real.exp (-x)) x := by
  refine ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hx.ne')).mul
    (by simpa using (hasDerivAt_neg x).exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x)).congr_deriv ?_
  have hpow : x ^ (r - 1) = x ^ (r - 2) * x := by
    rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  rw [show r - 1 - 1 = r - 2 by ring, hpow]; ring
private lemma isLegendrePairOn_lowerIncompleteGamma_branch {r : ℝ} (hr : 1 < r)
    (W : ℝ → ℝ) (U : Set ℝ) (hpos : ∀ x ∈ U, 0 < x)
    (hmaps : ∀ x ∈ U, (x / (1 - r)) * Real.exp (x / (1 - r)) ∈ Ioo (-Real.exp (-1)) 0)
    (hinv_maps : ∀ u ∈ Ioo (-Real.exp (-1)) 0, (1 - r) * W u ∈ U)
    (hleft : ∀ x ∈ U, W ((x / (1 - r)) * Real.exp (x / (1 - r))) = x / (1 - r))
    (hright_neg : ∀ u ∈ Ioo (-Real.exp (-1)) 0, W u < 0)
    (hright_eq : ∀ u ∈ Ioo (-Real.exp (-1)) 0, W u * Real.exp (W u) = u) :
    IsLegendrePairOn (TauCeti.lowerIncompleteGamma r)
      (fun m : ℝ ↦ (1 - r) * m * W (m ^ ((1 : ℝ) / (r - 1)) / (1 - r)) -
        TauCeti.lowerIncompleteGamma r ((1 - r) * W (m ^ ((1 : ℝ) / (r - 1)) / (1 - r))))
      U (Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1))) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-x))
    (xInv := fun m : ℝ ↦ (1 - r) * W (m ^ ((1 : ℝ) / (r - 1)) / (1 - r)))
    (fun _ hx ↦ TauCeti.hasDerivAt_lowerIncompleteGamma (zero_lt_one.trans hr) (hpos _ hx))
    (fun x hx ↦ (gamma_arg_mem_Ioo_iff hr
      (mul_pos (Real.rpow_pos_of_pos (hpos _ hx) _) (Real.exp_pos _))).mp <| by
      rw [rpow_mul_exp_neg_rpow_inv hr (hpos _ hx)]; exact hmaps _ hx)
    (fun _ hm ↦ hinv_maps _ ((gamma_arg_mem_Ioo_iff hr hm.1).mpr hm))
    (fun x hx ↦ by
      rw [rpow_mul_exp_neg_rpow_inv hr (hpos _ hx), hleft _ hx]; field_simp [(sub_neg.mpr hr).ne])
    (fun _ hm ↦ let hu := (gamma_arg_mem_Ioo_iff hr hm.1).mpr hm
      rpow_sub_one_lambert_eq hr hm.1 (hright_neg _ hu) (hright_eq _ hu)) (fun _ _ ↦ by ring)

/-- **Entry V.22 (lower branch `0 < x < r - 1`)**: Legendre pair for `γ(r, x)` (`1 < r`). -/
theorem isLegendrePairOn_lowerIncompleteGamma_Ioo {r : ℝ} (hr : 1 < r) :
    IsLegendrePairOn (TauCeti.lowerIncompleteGamma r) (lowerIncompleteGammaDualW0 r)
      (Ioo 0 (r - 1)) (Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1))) := by
  have h1r_neg : 1 - r < 0 := sub_neg.mpr hr
  exact isLegendrePairOn_lowerIncompleteGamma_branch hr Real.lambertW (Ioo 0 (r - 1))
    (fun _ hx ↦ hx.1)
    (fun x hx ↦ ⟨neg_exp_neg_one_lt_mul_exp_of_ne
        ((lt_div_iff_of_neg h1r_neg).mpr (by linarith [hx.2])).ne',
      mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hx.1 h1r_neg) (Real.exp_pos _)⟩)
    (fun _ hu ↦ ⟨mul_pos_of_neg_of_neg h1r_neg (lambertW_lt_zero_of_neg hu.1.le hu.2),
      by nlinarith [Real.lambertW_neg_one_lt hu.1]⟩)
    (fun _ hx ↦ Real.lambertW_mul_exp_self ((le_div_iff_of_neg h1r_neg).mpr (by linarith [hx.2])))
    (fun _ hu ↦ lambertW_lt_zero_of_neg hu.1.le hu.2) (fun _ hu ↦ Real.lambertW_mul_exp hu.1.le)
private lemma convexOn_lowerIncompleteGamma_Ioo {r : ℝ} (hr : 1 < r) :
    ConvexOn ℝ (Ioo 0 (r - 1)) (TauCeti.lowerIncompleteGamma r) :=
  convexOn_of_hasDerivAt_deriv_pos (convex_Ioo _ _) isOpen_Ioo
    (fun _ hx ↦ TauCeti.hasDerivAt_lowerIncompleteGamma (zero_lt_one.trans hr) hx.1)
    (fun _ hx ↦ hasDerivAt_rpow_mul_exp_neg r _ hx.1)
    fun _ hx ↦ mul_pos (mul_pos (sub_pos.mpr hx.2) (Real.rpow_pos_of_pos hx.1 _)) (Real.exp_pos _)
/-- **Entry V.22 (lower branch, variational)**: `IsConvexLegendreOn` on `(0, r - 1)`. -/
theorem isConvexLegendreOn_lowerIncompleteGamma_Ioo {r : ℝ} (hr : 1 < r) :
    IsConvexLegendreOn (TauCeti.lowerIncompleteGamma r) (lowerIncompleteGammaDualW0 r)
      (Ioo 0 (r - 1)) (Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1))) :=
  (isLegendrePairOn_lowerIncompleteGamma_Ioo hr).isConvexLegendreOn
    ⟨(r - 1) / 2, half_pos (sub_pos.mpr hr), half_lt_self (sub_pos.mpr hr)⟩
    (convexOn_lowerIncompleteGamma_Ioo hr)
/-- **Entry V.22 (upper branch `r - 1 < x`)**: Legendre pair for `γ(r, x)` (`1 < r`). -/
theorem isLegendrePairOn_lowerIncompleteGamma_Ioi {r : ℝ} (hr : 1 < r) :
    IsLegendrePairOn (TauCeti.lowerIncompleteGamma r) (lowerIncompleteGammaDualWm1 r)
      (Ioi (r - 1)) (Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1))) := by
  have hp : 0 < r - 1 := sub_pos.mpr hr; have h1r_neg : 1 - r < 0 := sub_neg.mpr hr
  exact isLegendrePairOn_lowerIncompleteGamma_branch hr Real.lambertWm1 (Ioi (r - 1))
    (fun _ hx ↦ lt_trans hp hx)
    (fun x hx ↦ ⟨neg_exp_neg_one_lt_mul_exp_of_ne
        ((div_lt_iff_of_neg h1r_neg).mpr (by linarith [mem_Ioi.mp hx])).ne,
      mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (lt_trans hp hx) h1r_neg) (Real.exp_pos _)⟩)
    (fun _ hu ↦ by have := Real.lambertWm1_lt_neg_one hu; rw [mem_Ioi]; nlinarith)
    (fun _ hx ↦ Real.lambertWm1_mul_exp_self
      ((div_le_iff_of_neg h1r_neg).mpr (by linarith [mem_Ioi.mp hx])))
    (fun _ hu ↦ by linarith [Real.lambertWm1_lt_neg_one hu])
    (fun _ hu ↦ Real.lambertWm1_mul_exp (Ioo_subset_Ico_self hu))
private lemma concaveOn_lowerIncompleteGamma_Ioi {r : ℝ} (hr : 1 < r) :
    ConcaveOn ℝ (Ioi (r - 1)) (TauCeti.lowerIncompleteGamma r) :=
  concaveOn_of_hasDerivAt_deriv_neg (convex_Ioi (r - 1)) isOpen_Ioi
    (fun _ hx ↦ TauCeti.hasDerivAt_lowerIncompleteGamma (zero_lt_one.trans hr)
      (lt_trans (sub_pos.mpr hr) hx))
    (fun _ hx ↦ hasDerivAt_rpow_mul_exp_neg r _ (lt_trans (sub_pos.mpr hr) hx))
    fun _ hx ↦ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (mem_Ioi.mp hx))
      (Real.rpow_pos_of_pos (lt_trans (sub_pos.mpr hr) hx) _)) (Real.exp_pos _)
/-- **Entry V.22 (upper branch, variational)**: `IsConcaveLegendreOn` on `(r - 1, ∞)`. -/
theorem isConcaveLegendreOn_lowerIncompleteGamma_Ioi {r : ℝ} (hr : 1 < r) :
    IsConcaveLegendreOn (TauCeti.lowerIncompleteGamma r) (lowerIncompleteGammaDualWm1 r)
      (Ioi (r - 1)) (Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1))) :=
  (isLegendrePairOn_lowerIncompleteGamma_Ioi hr).isConcaveLegendreOn
    ⟨r, show r - 1 < r by linarith⟩ (concaveOn_lowerIncompleteGamma_Ioi hr)
private lemma isLegendrePairOn_upperIncompleteGamma_of_lower {r : ℝ} (hr : 1 < r)
    {g : ℝ → ℝ} {U : Set ℝ} (hopen : IsOpen U)
    (h : IsLegendrePairOn (TauCeti.lowerIncompleteGamma r) g U
      (Ioo 0 (((r - 1) / Real.exp 1) ^ (r - 1)))) :
    IsLegendrePairOn (Real.upperIncompleteGamma r) (fun m : ℝ ↦ -g (-m) - Real.Gamma r)
      U (Ioo (-(((r - 1) / Real.exp 1) ^ (r - 1))) 0) := by
  have hpre : Neg.neg ⁻¹' (Ioo (0 : ℝ) (((r - 1) / Real.exp 1) ^ (r - 1))) =
      Ioo (-(((r - 1) / Real.exp 1) ^ (r - 1))) 0 := by
    ext m; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hrefl := h.const_sub_neg_dual (Real.Gamma r); rw [hpre] at hrefl
  exact hrefl.congr_primal hopen fun _ _ ↦
    (Real.upperIncompleteGamma_eq_gamma_sub (zero_lt_one.trans hr) _).symm

/-- **Entry V.23 (lower branch `0 < x < r - 1`)**: Legendre pair for `Γ(r, x)` (`1 < r`). -/
theorem isLegendrePairOn_upperIncompleteGamma_Ioo_reflection {r : ℝ} (hr : 1 < r) :
    IsLegendrePairOn (Real.upperIncompleteGamma r)
      (fun m : ℝ ↦ -lowerIncompleteGammaDualW0 r (-m) - Real.Gamma r)
      (Ioo 0 (r - 1)) (Ioo (-(((r - 1) / Real.exp 1) ^ (r - 1))) 0) :=
  isLegendrePairOn_upperIncompleteGamma_of_lower hr isOpen_Ioo
    (isLegendrePairOn_lowerIncompleteGamma_Ioo hr)
/-- **Entry V.23 (upper branch `r - 1 < x`)**: Legendre pair for `Γ(r, x)` (`1 < r`). -/
theorem isLegendrePairOn_upperIncompleteGamma_Ioi_reflection {r : ℝ} (hr : 1 < r) :
    IsLegendrePairOn (Real.upperIncompleteGamma r)
      (fun m : ℝ ↦ -lowerIncompleteGammaDualWm1 r (-m) - Real.Gamma r)
      (Ioi (r - 1)) (Ioo (-(((r - 1) / Real.exp 1) ^ (r - 1))) 0) :=
  isLegendrePairOn_upperIncompleteGamma_of_lower hr isOpen_Ioi
    (isLegendrePairOn_lowerIncompleteGamma_Ioi hr)
/-- **Entry V.23 (lower branch, variational)**: `IsConcaveLegendreOn` on `(0, r - 1)`. -/
theorem isConcaveLegendreOn_upperIncompleteGamma_Ioo {r : ℝ} (hr : 1 < r) :
    IsConcaveLegendreOn (Real.upperIncompleteGamma r)
      (fun m : ℝ ↦ -lowerIncompleteGammaDualW0 r (-m) - Real.Gamma r)
      (Ioo 0 (r - 1)) (Ioo (-(((r - 1) / Real.exp 1) ^ (r - 1))) 0) :=
  (isLegendrePairOn_upperIncompleteGamma_Ioo_reflection hr).isConcaveLegendreOn
    ⟨(r - 1) / 2, half_pos (sub_pos.mpr hr), half_lt_self (sub_pos.mpr hr)⟩
    (((concaveOn_const (Real.Gamma r) (convex_Ioo 0 (r - 1))).sub
      (convexOn_lowerIncompleteGamma_Ioo hr)).congr fun x _ ↦
        (Real.upperIncompleteGamma_eq_gamma_sub (zero_lt_one.trans hr) x).symm)
/-- **Entry V.23 (upper branch, variational)**: `IsConvexLegendreOn` on `(r - 1, ∞)`. -/
theorem isConvexLegendreOn_upperIncompleteGamma_Ioi {r : ℝ} (hr : 1 < r) :
    IsConvexLegendreOn (Real.upperIncompleteGamma r)
      (fun m : ℝ ↦ -lowerIncompleteGammaDualWm1 r (-m) - Real.Gamma r)
      (Ioi (r - 1)) (Ioo (-(((r - 1) / Real.exp 1) ^ (r - 1))) 0) :=
  (isLegendrePairOn_upperIncompleteGamma_Ioi_reflection hr).isConvexLegendreOn
    ⟨r, show r - 1 < r by linarith⟩
    (((convexOn_const (Real.Gamma r) (convex_Ioi (r - 1))).sub
      (concaveOn_lowerIncompleteGamma_Ioi hr)).congr fun x _ ↦
        (Real.upperIncompleteGamma_eq_gamma_sub (zero_lt_one.trans hr) x).symm)

end Papers.arxiv_2208_05043.LegendreTransform
end
