module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2206_00750.HofstadterNarayana

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Root Distribution of the Generalized Narayana Trinomial $X^d - X^{d - 1} - 1$

This module formalizes Proposition 8.2 of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.narayanaCharPoly`: the generalized Narayana characteristic
  polynomial $X^d - X^{d - 1} - 1 \in \mathbb{Z}[X]$.
- `Papers.arxiv_2206_00750.outsideUnitRoots`: the finset of complex roots of
  `narayanaCharPoly d` strictly outside the closed unit disk ($1 < \|z\|$).
- `Papers.arxiv_2206_00750.narayanaPosRoot`,
  `Papers.arxiv_2206_00750.narayanaPosRoot_mem_outsideUnitRoots`,
  `Papers.arxiv_2206_00750.exists_root_narayanaCharPoly_Ioo`: the positive real root
  $(\mathrm{genNarayanaRoot}\, d)^{-1} \in (1, 2)$ of `narayanaCharPoly d` for $d \ge 2$
  (and in $(1, \infty)$ for $d \ge 1$).
- `Papers.arxiv_2206_00750.exists_nonreal_outsideUnitRoots`,
  `Papers.arxiv_2206_00750.two_le_card_outsideUnitRoots`: Proposition 8.2 (Part 1), proving
  that for every $d \ge 6$ there exists a non-real root in the upper half-plane strictly outside
  the unit disk, and hence at least two distinct roots strictly outside the unit disk.
- `Papers.arxiv_2206_00750.tendsto_card_outsideUnitRoots_div`: Proposition 8.2 (Part 2),
  proving that the proportion of roots strictly outside the unit disk converges to $1 / 3$ as
  $d \to \infty$.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 8, Proposition 8.2
(lines 1143–1158).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Metric Polynomial Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2206_00750

/-! ### Characteristic Trinomial and Root Finsets -/

/-- The characteristic polynomial $X^d - X^{d - 1} - 1 \in \mathbb{Z}[X]$ of the $d$-th
generalized Narayana sequence. -/
noncomputable abbrev narayanaCharPoly (d : ℕ) : ℤ[X] :=
  X ^ d - X ^ (d - 1) - 1

/-- Definitional formula for `narayanaCharPoly`. -/
lemma narayanaCharPoly_def (d : ℕ) : narayanaCharPoly d = X ^ d - X ^ (d - 1) - 1 := rfl

/-- Evaluation of `narayanaCharPoly d` in any commutative ring `R`. -/
lemma aeval_narayanaCharPoly {R : Type*} [CommRing R] (d : ℕ) (z : R) :
    aeval z (narayanaCharPoly d) = z ^ d - z ^ (d - 1) - 1 := by
  simp [narayanaCharPoly_def]

private lemma natDegree_X_pow_sub_one_add_one_lt {d : ℕ} (hd : 1 ≤ d) :
    (X ^ (d - 1) + 1 : ℤ[X]).natDegree < d := by
  refine (natDegree_add_le _ _).trans_lt ?_
  rw [natDegree_X_pow, natDegree_one]
  exact max_lt (by omega) (by omega)

/-- For every $d \ge 1$, `narayanaCharPoly d` is monic. -/
lemma narayanaCharPoly_monic {d : ℕ} (hd : 1 ≤ d) : (narayanaCharPoly d).Monic := by
  rw [narayanaCharPoly_def, sub_sub]
  exact monic_X_pow_sub
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_X_pow_sub_one_add_one_lt hd)))

/-- For every $d \in \mathbb{N}$, `narayanaCharPoly d` is nonzero. -/
lemma narayanaCharPoly_ne_zero (d : ℕ) : narayanaCharPoly d ≠ 0 := by
  cases d with
  | zero => rw [narayanaCharPoly_def]; norm_num
  | succ m => exact (narayanaCharPoly_monic (Nat.succ_pos m)).ne_zero

/-- For every $d \ge 1$, `(narayanaCharPoly d).natDegree = d`. -/
lemma natDegree_narayanaCharPoly {d : ℕ} (hd : 1 ≤ d) : (narayanaCharPoly d).natDegree = d := by
  rw [narayanaCharPoly_def, sub_sub]
  have hnat : (X ^ (d - 1) + 1 : ℤ[X]).natDegree < (X ^ d : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]; exact natDegree_X_pow_sub_one_add_one_lt hd
  rw [natDegree_sub_eq_left_of_natDegree_lt hnat, natDegree_X_pow]

/-- Complex conjugation preserves roots of `narayanaCharPoly d`. -/
lemma aeval_conj_narayanaCharPoly {d : ℕ} {z : ℂ} (hz : aeval z (narayanaCharPoly d) = 0) :
    aeval (starRingEnd ℂ z) (narayanaCharPoly d) = 0 := by
  rw [aeval_narayanaCharPoly] at hz ⊢
  calc (starRingEnd ℂ z) ^ d - (starRingEnd ℂ z) ^ (d - 1) - 1
    _ = starRingEnd ℂ (z ^ d - z ^ (d - 1) - 1) := by simp
    _ = 0 := by rw [hz, map_zero]

/-- The finset of complex roots of `narayanaCharPoly d` strictly outside the closed unit disk. -/
noncomputable def outsideUnitRoots (d : ℕ) : Finset ℂ := by
  classical
  exact ((narayanaCharPoly d).aroots ℂ).toFinset.filter (fun z ↦ 1 < ‖z‖)

@[simp]
lemma mem_outsideUnitRoots {d : ℕ} {z : ℂ} :
    z ∈ outsideUnitRoots d ↔ aeval z (narayanaCharPoly d) = 0 ∧ 1 < ‖z‖ := by
  dsimp only [outsideUnitRoots]
  rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_aroots]
  simp [narayanaCharPoly_ne_zero d]

/-- If $z$ lies in `outsideUnitRoots d`, so does its complex conjugate $\overline{z}$. -/
lemma conj_mem_outsideUnitRoots {d : ℕ} {z : ℂ} (hz : z ∈ outsideUnitRoots d) :
    starRingEnd ℂ z ∈ outsideUnitRoots d := by
  rw [mem_outsideUnitRoots] at hz ⊢
  exact ⟨aeval_conj_narayanaCharPoly hz.1, by simpa using hz.2⟩

private noncomputable def innerUnitRoots (d : ℕ) : Finset ℂ := by
  classical
  exact ((narayanaCharPoly d).aroots ℂ).toFinset.filter (fun z ↦ ‖z‖ < 1)

private lemma mem_innerUnitRoots {d : ℕ} {z : ℂ} :
    z ∈ innerUnitRoots d ↔ aeval z (narayanaCharPoly d) = 0 ∧ ‖z‖ < 1 := by
  dsimp only [innerUnitRoots]
  rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_aroots]
  simp [narayanaCharPoly_ne_zero d]

private lemma conj_mem_innerUnitRoots {d : ℕ} {z : ℂ} (hz : z ∈ innerUnitRoots d) :
    starRingEnd ℂ z ∈ innerUnitRoots d := by
  rw [mem_innerUnitRoots] at hz ⊢
  exact ⟨aeval_conj_narayanaCharPoly hz.1, by simpa using hz.2⟩

private lemma card_outsideUnitRoots_add_innerUnitRoots_le {d : ℕ} (hd : 1 ≤ d) :
    (outsideUnitRoots d).card + (innerUnitRoots d).card ≤ d := by
  have hdisj : Disjoint (outsideUnitRoots d) (innerUnitRoots d) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [mem_outsideUnitRoots] at hz1; rw [mem_innerUnitRoots] at hz2; linarith
  have hsub : outsideUnitRoots d ∪ innerUnitRoots d ⊆ ((narayanaCharPoly d).aroots ℂ).toFinset := by
    intro z hz; rcases Finset.mem_union.mp hz with h | h <;> exact Finset.filter_subset _ _ h
  calc (outsideUnitRoots d).card + (innerUnitRoots d).card
    _ = (outsideUnitRoots d ∪ innerUnitRoots d).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((narayanaCharPoly d).aroots ℂ).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((narayanaCharPoly d).aroots ℂ).card := Multiset.toFinset_card_le _
    _ ≤ ((narayanaCharPoly d).map (algebraMap ℤ ℂ)).natDegree := Polynomial.card_roots' _
    _ ≤ (narayanaCharPoly d).natDegree := Polynomial.natDegree_map_le
    _ = d := natDegree_narayanaCharPoly hd

/-! ### Positive Real Root `narayanaPosRoot` -/

/-- For $d \ge 1$, the unique positive real root $(\mathrm{genNarayanaRoot}\, d)^{-1} > 1$ of
`narayanaCharPoly d` (defaulting to `0` at $d = 0$). -/
noncomputable def narayanaPosRoot (d : ℕ) : ℝ :=
  (genNarayanaRoot d)⁻¹

/-- Definitional formula for `narayanaPosRoot`. -/
lemma narayanaPosRoot_def (d : ℕ) : narayanaPosRoot d = (genNarayanaRoot d)⁻¹ := rfl

/-- For every $d \ge 1$, `1 < narayanaPosRoot d`. -/
lemma one_lt_narayanaPosRoot {d : ℕ} (hd : 1 ≤ d) : 1 < narayanaPosRoot d :=
  one_lt_inv₀ (genNarayanaRoot_pos hd) |>.mpr (genNarayanaRoot_lt_one hd)

/-- For every $d \ge 1$, `narayanaPosRoot d` is a real root of `narayanaCharPoly d`. -/
lemma aeval_narayanaPosRoot {d : ℕ} (hd : 1 ≤ d) :
    aeval (narayanaPosRoot d) (narayanaCharPoly d) = 0 := by
  set α := genNarayanaRoot d
  have hα0 : 0 < α := genNarayanaRoot_pos hd
  have hspec : α ^ d + α = 1 := genNarayanaRoot_spec hd
  have hpow : α ^ d * α⁻¹ ^ (d - 1) = α := by
    calc α ^ d * α⁻¹ ^ (d - 1)
      _ = α * α ^ (d - 1) * α⁻¹ ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
      _ = α * (α * α⁻¹) ^ (d - 1) := by rw [mul_assoc, ← mul_pow]
      _ = α := by rw [mul_inv_cancel₀ hα0.ne', one_pow, mul_one]
  rw [aeval_narayanaCharPoly, narayanaPosRoot_def]
  apply mul_left_cancel₀ (pow_ne_zero d hα0.ne')
  rw [mul_zero, mul_sub, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hα0.ne', one_pow, hpow]
  linarith

/-- For every $d \ge 2$, `narayanaPosRoot d < 2`. -/
lemma narayanaPosRoot_lt_two {d : ℕ} (hd : 2 ≤ d) : narayanaPosRoot d < 2 := by
  set α := genNarayanaRoot d
  have hα0 : 0 < α := genNarayanaRoot_pos (by omega)
  have hspec : α ^ d + α = 1 := genNarayanaRoot_spec (by omega)
  have hhalf : (1 / 2 : ℝ) < α := by
    by_contra hle; push Not at hle
    have hpow : α ^ d ≤ (1 / 2 : ℝ) ^ 2 :=
      (pow_le_pow_left₀ hα0.le hle d).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)
    linarith
  rw [narayanaPosRoot_def, inv_lt_comm₀ hα0 (by norm_num)]; linarith

/-- For every $d \ge 1$, `((narayanaPosRoot d : ℝ) : ℂ) ∈ outsideUnitRoots d`. -/
lemma narayanaPosRoot_mem_outsideUnitRoots {d : ℕ} (hd : 1 ≤ d) :
    ((narayanaPosRoot d : ℝ) : ℂ) ∈ outsideUnitRoots d := by
  rw [mem_outsideUnitRoots]
  have hpos : 0 < narayanaPosRoot d := lt_trans zero_lt_one (one_lt_narayanaPosRoot hd)
  refine ⟨?_, ?_⟩
  · have h := congrArg Complex.ofReal (aeval_narayanaPosRoot hd)
    rw [aeval_narayanaCharPoly] at h ⊢; simpa using h
  · simpa [Complex.norm_real, abs_of_pos hpos] using one_lt_narayanaPosRoot hd

/-- For every $d \ge 2$, `narayanaCharPoly d` has a real root in `(1, 2)` (via the intermediate
value theorem). -/
theorem exists_root_narayanaCharPoly_Ioo {d : ℕ} (hd : 2 ≤ d) :
    ∃ x ∈ Set.Ioo (1 : ℝ) 2, aeval x (narayanaCharPoly d) = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ d - x ^ (d - 1) - 1
  have hcont : ContinuousOn f (Set.Icc 1 2) := by
    change ContinuousOn (fun x : ℝ ↦ x ^ d - x ^ (d - 1) - 1) (Set.Icc 1 2); fun_prop
  have hf1 : f 1 < 0 := by dsimp [f]; norm_num
  have hf2 : 0 < f 2 := by
    dsimp [f]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d - 1)
    have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨hf1, hf2⟩
  exact ⟨x, hx, by rwa [aeval_narayanaCharPoly]⟩

/-! ### Complex Taylor Remainder and Rouché Zero-Detection -/

private lemma norm_add_pow_sub_linear_le (c h : ℂ) (m : ℕ) :
    ‖(c + h) ^ m - c ^ m - (m : ℂ) * c ^ (m - 1) * h‖ ≤
      (m : ℝ) * ((m : ℝ) - 1) / 2 * (‖c‖ + ‖h‖) ^ (m - 2) * ‖h‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rcases m with _ | m
      · change ‖(c + h) ^ 2 - c ^ 2 - ((2 : ℕ) : ℂ) * c ^ (2 - 1) * h‖ ≤
          ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 * (‖c‖ + ‖h‖) ^ (2 - 2) * ‖h‖ ^ 2
        have h2 : (c + h) ^ 2 - c ^ 2 - ((2 : ℕ) : ℂ) * c ^ (2 - 1) * h = h ^ 2 := by
          norm_num; ring
        rw [h2, norm_pow]; norm_num
      · change ‖(c + h) ^ (m + 2) - c ^ (m + 2) -
            ((m + 2 : ℕ) : ℂ) * c ^ ((m + 2) - 1) * h‖ ≤
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 *
            (‖c‖ + ‖h‖) ^ ((m + 2) - 2) * ‖h‖ ^ 2 at ih
        change ‖(c + h) ^ (m + 3) - c ^ (m + 3) -
            ((m + 3 : ℕ) : ℂ) * c ^ ((m + 3) - 1) * h‖ ≤
          ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2 *
            (‖c‖ + ‖h‖) ^ ((m + 3) - 2) * ‖h‖ ^ 2
        rw [show (m + 2) - 1 = m + 1 by omega, show (m + 2) - 2 = m by omega] at ih
        rw [show (m + 3) - 1 = m + 2 by omega, show (m + 3) - 2 = m + 1 by omega]
        have hid : (c + h) ^ (m + 3) - c ^ (m + 3) - ((m + 3 : ℕ) : ℂ) * c ^ (m + 2) * h =
            (c + h) * ((c + h) ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h) +
              ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h ^ 2 := by push_cast; ring
        rw [hid]
        have htri : ‖(c + h) * ((c + h) ^ (m + 2) - c ^ (m + 2) -
              ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h) +
              ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h ^ 2‖ ≤
            ‖c + h‖ * ‖(c + h) ^ (m + 2) - c ^ (m + 2) -
                ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h‖ +
              ((m + 2 : ℕ) : ℝ) * ‖c‖ ^ (m + 1) * ‖h‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_; gcongr
          · rw [norm_mul]
          · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
        have hc_le : ‖c‖ ^ (m + 1) ≤ (‖c‖ + ‖h‖) ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) _
        have hch_le : ‖c + h‖ ≤ ‖c‖ + ‖h‖ := norm_add_le c h
        have hpow_m : (‖c‖ + ‖h‖) * (‖c‖ + ‖h‖) ^ m = (‖c‖ + ‖h‖) ^ (m + 1) :=
          (pow_succ' _ _).symm
        have h1 : ‖c + h‖ * ‖(c + h) ^ (m + 2) - c ^ (m + 2) -
              ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h‖ ≤
            (‖c‖ + ‖h‖) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 *
              (‖c‖ + ‖h‖) ^ m * ‖h‖ ^ 2) := by gcongr
        have h2 : ((m + 2 : ℕ) : ℝ) * ‖c‖ ^ (m + 1) * ‖h‖ ^ 2 ≤
            ((m + 2 : ℕ) : ℝ) * (‖c‖ + ‖h‖) ^ (m + 1) * ‖h‖ ^ 2 := by gcongr
        refine htri.trans ?_
        calc ‖c + h‖ * ‖(c + h) ^ (m + 2) - c ^ (m + 2) -
                ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * h‖ +
              ((m + 2 : ℕ) : ℝ) * ‖c‖ ^ (m + 1) * ‖h‖ ^ 2
          _ ≤ (‖c‖ + ‖h‖) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 *
                (‖c‖ + ‖h‖) ^ m * ‖h‖ ^ 2) +
              ((m + 2 : ℕ) : ℝ) * (‖c‖ + ‖h‖) ^ (m + 1) * ‖h‖ ^ 2 := add_le_add h1 h2
          _ = (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 + ((m + 2 : ℕ) : ℝ)) *
                ((‖c‖ + ‖h‖) * (‖c‖ + ‖h‖) ^ m) * ‖h‖ ^ 2 := by ring
          _ = ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2 *
                (‖c‖ + ‖h‖) ^ (m + 1) * ‖h‖ ^ 2 := by
              rw [hpow_m]; push_cast; ring

private lemma exists_root_ball_of_rouche {d : ℕ} (hd : 3 ≤ d) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hbound : ‖c ^ d - c ^ (d - 1) - 1‖ +
        (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R ^ 2) <
      ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ * R) :
    ∃ z ∈ ball c R, aeval z (narayanaCharPoly d) = 0 := by
  let a : ℂ := (d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)
  let f : ℂ → ℂ := fun z ↦ a * (z - c)
  let g : ℂ → ℂ := fun z ↦ z ^ d - z ^ (d - 1) - 1
  have hf : AnalyticOnNhd ℂ f (closedBall c R) :=
    analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)
  have hg : AnalyticOnNhd ℂ g (closedBall c R) :=
    ((analyticOnNhd_id.pow d).sub (analyticOnNhd_id.pow (d - 1))).sub analyticOnNhd_const
  have hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ := by
    intro z hz
    have hnorm_h : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    set h : ℂ := z - c
    have hz_eq : z = c + h := by ring
    have hfz_norm : ‖f z‖ = ‖a‖ * R := by dsimp [f]; rw [norm_mul, hnorm_h]
    have hdiff : g z - f z = (c ^ d - c ^ (d - 1) - 1) +
        (((c + h) ^ d - c ^ d - (d : ℂ) * c ^ (d - 1) * h) -
          ((c + h) ^ (d - 1) - c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2) * h)) := by
      dsimp [f, g, a]; rw [hz_eq]; ring
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [show 1 ≤ d by omega]
    have hrem1 := norm_add_pow_sub_linear_le c h d
    have hrem2 := norm_add_pow_sub_linear_le c h (d - 1)
    rw [hnorm_h] at hrem1
    rw [show d - 1 - 1 = d - 2 by omega, show d - 1 - 2 = d - 3 by omega,
      hd_sub, hnorm_h] at hrem2
    rw [hfz_norm, norm_sub_rev, hdiff]
    calc ‖(c ^ d - c ^ (d - 1) - 1) +
          (((c + h) ^ d - c ^ d - (d : ℂ) * c ^ (d - 1) * h) -
            ((c + h) ^ (d - 1) - c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2) * h))‖
      _ ≤ ‖c ^ d - c ^ (d - 1) - 1‖ +
          (‖(c + h) ^ d - c ^ d - (d : ℂ) * c ^ (d - 1) * h‖ +
            ‖(c + h) ^ (d - 1) - c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2) * h‖) := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
      _ ≤ ‖c ^ d - c ^ (d - 1) - 1‖ +
          (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
            ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R ^ 2) := by
          linarith
      _ < ‖a‖ * R := hbound
  obtain ⟨z, hz, _⟩ := (TauCeti.rouche_exists_eq_zero_iff hf hg hs).mp
    ⟨c, mem_ball_self hR, by simp [f]⟩
  exact ⟨z, hz, by rwa [aeval_narayanaCharPoly]⟩

/-! ### Non-Real Roots for Small Degrees $6 \le d \le 11$ -/

private def ratComplexMul (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def ratComplexPow (x y : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => ratComplexMul (ratComplexPow x y n) (x, y)

private lemma ofReal_ratComplexPow (x y : ℚ) (n : ℕ) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ^ n =
      ((ratComplexPow x y n).1 : ℂ) + ((ratComplexPow x y n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [ratComplexPow]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [ratComplexPow, ratComplexMul, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
    apply Complex.ext <;> simp

private def ratEvalTrinomial (x y : ℚ) (d : ℕ) : ℚ × ℚ :=
  let p := ratComplexPow x y d; let q := ratComplexPow x y (d - 1)
  (p.1 - q.1 - 1, p.2 - q.2)

private def ratDerivTrinomial (x y : ℚ) (d : ℕ) : ℚ × ℚ :=
  let p := ratComplexPow x y (d - 1); let q := ratComplexPow x y (d - 2)
  ((d : ℚ) * p.1 - ((d - 1 : ℕ) : ℚ) * q.1, (d : ℚ) * p.2 - ((d - 1 : ℕ) : ℚ) * q.2)

private lemma normSq_ofReal_add_mul_I (u v : ℚ) :
    Complex.normSq ((u : ℂ) + (v : ℂ) * Complex.I) = ((u ^ 2 + v ^ 2 : ℚ) : ℝ) := by
  simp [Complex.normSq_apply]; ring

private lemma exists_nonreal_root_of_rat {d : ℕ} (hd : 3 ≤ d) (x y : ℚ)
    (him : (0 : ℝ) < (y : ℝ) - 1 / 50)
    (hlo : (51 / 50 : ℚ) ^ 2 < x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ (27 / 25 : ℚ) ^ 2)
    (hfc : (ratEvalTrinomial x y d).1 ^ 2 + (ratEvalTrinomial x y d).2 ^ 2 ≤ (3 / 50 : ℚ) ^ 2)
    (hfpc : ((d - 1 : ℕ) : ℚ) ^ 2 ≤
      (ratDerivTrinomial x y d).1 ^ 2 + (ratDerivTrinomial x y d).2 ^ 2)
    (hrem : (3 / 50 : ℝ) + ((d : ℝ) * ((d : ℝ) - 1) / 2 * (11 / 10 : ℝ) ^ (d - 2) +
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (11 / 10 : ℝ) ^ (d - 3)) * (1 / 50 : ℝ) ^ 2 <
      ((d - 1 : ℕ) : ℝ) * (1 / 50 : ℝ)) :
    ∃ z : ℂ, z ∈ outsideUnitRoots d ∧ 0 < z.im := by
  let c : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hc_lo : 51 / 50 < ‖c‖ := by
    refine (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, normSq_ofReal_add_mul_I]
    have h' : ((51 / 50 : ℚ) : ℝ) ^ 2 < ((x ^ 2 + y ^ 2 : ℚ) : ℝ) := by exact_mod_cast hlo
    norm_num at h' ⊢; exact h'
  have hc_hi : ‖c‖ ≤ 27 / 25 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [Complex.sq_norm, normSq_ofReal_add_mul_I]
    have h' : ((x ^ 2 + y ^ 2 : ℚ) : ℝ) ≤ ((27 / 25 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hhi
    norm_num at h' ⊢; exact h'
  have hfc_norm : ‖c ^ d - c ^ (d - 1) - 1‖ ≤ 3 / 50 := by
    have heq : c ^ d - c ^ (d - 1) - 1 =
        ((ratEvalTrinomial x y d).1 : ℂ) + ((ratEvalTrinomial x y d).2 : ℂ) * Complex.I := by
      dsimp [c, ratEvalTrinomial]; rw [ofReal_ratComplexPow, ofReal_ratComplexPow]; push_cast; ring
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [Complex.sq_norm, heq, normSq_ofReal_add_mul_I]
    have h' : (((ratEvalTrinomial x y d).1 ^ 2 + (ratEvalTrinomial x y d).2 ^ 2 : ℚ) : ℝ) ≤
        ((3 / 50 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hfc
    norm_num at h' ⊢; exact h'
  have hfpc_norm : ((d - 1 : ℕ) : ℝ) ≤
      ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ := by
    have heq : (d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2) =
        ((ratDerivTrinomial x y d).1 : ℂ) + ((ratDerivTrinomial x y d).2 : ℂ) * Complex.I := by
      dsimp [c, ratDerivTrinomial]
      rw [ofReal_ratComplexPow, ofReal_ratComplexPow]; push_cast; ring
    refine (sq_le_sq₀ (Nat.cast_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, heq, normSq_ofReal_add_mul_I]
    exact_mod_cast hfpc
  have hbound : ‖c ^ d - c ^ (d - 1) - 1‖ +
      (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + 1 / 50) ^ (d - 2) +
        ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + 1 / 50) ^ (d - 3)) * (1 / 50 : ℝ) ^ 2) <
      ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ * (1 / 50) := by
    have hc_plus : ‖c‖ + 1 / 50 ≤ 11 / 10 := by linarith
    have hpow1 : (‖c‖ + 1 / 50) ^ (d - 2) ≤ (11 / 10 : ℝ) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) hc_plus _
    have hpow2 : (‖c‖ + 1 / 50) ^ (d - 3) ≤ (11 / 10 : ℝ) ^ (d - 3) :=
      pow_le_pow_left₀ (by positivity) hc_plus _
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hc1 : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
    have hc2 : (0 : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 := by nlinarith
    have h1 : ‖c ^ d - c ^ (d - 1) - 1‖ + (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + 1 / 50) ^ (d - 2) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + 1 / 50) ^ (d - 3)) * (1 / 50 : ℝ) ^ 2) ≤
        (3 / 50 : ℝ) + ((d : ℝ) * ((d : ℝ) - 1) / 2 * (11 / 10 : ℝ) ^ (d - 2) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (11 / 10 : ℝ) ^ (d - 3)) * (1 / 50 : ℝ) ^ 2 := by
      gcongr
    have h2 : ((d - 1 : ℕ) : ℝ) * (1 / 50 : ℝ) ≤
        ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ * (1 / 50) := by gcongr
    linarith
  obtain ⟨z, hz_ball, hz_root⟩ := exists_root_ball_of_rouche hd c (by norm_num) hbound
  have hzc : ‖z - c‖ < 1 / 50 := mem_ball_iff_norm.mp hz_ball
  refine ⟨z, mem_outsideUnitRoots.mpr ⟨hz_root, ?_⟩, ?_⟩
  · have htri := norm_add_le z (c - z)
    rw [show z + (c - z) = c by ring, norm_sub_rev] at htri; linarith
  · have hc_im : c.im = (y : ℝ) := by simp [c]
    have h1 : (c - z).im ≤ |(c - z).im| := le_abs_self _
    have h2 : |(c - z).im| ≤ ‖c - z‖ := Complex.abs_im_le_norm (c - z)
    rw [Complex.sub_im] at h1 h2; rw [norm_sub_rev] at h2; linarith

private lemma exists_nonreal_root_deg_6_to_11 {d : ℕ} (hd6 : 6 ≤ d) (hd11 : d ≤ 11) :
    ∃ z : ℂ, z ∈ outsideUnitRoots d ∧ 0 < z.im := by
  interval_cases d
  · refine exists_nonreal_root_of_rat (by omega) (67 / 100) (78 / 100) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ratEvalTrinomial, ratDerivTrinomial, ratComplexPow, ratComplexMul]
  · refine exists_nonreal_root_of_rat (by omega) (78 / 100) (71 / 100) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ratEvalTrinomial, ratDerivTrinomial, ratComplexPow, ratComplexMul]
  · refine exists_nonreal_root_of_rat (by omega) (85 / 100) (64 / 100) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ratEvalTrinomial, ratDerivTrinomial, ratComplexPow, ratComplexMul]
  · refine exists_nonreal_root_of_rat (by omega) (90 / 100) (58 / 100) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ratEvalTrinomial, ratDerivTrinomial, ratComplexPow, ratComplexMul]
  · refine exists_nonreal_root_of_rat (by omega) (94 / 100) (52 / 100) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ratEvalTrinomial, ratDerivTrinomial, ratComplexPow, ratComplexMul]
  · refine exists_nonreal_root_of_rat (by omega) (96 / 100) (48 / 100) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ratEvalTrinomial, ratDerivTrinomial, ratComplexPow, ratComplexMul]

/-! ### Polar Parameterization for Rouché Centers -/

private noncomputable def arcAngle (d k : ℕ) : ℝ :=
  (4 * (k : ℝ) - 1) * Real.pi / (2 * (d : ℝ) - 1)

private noncomputable def arcChord (d k : ℕ) : ℝ :=
  2 * Real.sin (arcAngle d k / 2)

private noncomputable def arcRadius (d k : ℕ) : ℝ :=
  (arcChord d k) ^ (-(1 : ℝ) / ((d : ℝ) - 1))

private noncomputable def arcCenter (d k : ℕ) : ℂ :=
  (arcRadius d k : ℂ) * Complex.exp ((arcAngle d k : ℂ) * Complex.I)

private lemma arcCenter_im (d k : ℕ) :
    (arcCenter d k).im = arcRadius d k * Real.sin (arcAngle d k) := by
  rw [arcCenter, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  ring

private lemma arcRadius_pos (d k : ℕ) (hs : 0 < arcChord d k) : 0 < arcRadius d k :=
  Real.rpow_pos_of_pos hs _

private lemma arcRadius_pow_mul_arcChord {d k : ℕ} (hd : 2 ≤ d) (hs : 0 < arcChord d k) :
    arcRadius d k ^ (d - 1) * arcChord d k = 1 := by
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [show 1 ≤ d by omega]
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    intro h; linarith
  calc arcRadius d k ^ (d - 1) * arcChord d k
    _ = ((arcChord d k) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ ((d - 1 : ℕ) : ℝ) * arcChord d k := by
        rw [arcRadius, Real.rpow_natCast]
    _ = (arcChord d k) ^ ((-(1 : ℝ) / ((d : ℝ) - 1)) * ((d - 1 : ℕ) : ℝ)) * arcChord d k := by
        rw [← Real.rpow_mul hs.le]
    _ = (arcChord d k) ^ (-1 : ℝ) * arcChord d k := by
        rw [hd_sub, neg_div, neg_mul, one_div_mul_cancel hd_ne]
    _ = (arcChord d k)⁻¹ * arcChord d k := by rw [Real.rpow_neg_one]
    _ = 1 := inv_mul_cancel₀ hs.ne'

private lemma norm_arcCenter (d k : ℕ) (hs : 0 < arcChord d k) :
    ‖arcCenter d k‖ = arcRadius d k := by
  rw [arcCenter, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (arcRadius_pos d k hs), Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma exp_arcAngle_pow_mul_sub_one {d k : ℕ} (hd : 2 ≤ d) :
    Complex.exp ((arcAngle d k : ℂ) * Complex.I) ^ (d - 1) *
      (Complex.exp ((arcAngle d k : ℂ) * Complex.I) - 1) = (arcChord d k : ℂ) := by
  set θ : ℝ := arcAngle d k
  set w : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hu : Complex.exp ((θ : ℂ) * Complex.I) = w * w := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hw_inv : w⁻¹ = Complex.exp ((-(θ / 2) : ℝ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hw_sub : w - w⁻¹ = ((arcChord d k : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re, hw_inv]
      change (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).re -
        (Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)).re =
        (((arcChord d k : ℝ) : ℂ) * Complex.I).re
      rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      simp
    · rw [Complex.sub_im, hw_inv]
      change (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).im -
        (Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)).im =
        (((arcChord d k : ℝ) : ℂ) * Complex.I).im
      rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        arcChord]
      dsimp [θ]; ring
  have hu_sub : Complex.exp ((θ : ℂ) * Complex.I) - 1 = w * (w - w⁻¹) := by
    rw [hu, mul_sub, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.I_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
    · rw [Complex.I_im, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have hpow : Complex.exp ((θ : ℂ) * Complex.I) ^ (d - 1) =
      Complex.exp (((((d - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [show 1 ≤ d by omega]
  have hd_ne : 2 * (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    intro h; linarith
  have hangle : ((d - 1 : ℕ) : ℝ) * θ + θ / 2 + Real.pi / 2 = (k : ℝ) * (2 * Real.pi) := by
    dsimp [θ, arcAngle]; rw [hd_sub]
    apply mul_right_cancel₀ hd_ne
    calc (((d : ℝ) - 1) * ((4 * (k : ℝ) - 1) * Real.pi / (2 * (d : ℝ) - 1)) +
          (4 * (k : ℝ) - 1) * Real.pi / (2 * (d : ℝ) - 1) / 2 + Real.pi / 2) *
          (2 * (d : ℝ) - 1)
      _ = ((d : ℝ) - 1) * ((4 * (k : ℝ) - 1) * Real.pi / (2 * (d : ℝ) - 1) *
            (2 * (d : ℝ) - 1)) +
          ((4 * (k : ℝ) - 1) * Real.pi / (2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 1)) / 2 +
          Real.pi / 2 * (2 * (d : ℝ) - 1) := by ring
      _ = ((d : ℝ) - 1) * ((4 * (k : ℝ) - 1) * Real.pi) +
          ((4 * (k : ℝ) - 1) * Real.pi) / 2 + Real.pi / 2 * (2 * (d : ℝ) - 1) := by
          rw [div_mul_cancel₀ _ hd_ne]
      _ = (k : ℝ) * (2 * Real.pi) * (2 * (d : ℝ) - 1) := by ring
  have hexp_2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_two_pi]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.one_im, Real.sin_two_pi]
  have hexp_one : Complex.exp (((((d - 1 : ℕ) : ℝ) * θ + θ / 2 + Real.pi / 2 : ℝ) : ℂ) *
      Complex.I) = 1 := by
    rw [hangle]
    calc Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      _ = Complex.exp ((k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) := by
          congr 1; push_cast; ring
      _ = (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) ^ k :=
          Complex.exp_nat_mul _ k
      _ = 1 := by rw [hexp_2pi, one_pow]
  have hI_mul : (arcChord d k : ℂ) * Complex.I =
      (arcChord d k : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← hI]
  calc Complex.exp ((θ : ℂ) * Complex.I) ^ (d - 1) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)
    _ = Complex.exp (((((d - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          (w * (((arcChord d k : ℝ) : ℂ) * Complex.I)) := by rw [hu_sub, hw_sub, hpow]
    _ = (arcChord d k : ℂ) *
          (Complex.exp (((((d - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) * w *
            Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [hI_mul]; ring
    _ = (arcChord d k : ℂ) *
          Complex.exp (((((d - 1 : ℕ) : ℝ) * θ + θ / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp [w]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    _ = (arcChord d k : ℂ) := by rw [hexp_one, mul_one]

private lemma norm_eval_arcCenter {d k : ℕ} (hd : 2 ≤ d) (hs : 0 < arcChord d k) :
    ‖arcCenter d k ^ d - arcCenter d k ^ (d - 1) - 1‖ =
      |arcRadius d k - 1| * arcRadius d k ^ (d - 1) := by
  set r : ℝ := arcRadius d k
  set u : ℂ := Complex.exp ((arcAngle d k : ℂ) * Complex.I)
  have hd1 : d = (d - 1) + 1 := by omega
  have hid : arcCenter d k ^ d - arcCenter d k ^ (d - 1) - 1 =
      (r : ℂ) ^ (d - 1) * ((r : ℂ) - 1) * u ^ d := by
    have hcd : arcCenter d k ^ d = arcCenter d k ^ (d - 1) * arcCenter d k := by
      rw [← pow_succ, ← hd1]
    have hcud : ((r : ℂ) * u) ^ (d - 1) = (r : ℂ) ^ (d - 1) * u ^ (d - 1) := mul_pow _ _ _
    have hud : u ^ d = u ^ (d - 1) * u := by rw [← pow_succ, ← hd1]
    have h1 : arcCenter d k ^ d - arcCenter d k ^ (d - 1) - 1 =
        (r : ℂ) ^ (d - 1) * ((r : ℂ) - 1) * u ^ d +
          ((r : ℂ) ^ (d - 1) * (u ^ (d - 1) * (u - 1)) - 1) := by
      rw [hcd]; dsimp [arcCenter, r, u]; rw [hcud, hud]; ring
    rw [h1, exp_arcAngle_pow_mul_sub_one hd]
    have hprod : (r : ℂ) ^ (d - 1) * (arcChord d k : ℂ) - 1 = 0 := by
      exact_mod_cast sub_eq_zero.mpr (arcRadius_pow_mul_arcChord hd hs)
    rw [hprod, add_zero]
  rw [hid, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (arcRadius_pos d k hs), norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ring

private lemma norm_arcCenter_sub_one_sq (d k : ℕ) :
    ‖arcCenter d k - 1‖ ^ 2 = (arcRadius d k - 1) ^ 2 + arcRadius d k * arcChord d k ^ 2 := by
  set r : ℝ := arcRadius d k; set θ : ℝ := arcAngle d k
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (arcCenter d k - 1).re = r * Real.cos θ - 1 := by
    simp [arcCenter, r, θ, Complex.exp_ofReal_mul_I_re]
  have him : (arcCenter d k - 1).im = r * Real.sin θ := by
    simp [arcCenter, r, θ, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  calc (r * Real.cos θ - 1) * (r * Real.cos θ - 1) + (r * Real.sin θ) * (r * Real.sin θ)
    _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * r * Real.cos θ + 1 := by ring
    _ = r ^ 2 - 2 * r * (1 - 2 * Real.sin (θ / 2) ^ 2) + 1 := by rw [hcs, mul_one, hcos]
    _ = (r - 1) ^ 2 + r * (2 * Real.sin (θ / 2)) ^ 2 := by ring

private lemma norm_deriv_arcCenter_ge {d k : ℕ} (hd : 3 ≤ d) (hs : 0 ≤ arcChord d k)
    (hr_pos : 0 < arcRadius d k) :
    arcRadius d k ^ (d - 2) * ((d : ℝ) * min 1 (arcRadius d k) * arcChord d k - 1) ≤
      ‖(d : ℂ) * arcCenter d k ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * arcCenter d k ^ (d - 2)‖ := by
  set c : ℂ := arcCenter d k; set r : ℝ := arcRadius d k; set s : ℝ := arcChord d k
  have hc_norm : ‖c‖ = r := by
    dsimp [c, r]
    rw [arcCenter, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfac : (d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2) =
      c ^ (d - 2) * ((d : ℂ) * (c - 1) + 1) := by
    have hd_sub : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by simp [show 1 ≤ d by omega]
    have hcp : c ^ (d - 1) = c ^ (d - 2) * c := by
      rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
    rw [hcp, hd_sub]; ring
  have hsub1 : min 1 r * s ≤ ‖c - 1‖ := by
    have hsq : (min 1 r * s) ^ 2 ≤ ‖c - 1‖ ^ 2 := by
      rw [norm_arcCenter_sub_one_sq]
      have hmul : (min 1 r) ^ 2 ≤ r := (sq (min 1 r)).symm ▸
        (mul_le_mul (min_le_left 1 r) (min_le_right 1 r)
          (le_min zero_le_one hr_pos.le) zero_le_one).trans_eq (one_mul r)
      have hsq_s : (min 1 r * s) ^ 2 ≤ r * s ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hmul (sq_nonneg s)
      linarith [sq_nonneg (r - 1)]
    exact (sq_le_sq₀ (mul_nonneg (le_min zero_le_one hr_pos.le) hs) (norm_nonneg _)).mp hsq
  have hrev : (d : ℝ) * ‖c - 1‖ - 1 ≤ ‖(d : ℂ) * (c - 1) + 1‖ := by
    have h1 := norm_sub_le ((d : ℂ) * (c - 1) + 1) 1
    rw [show (d : ℂ) * (c - 1) + 1 - 1 = (d : ℂ) * (c - 1) by ring, norm_mul,
      Complex.norm_natCast, norm_one] at h1
    linarith
  rw [hfac, norm_mul, norm_pow, hc_norm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le _)
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith

private lemma dist_arcCenter_ge {d k₁ k₂ : ℕ} (hd : 2 ≤ d) (hne : k₁ ≠ k₂)
    (hθ₁_pos : 0 < arcAngle d k₁) (hθ₁_lt : arcAngle d k₁ < Real.pi)
    (hθ₂_pos : 0 < arcAngle d k₂) (hθ₂_lt : arcAngle d k₂ < Real.pi)
    (hr₁_pos : 0 < arcRadius d k₁) (hr₂_pos : 0 < arcRadius d k₂) :
    4 * min (arcRadius d k₁) (arcRadius d k₂) / (d : ℝ) ≤
      ‖arcCenter d k₁ - arcCenter d k₂‖ := by
  set r₁ := arcRadius d k₁; set r₂ := arcRadius d k₂
  set θ₁ := arcAngle d k₁; set θ₂ := arcAngle d k₂
  have hnorm_sq : ‖arcCenter d k₁ - arcCenter d k₂‖ ^ 2 =
      (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (arcCenter d k₁ - arcCenter d k₂).re = r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂ := by
      simp [arcCenter, r₁, r₂, θ₁, θ₂, Complex.exp_ofReal_mul_I_re]
    have him : (arcCenter d k₁ - arcCenter d k₂).im = r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂ := by
      simp [arcCenter, r₁, r₂, θ₁, θ₂, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have h1 := Real.cos_sq_add_sin_sq θ₁; have h2 := Real.cos_sq_add_sin_sq θ₂
    have hsub := Real.cos_sub θ₁ θ₂
    have hhalf : 1 - Real.cos (θ₁ - θ₂) = 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hcos2 := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at hcos2
      linarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
    calc (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) * (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) +
          (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) * (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂)
      _ = r₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) +
            r₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
            2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
      _ = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by rw [h1, h2, hsub]; ring
      _ = (r₁ - r₂) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (θ₁ - θ₂)) := by ring
      _ = (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by rw [hhalf]; ring
  have hdiff_le : |(θ₁ - θ₂) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]
    exact (div_le_div_iff_of_pos_right two_pos).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hk_abs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    have : (1 : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ)| := Int.one_le_abs (by omega)
    exact_mod_cast this
  have hdiff_ge : 2 * Real.pi / (2 * (d : ℝ) - 1) ≤ |(θ₁ - θ₂) / 2| := by
    have heq : (θ₁ - θ₂) / 2 = ((k₁ : ℝ) - (k₂ : ℝ)) * (2 * Real.pi / (2 * (d : ℝ) - 1)) := by
      dsimp [θ₁, θ₂, arcAngle]; field_simp [hd_pos.ne']; ring
    have hpos : 0 < 2 * Real.pi / (2 * (d : ℝ) - 1) :=
      div_pos (mul_pos two_pos Real.pi_pos) hd_pos
    rw [heq, abs_mul, abs_of_pos hpos]
    exact le_mul_of_one_le_left hpos.le hk_abs
  have hsin_ge : 2 / (d : ℝ) ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
    have hj := Real.mul_abs_le_abs_sin hdiff_le; have hd_posR : (0 : ℝ) < d := by positivity
    have h1 : 2 / Real.pi * (2 * Real.pi / (2 * (d : ℝ) - 1)) = 4 / (2 * (d : ℝ) - 1) := by
      field_simp [Real.pi_pos.ne', hd_pos.ne']; norm_num
    have h2 : 2 / (d : ℝ) ≤ 4 / (2 * (d : ℝ) - 1) := by
      rw [div_le_div_iff₀ hd_posR hd_pos]; linarith
    have h3 : 4 / (2 * (d : ℝ) - 1) ≤ 2 / Real.pi * |(θ₁ - θ₂) / 2| := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
    exact le_trans h2 (le_trans h3 hj)
  have hmin_nn : 0 ≤ min r₁ r₂ := le_min hr₁_pos.le hr₂_pos.le
  have hd_posR : (0 : ℝ) < d := by positivity
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), hnorm_sq]
  have hmin_sq : (min r₁ r₂) ^ 2 ≤ r₁ * r₂ :=
    (sq (min r₁ r₂)).symm ▸
      mul_le_mul (min_le_left r₁ r₂) (min_le_right r₁ r₂) hmin_nn hr₁_pos.le
  have hsin_sq : (2 / (d : ℝ)) ^ 2 ≤ Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hsin_ge
  have hcomb : (4 * min r₁ r₂ / (d : ℝ)) ^ 2 ≤ 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    calc (4 * min r₁ r₂ / (d : ℝ)) ^ 2
      _ = 4 * (min r₁ r₂) ^ 2 * (2 / (d : ℝ)) ^ 2 := by ring
      _ ≤ 4 * (r₁ * r₂) * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by gcongr
      _ = 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by ring
  linarith [sq_nonneg (r₁ - r₂)]

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hadd : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at hadd; rw [← inv_inv (Real.exp x)]
  exact inv_anti₀ (by linarith) hadd

private lemma pow_add_le_mul_pow {d m : ℕ} {r R α B : ℝ}
    (hr_pos : 0 < r) (hR_nn : 0 ≤ R) (hm : m ≤ d) (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hRr : R / r ≤ α / (d : ℝ)) (hd_pos : 0 < (d : ℝ)) (hB : (1 - α)⁻¹ ≤ B) :
    (r + R) ^ m ≤ B * r ^ m := by
  have h1 : 1 + R / r ≤ Real.exp (α / (d : ℝ)) :=
    (le_trans (by linarith) (Real.add_one_le_exp (R / r))).trans (Real.exp_le_exp.mpr hRr)
  have hm_le : (m : ℝ) * (α / (d : ℝ)) ≤ α := by
    have hm_le_d : (m : ℝ) ≤ d := by exact_mod_cast hm
    have hmd : (m : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hm_le_d
    calc (m : ℝ) * (α / (d : ℝ)) = ((m : ℝ) / (d : ℝ)) * α := by ring
      _ ≤ 1 * α := mul_le_mul_of_nonneg_right hmd hα_nn
      _ = α := one_mul α
  have hpow_exp : (1 + R / r) ^ m ≤ B := by
    calc (1 + R / r) ^ m
      _ ≤ (Real.exp (α / (d : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (α / (d : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp α := Real.exp_le_exp.mpr hm_le
      _ ≤ (1 - α)⁻¹ := exp_le_inv_one_sub hα_lt
      _ ≤ B := hB
  rw [show r + R = r * (1 + R / r) by field_simp [hr_pos.ne'], mul_pow, mul_comm (r ^ m)]
  exact mul_le_mul_of_nonneg_right hpow_exp (pow_nonneg hr_pos.le m)

private lemma exists_root_arcCenter_ball {d k : ℕ} (hd : 3 ≤ d)
    (hs_pos : 0 < arcChord d k) {R T₁ F s_lo r_min : ℝ}
    (hR_pos : 0 < R) (hr_min_nn : 0 ≤ r_min) (hr_min : r_min ≤ min 1 (arcRadius d k))
    (hs_lo : s_lo ≤ arcChord d k) (hF_nn : 0 ≤ F)
    (hterm1 : |arcRadius d k - 1| * arcRadius d k / R ≤ T₁)
    (hpow2 : (arcRadius d k + R) ^ (d - 2) ≤ F * arcRadius d k ^ (d - 2))
    (hpow3 : (arcRadius d k + R) ^ (d - 3) ≤ F * arcRadius d k ^ (d - 2))
    (hmain : T₁ + (d : ℝ) ^ 2 * F * R < (d : ℝ) * r_min * s_lo - 1) :
    ∃ z ∈ ball (arcCenter d k) R, aeval z (narayanaCharPoly d) = 0 := by
  set r := arcRadius d k; set s := arcChord d k; set c := arcCenter d k
  have hr_pos : 0 < r := arcRadius_pos d k hs_pos
  have hc_norm : ‖c‖ = r := norm_arcCenter d k hs_pos
  have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hfc_le : ‖c ^ d - c ^ (d - 1) - 1‖ ≤ r ^ (d - 2) * R * T₁ := by
    rw [norm_eval_arcCenter (by omega) hs_pos, show d - 1 = (d - 2) + 1 by omega, pow_succ]
    have h1 : |r - 1| * r ≤ T₁ * R := (div_le_iff₀ hR_pos).mp hterm1
    calc |r - 1| * (r ^ (d - 2) * r) = r ^ (d - 2) * (|r - 1| * r) := by ring
      _ ≤ r ^ (d - 2) * (T₁ * R) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le _)
      _ = r ^ (d - 2) * R * T₁ := by ring
  have hrem_le : ((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R ≤
      r ^ (d - 2) * ((d : ℝ) ^ 2 * F * R) := by
    have hcoeff1 : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
    have hcoeff2 : (0 : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 := by nlinarith
    have hsum : (d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
        ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3) ≤
        ((d : ℝ) * ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2) *
          (F * r ^ (d - 2)) := by rw [hc_norm, add_mul]; gcongr
    have hdeg_le : (d : ℝ) * ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 ≤
        (d : ℝ) ^ 2 := by nlinarith
    have hFr_nn : 0 ≤ F * r ^ (d - 2) := mul_nonneg hF_nn (pow_nonneg hr_pos.le _)
    calc ((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R
      _ ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2) *
            (F * r ^ (d - 2)) * R := by gcongr
      _ ≤ (d : ℝ) ^ 2 * (F * r ^ (d - 2)) * R := by gcongr
      _ = r ^ (d - 2) * ((d : ℝ) ^ 2 * F * R) := by ring
  have hrhs : r ^ (d - 2) * ((d : ℝ) * r_min * s_lo - 1) ≤
      ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ := by
    have h1 := norm_deriv_arcCenter_ge (d := d) (k := k) hd hs_pos.le hr_pos
    have hmin_s : r_min * s_lo ≤ min 1 r * s :=
      (mul_le_mul_of_nonneg_left hs_lo hr_min_nn).trans
        (mul_le_mul_of_nonneg_right hr_min hs_pos.le)
    exact (mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hr_pos.le _)).trans h1
  have hbound : ‖c ^ d - c ^ (d - 1) - 1‖ +
      (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
        ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R ^ 2) <
      ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ * R := by
    calc ‖c ^ d - c ^ (d - 1) - 1‖ +
          (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
            ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R ^ 2)
      _ = ‖c ^ d - c ^ (d - 1) - 1‖ +
          (((d : ℝ) * ((d : ℝ) - 1) / 2 * (‖c‖ + R) ^ (d - 2) +
            ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * (‖c‖ + R) ^ (d - 3)) * R) * R := by ring
      _ ≤ r ^ (d - 2) * R * T₁ + (r ^ (d - 2) * ((d : ℝ) ^ 2 * F * R)) * R := by gcongr
      _ = r ^ (d - 2) * R * (T₁ + (d : ℝ) ^ 2 * F * R) := by ring
      _ < r ^ (d - 2) * R * ((d : ℝ) * r_min * s_lo - 1) := by gcongr
      _ = r ^ (d - 2) * ((d : ℝ) * r_min * s_lo - 1) * R := by ring
      _ ≤ ‖(d : ℂ) * c ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * c ^ (d - 2)‖ * R := by gcongr
  exact exists_root_ball_of_rouche hd c hR_pos hbound

/-! ### Proposition 8.2 (Part 1): Non-Real Root and Two Roots Outside Unit Disk for $d \ge 6$ -/

private lemma exists_nonreal_root_ge_12 {d : ℕ} (hd : 12 ≤ d) :
    ∃ z : ℂ, z ∈ outsideUnitRoots d ∧ 0 < z.im := by
  set k : ℕ := d / 6; set θ : ℝ := arcAngle d k; set s : ℝ := arcChord d k
  set r : ℝ := arcRadius d k; set c : ℂ := arcCenter d k
  have hd12R : (12 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_gt : 0 < 2 * (d : ℝ) - 1 := by linarith
  have h733 : 7 / 33 * Real.pi ≤ θ := by
    have h1 : ((7 * (2 * d - 1) : ℕ) : ℝ) ≤ ((33 * (4 * k - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 7 * (2 * d - 1) ≤ 33 * (4 * k - 1))
    push_cast [show 1 ≤ 2 * d by omega, show 1 ≤ 4 * k by omega] at h1
    dsimp [θ, arcAngle]
    rw [← div_mul_eq_mul_div, mul_le_mul_iff_left₀ Real.pi_pos, div_le_div_iff₀ (by norm_num) hd_gt]
    linarith
  have hlt_third : θ < Real.pi / 3 := by
    have h1 : ((3 * (4 * k - 1) : ℕ) : ℝ) < ((2 * d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * (4 * k - 1) < 2 * d - 1)
    push_cast [show 1 ≤ 4 * k by omega, show 1 ≤ 2 * d by omega] at h1
    dsimp [θ, arcAngle]; rw [div_lt_div_iff₀ hd_gt (by norm_num)]; nlinarith [Real.pi_pos]
  have hs_lo : 16 / 25 ≤ s := by
    have hθ_lo : 33 / 100 ≤ θ / 2 := by
      calc (33 / 100 : ℝ) ≤ 7 / 66 * 3.14 := by norm_num
        _ ≤ 7 / 66 * Real.pi := by gcongr; exact Real.pi_gt_d2.le
        _ ≤ θ / 2 := by linarith
    have hsin_mono :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hθ_lo
    have hsin_cube := Real.sin_ge_sub_cube (x := 33 / 100) (by norm_num)
    have : (8 / 25 : ℝ) ≤ Real.sin (33 / 100) := by
      linarith [show (8 / 25 : ℝ) ≤ 33 / 100 - (33 / 100) ^ 3 / 6 by norm_num]
    dsimp [s, arcChord]; linarith
  have hs_lt : s < 1 := by
    have hsin_lt := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (show θ / 2 < Real.pi / 6 by linarith)
    rw [Real.sin_pi_div_six] at hsin_lt; dsimp [s, arcChord]; linarith
  have hs_pos : 0 < s := by linarith
  have hr_gt : 1 < r :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hs_pos hs_lt (div_neg_of_neg_of_pos (by norm_num)
      (by linarith))
  have hlog_le : -Real.log s ≤ 1 / 2 := by
    have hsinv : s⁻¹ ≤ 25 / 16 := by rw [inv_le_iff_one_le_mul₀ hs_pos]; linarith
    have h1 := Real.log_le_log (inv_pos.mpr hs_pos) hsinv
    have h2 : Real.log (25 / 16 : ℝ) = 2 * Real.log (5 / 4) := by
      rw [show (25 / 16 : ℝ) = (5 / 4 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_inv] at h1; linarith
  have hd_sub : 0 < (d : ℝ) - 1 := by linarith
  have hd3 : 0 < 2 * (d : ℝ) - 3 := by linarith
  have hr_le : r ≤ (2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3) := by
    have hx_le : -Real.log s / ((d : ℝ) - 1) ≤ 1 / (2 * ((d : ℝ) - 1)) :=
      (div_le_div_of_nonneg_right hlog_le hd_sub.le).trans_eq (by rw [div_div])
    have hinv_eq : (1 - 1 / (2 * ((d : ℝ) - 1)))⁻¹ = (2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3) :=
      inv_eq_of_mul_eq_one_right (by field_simp [hd_sub.ne', hd3.ne']; ring)
    have hr_exp : r = Real.exp (-Real.log s / ((d : ℝ) - 1)) := by
      dsimp [r, arcRadius]; rw [Real.rpow_def_of_pos hs_pos]; congr 1; ring
    rw [hr_exp, ← hinv_eq]
    exact (Real.exp_le_exp.mpr hx_le).trans
      (exp_le_inv_one_sub (by rw [div_lt_one (by linarith)]; linarith))
  have hr_le_22 : r ≤ 22 / 21 := hr_le.trans (by rw [div_le_iff₀ hd3]; linarith)
  set R : ℝ := min ((r - 1) / 2) (1 / (6 * (d : ℝ)))
  have hR_pos : 0 < R := lt_min (by linarith) (by positivity)
  have hR_le_6d : R ≤ 1 / (6 * (d : ℝ)) := min_le_right _ _
  have hr_pos : 0 < r := by linarith
  have hRr : R / r ≤ (1 / 6) / (d : ℝ) := by
    calc R / r ≤ R / 1 := div_le_div_of_nonneg_left hR_pos.le zero_lt_one hr_gt.le
      _ ≤ 1 / (6 * (d : ℝ)) := by simpa using hR_le_6d
      _ = (1 / 6) / (d : ℝ) := by ring
  have hpow_d2 : (r + R) ^ (d - 2) ≤ (6 / 5 : ℝ) * r ^ (d - 2) :=
    pow_add_le_mul_pow hr_pos hR_pos.le (by omega) (by norm_num) (by norm_num) hRr (by positivity)
      (by norm_num)
  have hpow_d3 : (r + R) ^ (d - 3) ≤ (6 / 5 : ℝ) * r ^ (d - 2) := by
    have h1 := pow_add_le_mul_pow (m := d - 3) hr_pos hR_pos.le (by omega) (by norm_num)
      (by norm_num) hRr (by positivity) (B := 6 / 5) (by norm_num)
    have h2 : r ^ (d - 3) ≤ r ^ (d - 2) := pow_le_pow_right₀ hr_gt.le (by omega)
    nlinarith
  have hterm1 : |r - 1| * r / R ≤ 4 := by
    rw [abs_of_pos (sub_pos.mpr hr_gt)]
    by_cases hmin : (r - 1) / 2 ≤ 1 / (6 * (d : ℝ))
    · have hR_eq : R = (r - 1) / 2 := min_eq_left hmin
      rw [hR_eq]; have hne : r - 1 ≠ 0 := by linarith
      calc (r - 1) * r / ((r - 1) / 2) = 2 * r := by field_simp [hne]
        _ ≤ 4 := by linarith
    · push Not at hmin
      have hR_eq : R = 1 / (6 * (d : ℝ)) := min_eq_right hmin.le
      rw [hR_eq]
      have hsub : r - 1 ≤ 1 / (2 * (d : ℝ) - 3) := by
        have : (2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3) - 1 = 1 / (2 * (d : ℝ) - 3) := by
          field_simp [hd3.ne']; ring
        linarith
      have hprod : (r - 1) * r * (6 * (d : ℝ)) ≤
          6 * (d : ℝ) * (2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3) ^ 2 := by
        calc (r - 1) * r * (6 * (d : ℝ))
          _ ≤ (1 / (2 * (d : ℝ) - 3)) * ((2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3)) *
                (6 * (d : ℝ)) := by gcongr
          _ = 6 * (d : ℝ) * (2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3) ^ 2 := by
              rw [div_mul_div_comm, one_mul, ← sq]; ring
      have h4 : 6 * (d : ℝ) * (2 * (d : ℝ) - 2) / (2 * (d : ℝ) - 3) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hd3)]; nlinarith
      calc (r - 1) * r / (1 / (6 * (d : ℝ)))
        _ = (r - 1) * r * (6 * (d : ℝ)) := by rw [one_div, div_inv_eq_mul]
        _ ≤ 4 := le_trans hprod h4
  have hmain : (4 : ℝ) + (d : ℝ) ^ 2 * (6 / 5) * R < (d : ℝ) * 1 * (16 / 25) - 1 := by
    have hd_posR : (0 : ℝ) < d := by positivity
    have hrem_d : (d : ℝ) ^ 2 * (6 / 5 : ℝ) * R ≤ (d : ℝ) / 5 := by
      calc (d : ℝ) ^ 2 * (6 / 5 : ℝ) * R ≤ (d : ℝ) ^ 2 * (6 / 5 : ℝ) * (1 / (6 * (d : ℝ))) := by
            gcongr
        _ = (d : ℝ) / 5 := by field_simp [hd_posR.ne']
    linarith
  obtain ⟨z, hz_ball, hz_root⟩ := exists_root_arcCenter_ball (by omega) hs_pos hR_pos
    zero_le_one (le_min le_rfl (by linarith)) hs_lo (by norm_num) hterm1 hpow_d2 hpow_d3 hmain
  have hzc : ‖z - c‖ < R := mem_ball_iff_norm.mp hz_ball
  refine ⟨z, mem_outsideUnitRoots.mpr ⟨hz_root, ?_⟩, ?_⟩
  · have htri := norm_add_le z (c - z)
    rw [show z + (c - z) = c by ring, norm_sub_rev] at htri
    rw [norm_arcCenter d k hs_pos] at htri
    have : R ≤ (r - 1) / 2 := min_le_left _ _
    linarith
  · have hsin_gt : 1 / 2 < Real.sin θ := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hc_im : 1 / 2 < c.im := by rw [arcCenter_im]; nlinarith
    have h1 : (c - z).im ≤ |(c - z).im| := le_abs_self _
    have h2 : |(c - z).im| ≤ ‖c - z‖ := Complex.abs_im_le_norm (c - z)
    rw [Complex.sub_im] at h1 h2; rw [norm_sub_rev] at h2
    have hR_small : R < 1 / 2 := hR_le_6d.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)
    linarith

/-- **Proposition 8.2 (Part 1, non-real outer root)**: for every $d \ge 6$, `narayanaCharPoly d`
has at least one complex root $z$ with $1 < \|z\|$ and $0 < \mathrm{Im}(z)$. -/
theorem exists_nonreal_outsideUnitRoots {d : ℕ} (hd : 6 ≤ d) :
    ∃ z ∈ outsideUnitRoots d, 0 < z.im := by
  by_cases hd11 : d ≤ 11
  · exact exists_nonreal_root_deg_6_to_11 hd hd11
  · exact exists_nonreal_root_ge_12 (by omega)

/-- **Proposition 8.2 (Part 1, `arXiv:2206.00750v1`)**: for every $d \ge 6$, `narayanaCharPoly d`
has at least two distinct complex roots strictly outside the closed unit disk. -/
theorem two_le_card_outsideUnitRoots {d : ℕ} (hd : 6 ≤ d) :
    2 ≤ (outsideUnitRoots d).card := by
  obtain ⟨z, hz_mem, hz_im⟩ := exists_nonreal_outsideUnitRoots hd
  have hreal_mem : ((narayanaPosRoot d : ℝ) : ℂ) ∈ outsideUnitRoots d :=
    narayanaPosRoot_mem_outsideUnitRoots (by omega)
  have hne : z ≠ ((narayanaPosRoot d : ℝ) : ℂ) := by
    intro heq; have : z.im = 0 := by rw [heq]; simp
    linarith
  have hpair : ({z, ((narayanaPosRoot d : ℝ) : ℂ)} : Finset ℂ) ⊆ outsideUnitRoots d := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hz_mem
    · rw [Finset.mem_singleton.mp hw']; exact hreal_mem
  exact (Finset.card_pair hne) ▸ Finset.card_le_card hpair

/-! ### Proposition 8.2 (Part 2): Asymptotic Density $1 / 3$ Outside the Unit Disk -/

private lemma sin_ge_sin_delta {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (hlo : δ ≤ θ) (hhi : θ ≤ Real.pi - δ) : Real.sin δ ≤ Real.sin θ := by
  by_cases hhalf : θ ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hlo
  · push Not at hhalf; rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma card_Icc_real_ge (A B : ℝ) (hA : 0 ≤ A) :
    B - A - 1 ≤ ((Finset.Icc (Nat.ceil A) (Nat.floor B)).card : ℝ) := by
  rw [Nat.card_Icc]
  have hceil : (Nat.ceil A : ℝ) < A + 1 := Nat.ceil_lt_add_one hA
  have hfloor : B < (Nat.floor B : ℝ) + 1 := by
    by_cases hB : 0 ≤ B
    · exact Nat.lt_floor_add_one B
    · push Not at hB; rw [Nat.floor_of_nonpos hB.le, Nat.cast_zero, zero_add]; linarith
  have hcast : ((Nat.floor B : ℝ) + 1 - (Nat.ceil A : ℝ)) ≤
      ((Nat.floor B + 1 - Nat.ceil A : ℕ) : ℝ) := by
    by_cases hle : Nat.ceil A ≤ Nat.floor B + 1
    · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    · push Not at hle; rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero]
      have : (Nat.floor B : ℝ) + 1 < (Nat.ceil A : ℝ) := by exact_mod_cast hle
      linarith
  linarith

private lemma two_mul_card_le_of_injOn_pos_im {T : Finset ℂ}
    (hconj : ∀ z ∈ T, starRingEnd ℂ z ∈ T) {U : Finset ℕ} (f : ℕ → ℂ)
    (hmem : ∀ k ∈ U, f k ∈ T ∧ 0 < (f k).im) (hinj : Set.InjOn f U) :
    2 * U.card ≤ T.card := by
  classical
  let S₁ : Finset ℂ := U.image f; let S₂ : Finset ℂ := S₁.image (starRingEnd ℂ)
  have hS₁_card : S₁.card = U.card := Finset.card_image_of_injOn hinj
  have hS₂_card : S₂.card = S₁.card :=
    Finset.card_image_of_injective _ (RingHom.injective (starRingEnd ℂ))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hz2
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hw
    have him1 := (hmem k₁ hk₁).2; have him2 := (hmem k₂ hk₂).2
    have hw_im := congrArg Complex.im hw_eq
    rw [Complex.conj_im] at hw_im; linarith
  have hsub : S₁ ∪ S₂ ⊆ T := by
    intro z hz; rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h; exact (hmem k hk).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw; exact hconj _ (hmem k hk).1
  calc 2 * U.card = S₁.card + S₂.card := by rw [hS₂_card, hS₁_card]; ring
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

private lemma mem_arc_Icc_angle {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} {k : ℕ}
    (hk : k ∈ Finset.Icc (Nat.ceil (((2 * (d : ℝ) - 1) * (a / Real.pi) + 1) / 4))
      (Nat.floor (((2 * (d : ℝ) - 1) * (b / Real.pi) + 1) / 4)))
    (hb : 0 ≤ ((2 * (d : ℝ) - 1) * (b / Real.pi) + 1) / 4) :
    a ≤ arcAngle d k ∧ arcAngle d k ≤ b := by
  rw [Finset.mem_Icc] at hk
  have hk_lo := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk.1)
  have hk_hi := le_trans (Nat.cast_le.mpr hk.2) (Nat.floor_le hb)
  have hd_pos : 0 < 2 * (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  dsimp [arcAngle]
  constructor
  · rw [le_div_iff₀ hd_pos]
    calc a * (2 * (d : ℝ) - 1) = (2 * (d : ℝ) - 1) * (a / Real.pi) * Real.pi := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (4 * (k : ℝ) - 1) * Real.pi := mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
  · rw [div_le_iff₀ hd_pos]
    calc (4 * (k : ℝ) - 1) * Real.pi
      _ ≤ (2 * (d : ℝ) - 1) * (b / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
      _ = b * (2 * (d : ℝ) - 1) := by field_simp [Real.pi_pos.ne']

private lemma arc_root_count_lower {d : ℕ} (hd : 2 ≤ d) {δ a b r₀ Rmax : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi / 2) (ha : δ ≤ a) (hb : b ≤ Real.pi - δ)
    (hab : a ≤ b) (hr₀_pos : 0 < r₀)
    {T : Finset ℂ} (hconj : ∀ z ∈ T, starRingEnd ℂ z ∈ T)
    (R : ℕ → ℝ) (hR_le : ∀ k, R k ≤ Rmax)
    (hR_sep : Rmax + Rmax ≤ 4 * r₀ / (d : ℝ)) (hR_im : Rmax < r₀ * Real.sin δ)
    (harc : ∀ k ∈ Finset.Icc (Nat.ceil (((2 * (d : ℝ) - 1) * (a / Real.pi) + 1) / 4))
        (Nat.floor (((2 * (d : ℝ) - 1) * (b / Real.pi) + 1) / 4)),
      r₀ ≤ arcRadius d k ∧ ∃ z ∈ ball (arcCenter d k) (R k), z ∈ T) :
    (d : ℝ) * ((b - a) / Real.pi) - 3 ≤ (T.card : ℝ) := by
  let A := ((2 * (d : ℝ) - 1) * (a / Real.pi) + 1) / 4
  let B := ((2 * (d : ℝ) - 1) * (b / Real.pi) + 1) / 4
  let U := Finset.Icc (Nat.ceil A) (Nat.floor B)
  have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_nn : 0 ≤ 2 * (d : ℝ) - 1 := by linarith
  have hA_nn : 0 ≤ A :=
    div_nonneg (add_nonneg (mul_nonneg hd_nn (div_nonneg (by linarith) Real.pi_pos.le))
      zero_le_one) (by norm_num)
  have hB_nn : 0 ≤ B :=
    div_nonneg (add_nonneg (mul_nonneg hd_nn (div_nonneg (by linarith) Real.pi_pos.le))
      zero_le_one) (by norm_num)
  have hU_θ : ∀ k ∈ U, δ ≤ arcAngle d k ∧ arcAngle d k ≤ Real.pi - δ := fun k hk ↦
    let ⟨h1, h2⟩ := mem_arc_Icc_angle hd hk hB_nn; ⟨le_trans ha h1, le_trans h2 hb⟩
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  classical
  let f : ℕ → ℂ := fun k ↦ if hk : k ∈ U then (harc k hk).2.choose else 0
  have hf_ball : ∀ k ∈ U, f k ∈ ball (arcCenter d k) (R k) := fun k hk ↦ by
    dsimp [f]; split_ifs; exact (harc k hk).2.choose_spec.1
  have hf_mem : ∀ k ∈ U, f k ∈ T ∧ 0 < (f k).im := fun k hk ↦ by
    refine ⟨by dsimp [f]; split_ifs; exact (harc k hk).2.choose_spec.2, ?_⟩
    have hzc : ‖f k - arcCenter d k‖ < R k := mem_ball_iff_norm.mp (hf_ball k hk)
    obtain ⟨hθ_lo, hθ_hi⟩ := hU_θ k hk
    have hsin_θ := sin_ge_sin_delta hδ0.le hδpi hθ_lo hθ_hi
    have hc_im : r₀ * Real.sin δ ≤ (arcCenter d k).im := by
      rw [arcCenter_im]
      exact mul_le_mul (harc k hk).1 hsin_θ hsin_δ_pos.le (by linarith [(harc k hk).1])
    have h1 : (arcCenter d k - f k).im ≤ |(arcCenter d k - f k).im| := le_abs_self _
    have h2 : |(arcCenter d k - f k).im| ≤ ‖arcCenter d k - f k‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at h1 h2; rw [norm_sub_rev] at h2
    have := hR_le k; linarith
  have hinj : Set.InjOn f U := by
    intro k₁ hk₁ k₂ hk₂ heq; by_contra hne
    have hθ₁ := hU_θ k₁ hk₁; have hθ₂ := hU_θ k₂ hk₂
    have hs₁ : 0 < arcChord d k₁ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos]))
    have hs₂ : 0 < arcChord d k₂ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos]))
    have hdist_ge := dist_arcCenter_ge hd hne (by linarith) (by linarith [Real.pi_pos])
      (by linarith) (by linarith [Real.pi_pos])
      (arcRadius_pos d k₁ hs₁) (arcRadius_pos d k₂ hs₂)
    have hmin : r₀ ≤ min (arcRadius d k₁) (arcRadius d k₂) :=
      le_min (harc k₁ hk₁).1 (harc k₂ hk₂).1
    have hd_pos : (0 : ℝ) < d := by positivity
    have hsep : R k₁ + R k₂ ≤ ‖arcCenter d k₁ - arcCenter d k₂‖ := by
      calc R k₁ + R k₂ ≤ Rmax + Rmax := add_le_add (hR_le k₁) (hR_le k₂)
        _ ≤ 4 * r₀ / (d : ℝ) := hR_sep
        _ ≤ 4 * min (arcRadius d k₁) (arcRadius d k₂) / (d : ℝ) := by gcongr
        _ ≤ ‖arcCenter d k₁ - arcCenter d k₂‖ := hdist_ge
    have hb₁ := mem_ball_iff_norm.mp (hf_ball k₁ hk₁)
    have hb₂ := mem_ball_iff_norm.mp (hf_ball k₂ hk₂)
    have htri : ‖arcCenter d k₁ - arcCenter d k₂‖ ≤
        ‖f k₁ - arcCenter d k₁‖ + ‖f k₂ - arcCenter d k₂‖ := by
      have hid : arcCenter d k₁ - arcCenter d k₂ =
          (f k₂ - arcCenter d k₂) - (f k₁ - arcCenter d k₁) := by rw [heq]; ring
      rw [hid]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith
  have hcard_le : 2 * U.card ≤ T.card :=
    two_mul_card_le_of_injOn_pos_im hconj f hf_mem hinj
  have hU_ge : B - A - 1 ≤ (U.card : ℝ) := card_Icc_real_ge A B hA_nn
  have h2U_cast : 2 * (B - A - 1) ≤ (T.card : ℝ) := by
    have : (2 : ℝ) * (U.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hBA_eq : 2 * (B - A - 1) =
      (d : ℝ) * ((b - a) / Real.pi) - (1 / 2 * ((b - a) / Real.pi) + 2) := by
    dsimp [A, B]; field_simp [Real.pi_pos.ne']; ring
  have hcoeff : (b - a) / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith
  linarith

private lemma outer_arc_card_lower {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 12) :
    ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
      (d : ℝ) * (1 / 3 - 2 * δ / Real.pi) - 3 ≤ ((outsideUnitRoots d).card : ℝ) := by
  let s₀ : ℝ := 2 * Real.sin (δ / 2)
  have hs₀_pos : 0 < s₀ :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hs₀_lt : s₀ < 1 := by
    have h1 := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (show δ / 2 < Real.pi / 6 by linarith)
    rw [Real.sin_pi_div_six] at h1; dsimp [s₀]; linarith
  let L₀ : ℝ := -Real.log s₀
  have hL₀_pos : 0 < L₀ := neg_pos.mpr (Real.log_neg hs₀_pos hs₀_lt)
  let C₀ : ℝ := max 4 (128 * L₀ / s₀)
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  obtain ⟨D_A, hD_A⟩ := exists_nat_gt (2 * L₀ + 1)
  obtain ⟨D_B, hD_B⟩ := exists_nat_gt ((8 * (C₀ + 1)) / (7 * s₀))
  obtain ⟨D_C, hD_C⟩ := exists_nat_gt (1 / (16 * Real.sin δ))
  refine ⟨max 6 (max D_A (max D_B D_C)), fun d hd ↦ ?_⟩
  have hd6 : 6 ≤ d := le_trans (le_max_left _ _) hd
  have hd6R : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd_A : 2 * L₀ + 1 < d := lt_of_lt_of_le hD_A
    (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd)))
  have hd_B : 8 * (C₀ + 1) / (7 * s₀) < d := lt_of_lt_of_le hD_B (Nat.cast_le.mpr
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))))
  have hd_C : 1 / (16 * Real.sin δ) < d := lt_of_lt_of_le hD_C (Nat.cast_le.mpr
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))))
  let R : ℕ → ℝ := fun k ↦ min ((arcRadius d k - 1) / 2) (s₀ / (16 * (d : ℝ)))
  have hR_le : ∀ k, R k ≤ s₀ / (16 * (d : ℝ)) := fun k ↦ min_le_right _ _
  have hd_pos : (0 : ℝ) < d := by positivity
  have hR_sep : s₀ / (16 * (d : ℝ)) + s₀ / (16 * (d : ℝ)) ≤ 4 * 1 / (d : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hd_pos]; nlinarith
  have hR_im : s₀ / (16 * (d : ℝ)) < 1 * Real.sin δ := by
    have h1 : 1 < 16 * Real.sin δ * (d : ℝ) := (div_lt_iff₀' (by positivity)).mp hd_C
    calc s₀ / (16 * (d : ℝ)) ≤ 1 / (16 * (d : ℝ)) := by gcongr
      _ < 1 * Real.sin δ := by rw [one_mul, div_lt_iff₀ (by positivity)]; linarith [h1]
  have harc : ∀ k ∈ Finset.Icc (Nat.ceil (((2 * (d : ℝ) - 1) * (δ / Real.pi) + 1) / 4))
      (Nat.floor (((2 * (d : ℝ) - 1) * ((Real.pi / 3 - δ) / Real.pi) + 1) / 4)),
      1 ≤ arcRadius d k ∧ ∃ z ∈ ball (arcCenter d k) (R k), z ∈ outsideUnitRoots d := fun k hk ↦ by
    have hB_nn : 0 ≤ ((2 * (d : ℝ) - 1) * ((Real.pi / 3 - δ) / Real.pi) + 1) / 4 := by
      have : 0 ≤ (Real.pi / 3 - δ) / Real.pi := div_nonneg (by linarith [Real.pi_pos])
        Real.pi_pos.le
      have : 0 ≤ 2 * (d : ℝ) - 1 := by linarith
      positivity
    obtain ⟨hθ_lo, hθ_hi⟩ := mem_arc_Icc_angle (by omega) hk hB_nn
    set r := arcRadius d k
    have hs_ge : s₀ ≤ arcChord d k := by
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (show δ / 2 ≤ arcAngle d k / 2 by linarith)
      dsimp [arcChord, s₀]; linarith
    have hs_lt : arcChord d k < 1 := by
      have hsin := Real.strictMonoOn_sin ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (show arcAngle d k / 2 < Real.pi / 6 by linarith)
      rw [Real.sin_pi_div_six] at hsin; dsimp [arcChord]; linarith
    have hs_pos : 0 < arcChord d k := lt_of_lt_of_le hs₀_pos hs_ge
    have hr_gt : 1 < r := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hs_pos hs_lt
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
    have hlog_le : -Real.log (arcChord d k) ≤ L₀ := by
      have := Real.log_le_log hs₀_pos hs_ge; dsimp [L₀]; linarith
    have hd_sub : 0 < (d : ℝ) - 1 := by linarith
    have hx_half : L₀ / ((d : ℝ) - 1) ≤ 1 / 2 := by rw [div_le_iff₀ hd_sub]; linarith
    have hr_le : r ≤ 1 + 2 * (L₀ / ((d : ℝ) - 1)) := by
      have hr_exp : r = Real.exp (-Real.log (arcChord d k) / ((d : ℝ) - 1)) := by
        dsimp [r, arcRadius]; rw [Real.rpow_def_of_pos hs_pos]; congr 1; ring
      have hx_nn : 0 ≤ L₀ / ((d : ℝ) - 1) := div_nonneg hL₀_pos.le hd_sub.le
      have hinv : (1 - L₀ / ((d : ℝ) - 1))⁻¹ ≤ 1 + 2 * (L₀ / ((d : ℝ) - 1)) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      rw [hr_exp]
      exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hlog_le hd_sub.le)).trans
        ((exp_le_inv_one_sub (by linarith)).trans hinv)
    have hr_pos : 0 < r := by linarith
    have hr_le_2 : r ≤ 2 := by linarith
    have hR_pos : 0 < R k := lt_min (by linarith) (by positivity)
    have hRr : R k / r ≤ (1 / 8) / (d : ℝ) := by
      calc R k / r ≤ R k / 1 := div_le_div_of_nonneg_left hR_pos.le zero_lt_one hr_gt.le
        _ ≤ s₀ / (16 * (d : ℝ)) := by simpa using hR_le k
        _ ≤ 2 / (16 * (d : ℝ)) := by gcongr; linarith
        _ = (1 / 8) / (d : ℝ) := by ring
    have hpow_d2 : (r + R k) ^ (d - 2) ≤ 2 * r ^ (d - 2) :=
      pow_add_le_mul_pow hr_pos hR_pos.le (by omega) (by norm_num) (by norm_num) hRr hd_pos
        (by norm_num)
    have hpow_d3 : (r + R k) ^ (d - 3) ≤ 2 * r ^ (d - 2) := by
      have h1 := pow_add_le_mul_pow (m := d - 3) hr_pos hR_pos.le (by omega) (by norm_num)
        (by norm_num) hRr hd_pos (B := 2) (by norm_num)
      have h2 : r ^ (d - 3) ≤ r ^ (d - 2) := pow_le_pow_right₀ hr_gt.le (by omega)
      nlinarith
    have hterm1 : |r - 1| * r / R k ≤ C₀ := by
      rw [abs_of_pos (sub_pos.mpr hr_gt)]
      by_cases hmin : (r - 1) / 2 ≤ s₀ / (16 * (d : ℝ))
      · have hR_eq : R k = (r - 1) / 2 := min_eq_left hmin
        rw [hR_eq]; have hne : r - 1 ≠ 0 := by linarith
        calc (r - 1) * r / ((r - 1) / 2) = 2 * r := by field_simp [hne]
          _ ≤ 4 := by linarith
          _ ≤ C₀ := le_max_left _ _
      · push Not at hmin
        have hR_eq : R k = s₀ / (16 * (d : ℝ)) := min_eq_right hmin.le
        rw [hR_eq]
        have hd2 : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hd_sub]; linarith
        have hr1 : r - 1 ≤ 2 * L₀ / ((d : ℝ) - 1) := by
          rw [mul_div_assoc'] at hr_le; linarith
        calc (r - 1) * r / (s₀ / (16 * (d : ℝ)))
          _ = (r - 1) * r * (16 * (d : ℝ)) / s₀ := by rw [div_div_eq_mul_div]
          _ ≤ (2 * L₀ / ((d : ℝ) - 1)) * 2 * (16 * (d : ℝ)) / s₀ := by gcongr
          _ = 64 * L₀ / s₀ * ((d : ℝ) / ((d : ℝ) - 1)) := by ring
          _ ≤ 64 * L₀ / s₀ * 2 := by gcongr
          _ = 128 * L₀ / s₀ := by ring
          _ ≤ C₀ := le_max_right _ _
    have hmain : C₀ + (d : ℝ) ^ 2 * 2 * R k < (d : ℝ) * 1 * s₀ - 1 := by
      have hrem_d : (d : ℝ) ^ 2 * 2 * R k ≤ (d : ℝ) * s₀ / 8 := by
        calc (d : ℝ) ^ 2 * 2 * R k ≤ (d : ℝ) ^ 2 * 2 * (s₀ / (16 * (d : ℝ))) := by
              gcongr; exact hR_le k
          _ = (d : ℝ) * s₀ / 8 := by field_simp [hd_pos.ne']; ring
      have : 8 * (C₀ + 1) < 7 * s₀ * (d : ℝ) := (div_lt_iff₀' (by positivity)).mp hd_B
      linarith
    obtain ⟨z, hz_ball, hz_root⟩ := exists_root_arcCenter_ball (by omega) hs_pos hR_pos
      zero_le_one (le_min le_rfl hr_gt.le) hs_ge (by norm_num) hterm1 hpow_d2 hpow_d3 hmain
    have hzc : ‖z - arcCenter d k‖ < R k := mem_ball_iff_norm.mp hz_ball
    have htri := norm_add_le z (arcCenter d k - z)
    rw [show z + (arcCenter d k - z) = arcCenter d k by ring, norm_sub_rev,
      norm_arcCenter d k hs_pos] at htri
    have hR1 : R k ≤ (r - 1) / 2 := min_le_left _ _
    exact ⟨hr_gt.le, z, hz_ball, mem_outsideUnitRoots.mpr ⟨hz_root, by linarith⟩⟩
  have hcnt := arc_root_count_lower (a := δ) (b := Real.pi / 3 - δ)
    (by omega) hδ0 (by linarith) le_rfl (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) zero_lt_one (fun _ hw ↦ conj_mem_outsideUnitRoots hw) R hR_le
    hR_sep hR_im harc
  rwa [show (Real.pi / 3 - δ - δ) / Real.pi = 1 / 3 - 2 * δ / Real.pi by
    field_simp [Real.pi_pos.ne']; ring] at hcnt

private lemma inner_arc_card_lower {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 12) :
    ∃ D₁ : ℕ, ∀ d : ℕ, D₁ ≤ d →
      (d : ℝ) * (2 / 3 - 2 * δ / Real.pi) - 3 ≤ ((innerUnitRoots d).card : ℝ) := by
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  obtain ⟨D_C, hD_C⟩ := exists_nat_gt (5 / (24 * Real.sin δ))
  refine ⟨max 26 D_C, fun d hd ↦ ?_⟩
  have hd26 : 26 ≤ d := le_trans (le_max_left _ _) hd
  have hd26R : (26 : ℝ) ≤ d := by exact_mod_cast hd26
  have hd_C : 5 / (24 * Real.sin δ) < d :=
    lt_of_lt_of_le hD_C (Nat.cast_le.mpr (le_trans (le_max_right _ _) hd))
  let R : ℕ → ℝ := fun k ↦ min ((1 - arcRadius d k) / 2) (1 / (6 * (d : ℝ)))
  have hR_le : ∀ k, R k ≤ 1 / (6 * (d : ℝ)) := fun k ↦ min_le_right _ _
  have hd_pos : (0 : ℝ) < d := by positivity
  have hR_sep : 1 / (6 * (d : ℝ)) + 1 / (6 * (d : ℝ)) ≤ 4 * (4 / 5 : ℝ) / (d : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hd_pos]; linarith
  have hR_im : 1 / (6 * (d : ℝ)) < (4 / 5 : ℝ) * Real.sin δ := by
    have h1 : 5 < 24 * Real.sin δ * (d : ℝ) := (div_lt_iff₀' (by positivity)).mp hd_C
    rw [div_lt_iff₀ (by positivity)]; linarith
  have harc : ∀ k ∈ Finset.Icc (Nat.ceil (((2 * (d : ℝ) - 1) *
      ((Real.pi / 3 + δ) / Real.pi) + 1) / 4))
      (Nat.floor (((2 * (d : ℝ) - 1) * ((Real.pi - δ) / Real.pi) + 1) / 4)),
      (4 / 5 : ℝ) ≤ arcRadius d k ∧ ∃ z ∈ ball (arcCenter d k) (R k), z ∈ innerUnitRoots d :=
    fun k hk ↦ by
      have hB_nn : 0 ≤ ((2 * (d : ℝ) - 1) * ((Real.pi - δ) / Real.pi) + 1) / 4 := by
        have : 0 ≤ (Real.pi - δ) / Real.pi := div_nonneg (by linarith [Real.pi_pos]) Real.pi_pos.le
        have : 0 ≤ 2 * (d : ℝ) - 1 := by linarith
        positivity
      obtain ⟨hθ_lo, hθ_hi⟩ := mem_arc_Icc_angle (by omega) hk hB_nn
      set r := arcRadius d k
      have hs_gt : 1 < arcChord d k := by
        have hsin := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith⟩ (show Real.pi / 6 < arcAngle d k / 2 by linarith)
        rw [Real.sin_pi_div_six] at hsin; dsimp [arcChord]; linarith
      have hs_lt : arcChord d k < 2 := by
        have hsin := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (show arcAngle d k / 2 < Real.pi / 2 by linarith)
        rw [Real.sin_pi_div_two] at hsin; dsimp [arcChord]; linarith
      have hd_sub : 0 < (d : ℝ) - 1 := by linarith
      have hr_lt : r < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hs_gt (div_neg_of_neg_of_pos (by norm_num) hd_sub)
      have hlog_le : Real.log (arcChord d k) ≤ 1 := by
        have h1 := Real.log_le_log (by linarith) hs_lt.le
        have h2 := Real.log_le_sub_one_of_pos two_pos
        linarith
      have h1_sub_r : 1 - 1 / ((d : ℝ) - 1) ≤ r := by
        have hr_exp : r = Real.exp (-Real.log (arcChord d k) / ((d : ℝ) - 1)) := by
          dsimp [r, arcRadius]; rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
        rw [hr_exp]
        have hneg : -(1 / ((d : ℝ) - 1)) ≤ -Real.log (arcChord d k) / ((d : ℝ) - 1) := by
          rw [neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_right hlog_le hd_sub.le
        calc 1 - 1 / ((d : ℝ) - 1) ≤ Real.exp (-(1 / ((d : ℝ) - 1))) := by
              linarith [Real.add_one_le_exp (-(1 / ((d : ℝ) - 1)))]
          _ ≤ Real.exp (-Real.log (arcChord d k) / ((d : ℝ) - 1)) := Real.exp_le_exp.mpr hneg
      have hr_ge : 4 / 5 ≤ r := by
        have : 1 / ((d : ℝ) - 1) ≤ 1 / 5 := by rw [div_le_div_iff₀ hd_sub (by norm_num)]; linarith
        linarith
      have hs_pos : 0 < arcChord d k := by linarith
      have hr_pos : 0 < r := by linarith
      have hR_pos : 0 < R k := lt_min (by linarith) (by positivity)
      have hRr : R k / r ≤ (1 / 4) / (d : ℝ) := by
        calc R k / r ≤ (1 / (6 * (d : ℝ))) / (4 / 5) := by gcongr; exact hR_le k
          _ = 5 / (24 * (d : ℝ)) := by ring
          _ ≤ (1 / 4) / (d : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hpow_d2 : (r + R k) ^ (d - 2) ≤ (5 / 3 : ℝ) * r ^ (d - 2) :=
        pow_add_le_mul_pow hr_pos hR_pos.le (by omega) (by norm_num) (by norm_num) hRr hd_pos
          (by norm_num)
      have hpow_d3 : (r + R k) ^ (d - 3) ≤ (5 / 3 : ℝ) * r ^ (d - 2) := by
        have h1 := pow_add_le_mul_pow (m := d - 3) hr_pos hR_pos.le (by omega) (by norm_num)
          (by norm_num) hRr hd_pos (B := 4 / 3) (by norm_num)
        have h2 : r ^ (d - 3) ≤ (5 / 4 : ℝ) * r ^ (d - 2) := by
          rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
          have hr_inv : 1 ≤ (5 / 4 : ℝ) * r := by linarith
          calc r ^ (d - 3) = 1 * r ^ (d - 3) := (one_mul _).symm
            _ ≤ ((5 / 4 : ℝ) * r) * r ^ (d - 3) :=
                mul_le_mul_of_nonneg_right hr_inv (pow_nonneg hr_pos.le _)
            _ = (5 / 4 : ℝ) * (r ^ (d - 3) * r) := by ring
        nlinarith
      have hterm1 : |r - 1| * r / R k ≤ 12 := by
        rw [abs_of_neg (sub_neg.mpr hr_lt), neg_sub]
        by_cases hmin : (1 - r) / 2 ≤ 1 / (6 * (d : ℝ))
        · have hR_eq : R k = (1 - r) / 2 := min_eq_left hmin
          rw [hR_eq]; have hne : 1 - r ≠ 0 := by linarith
          calc (1 - r) * r / ((1 - r) / 2) = 2 * r := by field_simp [hne]
            _ ≤ 12 := by linarith
        · push Not at hmin
          have hR_eq : R k = 1 / (6 * (d : ℝ)) := min_eq_right hmin.le
          rw [hR_eq]
          have hd2 : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hd_sub]; linarith
          calc (1 - r) * r / (1 / (6 * (d : ℝ)))
            _ = (1 - r) * r * (6 * (d : ℝ)) := by rw [one_div, div_inv_eq_mul]
            _ ≤ (1 / ((d : ℝ) - 1)) * 1 * (6 * (d : ℝ)) := by gcongr; linarith
            _ = 6 * ((d : ℝ) / ((d : ℝ) - 1)) := by ring
            _ ≤ 12 := by linarith
      have hmain : (12 : ℝ) + (d : ℝ) ^ 2 * (5 / 3) * R k < (d : ℝ) * (4 / 5) * 1 - 1 := by
        have hrem_d : (d : ℝ) ^ 2 * (5 / 3 : ℝ) * R k ≤ 5 / 18 * (d : ℝ) := by
          calc (d : ℝ) ^ 2 * (5 / 3 : ℝ) * R k
            _ ≤ (d : ℝ) ^ 2 * (5 / 3 : ℝ) * (1 / (6 * (d : ℝ))) := by gcongr; exact hR_le k
            _ = 5 / 18 * (d : ℝ) := by field_simp [hd_pos.ne']; ring
        linarith
      obtain ⟨z, hz_ball, hz_root⟩ := exists_root_arcCenter_ball (by omega) hs_pos hR_pos
        (by norm_num) (le_min (by linarith) hr_ge) hs_gt.le (by norm_num) hterm1 hpow_d2
        hpow_d3 hmain
      have hzc : ‖z - arcCenter d k‖ < R k := mem_ball_iff_norm.mp hz_ball
      have htri : ‖z‖ ≤ ‖arcCenter d k‖ + ‖z - arcCenter d k‖ := by
        simpa using norm_add_le (arcCenter d k) (z - arcCenter d k)
      rw [norm_arcCenter d k hs_pos] at htri
      have hR1 : R k ≤ (1 - r) / 2 := min_le_left _ _
      exact ⟨hr_ge, z, hz_ball, mem_innerUnitRoots.mpr ⟨hz_root, by linarith⟩⟩
  have hcnt := arc_root_count_lower (a := Real.pi / 3 + δ) (b := Real.pi - δ)
    (by omega) hδ0 (by linarith) (by linarith [Real.pi_pos]) le_rfl
    (by linarith [Real.pi_pos]) (by norm_num)
    (fun _ hw ↦ conj_mem_innerUnitRoots hw) R hR_le hR_sep hR_im harc
  rwa [show (Real.pi - δ - (Real.pi / 3 + δ)) / Real.pi = 2 / 3 - 2 * δ / Real.pi by
    field_simp [Real.pi_pos.ne']; ring] at hcnt

/-- **Proposition 8.2 (Part 2, `arXiv:2206.00750v1`)**: as $d \to \infty$, the proportion
`((outsideUnitRoots d).card : ℝ) / (d : ℝ)` of roots of `narayanaCharPoly d` strictly outside the
unit disk converges to $1 / 3$. -/
theorem tendsto_card_outsideUnitRoots_div :
    Tendsto (fun d : ℕ ↦ ((outsideUnitRoots d).card : ℝ) / (d : ℝ)) atTop (𝓝 (1 / 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (Real.pi / 24) (ε * Real.pi / 8)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδpi : δ < Real.pi / 12 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hδ_eps : 2 * δ / Real.pi ≤ ε / 4 := by
    have h1 : δ ≤ ε * Real.pi / 8 := min_le_right _ _
    rw [div_le_iff₀ Real.pi_pos]; linarith
  obtain ⟨D₀, hD₀⟩ := outer_arc_card_lower hδ0 hδpi
  obtain ⟨D₁, hD₁⟩ := inner_arc_card_lower hδ0 hδpi
  obtain ⟨D₂, hD₂⟩ := exists_nat_gt (3 / (ε / 4))
  refine ⟨max 1 (max D₀ (max D₁ D₂)), fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hdD₀ : D₀ ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd)
  have hdD₁ : D₁ ≤ d := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))
  have hdD₂ : 3 / (ε / 4) < d := lt_of_lt_of_le hD₂ (Nat.cast_le.mpr
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))))
  have hd_pos : (0 : ℝ) < d := by positivity
  have h3d : 3 / (d : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hd_pos]
    have : 3 < (ε / 4) * (d : ℝ) := (div_lt_iff₀' (by positivity)).mp hdD₂
    linarith
  have hout := hD₀ d hdD₀
  have hin := hD₁ d hdD₁
  have hsum : ((outsideUnitRoots d).card : ℝ) + ((innerUnitRoots d).card : ℝ) ≤ d := by
    exact_mod_cast card_outsideUnitRoots_add_innerUnitRoots_le hd1
  have hlo : 1 / 3 - 2 * δ / Real.pi - 3 / (d : ℝ) ≤ ((outsideUnitRoots d).card : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc (1 / 3 - 2 * δ / Real.pi - 3 / (d : ℝ)) * (d : ℝ)
      _ = (d : ℝ) * (1 / 3 - 2 * δ / Real.pi) - 3 := by field_simp [hd_pos.ne']
      _ ≤ ((outsideUnitRoots d).card : ℝ) := hout
  have hhi : ((outsideUnitRoots d).card : ℝ) / (d : ℝ) ≤ 1 / 3 + 2 * δ / Real.pi + 3 / (d : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc ((outsideUnitRoots d).card : ℝ)
      _ ≤ (d : ℝ) - ((innerUnitRoots d).card : ℝ) := by linarith
      _ ≤ (d : ℝ) - ((d : ℝ) * (2 / 3 - 2 * δ / Real.pi) - 3) := by linarith
      _ = (1 / 3 + 2 * δ / Real.pi + 3 / (d : ℝ)) * (d : ℝ) := by field_simp [hd_pos.ne']; ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2206_00750
