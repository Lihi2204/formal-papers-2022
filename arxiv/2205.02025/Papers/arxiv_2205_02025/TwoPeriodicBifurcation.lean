module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.FixedPointBifurcation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Subcritical Uniqueness and Supercritical Pitchfork Bifurcation of `hcIteratedMap`

This module completes the real-analytic bifurcation analysis of the two-periodic hard-core tree
recursion `A = hcMap k Λ B`, `B = hcMap k Λ A` (`hcIteratedMap k Λ x = x`) from Section 4
(`lines 688–702` and `lines 761–765`) of R. M. Khakimov, M. T. Makhammadaliev, and U. A. Rozikov,
*Gibbs measures for HC-model with a countable set of spin values on a Cayley tree*
(`arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `deriv_hcIteratedMap_le_one_of_le_hcCriticalActivity`,
  `strictAntiOn_hcIteratedMap_sub_id_of_le_hcCriticalActivity`,
  `hcIteratedMap_fixedPoint_iff_of_le_hcCriticalActivity`,
  `hcMap_two_cycle_eq_of_le_hcCriticalActivity`: subcritical and critical uniqueness (`0 < Λ ≤
  hcCriticalActivity k`).
* `existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity`, `hcLowerFixedPoint`,
  `hcUpperFixedPoint`, `hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint`,
  `fixedPoints_hcIteratedMap_eq_of_gt_hcCriticalActivity`,
  `hcMap_two_cycle_iff_of_gt_hcCriticalActivity`: supercritical pitchfork bifurcation
  (`hcCriticalActivity k < Λ`).
* `one_lt_deriv_hcIteratedMap_hcUniqueFixedPoint`, `deriv_hcIteratedMap_lt_one_of_mem_outer`,
  `tendsto_hcLowerFixedPoint_hcCriticalActivity`, `tendsto_hcUpperFixedPoint_hcCriticalActivity`,
  `tendsto_hcUniqueFixedPoint_hcCriticalActivity`: stability and critical limit of the three
  fixed points.
* `hcLowerFixedPoint_two_eq`, `hcUpperFixedPoint_two_eq`: closed-form quadratic roots for `k = 2`.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 4 (`\label{e16}`, `lines 688–702`):
    `deriv_hcIteratedMap_le_one_of_le_hcCriticalActivity`,
    `hcIteratedMap_fixedPoint_iff_of_le_hcCriticalActivity`,
    `hcMap_two_cycle_eq_of_le_hcCriticalActivity`,
    `existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity`,
    `fixedPoints_hcIteratedMap_eq_of_gt_hcCriticalActivity`,
    `hcMap_two_cycle_iff_of_gt_hcCriticalActivity`,
    `one_lt_deriv_hcIteratedMap_hcUniqueFixedPoint`,
    `deriv_hcIteratedMap_lt_one_of_mem_outer`,
    `tendsto_hcLowerFixedPoint_hcCriticalActivity`,
    `tendsto_hcUpperFixedPoint_hcCriticalActivity`.
  * Section 4 (`\label{e19}`, `lines 761–765`): `hcLowerFixedPoint_two_eq`,
    `hcUpperFixedPoint_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2205_02025

/-! ### Subcritical and critical regime (`0 < Λ ≤ hcCriticalActivity k`) -/

private lemma hcAuxDenom_inflection_pow_eq {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    ((hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1)) ^ k =
      (k : ℝ) ^ (2 * k) * Λ ^ (k + 1) * (hcCriticalActivity k) ^ (k - 1) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set t := 1 + hcInflectionPoint k Λ
  have ht_pos : 0 < t := one_add_hcInflectionPoint_pos hk hΛ
  have htk : t ^ k = ((k : ℝ) - 1) * Λ := one_add_hcInflectionPoint_pow hk hΛ
  have hu_eq : hcAuxDenom k Λ (hcInflectionPoint k Λ) = t * (k : ℝ) / ((k : ℝ) - 1) := by
    have hpow_sub : t ^ k = t ^ (k - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    have hΛ_eq : Λ = t ^ k / ((k : ℝ) - 1) := (eq_div_iff hk1.ne').mpr (by linarith [htk])
    rw [hcAuxDenom_def, hcMap_def]
    change t + Λ / t ^ (k - 1) = t * (k : ℝ) / ((k : ℝ) - 1)
    rw [hΛ_eq, hpow_sub]
    have ht_pow_ne : t ^ (k - 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
    field_simp
    ring
  have huk : (hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ k =
      ((k : ℝ) - 1) * Λ * (k : ℝ) ^ k / ((k : ℝ) - 1) ^ k := by
    rw [hu_eq, div_pow, mul_pow, htk]
  rw [pow_right_comm, huk, div_pow, mul_pow, mul_pow, hcCriticalActivity_def, div_pow,
    ← pow_mul, ← pow_mul, ← pow_mul]
  have hk1_nat : 1 ≤ k := by omega
  have hexp_num : k * (k + 1) = 2 * k + k * (k - 1) := by
    zify [hk1_nat]
    ring
  have hexp_den : 2 * k + k * (k - 1) = (k + 1) + (k + 1) * (k - 1) := by
    zify [hk1_nat]
    ring
  rw [hexp_num, pow_add]
  conv_lhs => rw [hexp_den, pow_add]
  have hden1 : ((k : ℝ) - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ hk1.ne'
  have hden2 : ((k : ℝ) - 1) ^ ((k + 1) * (k - 1)) ≠ 0 := pow_ne_zero _ hk1.ne'
  field_simp
  rw [mul_pow, ← pow_succ' ((k : ℝ) - 1) k, ← hexp_den, pow_add (k : ℝ),
    hexp_den, pow_add ((k : ℝ) - 1) (k + 1), add_mul k 1 (k - 1), one_mul,
    pow_add ((k : ℝ) - 1) (k * (k - 1)), pow_mul ((k : ℝ) - 1) k (k - 1), pow_succ Λ k]
  ring

private lemma hcAuxDenom_min_on_Ioi {k : ℕ} {Λ x : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ)
    (hx : -1 < x) :
    hcAuxDenom k Λ (hcInflectionPoint k Λ) ≤ hcAuxDenom k Λ x ∧
      (x ≠ hcInflectionPoint k Λ →
        hcAuxDenom k Λ (hcInflectionPoint k Λ) < hcAuxDenom k Λ x) := by
  have hxtilde : -1 < hcInflectionPoint k Λ := by
    linarith [one_add_hcInflectionPoint_pos hk hΛ]
  rcases lt_trichotomy x (hcInflectionPoint k Λ) with hlt | rfl | hgt
  · have hstrict := strictAntiOn_hcAuxDenom_Ioc hk hΛ ⟨hx, hlt.le⟩ ⟨hxtilde, le_rfl⟩ hlt
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · exact ⟨le_rfl, fun hne ↦ (hne rfl).elim⟩
  · have hstrict := strictMonoOn_hcAuxDenom_Ici hk hΛ le_rfl hgt.le hgt
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- When `0 < Λ ≤ hcCriticalActivity k` (`k ≥ 2`), `deriv (hcIteratedMap k Λ) x ≤ 1` for every
`x ≥ 0` (with strict inequality whenever `Λ < hcCriticalActivity k` or
`x ≠ hcInflectionPoint k Λ`). -/
theorem deriv_hcIteratedMap_le_one_of_le_hcCriticalActivity {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) (hle : Λ ≤ hcCriticalActivity k) {x : ℝ} (hx : 0 ≤ x) :
    deriv (hcIteratedMap k Λ) x ≤ 1 := by
  have hx1 : -1 < x := by linarith
  have hxtilde : -1 < hcInflectionPoint k Λ := by
    linarith [one_add_hcInflectionPoint_pos hk hΛ]
  have hu_pos : 0 < hcAuxDenom k Λ (hcInflectionPoint k Λ) :=
    hcAuxDenom_pos k hΛ.le hxtilde
  have hux_pos : 0 < hcAuxDenom k Λ x := hcAuxDenom_pos k hΛ.le hx1
  have hpow_lhs : ((k : ℝ) ^ 2 * Λ ^ 2) ^ k =
      (k : ℝ) ^ (2 * k) * Λ ^ (k + 1) * Λ ^ (k - 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    have hexp : (k + 1) + (k - 1) = 2 * k := by omega
    rw [hexp]
  have hpow_le : ((k : ℝ) ^ 2 * Λ ^ 2) ^ k ≤
      ((hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1)) ^ k := by
    rw [hpow_lhs, hcAuxDenom_inflection_pow_eq hk hΛ]
    have hpos_pref : 0 ≤ (k : ℝ) ^ (2 * k) * Λ ^ (k + 1) := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ.le hle (k - 1)) hpos_pref
  have hbase_le : (k : ℝ) ^ 2 * Λ ^ 2 ≤
      (hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1) := by
    by_contra hgt
    push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt (pow_nonneg hu_pos.le (k + 1)) (by omega : k ≠ 0)
    linarith
  have hux_ge : (hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1) ≤
      (hcAuxDenom k Λ x) ^ (k + 1) :=
    pow_le_pow_left₀ hu_pos.le (hcAuxDenom_min_on_Ioi hk hΛ hx1).1 (k + 1)
  rw [deriv_hcIteratedMap (by omega) hΛ.le hx1]
  have hden_eq : 1 + x + Λ / (1 + x) ^ (k - 1) = hcAuxDenom k Λ x := by
    rw [hcAuxDenom_def, hcMap_def]
  rw [hden_eq, div_le_one (pow_pos hux_pos (k + 1))]
  exact hbase_le.trans hux_ge

private lemma deriv_hcIteratedMap_lt_one_of_ne_inflection {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) (hle : Λ ≤ hcCriticalActivity k) {x : ℝ} (hx : 0 ≤ x)
    (hne : x ≠ hcInflectionPoint k Λ) :
    deriv (hcIteratedMap k Λ) x < 1 := by
  have hx1 : -1 < x := by linarith
  have hxtilde : -1 < hcInflectionPoint k Λ := by
    linarith [one_add_hcInflectionPoint_pos hk hΛ]
  have hu_pos : 0 < hcAuxDenom k Λ (hcInflectionPoint k Λ) :=
    hcAuxDenom_pos k hΛ.le hxtilde
  have hux_pos : 0 < hcAuxDenom k Λ x := hcAuxDenom_pos k hΛ.le hx1
  have hpow_lhs : ((k : ℝ) ^ 2 * Λ ^ 2) ^ k =
      (k : ℝ) ^ (2 * k) * Λ ^ (k + 1) * Λ ^ (k - 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    have hexp : (k + 1) + (k - 1) = 2 * k := by omega
    rw [hexp]
  have hpow_le : ((k : ℝ) ^ 2 * Λ ^ 2) ^ k ≤
      ((hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1)) ^ k := by
    rw [hpow_lhs, hcAuxDenom_inflection_pow_eq hk hΛ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ.le hle (k - 1)) (by positivity)
  have hbase_le : (k : ℝ) ^ 2 * Λ ^ 2 ≤
      (hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1) := by
    by_contra hgt; push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (pow_nonneg hu_pos.le (k + 1)) (by omega : k ≠ 0)]
  have hux_gt : (hcAuxDenom k Λ (hcInflectionPoint k Λ)) ^ (k + 1) <
      (hcAuxDenom k Λ x) ^ (k + 1) :=
    pow_lt_pow_left₀ ((hcAuxDenom_min_on_Ioi hk hΛ hx1).2 hne) hu_pos.le (by omega)
  rw [deriv_hcIteratedMap (by omega) hΛ.le hx1]
  have hden_eq : 1 + x + Λ / (1 + x) ^ (k - 1) = hcAuxDenom k Λ x := by
    rw [hcAuxDenom_def, hcMap_def]
  rw [hden_eq, div_lt_one (pow_pos hux_pos (k + 1))]
  exact hbase_le.trans_lt hux_gt

/-- When `0 < Λ ≤ hcCriticalActivity k` (`k ≥ 2`), `x ↦ hcIteratedMap k Λ x - x` is strictly
decreasing on `[0, ∞)`. -/
theorem strictAntiOn_hcIteratedMap_sub_id_of_le_hcCriticalActivity {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) (hle : Λ ≤ hcCriticalActivity k) :
    StrictAntiOn (fun x ↦ hcIteratedMap k Λ x - x) (Set.Ici 0) := by
  have hk1_nat : 1 ≤ k := by omega
  set g : ℝ → ℝ := fun x ↦ hcIteratedMap k Λ x - x
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (contDiffOn_hcIteratedMap k hΛ.le 1).continuousOn.sub continuousOn_id
  have hg_deriv : ∀ x : ℝ, 0 ≤ x →
      deriv g x = deriv (hcIteratedMap k Λ) x - 1 := fun x hx ↦ by
    have hd := ((hasDerivAt_hcIteratedMap hk1_nat hΛ.le (by linarith)).sub (hasDerivAt_id x)).deriv
    rw [deriv_hcIteratedMap hk1_nat hΛ.le (by linarith)]
    exact hd
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont ?_ fun x hx ↦ ?_
    · rw [interior_Ici]
      exact fun x (hx : 0 < x) ↦ ((hasDerivAt_hcIteratedMap hk1_nat hΛ.le
        (by linarith)).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [hg_deriv x hx.le]
      linarith [deriv_hcIteratedMap_le_one_of_le_hcCriticalActivity hk hΛ hle hx.le]
  intro a ha b hb hab
  set m := (a + b) / 2
  have hm_def : m = (a + b) / 2 := rfl
  have ha0 : 0 ≤ a := ha
  have hm0 : 0 ≤ m := by linarith
  rcases le_or_gt (hcInflectionPoint k Λ) m with hxm | hmx
  · have hstrict : StrictAntiOn g (Set.Icc m b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc m b)
        (hg_cont.mono fun x hx ↦ hm0.trans hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [hg_deriv x (hm0.trans hx.1.le)]
      have hne : x ≠ hcInflectionPoint k Λ := ne_of_gt (hxm.trans_lt hx.1)
      linarith [deriv_hcIteratedMap_lt_one_of_ne_inflection hk hΛ hle (hm0.trans hx.1.le) hne]
    exact lt_of_lt_of_le (hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
      (hg_anti ha hm0 (by linarith))
  · have hstrict : StrictAntiOn g (Set.Icc a m) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a m)
        (hg_cont.mono fun x hx ↦ ha0.trans hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [hg_deriv x (ha0.trans hx.1.le)]
      have hne : x ≠ hcInflectionPoint k Λ := ne_of_lt (hx.2.trans hmx)
      linarith [deriv_hcIteratedMap_lt_one_of_ne_inflection hk hΛ hle (ha0.trans hx.1.le) hne]
    exact lt_of_le_of_lt (hg_anti hm0 hb (by linarith))
      (hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))

/-- **Subcritical/critical uniqueness.** When `0 < Λ ≤ hcCriticalActivity k` (`k ≥ 2`),
`hcUniqueFixedPoint k Λ hΛ` is the unique fixed point of `hcIteratedMap k Λ` in `[0, ∞)`. -/
theorem hcIteratedMap_fixedPoint_iff_of_le_hcCriticalActivity {k : ℕ} {Λ x : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) (hle : Λ ≤ hcCriticalActivity k) :
    (0 ≤ x ∧ hcIteratedMap k Λ x = x) ↔ x = hcUniqueFixedPoint k Λ hΛ := by
  refine ⟨fun ⟨hx0, hfix⟩ ↦ ?_, fun h ↦
    h ▸ ⟨(hcUniqueFixedPoint_pos k hΛ).le, hcIteratedMap_hcUniqueFixedPoint k hΛ⟩⟩
  set A := hcUniqueFixedPoint k Λ hΛ
  have hanti := strictAntiOn_hcIteratedMap_sub_id_of_le_hcCriticalActivity hk hΛ hle
  refine hanti.injOn hx0 (hcUniqueFixedPoint_pos k hΛ).le ?_
  simp [hfix, A, hcIteratedMap_hcUniqueFixedPoint k hΛ]

/-- When `0 < Λ ≤ hcCriticalActivity k` (`k ≥ 2`), every nonnegative solution `(A, B)` of the
two-periodic system `A = hcMap k Λ B ∧ B = hcMap k Λ A` collapses to `(A₀, A₀)`. -/
theorem hcMap_two_cycle_eq_of_le_hcCriticalActivity {k : ℕ} {Λ A B : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) (hle : Λ ≤ hcCriticalActivity k) (hA : 0 ≤ A)
    (hAB : A = hcMap k Λ B) (hBA : B = hcMap k Λ A) :
    A = hcUniqueFixedPoint k Λ hΛ ∧ B = hcUniqueFixedPoint k Λ hΛ := by
  have hfix : hcIteratedMap k Λ A = A := by rw [hcIteratedMap_def, ← hBA, ← hAB]
  have hA_eq := (hcIteratedMap_fixedPoint_iff_of_le_hcCriticalActivity hk hΛ hle).mp ⟨hA, hfix⟩
  exact ⟨hA_eq, by rw [hBA, hA_eq, hcMap_hcUniqueFixedPoint]⟩

/-! ### Supercritical pitchfork bifurcation (`hcCriticalActivity k < Λ`) and `k = 2` roots -/

/-- **Supercritical existence and uniqueness of a nontrivial 2-cycle.** When
`hcCriticalActivity k < Λ` (`k ≥ 2`), there exists a unique ordered pair `(x₁, x₂)` with
`0 ≤ x₁ < x₂` satisfying `hcMap k Λ x₁ = x₂` and `hcMap k Λ x₂ = x₁`; moreover
`0 < x₁ < hcUniqueFixedPoint k Λ hΛ < x₂`. -/
theorem existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hgt : hcCriticalActivity k < Λ) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ p.1 < p.2 ∧
      hcMap k Λ p.1 = p.2 ∧ hcMap k Λ p.2 = p.1 := by
  have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
  set x₀ := hcUniqueFixedPoint k Λ hΛ
  have hx₀_pos : 0 < x₀ := hcUniqueFixedPoint_pos k hΛ
  have hx₀_lt : x₀ < Λ := hcUniqueFixedPoint_lt_self (by omega) hΛ
  set F : ℝ → ℝ := fun u ↦ hcMap k Λ (Λ * u) / Λ
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ hΛ.ne'
    refine ContinuousOn.div continuousOn_const ?_ fun u hu ↦ ?_
    · fun_prop
    · exact pow_ne_zero k (by nlinarith [hu.1])
  have hF_map : Set.MapsTo F (Set.Icc 0 1) (Set.Icc 0 1) := fun u hu ↦ by
    have hmul0 : 0 ≤ Λ * u := mul_nonneg hΛ.le hu.1
    exact ⟨div_nonneg (hcMap_nonneg hΛ.le (by linarith)) hΛ.le,
      (div_le_one hΛ).mpr (hcMap_le_self hΛ.le hmul0)⟩
  set ξ := x₀ / Λ
  have hξ_mem : ξ ∈ Set.Ioo 0 1 := ⟨div_pos hx₀_pos hΛ, (div_lt_one hΛ).mpr hx₀_lt⟩
  have hΛξ : Λ * ξ = x₀ := mul_div_cancel₀ x₀ hΛ.ne'
  have hF_fix : F ξ = ξ := by simp [F, hΛξ, x₀, hcMap_hcUniqueFixedPoint k hΛ, ξ]
  have hF_deriv : HasDerivAt F (deriv (hcMap k Λ) x₀) ξ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ Λ * u) Λ ξ := by simpa using (hasDerivAt_id ξ).const_mul Λ
    have h1 := (hasDerivAt_hcMap k Λ (by linarith : -1 < Λ * ξ)).comp ξ hlin
    have h2 := h1.div_const Λ
    refine h2.congr_deriv ?_
    rw [hΛξ, deriv_hcMap k Λ (by linarith)]
    field_simp
  have hlt_neg1 : deriv F ξ < -1 := by
    rw [hF_deriv.deriv]
    exact (deriv_hcMap_hcUniqueFixedPoint_lt_neg_one_iff hk hΛ).mpr hgt
  obtain ⟨u₁, u₂, hu₁0, hu₁ξ, hξu₂, _, hFu₁, hFu₂⟩ :=
    exists_two_cycle_of_deriv_lt_neg_one hF_cont hF_map hξ_mem hF_fix
      hF_deriv.differentiableAt hlt_neg1
  set x₁ := Λ * u₁
  set x₂ := Λ * u₂
  have hx₁_x₀ : x₁ < x₀ := by
    have := mul_lt_mul_of_pos_left hu₁ξ hΛ
    rwa [hΛξ] at this
  have hx₀_x₂ : x₀ < x₂ := by
    have := mul_lt_mul_of_pos_left hξu₂ hΛ
    rwa [hΛξ] at this
  have hfx₁ : hcMap k Λ x₁ = x₂ := by
    have := congrArg (fun t ↦ Λ * t) hFu₁
    dsimp [F] at this
    rwa [mul_div_cancel₀ _ hΛ.ne'] at this
  have hfx₂ : hcMap k Λ x₂ = x₁ := by
    have := congrArg (fun t ↦ Λ * t) hFu₂
    dsimp [F] at this
    rwa [mul_div_cancel₀ _ hΛ.ne'] at this
  have hx₁_pos : 0 < x₁ := hfx₂ ▸ hcMap_pos hΛ (by linarith)
  have hS : IsSShaped (hcIteratedMap k Λ) :=
    (isSShaped_hcIteratedMap_iff hk).mpr ((one_div_sub_one_lt_hcCriticalActivity hk).trans hgt)
  set Fix := {x ∈ Set.Ici 0 | hcIteratedMap k Λ x = x}
  have hFix_fin := hS.finite_fixedPoints
  have hFix_le := hS.ncard_fixedPoints_le_three
  have hsub : ({x₁, x₀, x₂} : Set ℝ) ⊆ Fix := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨hx₁_pos.le, by rw [hcIteratedMap_def, hfx₁, hfx₂]⟩
    · exact ⟨hx₀_pos.le, hcIteratedMap_hcUniqueFixedPoint k hΛ⟩
    · exact ⟨(hx₁_pos.trans (hx₁_x₀.trans hx₀_x₂)).le, by rw [hcIteratedMap_def, hfx₂, hfx₁]⟩
  have hcard3 : ({x₁, x₀, x₂} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp; constructor <;> linarith),
      Set.ncard_pair (ne_of_lt hx₀_x₂)]
  have hFix_eq : Fix = {x₁, x₀, x₂} :=
    (Set.eq_of_subset_of_ncard_le hsub (hcard3 ▸ hFix_le) hFix_fin).symm
  refine ⟨(x₁, x₂), ⟨hx₁_pos.le, hx₁_x₀.trans hx₀_x₂, hfx₁, hfx₂⟩, ?_⟩
  rintro ⟨y₁, y₂⟩ ⟨hy₁0, hy₁₂, hfy₁, hfy₂⟩
  dsimp only at hy₁0 hy₁₂ hfy₁ hfy₂
  have hy₁_mem : y₁ ∈ ({x₁, x₀, x₂} : Set ℝ) :=
    hFix_eq ▸ ⟨hy₁0, by rw [hcIteratedMap_def, hfy₁, hfy₂]⟩
  have hy₂_mem : y₂ ∈ ({x₁, x₀, x₂} : Set ℝ) :=
    hFix_eq ▸ ⟨hy₁0.trans hy₁₂.le, by rw [hcIteratedMap_def, hfy₂, hfy₁]⟩
  have hy₁_ne : y₁ ≠ x₀ := fun h ↦ by
    have : y₂ = x₀ := by rw [← hfy₁, h, hcMap_hcUniqueFixedPoint k hΛ]
    linarith
  have hy₂_ne : y₂ ≠ x₀ := fun h ↦ by
    have : y₁ = x₀ := by rw [← hfy₂, h, hcMap_hcUniqueFixedPoint k hΛ]
    linarith
  rcases hy₁_mem with rfl | rfl | rfl
  · rcases hy₂_mem with rfl | rfl | rfl
    · exact (lt_irrefl _ hy₁₂).elim
    · exact (hy₂_ne rfl).elim
    · rfl
  · exact (hy₁_ne rfl).elim
  · rcases hy₂_mem with rfl | rfl | rfl
    · linarith
    · exact (hy₂_ne rfl).elim
    · exact (lt_irrefl _ hy₁₂).elim

/-- Lower fixed point `x₁(Λ)` of `hcIteratedMap k Λ` on `[0, ∞)` (agreeing with
`hcUniqueFixedPoint k Λ hΛ` when `0 < Λ ≤ hcCriticalActivity k` and `0` when `Λ ≤ 0`). -/
noncomputable def hcLowerFixedPoint (k : ℕ) (Λ : ℝ) : ℝ :=
  if h : 2 ≤ k ∧ hcCriticalActivity k < Λ then
    (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity h.1 h.2).choose.1
  else if hΛ : 0 < Λ then
    hcUniqueFixedPoint k Λ hΛ
  else 0

/-- Upper fixed point `x₂(Λ)` of `hcIteratedMap k Λ` on `[0, ∞)` (agreeing with
`hcUniqueFixedPoint k Λ hΛ` when `0 < Λ ≤ hcCriticalActivity k` and `0` when `Λ ≤ 0`). -/
noncomputable def hcUpperFixedPoint (k : ℕ) (Λ : ℝ) : ℝ :=
  if h : 2 ≤ k ∧ hcCriticalActivity k < Λ then
    (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity h.1 h.2).choose.2
  else if hΛ : 0 < Λ then
    hcUniqueFixedPoint k Λ hΛ
  else 0

theorem hcLowerFixedPoint_def (k : ℕ) (Λ : ℝ) :
    hcLowerFixedPoint k Λ =
      if h : 2 ≤ k ∧ hcCriticalActivity k < Λ then
        (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity h.1 h.2).choose.1
      else if hΛ : 0 < Λ then hcUniqueFixedPoint k Λ hΛ else 0 := rfl

theorem hcUpperFixedPoint_def (k : ℕ) (Λ : ℝ) :
    hcUpperFixedPoint k Λ =
      if h : 2 ≤ k ∧ hcCriticalActivity k < Λ then
        (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity h.1 h.2).choose.2
      else if hΛ : 0 < Λ then hcUniqueFixedPoint k Λ hΛ else 0 := rfl

theorem hcLowerFixedPoint_of_le_hcCriticalActivity {k : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hle : Λ ≤ hcCriticalActivity k) :
    hcLowerFixedPoint k Λ = hcUniqueFixedPoint k Λ hΛ := by
  have hnot : ¬ (2 ≤ k ∧ hcCriticalActivity k < Λ) := fun ⟨_, hgt⟩ ↦ hgt.not_ge hle
  simp [hcLowerFixedPoint, hnot, hΛ]

theorem hcUpperFixedPoint_of_le_hcCriticalActivity {k : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hle : Λ ≤ hcCriticalActivity k) :
    hcUpperFixedPoint k Λ = hcUniqueFixedPoint k Λ hΛ := by
  have hnot : ¬ (2 ≤ k ∧ hcCriticalActivity k < Λ) := fun ⟨_, hgt⟩ ↦ hgt.not_ge hle
  simp [hcUpperFixedPoint, hnot, hΛ]

private lemma hcLowerUpper_spec {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hgt : hcCriticalActivity k < Λ) :
    0 ≤ hcLowerFixedPoint k Λ ∧ hcLowerFixedPoint k Λ < hcUpperFixedPoint k Λ ∧
      hcMap k Λ (hcLowerFixedPoint k Λ) = hcUpperFixedPoint k Λ ∧
      hcMap k Λ (hcUpperFixedPoint k Λ) = hcLowerFixedPoint k Λ := by
  have hcond : 2 ≤ k ∧ hcCriticalActivity k < Λ := ⟨hk, hgt⟩
  simpa [hcLowerFixedPoint, hcUpperFixedPoint, hcond] using
    (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity hk hgt).choose_spec.1

@[simp, grind =]
theorem hcMap_hcLowerFixedPoint {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    hcMap k Λ (hcLowerFixedPoint k Λ) = hcUpperFixedPoint k Λ := by
  rcases le_or_gt Λ (hcCriticalActivity k) with hle | hgt
  · rw [hcLowerFixedPoint_of_le_hcCriticalActivity hΛ hle,
      hcUpperFixedPoint_of_le_hcCriticalActivity hΛ hle, hcMap_hcUniqueFixedPoint]
  · exact (hcLowerUpper_spec hk hgt).2.2.1

@[simp, grind =]
theorem hcMap_hcUpperFixedPoint {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    hcMap k Λ (hcUpperFixedPoint k Λ) = hcLowerFixedPoint k Λ := by
  rcases le_or_gt Λ (hcCriticalActivity k) with hle | hgt
  · rw [hcLowerFixedPoint_of_le_hcCriticalActivity hΛ hle,
      hcUpperFixedPoint_of_le_hcCriticalActivity hΛ hle, hcMap_hcUniqueFixedPoint]
  · exact (hcLowerUpper_spec hk hgt).2.2.2

@[simp, grind =]
theorem hcIteratedMap_hcLowerFixedPoint {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    hcIteratedMap k Λ (hcLowerFixedPoint k Λ) = hcLowerFixedPoint k Λ := by
  rw [hcIteratedMap_def, hcMap_hcLowerFixedPoint hk hΛ, hcMap_hcUpperFixedPoint hk hΛ]

@[simp, grind =]
theorem hcIteratedMap_hcUpperFixedPoint {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    hcIteratedMap k Λ (hcUpperFixedPoint k Λ) = hcUpperFixedPoint k Λ := by
  rw [hcIteratedMap_def, hcMap_hcUpperFixedPoint hk hΛ, hcMap_hcLowerFixedPoint hk hΛ]

theorem hcLowerFixedPoint_pos {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    0 < hcLowerFixedPoint k Λ := by
  rcases le_or_gt Λ (hcCriticalActivity k) with hle | hgt
  · rw [hcLowerFixedPoint_of_le_hcCriticalActivity hΛ hle]
    exact hcUniqueFixedPoint_pos k hΛ
  · obtain ⟨h0, _, _, hfx2⟩ := hcLowerUpper_spec hk hgt
    rw [← hfx2]
    exact hcMap_pos hΛ (by linarith)

/-- Strict ordering `0 < x₁(Λ) < x₀(Λ) < x₂(Λ)` in the supercritical regime
`hcCriticalActivity k < Λ` (`k ≥ 2`). -/
theorem hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint {k : ℕ} {Λ : ℝ}
    (hk : 2 ≤ k) (hgt : hcCriticalActivity k < Λ) :
    hcLowerFixedPoint k Λ < hcUniqueFixedPoint k Λ ((hcCriticalActivity_pos hk).trans hgt) ∧
      hcUniqueFixedPoint k Λ ((hcCriticalActivity_pos hk).trans hgt) < hcUpperFixedPoint k Λ := by
  have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
  set x₀ := hcUniqueFixedPoint k Λ hΛ
  set x₁ := hcLowerFixedPoint k Λ
  set x₂ := hcUpperFixedPoint k Λ
  obtain ⟨hx₁0, hx₁₂, hfx₁, hfx₂⟩ := hcLowerUpper_spec hk hgt
  have hanti_f : StrictAntiOn (hcMap k Λ) (Set.Ici 0) := by
    intro a ha b _ hab
    rw [hcMap_def, hcMap_def]
    exact div_lt_div_of_pos_left hΛ (pow_pos (by linarith [Set.mem_Ici.mp ha]) k)
      (pow_lt_pow_left₀ (by linarith) (by linarith [Set.mem_Ici.mp ha]) (by omega))
  have hx₀0 : 0 ≤ x₀ := (hcUniqueFixedPoint_pos k hΛ).le
  have hx₁_lt_x₀ : x₁ < x₀ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h_eq | h_gt
    · have : x₂ = x₀ := by
        dsimp [x₂, x₁, x₀] at h_eq ⊢
        rw [← hfx₁, ← h_eq, hcMap_hcUniqueFixedPoint k hΛ]
      linarith
    · have : x₂ < x₀ := by
        simpa [hfx₁, x₀, hcMap_hcUniqueFixedPoint k hΛ] using hanti_f hx₀0 hx₁0 h_gt
      linarith
  have hx₀_lt_x₂ : x₀ < x₂ := by
    simpa [hfx₁, x₀, hcMap_hcUniqueFixedPoint k hΛ] using hanti_f hx₁0 hx₀0 hx₁_lt_x₀
  exact ⟨hx₁_lt_x₀, hx₀_lt_x₂⟩

/-- **Exact supercritical fixed-point set.** When `hcCriticalActivity k < Λ` (`k ≥ 2`), the fixed
points of `hcIteratedMap k Λ` in `[0, ∞)` are precisely
`{hcLowerFixedPoint k Λ, hcUniqueFixedPoint k Λ hΛ, hcUpperFixedPoint k Λ}`. -/
theorem fixedPoints_hcIteratedMap_eq_of_gt_hcCriticalActivity {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hgt : hcCriticalActivity k < Λ) :
    {x ∈ Set.Ici 0 | hcIteratedMap k Λ x = x} =
      {hcLowerFixedPoint k Λ,
        hcUniqueFixedPoint k Λ ((hcCriticalActivity_pos hk).trans hgt),
        hcUpperFixedPoint k Λ} := by
  have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
  set x₀ := hcUniqueFixedPoint k Λ hΛ
  set x₁ := hcLowerFixedPoint k Λ
  set x₂ := hcUpperFixedPoint k Λ
  obtain ⟨hx₁_x₀, hx₀_x₂⟩ := hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt
  have hS : IsSShaped (hcIteratedMap k Λ) :=
    (isSShaped_hcIteratedMap_iff hk).mpr ((one_div_sub_one_lt_hcCriticalActivity hk).trans hgt)
  have hfin := hS.finite_fixedPoints
  have hle := hS.ncard_fixedPoints_le_three
  have hsub : ({x₁, x₀, x₂} : Set ℝ) ⊆ {x ∈ Set.Ici 0 | hcIteratedMap k Λ x = x} := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨(hcLowerFixedPoint_pos hk hΛ).le, hcIteratedMap_hcLowerFixedPoint hk hΛ⟩
    · exact ⟨(hcUniqueFixedPoint_pos k hΛ).le, hcIteratedMap_hcUniqueFixedPoint k hΛ⟩
    · exact ⟨(hcLowerFixedPoint_pos hk hΛ).le.trans (hx₁_x₀.trans hx₀_x₂).le,
        hcIteratedMap_hcUpperFixedPoint hk hΛ⟩
  have hcard : ({x₁, x₀, x₂} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp; constructor <;> linarith),
      Set.ncard_pair (ne_of_lt hx₀_x₂)]
  exact (Set.eq_of_subset_of_ncard_le hsub (hcard ▸ hle) hfin).symm

/-- Complete classification of nonnegative solutions `(A, B)` to `A = hcMap k Λ B ∧ B = hcMap k Λ A`
in the supercritical regime `hcCriticalActivity k < Λ` (`k ≥ 2`). -/
theorem hcMap_two_cycle_iff_of_gt_hcCriticalActivity {k : ℕ} {Λ A B : ℝ} (hk : 2 ≤ k)
    (hgt : hcCriticalActivity k < Λ) :
    (0 ≤ A ∧ 0 ≤ B ∧ A = hcMap k Λ B ∧ B = hcMap k Λ A) ↔
      (A = hcUniqueFixedPoint k Λ ((hcCriticalActivity_pos hk).trans hgt) ∧
          B = hcUniqueFixedPoint k Λ ((hcCriticalActivity_pos hk).trans hgt)) ∨
        (A = hcLowerFixedPoint k Λ ∧ B = hcUpperFixedPoint k Λ) ∨
        (A = hcUpperFixedPoint k Λ ∧ B = hcLowerFixedPoint k Λ) := by
  have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
  refine ⟨fun ⟨hA0, _, hAB, hBA⟩ ↦ ?_, ?_⟩
  · have hfix : A ∈ {x ∈ Set.Ici 0 | hcIteratedMap k Λ x = x} :=
      ⟨hA0, by rw [hcIteratedMap_def, ← hBA, ← hAB]⟩
    rw [fixedPoints_hcIteratedMap_eq_of_gt_hcCriticalActivity hk hgt] at hfix
    rcases hfix with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, by rw [hBA, hcMap_hcLowerFixedPoint hk hΛ]⟩)
    · exact Or.inl ⟨rfl, by rw [hBA, hcMap_hcUniqueFixedPoint k hΛ]⟩
    · exact Or.inr (Or.inr ⟨rfl, by rw [hBA, hcMap_hcUpperFixedPoint hk hΛ]⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(hcUniqueFixedPoint_pos k hΛ).le, (hcUniqueFixedPoint_pos k hΛ).le,
        (hcMap_hcUniqueFixedPoint k hΛ).symm, (hcMap_hcUniqueFixedPoint k hΛ).symm⟩
    · have h1 := (hcLowerFixedPoint_pos hk hΛ).le
      obtain ⟨hlt1, hlt2⟩ := hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt
      exact ⟨h1, h1.trans (hlt1.trans hlt2).le,
        (hcMap_hcUpperFixedPoint hk hΛ).symm, (hcMap_hcLowerFixedPoint hk hΛ).symm⟩
    · have h1 := (hcLowerFixedPoint_pos hk hΛ).le
      obtain ⟨hlt1, hlt2⟩ := hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt
      exact ⟨h1.trans (hlt1.trans hlt2).le, h1,
        (hcMap_hcLowerFixedPoint hk hΛ).symm, (hcMap_hcUpperFixedPoint hk hΛ).symm⟩

/-- In the supercritical regime `hcCriticalActivity k < Λ` (`k ≥ 2`), the middle fixed point
`x₀` is repelling for `hcIteratedMap k Λ`: `1 < deriv (hcIteratedMap k Λ) x₀`. -/
theorem one_lt_deriv_hcIteratedMap_hcUniqueFixedPoint {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hgt : hcCriticalActivity k < Λ) :
    1 < deriv (hcIteratedMap k Λ)
      (hcUniqueFixedPoint k Λ ((hcCriticalActivity_pos hk).trans hgt)) := by
  have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
  set x₀ := hcUniqueFixedPoint k Λ hΛ
  have hx₀ : -1 < x₀ := by linarith [hcUniqueFixedPoint_pos k hΛ]
  have hd_f : HasDerivAt (hcMap k Λ) (deriv (hcMap k Λ) x₀) x₀ :=
    (hasDerivAt_hcMap k Λ hx₀).deriv ▸ hasDerivAt_hcMap k Λ hx₀
  have hd_fx₀ : HasDerivAt (hcMap k Λ) (deriv (hcMap k Λ) x₀) (hcMap k Λ x₀) := by
    rw [hcMap_hcUniqueFixedPoint k hΛ]
    exact hd_f
  have hd_h : HasDerivAt (hcIteratedMap k Λ) (deriv (hcMap k Λ) x₀ * deriv (hcMap k Λ) x₀) x₀ :=
    hd_fx₀.comp x₀ hd_f
  rw [hd_h.deriv]
  have hlt : deriv (hcMap k Λ) x₀ < -1 :=
    (deriv_hcMap_hcUniqueFixedPoint_lt_neg_one_iff hk hΛ).mpr hgt
  nlinarith

/-- In the supercritical regime `hcCriticalActivity k < Λ` (`k ≥ 2`),
`deriv (hcIteratedMap k Λ) x < 1` holds for every `x ∈ [0, x₁] ∪ [x₂, ∞)`. -/
theorem deriv_hcIteratedMap_lt_one_of_mem_outer {k : ℕ} {Λ x : ℝ} (hk : 2 ≤ k)
    (hgt : hcCriticalActivity k < Λ)
    (hx : x ∈ Set.Icc 0 (hcLowerFixedPoint k Λ) ∪ Set.Ici (hcUpperFixedPoint k Λ)) :
    deriv (hcIteratedMap k Λ) x < 1 := by
  have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
  set x₀ := hcUniqueFixedPoint k Λ hΛ
  set x₁ := hcLowerFixedPoint k Λ
  set x₂ := hcUpperFixedPoint k Λ
  obtain ⟨hx₁_x₀, hx₀_x₂⟩ := hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt
  have hx₁_pos : 0 < x₁ := hcLowerFixedPoint_pos hk hΛ
  set g : ℝ → ℝ := fun t ↦ hcIteratedMap k Λ t - t
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (contDiffOn_hcIteratedMap k hΛ.le 1).continuousOn.sub continuousOn_id
  obtain ⟨c₁, hc₁, hgc₁⟩ := exists_deriv_eq_zero hx₁_x₀
    (hg_cont.mono fun t ht ↦ hx₁_pos.le.trans ht.1)
    (by simp [g, hcIteratedMap_hcLowerFixedPoint hk hΛ, hcIteratedMap_hcUniqueFixedPoint])
  obtain ⟨c₂, hc₂, hgc₂⟩ := exists_deriv_eq_zero hx₀_x₂
    (hg_cont.mono fun t ht ↦ (hx₁_pos.trans hx₁_x₀).le.trans ht.1)
    (by simp [g, hcIteratedMap_hcUniqueFixedPoint, hcIteratedMap_hcUpperFixedPoint hk hΛ])
  have hdc₁ : deriv (hcIteratedMap k Λ) c₁ = 1 := by
    change deriv (hcIteratedMap k Λ - id) c₁ = 0 at hgc₁
    rw [deriv_sub ((hasDerivAt_hcIteratedMap (by omega : 1 ≤ k) hΛ.le
      (by linarith [hc₁.1] : -1 < c₁)).differentiableAt) differentiableAt_id, deriv_id c₁] at hgc₁
    linarith
  have hdc₂ : deriv (hcIteratedMap k Λ) c₂ = 1 := by
    change deriv (hcIteratedMap k Λ - id) c₂ = 0 at hgc₂
    rw [deriv_sub ((hasDerivAt_hcIteratedMap (by omega : 1 ≤ k) hΛ.le
      (by linarith [hc₂.1] : -1 < c₂)).differentiableAt) differentiableAt_id, deriv_id c₂] at hgc₂
    linarith
  set xtilde := hcInflectionPoint k Λ
  have hmono_left : StrictMonoOn (deriv (hcIteratedMap k Λ)) (Set.Icc 0 xtilde) := by
    intro a ha b hb hab
    obtain ⟨ha0, hax⟩ := Set.mem_Icc.mp ha
    obtain ⟨hb0, hbx⟩ := Set.mem_Icc.mp hb
    exact deriv_hcIteratedMap_lt_of_hcAuxDenom_gt (by omega) hΛ (by linarith) (by linarith)
      (strictAntiOn_hcAuxDenom_Ioc hk hΛ ⟨by linarith, hax⟩ ⟨by linarith, hbx⟩ hab)
  have hanti_right : StrictAntiOn (deriv (hcIteratedMap k Λ)) (Set.Ici xtilde) := by
    intro a ha b hb hab
    have hxtilde_gt : -1 < xtilde := by linarith [one_add_hcInflectionPoint_pos hk hΛ]
    exact deriv_hcIteratedMap_lt_of_hcAuxDenom_gt (by omega) hΛ
      (hxtilde_gt.trans_le ha) (hxtilde_gt.trans_le hb)
      (strictMonoOn_hcAuxDenom_Ici hk hΛ ha hb hab)
  have hc₁_lt_xt : c₁ < xtilde := by
    by_contra hge; push Not at hge
    have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
    linarith [hanti_right hge (hge.trans hc₁₂.le) hc₁₂]
  have hxt_lt_c₂ : xtilde < c₂ := by
    by_contra hle; push Not at hle
    have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
    linarith [hmono_left ⟨(hx₁_pos.trans hc₁.1).le, hc₁₂.le.trans hle⟩
      ⟨(hx₁_pos.trans (hc₁.1.trans hc₁₂)).le, hle⟩ hc₁₂]
  rcases hx with hx_left | hx_right
  · have hxc₁ : x < c₁ := hx_left.2.trans_lt hc₁.1
    calc deriv (hcIteratedMap k Λ) x
        < deriv (hcIteratedMap k Λ) c₁ :=
          hmono_left ⟨hx_left.1, hxc₁.le.trans hc₁_lt_xt.le⟩
            ⟨(hx₁_pos.trans hc₁.1).le, hc₁_lt_xt.le⟩ hxc₁
      _ = 1 := hdc₁
  · have hc₂x : c₂ < x := hc₂.2.trans_le hx_right
    calc deriv (hcIteratedMap k Λ) x
        < deriv (hcIteratedMap k Λ) c₂ :=
          hanti_right hxt_lt_c₂.le (hxt_lt_c₂.le.trans hc₂x.le) hc₂x
      _ = 1 := hdc₂

private lemma abs_hcMap_sub_le_of_nonneg {k : ℕ} {Λ a b : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    |hcMap k Λ b - hcMap k Λ a| ≤ (k : ℝ) * Λ * |b - a| := by
  have hle_case : ∀ u v : ℝ, 0 ≤ u → u < v →
      |hcMap k Λ v - hcMap k Λ u| ≤ (k : ℝ) * Λ * |v - u| := by
    intro u v hu huv
    have hcont : ContinuousOn (hcMap k Λ) (Set.Icc u v) :=
      ContinuousOn.div continuousOn_const ((continuousOn_const.add continuousOn_id).pow k)
        fun x hx ↦ pow_ne_zero k (by linarith [hx.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (hcMap k Λ) (deriv (hcMap k Λ)) huv hcont
      fun x hx ↦ by
        have hd := hasDerivAt_hcMap k Λ (by linarith [hx.1] : -1 < x)
        exact hd.deriv ▸ hd
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    have hdiff : hcMap k Λ v - hcMap k Λ u = deriv (hcMap k Λ) c * (v - u) :=
      (div_eq_iff hvu).mp hslope.symm
    rw [hdiff, abs_mul, deriv_hcMap k Λ (by linarith [hc.1]), neg_mul, abs_div, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * Λ),
      abs_of_pos (pow_pos (by linarith [hc.1]) (k + 1))]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (one_le_pow₀ (by linarith [hc.1]))) (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hle_case a b ha hab
  · simp
  · simpa only [abs_sub_comm] using hle_case b a hb hba

private lemma abs_hcIteratedMap_sub_le {k : ℕ} {Λ₁ Λ₂ x : ℝ}
    (hΛ₁ : 0 < Λ₁) (hle : Λ₁ ≤ Λ₂) (hx : 0 ≤ x) :
    |hcIteratedMap k Λ₂ x - hcIteratedMap k Λ₁ x| ≤ (1 + (k : ℝ) * Λ₁) * (Λ₂ - Λ₁) := by
  have hdiff_map : ∀ z : ℝ, 0 ≤ z →
      |hcMap k Λ₂ z - hcMap k Λ₁ z| ≤ Λ₂ - Λ₁ := fun z hz ↦ by
    have hsub : hcMap k Λ₂ z - hcMap k Λ₁ z = (Λ₂ - Λ₁) / (1 + z) ^ k := by
      rw [hcMap_def, hcMap_def, sub_div]
    rw [hsub, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle) (pow_nonneg (by linarith) k))]
    exact div_le_self (sub_nonneg.mpr hle) (one_le_pow₀ (by linarith))
  set y₂ := hcMap k Λ₂ x
  set y₁ := hcMap k Λ₁ x
  have hy₂ : 0 ≤ y₂ := hcMap_nonneg (hΛ₁.le.trans hle) (by linarith)
  have hy₁ : 0 ≤ y₁ := hcMap_nonneg hΛ₁.le (by linarith)
  have hterm1 : |hcMap k Λ₂ y₂ - hcMap k Λ₁ y₂| ≤ Λ₂ - Λ₁ := hdiff_map y₂ hy₂
  have hlip : |hcMap k Λ₁ y₂ - hcMap k Λ₁ y₁| ≤ (k : ℝ) * Λ₁ * |y₂ - y₁| :=
    abs_hcMap_sub_le_of_nonneg hΛ₁ hy₁ hy₂
  rw [hcIteratedMap_def, hcIteratedMap_def]
  change |hcMap k Λ₂ y₂ - hcMap k Λ₁ y₁| ≤ (1 + (k : ℝ) * Λ₁) * (Λ₂ - Λ₁)
  calc |hcMap k Λ₂ y₂ - hcMap k Λ₁ y₁|
      = |(hcMap k Λ₂ y₂ - hcMap k Λ₁ y₂) + (hcMap k Λ₁ y₂ - hcMap k Λ₁ y₁)| := by ring_nf
    _ ≤ |hcMap k Λ₂ y₂ - hcMap k Λ₁ y₂| + |hcMap k Λ₁ y₂ - hcMap k Λ₁ y₁| := abs_add_le _ _
    _ ≤ (Λ₂ - Λ₁) + (k : ℝ) * Λ₁ * |y₂ - y₁| := add_le_add hterm1 hlip
    _ ≤ (Λ₂ - Λ₁) + (k : ℝ) * Λ₁ * (Λ₂ - Λ₁) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hdiff_map x hx) (by positivity)) _
    _ = (1 + (k : ℝ) * Λ₁) * (Λ₂ - Λ₁) := by ring

private lemma tendsto_fixedPoint_family_hcCriticalActivity {k : ℕ} (hk : 2 ≤ k) (φ : ℝ → ℝ)
    (hφ_nonneg : ∀ Λ > hcCriticalActivity k, 0 ≤ φ Λ)
    (hφ_fix : ∀ Λ > hcCriticalActivity k, hcIteratedMap k Λ (φ Λ) = φ Λ) :
    Tendsto φ (𝓝[>] (hcCriticalActivity k)) (𝓝 (1 / ((k : ℝ) - 1))) := by
  set Λ_c := hcCriticalActivity k
  have hΛc_pos : 0 < Λ_c := hcCriticalActivity_pos hk
  set a_star := 1 / ((k : ℝ) - 1)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K := Set.Icc 0 (Λ_c + 1) ∩ {x : ℝ | ε ≤ |x - a_star|}
  have hK_compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  set ψ : ℝ → ℝ := fun x ↦ |hcIteratedMap k Λ_c x - x|
  have hψ_cont : ContinuousOn ψ K := by
    refine ContinuousOn.abs ?_
    exact ((contDiffOn_hcIteratedMap k hΛc_pos.le 1).continuousOn.sub continuousOn_id).mono
      fun x hx ↦ hx.1.1
  have hψ_pos : ∀ x ∈ K, 0 < ψ x := fun x hx ↦ by
    refine abs_pos.mpr (sub_ne_zero.mpr fun hfix ↦ ?_)
    have hx_eq : x = a_star := by
      dsimp [a_star]
      rw [← hcUniqueFixedPoint_hcCriticalActivity hk]
      exact (hcIteratedMap_fixedPoint_iff_of_le_hcCriticalActivity hk hΛc_pos le_rfl).mp
        ⟨hx.1.1, hfix⟩
    have hmem2 : ε ≤ |x - a_star| := hx.2
    rw [hx_eq, sub_self, abs_zero] at hmem2
    linarith
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun Λ (hΛ_gt : Λ_c < Λ) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hΛ_gt)] at hdist
    have h0 : 0 ≤ φ Λ := hφ_nonneg Λ hΛ_gt
    have hle : φ Λ ≤ Λ_c + 1 := by
      have : φ Λ ≤ Λ := hφ_fix Λ hΛ_gt ▸ hcIteratedMap_le_self (hΛc_pos.trans hΛ_gt).le
        (by linarith)
      linarith
    rw [Real.dist_eq]
    by_contra hge; push Not at hge
    have hmem : φ Λ ∈ K := ⟨⟨h0, hle⟩, hge⟩
    rw [hK_emp] at hmem
    exact hmem
  · obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := hK_compact.exists_isMinOn hK_ne hψ_cont
    set m := ψ x_m
    have hm_pos : 0 < m := hψ_pos x_m hx_m_mem
    set C := 1 + (k : ℝ) * Λ_c
    have hC_pos : 0 < C := by positivity
    refine ⟨min 1 (m / (2 * C)), lt_min zero_lt_one (div_pos hm_pos (by positivity)),
      fun Λ (hΛ_gt : Λ_c < Λ) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hΛ_gt)] at hdist
    have h0 : 0 ≤ φ Λ := hφ_nonneg Λ hΛ_gt
    have hle : φ Λ ≤ Λ_c + 1 := by
      have : φ Λ ≤ Λ := hφ_fix Λ hΛ_gt ▸ hcIteratedMap_le_self (hΛc_pos.trans hΛ_gt).le
        (by linarith)
      linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
    have hψ_lt : ψ (φ Λ) < m := by
      have heq : ψ (φ Λ) = |hcIteratedMap k Λ (φ Λ) - hcIteratedMap k Λ_c (φ Λ)| := by
        dsimp [ψ]
        rw [hφ_fix Λ hΛ_gt, abs_sub_comm]
      rw [heq]
      have hbound : |hcIteratedMap k Λ (φ Λ) - hcIteratedMap k Λ_c (φ Λ)| ≤ C * (Λ - Λ_c) := by
        simpa [C] using abs_hcIteratedMap_sub_le (k := k) hΛc_pos hΛ_gt.le h0
      have hlt_m : Λ - Λ_c < m / (2 * C) := lt_of_lt_of_le hdist (min_le_right _ _)
      have hmul : C * (Λ - Λ_c) < C * (m / (2 * C)) := mul_lt_mul_of_pos_left hlt_m hC_pos
      have hsimp : C * (m / (2 * C)) = m / 2 := by field_simp
      linarith
    rw [Real.dist_eq]
    by_contra hge; push Not at hge
    exact hψ_lt.not_ge (hx_m_min ⟨⟨h0, hle⟩, hge⟩)

/-- Convergence `hcLowerFixedPoint k Λ → 1 / (k - 1)` as `Λ → hcCriticalActivity k` from above. -/
theorem tendsto_hcLowerFixedPoint_hcCriticalActivity {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (hcLowerFixedPoint k) (𝓝[>] (hcCriticalActivity k)) (𝓝 (1 / ((k : ℝ) - 1))) :=
  tendsto_fixedPoint_family_hcCriticalActivity hk (hcLowerFixedPoint k)
    (fun _ hgt ↦ (hcLowerFixedPoint_pos hk ((hcCriticalActivity_pos hk).trans hgt)).le)
    (fun _ hgt ↦ hcIteratedMap_hcLowerFixedPoint hk ((hcCriticalActivity_pos hk).trans hgt))

/-- Convergence `hcUpperFixedPoint k Λ → 1 / (k - 1)` as `Λ → hcCriticalActivity k` from above. -/
theorem tendsto_hcUpperFixedPoint_hcCriticalActivity {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (hcUpperFixedPoint k) (𝓝[>] (hcCriticalActivity k)) (𝓝 (1 / ((k : ℝ) - 1))) :=
  tendsto_fixedPoint_family_hcCriticalActivity hk (hcUpperFixedPoint k)
    (fun _ hgt ↦ (hcLowerFixedPoint_pos hk ((hcCriticalActivity_pos hk).trans hgt)).le.trans
      ((hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt).1.trans
        (hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt).2).le)
    (fun _ hgt ↦ hcIteratedMap_hcUpperFixedPoint hk ((hcCriticalActivity_pos hk).trans hgt))

/-- Convergence of the unique positive fixed point `hcUniqueFixedPoint k Λ` to `1 / (k - 1)` as
`Λ → hcCriticalActivity k` from above. -/
theorem tendsto_hcUniqueFixedPoint_hcCriticalActivity {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun Λ ↦ if hΛ : 0 < Λ then hcUniqueFixedPoint k Λ hΛ else 0)
      (𝓝[>] (hcCriticalActivity k)) (𝓝 (1 / ((k : ℝ) - 1))) :=
  tendsto_fixedPoint_family_hcCriticalActivity hk
    (fun Λ ↦ if hΛ : 0 < Λ then hcUniqueFixedPoint k Λ hΛ else 0)
    (fun Λ hgt ↦ by
      have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
      simpa [hΛ] using (hcUniqueFixedPoint_pos k hΛ).le)
    (fun Λ hgt ↦ by
      have hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
      simp [hΛ])

private lemma quadratic_roots_two_cycle {Λ : ℝ} (hΛ : 4 < Λ) :
    0 ≤ (Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2 ∧
      (Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2 < (Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2 ∧
      hcMap 2 Λ ((Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2) =
        (Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2 ∧
      hcMap 2 Λ ((Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2) =
        (Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2 := by
  set s := Real.sqrt (Λ * (Λ - 4))
  have hdisc_pos : 0 < Λ * (Λ - 4) := mul_pos (by linarith) (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = Λ * (Λ - 4) := Real.sq_sqrt hdisc_pos.le
  have hs_lt : s < Λ - 2 := by
    have hlt_sq : s ^ 2 < (Λ - 2) ^ 2 := by linarith
    nlinarith
  set r₁ := (Λ - 2 - s) / 2
  set r₂ := (Λ - 2 + s) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hprod : r₁ * r₂ = 1 := by
    dsimp [r₁, r₂]
    nlinarith [hs_sq]
  have hsum : r₁ + r₂ = Λ - 2 := by dsimp [r₁, r₂]; ring
  have hmul1 : r₂ * (1 + r₁) ^ 2 = Λ := by nlinarith [hprod, hsum]
  have hmul2 : r₁ * (1 + r₂) ^ 2 = Λ := by nlinarith [hprod, hsum]
  refine ⟨hr₁_pos.le, hr₁₂, ?_, ?_⟩
  · rw [hcMap_def, div_eq_iff (pow_ne_zero 2 (by linarith))]
    linarith
  · rw [hcMap_def, div_eq_iff (pow_ne_zero 2 (by linarith))]
    linarith

/-- Closed-form quadratic formula for `hcLowerFixedPoint 2 Λ` when `4 < Λ`. -/
theorem hcLowerFixedPoint_two_eq {Λ : ℝ} (hΛ : 4 < Λ) :
    hcLowerFixedPoint 2 Λ = (Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2 := by
  have hgt : hcCriticalActivity 2 < Λ := by simpa using hΛ
  have hspec := quadratic_roots_two_cycle hΛ
  have huniq := (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity (le_refl 2) hgt).unique
    (y₁ := (hcLowerFixedPoint 2 Λ, hcUpperFixedPoint 2 Λ))
    (y₂ := ((Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2, (Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2))
    (hcLowerUpper_spec (le_refl 2) hgt) ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  exact congrArg Prod.fst huniq

/-- Closed-form quadratic formula for `hcUpperFixedPoint 2 Λ` when `4 < Λ`. -/
theorem hcUpperFixedPoint_two_eq {Λ : ℝ} (hΛ : 4 < Λ) :
    hcUpperFixedPoint 2 Λ = (Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2 := by
  have hgt : hcCriticalActivity 2 < Λ := by simpa using hΛ
  have hspec := quadratic_roots_two_cycle hΛ
  have huniq := (existsUnique_two_cycle_hcMap_of_gt_hcCriticalActivity (le_refl 2) hgt).unique
    (y₁ := (hcLowerFixedPoint 2 Λ, hcUpperFixedPoint 2 Λ))
    (y₂ := ((Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2, (Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2))
    (hcLowerUpper_spec (le_refl 2) hgt) ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  exact congrArg Prod.snd huniq

end Papers.arxiv_2205_02025
