module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v2), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2204_02277.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Strategy Sets and Strategy Polytopes (`arXiv:2204.02277v2`, Section 3)

This module formalizes Section 3 of Nick Dimou, *An Introduction to Complex Game Theory*
(`arXiv:2204.02277v2`), under standard Lean axioms: sector-argument algebra for
$\alpha \in (0, \frac{\pi}{2})$, convexity and the $m^2$ extreme points
$T^m_\alpha = \mathcal{A}(S^m_\alpha) = \{d^0, \dots, d^{m^2 - 1}\}$ of $S^m_\alpha$, and the
constructive $(\lambda_i, \mu_i, \kappa_i)$ decomposition and finite pair extraction proving that
$S^m_\alpha$ is a compact convex polytope.

## Main declarations

- `abs_arg_conj`, `abs_arg_le_zero_iff`, `argParam_pos`, `abs_arg_le_iff_abs_im_le_re_mul_tan`,
  `re_nonneg_of_abs_arg_le`, `re_pos_of_ne_zero_of_abs_arg_le`, `arg_half_add_argParam_I`,
  `arg_half_sub_argParam_I`, `abs_arg_add_le`, `abs_arg_smul_le`
- `single_mem_mixedStrategySet`, `purePairStrategy_mem_mixedStrategySet`,
  `pureStrategyVec_mem_mixedStrategySet`, `injective_pureStrategyVec`
- `abs_arg_eq_of_mem_pureStrategySet`, `not_same_im_sign_of_mem_pureStrategySet`,
  `convex_mixedStrategySet`, `convex_mixedStrategySet_zero`,
  `pureStrategySet_eq_range_pureStrategyVec`, `ncard_pureStrategySet`
- `mixedStrategySet_eq_convexHull_pureStrategySet`,
  `mixedStrategySet_eq_convexHull_range_pureStrategyVec`, `isPolytope_mixedStrategySet`,
  `isCompact_mixedStrategySet`, `nonempty_mixedStrategySet`

## Source correspondence

- `main.tex` lines 184–250: Theorem 3.1,
  including Proposition 1 (lines 218–231) and Proposition 2 (lines 233–235).
- `main.tex` lines 252–316: Theorem 3.2 via constructive
  $(\lambda_i, \mu_i, \kappa_i)$ decomposition and finite pair extraction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate

/-! ### Complex sector and argument algebra -/

/-- Complex conjugation preserves the absolute value of the principal argument. -/
theorem abs_arg_conj (z : ℂ) : |(conj z).arg| = |z.arg| := by
  rw [Complex.arg_conj]; split_ifs with h <;> simp [h]

/-- A complex number has $|\arg(z)| \le 0$ if and only if it is a nonnegative real number. -/
theorem abs_arg_le_zero_iff {z : ℂ} : |z.arg| ≤ 0 ↔ 0 ≤ z.re ∧ z.im = 0 := by
  rw [abs_nonpos_iff, Complex.arg_eq_zero_iff]

private theorem tan_pos_of_pos_of_lt_pi_div_two {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    0 < Real.tan α := by
  simpa using Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hα₁⟩ hα₀

/-- For $\alpha \in (0, \frac{\pi}{2})$, $b(\alpha) = \frac{1}{2} \tan \alpha$ is positive. -/
theorem argParam_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) : 0 < argParam α := by
  rw [argParam_def]; exact half_pos (tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁)

/-- For $\alpha \in (0, \frac{\pi}{2})$, $|\arg(z)| \le \alpha$ holds if and only if
$|\mathrm{Im}(z)| \le \mathrm{Re}(z) \tan \alpha$. -/
theorem abs_arg_le_iff_abs_im_le_re_mul_tan {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {z : ℂ} : |z.arg| ≤ α ↔ |z.im| ≤ z.re * Real.tan α := by
  have htan : 0 < Real.tan α := tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hα₀.le]
  · rcases le_or_gt z.re 0 with hre | hre
    · refine ⟨fun harg ↦ False.elim (not_lt_of_ge hre
        ((Complex.abs_arg_lt_pi_div_two_iff.mp (harg.trans_lt hα₁)).resolve_right hz0)),
        fun him ↦ ?_⟩
      have him0 : z.im = 0 :=
        abs_nonpos_iff.mp (him.trans (mul_nonpos_of_nonpos_of_nonneg hre htan.le))
      have hre0 : 0 ≤ z.re := nonneg_of_mul_nonneg_left ((abs_nonneg z.im).trans him) htan
      exact False.elim (hz0 (Complex.ext (le_antisymm hre hre0) him0))
    · have hz_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
      rw [abs_le,
        ← Real.strictMonoOn_tan.le_iff_le ⟨by linarith, by linarith [Real.pi_pos]⟩ hz_mem,
        ← Real.strictMonoOn_tan.le_iff_le hz_mem ⟨by linarith [Real.pi_pos], hα₁⟩,
        Real.tan_neg, ← abs_le, Complex.tan_arg, abs_div, abs_of_pos hre, div_le_iff₀ hre,
        mul_comm]

private theorem abs_arg_lt_iff_abs_im_lt_re_mul_tan_of_re_pos {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) {z : ℂ} (hre : 0 < z.re) :
    |z.arg| < α ↔ |z.im| < z.re * Real.tan α := by
  have hz_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  rw [abs_lt,
    ← Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith, by linarith [Real.pi_pos]⟩ hz_mem,
    ← Real.strictMonoOn_tan.lt_iff_lt hz_mem ⟨by linarith [Real.pi_pos], hα₁⟩,
    Real.tan_neg, ← abs_lt, Complex.tan_arg, abs_div, abs_of_pos hre, div_lt_iff₀ hre, mul_comm]

private theorem arg_eq_of_re_pos_of_im_eq {α : ℝ} (hα₁ : -Real.pi / 2 < α)
    (hα₂ : α < Real.pi / 2) {z : ℂ} (hre : 0 < z.re) (him : z.im = z.re * Real.tan α) :
    z.arg = α :=
  Real.strictMonoOn_tan.injOn (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)))
    ⟨by linarith, hα₂⟩ (by rw [Complex.tan_arg, him, mul_div_cancel_left₀ _ hre.ne'])

/-- If $|\arg(z)| \le \alpha < \frac{\pi}{2}$, then $0 \le \mathrm{Re}(z)$. -/
theorem re_nonneg_of_abs_arg_le {α : ℝ} (hα₁ : α < Real.pi / 2) {z : ℂ} (hz : |z.arg| ≤ α) :
    0 ≤ z.re :=
  Complex.abs_arg_le_pi_div_two_iff.mp (hz.trans hα₁.le)

/-- If $z \ne 0$ and $|\arg(z)| \le \alpha < \frac{\pi}{2}$, then $0 < \mathrm{Re}(z)$. -/
theorem re_pos_of_ne_zero_of_abs_arg_le {α : ℝ} (hα₁ : α < Real.pi / 2) {z : ℂ} (hz0 : z ≠ 0)
    (hz : |z.arg| ≤ α) : 0 < z.re :=
  (Complex.abs_arg_lt_pi_div_two_iff.mp (hz.trans_lt hα₁)).resolve_right hz0

/-- For $\alpha \in (0, \frac{\pi}{2})$, $\arg(\frac{1}{2} + b(\alpha) i) = \alpha$. -/
theorem arg_half_add_argParam_I {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I).arg = α := by
  refine arg_eq_of_re_pos_of_im_eq (by linarith [Real.pi_pos]) hα₁ (by simp) ?_
  have him : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I).im = argParam α := by simp
  have hre : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I).re = 1 / 2 := by simp
  rw [him, hre, argParam_def]; ring

/-- For $\alpha \in (0, \frac{\pi}{2})$, $\arg(\frac{1}{2} - b(\alpha) i) = -\alpha$. -/
theorem arg_half_sub_argParam_I {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I).arg = -α := by
  refine arg_eq_of_re_pos_of_im_eq (by linarith) (by linarith [Real.pi_pos]) (by simp) ?_
  have him : ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I).im = -argParam α := by simp
  have hre : ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I).re = 1 / 2 := by simp
  rw [him, hre, argParam_def, Real.tan_neg]; ring

/-- The sector $\{z \in \mathbb{C} \mid |\arg(z)| \le \alpha\}$ is closed under addition. -/
theorem abs_arg_add_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {z w : ℂ}
    (hz : |z.arg| ≤ α) (hw : |w.arg| ≤ α) : |(z + w).arg| ≤ α := by
  rw [abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁] at hz hw ⊢
  exact (abs_add_le z.im w.im).trans ((add_le_add hz hw).trans_eq (by simp [add_mul]))

/-- Nonnegative real scalar multiplication preserves $|\arg(z)| \le \alpha$ for $\alpha \ge 0$. -/
theorem abs_arg_smul_le {α : ℝ} (hα₀ : 0 ≤ α) {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : |z.arg| ≤ α) : |(r • z).arg| ≤ α := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [hα₀]
  · rwa [Complex.real_smul, Complex.arg_real_mul z hr_pos]

/-! ### Pure strategy generators: membership and injectivity -/

private theorem purePairStrategy_apply_left {m : ℕ} (α : ℝ) {i j : Fin m} (hij : i ≠ j) :
    purePairStrategy α i j i = (1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I := by
  rw [purePairStrategy_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]; ring
private theorem purePairStrategy_apply_right {m : ℕ} (α : ℝ) {i j : Fin m} (hij : i ≠ j) :
    purePairStrategy α i j j = (1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I := by
  rw [purePairStrategy_apply, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same]; ring
private theorem purePairStrategy_apply_of_ne {m : ℕ} (α : ℝ) {i j k : Fin m}
    (hki : k ≠ i) (hkj : k ≠ j) : purePairStrategy α i j k = 0 := by
  rw [purePairStrategy_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]; ring

/-- Every standard basis vector $e^i$ belongs to $S^m_\alpha$ for $\alpha \ge 0$. -/
theorem single_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (i : Fin m) :
    Pi.single i (1 : ℂ) ∈ mixedStrategySet m α := by
  rw [mem_mixedStrategySet_iff]; refine ⟨fun k ↦ ?_, by simp⟩
  by_cases hk : k = i <;> simp [hk, hα₀]

/-- Every pure pair strategy belongs to $S^m_\alpha$ for $\alpha \in (0, \frac{\pi}{2})$. -/
theorem purePairStrategy_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) (i j : Fin m) :
    purePairStrategy α i j ∈ mixedStrategySet m α := by
  rw [mem_mixedStrategySet_iff]; refine ⟨fun k ↦ ?_, ?_⟩
  · rw [purePairStrategy_apply]; refine abs_arg_add_le hα₀ hα₁ ?_ ?_
    · by_cases hki : k = i
      · rw [hki, Pi.single_eq_same, mul_one, arg_half_add_argParam_I hα₀ hα₁, abs_of_pos hα₀]
      · simp [Pi.single_eq_of_ne hki, hα₀.le]
    · by_cases hkj : k = j
      · rw [hkj, Pi.single_eq_same, mul_one, arg_half_sub_argParam_I hα₀ hα₁, abs_neg,
          abs_of_pos hα₀]
      · simp [Pi.single_eq_of_ne hkj, hα₀.le]
  · have h1 : ∀ l : Fin m, (∑ k : Fin m, (Pi.single l (1 : ℂ) : Fin m → ℂ) k) = 1 :=
      fun _ ↦ by simp
    simp_rw [purePairStrategy_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1]; ring

/-- Every vector $d^k$ belongs to $S^m_\alpha$ for $\alpha \in (0, \frac{\pi}{2})$. -/
theorem pureStrategyVec_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) (k : Fin (m ^ 2)) :
    pureStrategyVec α k ∈ mixedStrategySet m α := by
  obtain ⟨i, j, h⟩ := pureStrategyVec_eq_purePairStrategy α k
  exact h ▸ purePairStrategy_mem_mixedStrategySet hα₀ hα₁ i j

private theorem injective_uncurry_purePairStrategy {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) :
    Function.Injective (Function.uncurry (purePairStrategy (m := m) α)) := by
  have hb : argParam α ≠ 0 := (argParam_pos hα₀ hα₁).ne'
  have hrecL (i j k : Fin m) : (purePairStrategy α i j k).re +
      (purePairStrategy α i j k).im / (2 * argParam α) = if k = i then 1 else 0 := by
    rw [purePairStrategy_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp <;> field_simp [hb] <;> ring
  have hrecR (i j k : Fin m) : (purePairStrategy α i j k).re -
      (purePairStrategy α i j k).im / (2 * argParam α) = if k = j then 1 else 0 := by
    rw [purePairStrategy_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp <;> field_simp [hb] <;> ring
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq; simp only [Function.uncurry_apply_pair] at heq
  have hi : i₁ = i₂ := by
    have h1 := hrecL i₁ j₁ i₁; have h2 := hrecL i₂ j₂ i₁
    rw [heq] at h1; rw [h1] at h2; by_contra hne; simp [hne] at h2
  have hj : j₁ = j₂ := by
    have h1 := hrecR i₁ j₁ j₁; have h2 := hrecR i₂ j₂ j₁
    rw [heq] at h1; rw [h1] at h2; by_contra hne; simp [hne] at h2
  exact Prod.ext hi hj

/-- The family $d^0, \dots, d^{m^2 - 1}$ is injective for $\alpha \in (0, \frac{\pi}{2})$. -/
theorem injective_pureStrategyVec {m : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    Function.Injective (pureStrategyVec (m := m) α) := by
  have hcard : (Set.range (pureStrategyVec (m := m) α)).ncard =
      (Set.univ : Set (Fin (m ^ 2))).ncard := by
    rw [range_pureStrategyVec,
      Set.ncard_range_of_injective (injective_uncurry_purePairStrategy hα₀ hα₁),
      Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, sq]
  exact Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq (by rwa [Set.image_univ]))

/-! ### Convexity and extreme-point characterization of $S^m_\alpha$ (Theorem 3.1) -/

/-- For $\alpha = 0$, the mixed strategy set $S^m_0$ is convex. -/
theorem convex_mixedStrategySet_zero (m : ℕ) : Convex ℝ (mixedStrategySet m 0) := by
  intro w hw h hh a b ha hb hab; rw [mem_mixedStrategySet_iff] at hw hh ⊢
  refine ⟨fun i ↦ ?_, by simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, hw.2, hh.2, ← add_smul, hab, one_smul]⟩
  obtain ⟨hw_re, hw_im⟩ := abs_arg_le_zero_iff.mp (hw.1 i)
  obtain ⟨hh_re, hh_im⟩ := abs_arg_le_zero_iff.mp (hh.1 i)
  rw [abs_arg_le_zero_iff]; refine ⟨?_, by simp [Complex.real_smul, hw_im, hh_im]⟩
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact add_nonneg (mul_nonneg ha hw_re) (mul_nonneg hb hh_re)

/-- For $\alpha \in (0, \frac{\pi}{2})$, the mixed complex strategy set $S^m_\alpha$ is convex. -/
theorem convex_mixedStrategySet (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    Convex ℝ (mixedStrategySet m α) := by
  intro w hw h hh a b ha hb hab; rw [mem_mixedStrategySet_iff] at hw hh ⊢
  refine ⟨fun i ↦ abs_arg_add_le hα₀ hα₁ (abs_arg_smul_le hα₀.le ha (hw.1 i))
    (abs_arg_smul_le hα₀.le hb (hh.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    hw.2, hh.2, ← add_smul, hab, one_smul]

private theorem sum_re_of_mem_mixedStrategySet {m : ℕ} {α : ℝ} {z : Fin m → ℂ}
    (hz : z ∈ mixedStrategySet m α) : ∑ i, (z i).re = 1 := by
  simpa using congr_arg Complex.re (mem_mixedStrategySet_iff.mp hz).2
private theorem sum_im_of_mem_mixedStrategySet {m : ℕ} {α : ℝ} {z : Fin m → ℂ}
    (hz : z ∈ mixedStrategySet m α) : ∑ i, (z i).im = 0 := by
  simpa using congr_arg Complex.im (mem_mixedStrategySet_iff.mp hz).2
private theorem re_nonneg_of_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₁ : α < Real.pi / 2)
    {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) (i : Fin m) : 0 ≤ (z i).re :=
  re_nonneg_of_abs_arg_le hα₁ ((mem_mixedStrategySet_iff.mp hz).1 i)
private theorem re_le_one_of_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₁ : α < Real.pi / 2)
    {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) (i : Fin m) : (z i).re ≤ 1 :=
  sum_re_of_mem_mixedStrategySet hz ▸ Finset.single_le_sum
    (fun j _ ↦ re_nonneg_of_mem_mixedStrategySet hα₁ hz j) (Finset.mem_univ i)
private theorem eq_zero_of_re_eq_zero {m : ℕ} {α : ℝ} (hα₁ : α < Real.pi / 2)
    {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) {k : Fin m} (hk : (z k).re = 0) :
    z k = 0 := by
  by_contra hk0
  linarith [re_pos_of_ne_zero_of_abs_arg_le hα₁ hk0 ((mem_mixedStrategySet_iff.mp hz).1 k)]

private theorem eq_single_of_re_ge_one {m : ℕ} {α : ℝ} (hα₁ : α < Real.pi / 2)
    {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) {k : Fin m} (hk : 1 ≤ (z k).re) :
    z = Pi.single k (1 : ℂ) := by
  classical
  have hrest : ∑ j ∈ Finset.univ.erase k, (z j).re = 0 := by
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ (z j).re) (Finset.mem_univ k),
      sum_re_of_mem_mixedStrategySet hz, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase k) ↦
        re_nonneg_of_mem_mixedStrategySet hα₁ hz j]
  have h0 : ∀ j ≠ k, z j = 0 := fun j hjk ↦ eq_zero_of_re_eq_zero hα₁ hz
    ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ re_nonneg_of_mem_mixedStrategySet hα₁ hz l).mp
      hrest j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩))
  have hzk : z k = 1 := by
    have hsum := (mem_mixedStrategySet_iff.mp hz).2
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ k),
      Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_erase.mp hj).1, add_zero] at hsum
    exact hsum
  ext j; by_cases hjk : j = k
  · subst hjk; simpa using hzk
  · simp [Pi.single_eq_of_ne hjk, h0 j hjk]

private theorem exists_ne_re_pos_of_re_lt_one {m : ℕ} {α : ℝ} {z : Fin m → ℂ}
    (hz : z ∈ mixedStrategySet m α) {i : Fin m} (hi : (z i).re < 1) :
    ∃ j : Fin m, i ≠ j ∧ 0 < (z j).re := by
  classical
  by_contra hnone; push Not at hnone
  linarith [Finset.add_sum_erase Finset.univ (fun k ↦ (z k).re) (Finset.mem_univ i),
    sum_re_of_mem_mixedStrategySet hz,
    Finset.sum_nonpos fun j (hj : j ∈ Finset.univ.erase i) ↦
      hnone j (Finset.mem_erase.mp hj).1.symm]

private theorem single_mem_pureStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < Real.pi / 2)
    (i : Fin m) : Pi.single i (1 : ℂ) ∈ pureStrategySet m α := by
  rw [mem_pureStrategySet_iff, mem_extremePoints_iff_left]
  refine ⟨single_mem_mixedStrategySet hα₀ i, fun w hw h hh ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
  have hre := congr_arg Complex.re (congr_fun heq i)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re] at hre
  exact eq_single_of_re_ge_one hα₁ hw (by
    nlinarith [re_le_one_of_mem_mixedStrategySet hα₁ hw i,
      re_le_one_of_mem_mixedStrategySet hα₁ hh i])

private theorem sum_pair_of_zero_outside {m : ℕ} {z : Fin m → ℂ} {p q : Fin m} (hpq : p ≠ q)
    (hzero : ∀ k : Fin m, k ≠ p → k ≠ q → z k = 0) : ∑ k, z k = z p + z q := by
  classical
  rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) z
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.sum_eq_zero fun k hk ↦
      hzero k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
    add_zero]

private theorem not_mem_pureStrategySet_of_radial_perturb {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α)
    {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) {i j : Fin m} (hij : i ≠ j)
    (hj0 : z j ≠ 0) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hi_pm : ∀ s : ℝ, (s = 1 ∨ s = -1) → |(z i + (s * ε) • z j).arg| ≤ α) :
    z ∉ pureStrategySet m α := by
  intro hz_pure
  let v : Fin m → ℂ := (ε • z j) • (Pi.single i 1 - Pi.single j 1)
  have hmem_pm : ∀ s : ℝ, (s = 1 ∨ s = -1) → z + s • v ∈ mixedStrategySet m α := by
    intro s hs; rw [mem_mixedStrategySet_iff]
    refine ⟨fun k ↦ ?_, by simp [v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, (mem_mixedStrategySet_iff.mp hz).2]⟩
    by_cases hki : k = i
    · subst hki
      have h1 : (z + s • v) k = z k + (s * ε) • z j := by
        simp [v, hij, Complex.real_smul]; ring
      exact h1 ▸ hi_pm s hs
    · by_cases hkj : k = j
      · subst hkj
        have h1 : (z + s • v) k = (1 - s * ε) • z k := by
          simp [v, hki, Complex.real_smul]; ring
        exact h1 ▸ abs_arg_smul_le hα₀ (by rcases hs with rfl | rfl <;> linarith)
          ((mem_mixedStrategySet_iff.mp hz).1 k)
      · simpa [v, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj] using
          (mem_mixedStrategySet_iff.mp hz).1 k
  have hseg : z ∈ openSegment ℝ (z + (1 : ℝ) • v) (z + (-1 : ℝ) • v) := ⟨1 / 2, 1 / 2,
    by norm_num, by norm_num, by norm_num, by ext k; simp [Complex.real_smul]; ring⟩
  have hwi := congr_fun ((mem_pureStrategySet_iff.mp hz_pure).2
    (hmem_pm 1 (Or.inl rfl)) (hmem_pm (-1) (Or.inr rfl)) hseg) i
  simp only [v, one_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, sub_zero, smul_eq_mul, mul_one, add_eq_left,
    Complex.real_smul] at hwi
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε₀.ne') hj0 hwi
private theorem not_mem_pureStrategySet_of_same_ray {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α)
    {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) {i j : Fin m} (hij : i ≠ j)
    (hi_re : 0 < (z i).re) (hj_re : 0 < (z j).re)
    (hprop : (z i).im * (z j).re = (z i).re * (z j).im) : z ∉ pureStrategySet m α := by
  let r : ℝ := (z i).re / (z j).re
  have hr_pos : 0 < r := div_pos hi_re hj_re
  have hzi : z i = r • z j := Complex.ext
    (by simp [r, Complex.real_smul, div_mul_cancel₀ _ hj_re.ne']) (by
      simp only [r, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [← mul_inv_cancel_right₀ hj_re.ne' (z i).im, hprop, div_eq_mul_inv]; ring)
  set ε : ℝ := min r 1 / 2 with hε_def
  have hε_pos : 0 < ε := half_pos (lt_min hr_pos zero_lt_one)
  have hε_le_r : ε ≤ r := by linarith [min_le_left r 1]
  refine not_mem_pureStrategySet_of_radial_perturb hα₀ hz hij (fun h0 ↦ by simp [h0] at hj_re)
    hε_pos (by linarith [min_le_right r 1]) fun s hs ↦ ?_
  rw [hzi, ← add_smul]
  exact abs_arg_smul_le hα₀ (by rcases hs with rfl | rfl <;> linarith [hε_def])
    ((mem_mixedStrategySet_iff.mp hz).1 j)
private theorem exists_im_ne_zero_of_mem_pureStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < Real.pi / 2) {z : Fin m → ℂ} (hz : z ∈ pureStrategySet m α)
    (hne : ∀ k : Fin m, z ≠ Pi.single k 1) : ∃ i : Fin m, (z i).im ≠ 0 := by
  by_contra hall; push Not at hall
  have hz_mem : z ∈ mixedStrategySet m α := (mem_pureStrategySet_iff.mp hz).1
  obtain ⟨i, -, hi_pos⟩ := Finset.exists_lt_of_sum_lt (show ∑ k ∈ Finset.univ, (0 : ℝ) <
    ∑ k, (z k).re by simp [sum_re_of_mem_mixedStrategySet hz_mem])
  obtain ⟨j, hij, hj_pos⟩ := exists_ne_re_pos_of_re_lt_one hz_mem
    (lt_of_le_of_ne (re_le_one_of_mem_mixedStrategySet hα₁ hz_mem i)
      fun h1 ↦ hne i (eq_single_of_re_ge_one hα₁ hz_mem h1.ge))
  exact not_mem_pureStrategySet_of_same_ray hα₀ hz_mem hij hi_pos hj_pos (by simp [hall]) hz

/-- Every non-basis extreme point $z \in T^m_\alpha$ ($\alpha \in (0, \frac{\pi}{2})$) has
$|\arg(z_i)| = \alpha$ on every coordinate with $\mathrm{Re}(z_i) \in (0, 1)$. -/
theorem abs_arg_eq_of_mem_pureStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {z : Fin m → ℂ} (hz : z ∈ pureStrategySet m α) (hne : ∀ k : Fin m, z ≠ Pi.single k 1)
    {i : Fin m} (hre₀ : 0 < (z i).re) (hre₁ : (z i).re < 1) : |(z i).arg| = α := by
  have hz_mem : z ∈ mixedStrategySet m α := (mem_pureStrategySet_iff.mp hz).1
  by_contra hne_arg
  have him_lt : |(z i).im| < (z i).re * Real.tan α :=
    (abs_arg_lt_iff_abs_im_lt_re_mul_tan_of_re_pos hα₀ hα₁ hre₀).mp
      (lt_of_le_of_ne ((mem_mixedStrategySet_iff.mp hz_mem).1 i) hne_arg)
  have htan : 0 < Real.tan α := tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
  obtain ⟨l, hl_im⟩ := exists_im_ne_zero_of_mem_pureStrategySet hα₀.le hα₁ hz hne
  obtain ⟨j, hij, hj0⟩ : ∃ j : Fin m, i ≠ j ∧ z j ≠ 0 := by
    by_cases hli : l = i
    · obtain ⟨j, hij, hj_pos⟩ := exists_ne_re_pos_of_re_lt_one hz_mem hre₁
      exact ⟨j, hij, fun h0 ↦ by simp [h0] at hj_pos⟩
    · exact ⟨l, Ne.symm hli, fun h0 ↦ by simp [h0] at hl_im⟩
  have hj_pos : 0 < (z j).re :=
    re_pos_of_ne_zero_of_abs_arg_le hα₁ hj0 ((mem_mixedStrategySet_iff.mp hz_mem).1 j)
  have hj_im : |(z j).im| ≤ (z j).re * Real.tan α :=
    (abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp ((mem_mixedStrategySet_iff.mp hz_mem).1 j)
  set gap : ℝ := (z i).re * Real.tan α - |(z i).im|
  set denom : ℝ := 2 * ((z j).re * Real.tan α)
  have hdenom : 0 < denom := by positivity
  set ε : ℝ := min (1 / 2) (gap / denom)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr him_lt) hdenom)
  have hε_bound : ε * denom ≤ gap :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom.le).trans_eq
      (div_mul_cancel₀ gap hdenom.ne')
  have hmul_im : ε * |(z j).im| ≤ ε * ((z j).re * Real.tan α) :=
    mul_le_mul_of_nonneg_left hj_im hε_pos.le
  refine not_mem_pureStrategySet_of_radial_perturb hα₀.le hz_mem hij hj0 hε_pos
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) (fun s hs ↦ ?_) hz
  rw [abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁]
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : |(z i + (s * ε) • z j).im| ≤ |(z i).im| + ε * |(z j).im| := by
    simpa [Complex.real_smul, abs_mul, hs_abs, abs_of_pos hε_pos] using
      abs_add_le (z i).im (s * ε * (z j).im)
  have hre : (z i + (s * ε) • z j).re = (z i).re + s * ε * (z j).re := by simp [Complex.real_smul]
  rw [hre]; rcases hs with rfl | rfl <;> linarith

private theorem abs_im_eq_re_mul_tan_of_mem_pureStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) {z : Fin m → ℂ} (hz : z ∈ pureStrategySet m α)
    (hne : ∀ k : Fin m, z ≠ Pi.single k 1) {i : Fin m} (hre₀ : 0 < (z i).re) :
    |(z i).im| = (z i).re * Real.tan α := by
  have hz_mem : z ∈ mixedStrategySet m α := (mem_pureStrategySet_iff.mp hz).1
  have hre₁ : (z i).re < 1 := lt_of_le_of_ne (re_le_one_of_mem_mixedStrategySet hα₁ hz_mem i)
    fun h1 ↦ hne i (eq_single_of_re_ge_one hα₁ hz_mem h1.ge)
  have harg_eq : |(z i).arg| = α := abs_arg_eq_of_mem_pureStrategySet hα₀ hα₁ hz hne hre₀ hre₁
  exact le_antisymm ((abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp harg_eq.le)
    (not_lt.mp fun hlt ↦
      ((abs_arg_lt_iff_abs_im_lt_re_mul_tan_of_re_pos hα₀ hα₁ hre₀).mpr hlt).ne harg_eq)

/-- No non-basis extreme point $z \in T^m_\alpha$ ($\alpha \in (0, \frac{\pi}{2})$) can have two
distinct coordinates with imaginary parts both positive or both negative. -/
theorem not_same_im_sign_of_mem_pureStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) {z : Fin m → ℂ} (hz : z ∈ pureStrategySet m α)
    (hne : ∀ k : Fin m, z ≠ Pi.single k 1) {i j : Fin m} (hij : i ≠ j) :
    ¬ (0 < (z i).im ∧ 0 < (z j).im) ∧ ¬ ((z i).im < 0 ∧ (z j).im < 0) := by
  have hz_mem : z ∈ mixedStrategySet m α := (mem_pureStrategySet_iff.mp hz).1
  have haux (s : ℝ) (hs : s = 1 ∨ s = -1) (hi_s : 0 < s * (z i).im) (hj_s : 0 < s * (z j).im) :
      False := by
    have hi_re := re_pos_of_ne_zero_of_abs_arg_le hα₁ (fun h ↦ by simp [h] at hi_s)
      ((mem_mixedStrategySet_iff.mp hz_mem).1 i)
    have hj_re := re_pos_of_ne_zero_of_abs_arg_le hα₁ (fun h ↦ by simp [h] at hj_s)
      ((mem_mixedStrategySet_iff.mp hz_mem).1 j)
    have hi_eq := abs_im_eq_re_mul_tan_of_mem_pureStrategySet hα₀ hα₁ hz hne hi_re
    have hj_eq := abs_im_eq_re_mul_tan_of_mem_pureStrategySet hα₀ hα₁ hz hne hj_re
    have hprop : (z i).im * (z j).re = (z i).re * (z j).im := by
      rcases hs with rfl | rfl
      · simp only [one_mul] at hi_s hj_s
        rw [abs_of_pos hi_s] at hi_eq; rw [abs_of_pos hj_s] at hj_eq; nlinarith
      · simp only [neg_one_mul, neg_pos] at hi_s hj_s
        rw [abs_of_neg hi_s] at hi_eq; rw [abs_of_neg hj_s] at hj_eq; nlinarith
    exact not_mem_pureStrategySet_of_same_ray hα₀.le hz_mem hij hi_re hj_re hprop hz
  exact ⟨fun ⟨h1, h2⟩ ↦ haux 1 (Or.inl rfl) (by linarith) (by linarith),
    fun ⟨h1, h2⟩ ↦ haux (-1) (Or.inr rfl) (by linarith) (by linarith)⟩

private theorem two_support_props {m : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {v : Fin m → ℂ} (hv : v ∈ mixedStrategySet m α) {p q : Fin m} (hpq : p ≠ q)
    (hzero : ∀ k : Fin m, k ≠ p → k ≠ q → v k = 0) :
    (v p).re + (v q).re = 1 ∧ (v p).im + (v q).im = 0 ∧ (v p).im ≤ Real.tan α / 2 := by
  have hpq_sum : v p + v q = 1 :=
    sum_pair_of_zero_outside hpq hzero ▸ (mem_mixedStrategySet_iff.mp hv).2
  have hre : (v p).re + (v q).re = 1 := by simpa using congr_arg Complex.re hpq_sum
  have him : (v p).im + (v q).im = 0 := by simpa using congr_arg Complex.im hpq_sum
  have hp_im : (v p).im ≤ (v p).re * Real.tan α := (le_abs_self _).trans
    ((abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp ((mem_mixedStrategySet_iff.mp hv).1 p))
  have hq_im : -(v q).im ≤ (v q).re * Real.tan α := (neg_le_abs _).trans
    ((abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp ((mem_mixedStrategySet_iff.mp hv).1 q))
  have htan_sum : (v p).re * Real.tan α + (v q).re * Real.tan α = Real.tan α := by
    rw [← add_mul, hre, one_mul]
  exact ⟨hre, him, by linarith⟩

private theorem eq_purePairStrategy_of_coords {m : ℕ} (α : ℝ) {z : Fin m → ℂ} {p q : Fin m}
    (hpq : p ≠ q) (hp_re : (z p).re = 1 / 2) (hp_im : (z p).im = Real.tan α / 2)
    (hq_re : (z q).re = 1 / 2) (hq_im : (z q).im = -(Real.tan α / 2))
    (hzero : ∀ k : Fin m, k ≠ p → k ≠ q → z k = 0) : z = purePairStrategy α p q := by
  ext k; by_cases hkp : k = p
  · subst hkp; rw [purePairStrategy_apply_left α hpq]
    refine Complex.ext (by simp [hp_re]) ?_
    have hrhs : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I).im = argParam α := by simp
    rw [hrhs, argParam_def, hp_im]
  · by_cases hkq : k = q
    · subst hkq; rw [purePairStrategy_apply_right α hpq]
      refine Complex.ext (by simp [hq_re]) ?_
      have hrhs : ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I).im = -argParam α := by simp
      rw [hrhs, argParam_def, hq_im]
    · rw [hzero k hkp hkq, purePairStrategy_apply_of_ne α hkp hkq]

private theorem mem_range_pureStrategyVec_of_mem_pureStrategySet {m : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {z : Fin m → ℂ} (hz : z ∈ pureStrategySet m α) :
    z ∈ Set.range (pureStrategyVec (m := m) α) := by
  by_cases hbasis : ∃ k : Fin m, z = Pi.single k 1
  · rcases hbasis with ⟨k, rfl⟩
    exact purePairStrategy_self α k ▸ exists_pureStrategyVec_eq_purePairStrategy α k k
  · push Not at hbasis
    have hz_mem : z ∈ mixedStrategySet m α := (mem_pureStrategySet_iff.mp hz).1
    obtain ⟨l, hl_im⟩ := exists_im_ne_zero_of_mem_pureStrategySet hα₀.le hα₁ hz hbasis
    have hsum_im : ∑ k, (z k).im = 0 := sum_im_of_mem_mixedStrategySet hz_mem
    obtain ⟨p, hp_pos⟩ : ∃ p : Fin m, 0 < (z p).im := by
      by_contra hle; push Not at hle
      exact hl_im ((Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ hle k).mp hsum_im l
        (Finset.mem_univ l))
    obtain ⟨q, hq_neg⟩ : ∃ q : Fin m, (z q).im < 0 := by
      by_contra hge; push Not at hge
      exact hl_im ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hge k).mp hsum_im l
        (Finset.mem_univ l))
    have hpq : p ≠ q := fun h ↦ by subst h; linarith
    have htan : 0 < Real.tan α := tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
    have hzero : ∀ k : Fin m, k ≠ p → k ≠ q → z k = 0 := fun k hkp hkq ↦ by
      have hk_im0 : (z k).im = 0 := by
        rcases lt_trichotomy (z k).im 0 with hneg | h0 | hpos
        · exact False.elim ((not_same_im_sign_of_mem_pureStrategySet hα₀ hα₁ hz hbasis hkq.symm).2
            ⟨hq_neg, hneg⟩)
        · exact h0
        · exact False.elim ((not_same_im_sign_of_mem_pureStrategySet hα₀ hα₁ hz hbasis hkp.symm).1
            ⟨hp_pos, hpos⟩)
      refine Complex.ext ?_ hk_im0
      rcases (re_nonneg_of_mem_mixedStrategySet hα₁ hz_mem k).eq_or_lt with h0 | hpos
      · exact h0.symm
      · have him_eq := abs_im_eq_re_mul_tan_of_mem_pureStrategySet hα₀ hα₁ hz hbasis hpos
        rw [hk_im0, abs_zero] at him_eq; nlinarith
    obtain ⟨hre_sum, him_sum, -⟩ := two_support_props hα₀ hα₁ hz_mem hpq hzero
    have hp_im_eq := abs_im_eq_re_mul_tan_of_mem_pureStrategySet hα₀ hα₁ hz hbasis
      (re_pos_of_ne_zero_of_abs_arg_le hα₁ (fun h ↦ by simp [h] at hp_pos)
        ((mem_mixedStrategySet_iff.mp hz_mem).1 p))
    have hq_im_eq := abs_im_eq_re_mul_tan_of_mem_pureStrategySet hα₀ hα₁ hz hbasis
      (re_pos_of_ne_zero_of_abs_arg_le hα₁ (fun h ↦ by simp [h] at hq_neg)
        ((mem_mixedStrategySet_iff.mp hz_mem).1 q))
    rw [abs_of_pos hp_pos] at hp_im_eq; rw [abs_of_neg hq_neg] at hq_im_eq
    have hp_half : (z p).re = 1 / 2 := by nlinarith
    have hp_im : (z p).im = Real.tan α / 2 := by rw [hp_half] at hp_im_eq; linarith
    exact eq_purePairStrategy_of_coords α hpq hp_half hp_im (by linarith) (by linarith) hzero ▸
      exists_pureStrategyVec_eq_purePairStrategy α p q

private theorem purePairStrategy_mem_pureStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) (p q : Fin m) :
    purePairStrategy α p q ∈ pureStrategySet m α := by
  by_cases hpq : p = q
  · subst hpq; rw [purePairStrategy_self]; exact single_mem_pureStrategySet hα₀.le hα₁ p
  · rw [mem_pureStrategySet_iff, mem_extremePoints_iff_left]
    refine ⟨purePairStrategy_mem_mixedStrategySet hα₀ hα₁ p q,
      fun w hw h hh ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
    have hzero_both : ∀ k : Fin m, k ≠ p → k ≠ q → w k = 0 ∧ h k = 0 := fun k hkp hkq ↦ by
      have hk := congr_arg Complex.re (congr_fun heq k)
      rw [purePairStrategy_apply_of_ne α hkp hkq] at hk
      simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hk
      have hw_nn := re_nonneg_of_mem_mixedStrategySet hα₁ hw k
      have hh_nn := re_nonneg_of_mem_mixedStrategySet hα₁ hh k
      exact ⟨eq_zero_of_re_eq_zero hα₁ hw (by nlinarith),
        eq_zero_of_re_eq_zero hα₁ hh (by nlinarith)⟩
    obtain ⟨hw_re_sum, hw_im_sum, hw_im_bound⟩ :=
      two_support_props hα₀ hα₁ hw hpq fun k h1 h2 ↦ (hzero_both k h1 h2).1
    obtain ⟨_, _, hh_im_bound⟩ :=
      two_support_props hα₀ hα₁ hh hpq fun k h1 h2 ↦ (hzero_both k h1 h2).2
    have hp_im_comb : a * (w p).im + b * (h p).im = Real.tan α / 2 := by
      have hp_eq := congr_arg Complex.im (congr_fun heq p)
      rw [purePairStrategy_apply_left α hpq] at hp_eq
      simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.div_ofNat_im,
        Complex.one_im, zero_div, Complex.I_re, Complex.I_im, mul_one, zero_add] at hp_eq
      rwa [argParam_def] at hp_eq
    have hw_im_eq : (w p).im = Real.tan α / 2 :=
      le_antisymm hw_im_bound (not_lt.mp fun hlt ↦ by
        have : a * (Real.tan α / 2) + b * (Real.tan α / 2) = Real.tan α / 2 := by
          rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hh_im_bound hb.le])
    have hw_p_im : (w p).im ≤ (w p).re * Real.tan α := (le_abs_self _).trans
      ((abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp ((mem_mixedStrategySet_iff.mp hw).1 p))
    have hw_q_im : -(w q).im ≤ (w q).re * Real.tan α := (neg_le_abs _).trans
      ((abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp ((mem_mixedStrategySet_iff.mp hw).1 q))
    have htan : 0 < Real.tan α := tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
    exact eq_purePairStrategy_of_coords α hpq (by nlinarith) hw_im_eq (by nlinarith) (by linarith)
      fun k h1 h2 ↦ (hzero_both k h1 h2).1

/-- For $\alpha \in (0, \frac{\pi}{2})$, $T^m_\alpha = \{d^0, \dots, d^{m^2 - 1}\}$. -/
theorem pureStrategySet_eq_range_pureStrategyVec (m : ℕ) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) :
    pureStrategySet m α = Set.range (pureStrategyVec (m := m) α) := by
  ext z; refine ⟨mem_range_pureStrategyVec_of_mem_pureStrategySet hα₀ hα₁, ?_⟩
  rintro ⟨k, rfl⟩; obtain ⟨i, j, h⟩ := pureStrategyVec_eq_purePairStrategy α k
  exact h ▸ purePairStrategy_mem_pureStrategySet hα₀ hα₁ i j

/-- For $\alpha \in (0, \frac{\pi}{2})$, $T^m_\alpha$ has cardinality $m^2$. -/
theorem ncard_pureStrategySet (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    (pureStrategySet m α).ncard = m ^ 2 := by
  rw [pureStrategySet_eq_range_pureStrategyVec m hα₀ hα₁,
    Set.ncard_range_of_injective (injective_pureStrategyVec hα₀ hα₁),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Strategy polytope theorem via constructive pair extraction (Theorem 3.2) -/

private noncomputable def pairResidualVec {m : ℕ} (α : ℝ) (lam mu : Fin m → ℝ) : Fin m → ℂ :=
  fun k ↦ (lam k : ℂ) * ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) +
    (mu k : ℂ) * ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I)

private theorem update_sub_props {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (p : Fin m)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ f p) :
    (∀ i, 0 ≤ Function.update f p (f p - c) i) ∧
      (∀ i, Function.update f p (f p - c) i ≤ f i) ∧
      ∑ i, Function.update f p (f p - c) i = ∑ i, f i - c := by
  refine ⟨fun i ↦ by by_cases h : i = p <;> simp [h, sub_nonneg.mpr hc₁, hf i],
    fun i ↦ by by_cases h : i = p <;> simp [h, hc₀], ?_⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ p), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)]; ring

private theorem extract_purePairStrategies {m : ℕ} (α : ℝ) :
    ∀ N : ℕ, ∀ (lam mu : Fin m → ℝ),
      (Finset.univ.filter fun i ↦ 0 < lam i).card +
        (Finset.univ.filter fun j ↦ 0 < mu j).card = N →
      (∀ i, 0 ≤ lam i) → (∀ j, 0 ≤ mu j) → (∀ i, lam i = 0 ∨ mu i = 0) → ∑ i, lam i = ∑ j, mu j →
      ∃ C : Fin m → Fin m → ℝ, (∀ i j, 0 ≤ C i j) ∧ (∀ i, C i i = 0) ∧
        (∑ i, ∑ j, C i j = ∑ i, lam i) ∧
        (∑ i, ∑ j, C i j • purePairStrategy α i j = pairResidualVec α lam mu) := by
  classical
  intro N; induction N using Nat.strongRecOn with | ind N ih =>
    intro lam mu hN hlam hmu hdisj hsum
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hlam i).eq_or_lt with h0 | hpos
    · have hlam0 : ∀ i, lam i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hlam k).mp h0.symm i (Finset.mem_univ i)
      have hmu0 : ∀ j, mu j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hmu k).mp (hsum.symm.trans h0.symm) j
          (Finset.mem_univ j)
      exact ⟨0, fun _ _ ↦ le_rfl, fun _ ↦ rfl, by simp [hlam0],
        by ext k; simp [pairResidualVec, hlam0, hmu0]⟩
    · obtain ⟨p, -, hp⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ i ∈ Finset.univ, (0 : ℝ) < ∑ i, lam i by simpa using hpos)
      obtain ⟨q, -, hq⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ j ∈ Finset.univ, (0 : ℝ) < ∑ j, mu j by simpa [← hsum] using hpos)
      have hpq : p ≠ q := fun h ↦ by subst h; rcases hdisj p with h0 | h0 <;> linarith
      set c := min (lam p) (mu q)
      have hc_pos : 0 < c := lt_min hp hq
      let lam' := Function.update lam p (lam p - c); let mu' := Function.update mu q (mu q - c)
      obtain ⟨hlam'_nn, hlam'_le, hsum_lam'⟩ :=
        update_sub_props hlam p hc_pos.le (min_le_left _ _)
      obtain ⟨hmu'_nn, hmu'_le, hsum_mu'⟩ :=
        update_sub_props hmu q hc_pos.le (min_le_right _ _)
      have hdisj' : ∀ i, lam' i = 0 ∨ mu' i = 0 := fun i ↦
        (hdisj i).imp (fun h0 ↦ le_antisymm ((hlam'_le i).trans_eq h0) (hlam'_nn i))
          (fun h0 ↦ le_antisymm ((hmu'_le i).trans_eq h0) (hmu'_nn i))
      let A := Finset.univ.filter fun i : Fin m ↦ 0 < lam i
      let B := Finset.univ.filter fun j : Fin m ↦ 0 < mu j
      let A' := Finset.univ.filter fun i : Fin m ↦ 0 < lam' i
      let B' := Finset.univ.filter fun j : Fin m ↦ 0 < mu' j
      have hA'_sub : A' ⊆ A := fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans_le (hlam'_le i)⟩
      have hB'_sub : B' ⊆ B := fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans_le (hmu'_le j)⟩
      have hlt_card : A'.card + B'.card < N := by
        have hAB : A.card + B.card = N := hN
        rcases min_choice (lam p) (mu q) with hmin | hmin
        · have hp_not : p ∉ A' := by simp [A', lam', c, hmin]
          have h1 := Finset.card_lt_card ⟨hA'_sub, fun hs ↦ hp_not (hs (by simp [A, hp]))⟩
          have h2 := Finset.card_le_card hB'_sub; omega
        · have hq_not : q ∉ B' := by simp [B', mu', c, hmin]
          have h1 := Finset.card_lt_card ⟨hB'_sub, fun hs ↦ hq_not (hs (by simp [B, hq]))⟩
          have h2 := Finset.card_le_card hA'_sub; omega
      obtain ⟨C', hC'_nn, hC'_diag, hC'_sum, hC'_vec⟩ :=
        ih (A'.card + B'.card) hlt_card lam' mu' rfl hlam'_nn hmu'_nn hdisj' (by linarith)
      let C : Fin m → Fin m → ℝ := fun i j ↦ C' i j + if i = p ∧ j = q then c else 0
      refine ⟨C, fun i j ↦ by dsimp only [C]; split_ifs <;> linarith [hC'_nn i j], fun i ↦ ?_,
        ?_, ?_⟩
      · simp [C, hC'_diag i, show ¬(i = p ∧ i = q) from fun h ↦ hpq (h.1.symm.trans h.2)]
      · have hdelta : (∑ i, ∑ j, if i = p ∧ j = q then c else 0) = c := by simp [ite_and]
        have hsplit : ∑ i, ∑ j, C i j =
            (∑ i, ∑ j, C' i j) + ∑ i, ∑ j, if i = p ∧ j = q then c else 0 := by
          simp_rw [C, Finset.sum_add_distrib]
        dsimp only [lam'] at hC'_sum; linarith
      · have hdelta :
            (∑ i, ∑ j, (if i = p ∧ j = q then c else 0) • purePairStrategy α i j) =
              c • purePairStrategy α p q := by simp [ite_and, ite_smul]
        have hsplit : (∑ i, ∑ j, C i j • purePairStrategy α i j) =
            (∑ i, ∑ j, C' i j • purePairStrategy α i j) +
              ∑ i, ∑ j, (if i = p ∧ j = q then c else 0) • purePairStrategy α i j := by
          simp_rw [C, add_smul, Finset.sum_add_distrib]
        rw [hsplit, hC'_vec, hdelta]; ext k
        have hlk : (lam' k : ℂ) + (c : ℂ) * (Pi.single p (1 : ℂ) : Fin m → ℂ) k = lam k := by
          by_cases h : k = p <;> simp [lam', h]
        have hmk : (mu' k : ℂ) + (c : ℂ) * (Pi.single q (1 : ℂ) : Fin m → ℂ) k = mu k := by
          by_cases h : k = q <;> simp [mu', h]
        simp only [Pi.add_apply, Pi.smul_apply, pairResidualVec, purePairStrategy_apply,
          Complex.real_smul]
        linear_combination ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) * hlk +
          ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) * hmk

/-- For $\alpha \in (0, \frac{\pi}{2})$, $S^m_\alpha = \mathrm{conv}(T^m_\alpha)$. -/
theorem mixedStrategySet_eq_convexHull_pureStrategySet (m : ℕ) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) :
    mixedStrategySet m α = convexHull ℝ (pureStrategySet m α) := by
  classical
  apply Set.Subset.antisymm
  · intro z hz
    set b : ℝ := argParam α with hb_def
    have hb : 0 < b := argParam_pos hα₀ hα₁
    have h2b : 2 * b = Real.tan α := by rw [hb_def, argParam_def]; ring
    let lam : Fin m → ℝ := fun i ↦ max ((z i).im / b) 0
    let mu : Fin m → ℝ := fun i ↦ max (-(z i).im / b) 0
    let kap : Fin m → ℝ := fun i ↦ (z i).re - (lam i + mu i) / 2
    have hparts : ∀ i, (lam i = 0 ∨ mu i = 0) ∧ lam i - mu i = (z i).im / b ∧
        lam i + mu i = |(z i).im| / b := fun i ↦ by
      rcases le_total 0 (z i).im with him | him
      · have h1 : lam i = (z i).im / b := max_eq_left (div_nonneg him hb.le)
        have h2 : mu i = 0 :=
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr him) hb.le)
        exact ⟨Or.inr h2, by linarith, by rw [abs_of_nonneg him, h1, h2, add_zero]⟩
      · have h1 : lam i = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg him hb.le)
        have h2 : mu i = -(z i).im / b := max_eq_left (div_nonneg (neg_nonneg.mpr him) hb.le)
        exact ⟨Or.inl h1, by rw [neg_div] at h2; linarith,
          by rw [abs_of_nonpos him, h1, h2, zero_add]⟩
    have hkap_nn : ∀ i, 0 ≤ kap i := fun i ↦ by
      have him_le : |(z i).im| ≤ (z i).re * (2 * b) := h2b.symm ▸
        (abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp ((mem_mixedStrategySet_iff.mp hz).1 i)
      rw [sub_nonneg, (hparts i).2.2, div_div, mul_comm b 2]
      exact (div_le_iff₀ (by positivity)).mpr him_le
    have hsum_eq : ∑ i, lam i = ∑ i, mu i := by
      have hsub0 : ∑ i, (lam i - mu i) = 0 := by
        simp_rw [(hparts _).2.1, div_eq_mul_inv, ← Finset.sum_mul,
          sum_im_of_mem_mixedStrategySet hz, zero_mul]
      rw [Finset.sum_sub_distrib] at hsub0; linarith
    have hweight_sum : (∑ i, lam i) + ∑ i, kap i = 1 := by
      have hkap_sum : ∑ i, kap i =
          ∑ i, (z i).re - ((∑ i, lam i) * 2⁻¹ + (∑ i, mu i) * 2⁻¹) := by
        simp_rw [kap, div_eq_mul_inv, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul]
      linarith [sum_re_of_mem_mixedStrategySet hz]
    obtain ⟨C, hC_nn, _, hC_sum, hC_vec⟩ := extract_purePairStrategies α _ lam mu rfl
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) (fun i ↦ (hparts i).1) hsum_eq
    let W : Fin m × Fin m → ℝ := fun x ↦ C x.1 x.2 + if x.1 = x.2 then kap x.1 else 0
    have hW_nn : ∀ x ∈ (Finset.univ : Finset (Fin m × Fin m)), 0 ≤ W x :=
      fun x _ ↦ by dsimp only [W]; split_ifs <;> linarith [hC_nn x.1 x.2, hkap_nn x.1]
    have hW_sum : ∑ x ∈ (Finset.univ : Finset (Fin m × Fin m)), W x = 1 := by
      rw [Fintype.sum_prod_type]; simp [W, Finset.sum_add_distrib, hC_sum, hweight_sum]
    have hW_vec : (∑ x ∈ (Finset.univ : Finset (Fin m × Fin m)),
        W x • purePairStrategy α x.1 x.2) = z := by
      rw [Fintype.sum_prod_type]; simp_rw [W, add_smul, Finset.sum_add_distrib]
      have hdiag : (∑ i : Fin m, ∑ j : Fin m, (if i = j then kap i else 0) •
          purePairStrategy α i j) = ∑ i : Fin m, kap i • Pi.single i (1 : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [purePairStrategy_self]
      rw [hC_vec, hdiag]; ext k
      have hk_single : (∑ i : Fin m, kap i • Pi.single i (1 : ℂ)) k = (kap k : ℂ) := by
        rw [Finset.sum_apply]; simp [Complex.real_smul, Pi.single_apply]
      have him_k : (lam k - mu k) * b = (z k).im := by
        rw [(hparts k).2.1, div_mul_cancel₀ _ hb.ne']
      rw [Pi.add_apply, hk_single, pairResidualVec, ← hb_def, ← Complex.re_add_im (z k), ← him_k]
      dsimp only [kap]; push_cast; ring
    rw [← hW_vec]
    exact (convex_convexHull ℝ (pureStrategySet m α)).sum_mem hW_nn hW_sum fun x _ ↦
      subset_convexHull ℝ (pureStrategySet m α)
        (purePairStrategy_mem_pureStrategySet hα₀ hα₁ x.1 x.2)
  · rw [pureStrategySet_def]
    exact convexHull_min extremePoints_subset (convex_mixedStrategySet m hα₀ hα₁)

/-- For $\alpha \in (0, \frac{\pi}{2})$, $S^m_\alpha$ is the convex hull of $\{d^k\}$. -/
theorem mixedStrategySet_eq_convexHull_range_pureStrategyVec (m : ℕ) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) :
    mixedStrategySet m α = convexHull ℝ (Set.range (pureStrategyVec (m := m) α)) := by
  rw [mixedStrategySet_eq_convexHull_pureStrategySet m hα₀ hα₁,
    pureStrategySet_eq_range_pureStrategyVec m hα₀ hα₁]

/-- For $\alpha \in (0, \frac{\pi}{2})$, $S^m_\alpha$ is a convex polytope. -/
theorem isPolytope_mixedStrategySet (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    Convex.IsPolytope (mixedStrategySet m α) := by
  classical
  rw [Convex.isPolytope_iff]
  refine ⟨Finset.univ.image (pureStrategyVec (m := m) α), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
    ← mixedStrategySet_eq_convexHull_range_pureStrategyVec m hα₀ hα₁]

/-- For $\alpha \in (0, \frac{\pi}{2})$, $S^m_\alpha$ is compact. -/
theorem isCompact_mixedStrategySet (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    IsCompact (mixedStrategySet m α) :=
  (isPolytope_mixedStrategySet m hα₀ hα₁).isCompact

/-- For $m \ge 1$ and $\alpha \ge 0$, $S^m_\alpha$ is nonempty. -/
theorem nonempty_mixedStrategySet (m : ℕ) [NeZero m] {α : ℝ} (hα₀ : 0 ≤ α) :
    (mixedStrategySet m α).Nonempty :=
  ⟨Pi.single 0 (1 : ℂ), single_mem_mixedStrategySet hα₀ 0⟩

end Papers.arxiv_2204_02277
