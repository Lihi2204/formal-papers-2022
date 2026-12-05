module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10088.FirstMethodCurve

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Section 2: Nagell–Lutz Infinite-Order Proof for `firstMethodPoint`

This module proves `firstMethodPoint_not_isOfFinAddOrder` (Section 2, line 79): for all nonzero
integers $m, n$ with $|m| \neq |n|$, the point $P$ on `firstMethodCurve m n` has infinite order
and `(firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Point` is infinite. The proof divides out
$g = \gcd(m, n)$, scales to the integral model `firstMethodIntCurve m₀ n₀`, and applies
Nagell–Lutz to $2P$ (when $|m_0| \ge 3$) or $3P$ (when $|m_0| \in \{1, 2\}$).

## Main declarations

- `Papers.arxiv_2208_10088.firstMethodPoint_not_isOfFinAddOrder`:
  Nagell–Lutz non-torsion theorem for $P$ on `firstMethodCurve m n` when $m \neq 0$, $n \neq 0$,
  and $|m| \neq |n|$.
- `Papers.arxiv_2208_10088.firstMethodPoint_two_nsmul`,
  `Papers.arxiv_2208_10088.firstMethodPoint_three_nsmul`:
  explicit coordinates of $2P$ and $3P$ on `firstMethodCurve m n` over $\mathbb{Q}$.

## Source correspondence

* Section 2 (`main.tex`, line 79):
  infinite-order proof for $P$ on $E$ via the Nagell–Lutz theorem.

## Formalization Notes

See `README.md#formalization-notes` (Section 2, item 1) for counterexamples when $m = 0$
or $|m| = |n|$.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

private lemma algebraMap_self_apply {K : Type*} [Field K] (x : K) : algebraMap K K x = x := rfl

private def intCurvePX (m n : ℚ) : ℚ :=
  2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4)

private def intCurvePY (m n : ℚ) : ℚ :=
  16 * m * (m ^ 8 - n ^ 8)

private lemma equation_intCurve_P (m n : ℚ) :
    ((firstMethodIntCurve m n).baseChange ℚ).toAffine.Equation
      (intCurvePX m n) (intCurvePY m n) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, firstMethodIntCurve_def,
    intCurvePX, intCurvePY, algebraMap_self_apply]
  ring1

private lemma nonsingular_intCurve_P {m n : ℤ} (hn : n ≠ 0) (hmn : m.natAbs ≠ n.natAbs) :
    ((firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ).toAffine.Nonsingular
      (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ)) := by
  have : (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic := isElliptic_firstMethodCurve_rat hn hmn
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hΔ : ((firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, firstMethodIntCurve_Δ]
    simp only [algebraMap_self_apply]
    have hΔE := isUnit_iff_ne_zero.mp (firstMethodCurve (m : ℚ) (n : ℚ)).isUnit_Δ
    rw [firstMethodCurve_Δ hnq] at hΔE
    exact mul_ne_zero (mul_ne_zero (by positivity) (by
      intro h0
      apply hΔE
      have h0' : ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) ^ 4 = 0 := h0
      rw [h0']
      ring1)) (by
      intro h0
      apply hΔE
      have h0' : ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2 = 0 := h0
      rw [h0']
      ring1)
  exact (((firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange
      ℚ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (equation_intCurve_P (m : ℚ) (n : ℚ))

private lemma two_nsmul_intCurve_P {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    ∃ (hns₂ : ((firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ).toAffine.Nonsingular
      (((m : ℚ) ^ 8 + 4 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 + (n : ℚ) ^ 8) / (m : ℚ) ^ 2)
      (((m : ℚ) ^ 4 - (n : ℚ) ^ 4) * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) / (m : ℚ) ^ 3)),
    (2 : ℕ) • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ))
      (nonsingular_intCurve_P hn hmn) = Affine.Point.some _ _ hns₂ := by
  set W₀ := (firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ
  set x₀ := intCurvePX (m : ℚ) (n : ℚ)
  set y₀ := intCurvePY (m : ℚ) (n : ℚ)
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hm8n8 : (m : ℚ) ^ 8 - (n : ℚ) ^ 8 ≠ 0 := by
    intro h0
    have heq8 : m ^ 8 = n ^ 8 := by exact_mod_cast sub_eq_zero.mp h0
    have habs8 : m.natAbs ^ 8 = n.natAbs ^ 8 := by
      simpa [Int.natAbs_pow] using congrArg Int.natAbs heq8
    exact hmn (Nat.pow_left_injective (by decide : 8 ≠ 0) habs8)
  have hy_ne : y₀ ≠ W₀.toAffine.negY x₀ y₀ := by
    intro hy
    have hdiff : y₀ - W₀.toAffine.negY x₀ y₀ = 0 := sub_eq_zero.mpr hy
    have hval : y₀ - W₀.toAffine.negY x₀ y₀ =
        16 * (m : ℚ) * ((m : ℚ) ^ 8 - (n : ℚ) ^ 8) := by
      simp only [WeierstrassCurve.Affine.negY, W₀, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, firstMethodIntCurve_def, x₀, y₀, intCurvePX, intCurvePY,
        algebraMap_self_apply]
      ring1
    rw [hval] at hdiff
    exact mul_ne_zero (mul_ne_zero (by norm_num) hmq) hm8n8 hdiff
  have hsl : W₀.toAffine.slope x₀ x₀ y₀ y₀ = (5 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) / (m : ℚ) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    have hden : y₀ - W₀.toAffine.negY x₀ y₀ = 16 * (m : ℚ) * ((m : ℚ) ^ 8 - (n : ℚ) ^ 8) := by
      simp only [WeierstrassCurve.Affine.negY, W₀, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, firstMethodIntCurve_def, x₀, y₀, intCurvePX, intCurvePY,
        algebraMap_self_apply]
      ring1
    have hnum : 3 * x₀ ^ 2 + 2 * W₀.toAffine.a₂ * x₀ + W₀.toAffine.a₄ - W₀.toAffine.a₁ * y₀ =
        16 * ((m : ℚ) ^ 8 - (n : ℚ) ^ 8) * (5 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) := by
      simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map, firstMethodIntCurve_def,
        x₀, y₀, intCurvePX, intCurvePY, algebraMap_self_apply]
      ring1
    rw [hnum, hden]
    field_simp
  have hx₂ : W₀.toAffine.addX x₀ x₀ (W₀.toAffine.slope x₀ x₀ y₀ y₀) =
      ((m : ℚ) ^ 8 + 4 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 + (n : ℚ) ^ 8) / (m : ℚ) ^ 2 := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map, firstMethodIntCurve_def,
      x₀, intCurvePX, algebraMap_self_apply]
    field_simp
    ring1
  have hy₂ : W₀.toAffine.addY x₀ x₀ y₀ (W₀.toAffine.slope x₀ x₀ y₀ y₀) =
      ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) / (m : ℚ) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hx₂, hsl]
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map, firstMethodIntCurve_def,
      x₀, y₀, intCurvePX, intCurvePY, algebraMap_self_apply]
    field_simp
    ring1
  have hns_raw := WeierstrassCurve.Affine.nonsingular_add (nonsingular_intCurve_P hn hmn)
    (nonsingular_intCurve_P hn hmn) (fun hxy ↦ hy_ne hxy.right)
  have hns₂ : W₀.toAffine.Nonsingular
      (((m : ℚ) ^ 8 + 4 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 + (n : ℚ) ^ 8) / (m : ℚ) ^ 2)
      (((m : ℚ) ^ 4 - (n : ℚ) ^ 4) * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) / (m : ℚ) ^ 3) := by
    rwa [← hx₂, ← hy₂]
  refine ⟨hns₂, ?_⟩
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx₂, hy₂⟩

private lemma three_nsmul_intCurve_P {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    ∃ (hns₃ : ((firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ).toAffine.Nonsingular
      (2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
        24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2)
      (-32 * (m : ℚ) * ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) ^ 2 * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
        ((n : ℚ) ^ 8 - 8 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 - (m : ℚ) ^ 8) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 3)),
    (3 : ℕ) • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ))
      (nonsingular_intCurve_P hn hmn) = Affine.Point.some _ _ hns₃ := by
  set W₀ := (firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ
  set x₀ := intCurvePX (m : ℚ) (n : ℚ)
  set y₀ := intCurvePY (m : ℚ) (n : ℚ)
  obtain ⟨hns₂, h2P⟩ := two_nsmul_intCurve_P hm hn hmn
  set x₂ := ((m : ℚ) ^ 8 + 4 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 + (n : ℚ) ^ 8) / (m : ℚ) ^ 2
  set y₂ := ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
    (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) / (m : ℚ) ^ 3
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hm4n4 : (m : ℚ) ^ 4 - (n : ℚ) ^ 4 ≠ 0 := by
    intro h0
    have heq4 : m ^ 4 = n ^ 4 := by exact_mod_cast sub_eq_zero.mp h0
    have habs4 : m.natAbs ^ 4 = n.natAbs ^ 4 := by
      simpa [Int.natAbs_pow] using congrArg Int.natAbs heq4
    exact hmn (Nat.pow_left_injective (by decide : 4 ≠ 0) habs4)
  have h3m4n4 : 3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4 ≠ 0 := by
    have hmsq : 0 < (m : ℚ) ^ 2 := sq_pos_of_ne_zero hmq
    have hnsq : 0 < (n : ℚ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    have hm4 : 0 < (m : ℚ) ^ 4 := by positivity
    have hn4 : 0 < (n : ℚ) ^ 4 := by positivity
    linarith
  have hx_diff : x₀ - x₂ = ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) * (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) /
      (m : ℚ) ^ 2 := by
    simp only [x₀, x₂, intCurvePX]
    field_simp
    ring1
  have hx_ne : x₀ ≠ x₂ := by
    intro hx
    have hdiff : x₀ - x₂ = 0 := sub_eq_zero.mpr hx
    rw [hx_diff] at hdiff
    exact div_ne_zero (mul_ne_zero hm4n4 h3m4n4) (pow_ne_zero 2 hmq) hdiff
  have hsl : W₀.toAffine.slope x₀ x₂ y₀ y₂ =
      (13 * (m : ℚ) ^ 8 + 12 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 - (n : ℚ) ^ 8) /
        ((m : ℚ) * (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, hx_diff]
    simp only [y₀, y₂, intCurvePY]
    field_simp [hmq, hm4n4, h3m4n4]
    ring1
  have hx₃ : W₀.toAffine.addX x₀ x₂ (W₀.toAffine.slope x₀ x₂ y₀ y₂) =
      2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
        24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2 := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map, firstMethodIntCurve_def,
      x₀, x₂, intCurvePX, algebraMap_self_apply]
    field_simp [hmq, h3m4n4]
    ring1
  have hy₃ : W₀.toAffine.addY x₀ x₂ y₀ (W₀.toAffine.slope x₀ x₂ y₀ y₂) =
      -32 * (m : ℚ) * ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) ^ 2 * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
        ((n : ℚ) ^ 8 - 8 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 - (m : ℚ) ^ 8) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hx₃, hsl]
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map, firstMethodIntCurve_def,
      x₀, y₀, intCurvePX, intCurvePY, algebraMap_self_apply]
    field_simp [hmq, h3m4n4]
    ring1
  have hns_raw := WeierstrassCurve.Affine.nonsingular_add (nonsingular_intCurve_P hn hmn)
    hns₂ (fun hxy ↦ hx_ne hxy.left)
  have hns₃ : W₀.toAffine.Nonsingular
      (2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
        24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2)
      (-32 * (m : ℚ) * ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) ^ 2 * ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) *
        ((n : ℚ) ^ 8 - 8 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 - (m : ℚ) ^ 8) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 3) := by
    rwa [← hx₃, ← hy₃]
  refine ⟨hns₃, ?_⟩
  have h3_eq : (3 : ℕ) • Affine.Point.some x₀ y₀ (nonsingular_intCurve_P hn hmn) =
      Affine.Point.some x₀ y₀ (nonsingular_intCurve_P hn hmn) +
        (2 : ℕ) • Affine.Point.some x₀ y₀ (nonsingular_intCurve_P hn hmn) := by
    rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul]
  rw [h3_eq, h2P, WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx₃, hy₃⟩

private lemma int_dvd_of_isInteger_div {a b : ℤ} (hb : b ≠ 0)
    (h : IsLocalization.IsInteger ℤ ((a : ℚ) / (b : ℚ))) : b ∣ a := by
  obtain ⟨z, hz⟩ := h
  have hz' : (z : ℚ) = (a : ℚ) / (b : ℚ) := by simpa using hz
  rw [eq_div_iff (Int.cast_ne_zero.mpr hb)] at hz'
  have hz'' : a = z * b := by exact_mod_cast hz'.symm
  exact ⟨z, by linarith⟩

private lemma not_isInteger_four_mul_x₂ {m n : ℤ} (hcop : Nat.Coprime m.natAbs n.natAbs)
    (hm3 : 3 ≤ m.natAbs) :
    ¬ IsLocalization.IsInteger ℤ
      (4 * (((m : ℚ) ^ 8 + 4 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 + (n : ℚ) ^ 8) / (m : ℚ) ^ 2)) := by
  intro hint
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm3
  have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hcast : 4 * (((m : ℚ) ^ 8 + 4 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 + (n : ℚ) ^ 8) / (m : ℚ) ^ 2) =
      (((4 * (m ^ 8 + 4 * m ^ 4 * n ^ 4 + n ^ 8) : ℤ) : ℚ) / ((m ^ 2 : ℤ) : ℚ)) := by
    push_cast
    ring1
  rw [hcast] at hint
  have hdvd : m ^ 2 ∣ 4 * (m ^ 8 + 4 * m ^ 4 * n ^ 4 + n ^ 8) :=
    int_dvd_of_isInteger_div hm2_ne hint
  have hdvd_first : m ^ 2 ∣ 4 * (m ^ 8 + 4 * m ^ 4 * n ^ 4) :=
    ⟨4 * (m ^ 6 + 4 * m ^ 2 * n ^ 4), by ring1⟩
  have hdvd_last : m ^ 2 ∣ 4 * n ^ 8 := by
    have hsub := Int.dvd_sub hdvd hdvd_first
    convert hsub using 1
    ring1
  have hdvd_nat : m.natAbs ^ 2 ∣ 4 * n.natAbs ^ 8 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_last
  have hcop_pow : Nat.Coprime (m.natAbs ^ 2) (n.natAbs ^ 8) := hcop.pow 2 8
  have hdvd4 : m.natAbs ^ 2 ∣ 4 := hcop_pow.dvd_of_dvd_mul_right hdvd_nat
  have hle4 : m.natAbs ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hge9 : 9 ≤ m.natAbs ^ 2 := by nlinarith
  omega

private lemma natAbs_const_add_pow_four (c : ℕ) (n : ℤ) :
    ((c : ℤ) + n ^ 4).natAbs = c + n.natAbs ^ 4 := by
  have hpos : 0 ≤ (c : ℤ) + n ^ 4 := by positivity
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natAbs_of_nonneg hpos, Nat.cast_add, Nat.cast_pow]
  have hsq : ((n.natAbs : ℤ) ^ 2) = n ^ 2 := Int.natAbs_sq n
  linear_combination -((n.natAbs : ℤ) ^ 2 + n ^ 2) * hsq

private lemma not_isInteger_four_mul_x₃_of_abs_eq_one {m n : ℤ} (hm1 : m.natAbs = 1)
    (hn0 : n ≠ 0) (hn1 : n.natAbs ≠ 1) :
    ¬ IsLocalization.IsInteger ℤ
      (4 * (2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
        24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2)) := by
  intro hint
  have hm2 : m ^ 2 = 1 := by
    have hsq : ((m.natAbs : ℤ) ^ 2) = m ^ 2 := Int.natAbs_sq m
    rw [hm1] at hsq
    norm_num at hsq
    exact hsq.symm
  have hm4 : m ^ 4 = 1 := by linear_combination (m ^ 2 + 1) * hm2
  have hm8 : m ^ 8 = 1 := by linear_combination (m ^ 4 + 1) * hm4
  have hm12 : m ^ 12 = 1 := by linear_combination (m ^ 8 + m ^ 4 + 1) * hm4
  have hden_ne : (3 + n ^ 4) ^ 2 ≠ 0 := by positivity
  have hcast : 4 * (2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
      24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
      (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2) =
      (((8 * (2 + 37 * n ^ 4 + 24 * n ^ 8 - 15 * n ^ 12) : ℤ) : ℚ) /
        (((3 + n ^ 4) ^ 2 : ℤ) : ℚ)) := by
    have hm2q : (m : ℚ) ^ 2 = 1 := by exact_mod_cast hm2
    have hm4q : (m : ℚ) ^ 4 = 1 := by exact_mod_cast hm4
    have hm8q : (m : ℚ) ^ 8 = 1 := by exact_mod_cast hm8
    have hm12q : (m : ℚ) ^ 12 = 1 := by exact_mod_cast hm12
    push_cast
    rw [hm2q, hm4q, hm8q, hm12q]
    ring1
  rw [hcast] at hint
  have hdvd : (3 + n ^ 4) ^ 2 ∣ 8 * (2 + 37 * n ^ 4 + 24 * n ^ 8 - 15 * n ^ 12) :=
    int_dvd_of_isInteger_div hden_ne hint
  have hdvd1 : 3 + n ^ 4 ∣ 8 * (2 + 37 * n ^ 4 + 24 * n ^ 8 - 15 * n ^ 12) :=
    dvd_trans ⟨3 + n ^ 4, sq (3 + n ^ 4)⟩ hdvd
  have hid : 8 * (2 + 37 * n ^ 4 + 24 * n ^ 8 - 15 * n ^ 12) =
      (3 + n ^ 4) * (8 * (-15 * n ^ 8 + 69 * n ^ 4 - 170)) + 2 ^ 12 := by ring1
  rw [hid] at hdvd1
  have hdvd_pow2 : 3 + n ^ 4 ∣ (2 : ℤ) ^ 12 := by
    have hsub := Int.dvd_sub hdvd1 ⟨8 * (-15 * n ^ 8 + 69 * n ^ 4 - 170), rfl⟩
    simpa using hsub
  have hdvd_nat : 3 + n.natAbs ^ 4 ∣ 2 ^ 12 := by
    have hnat : (3 + n ^ 4).natAbs ∣ ((2 : ℤ) ^ 12).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_pow2
    have habs : (3 + n ^ 4).natAbs = 3 + n.natAbs ^ 4 := by
      simpa using natAbs_const_add_pow_four 3 n
    rwa [habs] at hnat
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_nat
  have hn_ge2 : 2 ≤ n.natAbs := by
    have hn_ne0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
    omega
  rcases Nat.even_or_odd n.natAbs with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht1 : 1 ≤ t := by omega
    have hodd : Odd (3 + n.natAbs ^ 4) := by
      rw [ht]
      exact ⟨8 * t ^ 4 + 1, by ring1⟩
    rw [hk] at hodd
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hk
      omega
    · exact Nat.not_even_iff_odd.mpr hodd (Even.pow_of_ne_zero even_two hk0)
  · have ht1 : 1 ≤ t := by omega
    have hfactor : 3 + n.natAbs ^ 4 = 4 * (4 * t ^ 4 + 8 * t ^ 3 + 6 * t ^ 2 + 2 * t + 1) := by
      rw [ht]
      ring1
    have hodd_part : Odd (4 * t ^ 4 + 8 * t ^ 3 + 6 * t ^ 2 + 2 * t + 1) :=
      ⟨2 * t ^ 4 + 4 * t ^ 3 + 3 * t ^ 2 + t, by ring1⟩
    have hdvd_odd : 4 * t ^ 4 + 8 * t ^ 3 + 6 * t ^ 2 + 2 * t + 1 ∣ 2 ^ k := by
      rw [← hk, hfactor]
      exact ⟨4, by ring1⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_odd
    rw [hj] at hodd_part
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at hj
      nlinarith
    · exact Nat.not_even_iff_odd.mpr hodd_part (Even.pow_of_ne_zero even_two hj0)

private lemma not_isInteger_four_mul_x₃_of_abs_eq_two {m n : ℤ} (hm2 : m.natAbs = 2)
    (hcop : Nat.Coprime m.natAbs n.natAbs) :
    ¬ IsLocalization.IsInteger ℤ
      (4 * (2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
        24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
        (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2)) := by
  intro hint
  have hm2_sq : m ^ 2 = 4 := by
    have hsq : ((m.natAbs : ℤ) ^ 2) = m ^ 2 := Int.natAbs_sq m
    rw [hm2] at hsq
    norm_num at hsq
    exact hsq.symm
  have hm4 : m ^ 4 = 16 := by linear_combination (m ^ 2 + 4) * hm2_sq
  have hm8 : m ^ 8 = 256 := by linear_combination (m ^ 4 + 16) * hm4
  have hm12 : m ^ 12 = 4096 := by linear_combination (m ^ 8 + 16 * m ^ 4 + 256) * hm4
  have hden_ne : (48 + n ^ 4) ^ 2 ≠ 0 := by positivity
  have hcast : 4 * (2 * (m : ℚ) ^ 2 * (2 * (m : ℚ) ^ 12 + 37 * (m : ℚ) ^ 8 * (n : ℚ) ^ 4 +
      24 * (m : ℚ) ^ 4 * (n : ℚ) ^ 8 - 15 * (n : ℚ) ^ 12) /
      (3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2) =
      (((32 * (8192 + 9472 * n ^ 4 + 384 * n ^ 8 - 15 * n ^ 12) : ℤ) : ℚ) /
        (((48 + n ^ 4) ^ 2 : ℤ) : ℚ)) := by
    have hm2q : (m : ℚ) ^ 2 = 4 := by exact_mod_cast hm2_sq
    have hm4q : (m : ℚ) ^ 4 = 16 := by exact_mod_cast hm4
    have hm8q : (m : ℚ) ^ 8 = 256 := by exact_mod_cast hm8
    have hm12q : (m : ℚ) ^ 12 = 4096 := by exact_mod_cast hm12
    push_cast
    rw [hm2q, hm4q, hm8q, hm12q]
    ring1
  rw [hcast] at hint
  have hdvd : (48 + n ^ 4) ^ 2 ∣ 32 * (8192 + 9472 * n ^ 4 + 384 * n ^ 8 - 15 * n ^ 12) :=
    int_dvd_of_isInteger_div hden_ne hint
  have hdvd1 : 48 + n ^ 4 ∣ 32 * (8192 + 9472 * n ^ 4 + 384 * n ^ 8 - 15 * n ^ 12) :=
    dvd_trans ⟨48 + n ^ 4, sq (48 + n ^ 4)⟩ hdvd
  have hid : 32 * (8192 + 9472 * n ^ 4 + 384 * n ^ 8 - 15 * n ^ 12) =
      (48 + n ^ 4) * (32 * (-15 * n ^ 8 + 1104 * n ^ 4 - 43520)) + 2 ^ 26 := by ring1
  rw [hid] at hdvd1
  have hdvd_pow2 : 48 + n ^ 4 ∣ (2 : ℤ) ^ 26 := by
    have hsub := Int.dvd_sub hdvd1 ⟨32 * (-15 * n ^ 8 + 1104 * n ^ 4 - 43520), rfl⟩
    simpa using hsub
  have hdvd_nat : 48 + n.natAbs ^ 4 ∣ 2 ^ 26 := by
    have hnat : (48 + n ^ 4).natAbs ∣ ((2 : ℤ) ^ 26).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_pow2
    have habs : (48 + n ^ 4).natAbs = 48 + n.natAbs ^ 4 := by
      simpa using natAbs_const_add_pow_four 48 n
    rwa [habs] at hnat
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_nat
  have hn_odd : Odd n.natAbs := by
    rw [hm2] at hcop
    exact Nat.coprime_two_left.mp hcop
  obtain ⟨t, ht⟩ := hn_odd
  have hodd : Odd (48 + n.natAbs ^ 4) := by
    rw [ht]
    exact ⟨8 * t ^ 4 + 16 * t ^ 3 + 12 * t ^ 2 + 4 * t + 24, by ring1⟩
  rw [hk] at hodd
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hk
    omega
  · exact Nat.not_even_iff_odd.mpr hodd (Even.pow_of_ne_zero even_two hk0)

private lemma addEquiv_cast_some {W₁ W₂ : WeierstrassCurve ℚ} (hEq : W₁ = W₂)
    {x y : ℚ} (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hEq
      (Affine.Point.some x y hns₁) = Affine.Point.some x y hns₂ := by
  subst hEq
  rfl

private lemma nsmul_some_of_curve_eq {W₁ W₂ : WeierstrassCurve ℚ} (hEq : W₁ = W₂)
    (k : ℕ) {x₀ y₀ x₁ y₁ : ℚ}
    (hns₀ : W₁.toAffine.Nonsingular x₀ y₀) (hns₁ : W₁.toAffine.Nonsingular x₁ y₁)
    (hns₀' : W₂.toAffine.Nonsingular x₀ y₀) (hns₁' : W₂.toAffine.Nonsingular x₁ y₁)
    (hkP : k • Affine.Point.some x₀ y₀ hns₀ = Affine.Point.some x₁ y₁ hns₁) :
    k • Affine.Point.some x₀ y₀ hns₀' = Affine.Point.some x₁ y₁ hns₁' := by
  let e : W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hEq
  have he₀ : e (Affine.Point.some x₀ y₀ hns₀) = Affine.Point.some x₀ y₀ hns₀' :=
    addEquiv_cast_some hEq hns₀ hns₀'
  have he₁ : e (Affine.Point.some x₁ y₁ hns₁) = Affine.Point.some x₁ y₁ hns₁' :=
    addEquiv_cast_some hEq hns₁ hns₁'
  rw [← he₀, ← he₁, ← map_nsmul, hkP]

private lemma isOfFinAddOrder_of_curve_eq {W₁ W₂ : WeierstrassCurve ℚ} (hEq : W₁ = W₂)
    {x y : ℚ} (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns₂)) :
    IsOfFinAddOrder (Affine.Point.some x y hns₁) := by
  let e : W₂.toAffine.Point ≃+ W₁.toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hEq.symm
  have he : e (Affine.Point.some x y hns₂) = Affine.Point.some x y hns₁ :=
    addEquiv_cast_some hEq.symm hns₂ hns₁
  rw [← he, isOfFinAddOrder_iff_nsmul_eq_zero]
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor
  obtain ⟨k, hk, hkP⟩ := htor
  exact ⟨k, hk, by rw [← map_nsmul, hkP, map_zero]⟩

private lemma firstMethodPoint_not_isOfFinAddOrder_coprime {m n : ℤ}
    (hcop : Nat.Coprime m.natAbs n.natAbs) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    ¬ IsOfFinAddOrder (firstMethodPoint hn hmn) := by
  have : (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic := isElliptic_firstMethodCurve_rat hn hmn
  set W₀ := firstMethodIntCurve m n
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  set v : ℚˣ := Units.mk0 (n : ℚ) hnq
  let C : VariableChange ℚ := VariableChange.mk v 0 0 0
  have hcast : W₀.baseChange ℚ = (firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ := by
    ext <;> simp only [W₀, firstMethodIntCurve_def, WeierstrassCurve.baseChange,
      WeierstrassCurve.map] <;> push_cast <;> rfl
  have hmodel : C • (W₀.baseChange ℚ) = firstMethodCurve (m : ℚ) (n : ℚ) := by
    dsimp only [C]
    rw [hcast]
    exact variableChange_firstMethodIntCurve hnq
  have hns_C : (C • (W₀.baseChange ℚ)).toAffine.Nonsingular
      (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ)) := by
    rw [hmodel]
    exact nonsingular_firstMethodCurve_P_rat hn hmn
  have hφP : WeierstrassCurve.Affine.Point.addEquivVariableChange (W₀.baseChange ℚ) C
      (Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ)) hns_C) =
      Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ))
        (hcast ▸ nonsingular_intCurve_P hn hmn) := by
    rw [WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · simp only [C, v, Units.val_mk0, firstMethodPX_def, intCurvePX]
      field_simp
      ring1
    · simp only [C, v, Units.val_mk0, firstMethodPX_def, firstMethodPY_def, intCurvePY]
      field_simp
      ring1
  have hnot_tor₀ : ¬ IsOfFinAddOrder
      (Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ))
        (hcast ▸ nonsingular_intCurve_P hn hmn)) := by
    intro htor
    have hm_ne0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    rcases le_or_gt 3 m.natAbs with hm3 | hm_lt3
    · obtain ⟨hns₂, h2P⟩ := two_nsmul_intCurve_P hm hn hmn
      have h2P' : (2 : ℕ) • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ))
          (intCurvePY (m : ℚ) (n : ℚ)) (hcast ▸ nonsingular_intCurve_P hn hmn) =
          Affine.Point.some _ _ (hcast ▸ hns₂) :=
        nsmul_some_of_curve_eq hcast.symm 2 _ _ _ _ h2P
      have htor2 : IsOfFinAddOrder
          ((2 : ℕ) • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ))
            (intCurvePY (m : ℚ) (n : ℚ)) (hcast ▸ nonsingular_intCurve_P hn hmn)) := by
        rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor ⊢
        obtain ⟨k, hk, hkP⟩ := htor
        exact ⟨k, hk, by rw [← mul_nsmul, mul_comm, mul_nsmul, hkP, nsmul_zero]⟩
      rw [h2P'] at htor2
      exact not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger W₀ (hcast ▸ hns₂)
        (not_isInteger_four_mul_x₂ hcop hm3) htor2
    · obtain ⟨hns₃, h3P⟩ := three_nsmul_intCurve_P hm hn hmn
      have h3P' : (3 : ℕ) • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ))
          (intCurvePY (m : ℚ) (n : ℚ)) (hcast ▸ nonsingular_intCurve_P hn hmn) =
          Affine.Point.some _ _ (hcast ▸ hns₃) :=
        nsmul_some_of_curve_eq hcast.symm 3 _ _ _ _ h3P
      have htor3 : IsOfFinAddOrder
          ((3 : ℕ) • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ))
            (intCurvePY (m : ℚ) (n : ℚ)) (hcast ▸ nonsingular_intCurve_P hn hmn)) := by
        rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor ⊢
        obtain ⟨k, hk, hkP⟩ := htor
        exact ⟨k, hk, by rw [← mul_nsmul, mul_comm, mul_nsmul, hkP, nsmul_zero]⟩
      rw [h3P'] at htor3
      have hm12 : m.natAbs = 1 ∨ m.natAbs = 2 := by omega
      rcases hm12 with hm1 | hm2
      · have hn1 : n.natAbs ≠ 1 := fun h1 ↦ hmn (hm1.trans h1.symm)
        exact not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger W₀ (hcast ▸ hns₃)
          (not_isInteger_four_mul_x₃_of_abs_eq_one hm1 hn hn1) htor3
      · exact not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger W₀ (hcast ▸ hns₃)
          (not_isInteger_four_mul_x₃_of_abs_eq_two hm2 hcop) htor3
  intro htor
  apply hnot_tor₀
  rw [firstMethodPoint_def] at htor
  have htor' : IsOfFinAddOrder
      (Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ))
        hns_C) :=
    isOfFinAddOrder_of_curve_eq hmodel hns_C (nonsingular_firstMethodCurve_P_rat hn hmn) htor
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor' ⊢
  obtain ⟨k, hk, hkP⟩ := htor'
  exact ⟨k, hk, by rw [← hφP, ← map_nsmul, hkP, map_zero]⟩

private lemma variableChange_firstMethodCurve_scale {K : Type*} [Field K]
    {g m n : K} (hg : g ≠ 0) (hn : n ≠ 0) :
    VariableChange.mk (Units.mk0 (g ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hg))) 0 0 0 •
        firstMethodCurve m n =
      firstMethodCurve (g * m) (g * n) := by
  ext <;> simp only [WeierstrassCurve.variableChange_def, firstMethodCurve_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv] <;>
    field_simp <;> ring1

/-- By the Nagell–Lutz theorem and homogeneous scaling, for all nonzero integers $m, n$ with
$|m| \neq |n|$, the point $P$ on `firstMethodCurve m n` has infinite order and the rational point
group is infinite. -/
theorem firstMethodPoint_not_isOfFinAddOrder {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    ¬ IsOfFinAddOrder (firstMethodPoint hn hmn) ∧
      Infinite (firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Point := by
  have : (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic := isElliptic_firstMethodCurve_rat hn hmn
  set g : ℕ := m.gcd n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm)
  set gz : ℤ := (g : ℤ)
  have hgz_ne : gz ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  have hdvd_m : (m.gcd n : ℤ) ∣ m := Int.gcd_dvd_left m n
  have hdvd_n : (m.gcd n : ℤ) ∣ n := Int.gcd_dvd_right m n
  set m₀ : ℤ := m / gz
  set n₀ : ℤ := n / gz
  have hm_eq : gz * m₀ = m := Int.mul_ediv_cancel' hdvd_m
  have hn_eq : gz * n₀ = n := Int.mul_ediv_cancel' hdvd_n
  have hm₀ : m₀ ≠ 0 := fun h ↦ hm (by rw [← hm_eq, h, mul_zero])
  have hn₀ : n₀ ≠ 0 := fun h ↦ hn (by rw [← hn_eq, h, mul_zero])
  have hmn₀ : m₀.natAbs ≠ n₀.natAbs := by
    intro h0
    apply hmn
    have hm_abs : m.natAbs = g * m₀.natAbs := by
      have h := congrArg Int.natAbs hm_eq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact h.symm
    have hn_abs : n.natAbs = g * n₀.natAbs := by
      have h := congrArg Int.natAbs hn_eq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact h.symm
    rw [hm_abs, hn_abs, h0]
  have hcop₀ : Nat.Coprime m₀.natAbs n₀.natAbs := by
    unfold Nat.Coprime
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [← Nat.gcd_mul_left, mul_one]
    have hm_abs : g * m₀.natAbs = m.natAbs := by
      have h := congrArg Int.natAbs hm_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hn_abs : g * n₀.natAbs = n.natAbs := by
      have h := congrArg Int.natAbs hn_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [hm_abs, hn_abs]
    rfl
  have hgzq : (gz : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hgz_ne
  have hn₀q : (n₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn₀
  have hm_q : (m : ℚ) = (gz : ℚ) * (m₀ : ℚ) := by exact_mod_cast hm_eq.symm
  have hn_q : (n : ℚ) = (gz : ℚ) * (n₀ : ℚ) := by exact_mod_cast hn_eq.symm
  let C : VariableChange ℚ :=
    VariableChange.mk (Units.mk0 ((gz : ℚ) ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hgzq))) 0 0 0
  have hscale : C • firstMethodCurve (m₀ : ℚ) (n₀ : ℚ) = firstMethodCurve (m : ℚ) (n : ℚ) := by
    dsimp only [C]
    rw [hm_q, hn_q]
    exact variableChange_firstMethodCurve_scale hgzq hn₀q
  have hns_C : (C • firstMethodCurve (m₀ : ℚ) (n₀ : ℚ)).toAffine.Nonsingular
      (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ)) := by
    rw [hscale]
    exact nonsingular_firstMethodCurve_P_rat hn hmn
  have hψP : WeierstrassCurve.Affine.Point.addEquivVariableChange
      (firstMethodCurve (m₀ : ℚ) (n₀ : ℚ)) C
      (Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ)) hns_C) =
      firstMethodPoint hn₀ hmn₀ := by
    rw [WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    simp only [firstMethodPoint_def, WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · simp only [C, Units.val_mk0, firstMethodPX_def, hm_q, hn_q]
      field_simp
      ring1
    · simp only [C, Units.val_mk0, firstMethodPX_def, firstMethodPY_def, hm_q, hn_q]
      field_simp
      ring1
  have hnot_tor : ¬ IsOfFinAddOrder (firstMethodPoint hn hmn) := by
    intro htor
    apply firstMethodPoint_not_isOfFinAddOrder_coprime hcop₀ hm₀ hn₀ hmn₀
    rw [firstMethodPoint_def] at htor
    have htor' : IsOfFinAddOrder
        (Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ))
          hns_C) :=
      isOfFinAddOrder_of_curve_eq hscale hns_C (nonsingular_firstMethodCurve_P_rat hn hmn) htor
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor' ⊢
    obtain ⟨k, hk, hkP⟩ := htor'
    exact ⟨k, hk, by rw [← hψP, ← map_nsmul, hkP, map_zero]⟩
  have hinf : Infinite (firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Point := by
    have hinj : Function.Injective (fun k : ℕ ↦ k • firstMethodPoint hn hmn) :=
      injective_nsmul_iff_not_isOfFinAddOrder.mpr hnot_tor
    exact Infinite.of_injective _ hinj
  exact ⟨hnot_tor, hinf⟩

private lemma firstMethodPoint_nsmul_of_intCurve {m n : ℤ} (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) (k : ℕ) {x_int y_int X' Y' : ℚ}
    (hns_int : ((firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ).toAffine.Nonsingular
      x_int y_int)
    (hkP : k • Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ))
      (nonsingular_intCurve_P hn hmn) = Affine.Point.some x_int y_int hns_int)
    (hx_eq : x_int / (n : ℚ) ^ 2 = X') (hy_eq : y_int / (n : ℚ) ^ 3 = Y') :
    ∃ hns : (firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Nonsingular X' Y',
      k • firstMethodPoint hn hmn = Affine.Point.some X' Y' hns := by
  set W := firstMethodCurve (m : ℚ) (n : ℚ)
  set W₀q := (firstMethodIntCurve (m : ℚ) (n : ℚ)).baseChange ℚ
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  set v : ℚˣ := Units.mk0 (n : ℚ) hnq
  let C : VariableChange ℚ := VariableChange.mk v 0 0 0
  have hmodel : C • W₀q = W := variableChange_firstMethodIntCurve hnq
  let e₀ : (C • W₀q).toAffine.Point ≃+ W₀q.toAffine.Point :=
    Affine.Point.addEquivVariableChange W₀q C
  let e₁ : W.toAffine.Point ≃+ (C • W₀q).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hmodel.symm
  let e : W.toAffine.Point ≃+ W₀q.toAffine.Point := e₁.trans e₀
  have heP : e (firstMethodPoint hn hmn) =
      Affine.Point.some (intCurvePX (m : ℚ) (n : ℚ)) (intCurvePY (m : ℚ) (n : ℚ))
        (nonsingular_intCurve_P hn hmn) := by
    rw [firstMethodPoint_def]
    have hns_C : (C • W₀q).toAffine.Nonsingular
        (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ)) :=
      hmodel.symm ▸ nonsingular_firstMethodCurve_P_rat hn hmn
    have h1 : e₁ (Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ))
        (firstMethodPY (m : ℚ) (n : ℚ)) (nonsingular_firstMethodCurve_P_rat hn hmn)) =
        Affine.Point.some _ _ hns_C :=
      addEquiv_cast_some hmodel.symm (nonsingular_firstMethodCurve_P_rat hn hmn) hns_C
    change e₀ (e₁ _) = _
    rw [h1, Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
      Affine.Point.some.injEq]
    constructor
    · simp only [C, v, Units.val_mk0, firstMethodPX_def, intCurvePX]; field_simp; ring1
    · simp only [C, v, Units.val_mk0, firstMethodPX_def, firstMethodPY_def, intCurvePY]
      field_simp; ring1
  cases hQ : e.symm (Affine.Point.some x_int y_int hns_int) with
  | zero =>
    exfalso
    have h_app := e.apply_symm_apply (Affine.Point.some x_int y_int hns_int)
    rw [hQ] at h_app
    change e 0 = _ at h_app
    rw [map_zero] at h_app
    exact absurd h_app (by simp)
  | some X Y hns =>
    have h_app := e.apply_symm_apply (Affine.Point.some x_int y_int hns_int)
    rw [hQ] at h_app
    have hns_C : (C • W₀q).toAffine.Nonsingular X Y := hmodel.symm ▸ hns
    have h1 : e₁ (Affine.Point.some X Y hns) = Affine.Point.some X Y hns_C :=
      addEquiv_cast_some hmodel.symm hns hns_C
    change e₀ (e₁ (Affine.Point.some X Y hns)) = _ at h_app
    rw [h1, Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
      Affine.Point.some.injEq] at h_app
    simp only [C, v, Units.val_mk0, zero_mul, add_zero, mul_zero] at h_app
    have hX : X = X' := by
      rw [← hx_eq]
      exact eq_div_of_mul_eq (pow_ne_zero 2 hnq) (by linarith [h_app.1])
    have hY : Y = Y' := by
      rw [← hy_eq]
      exact eq_div_of_mul_eq (pow_ne_zero 3 hnq) (by linarith [h_app.2])
    subst hX hY
    refine ⟨hns, ?_⟩
    apply e.injective
    rw [map_nsmul, heP, hkP, ← hQ, e.apply_symm_apply]

/-- Explicit coordinates of $2P$ on `firstMethodCurve m n` over $\mathbb{Q}$ whenever
$m \neq 0$, $n \neq 0$, and $|m| \neq |n|$. -/
theorem firstMethodPoint_two_nsmul {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    let mq : ℚ := (m : ℚ)
    let nq : ℚ := (n : ℚ)
    let X₂ : ℚ := (mq ^ 8 + 4 * mq ^ 4 * nq ^ 4 + nq ^ 8) / (mq ^ 2 * nq ^ 2)
    let Y₂ : ℚ := (mq ^ 4 - nq ^ 4) * (mq ^ 4 + nq ^ 4) * (3 * mq ^ 4 + nq ^ 4) /
      (mq ^ 3 * nq ^ 3)
    ∃ hns₂ : (firstMethodCurve mq nq).toAffine.Nonsingular X₂ Y₂,
      (2 : ℕ) • firstMethodPoint hn hmn = Affine.Point.some X₂ Y₂ hns₂ := by
  dsimp only
  obtain ⟨hns_int, h2P⟩ := two_nsmul_intCurve_P hm hn hmn
  exact firstMethodPoint_nsmul_of_intCurve hn hmn 2 hns_int h2P
    (by rw [div_div]) (by rw [div_div])

/-- Explicit coordinates of $3P$ on `firstMethodCurve m n` over $\mathbb{Q}$ whenever
$m \neq 0$, $n \neq 0$, and $|m| \neq |n|$. -/
theorem firstMethodPoint_three_nsmul {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    let mq : ℚ := (m : ℚ)
    let nq : ℚ := (n : ℚ)
    let X₃ : ℚ := 2 * mq ^ 2 * (2 * mq ^ 12 + 37 * mq ^ 8 * nq ^ 4 + 24 * mq ^ 4 * nq ^ 8 -
      15 * nq ^ 12) / (nq ^ 2 * (3 * mq ^ 4 + nq ^ 4) ^ 2)
    let Y₃ : ℚ := -32 * mq * (mq ^ 4 - nq ^ 4) ^ 2 * (mq ^ 4 + nq ^ 4) *
      (nq ^ 8 - 8 * mq ^ 4 * nq ^ 4 - mq ^ 8) / (nq ^ 3 * (3 * mq ^ 4 + nq ^ 4) ^ 3)
    ∃ hns₃ : (firstMethodCurve mq nq).toAffine.Nonsingular X₃ Y₃,
      (3 : ℕ) • firstMethodPoint hn hmn = Affine.Point.some X₃ Y₃ hns₃ := by
  dsimp only
  obtain ⟨hns_int, h3P⟩ := three_nsmul_intCurve_P hm hn hmn
  exact firstMethodPoint_nsmul_of_intCurve hn hmn 3 hns_int h3P
    (by rw [div_div, mul_comm ((3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2)])
    (by rw [div_div, mul_comm ((3 * (m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 3)])

end Papers.arxiv_2208_10088
