module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Goseling, Milan Lopuhaä-Zwakenberg,
   "Robust Optimization for Local Differential Privacy", arXiv:2205.05015 (v1),
   https://arxiv.org/abs/2205.05015. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelIntrinsic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic

/-!
# Inverse-Weighted $\ell_2$ Norm and Its Fenchel Conjugate

Convexity and closed-form Fenchel conjugate of the inverse-weighted $\ell_2$ functional
`x ↦ √(∑ i, κ i ^ 2 / x i)` for `arXiv:2205.05015` (Appendix C, Lemma 8, `lem:apphstar`),
stated on canonical `TauCeti` and `Mathlib` carriers under standard Lean axioms:

- `invWeightedSqrt`, `invWeightedSqrtExt`, `invWeightedSqrtPosExt`: real and extended-real
  definitions on the effective domain and strictly positive orthant.
- `convexOn_invWeightedSqrt`, `convex_epigraph_invWeightedSqrtExt`: convexity via three-term AM-GM
  and Cauchy-Schwarz.
- `fenchelConjugate_invWeightedSqrtExt`, `fenchelConjugate_invWeightedSqrtPosExt_eq`,
  `biSup_invWeightedSqrt_eq_fenchelConjugate`: closed-form conjugate (Lemma 8, `lem:apphstar`) via
  Cauchy-Schwarz and three-term AM-GM.
-/

public section

namespace Papers.arxiv_2205_05015

open scoped BigOperators

/-! ### Inverse-weighted $\ell_2$ norm and its Fenchel conjugate -/

section InvWeightedSqrt

/-- Inverse-weighted $\ell_2$ functional `x ↦ √(∑ i, κ i ^ 2 / x i)`. -/
noncomputable def invWeightedSqrt {ι : Type*} [Fintype ι] (κ x : ι → ℝ) : ℝ :=
  √(∑ i : ι, κ i ^ 2 / x i)

/-- Definitional formula for `invWeightedSqrt`. -/
theorem invWeightedSqrt_def {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    invWeightedSqrt κ = fun x ↦ √(∑ i : ι, κ i ^ 2 / x i) :=
  (rfl)

/-- Pointwise evaluation formula for `invWeightedSqrt`. -/
theorem invWeightedSqrt_apply {ι : Type*} [Fintype ι] (κ x : ι → ℝ) :
    invWeightedSqrt κ x = √(∑ i : ι, κ i ^ 2 / x i) :=
  (rfl)

/-- Nonnegativity of `invWeightedSqrt`. -/
theorem invWeightedSqrt_nonneg {ι : Type*} [Fintype ι] (κ x : ι → ℝ) :
    0 ≤ invWeightedSqrt κ x :=
  Real.sqrt_nonneg _

/-- Extended-real version of `invWeightedSqrt` on `{x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)}`.
-/
noncomputable def invWeightedSqrtExt {ι : Type*} [Fintype ι] (κ x : ι → ℝ) : EReal := by
  classical
  exact if (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0) then
      (invWeightedSqrt κ x : EReal)
    else ⊤

/-- Definitional formula for `invWeightedSqrtExt`. -/
theorem invWeightedSqrtExt_def {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    invWeightedSqrtExt κ = by
      classical
      exact fun x ↦ if (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0) then
          (invWeightedSqrt κ x : EReal)
        else ⊤ :=
  (rfl)

/-- Pointwise evaluation formula for `invWeightedSqrtExt`. -/
theorem invWeightedSqrtExt_apply {ι : Type*} [Fintype ι] (κ x : ι → ℝ) :
    invWeightedSqrtExt κ x = by
      classical
      exact if (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0) then
          (invWeightedSqrt κ x : EReal)
        else ⊤ :=
  (rfl)

/-- On its effective domain, `invWeightedSqrtExt` evaluates to `(invWeightedSqrt κ x : EReal)`. -/
@[grind =]
theorem invWeightedSqrtExt_of_mem {ι : Type*} [Fintype ι] {κ x : ι → ℝ}
    (hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)) :
    invWeightedSqrtExt κ x = (invWeightedSqrt κ x : EReal) := by
  classical rw [invWeightedSqrtExt_apply]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

/-- Outside its effective domain, `invWeightedSqrtExt` equals `⊤`. -/
@[simp, grind =]
theorem invWeightedSqrtExt_of_notMem {ι : Type*} [Fintype ι] {κ x : ι → ℝ}
    (hx : ¬((∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0))) :
    invWeightedSqrtExt κ x = ⊤ := by
  classical rw [invWeightedSqrtExt_apply]; exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hx

/-- `invWeightedSqrtExt` never takes the value `⊥`. -/
@[simp, grind .]
theorem invWeightedSqrtExt_ne_bot {ι : Type*} [Fintype ι] (κ x : ι → ℝ) :
    invWeightedSqrtExt κ x ≠ ⊥ := by
  by_cases hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)
  · rw [invWeightedSqrtExt_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [invWeightedSqrtExt_of_notMem hx]; simp

/-- Effective domain characterization for `invWeightedSqrtExt`. -/
@[simp]
theorem setOf_invWeightedSqrtExt_ne_top {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    {x : ι → ℝ | invWeightedSqrtExt κ x ≠ ⊤} =
      {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  by_cases hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)
  · rw [invWeightedSqrtExt_of_mem hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [invWeightedSqrtExt_of_notMem hx]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

/-- Strictly positive restriction of `invWeightedSqrt` extended by `⊤` off `{x | ∀ i, 0 < x i}`. -/
noncomputable def invWeightedSqrtPosExt {ι : Type*} [Fintype ι] (κ x : ι → ℝ) : EReal := by
  classical
  exact if ∀ i, 0 < x i then (invWeightedSqrt κ x : EReal) else ⊤

/-- Definitional formula for `invWeightedSqrtPosExt`. -/
theorem invWeightedSqrtPosExt_def {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    invWeightedSqrtPosExt κ = by
      classical
      exact fun x ↦ if ∀ i, 0 < x i then (invWeightedSqrt κ x : EReal) else ⊤ :=
  (rfl)

/-- Pointwise evaluation formula for `invWeightedSqrtPosExt`. -/
theorem invWeightedSqrtPosExt_apply {ι : Type*} [Fintype ι] (κ x : ι → ℝ) :
    invWeightedSqrtPosExt κ x = by
      classical
      exact if ∀ i, 0 < x i then (invWeightedSqrt κ x : EReal) else ⊤ :=
  (rfl)

/-- On `{x | ∀ i, 0 < x i}`, `invWeightedSqrtPosExt` equals `(invWeightedSqrt κ x : EReal)`. -/
@[simp, grind =]
theorem invWeightedSqrtPosExt_of_pos {ι : Type*} [Fintype ι] {κ x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    invWeightedSqrtPosExt κ x = (invWeightedSqrt κ x : EReal) := by
  classical rw [invWeightedSqrtPosExt_apply]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

/-- Outside `{x | ∀ i, 0 < x i}`, `invWeightedSqrtPosExt` equals `⊤`. -/
@[simp, grind =]
theorem invWeightedSqrtPosExt_of_not_pos {ι : Type*} [Fintype ι] {κ x : ι → ℝ}
    (hx : ¬∀ i, 0 < x i) :
    invWeightedSqrtPosExt κ x = ⊤ := by
  classical rw [invWeightedSqrtPosExt_apply]; exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hx

/-- `invWeightedSqrtPosExt` never takes the value `⊥`. -/
@[simp, grind .]
theorem invWeightedSqrtPosExt_ne_bot {ι : Type*} [Fintype ι] (κ x : ι → ℝ) :
    invWeightedSqrtPosExt κ x ≠ ⊥ := by
  by_cases hx : ∀ i, 0 < x i
  · rw [invWeightedSqrtPosExt_of_pos hx]; exact EReal.coe_ne_bot _
  · rw [invWeightedSqrtPosExt_of_not_pos hx]; simp

/-- Effective domain characterization for `invWeightedSqrtPosExt`. -/
@[simp]
theorem setOf_invWeightedSqrtPosExt_ne_top {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    {x : ι → ℝ | invWeightedSqrtPosExt κ x ≠ ⊤} = {x : ι → ℝ | ∀ i, 0 < x i} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  by_cases hx : ∀ i, 0 < x i
  · rw [invWeightedSqrtPosExt_of_pos hx]; exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [invWeightedSqrtPosExt_of_not_pos hx]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

private lemma cube_le_cube_imp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 3) :
    x ≤ y := by
  by_contra! hgt
  have h1 : 0 < x - y := sub_pos.2 hgt
  have h2 : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have h3 : 0 < (x - y) * (x ^ 2 + x * y + y ^ 2) := mul_pos h1 h2
  linarith

private lemma cube_eq_cube_imp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 3 = y ^ 3) :
    x = y :=
  le_antisymm (cube_le_cube_imp hx hy h.le) (cube_le_cube_imp hy hx h.symm.le)

private lemma three_mul_mul_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3 * (a * b ^ 2) ≤ a ^ 3 + 2 * b ^ 3 := by
  have h : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private lemma rpow_one_third_cube {r : ℝ} (hr : 0 ≤ r) :
    (r ^ ((1 : ℝ) / 3)) ^ 3 = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

private lemma inv_sqrt_convex_scalar_aux {α β a b s t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 < s) (ht : 0 < t)
    (hs_eq : s = a * α + b * β) (ht_eq : t = a / √α + b / √β) :
    1 / √s ≤ t := by
  let c : ℝ := (s * t ^ 2) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hs (sq_pos_of_pos ht)) _
  have hc3 : c ^ 3 = s * t ^ 2 := rpow_one_third_cube (mul_pos hs (sq_pos_of_pos ht)).le
  have hterm : ∀ {w z : ℝ}, 0 ≤ w → 0 < z →
      3 * (w / c) ≤ (w * z) / s + 2 * ((w / √z) / t) := fun {w z} hw hz ↦ by
    let A : ℝ := ((w * z) / s) ^ ((1 : ℝ) / 3)
    let B : ℝ := ((w / √z) / t) ^ ((1 : ℝ) / 3)
    have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg (mul_nonneg hw hz.le) hs.le) _
    have hB : 0 ≤ B := Real.rpow_nonneg (div_nonneg (div_nonneg hw (Real.sqrt_nonneg z)) ht.le) _
    have hA3 : A ^ 3 = (w * z) / s := rpow_one_third_cube (div_nonneg (mul_nonneg hw hz.le) hs.le)
    have hB3 : B ^ 3 = (w / √z) / t :=
      rpow_one_third_cube (div_nonneg (div_nonneg hw (Real.sqrt_nonneg z)) ht.le)
    have hAB_cube : (A * B ^ 2) ^ 3 = (w / c) ^ 3 := by
      have hsq : (√z) ^ 2 = z := Real.sq_sqrt hz.le
      calc
        (A * B ^ 2) ^ 3 = A ^ 3 * (B ^ 3) ^ 2 := by ring
        _ = ((w * z) / s) * ((w / √z) / t) ^ 2 := by rw [hA3, hB3]
        _ = w ^ 3 * (z / (√z) ^ 2) / (s * t ^ 2) := by ring
        _ = w ^ 3 / (s * t ^ 2) := by rw [hsq, div_self hz.ne', mul_one]
        _ = (w / c) ^ 3 := by rw [← hc3, div_pow]
    have hAB_eq : A * B ^ 2 = w / c :=
      cube_eq_cube_imp (mul_nonneg hA (sq_nonneg B)) (div_nonneg hw hc_pos.le) hAB_cube
    have hamgm := three_mul_mul_sq_le hA hB
    rwa [hAB_eq, hA3, hB3] at hamgm
  have hsum : 3 / c ≤ 3 := by
    calc
      3 / c = 3 * (a / c) + 3 * (b / c) := by rw [← mul_add, ← add_div, hab]; ring
      _ ≤ ((a * α) / s + 2 * ((a / √α) / t)) + ((b * β) / s + 2 * ((b / √β) / t)) :=
        add_le_add (hterm ha hα) (hterm hb hβ)
      _ = (a * α + b * β) / s + 2 * ((a / √α + b / √β) / t) := by ring
      _ = 1 + 2 * 1 := by rw [← hs_eq, div_self hs.ne', ← ht_eq, div_self ht.ne']
      _ = 3 := by norm_num
  have hc_ge1 : 1 ≤ c := by rw [div_le_iff₀ hc_pos] at hsum; linarith
  have hst2 : 1 ≤ s * t ^ 2 := by rw [← hc3]; exact one_le_pow₀ hc_ge1
  have hsq : (1 / √s) ^ 2 ≤ t ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hs.le, div_le_iff₀ hs]
    simpa [mul_comm] using hst2
  by_contra! hgt
  have h0 : 0 ≤ 1 / √s := div_nonneg zero_le_one (Real.sqrt_nonneg s)
  have hlt : t ^ 2 < (1 / √s) ^ 2 := by nlinarith [ht.le]
  linarith

private lemma inv_sqrt_convex_scalar {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / √(a * α + b * β) ≤ a / √α + b / √β := by
  have hs : 0 < a * α + b * β := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hβ
    · linarith [mul_pos ha_pos hα, mul_nonneg hb hβ.le]
  have ht : 0 < a / √α + b / √β := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using div_pos one_pos (Real.sqrt_pos.2 hβ)
    · linarith [div_pos ha_pos (Real.sqrt_pos.2 hα), div_nonneg hb (Real.sqrt_nonneg β)]
  exact inv_sqrt_convex_scalar_aux hα hβ ha hb hab hs ht rfl rfl

/-- Convexity of `invWeightedSqrt κ` on `{x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)}`. -/
theorem convexOn_invWeightedSqrt {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    ConvexOn ℝ {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)}
      (invWeightedSqrt κ) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ⟨fun i ↦ ?_, fun i hzero ↦ ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
    have ha_x : a * x i = 0 := by nlinarith [mul_nonneg ha (hx.1 i), mul_nonneg hb (hy.1 i)]
    have hb_y : b * y i = 0 := by nlinarith [mul_nonneg ha (hx.1 i), mul_nonneg hb (hy.1 i)]
    rcases mul_eq_zero.1 ha_x with rfl | hxi
    · have hb1 : b = 1 := by linarith
      rw [hb1, one_mul] at hb_y; exact hy.2 i hb_y
    · exact hx.2 i hxi
  · intro x hx y hy a b ha hb hab
    let p : ι → ℝ := fun i ↦ a * (|κ i| / √(x i))
    let q : ι → ℝ := fun i ↦ b * (|κ i| / √(y i))
    let r : ι → ℝ := fun i ↦ |κ i| / √(a * x i + b * y i)
    have hr_le : ∀ i, r i ≤ p i + q i := fun i ↦ by
      by_cases hκ : κ i = 0
      · simp [r, p, q, hκ]
      · have hx_pos : 0 < x i := (hx.1 i).lt_of_ne' fun h0 ↦ hκ (hx.2 i h0)
        have hy_pos : 0 < y i := (hy.1 i).lt_of_ne' fun h0 ↦ hκ (hy.2 i h0)
        have hmul := mul_le_mul_of_nonneg_left
          (inv_sqrt_convex_scalar hx_pos hy_pos ha hb hab) (abs_nonneg (κ i))
        dsimp only [r, p, q]; rw [mul_one_div] at hmul
        linarith [show |κ i| * (a / √(x i) + b / √(y i)) =
          a * (|κ i| / √(x i)) + b * (|κ i| / √(y i)) by ring]
    have hr_sq : ∀ i, r i ^ 2 = κ i ^ 2 / (a * x i + b * y i) := fun i ↦ by
      by_cases hκ : κ i = 0
      · simp [r, hκ]
      · have hx_pos : 0 < x i := (hx.1 i).lt_of_ne' fun h0 ↦ hκ (hx.2 i h0)
        have hy_pos : 0 < y i := (hy.1 i).lt_of_ne' fun h0 ↦ hκ (hy.2 i h0)
        have hcomb_pos : 0 < a * x i + b * y i := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            simpa [hb1] using hy_pos
          · linarith [mul_pos ha_pos hx_pos, mul_nonneg hb hy_pos.le]
        dsimp only [r]; rw [div_pow, sq_abs, Real.sq_sqrt hcomb_pos.le]
    have hp_sq : ∀ i, p i ^ 2 = a ^ 2 * (κ i ^ 2 / x i) := fun i ↦ by
      by_cases hκ : κ i = 0
      · simp [p, hκ]
      · have hx_pos : 0 < x i := (hx.1 i).lt_of_ne' fun h0 ↦ hκ (hx.2 i h0)
        dsimp only [p]; rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hx_pos.le, mul_div_assoc']
    have hq_sq : ∀ i, q i ^ 2 = b ^ 2 * (κ i ^ 2 / y i) := fun i ↦ by
      by_cases hκ : κ i = 0
      · simp [q, hκ]
      · have hy_pos : 0 < y i := (hy.1 i).lt_of_ne' fun h0 ↦ hκ (hy.2 i h0)
        dsimp only [q]; rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hy_pos.le, mul_div_assoc']
    have hcs : ∑ i : ι, p i * q i ≤ √(∑ i : ι, p i ^ 2) * √(∑ i : ι, q i ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) p q
      have h0 : 0 ≤ ∑ i : ι, p i * q i :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg ha (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
            (mul_nonneg hb (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
      rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hr_sum : ∑ i : ι, r i ^ 2 ≤ (√(∑ i : ι, p i ^ 2) + √(∑ i : ι, q i ^ 2)) ^ 2 := by
      have h1 : ∑ i : ι, r i ^ 2 ≤ ∑ i : ι, (p i + q i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hr0 : 0 ≤ r i := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
          nlinarith [hr_le i]
      have h2 : ∑ i : ι, (p i + q i) ^ 2 =
          ∑ i : ι, p i ^ 2 + 2 * ∑ i : ι, p i * q i + ∑ i : ι, q i ^ 2 := by
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have h3 : (√(∑ i : ι, p i ^ 2) + √(∑ i : ι, q i ^ 2)) ^ 2 =
          ∑ i : ι, p i ^ 2 + 2 * (√(∑ i : ι, p i ^ 2) * √(∑ i : ι, q i ^ 2)) +
            ∑ i : ι, q i ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        ring
      linarith
    have hsqrt_le : √(∑ i : ι, r i ^ 2) ≤ √(∑ i : ι, p i ^ 2) + √(∑ i : ι, q i ^ 2) := by
      have hrhs : 0 ≤ √(∑ i : ι, p i ^ 2) + √(∑ i : ι, q i ^ 2) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hrhs]
      exact Real.sqrt_le_sqrt hr_sum
    have hp_norm : √(∑ i : ι, p i ^ 2) = a * invWeightedSqrt κ x := by
      simp_rw [hp_sq, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
      rw [invWeightedSqrt_apply]
    have hq_norm : √(∑ i : ι, q i ^ 2) = b * invWeightedSqrt κ y := by
      simp_rw [hq_sq, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
      rw [invWeightedSqrt_apply]
    simpa [invWeightedSqrt_apply, hr_sq, hp_norm, hq_norm, smul_eq_mul] using hsqrt_le

/-- Convexity of the real epigraph of `invWeightedSqrtExt κ`. -/
theorem convex_epigraph_invWeightedSqrtExt {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | invWeightedSqrtExt κ p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp_mem : (∀ i, 0 ≤ p.1 i) ∧ (∀ i, p.1 i = 0 → κ i = 0) := by
    by_contra hnot; rw [invWeightedSqrtExt_of_notMem hnot, top_le_iff] at hp
    exact EReal.coe_ne_top _ hp
  have hq_mem : (∀ i, 0 ≤ q.1 i) ∧ (∀ i, q.1 i = 0 → κ i = 0) := by
    by_contra hnot; rw [invWeightedSqrtExt_of_notMem hnot, top_le_iff] at hq
    exact EReal.coe_ne_top _ hq
  rw [invWeightedSqrtExt_of_mem hp_mem, EReal.coe_le_coe_iff] at hp
  rw [invWeightedSqrtExt_of_mem hq_mem, EReal.coe_le_coe_iff] at hq
  have hconv := convexOn_invWeightedSqrt κ
  have hcomb_mem : (∀ i, 0 ≤ (a • p + b • q).1 i) ∧
      (∀ i, (a • p + b • q).1 i = 0 → κ i = 0) := by
    simpa [Prod.smul_fst, Prod.fst_add] using hconv.1 hp_mem hq_mem ha hb hab
  rw [invWeightedSqrtExt_of_mem hcomb_mem, EReal.coe_le_coe_iff]
  have hineq := hconv.2 hp_mem hq_mem ha hb hab
  calc
    invWeightedSqrt κ (a • p + b • q).1 = invWeightedSqrt κ (a • p.1 + b • q.1) := rfl
    _ ≤ a * invWeightedSqrt κ p.1 + b * invWeightedSqrt κ q.1 := by simpa [smul_eq_mul] using hineq
    _ ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- The Fenchel conjugate of `invWeightedSqrtExt κ` agrees with the Fenchel conjugate of its
strictly positive restriction `invWeightedSqrtPosExt κ`. -/
theorem fenchelConjugate_invWeightedSqrtExt_eq_pos {ι : Type*} [Fintype ι] (κ v : ι → ℝ) :
    TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtExt κ) v =
      TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtPosExt κ) v := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.fenchelConjugate_le_iff]
    intro x
    by_cases hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)
    · rw [invWeightedSqrtExt_of_mem hx, ← EReal.coe_sub]
      by_cases htop :
          TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtPosExt κ) v = ⊤
      · rw [htop]; exact le_top
      have hbot :
          TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtPosExt κ) v ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot _
          (by rw [invWeightedSqrtPosExt_of_pos (fun _ ↦ zero_lt_one)]; exact EReal.coe_ne_top _) v
      set M := (TauCeti.fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) v).toReal
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      have happrox : ∀ ε : ℝ, 0 < ε →
          TauCeti.piDotPairing ι x v - invWeightedSqrt κ x ≤ M - ε * ∑ i : ι, v i := fun ε hε ↦ by
        let xε : ι → ℝ := fun i ↦ x i + ε
        have hxε : ∀ i, 0 < xε i := fun i ↦ by linarith [hx.1 i]
        have hle_pos := TauCeti.sub_le_fenchelConjugate (TauCeti.piDotPairing ι)
          (invWeightedSqrtPosExt κ) xε v
        rw [invWeightedSqrtPosExt_of_pos hxε, ← EReal.coe_sub, ← EReal.coe_toReal htop hbot,
          EReal.coe_le_coe_iff] at hle_pos
        have hsqrt_le : invWeightedSqrt κ xε ≤ invWeightedSqrt κ x := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          rcases (hx.1 i).eq_or_lt with h0 | hpos
          · simp [hx.2 i h0.symm]
          · exact div_le_div_of_nonneg_left (sq_nonneg _) hpos (by linarith)
        have hpair : TauCeti.piDotPairing ι xε v =
            TauCeti.piDotPairing ι x v + ε * ∑ i : ι, v i := by
          simp [xε, TauCeti.piDotPairing_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        linarith
      by_contra! hgt
      set S : ℝ := |∑ i : ι, v i| + 1
      set ε : ℝ := (TauCeti.piDotPairing ι x v - invWeightedSqrt κ x - M) / (2 * S)
      have hS : 0 < S := by positivity
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have h1 := happrox ε hε
      have h2 : -ε * ∑ i : ι, v i ≤ ε * S := by
        have habs : -(∑ i : ι, v i) ≤ S := by linarith [neg_le_abs (∑ i : ι, v i)]
        have := mul_le_mul_of_nonneg_left habs hε.le; linarith
      have h3 : ε * S = (TauCeti.piDotPairing ι x v - invWeightedSqrt κ x - M) / 2 := by
        dsimp [ε]; field_simp [hS.ne']
      linarith
    · simp [hx]
  · refine TauCeti.fenchelConjugate_antitone _ (fun x ↦ ?_) v
    by_cases hx : ∀ i, 0 < x i
    · rw [invWeightedSqrtPosExt_of_pos hx,
        invWeightedSqrtExt_of_mem ⟨fun i ↦ (hx i).le, fun i hi ↦ False.elim ((hx i).ne' hi)⟩]
    · simp [hx]

/-- Elementary exponent identity `2^(-2/3) + 2^(1/3) = 3 * 2^(-2/3)`. -/
theorem two_rpow_neg_two_thirds_add_two_rpow_one_third :
    (2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3) = 3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    calc
      (2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) + (-(2 : ℝ) / 3)) := by norm_num
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_add two_pos _ _
      _ = 2 * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by rw [Real.rpow_one]
  linarith

private lemma amgm_cs_rpow_bound {lam A B : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCS : lam ^ 2 ≤ A * B ^ 2) :
    ((2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3) ≤ A + B := by
  let a : ℝ := A ^ ((1 : ℝ) / 3)
  let b : ℝ := (B / 2) ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hA _
  have hb : 0 ≤ b := Real.rpow_nonneg (div_nonneg hB (by norm_num)) _
  have ha3 : a ^ 3 = A := rpow_one_third_cube hA
  have hb3 : b ^ 3 = B / 2 := rpow_one_third_cube (div_nonneg hB (by norm_num))
  have hamgm : 3 * (a * b ^ 2) ≤ A + B := by
    have h3 := three_mul_mul_sq_le ha hb
    linarith
  have hlower_prod : (lam ^ 2 / 4) ^ ((1 : ℝ) / 3) ≤ a * b ^ 2 := by
    have hpow_le : ((lam ^ 2 / 4) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (a * b ^ 2) ^ 3 := by
      rw [rpow_one_third_cube (div_nonneg (sq_nonneg lam) (by norm_num))]
      have hrhs : (a * b ^ 2) ^ 3 = A * B ^ 2 / 4 := by
        calc
          (a * b ^ 2) ^ 3 = a ^ 3 * (b ^ 3) ^ 2 := by ring
          _ = A * (B / 2) ^ 2 := by rw [ha3, hb3]
          _ = A * B ^ 2 / 4 := by ring
      rw [hrhs]
      linarith
    exact cube_le_cube_imp (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) _)
      (mul_nonneg ha (sq_nonneg b)) hpow_le
  have hconst : 3 * (lam ^ 2 / 4) ^ ((1 : ℝ) / 3) =
      ((2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3) := by
    have h4 : lam ^ 2 / 4 = (2 : ℝ) ^ (-2 : ℝ) * lam ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        Real.rpow_natCast]
      ring
    rw [h4, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (sq_nonneg lam),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast lam, ← Real.rpow_mul hlam,
      two_rpow_neg_two_thirds_add_two_rpow_one_third]
    norm_num
    ring
  linarith

private lemma fenchelConjugate_invWeightedSqrtPosExt {ι : Type*} [Fintype ι]
    {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i) (v : ι → ℝ) :
    TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtPosExt κ) v =
      if ∀ i, v i ≤ 0 then
        ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) *
          (∑ i : ι, κ i * √(-v i)) ^ ((2 : ℝ) / 3) : ℝ) : EReal)
      else ⊤ := by
  classical
  by_cases hv : ∀ i, v i ≤ 0
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hv hnot]
    set lam : ℝ := ∑ i : ι, κ i * √(-v i)
    set C₀ : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3)
    have hlam : 0 ≤ lam := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hκ i) (Real.sqrt_nonneg _)
    have hupper : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) v ≤ ((-C₀ * lam ^ ((2 : ℝ) / 3) : ℝ) : EReal) := by
      rw [TauCeti.fenchelConjugate_le_iff]
      intro x
      by_cases hx : ∀ i, 0 < x i
      · rw [invWeightedSqrtPosExt_of_pos hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        set A : ℝ := ∑ i : ι, (-v i) * x i
        set B : ℝ := invWeightedSqrt κ x
        have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (neg_nonneg.2 (hv i)) (hx i).le
        have hCS : lam ^ 2 ≤ A * B ^ 2 := by
          have hlam_rw : lam = ∑ i : ι, (κ i / √(x i)) * (√(-v i) * √(x i)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hx_sqrt : √(x i) ≠ 0 := (Real.sqrt_pos.2 (hx i)).ne'
              field_simp [hx_sqrt]
          rw [hlam_rw]
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
            (fun i ↦ κ i / √(x i)) (fun i ↦ √(-v i) * √(x i))
          have h1 : ∑ i : ι, (κ i / √(x i)) ^ 2 = B ^ 2 := by
            dsimp [B]
            rw [invWeightedSqrt_apply, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
              div_nonneg (sq_nonneg _) (hx i).le)]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, Real.sq_sqrt (hx i).le]
          have h2 : ∑ i : ι, (√(-v i) * √(x i)) ^ 2 = A :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_pow, Real.sq_sqrt (neg_nonneg.2 (hv i)), Real.sq_sqrt (hx i).le]
          rw [h1, h2] at hsq
          linarith
        have hpair_neg : TauCeti.piDotPairing ι x v = -A := by
          simp [A, TauCeti.piDotPairing_apply, Finset.sum_neg_distrib, mul_comm]
        have h1 := amgm_cs_rpow_bound hlam hA (invWeightedSqrt_nonneg κ x) hCS
        rw [show B = invWeightedSqrt κ x from rfl,
          show C₀ = (2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3) from rfl]
        linarith
      · simp [hx]
    have htop : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) v ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper
    have hbot : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) v ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot _
        (by rw [invWeightedSqrtPosExt_of_pos (fun _ ↦ zero_lt_one)]; exact EReal.coe_ne_top _) v
    refine le_antisymm hupper ?_
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    set M := (TauCeti.fenchelConjugate (TauCeti.piDotPairing ι)
      (invWeightedSqrtPosExt κ) v).toReal
    have hδ : ∀ δ : ℝ, 0 < δ → -C₀ * lam ^ ((2 : ℝ) / 3) - δ ≤ M := fun δ hδ ↦ by
      set ε : ℝ := min (δ / 2) ((δ / 2) ^ 2)
      have hε : 0 < ε := lt_min (by linarith) (sq_pos_of_pos (by linarith))
      have hε_sum : ε + √ε ≤ δ := by
        have h1 : ε ≤ δ / 2 := min_le_left _ _
        have h2 : √ε ≤ δ / 2 :=
          (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by linarith))
        linarith
      set N : ℝ := (Fintype.card ι : ℝ) + 1
      have hN : 0 < N := by positivity
      have hcard : (Fintype.card ι : ℝ) * (ε / N) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hN]; nlinarith
      set c : ℝ := if lam = 0 then 1 else (2 : ℝ) ^ (-(2 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3)
      have hc : 0 < c := by
        by_cases h0 : lam = 0
        · simp [c, h0]
        · have hlam_pos : 0 < lam := hlam.lt_of_ne' h0
          dsimp [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
          exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hlam_pos _)
      let x : ι → ℝ := fun i ↦
        if v i = 0 then (κ i ^ 2 * N) / ε + 1 else c * κ i / √(-v i) + ε / (N * (-v i))
      have hx : ∀ i, 0 < x i := fun i ↦ by
        by_cases hvi : v i = 0
        · simp only [x, hvi, ↓reduceIte]; positivity
        · have hvi_neg : 0 < -v i := neg_pos.2 ((hv i).lt_of_ne hvi)
          have h1 : 0 ≤ c * κ i / √(-v i) :=
            div_nonneg (mul_nonneg hc.le (hκ i)) (Real.sqrt_nonneg _)
          have h2 : 0 < ε / (N * (-v i)) := by positivity
          dsimp [x]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvi)]; linarith
      have hpair : -c * lam - ε ≤ TauCeti.piDotPairing ι x v := by
        have hterm : ∀ i, -c * (κ i * √(-v i)) - ε / N ≤ x i * v i := fun i ↦ by
          by_cases hvi : v i = 0
          · simp only [hvi, Real.sqrt_zero, mul_zero, neg_zero, zero_sub]
            exact neg_nonpos.2 (by positivity)
          · have hvi_neg : 0 < -v i := neg_pos.2 ((hv i).lt_of_ne hvi)
            have hsq : √(-v i) * √(-v i) = -v i := Real.mul_self_sqrt hvi_neg.le
            have hxvi : x i * v i = -c * (κ i * √(-v i)) - ε / N := by
              dsimp [x]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvi)]
              have hsqrt_ne : √(-v i) ≠ 0 := (Real.sqrt_pos.2 hvi_neg).ne'
              field_simp [hN.ne', hvi_neg.ne', hsqrt_ne]
              have hsq' : c * κ i * v i * N = -c * κ i * (√(-v i) * √(-v i)) * N := by
                rw [hsq]; ring
              linarith
            linarith
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hterm i
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← TauCeti.piDotPairing_apply] at hsum
        rw [show (TauCeti.piDotPairing ι κ fun i ↦ √(-v i)) = lam by
          simp [TauCeti.piDotPairing_apply, lam]] at hsum
        linarith
      have hsum_inv : ∑ i : ι, κ i ^ 2 / x i ≤ lam / c + ε := by
        have hterm : ∀ i, κ i ^ 2 / x i ≤ κ i * √(-v i) / c + ε / N := fun i ↦ by
          by_cases hvi : v i = 0
          · have h1 : κ i ^ 2 / x i ≤ ε / N := by
              dsimp [x]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvi h)]
              by_cases hκi : κ i = 0
              · simp only [hκi, zero_pow (by decide : 2 ≠ 0), zero_div]; positivity
              · have hpos1 : 0 < κ i ^ 2 * N / ε := by positivity
                calc
                  κ i ^ 2 / (κ i ^ 2 * N / ε + 1) ≤ κ i ^ 2 / (κ i ^ 2 * N / ε) :=
                    div_le_div_of_nonneg_left (sq_nonneg _) hpos1 (lt_add_one _).le
                  _ = ε / N := by field_simp [hκi, hN.ne', hε.ne']
            linarith [div_nonneg (mul_nonneg (hκ i) (Real.sqrt_nonneg (-v i))) hc.le]
          · have hvi_neg : 0 < -v i := neg_pos.2 ((hv i).lt_of_ne hvi)
            have h1 : κ i ^ 2 / x i ≤ κ i * √(-v i) / c := by
              by_cases hκi : κ i = 0
              · simp [hκi]
              · have hden_pos : 0 < c * κ i / √(-v i) :=
                  div_pos (mul_pos hc ((hκ i).lt_of_ne' hκi)) (Real.sqrt_pos.2 hvi_neg)
                have hden_le : c * κ i / √(-v i) ≤ x i := by
                  dsimp [x]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvi)]
                  linarith [show 0 < ε / (N * (-v i)) by positivity]
                calc
                  κ i ^ 2 / x i ≤ κ i ^ 2 / (c * κ i / √(-v i)) :=
                    div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
                  _ = κ i * √(-v i) / c := by
                    field_simp [hκi, hc.ne', (Real.sqrt_pos.2 hvi_neg).ne']
            linarith [show 0 < ε / N by positivity]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hterm i
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul] at hsum
        rw [show (∑ i : ι, κ i * √(-v i)) = lam from rfl] at hsum
        have hsum' : ∑ i : ι, κ i ^ 2 / x i ≤ lam / c + ↑(Fintype.card ι) * (ε / N) := by
          simpa [mul_div_assoc] using hsum
        linarith
      have hsqrt_bound : invWeightedSqrt κ x ≤ √(lam / c) + √ε := by
        have h1 : invWeightedSqrt κ x ≤ √(lam / c + ε) := Real.sqrt_le_sqrt hsum_inv
        have h2 : √(lam / c + ε) ≤ √(lam / c) + √ε := by
          have hrhs : 0 ≤ √(lam / c) + √ε := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hrhs]
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, Real.sq_sqrt (div_nonneg hlam hc.le), Real.sq_sqrt hε.le]
          nlinarith [mul_nonneg (Real.sqrt_nonneg (lam / c)) (Real.sqrt_nonneg ε)]
        exact h1.trans h2
      have hclam : c * lam = (2 : ℝ) ^ (-(2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) := by
        by_cases h0 : lam = 0
        · simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)]
        · have hlam_pos : 0 < lam := hlam.lt_of_ne' h0
          dsimp [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
          calc
            (2 : ℝ) ^ (-(2 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * lam
                = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (lam ^ (-(1 : ℝ) / 3) * lam ^ (1 : ℝ)) := by
              rw [mul_assoc, Real.rpow_one]
            _ = (2 : ℝ) ^ (-(2 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3 + 1) := by
              rw [← Real.rpow_add hlam_pos]
            _ = (2 : ℝ) ^ (-(2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) := by norm_num
      have hlamc : √(lam / c) = (2 : ℝ) ^ ((1 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) := by
        by_cases h0 : lam = 0
        · simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)]
        · have hlam_pos : 0 < lam := hlam.lt_of_ne' h0
          have hdiv : lam / c = (2 : ℝ) ^ ((2 : ℝ) / 3) * lam ^ ((4 : ℝ) / 3) := by
            dsimp [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
            have h2inv : ((2 : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_neg two_pos.le]; norm_num
            have hlinv : (lam ^ (-(1 : ℝ) / 3))⁻¹ = lam ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_neg hlam_pos.le]; norm_num
            calc
              lam / ((2 : ℝ) ^ (-(2 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3))
                  = ((2 : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ * (lam ^ (1 : ℝ) * (lam ^ (-(1 : ℝ) / 3))⁻¹) := by
                rw [Real.rpow_one]; ring
              _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (lam ^ (1 : ℝ) * lam ^ ((1 : ℝ) / 3)) := by
                rw [h2inv, hlinv]
              _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * lam ^ ((1 : ℝ) + (1 : ℝ) / 3) := by
                rw [← Real.rpow_add hlam_pos]
              _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * lam ^ ((4 : ℝ) / 3) := by norm_num
          rw [hdiv, Real.sqrt_eq_rpow,
            Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hlam_pos.le _),
            ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hlam_pos.le]
          norm_num
      have hle_M := TauCeti.sub_le_fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) x v
      rw [invWeightedSqrtPosExt_of_pos hx, ← EReal.coe_sub, ← EReal.coe_toReal htop hbot,
        EReal.coe_le_coe_iff] at hle_M
      have hC₀_sum : C₀ * lam ^ ((2 : ℝ) / 3) = c * lam + √(lam / c) := by
        rw [hclam, hlamc]; dsimp [C₀]; ring
      linarith
    by_contra! hgt
    have := hδ ((-C₀ * lam ^ ((2 : ℝ) / 3) - M) / 2) (by linarith)
    linarith
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hv]
    have hnot : ∃ i₀, 0 < v i₀ := by by_contra! hle; exact hv hle
    obtain ⟨i₀, hi₀⟩ := hnot
    cases hval : TauCeti.fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) v with
    | top => rfl
    | bot =>
      exact absurd hval (TauCeti.fenchelConjugate_ne_bot _
        (by rw [invWeightedSqrtPosExt_of_pos (fun _ ↦ zero_lt_one)]; exact EReal.coe_ne_top _) v)
    | coe M =>
      exfalso
      let S₀ : ℝ := ∑ i ∈ Finset.univ.erase i₀, v i
      let R₀ : ℝ := √(∑ i : ι, κ i ^ 2)
      let t : ℝ := max 1 ((M + R₀ - S₀ + 1) / v i₀)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      let x : ι → ℝ := fun i ↦ if i = i₀ then t else 1
      have hx : ∀ i, 0 < x i := fun i ↦ by by_cases hi : i = i₀ <;> simp [x, hi, ht0]
      have hinv_le : invWeightedSqrt κ x ≤ R₀ := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        by_cases hi : i = i₀
        · simp only [x, hi, ↓reduceIte]; exact div_le_self (sq_nonneg _) ht1
        · simp [x, hi]
      have hpair : TauCeti.piDotPairing ι x v = t * v i₀ + S₀ := by
        rw [TauCeti.piDotPairing_apply,
          ← Finset.add_sum_erase Finset.univ (fun i ↦ x i * v i) (Finset.mem_univ i₀)]
        simp only [x, ↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      have htv : M + R₀ + 1 ≤ t * v i₀ + S₀ := by
        have hmul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((M + R₀ - S₀ + 1) / v i₀))
          hi₀.le
        rw [div_mul_cancel₀ _ hi₀.ne'] at hmul; linarith
      have hle := TauCeti.sub_le_fenchelConjugate (TauCeti.piDotPairing ι)
        (invWeightedSqrtPosExt κ) x v
      rw [invWeightedSqrtPosExt_of_pos hx, ← EReal.coe_sub, hval, EReal.coe_le_coe_iff] at hle
      linarith

/-- Closed-form Fenchel conjugate of `invWeightedSqrtExt κ` for nonnegative weights `κ`. -/
theorem fenchelConjugate_invWeightedSqrtExt {ι : Type*} [Fintype ι]
    {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i) (v : ι → ℝ) :
    TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtExt κ) v =
      if ∀ i, v i ≤ 0 then
        ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) *
          (∑ i : ι, κ i * √(-v i)) ^ ((2 : ℝ) / 3) : ℝ) : EReal)
      else ⊤ := by
  rw [fenchelConjugate_invWeightedSqrtExt_eq_pos]
  exact fenchelConjugate_invWeightedSqrtPosExt hκ v

/-- Closed-form Fenchel conjugate of `invWeightedSqrtPosExt κ` for nonnegative weights `κ`. -/
theorem fenchelConjugate_invWeightedSqrtPosExt_eq {ι : Type*} [Fintype ι]
    {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i) (v : ι → ℝ) :
    TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtPosExt κ) v =
      if ∀ i, v i ≤ 0 then
        ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) *
          (∑ i : ι, κ i * √(-v i)) ^ ((2 : ℝ) / 3) : ℝ) : EReal)
      else ⊤ :=
  fenchelConjugate_invWeightedSqrtPosExt hκ v

/-- Bridge equating the supremum over `{x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)}`
to the Fenchel conjugate of `invWeightedSqrtExt κ`. -/
theorem biSup_invWeightedSqrt_eq_fenchelConjugate {ι : Type*} [Fintype ι] (κ v : ι → ℝ) :
    (⨆ x ∈ {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)},
        ((TauCeti.piDotPairing ι x v - invWeightedSqrt κ x : ℝ) : EReal)) =
      TauCeti.fenchelConjugate (TauCeti.piDotPairing ι) (invWeightedSqrtExt κ) v := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup_le fun x ↦ ?_)
  · refine le_iSup_of_le x ?_
    rw [invWeightedSqrtExt_of_mem hx, ← EReal.coe_sub]
  · by_cases hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i = 0 → κ i = 0)
    · rw [invWeightedSqrtExt_of_mem hx, ← EReal.coe_sub]
      exact le_biSup (fun y ↦ ((TauCeti.piDotPairing ι y v - invWeightedSqrt κ y : ℝ) : EReal)) hx
    · rw [invWeightedSqrtExt_of_notMem hx, EReal.sub_top]
      exact bot_le

end InvWeightedSqrt

end Papers.arxiv_2205_05015
