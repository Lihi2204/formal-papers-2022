module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.AdamsDavisonContinuants

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Adams–Davison Series Transforms and Beatty/Christoffel Polynomials

Develops the analytic Fubini double-sum rearrangement of `S_b(α) = (b - 1) ∑_{k ≥ 1} b^{-⌊k α⌋}`
together with the Euclidean Beatty/Christoffel polynomial determinant identity and the recurrence
relating the Adams–Davison convergent numerators `signedNum α b n` to explicit floor polynomials
`adPolyNum α b n`.

## Main declarations

- `Papers.arxiv_2202_10738.adamsDavisonSeries`,
  `Papers.arxiv_2202_10738.summable_adamsDavison_term`,
  `Papers.arxiv_2202_10738.adamsDavisonSeries_eq_add_tsum_fract`: definition, summability, and
  double-Fubini fractional-part transformation of `S_b(α)`.
- `Papers.arxiv_2202_10738.beatty_poly_identity`: Beatty/Christoffel Euclidean polynomial
  identity over any commutative ring `R`.
- `Papers.arxiv_2202_10738.adPolyNum`, `Papers.arxiv_2202_10738.adPolyNum_det`,
  `Papers.arxiv_2202_10738.signedNum_eq_adPolyNum`,
  `Papers.arxiv_2202_10738.adPolyNum_recurrence`: explicit numerator polynomials `P_n(b)` and
  identification with `signedNum α b n`.

## Source correspondence

- `main.tex`, Section 7 Example 3 (`main.tex:1750-1774`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped Topology

/-! ### Series definition, Fubini transforms, and Beatty/Christoffel polynomial identity -/

/-- The Adams–Davison series `S_b(α) = (b - 1) ∑_{k ≥ 1} b^{-⌊k α⌋}` (`(\ref{SRCF})`). -/
noncomputable def adamsDavisonSeries (α : ℝ) (b : ℤ) : ℝ :=
  ((b : ℝ) - 1) * ∑' k : ℕ, ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * α))⁻¹

/-- Definitional formula for `adamsDavisonSeries`. -/
theorem adamsDavisonSeries_def (α : ℝ) (b : ℤ) :
    adamsDavisonSeries α b =
      ((b : ℝ) - 1) * ∑' k : ℕ, ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * α))⁻¹ := by rfl

private lemma int_cast_ne_zero_of_one_lt_natAbs {b : ℤ} (hb : 1 < b.natAbs) : (b : ℝ) ≠ 0 :=
  Int.cast_ne_zero.mpr (by omega)

private lemma abs_inv_lt_one_of_one_lt_natAbs {b : ℤ} (hb : 1 < b.natAbs) : |(b : ℝ)⁻¹| < 1 := by
  have hb2 : (2 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast (hb : 2 ≤ b.natAbs)
  rw [abs_inv]; exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma summable_pow_floor_mul {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    Summable fun k : ℕ ↦ x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * γ)).toNat := by
  have hax : 0 < |x| := abs_pos.mpr hx0
  have hgeom : Summable fun k : ℕ ↦ |x|⁻¹ * (|x| ^ γ) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (Real.rpow_nonneg hax.le γ)
      (Real.rpow_lt_one hax.le hx1 hγ)).comp_injective
      fun _ _ h ↦ Nat.succ_inj.mp h).mul_left _
  refine hgeom.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_pow]
  set m : ℕ := (Int.floor (((k + 1 : ℕ) : ℝ) * γ)).toNat
  have hfl_nn : 0 ≤ Int.floor (((k + 1 : ℕ) : ℝ) * γ) :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hγ.le)
  have h2 : (m : ℝ) = Int.floor (((k + 1 : ℕ) : ℝ) * γ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hexp : ((k + 1 : ℕ) : ℝ) * γ ≤ (m : ℝ) + 1 := by
    linarith [Int.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * γ)]
  have hrpow : |x| ^ (m + 1) ≤ (|x| ^ γ) ^ (k + 1) := by
    rw [← Real.rpow_natCast |x|, ← Real.rpow_natCast (|x| ^ γ), ← Real.rpow_mul hax.le,
      Nat.cast_add, Nat.cast_one, mul_comm γ]
    exact Real.rpow_le_rpow_of_exponent_ge hax hx1.le hexp
  rw [pow_succ'] at hrpow
  calc |x| ^ m = |x|⁻¹ * (|x| * |x| ^ m) := by field_simp [hax.ne']
    _ ≤ |x|⁻¹ * (|x| ^ γ) ^ (k + 1) := by gcongr

/-- Summability of the Adams–Davison series terms for `α > 0` and `|b| ≥ 2`. -/
theorem summable_adamsDavison_term {α : ℝ} (hα : 0 < α) {b : ℤ} (hb : 1 < b.natAbs) :
    Summable fun k : ℕ ↦ ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * α))⁻¹ := by
  refine (summable_pow_floor_mul hα (inv_ne_zero (int_cast_ne_zero_of_one_lt_natAbs hb))
    (abs_inv_lt_one_of_one_lt_natAbs hb)).congr fun k ↦ ?_
  have hfl : ((Int.floor (((k + 1 : ℕ) : ℝ) * α)).toNat : ℤ) =
      Int.floor (((k + 1 : ℕ) : ℝ) * α) :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (k + 1)) hα.le))
  rw [inv_pow, ← zpow_natCast, hfl]

private lemma tsum_ge_nat_eq {N : ℕ} {x : ℝ} (hx : |x| < 1) :
    ∑' m : ℕ, (if N ≤ m then x ^ m else 0) = x ^ N * (1 - x)⁻¹ := by
  have hsumm : Summable fun m : ℕ ↦ if N ≤ m then x ^ m else 0 :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun m ↦ by
      split_ifs <;> simp [Real.norm_eq_abs, pow_nonneg (abs_nonneg x)]
  have hsplit := hsumm.sum_add_tsum_nat_add N
  have hzero : ∑ m ∈ range N, (if N ≤ m then x ^ m else 0) = 0 :=
    sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd (mem_range.mp hm) (by omega)
  have htail : (fun r : ℕ ↦ if N ≤ r + N then x ^ (r + N) else 0) = fun r ↦ x ^ N * x ^ r := by
    ext r; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left N r) h), pow_add, mul_comm]
  rw [hzero, zero_add, htail, tsum_mul_left, tsum_geometric_of_abs_lt_one hx] at hsplit
  exact hsplit.symm

private lemma tsum_pow_floor_eq_mul {γ : ℝ} (hγ_pos : 0 < γ) (hγ_irr : Irrational γ)
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    ∑' k : ℕ, x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * γ)).toNat =
      (1 - x) * ∑' m : ℕ, ((Int.floor (((m + 1 : ℕ) : ℝ) * γ⁻¹)).toNat : ℝ) * x ^ m := by
  let a : ℕ → ℕ := fun k ↦ (Int.floor (((k + 1 : ℕ) : ℝ) * γ)).toNat
  let N : ℕ → ℕ := fun m ↦ (Int.floor (((m + 1 : ℕ) : ℝ) * γ⁻¹)).toNat
  let f : ℕ → ℕ → ℝ := fun k m ↦ if a k ≤ m then x ^ m else 0
  have ha_iff : ∀ k m : ℕ, a k ≤ m ↔ k < N m := fun k m ↦ by
    have hfl_a : (a k : ℤ) = Int.floor (((k + 1 : ℕ) : ℝ) * γ) :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (k + 1)) hγ_pos.le))
    have hfl_N : (N m : ℤ) = Int.floor (((m + 1 : ℕ) : ℝ) * γ⁻¹) :=
      Int.toNat_of_nonneg
        (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (m + 1)) (inv_nonneg.mpr hγ_pos.le)))
    have h1 : a k ≤ m ↔ ((k + 1 : ℕ) : ℝ) * γ < ((m + 1 : ℕ) : ℝ) := by
      rw [← Int.ofNat_le, hfl_a, ← Int.lt_add_one_iff, Int.floor_lt]; norm_cast
    have h2 : ((k + 1 : ℕ) : ℝ) * γ < ((m + 1 : ℕ) : ℝ) ↔
        ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * γ⁻¹ :=
      ⟨fun hlt ↦ ((lt_mul_inv_iff₀ hγ_pos).mpr hlt).le, fun hle ↦
        (lt_mul_inv_iff₀ hγ_pos).mp (lt_of_le_of_ne hle fun heq ↦
          (hγ_irr.inv.natCast_mul (Nat.succ_ne_zero m)) ⟨(k + 1 : ℤ), by simpa using heq⟩)⟩
    have h3 : k < N m ↔ ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * γ⁻¹ := by
      rw [← Nat.succ_le_iff, ← Int.ofNat_le, hfl_N, Int.le_floor]; norm_cast
    exact h1.trans (h2.trans h3.symm)
  have hrow_sum : ∀ k : ℕ, Summable fun m : ℕ ↦ ‖f k m‖ := fun k ↦
    (summable_geometric_of_lt_one (abs_nonneg x) hx1).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ by
        dsimp only [f]; split_ifs <;> simp [Real.norm_eq_abs, pow_nonneg (abs_nonneg x)]
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry f p‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow_sum, ?_⟩
    have hrow : ∀ k : ℕ, ∑' m : ℕ, ‖f k m‖ = |x| ^ a k * (1 - |x|)⁻¹ := fun k ↦ by
      have heq : (fun m : ℕ ↦ ‖f k m‖) = fun m ↦ if a k ≤ m then |x| ^ m else 0 := by
        ext m; dsimp only [f]; split_ifs <;> simp [Real.norm_eq_abs]
      rw [heq]; exact tsum_ge_nat_eq (by simpa [abs_abs] using hx1)
    have hsum_row : (fun k : ℕ ↦ ∑' m : ℕ, ‖Function.uncurry f (k, m)‖) =
        fun k ↦ |x| ^ a k * (1 - |x|)⁻¹ := funext hrow
    rw [hsum_row]
    exact (summable_pow_floor_mul hγ_pos (abs_ne_zero.mpr hx0) (by simpa using hx1)).mul_right _
  have hcol_eq : ∀ m : ℕ, (fun k : ℕ ↦ f k m) =
      fun k ↦ if k ∈ range (N m) then x ^ m else 0 := fun m ↦ by
    ext k; dsimp only [f]; simp [ha_iff, mem_range]
  have hcomm : ∑' k : ℕ, ∑' m : ℕ, f k m = ∑' m : ℕ, ∑' k : ℕ, f k m :=
    (hnorm_sum.of_norm.tsum_comm' (fun k ↦ (hrow_sum k).of_norm) fun m ↦ by
      rw [hcol_eq m]
      exact summable_of_ne_finset_zero (s := range (N m)) fun _ hk ↦ by simp [hk]).symm
  have hlhs : ∑' k : ℕ, ∑' m : ℕ, f k m = (1 - x)⁻¹ * ∑' k : ℕ, x ^ a k := by
    have hrow_eq : (fun k : ℕ ↦ ∑' m : ℕ, f k m) = fun k ↦ x ^ a k * (1 - x)⁻¹ :=
      funext fun k ↦ tsum_ge_nat_eq (N := a k) hx1
    rw [hrow_eq, tsum_mul_right, mul_comm _ (1 - x)⁻¹]
  have hrhs : ∑' m : ℕ, ∑' k : ℕ, f k m = ∑' m : ℕ, (N m : ℝ) * x ^ m := by
    refine tsum_congr fun m ↦ ?_
    have hsum_eq : ∑ k ∈ range (N m), (if k ∈ range (N m) then x ^ m else 0) =
        ∑ _ ∈ range (N m), x ^ m := sum_congr rfl fun _ hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
    rw [hcol_eq m, tsum_eq_sum (s := range (N m)) fun _ hk ↦ by simp [hk],
      hsum_eq, sum_const, card_range, nsmul_eq_mul]
  rw [hlhs, hrhs] at hcomm
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (by linarith [(abs_lt.mp hx1).2])
  calc ∑' k : ℕ, x ^ a k = (1 - x) * ((1 - x)⁻¹ * ∑' k : ℕ, x ^ a k) := by field_simp [h1x]
    _ = (1 - x) * ∑' m : ℕ, (N m : ℝ) * x ^ m := by rw [hcomm]

private lemma summable_succ_mul_abs {x : ℝ} (hx : |x| < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * |x| ^ m :=
  ((hasSum_coe_mul_geometric_of_norm_lt_one (r := |x|) (by simpa using hx)).summable.add
    (summable_geometric_of_lt_one (abs_nonneg x) hx)).congr fun m ↦ by push_cast; ring

private lemma tsum_succ_mul_geometric {x : ℝ} (hx : |x| < 1) :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ m = (1 - x)⁻¹ ^ 2 := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := x) (by simpa using hx)).summable
  have h2 := summable_geometric_of_abs_lt_one hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (by linarith [(abs_lt.mp hx).2])
  calc ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ m
      = ∑' m : ℕ, ((m : ℝ) * x ^ m + x ^ m) := tsum_congr fun m ↦ by push_cast; ring
    _ = x / (1 - x) ^ 2 + (1 - x)⁻¹ := by
        rw [h1.tsum_add h2, tsum_coe_mul_geometric_of_norm_lt_one (by simpa using hx),
          tsum_geometric_of_abs_lt_one hx]
    _ = (1 - x)⁻¹ ^ 2 := by field_simp [h1x]; ring

/-- Fractional-part series identity for `adamsDavisonSeries`. -/
theorem adamsDavisonSeries_eq_add_tsum_fract {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) :
    let x : ℝ := (b : ℝ)⁻¹
    let θ : ℝ := Int.fract α⁻¹
    adamsDavisonSeries α b =
      ((adHead α * b : ℤ) : ℝ) +
        (1 - x) * ∑' k : ℕ, x ^ ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1) := by
  intro x θ
  have hb0 : (b : ℝ) ≠ 0 := int_cast_ne_zero_of_one_lt_natAbs hb
  have hx0 : x ≠ 0 := inv_ne_zero hb0
  have hx1 : |x| < 1 := abs_inv_lt_one_of_one_lt_natAbs hb
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (by linarith [(abs_lt.mp hx1).2])
  have hθ_irr : Irrational θ := hα.inv.sub_intCast ⌊α⁻¹⌋
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦
    hθ_irr ⟨0, by simpa only [Rat.cast_zero] using h0⟩
  have hθ_lt1 : θ < 1 := Int.fract_lt_one _
  have hstep1 : ∑' k : ℕ, ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * α))⁻¹ =
      (1 - x) * ∑' m : ℕ, ((Int.floor (((m + 1 : ℕ) : ℝ) * α⁻¹)).toNat : ℝ) * x ^ m := by
    have hcongr : (fun k : ℕ ↦ ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * α))⁻¹) =
        fun k ↦ x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * α)).toNat := by
      ext k
      have hfl := Int.toNat_of_nonneg (Int.floor_nonneg.mpr
        (mul_nonneg (Nat.cast_nonneg (k + 1)) hα_pos.le))
      dsimp only [x]
      rw [inv_pow, ← zpow_natCast, hfl]
    rw [hcongr]; exact tsum_pow_floor_eq_mul hα_pos hα hx0 hx1
  have hsplit_floor : ∀ m : ℕ, ((Int.floor (((m + 1 : ℕ) : ℝ) * α⁻¹)).toNat : ℝ) =
      (adHead α : ℝ) * ((m + 1 : ℕ) : ℝ) + ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) := by
    intro m
    have hmul : ((m + 1 : ℕ) : ℝ) * α⁻¹ =
        (((m + 1 : ℕ) : ℤ) * adHead α : ℤ) + ((m + 1 : ℕ) : ℝ) * θ := by
      have hfl_fr := Int.floor_add_fract α⁻¹
      have hmul_fr := congrArg (((m + 1 : ℕ) : ℝ) * ·) hfl_fr.symm
      dsimp only [θ]; rw [adHead_def]; push_cast at hmul_fr ⊢; linarith
    have hfl_eq : Int.floor (((m + 1 : ℕ) : ℝ) * α⁻¹) =
        ((m + 1 : ℕ) : ℤ) * adHead α + Int.floor (((m + 1 : ℕ) : ℝ) * θ) := by
      rw [hmul, add_comm, Int.floor_add_intCast, add_comm]
    have hz1 := Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (m + 1)) (inv_nonneg.mpr hα_pos.le)))
    have hz2 := Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (m + 1)) hθ_pos.le))
    have hZ : ((Int.floor (((m + 1 : ℕ) : ℝ) * α⁻¹)).toNat : ℤ) =
        ((m + 1 : ℕ) : ℤ) * adHead α + ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℤ) := by
      rw [hz1, hfl_eq, hz2]
    have hR := congrArg (Int.cast : ℤ → ℝ) hZ
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at hR
    linarith
  have hsum_abs := summable_succ_mul_abs hx1
  have hsum_plain : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * x ^ m :=
    hsum_abs.of_norm_bounded fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsum_A : Summable fun m : ℕ ↦ (adHead α : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m :=
    (hsum_plain.mul_left (adHead α : ℝ)).congr fun m ↦ by ring
  have hsum_B : Summable fun m : ℕ ↦ ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) * x ^ m := by
    refine hsum_abs.of_norm_bounded fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    have hz : ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) =
        (Int.floor (((m + 1 : ℕ) : ℝ) * θ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg
        (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (m + 1)) hθ_pos.le))
    have hle : ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
      hz ▸ (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ_lt1.le)
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) _)
  have hstep2 : ∑' m : ℕ, ((Int.floor (((m + 1 : ℕ) : ℝ) * α⁻¹)).toNat : ℝ) * x ^ m =
      (adHead α : ℝ) * (1 - x)⁻¹ ^ 2 +
        ∑' m : ℕ, ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) * x ^ m := by
    have hcongr : (fun m : ℕ ↦ ((Int.floor (((m + 1 : ℕ) : ℝ) * α⁻¹)).toNat : ℝ) * x ^ m) =
        fun m ↦ (adHead α : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m +
          ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) * x ^ m := by
      ext m; rw [hsplit_floor m]; ring
    rw [hcongr, hsum_A.tsum_add hsum_B]; congr 1
    simp_rw [mul_assoc]; rw [tsum_mul_left, tsum_succ_mul_geometric hx1]
  have hstep3 := tsum_pow_floor_eq_mul (inv_pos.mpr hθ_pos) hθ_irr.inv hx0 hx1
  rw [inv_inv] at hstep3
  have htsum_B : ∑' m : ℕ, ((Int.floor (((m + 1 : ℕ) : ℝ) * θ)).toNat : ℝ) * x ^ m =
      (1 - x)⁻¹ * ∑' k : ℕ, x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat := by
    rw [hstep3, ← mul_assoc, inv_mul_cancel₀ h1x, one_mul]
  have hshift_x : (b : ℝ) * ∑' k : ℕ, x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat =
      ∑' k : ℕ, x ^ ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have hθ_gt1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ_pos).mpr hθ_lt1
    have h1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * θ⁻¹ := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hfl1 : (1 : ℤ) ≤ Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹) :=
      Int.le_floor.mpr (by exact_mod_cast h1_le)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le'
      (by omega : 1 ≤ (Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat)
    rw [hm, Nat.add_sub_cancel, pow_succ']; dsimp only [x]; field_simp [hb0]
  have hb_eq : (b : ℝ) - 1 = (b : ℝ) * (1 - x) := by dsimp only [x]; field_simp [hb0]
  rw [adamsDavisonSeries_def, hstep1, hstep2, htsum_B, hb_eq, Int.cast_mul]
  calc (b : ℝ) * (1 - x) * ((1 - x) * ((adHead α : ℝ) * (1 - x)⁻¹ ^ 2 +
        (1 - x)⁻¹ * ∑' k : ℕ, x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat))
      = (adHead α : ℝ) * (b : ℝ) +
          (1 - x) * ((b : ℝ) * ∑' k : ℕ, x ^ (Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat) := by
        field_simp [h1x]
    _ = (adHead α : ℝ) * (b : ℝ) +
          (1 - x) * ∑' k : ℕ, x ^ ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1) := by
        rw [hshift_x]

private lemma nat_div_eq_of_le_lt {a b c : ℕ} (hb : 0 < b) (hlo : c * b ≤ a)
    (hhi : a < (c + 1) * b) : a / b = c := by
  have h1 := (Nat.le_div_iff_mul_le hb).mpr hlo
  have h2 := (Nat.div_lt_iff_lt_mul hb).mpr hhi
  omega

private lemma div_eq_of_det_prefix {a b c d j : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hdet : (c : ℤ) * b - (a : ℤ) * d = 1) (hj : j < a) : j * d / c = j * b / a := by
  set m := j * b / a
  set r := j * b % a
  have hdiv : (a : ℤ) * m + r = j * b := by exact_mod_cast Nat.div_add_mod (j * b) a
  have hdiff : (a : ℤ) * ((j : ℤ) * d - (c : ℤ) * m) = (c : ℤ) * r - j := by
    linear_combination -(c : ℤ) * hdiv - (j : ℤ) * hdet
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hcZ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hr_le : (r : ℤ) ≤ a - 1 := by
    have := Nat.mod_lt (j * b) ha; omega
  have hj_le : (j : ℤ) ≤ a - 1 := by omega
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  have hloZ : 0 ≤ (j : ℤ) * d - (c : ℤ) * m := by by_contra! h; nlinarith
  have hhiZ : (j : ℤ) * d - (c : ℤ) * m < c := by by_contra! h; nlinarith
  have hlo : m * c ≤ j * d := by exact_mod_cast (by linarith : (m : ℤ) * c ≤ (j : ℤ) * d)
  have hhi : j * d < (m + 1) * c := by
    exact_mod_cast (by linarith : (j : ℤ) * d < ((m : ℤ) + 1) * c)
  exact nat_div_eq_of_le_lt hc hlo hhi

private lemma div_eq_pred_of_det_eq {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hdet : (c : ℤ) * b - (a : ℤ) * d = 1) : a * d / c = b - 1 := by
  have had : a * d = c * b - 1 := by omega
  have hcb : 1 ≤ c * b := Nat.mul_pos hc hb
  rw [had]
  exact nat_div_eq_of_le_lt hc (by rw [Nat.sub_mul, one_mul, mul_comm b c]; omega)
    (by rw [Nat.sub_add_cancel hb, mul_comm b c]; omega)

private lemma div_eq_add_of_det_add_lt {a b c d r : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hdet : (c : ℤ) * b - (a : ℤ) * d = 1) (hac : a < c) (hr1 : 1 ≤ r) (hrc : r < c - a) :
    (a + r) * d / (a + (c - a)) = b + r * (d - b) / (c - a) := by
  let c' := c - a; let d' := d - b
  have hc_eq : a + c' = c := Nat.add_sub_cancel' hac.le
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · simp only [Nat.cast_zero, mul_zero, zero_sub] at hdet
    have hnn : (0 : ℤ) ≤ (a : ℤ) * d := by positivity
    linarith
  have hbd : b ≤ d := by
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha
    have hacZ : (a : ℤ) + 1 ≤ c := by exact_mod_cast hac
    have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb1
    nlinarith
  have hd_eq : b + d' = d := Nat.add_sub_cancel' hbd
  have hdet' : (c' : ℤ) * b - (a : ℤ) * d' = 1 := by
    dsimp only [c', d']; rw [Int.natCast_sub hac.le, Int.natCast_sub hbd]; linear_combination hdet
  have hc'_pos : 0 < c' := by omega
  set m := r * d' / c'; set u := r * d' % c'
  have hdiv : c' * m + u = r * d' := Nat.div_add_mod (r * d') c'
  have hu_lt : u < c' := Nat.mod_lt _ hc'_pos
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, add_zero] at hdiv
    have hcopZ : IsCoprime (c' : ℤ) (d' : ℤ) := ⟨b, -a, by linear_combination hdet'⟩
    have hcop : Nat.Coprime c' d' := by
      simpa [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hcopZ
    exact absurd (Nat.le_of_dvd hr1 (hcop.dvd_of_dvd_mul_right ⟨m, hdiv.symm⟩)) (by omega)
  have hcZ : (c : ℤ) = a + c' := by exact_mod_cast hc_eq.symm
  have hdZ : (d : ℤ) = b + d' := by exact_mod_cast hd_eq.symm
  have hdivZ : (c' : ℤ) * m + u = r * d' := by exact_mod_cast hdiv
  have hdiff_Z : (c' : ℤ) * (((a + r : ℕ) : ℤ) * d - ((b + m : ℕ) : ℤ) * c) =
      (c : ℤ) * u + r - c' := by
    calc (c' : ℤ) * (((a + r : ℕ) : ℤ) * d - ((b + m : ℕ) : ℤ) * c)
        = (c' : ℤ) * ((a + r : ℤ) * (b + d') - (b + m : ℤ) * (a + c')) := by
          push_cast; rw [hcZ, hdZ]
      _ = ((c' : ℤ) * b - (a : ℤ) * d') * ((r : ℤ) - c') +
            ((a : ℤ) + c') * ((r : ℤ) * d' - c' * m) := by ring
      _ = 1 * ((r : ℤ) - c') + ((a : ℤ) + c') * u := by rw [hdet', ← hdivZ]; ring
      _ = (c : ℤ) * u + r - c' := by rw [hcZ]; ring
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hc'_Z : (0 : ℤ) < c' := by exact_mod_cast hc'_pos
  have hu1_Z : (1 : ℤ) ≤ u := by exact_mod_cast Nat.pos_of_ne_zero hu_ne
  have hr1_Z : (1 : ℤ) ≤ r := by exact_mod_cast hr1
  have hu_le : (u : ℤ) ≤ c' - 1 := by omega
  have hr_le : (r : ℤ) ≤ c' - 1 := by omega
  have hloZ : 0 ≤ ((a + r : ℕ) : ℤ) * d - ((b + m : ℕ) : ℤ) * c := by
    have : 0 < (c : ℤ) * u + r - c' := by nlinarith
    by_contra! h; nlinarith
  have hhiZ : ((a + r : ℕ) : ℤ) * d - ((b + m : ℕ) : ℤ) * c < c := by
    have : (c : ℤ) * u + r - c' < (c' : ℤ) * c := by nlinarith
    by_contra! h; nlinarith
  have hlo : (b + m) * c ≤ (a + r) * d := by
    exact_mod_cast (by linarith : ((b + m : ℕ) : ℤ) * c ≤ ((a + r : ℕ) : ℤ) * d)
  have hhi : (a + r) * d < (b + m + 1) * c := by
    have hbm1 : ((b + m + 1 : ℕ) : ℤ) = ((b + m : ℕ) : ℤ) + 1 := by push_cast; ring
    exact_mod_cast (by rw [hbm1]; linarith : ((a + r : ℕ) : ℤ) * d < ((b + m + 1 : ℕ) : ℤ) * c)
  rw [hc_eq]; exact nat_div_eq_of_le_lt hc (hc_eq ▸ hlo) (hc_eq ▸ hhi)

private lemma div_eq_add_of_det_sub_lt {a b c d r : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hdet : (c : ℤ) * b - (a : ℤ) * d = 1) (hca : c < a) (hr : r < a - c) :
    (c + r) * b / a = d + r * (b - d) / (a - c) := by
  let a' := a - c; let b' := b - d
  have ha_eq : c + a' = a := Nat.add_sub_cancel' hca.le
  have hdb : d ≤ b := by
    have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
    have hcaZ : (c : ℤ) + 1 ≤ a := by exact_mod_cast hca
    have hdZ : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    nlinarith
  have hb_eq : d + b' = b := Nat.add_sub_cancel' hdb
  have hdet' : (c : ℤ) * b' - (a' : ℤ) * d = 1 := by
    dsimp only [a', b']; rw [Int.natCast_sub hca.le, Int.natCast_sub hdb]; linear_combination hdet
  have ha'_pos : 0 < a' := by omega
  set m := r * b' / a'; set u := r * b' % a'
  have hdiv : a' * m + u = r * b' := Nat.div_add_mod (r * b') a'
  have hu_lt : u < a' := Nat.mod_lt _ ha'_pos
  have haZ : (a : ℤ) = c + a' := by exact_mod_cast ha_eq.symm
  have hbZ : (b : ℤ) = d + b' := by exact_mod_cast hb_eq.symm
  have hdivZ : (a' : ℤ) * m + u = r * b' := by exact_mod_cast hdiv
  have hdiff_Z : (a' : ℤ) * (((c + r : ℕ) : ℤ) * b - ((d + m : ℕ) : ℤ) * a) =
      (a : ℤ) * u + a' - r := by
    calc (a' : ℤ) * (((c + r : ℕ) : ℤ) * b - ((d + m : ℕ) : ℤ) * a)
        = (a' : ℤ) * ((c + r : ℤ) * (d + b') - (d + m : ℤ) * (c + a')) := by
          push_cast; rw [haZ, hbZ]
      _ = ((c : ℤ) * b' - (a' : ℤ) * d) * ((a' : ℤ) - r) +
            ((c : ℤ) + a') * ((r : ℤ) * b' - a' * m) := by ring
      _ = 1 * ((a' : ℤ) - r) + ((c : ℤ) + a') * u := by rw [hdet', ← hdivZ]; ring
      _ = (a : ℤ) * u + a' - r := by rw [haZ]; ring
  have ha'_Z : (0 : ℤ) < a' := by exact_mod_cast ha'_pos
  have hu0_Z : (0 : ℤ) ≤ u := Int.natCast_nonneg u
  have hr0_Z : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hr_lt_Z : (r : ℤ) < a' := by exact_mod_cast hr
  have hu_le : (u : ℤ) ≤ a' - 1 := by omega
  have hcZ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hloZ : 0 ≤ ((c + r : ℕ) : ℤ) * b - ((d + m : ℕ) : ℤ) * a := by
    have : 0 < (a : ℤ) * u + a' - r := by nlinarith
    by_contra! h; nlinarith
  have hhiZ : ((c + r : ℕ) : ℤ) * b - ((d + m : ℕ) : ℤ) * a < a := by
    have : (a : ℤ) * u + a' - r < (a' : ℤ) * a := by nlinarith
    by_contra! h; nlinarith
  have hlo : (d + m) * a ≤ (c + r) * b := by
    exact_mod_cast (by linarith : ((d + m : ℕ) : ℤ) * a ≤ ((c + r : ℕ) : ℤ) * b)
  have hhi : (c + r) * b < (d + m + 1) * a := by
    have hdm1 : ((d + m + 1 : ℕ) : ℤ) = ((d + m : ℕ) : ℤ) + 1 := by push_cast; ring
    exact_mod_cast (by rw [hdm1]; linarith : ((c + r : ℕ) : ℤ) * b < ((d + m + 1 : ℕ) : ℤ) * a)
  exact nat_div_eq_of_le_lt ha hlo hhi

/-- **Beatty/Christoffel Euclidean polynomial identity**: for any commutative ring `R`, `X : R`,
and `a, b, c, d : ℕ` (`1 ≤ a`, `1 ≤ b`, `1 ≤ c`) with `c * b - a * d = 1`,
`(X^b - 1) ∑_{j < c} X^{⌊j d / c⌋} - (X^d - 1) ∑_{k < a} X^{⌊k b / a⌋} = X^{b - 1} (X - 1)`. -/
theorem beatty_poly_identity {R : Type*} [CommRing R] (X : R) :
    ∀ {a b c d : ℕ}, 1 ≤ a → 1 ≤ b → 1 ≤ c → (c : ℤ) * b - (a : ℤ) * d = 1 →
      (X ^ b - 1) * (∑ j ∈ Finset.range c, X ^ (j * d / c)) -
        (X ^ d - 1) * (∑ k ∈ Finset.range a, X ^ (k * b / a)) =
          X ^ (b - 1) * (X - 1) := by
  intro a b c d ha hb hc hdet
  induction hsum : a + c using Nat.strong_induction_on generalizing a b c d with
  | ind n ih =>
    rcases lt_trichotomy a c with hac | rfl | hca
    · let c' := c - a; let d' := d - b
      have hc_eq : c = a + c' := by omega
      have hbd : b ≤ d := by
        have haZ : (0 : ℤ) < a := by exact_mod_cast ha
        have hacZ : (a : ℤ) + 1 ≤ c := by exact_mod_cast hac
        nlinarith
      have hd_eq : d = b + d' := by omega
      have hdet' : (c' : ℤ) * b - (a : ℤ) * d' = 1 := by
        dsimp only [c', d']
        rw [Int.natCast_sub hac.le, Int.natCast_sub hbd]; linear_combination hdet
      have ih' := ih (a + c') (by omega) ha hb (by omega) hdet' rfl
      have hsplit_c : ∑ j ∈ range c, X ^ (j * d / c) =
          (∑ k ∈ range a, X ^ (k * b / a)) + X ^ (b - 1) +
            X ^ b * ((∑ j ∈ range c', X ^ (j * d' / c')) - 1) := by
        rw [hc_eq, sum_range_add]
        have hpart1 : ∑ j ∈ range a, X ^ (j * d / (a + c')) = ∑ k ∈ range a, X ^ (k * b / a) :=
          sum_congr rfl fun j hj ↦ by
            rw [← hc_eq, div_eq_of_det_prefix ha hc hdet (mem_range.mp hj)]
        have hc'1 : 1 ≤ c' := by omega
        have hpart2 : ∑ r ∈ range c', X ^ ((a + r) * d / (a + c')) =
            X ^ (b - 1) + X ^ b * ((∑ j ∈ range c', X ^ (j * d' / c')) - 1) := by
          rw [show range c' = range (c' - 1 + 1) from congrArg range (Nat.sub_add_cancel hc'1).symm,
            sum_range_succ', sum_range_succ']
          simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_div, pow_zero, add_sub_cancel_right]
          rw [← hc_eq, div_eq_pred_of_det_eq hb hc hdet, add_comm]
          congr 1; rw [mul_sum]
          refine sum_congr rfl fun r hr ↦ ?_
          have hr_lt : r + 1 < c' := by have := mem_range.mp hr; omega
          rw [show (a + (r + 1)) * d / c = b + (r + 1) * d' / c' by
            rw [hc_eq]; exact div_eq_add_of_det_add_lt ha hc hdet hac (Nat.succ_pos r) hr_lt,
            pow_add]
        rw [hpart1, hpart2]; ring
      rw [hsplit_c, hd_eq]
      have h1 : X ^ (b + d') = X ^ b * X ^ d' := pow_add X b d'
      have h2 : X ^ b = X * X ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
      linear_combination X ^ b * ih' - (X ^ b - 1) * h2 - (∑ k ∈ range a, X ^ (k * b / a)) * h1
    · have ha1 : a = 1 := by
        have hmul : (a : ℤ) * ((b : ℤ) - d) = 1 := by linear_combination hdet
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) hmul
      subst ha1
      have hdb : b = d + 1 := by omega
      subst hdb
      simp [pow_succ']
      ring
    · let a' := a - c; let b' := b - d
      have ha_eq : a = c + a' := by omega
      have hdb : d ≤ b := by
        have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
        have hcaZ : (c : ℤ) + 1 ≤ a := by exact_mod_cast hca
        nlinarith
      have hb_eq : b = d + b' := by omega
      have hb'1 : 1 ≤ b' := by
        have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
        have hcaZ : (c : ℤ) + 1 ≤ a := by exact_mod_cast hca
        nlinarith
      have hdet' : (c : ℤ) * b' - (a' : ℤ) * d = 1 := by
        dsimp only [a', b']
        rw [Int.natCast_sub hca.le, Int.natCast_sub hdb]; linear_combination hdet
      have ih' := ih (a' + c) (by omega) (by omega) hb'1 hc hdet' rfl
      have hsplit_a : ∑ k ∈ range a, X ^ (k * b / a) =
          (∑ j ∈ range c, X ^ (j * d / c)) + X ^ d * ∑ r ∈ range a', X ^ (r * b' / a') := by
        rw [ha_eq, sum_range_add]
        have hpart1 : ∑ k ∈ range c, X ^ (k * b / (c + a')) = ∑ j ∈ range c, X ^ (j * d / c) :=
          sum_congr rfl fun k hk ↦ by
            rw [← ha_eq, ← div_eq_of_det_prefix ha hc hdet (by have := mem_range.mp hk; omega)]
        have hpart2 : ∑ r ∈ range a', X ^ ((c + r) * b / (c + a')) =
            X ^ d * ∑ r ∈ range a', X ^ (r * b' / a') := by
          rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
          rw [← ha_eq, div_eq_add_of_det_sub_lt ha hc hdet hca (mem_range.mp hr), pow_add]
        rw [hpart1, hpart2]
      rw [hsplit_a, hb_eq]
      have h1 : X ^ (d + b') = X ^ d * X ^ b' := pow_add X d b'
      have h2 : X ^ (d + b' - 1) = X ^ d * X ^ (b' - 1) := by
        rw [show d + b' - 1 = d + (b' - 1) by omega, pow_add]
      linear_combination X ^ d * ih' + (∑ j ∈ range c, X ^ (j * d / c)) * h1 - (X - 1) * h2

/-! ### Beatty/Christoffel convergent numerators `P_n(b)` -/

/-- Explicit Beatty/Christoffel numerator polynomial `P_n(b)` for `n ≥ 1`. -/
noncomputable def adPolyNum (α : ℝ) (b : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 (adFracNum α n), b ^ (adDen α n - k * adDen α n / adFracNum α n) +
    if Odd n then 1 else b

/-- Definitional formula for `adPolyNum`. -/
theorem adPolyNum_def (α : ℝ) (b : ℤ) (n : ℕ) :
    adPolyNum α b n =
      ∑ k ∈ Finset.Ico 1 (adFracNum α n), b ^ (adDen α n - k * adDen α n / adFracNum α n) +
        if Odd n then 1 else b := by rfl

/-- Euler–Cassini determinant identity between `adFracNum` and `adDen`. -/
theorem adFracNum_mul_adDen_succ_sub {α : ℝ} (n : ℕ) :
    (adFracNum α n : ℤ) * (adDen α (n + 1) : ℤ) -
      (adFracNum α (n + 1) : ℤ) * (adDen α n : ℤ) = (-1 : ℤ) ^ (n + 1) := by
  have hcas := GenContFract.cfNumSeqInt_mul_cfDenSeq_sub 0 (adDigit α) n
  have hcast : ∀ m : ℕ, GenContFract.cfNumSeqInt 0 (adDigit α) m = (adFracNum α m : ℤ) :=
    fun m ↦ by
      rw [adFracNum_def, ← GenContFract.cfNumSeqInt_natCast (adDigit α) m, adDigit_zero,
        Nat.cast_zero]
  simpa [hcast, adDen_def] using hcas

private lemma adPolyNum_eq_sum_range (α : ℝ) (b : ℤ) {n : ℕ} (hn : 1 ≤ n) (hα : Irrational α) :
    let Q := ∑ k ∈ range (adFracNum α n), b ^ (adDen α n - k * adDen α n / adFracNum α n)
    adPolyNum α b n = Q - b ^ adDen α n + if Odd n then 1 else b := by
  intro Q
  have hsplit : Q = b ^ adDen α n +
      ∑ k ∈ Ico 1 (adFracNum α n), b ^ (adDen α n - k * adDen α n / adFracNum α n) := by
    dsimp only [Q]; rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (one_le_adFracNum hα hn)]
    simp
  rw [adPolyNum_def, hsplit]; ring

private lemma beatty_Q_det {b : ℤ} (hb0 : (b : ℚ) ≠ 0) {a p c q : ℕ}
    (ha : 1 ≤ a) (hp : 1 ≤ p) (hc : 1 ≤ c) (_hq : 1 ≤ q)
    (hdet : (c : ℤ) * p - (a : ℤ) * q = 1) :
    (∑ k ∈ range a, b ^ (p - k * p / a)) * (b ^ q - 1) -
      (∑ j ∈ range c, b ^ (q - j * q / c)) * (b ^ p - 1) = -(b - 1) * b ^ q := by
  have hrat : ∀ {m r : ℕ}, 1 ≤ m →
      ((∑ k ∈ range m, b ^ (r - k * r / m) : ℤ) : ℚ) =
        (b : ℚ) ^ r * ∑ k ∈ range m, ((b : ℚ)⁻¹) ^ (k * r / m) := fun {m r} _ ↦ by
    push_cast; rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k * r / m ≤ r :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right r (mem_range.mp hk).le)
    have hp_ne : (b : ℚ) ^ (k * r / m) ≠ 0 := pow_ne_zero _ hb0
    have hsplit : (b : ℚ) ^ r = (b : ℚ) ^ (r - k * r / m) * (b : ℚ) ^ (k * r / m) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [inv_pow, hsplit, mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
  rw [← Int.cast_inj (α := ℚ), Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_sub,
    Int.cast_sub, hrat ha, hrat hc]
  push_cast
  have hpow_ne : (b : ℚ) ^ (q + p) ≠ 0 := pow_ne_zero _ hb0
  have hmul := congrArg (· * (b : ℚ) ^ (q + p)) (beatty_poly_identity ((b : ℚ)⁻¹) ha hp hc hdet)
  have hlhs :
      (((b : ℚ)⁻¹) ^ p - 1) * (∑ j ∈ range c, ((b : ℚ)⁻¹) ^ (j * q / c)) -
        (((b : ℚ)⁻¹) ^ q - 1) * (∑ k ∈ range a, ((b : ℚ)⁻¹) ^ (k * p / a)) =
      (((b : ℚ) ^ p * ∑ k ∈ range a, ((b : ℚ)⁻¹) ^ (k * p / a)) * ((b : ℚ) ^ q - 1) -
        ((b : ℚ) ^ q * ∑ j ∈ range c, ((b : ℚ)⁻¹) ^ (j * q / c)) * ((b : ℚ) ^ p - 1)) /
          (b : ℚ) ^ (q + p) := by
    rw [inv_pow, inv_pow, pow_add]; field_simp [hb0]; ring
  have hrhs : ((b : ℚ)⁻¹) ^ (p - 1) * ((b : ℚ)⁻¹ - 1) * (b : ℚ) ^ (q + p) =
      -((b : ℚ) - 1) * (b : ℚ) ^ q := by
    have hpow_eq : q + p = (p - 1) + (q + 1) := by omega
    rw [inv_pow, hpow_eq, pow_add]; field_simp [hb0]; rw [pow_succ']; ring
  rw [hlhs, div_mul_cancel₀ _ hpow_ne] at hmul
  exact hmul.trans hrhs

/-- Determinant identity satisfied by `adPolyNum`:
`P_{n+1} (b^{q_n} - 1) - P_n (b^{q_{n+1}} - 1) = (-1)^n (b - 1)` for all `n ≥ 1`. -/
theorem adPolyNum_det {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) {n : ℕ}
    (hn : 1 ≤ n) :
    adPolyNum α b (n + 1) * (b ^ adDen α n - 1) -
      adPolyNum α b n * (b ^ adDen α (n + 1) - 1) = (-1 : ℤ) ^ n * (b - 1) := by
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hp_n := one_le_adFracNum hα hn
  have hp_n1 := one_le_adFracNum hα (by omega : 1 ≤ n + 1)
  have hq_n := one_le_adDen hα n
  have hq_n1 := one_le_adDen hα (n + 1)
  have hcas := adFracNum_mul_adDen_succ_sub (α := α) n
  rw [adPolyNum_eq_sum_range α b (by omega) hα, adPolyNum_eq_sum_range α b hn hα]
  by_cases hodd : Odd n
  · have hnodd : ¬ Odd (n + 1) := by simpa [Nat.odd_add] using hodd
    have hdet1 : (adFracNum α n : ℤ) * (adDen α (n + 1) : ℤ) -
        (adFracNum α (n + 1) : ℤ) * (adDen α n : ℤ) = 1 := by
      have hpar : (-1 : ℤ) ^ (n + 1) = 1 := by
        obtain ⟨t, rfl⟩ := hodd; rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
      linarith
    have hQ := beatty_Q_det hb0 hp_n1 hq_n1 hp_n hq_n hdet1
    simp only [hodd, hnodd, ↓reduceIte, hodd.neg_one_pow]
    linear_combination hQ
  · have hnodd : Odd (n + 1) := by simpa [Nat.odd_add] using hodd
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hdet1 : (adFracNum α (n + 1) : ℤ) * (adDen α n : ℤ) -
        (adFracNum α n : ℤ) * (adDen α (n + 1) : ℤ) = 1 := by
      have hpar : (-1 : ℤ) ^ (n + 1) = -1 := by
        obtain ⟨t, rfl⟩ := heven; rw [pow_succ, ← two_mul, pow_mul]; norm_num
      linarith
    have hQ := beatty_Q_det hb0 hp_n hq_n hp_n1 hq_n1 hdet1
    simp only [hodd, hnodd, ↓reduceIte, heven.neg_one_pow]
    linear_combination -hQ

/-- Agreement `signedNum α b n = adPolyNum α b n` for all `n ≥ 1`. -/
theorem signedNum_eq_adPolyNum {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) :
    ∀ {n : ℕ}, 1 ≤ n → signedNum α b n = adPolyNum α b n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp [adPolyNum_def]
    · have hih := ih (by omega)
      have hdetP := adPolyNum_det hα hb (by omega : 1 ≤ k + 1)
      have hdetN := signedNum_succ_mul_signedDen_sub α b (k + 1)
      rw [← signedDen_mul_sub_one α b (k + 1), ← signedDen_mul_sub_one α b (k + 2)] at hdetP
      have hdiff : (adPolyNum α b (k + 2) - signedNum α b (k + 2)) *
          signedDen α b (k + 1) * (b - 1) = 0 := by
        rw [← hih] at hdetP; linear_combination hdetP - (b - 1) * hdetN
      have hzero : adPolyNum α b (k + 2) - signedNum α b (k + 2) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by omega : b - 1 ≠ 0))).resolve_right
          (signedDen_ne_zero hα hb (k + 1))
      linarith

/-- Two-step recurrence `P_{n+2} = b_{n+2} P_{n+1} + P_n` for `adPolyNum` (`n ≥ 1`). -/
theorem adPolyNum_recurrence {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) {n : ℕ}
    (hn : 1 ≤ n) :
    adPolyNum α b (n + 2) = adCoeff α b (n + 1) * adPolyNum α b (n + 1) + adPolyNum α b n := by
  rw [← signedNum_eq_adPolyNum hα hb (by omega), ← signedNum_eq_adPolyNum hα hb (by omega),
    ← signedNum_eq_adPolyNum hα hb hn, signedNum_add_two]

end Papers.arxiv_2202_10738
