module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2203_02423.SteepestDescentCycles

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product Oscillatory Integrals, Primitive Forms, and Flat Coordinates

This module builds on `SteepestDescentCycles` to formalize product-cycle oscillatory integrals,
primitive forms, flat coordinates, and the quartic unfolding (`Eq. (2.11)–(2.12)`, `Definition 3.1`,
`Example 3.3`) of Gross, Kelly, and Tessler, *Mirror Symmetry for open $r$-spin invariants*
(`arXiv:2203.02423v1`), under standard Lean axioms:

1. **Product cycles (`Eq. (2.11)–(2.12)`)**:
   - Genuine `n`-fold Bochner oscillatory integrals `prodRayOscIntegral`, `prodDiffRayOscIntegral`,
     and `prodDualCycleOscIntegral` over `(0, ∞)^n`, with Fubini factorization
     `prodDualCycleOscIntegral_eq_prod` and duality pairing `prodDualCycleOscIntegral_monomial`.
2. **Primitive forms and flat coordinates (`Definition 3.1`)**:
   - General `n`-dimensional formal power-series oscillatory integral expansion `oscIntegralCoeff`,
     `IsPrimitiveForm`, and `flatCoord`, together with exactness of the `m ≤ |α|` cutoff
     `oscIntegralCoeff_eq_sum_of_le` for deformations with zero constant term in `y`.
   - 1-dimensional specializations `oscIntegral1DCoeff`, `IsPrimitiveForm1D`, and `flatCoord1D`,
     and equivalence theorems `oscIntegralCoeff_fin_one`, `isPrimitiveForm_fin_one_iff`,
     `flatCoord_fin_one`.
3. **Quartic unfolding (`Example 3.3`)**:
   - Verification for `W = x^4 + y_2 x^2 + y_1 x + y_0` (`flatCoord1D_quarticPerturbY_*`) and its
     flat-coordinate form `W_t = x^4 + t_2 x^2 + t_1 x + t_0 + t_2^2 / 8`
     (`flatCoord1D_quarticPerturbT`).
-/

public section

namespace Papers.arxiv_2203_02423

open Complex MeasureTheory Set

/-! ### Product Cycles, Primitive Forms, Flat Coordinates, and the Quartic Example -/

/-- The `n`-fold Bochner oscillatory integral
`∫_{Ψ_{j_0} × ⋯ × Ψ_{j_{n-1}}} x^{μ'} e^{(∑ i, x_i^{r_i}) / ℏ} dx_0 ∧ ⋯ ∧ dx_{n-1}`
parametrized over `(0, ∞)^n` with the product Lebesgue measure (`Eq. (2.11)`). -/
@[expose] noncomputable def prodRayOscIntegral (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (j : Fin n → ℤ) (μ' : Fin n → ℕ) : ℂ :=
  ∫ t : Fin n → ℝ,
    (∏ i : Fin n, (rayParam theta (r i) (j i) (t i)) ^ (μ' i)) *
      Complex.exp ((∑ i : Fin n, (rayParam theta (r i) (j i) (t i)) ^ (r i)) / ℏ) *
      (∏ i : Fin n, rayDeriv theta (r i) (j i))
    ∂(Measure.pi fun _ : Fin n => volume.restrict (Ioi (0 : ℝ)))

/-- Fubini factorization of the `n`-fold Bochner integral `prodRayOscIntegral` into the product of
1-dimensional ray oscillatory integrals. -/
theorem prodRayOscIntegral_eq_prod (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (j : Fin n → ℤ) (μ' : Fin n → ℕ) :
    prodRayOscIntegral n r ℏ theta j μ' =
      ∏ i : Fin n, rayOscIntegral ℏ theta (r i) (j i) (μ' i) := by
  dsimp only [prodRayOscIntegral]
  simp_rw [rayOscIntegral_def]
  have hfun :
      (fun t : Fin n → ℝ =>
        (∏ i : Fin n, (rayParam theta (r i) (j i) (t i)) ^ (μ' i)) *
          Complex.exp ((∑ i : Fin n, (rayParam theta (r i) (j i) (t i)) ^ (r i)) / ℏ) *
          (∏ i : Fin n, rayDeriv theta (r i) (j i))) =
      (fun t : Fin n → ℝ =>
        ∏ i : Fin n,
          ((rayParam theta (r i) (j i) (t i)) ^ (μ' i) *
            Complex.exp ((rayParam theta (r i) (j i) (t i)) ^ (r i) / ℏ) *
            rayDeriv theta (r i) (j i))) := by
    ext t
    rw [Finset.sum_div, Complex.exp_sum, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [hfun]
  exact MeasureTheory.integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin n => volume.restrict (Ioi (0 : ℝ)))
    (fun i u =>
      (rayParam theta (r i) (j i) u) ^ (μ' i) *
        Complex.exp ((rayParam theta (r i) (j i) u) ^ (r i) / ℏ) *
        rayDeriv theta (r i) (j i))

/-- Oscillatory integral along the product of wedge differences `∏ i, (Ψ_{m_i + 1} - Ψ_{m_i})`,
defined as the signed combination of `n`-fold Bochner integrals `prodRayOscIntegral`. -/
@[expose] noncomputable def prodDiffRayOscIntegral (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (m : Fin n → ℤ) (μ' : Fin n → ℕ) : ℂ :=
  ∑ ε : Fin n → Fin 2,
    (∏ i : Fin n, if ε i = 1 then (1 : ℂ) else -1) *
      prodRayOscIntegral n r ℏ theta (fun i => m i + (ε i : ℤ)) μ'

/-- Product factorization of `prodDiffRayOscIntegral`. -/
theorem prodDiffRayOscIntegral_eq_prod (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (m : Fin n → ℤ) (μ' : Fin n → ℕ) :
    prodDiffRayOscIntegral n r ℏ theta m μ' =
      ∏ i : Fin n, diffRayOscIntegral ℏ theta (r i) (m i) (μ' i) := by
  dsimp only [prodDiffRayOscIntegral]
  simp_rw [diffRayOscIntegral_def]
  have hprod :
      (∏ i : Fin n, (rayOscIntegral ℏ theta (r i) (m i + 1) (μ' i) -
          rayOscIntegral ℏ theta (r i) (m i) (μ' i))) =
      ∏ i : Fin n, ∑ e : Fin 2,
        ((if e = 1 then (1 : ℂ) else -1) *
          rayOscIntegral ℏ theta (r i) (m i + (e : ℤ)) (μ' i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01]
    ring
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [prodRayOscIntegral_eq_prod, ← Finset.prod_mul_distrib]

/-- Oscillatory integral along the product cycle `Ξ_μ = Ξ_{μ_0}^{r_0} × ⋯ × Ξ_{μ_{n-1}}^{r_{n-1}}`
(`Eq. (2.11)`), defined via the `n`-fold Bochner integrals `prodDiffRayOscIntegral` (and hence
`prodRayOscIntegral`). -/
@[expose] noncomputable def prodDualCycleOscIntegral (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (μ μ' : Fin n → ℕ) : ℂ :=
  ∑ m ∈ Fintype.piFinset (fun i : Fin n => Finset.range (r i - 1)),
    (∏ i : Fin n, fermatCycleCoeff ℏ theta (r i) (μ i) (m i)) *
      prodDiffRayOscIntegral n r ℏ theta (fun i => (m i : ℤ)) μ'

/-- Fubini factorization theorem for `prodDualCycleOscIntegral` (`Eq. (2.11)–(2.12)`). -/
theorem prodDualCycleOscIntegral_eq_prod (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (μ μ' : Fin n → ℕ) :
    prodDualCycleOscIntegral n r ℏ theta μ μ' =
      ∏ i : Fin n, dualCycleOscIntegral ℏ theta (r i) (μ i) (μ' i) := by
  dsimp only [prodDualCycleOscIntegral]
  simp_rw [dualCycleOscIntegral_def]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prodDiffRayOscIntegral_eq_prod, ← Finset.prod_mul_distrib]

/-- Product-cycle duality pairing `∫_{Ξ_μ} x^{μ'} e^{W_0 / ℏ} Ω = δ_{μ, μ'}` (`Eq. (2.12)`). -/
theorem prodDualCycleOscIntegral_monomial {n : ℕ} {r : Fin n → ℕ}
    (hr : ∀ i, 2 ≤ r i) {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta)
    {μ μ' : Fin n → ℕ} (hμ : ∀ i, μ i < r i - 1) (hμ' : ∀ i, μ' i < r i - 1) :
    prodDualCycleOscIntegral n r ℏ theta μ μ' = if μ = μ' then 1 else 0 := by
  rw [prodDualCycleOscIntegral_eq_prod]
  split_ifs with h_eq
  · subst h_eq
    refine Finset.prod_eq_one fun i _ => ?_
    rw [dualCycleOscIntegral_monomial (hr i) hℏ (hμ i) (hμ' i),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h_eq
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [dualCycleOscIntegral_monomial (hr i) hℏ (hμ i) (hμ' i),
      ite_eq_right_iff.mpr (fun h => absurd h hi)]

private lemma mvPolynomial_pow_mul_coeff_eq_zero_of_sum_lt {D : Type*} {n : ℕ}
    {P : MvPolynomial (Fin n) (MvPowerSeries D ℂ)}
    (hconst : ∀ κ, MvPowerSeries.constantCoeff (P.coeff κ) = 0)
    (f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)) :
    ∀ (m : ℕ) (κ : Fin n →₀ ℕ) {α : D →₀ ℕ}, α.sum (fun _ c => c) < m →
      MvPowerSeries.coeff α ((P ^ m * f).coeff κ) = 0
  | 0, _, _, hlt => by omega
  | m + 1, κ, α, hlt => by
    have hpow : P ^ (m + 1) * f = P * (P ^ m * f) := by ring
    rw [hpow, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    classical
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy_sum : y.1 + y.2 = α := Finset.mem_antidiagonal.mp hy
    by_cases hy1 : y.1 = 0
    · rw [hy1, MvPowerSeries.coeff_zero_eq_constantCoeff, hconst x.1, zero_mul]
    · have hy1_pos : 1 ≤ y.1.sum (fun _ c => c) := by
        by_contra h0
        have h0' : y.1.sum (fun _ c => c) = 0 := by omega
        apply hy1
        ext d
        rw [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hd
        have hmem : d ∈ y.1.support := Finsupp.mem_support_iff.mpr hd
        have hle : y.1 d ≤ ∑ z ∈ y.1.support, y.1 z :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        change ∑ z ∈ y.1.support, y.1 z = 0 at h0'
        omega
      have hsum_add : α.sum (fun _ c => c) =
          y.1.sum (fun _ c => c) + y.2.sum (fun _ c => c) := by
        rw [← hy_sum]
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      have hy2_lt : y.2.sum (fun _ c => c) < m := by omega
      rw [mvPolynomial_pow_mul_coeff_eq_zero_of_sum_lt hconst f m x.2 hy2_lt, mul_zero]

/-- The formal power series coefficient `φ_{μ, j}(y) ∈ ℂ[[y]]` of `ℏ^{-j}` in the
`n`-dimensional oscillatory integral `∫_{Ξ_μ} e^{(∑ i, x_i^{r_i} + P(x, y)) / ℏ} f(x, y) Ω`
(`Section 3`, `Definition 3.1`). For deformations `P` with zero constant term in `y`, the formal
exponential `m`-sum terminates at `m ≤ |α|` (`oscIntegralCoeff_eq_sum_of_le`). -/
@[expose] noncomputable def oscIntegralCoeff {D : Type*} (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (μ : Fin n → ℕ) (P f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)) (j : ℤ) :
    MvPowerSeries D ℂ :=
  fun α =>
    ∑ m ∈ Finset.range (α.sum (fun _ c => c) + 1),
      ∑ κ ∈ (P ^ m * f).support,
        if (∀ i : Fin n, κ i % r i = μ i % r i) ∧
            (m : ℤ) - (∑ i : Fin n, (κ i / r i : ℕ) : ℤ) = j then
          (MvPowerSeries.coeff α ((P ^ m * f).coeff κ) / (m.factorial : ℂ)) *
            (prodDualCycleOscIntegral n r ℏ theta μ (fun i => κ i) /
              ℏ ^ (∑ i : Fin n, κ i / r i))
        else 0

lemma oscIntegralCoeff_apply {D : Type*} (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (μ : Fin n → ℕ) (P f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)) (j : ℤ)
    (α : D →₀ ℕ) :
    oscIntegralCoeff n r ℏ theta μ P f j α =
      ∑ m ∈ Finset.range (α.sum (fun _ c => c) + 1),
        ∑ κ ∈ (P ^ m * f).support,
          if (∀ i : Fin n, κ i % r i = μ i % r i) ∧
              (m : ℤ) - (∑ i : Fin n, (κ i / r i : ℕ) : ℤ) = j then
            (MvPowerSeries.coeff α ((P ^ m * f).coeff κ) / (m.factorial : ℂ)) *
              (prodDualCycleOscIntegral n r ℏ theta μ (fun i => κ i) /
                ℏ ^ (∑ i : Fin n, κ i / r i))
          else 0 :=
  rfl

/-- Exactness of the `m ≤ |α|` truncation in `oscIntegralCoeff`: when `P` has zero constant term in
`y`, extending the `m`-sum to any `M ≥ |α| + 1` yields the identical value. -/
theorem oscIntegralCoeff_eq_sum_of_le {D : Type*} {n : ℕ} (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (μ : Fin n → ℕ) {P f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)}
    (hconst : ∀ κ, MvPowerSeries.constantCoeff (P.coeff κ) = 0)
    (j : ℤ) (α : D →₀ ℕ) {M : ℕ} (hM : α.sum (fun _ c => c) + 1 ≤ M) :
    oscIntegralCoeff n r ℏ theta μ P f j α =
      ∑ m ∈ Finset.range M,
        ∑ κ ∈ (P ^ m * f).support,
          if (∀ i : Fin n, κ i % r i = μ i % r i) ∧
              (m : ℤ) - (∑ i : Fin n, (κ i / r i : ℕ) : ℤ) = j then
            (MvPowerSeries.coeff α ((P ^ m * f).coeff κ) / (m.factorial : ℂ)) *
              (prodDualCycleOscIntegral n r ℏ theta μ (fun i => κ i) /
                ℏ ^ (∑ i : Fin n, κ i / r i))
          else 0 := by
  unfold oscIntegralCoeff
  refine Finset.sum_subset (Finset.range_mono hM) fun m _ hm => ?_
  rw [Finset.mem_range] at hm
  have hlt : α.sum (fun _ c => c) < m := by omega
  refine Finset.sum_eq_zero fun κ _ => ?_
  split_ifs
  · rw [mvPolynomial_pow_mul_coeff_eq_zero_of_sum_lt hconst f m κ hlt, zero_div, zero_mul]
  · rfl

/-- Criterion for `f(x, y) Ω` to be a primitive form for the `n`-dimensional Fermat deformation
`W_0 + P = ∑ i, x_i^{r_i} + P(x, y)` (`Definition 3.1`), enforcing the formal-deformation condition
that `P` has zero constant term in `y`. -/
@[expose] def IsPrimitiveForm {D : Type*} (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (P f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)) : Prop :=
  (∀ κ, MvPowerSeries.constantCoeff (P.coeff κ) = 0) ∧
    (∀ μ : Fin n → ℕ, (∀ i, μ i < r i - 1) →
      ∀ j : ℤ, j < 0 → oscIntegralCoeff n r ℏ theta μ P f j = 0) ∧
    (∀ μ : Fin n → ℕ, (∀ i, μ i < r i - 1) →
      oscIntegralCoeff n r ℏ theta μ P f 0 = if μ = 0 then 1 else 0)

/-- The `μ`-th flat coordinate `t_μ = φ_{μ, 1}(y)` (`Definition 3.1`). -/
@[expose] noncomputable def flatCoord {D : Type*} (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (P f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)) (μ : Fin n → ℕ) : MvPowerSeries D ℂ :=
  oscIntegralCoeff n r ℏ theta μ P f 1

lemma flatCoord_def {D : Type*} (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (P f : MvPolynomial (Fin n) (MvPowerSeries D ℂ)) (μ : Fin n → ℕ) :
    flatCoord n r ℏ theta P f μ = oscIntegralCoeff n r ℏ theta μ P f 1 :=
  rfl

/-- Non-degenerate 2-dimensional witness that the standard volume form `dx_0 ∧ dx_1` is a
primitive form for the undeformed cubic Fermat potential `x_0^3 + x_1^3` (`Definition 3.1`). -/
theorem isPrimitiveForm_two_cubic :
    IsPrimitiveForm (D := Empty) 2 (fun _ => 3) (-1 : ℂ) Real.pi 0 1 := by
  refine ⟨fun κ => by simp, fun μ _ j hj => ?_, fun μ hμ => ?_⟩
  · ext α
    rw [MvPowerSeries.coeff_apply, oscIntegralCoeff_apply]
    change _ = (0 : ℂ)
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m with
    | zero =>
      rw [pow_zero, one_mul]
      refine Finset.sum_eq_zero fun κ hκ => ?_
      have hκ0 : κ = 0 := by
        by_contra hne
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one,
          ite_eq_right (Ne.symm hne)] at hκ
        exact hκ rfl
      subst hκ0
      simp only [Nat.cast_zero, Finsupp.coe_zero, Pi.zero_apply, Nat.zero_div,
        Finset.sum_const_zero, sub_self]
      rw [ite_eq_right (fun h => by omega)]
    | succ m =>
      rw [zero_pow (Nat.succ_ne_zero m), zero_mul, MvPolynomial.support_zero, Finset.sum_empty]
  · ext α
    rw [MvPowerSeries.coeff_apply, oscIntegralCoeff_apply]
    have h0_mem : 0 ∈ Finset.range (α.sum (fun _ c => c) + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0 (fun m _ hm0 => by
        rw [zero_pow hm0, zero_mul, MvPolynomial.support_zero, Finset.sum_empty])
      (fun h => absurd h0_mem h)]
    rw [pow_zero, one_mul]
    have hsupp1 : (1 : MvPolynomial (Fin 2) (MvPowerSeries Empty ℂ)).support = {0} := by
      ext κ
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, Finset.mem_singleton]
      by_cases h0 : 0 = κ
      · simp [h0]
      · simp [h0, Ne.symm h0]
    rw [hsupp1, Finset.sum_singleton, MvPolynomial.coeff_one, ite_eq_left rfl]
    simp only [Nat.cast_zero, Finsupp.coe_zero, Pi.zero_apply, Nat.zero_div, Finset.sum_const_zero,
      sub_self, pow_zero, div_one, Nat.factorial_zero, Nat.cast_one]
    have hcond_iff : (∀ i : Fin 2, 0 % 3 = μ i % 3) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have hi := h i
        have hlt : μ i < 2 := hμ i
        change μ i = 0
        omega
      · intro h i
        subst h
        rfl
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [ite_eq_left ⟨fun _ => rfl, trivial⟩, ite_eq_left rfl,
        prodDualCycleOscIntegral_monomial (fun _ => by omega) isArgBranch_neg_one hμ
          (fun _ => by omega),
        show (if (0 : Fin 2 → ℕ) = fun _ => 0 then (1 : ℂ) else 0) = 1 from ite_eq_left rfl,
        mul_one]
    · rw [ite_eq_right (fun h => hμ0 (hcond_iff.mp h.1)), ite_eq_right hμ0]
      rfl

/-- Canonical lift of a univariate polynomial `P : Polynomial R` to `MvPolynomial (Fin 1) R`. -/
@[expose] noncomputable def polyToMv1 {R : Type*} [CommSemiring R] :
    Polynomial R →ₐ[R] MvPolynomial (Fin 1) R :=
  Polynomial.aeval (MvPolynomial.X 0)

private lemma polyToMv1_coeff_single {R : Type*} [CommRing R] (P : Polynomial R) (k : ℕ) :
    (polyToMv1 P).coeff (Finsupp.single 0 k) = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, ← hp, ← hq]
    exact congrArg (fun r => r (Finsupp.single 0 k))
      (AddMonoidAlgebra.coeff_add (polyToMv1 p) (polyToMv1 q))
  | monomial k' c =>
    rw [polyToMv1, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.coeff_monomial]
    by_cases h : k' = k
    · subst h; simp
    · simp [h]

private lemma fin_one_finsupp_eq_single (κ : Fin 1 →₀ ℕ) :
    κ = Finsupp.single 0 (κ 0) :=
  Finsupp.ext fun i => by fin_cases i; simp

/-- The formal power series coefficient `φ_{d, j}(y) ∈ ℂ[[y]]` of `ℏ^{-j}` in the 1-dimensional
oscillatory integral `∫_{Ξ_d} e^{(x^r + P(x, y)) / ℏ} f(x, y) dx` (1D specialization of
`oscIntegralCoeff`). -/
@[expose] noncomputable def oscIntegral1DCoeff {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) : MvPowerSeries D ℂ :=
  fun α =>
    ∑ m ∈ Finset.range (α.sum (fun _ n => n) + 1),
      ∑ k ∈ Finset.range ((P ^ m * f).natDegree + 1),
        if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
          (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
        else 0

lemma oscIntegral1DCoeff_def {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) :
    oscIntegral1DCoeff ℏ theta r d P f j =
      fun α =>
        ∑ m ∈ Finset.range (α.sum (fun _ n => n) + 1),
          ∑ k ∈ Finset.range ((P ^ m * f).natDegree + 1),
            if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
              (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
            else 0 :=
  rfl

lemma oscIntegral1DCoeff_apply {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) (α : D →₀ ℕ) :
    oscIntegral1DCoeff ℏ theta r d P f j α =
      ∑ m ∈ Finset.range (α.sum (fun _ n => n) + 1),
        ∑ k ∈ Finset.range ((P ^ m * f).natDegree + 1),
          if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
            (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
              (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
          else 0 :=
  rfl

/-- Agreement of `oscIntegralCoeff` at `n = 1` with `oscIntegral1DCoeff`. -/
theorem oscIntegralCoeff_fin_one {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) :
    oscIntegralCoeff 1 (fun _ => r) ℏ theta (fun _ => d) (polyToMv1 P) (polyToMv1 f) j =
      oscIntegral1DCoeff ℏ theta r d P f j := by
  ext α
  rw [MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  unfold oscIntegralCoeff oscIntegral1DCoeff
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmap_poly : polyToMv1 P ^ m * polyToMv1 f = polyToMv1 (P ^ m * f) := by
    simp only [map_mul, map_pow]
  rw [hmap_poly]
  let g : ℕ → ℂ := fun k =>
    if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
      (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
        (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
    else 0
  have hsupp : (polyToMv1 (P ^ m * f)).support ⊆
      (Finset.range ((P ^ m * f).natDegree + 1)).image (Finsupp.single (0 : Fin 1)) := by
    intro κ hκ
    rw [MvPolynomial.mem_support_iff] at hκ
    have hκ_eq := fin_one_finsupp_eq_single κ
    rw [hκ_eq, polyToMv1_coeff_single] at hκ
    have hlt : κ 0 < (P ^ m * f).natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hκ)
    exact Finset.mem_image.mpr ⟨κ 0, Finset.mem_range.mpr hlt, hκ_eq.symm⟩
  have hinj : ∀ k₁ ∈ Finset.range ((P ^ m * f).natDegree + 1),
      ∀ k₂ ∈ Finset.range ((P ^ m * f).natDegree + 1),
      Finsupp.single (0 : Fin 1) k₁ = Finsupp.single (0 : Fin 1) k₂ → k₁ = k₂ :=
    fun _ _ _ _ h => Finsupp.single_injective 0 h
  have h1 :
      ∑ κ ∈ (polyToMv1 (P ^ m * f)).support,
        (if (∀ i : Fin 1, κ i % r = d % r) ∧
            (m : ℤ) - (∑ i : Fin 1, (κ i / r : ℕ) : ℤ) = j then
          (MvPowerSeries.coeff α ((polyToMv1 (P ^ m * f)).coeff κ) / (m.factorial : ℂ)) *
            (prodDualCycleOscIntegral 1 (fun _ => r) ℏ theta (fun _ => d) (fun i => κ i) /
              ℏ ^ (∑ i : Fin 1, κ i / r))
        else 0) =
      ∑ κ ∈ (polyToMv1 (P ^ m * f)).support, g (κ 0) := by
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hκ_eq := fin_one_finsupp_eq_single κ
    have hcoeff : (polyToMv1 (P ^ m * f)).coeff κ = (P ^ m * f).coeff (κ 0) := by
      conv_lhs => rw [hκ_eq]
      exact polyToMv1_coeff_single _ _
    have hprod : prodDualCycleOscIntegral 1 (fun _ => r) ℏ theta (fun _ => d) (fun i => κ i) =
        dualCycleOscIntegral ℏ theta r d (κ 0) := by
      rw [prodDualCycleOscIntegral_eq_prod, Fin.prod_univ_one]
    simp only [Fin.forall_fin_one, Fin.sum_univ_one, hcoeff, hprod, g]
  rw [h1]
  have h2 :
      ∑ κ ∈ (polyToMv1 (P ^ m * f)).support, g (κ 0) =
      ∑ κ ∈ (Finset.range ((P ^ m * f).natDegree + 1)).image (Finsupp.single (0 : Fin 1)),
        g (κ 0) := by
    refine Finset.sum_subset hsupp fun κ hκ_img hκ_not => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hκ_img
    have hc0 : (P ^ m * f).coeff k = 0 := by
      by_contra hne
      apply hκ_not
      rw [MvPolynomial.mem_support_iff, polyToMv1_coeff_single]
      exact hne
    simp [g, hc0]
  rw [h2, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h => hinj k₁ hk₁ k₂ hk₂ h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [g]

/-- Criterion for `f(x, y) dx` to be a primitive form for the 1-dimensional deformation `x^r + P`
(`Definition 3.1`), enforcing that `P` has zero constant term in `y`. -/
@[expose] def IsPrimitiveForm1D {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) : Prop :=
  (∀ k, MvPowerSeries.constantCoeff (P.coeff k) = 0) ∧
    (∀ d < r - 1, ∀ j : ℤ, j < 0 → oscIntegral1DCoeff ℏ theta r d P f j = 0) ∧
    (∀ d < r - 1, oscIntegral1DCoeff ℏ theta r d P f 0 = if d = 0 then 1 else 0)

/-- Equivalence between `IsPrimitiveForm` in dimension `n = 1` and `IsPrimitiveForm1D`. -/
theorem isPrimitiveForm_fin_one_iff {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) :
    IsPrimitiveForm 1 (fun _ => r) ℏ theta (polyToMv1 P) (polyToMv1 f) ↔
      IsPrimitiveForm1D ℏ theta r P f := by
  constructor
  · rintro ⟨hconst, hneg, hzero⟩
    refine ⟨fun k => ?_, fun d hd j hj => ?_, fun d hd => ?_⟩
    · simpa [polyToMv1_coeff_single] using hconst (Finsupp.single 0 k)
    · rw [← oscIntegralCoeff_fin_one]
      exact hneg (fun _ => d) (fun _ => hd) j hj
    · rw [← oscIntegralCoeff_fin_one]
      have h := hzero (fun _ => d) (fun _ => hd)
      have heq : ((fun _ : Fin 1 => d) = 0) ↔ d = 0 := by
        constructor
        · intro h0; exact congrFun h0 0
        · intro hd0; subst hd0; rfl
      simpa [heq] using h
  · rintro ⟨hconst, hneg, hzero⟩
    refine ⟨fun κ => ?_, fun μ hμ j hj => ?_, fun μ hμ => ?_⟩
    · rw [fin_one_finsupp_eq_single κ, polyToMv1_coeff_single]
      exact hconst (κ 0)
    · have hμ_eq : μ = fun _ => μ 0 := by ext i; fin_cases i; rfl
      rw [hμ_eq, oscIntegralCoeff_fin_one]
      exact hneg (μ 0) (hμ 0) j hj
    · have hμ_eq : μ = fun _ => μ 0 := by ext i; fin_cases i; rfl
      rw [hμ_eq, oscIntegralCoeff_fin_one]
      have h := hzero (μ 0) (hμ 0)
      have heq : ((fun _ : Fin 1 => μ 0) = 0) ↔ μ 0 = 0 := by
        constructor
        · intro h0; exact congrFun h0 0
        · intro hd0; rw [hd0]; rfl
      simpa [heq] using h

/-- The `d`-th flat coordinate `t_d = φ_{d, 1}(y)` (`Definition 3.1`, 1D specialization of
`flatCoord`). -/
@[expose] noncomputable def flatCoord1D {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (d : ℕ) : MvPowerSeries D ℂ :=
  oscIntegral1DCoeff ℏ theta r d P f 1

lemma flatCoord1D_def {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (d : ℕ) :
    flatCoord1D ℏ theta r P f d = oscIntegral1DCoeff ℏ theta r d P f 1 :=
  rfl

/-- Agreement of `flatCoord` at `n = 1` with `flatCoord1D`. -/
theorem flatCoord_fin_one {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (d : ℕ) :
    flatCoord 1 (fun _ => r) ℏ theta (polyToMv1 P) (polyToMv1 f) (fun _ => d) =
      flatCoord1D ℏ theta r P f d :=
  oscIntegralCoeff_fin_one ℏ theta r d P f 1

private lemma finsupp_sum_eq_zero_imp_zero {D : Type*} {α : D →₀ ℕ}
    (h : α.sum (fun _ n => n) = 0) : α = 0 := by
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hx
  have hmem : x ∈ α.support := Finsupp.mem_support_iff.mpr hx
  have hle : α x ≤ ∑ y ∈ α.support, α y :=
    Finset.single_le_sum (fun y _ => Nat.zero_le (α y)) hmem
  change ∑ y ∈ α.support, α y = 0 at h
  omega

private lemma quadraticPerturb_coeff_eq_zero_of_gt {D : Type*}
    {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2) (m k : ℕ) (hk : 2 * m < k) :
    (P ^ m * 1).coeff k = 0 := by
  rw [mul_one]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hpow : (P ^ m).natDegree ≤ m * P.natDegree := Polynomial.natDegree_pow_le
  have hmul : m * P.natDegree ≤ m * 2 := Nat.mul_le_mul_left m hdeg
  linarith

private lemma quadraticPerturb_isPrimitiveForm {D : Type*} {ℏ : ℂ} {theta : ℝ}
    (hℏ : IsArgBranch ℏ theta) {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2)
    (hconst : ∀ k, MvPowerSeries.constantCoeff (P.coeff k) = 0) :
    IsPrimitiveForm1D ℏ theta 4 P 1 := by
  refine ⟨hconst, ?_, ?_⟩
  · intro d _ j hj
    ext α
    rw [MvPowerSeries.coeff_apply]
    unfold oscIntegral1DCoeff
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hcond
    · rcases hcond with ⟨_, hmj⟩
      by_cases hk : 2 * m < k
      · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
      · have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
        have hdiv : k / 4 ≤ m := Nat.div_le_of_le_mul (by omega)
        have hnonneg : (0 : ℤ) ≤ (m : ℤ) - (k / 4 : ℕ) :=
          Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdiv)
        linarith
    · rfl
  · intro d hd
    ext α
    rw [MvPowerSeries.coeff_apply]
    unfold oscIntegral1DCoeff
    have hterm_zero :
        ∀ m k : ℕ, (m, k) ≠ (0, 0) →
          (if k % 4 = d % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 0 then
            (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
              (dualCycleOscIntegral ℏ theta 4 d k / ℏ ^ (k / 4))
          else 0) = 0 := by
      intro m k hne
      split_ifs with hcond
      · rcases hcond with ⟨_, hmj⟩
        by_cases hk : 2 * m < k
        · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
        · exfalso
          apply hne
          have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
          have hmeq : m = k / 4 := by
            have hm_cast : (m : ℤ) = (k / 4 : ℕ) := sub_eq_zero.mp hmj
            exact Int.ofNat.inj hm_cast
          have h4m : 4 * m ≤ k := by
            rw [hmeq]
            exact Nat.mul_div_le k 4
          have hm0 : m = 0 := by linarith
          have hk0 : k = 0 := by linarith
          exact Prod.ext hm0 hk0
      · rfl
    rw [Finset.sum_eq_single 0 (fun m _ hm0 => Finset.sum_eq_zero fun k _ =>
        hterm_zero m k (fun h => hm0 (congrArg Prod.fst h)))
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
    rw [Finset.sum_eq_single 0 (fun k _ hk0 =>
        hterm_zero 0 k (fun h => hk0 (congrArg Prod.snd h)))
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
    by_cases hd0 : d = 0
    · subst hd0
      have hcond : 0 % 4 = 0 % 4 ∧ ((0 : ℕ) : ℤ) - ((0 / 4 : ℕ) : ℤ) = 0 := ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h),
        dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp
    · have hcond : ¬ (0 % 4 = d % 4 ∧ ((0 : ℕ) : ℤ) - ((0 / 4 : ℕ) : ℤ) = 0) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hd0),
        ite_eq_right_iff.mpr (fun h => absurd h hcond), map_zero]

private lemma quadraticPerturb_sq_coeff_four {D : Type*}
    {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2) :
    (P ^ 2 * 1).coeff 4 = (P.coeff 2) ^ 2 := by
  rw [mul_one, sq, Polynomial.coeff_mul]
  have hmem : (2, 2) ∈ Finset.antidiagonal 4 := Finset.mem_antidiagonal.mpr (by omega)
  rw [Finset.sum_eq_single (2, 2) _ (fun h => absurd hmem h)]
  · ring
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hgt : 2 < a ∨ 2 < b := by
      by_cases ha : 2 < a
      · exact Or.inl ha
      · by_cases hb : 2 < b
        · exact Or.inr hb
        · exfalso
          have ha2 : a ≤ 2 := Nat.not_lt.mp ha
          have hb2 : b ≤ 2 := Nat.not_lt.mp hb
          have hne' : a ≠ 2 ∨ b ≠ 2 :=
            not_and_or.mp (fun ⟨ha_eq, hb_eq⟩ => hne (Prod.ext ha_eq hb_eq))
          dsimp only at hab
          rcases hne' with ha_ne | hb_ne
          · have := Nat.lt_of_le_of_ne ha2 ha_ne; linarith
          · have := Nat.lt_of_le_of_ne hb2 hb_ne; linarith
    rcases hgt with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hb), mul_zero]

private lemma quadraticPerturb_flatCoord_one_or_two {D : Type*} {ℏ : ℂ} {theta : ℝ}
    (hℏ : IsArgBranch ℏ theta) {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2)
    (hconst : ∀ k, MvPowerSeries.constantCoeff (P.coeff k) = 0) {d : ℕ}
    (hd : d = 1 ∨ d = 2) :
    flatCoord1D ℏ theta 4 P 1 d = P.coeff d := by
  ext α
  rw [MvPowerSeries.coeff_apply]
  unfold flatCoord1D oscIntegral1DCoeff
  have hterm_zero :
      ∀ m k : ℕ, (m, k) ≠ (1, d) →
        (if k % 4 = d % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 d k / ℏ ^ (k / 4))
        else 0) = 0 := by
    intro m k hne
    split_ifs with hcond
    · rcases hcond with ⟨hmod, hmj⟩
      by_cases hk : 2 * m < k
      · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
      · exfalso
        apply hne
        have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
        have hm1 : m = 1 := by omega
        have hkd : k = d := by omega
        exact Prod.ext hm1 hkd
    · rfl
  by_cases hsum0 : α.sum (fun _ n => n) = 0
  · have hα0 : α = 0 := finsupp_sum_eq_zero_imp_zero hsum0
    subst hα0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hconst d]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mem_range] at hm
    have hm0 : m = 0 := by omega
    exact hterm_zero m k (by simp [hm0])
  · have hm1_mem : 1 ∈ Finset.range (α.sum (fun _ n => n) + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1 (fun m _ hm1 => Finset.sum_eq_zero fun k _ =>
        hterm_zero m k (fun h => hm1 (congrArg Prod.fst h)))
      (fun h => absurd hm1_mem h)]
    by_cases hdeg_d : d ≤ (P ^ 1 * 1).natDegree
    · have hd_mem : d ∈ Finset.range ((P ^ 1 * 1).natDegree + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single d (fun k _ hkd =>
          hterm_zero 1 k (fun h => hkd (congrArg Prod.snd h)))
        (fun h => absurd hd_mem h)]
      have hcond : d % 4 = d % 4 ∧ ((1 : ℕ) : ℤ) - ((d / 4 : ℕ) : ℤ) = 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hd4 : d / 4 = 0 := by omega
      simp [hd4]
    · have hcoeff0 : (P ^ 1 * 1).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hP0 : P.coeff d = 0 := by simpa using hcoeff0
      rw [hP0, map_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact hterm_zero 1 k (by intro h; have := congrArg Prod.snd h; omega)

private lemma quadraticPerturb_flatCoord_zero {D : Type*} {ℏ : ℂ} {theta : ℝ}
    (hℏ : IsArgBranch ℏ theta) {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2)
    (hconst : ∀ k, MvPowerSeries.constantCoeff (P.coeff k) = 0) :
    flatCoord1D ℏ theta 4 P 1 0 = P.coeff 0 - ((1 / 8 : ℂ) • (P.coeff 2) ^ 2) := by
  ext α
  rw [MvPowerSeries.coeff_apply]
  unfold flatCoord1D oscIntegral1DCoeff
  have hterm_zero :
      ∀ m k : ℕ, (m, k) ≠ (1, 0) → (m, k) ≠ (2, 4) →
        (if k % 4 = 0 % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
        else 0) = 0 := by
    intro m k hne1 hne2
    split_ifs with hcond
    · rcases hcond with ⟨hmod, hmj⟩
      by_cases hk : 2 * m < k
      · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
      · exfalso
        have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
        have hq : k / 4 = 0 ∨ k / 4 = 1 := by omega
        rcases hq with hq0 | hq1
        · apply hne1
          exact Prod.ext (by omega) (by omega)
        · apply hne2
          exact Prod.ext (by omega) (by omega)
    · rfl
  have hval1 :
      (∑ k ∈ Finset.range ((P ^ 1 * 1).natDegree + 1),
        if k % 4 = 0 % 4 ∧ ((1 : ℕ) : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ 1 * 1).coeff k) / ((1 : ℕ).factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
        else 0) = MvPowerSeries.coeff α (P.coeff 0) := by
    have h0_mem : 0 ∈ Finset.range ((P ^ 1 * 1).natDegree + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0 (fun k _ hk0 =>
        hterm_zero 1 k (fun h => hk0 (congrArg Prod.snd h)) (by intro h; cases h))
      (fun h => absurd h0_mem h)]
    have hcond : 0 % 4 = 0 % 4 ∧ ((1 : ℕ) : ℤ) - ((0 / 4 : ℕ) : ℤ) = 1 := ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
      dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp
  have hval2 :
      (∑ k ∈ Finset.range ((P ^ 2 * 1).natDegree + 1),
        if k % 4 = 0 % 4 ∧ ((2 : ℕ) : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ 2 * 1).coeff k) / ((2 : ℕ).factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
        else 0) = -(1 / 8 : ℂ) * MvPowerSeries.coeff α ((P.coeff 2) ^ 2) := by
    by_cases hdeg4 : 4 ≤ (P ^ 2 * 1).natDegree
    · have h4_mem : 4 ∈ Finset.range ((P ^ 2 * 1).natDegree + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 4 (fun k _ hk4 =>
          hterm_zero 2 k (by intro h; cases h) (fun h => hk4 (congrArg Prod.snd h)))
        (fun h => absurd h4_mem h)]
      have hcond : 4 % 4 = 0 % 4 ∧ ((2 : ℕ) : ℤ) - ((4 / 4 : ℕ) : ℤ) = 1 := by decide
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), quadraticPerturb_sq_coeff_four hdeg]
      have h4split : (4 : ℕ) = 1 * 4 + 0 := rfl
      rw [h4split, dualCycleOscIntegral_pow_mul_add (by omega) hℏ 0 1 0,
        dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [Finset.prod_range_one, Nat.cast_zero, zero_add, pow_one, mul_one,
        Nat.factorial_two, Nat.cast_ofNat]
      field_simp [hℏ.1]
      ring
    · have hcoeff0 : (P ^ 2 * 1).coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [quadraticPerturb_sq_coeff_four hdeg] at hcoeff0
      rw [hcoeff0, map_zero, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact hterm_zero 2 k (by intro h; cases h)
        (by intro h; have := congrArg Prod.snd h; omega)
  let N := α.sum (fun _ n => n)
  rcases Nat.lt_trichotomy N 1 with hN0 | hN1 | hN2
  · have hN_eq0 : N = 0 := by omega
    have hα0 : α = 0 := finsupp_sum_eq_zero_imp_zero hN_eq0
    subst hα0
    simp only [map_sub, map_smul, MvPowerSeries.coeff_zero_eq_constantCoeff, hconst 0, map_pow,
      hconst 2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero,
      sub_self]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mem_range] at hm
    have hm0 : m = 0 := by omega
    exact hterm_zero m k (by simp [hm0]) (by simp [hm0])
  · have hrange2 : Finset.range (N + 1) = {0, 1} := by
      rw [hN1]
      decide
    rw [hrange2, Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0_zero :
        (∑ k ∈ Finset.range ((P ^ 0 * 1).natDegree + 1),
          if k % 4 = 0 % 4 ∧ ((0 : ℕ) : ℤ) - (k / 4 : ℕ) = 1 then
            (MvPowerSeries.coeff α ((P ^ 0 * 1).coeff k) / ((0 : ℕ).factorial : ℂ)) *
              (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
          else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => hterm_zero 0 k (by intro h; cases h) (by intro h; cases h)
    rw [h0_zero, zero_add, hval1]
    have hsq0 : MvPowerSeries.coeff α ((P.coeff 2) ^ 2) = 0 := by
      refine MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) ?_ ?_
      · rw [pow_one]
        exact hconst 2
      · change 1 + α.sum (fun _ n => n) ≤ 2
        omega
    rw [map_sub, map_smul, hsq0, smul_eq_mul, mul_zero, sub_zero]
  · have hmem1 : 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hmem2 : 2 ∈ (Finset.range (N + 1)).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    have hrest :
        (∑ m ∈ ((Finset.range (N + 1)).erase 1).erase 2,
          ∑ k ∈ Finset.range ((P ^ m * 1).natDegree + 1),
            if k % 4 = 0 % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 1 then
              (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      exact hterm_zero m k (fun h => hm.2.1 (congrArg Prod.fst h))
        (fun h => hm.1 (congrArg Prod.fst h))
    rw [hrest, add_zero, hval1, hval2, map_sub, map_smul, smul_eq_mul]
    ring

/-- Universal unfolding perturbation `y_2 x^2 + y_1 x + y_0` of the quartic `W_0 = x^4`
(`Example 3.3`). -/
@[expose] noncomputable def quarticPerturbY : Polynomial (MvPowerSeries (Fin 3) ℂ) :=
  Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
    Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
    Polynomial.C (MvPowerSeries.X 0)

lemma quarticPerturbY_def :
    quarticPerturbY =
      Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
        Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
        Polynomial.C (MvPowerSeries.X 0) :=
  rfl

/-- Quartic unfolding rewritten in flat coordinates `t_2 x^2 + t_1 x + t_0 + t_2^2 / 8`
(`Example 3.3`). -/
@[expose] noncomputable def quarticPerturbT : Polynomial (MvPowerSeries (Fin 3) ℂ) :=
  Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
    Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
    Polynomial.C (MvPowerSeries.X 0 + ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2))

lemma quarticPerturbT_def :
    quarticPerturbT =
      Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
        Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
        Polynomial.C (MvPowerSeries.X 0 + ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2)) :=
  rfl

private lemma quarticPerturbY_natDegree_le : quarticPerturbY.natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp only [quarticPerturbY, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp at * <;> omega

private lemma quarticPerturbT_natDegree_le : quarticPerturbT.natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp only [quarticPerturbT, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp at * <;> omega

private lemma quarticPerturbY_coeff_zero : quarticPerturbY.coeff 0 = MvPowerSeries.X 0 := by
  simp [quarticPerturbY, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma quarticPerturbY_coeff_one : quarticPerturbY.coeff 1 = MvPowerSeries.X 1 := by
  simp [quarticPerturbY, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]

private lemma quarticPerturbY_coeff_two : quarticPerturbY.coeff 2 = MvPowerSeries.X 2 := by
  simp [quarticPerturbY, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private lemma quarticPerturbY_const (k : ℕ) :
    MvPowerSeries.constantCoeff (quarticPerturbY.coeff k) = 0 := by
  simp only [quarticPerturbY, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp

private lemma quarticPerturbT_coeff_zero :
    quarticPerturbT.coeff 0 = MvPowerSeries.X 0 + ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2) := by
  simp [quarticPerturbT, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma quarticPerturbT_coeff_one : quarticPerturbT.coeff 1 = MvPowerSeries.X 1 := by
  simp [quarticPerturbT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]

private lemma quarticPerturbT_coeff_two : quarticPerturbT.coeff 2 = MvPowerSeries.X 2 := by
  simp [quarticPerturbT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private lemma quarticPerturbT_const (k : ℕ) :
    MvPowerSeries.constantCoeff (quarticPerturbT.coeff k) = 0 := by
  simp only [quarticPerturbT, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp

/-- For the quartic unfolding `W = x^4 + y_2 x^2 + y_1 x + y_0`, the standard volume form `dx`
is already a primitive form (`Example 3.3`). -/
theorem quarticPerturbY_isPrimitiveForm {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm1D ℏ theta 4 quarticPerturbY 1 :=
  quadraticPerturb_isPrimitiveForm hℏ quarticPerturbY_natDegree_le quarticPerturbY_const

/-- Zeroth flat coordinate `t_0 = y_0 - y_2^2 / 8` for the quartic unfolding (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbY_zero {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    flatCoord1D ℏ theta 4 quarticPerturbY 1 0 =
      MvPowerSeries.X 0 - ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2) := by
  rw [quadraticPerturb_flatCoord_zero hℏ quarticPerturbY_natDegree_le quarticPerturbY_const,
    quarticPerturbY_coeff_zero, quarticPerturbY_coeff_two]

/-- First flat coordinate `t_1 = y_1` for the quartic unfolding (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbY_one {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    flatCoord1D ℏ theta 4 quarticPerturbY 1 1 = MvPowerSeries.X 1 := by
  rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbY_natDegree_le quarticPerturbY_const
    (Or.inl rfl), quarticPerturbY_coeff_one]

/-- Second flat coordinate `t_2 = y_2` for the quartic unfolding (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbY_two {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    flatCoord1D ℏ theta 4 quarticPerturbY 1 2 = MvPowerSeries.X 2 := by
  rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbY_natDegree_le quarticPerturbY_const
    (Or.inr rfl), quarticPerturbY_coeff_two]

/-- In flat coordinates `W_t = x^4 + t_2 x^2 + t_1 x + t_0 + t_2^2 / 8`, `dx` remains a
primitive form (`Example 3.3`). -/
theorem quarticPerturbT_isPrimitiveForm {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm1D ℏ theta 4 quarticPerturbT 1 :=
  quadraticPerturb_isPrimitiveForm hℏ quarticPerturbT_natDegree_le quarticPerturbT_const

/-- Flat-coordinate expansion `∫_{Ξ_d} e^{W_t / ℏ} dx = δ_{0, d} + t_d ℏ^{-1} + O(ℏ^{-2})`
for all `d ∈ {0, 1, 2}` (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbT {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta)
    (d : ℕ) (hd : d < 3) :
    flatCoord1D ℏ theta 4 quarticPerturbT 1 d = MvPowerSeries.X ⟨d, hd⟩ := by
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · rw [quadraticPerturb_flatCoord_zero hℏ quarticPerturbT_natDegree_le quarticPerturbT_const,
      quarticPerturbT_coeff_zero, quarticPerturbT_coeff_two]
    abel
  · rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbT_natDegree_le quarticPerturbT_const
      (Or.inl rfl), quarticPerturbT_coeff_one]
    rfl
  · rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbT_natDegree_le quarticPerturbT_const
      (Or.inr rfl), quarticPerturbT_coeff_two]
    rfl

end Papers.arxiv_2203_02423
