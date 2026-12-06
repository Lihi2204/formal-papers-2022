module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
   "Partial Dyck paths with Air Pockets", arXiv:2202.10205 (v1),
   https://arxiv.org/abs/2202.10205. Original paper copyright (c) 2022
   Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2202_10205.Defs
public import Papers.arxiv_2202_10205.QuadraticKernel

/-!
# Right-to-Left Partial Dyck Paths with Air Pockets: Bivariate Kernel and Closed Forms

Closed-form generating series, bivariate functional equations, reverse-kernel cancellation, and
total-sum divergence for right-to-left partial Dyck paths with air pockets following Section 3 of
Helmut Prodinger, *Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v1`).

## Main declarations

* `rtlBottomSeries_zero_eq`, `one_add_rtlBottomSeries_zero`,
  `rtlPartialAirPocketSeries_zero_eq_airPocketRootSub`, `rtlPartialAirPocketSeries_zero_eq_ltr`,
  `X_mul_rtlBottomSeries_of_pos`, `rtlTopSeries_eq_closed`: formal power series closed forms for
  $a_k(z)$, $b_k(z)$, and right-to-left partial paths in `R⟦X⟧`.
* `one_add_coe_rtlBottomSeries_zero`, `coe_rtlBottomSeries_zero_eq_div`,
  `coe_rtlBottomSeries_of_pos`, `coe_rtlPartialAirPocketSeries_of_pos`: Laurent series closed forms
  in `K⸨X⸩`.
* `rtlBivarA`, `rtlBivarB`, `X_mul_rtlBivarA`, `X_mul_one_sub_X_mul_rtlBivarB`,
  `rtlBivarB_kernel_eq`: bivariate power series $A(u, z), B(u, z) \in (R[\![X]\!])[\![X]\!]$ and
  kernel equation.
* `rtlLaurentU`, `rtlLaurentZ`, `rtlLaurentBivarA`, `rtlLaurentBivarB`, `rtlLaurentBivarA_eq`,
  `rtlLaurentBivarB_eq_elim`, `rtlLaurentBivarB_eq_rational`, `rtlLaurentBivarB_eq_factored`,
  `rtlLaurentBivarB_eq_canceled`, `rtlLaurentBivarB_eq_closed_s1`,
  `rtlLaurentBivarB_eq_closed_s1_s2`, `rtlLaurentBivarB_eq_closed_s2`: bivariate Laurent equations
  and bad-factor cancellation over `LaurentSeries (K⸨X⸩)`.
* `exists_rtlAirPocketDyckPath_one_or_two`, `infinite_sigma_rtlAirPocketDyckPath_one`,
  `infinite_sigma_rtlAirPocketDyckPath_two`, `not_summable_rtlBottomSeries`,
  `not_summable_rtlBottomSeries_rat`: reachability of every height in `1` or `2` steps, infinitude
  at fixed positive small lengths, and non-summability of $\sum_{k \ge 0} b_k$ in the
  coefficientwise product topology.

## Source correspondence

* `main.tex`, Section 3 (line 259):
  `rtlPartialAirPocketSeries_zero_eq_ltr`.
* `main.tex`, Section 3 (lines 327–363): `rtlBivarA`, `rtlBivarB`,
  `X_mul_rtlBivarA`, `X_mul_one_sub_X_mul_rtlBivarB`, `rtlBivarB_kernel_eq`,
  `rtlLaurentBivarA_eq`, `rtlLaurentBivarB_eq_A`, `rtlLaurentBivarB_eq_elim`,
  `rtlLaurentBivarB_eq_rational`, `rtlLaurentBivarB_eq_factored`, `rtlLaurentBivarB_eq_canceled`,
  `rtlLaurentBivarB_eq_closed_s1`, `rtlLaurentBivarB_eq_closed_s1_s2`,
  `rtlLaurentBivarB_eq_closed_s2`.
* `main.tex`, Section 3 (lines 351–379):
  `rtlBottomSeries_zero_eq`, `one_add_rtlBottomSeries_zero`,
  `rtlPartialAirPocketSeries_zero_eq_airPocketRootSub`, `X_mul_rtlBottomSeries_of_pos`,
  `rtlTopSeries_eq_closed`, `one_add_coe_rtlBottomSeries_zero`, `coe_rtlBottomSeries_zero_eq_div`,
  `coe_rtlBottomSeries_of_pos`, `coe_rtlPartialAirPocketSeries_of_pos`,
  `exists_rtlAirPocketDyckPath_one_or_two`, `infinite_sigma_rtlAirPocketDyckPath_one`,
  `infinite_sigma_rtlAirPocketDyckPath_two`, `not_summable_rtlBottomSeries`,
  `not_summable_rtlBottomSeries_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_10205

open scoped PowerSeries LaurentSeries

/-! ### 1. Closed-form generating series for the right-to-left model -/

section RtlZeroEquiv

/-- Enumeration of right-to-left air-pocket paths returning to height `0` agrees with the
left-to-right model (`rtlPartialAirPocketSeries R 0 = partialAirPocketSeries R 0`). -/
theorem rtlPartialAirPocketSeries_zero_eq_ltr (R : Type*) [Semiring R] :
    rtlPartialAirPocketSeries R 0 = partialAirPocketSeries R 0 := by
  ext n
  rw [coeff_rtlPartialAirPocketSeries, coeff_partialAirPocketSeries, rtlPartialCount_def,
    partialAirPocketCount_def, Fintype.card_congr (rtlReverseEquivZero n)]

end RtlZeroEquiv

section RtlRecursionUniqueness

private lemma coeff_zero_X_mul {S : Type*} [Semiring S] (f : S⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma rtl_series_unique {R : Type*} [Semiring R] {a₁ b₁ a₂ b₂ : ℕ → R⟦X⟧}
    (hb₁0 : ∀ k, PowerSeries.coeff 0 (b₁ k) = 0)
    (ha₁ : ∀ k, a₁ k = (if k = 0 then 1 else 0) + PowerSeries.X * b₁ (k + 1))
    (hb₁ : ∀ k, b₁ k = PowerSeries.X * b₁ (k + 1) + PowerSeries.X * ∑ j ∈ Finset.range k, a₁ j)
    (hb₂0 : ∀ k, PowerSeries.coeff 0 (b₂ k) = 0)
    (ha₂ : ∀ k, a₂ k = (if k = 0 then 1 else 0) + PowerSeries.X * b₂ (k + 1))
    (hb₂ : ∀ k, b₂ k = PowerSeries.X * b₂ (k + 1) + PowerSeries.X * ∑ j ∈ Finset.range k, a₂ j) :
    (∀ k, a₁ k = a₂ k) ∧ (∀ k, b₁ k = b₂ k) := by
  have hcoeff : ∀ n k, PowerSeries.coeff n (a₁ k) = PowerSeries.coeff n (a₂ k) ∧
      PowerSeries.coeff n (b₁ k) = PowerSeries.coeff n (b₂ k) := by
    intro n; induction n with
    | zero =>
      intro k; refine ⟨?_, (hb₁0 k).trans (hb₂0 k).symm⟩
      rw [ha₁ k, ha₂ k, map_add, map_add, coeff_zero_X_mul, coeff_zero_X_mul]
    | succ n ih =>
      intro k
      have ha_eq : PowerSeries.coeff (n + 1) (a₁ k) = PowerSeries.coeff (n + 1) (a₂ k) := by
        rw [ha₁ k, ha₂ k, map_add, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, (ih (k + 1)).2]
      refine ⟨ha_eq, ?_⟩
      rw [hb₁ k, hb₂ k, map_add, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, map_sum, map_sum, (ih (k + 1)).2]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (ih j).1)
  exact ⟨fun k ↦ PowerSeries.ext fun n ↦ (hcoeff n k).1,
    fun k ↦ PowerSeries.ext fun n ↦ (hcoeff n k).2⟩

private noncomputable def rtlCandQuot (R : Type*) [CommRing R] [Invertible (2 : R)] : R⟦X⟧ :=
  airPocketRootSub R * (airPocketRootSub R - 1 + PowerSeries.X)

private lemma X_mul_rtlCandQuot (R : Type*) [CommRing R] [Invertible (2 : R)] :
    PowerSeries.X * rtlCandQuot R = airPocketRootSub R - 1 := by
  dsimp only [rtlCandQuot]; linear_combination airPocketRootSub_quadratic R

private lemma coeff_zero_rtlCandQuot (R : Type*) [CommRing R] [Invertible (2 : R)] :
    PowerSeries.coeff 0 (rtlCandQuot R) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp only [rtlCandQuot]; simp

private noncomputable def rtlCandA (R : Type*) [CommRing R] [Invertible (2 : R)] (k : ℕ) : R⟦X⟧ :=
  (if k = 0 then 1 else 0) + (airPocketRootSub R - 1) * (airPocketRootSub R) ^ k

private noncomputable def rtlCandB (R : Type*) [CommRing R] [Invertible (2 : R)] : ℕ → R⟦X⟧
  | 0 => airPocketRootSub R - 1
  | k + 1 => rtlCandQuot R * (airPocketRootSub R) ^ k

private lemma sum_range_rtlCandA (R : Type*) [CommRing R] [Invertible (2 : R)] (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), rtlCandA R j = (airPocketRootSub R) ^ (m + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]; dsimp only [rtlCandA]
    simp only [↓reduceIte, pow_zero, mul_one]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; dsimp only [rtlCandA]
    rw [ite_eq_right (Nat.succ_ne_zero m), zero_add]; ring

private lemma rtl_series_eq_cand (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (∀ k, rtlTopSeries R k = rtlCandA R k) ∧ (∀ k, rtlBottomSeries R k = rtlCandB R k) := by
  refine rtl_series_unique
    (fun k ↦ by rw [coeff_rtlBottomSeries, rtlBottomCount_zero, Nat.cast_zero])
    (rtlTopSeries_eq R) (rtlBottomSeries_eq R) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
  · cases k with
    | zero =>
      dsimp only [rtlCandB]
      rw [map_sub, coeff_zero_airPocketRootSub, PowerSeries.coeff_zero_one, sub_self]
    | succ k =>
      dsimp only [rtlCandB]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_rtlCandQuot, zero_mul]
  · dsimp only [rtlCandA, rtlCandB]; rw [← mul_assoc, X_mul_rtlCandQuot]
  · cases k with
    | zero =>
      dsimp only [rtlCandB]
      rw [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero, mul_one,
        X_mul_rtlCandQuot]
    | succ m =>
      rw [sum_range_rtlCandA]; dsimp only [rtlCandB, rtlCandQuot]
      have hq := X_mul_rtlCandQuot R; dsimp only [rtlCandQuot] at hq
      linear_combination -(airPocketRootSub R) ^ (m + 1) * hq

end RtlRecursionUniqueness

section RtlPowerSeriesClosedForms

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Boundary closed form $b_0(z) = s_2(z) - 1$ in `R⟦X⟧`. -/
theorem rtlBottomSeries_zero_eq : rtlBottomSeries R 0 = airPocketRootSub R - 1 :=
  (rtl_series_eq_cand R).2 0

/-- Boundary closed form $1 + b_0(z) = s_2(z)$ in `R⟦X⟧`. -/
theorem one_add_rtlBottomSeries_zero : 1 + rtlBottomSeries R 0 = airPocketRootSub R := by
  rw [rtlBottomSeries_zero_eq]; ring

/-- At height `0`, the right-to-left partial path generating series equals `airPocketRootSub R`. -/
theorem rtlPartialAirPocketSeries_zero_eq_airPocketRootSub :
    rtlPartialAirPocketSeries R 0 = airPocketRootSub R := by
  rw [rtlPartialAirPocketSeries_zero, one_add_rtlBottomSeries_zero]

/-- Explicit division-free closed form for `rtlBottomSeries R (k + 1)` in `R⟦X⟧`. -/
theorem rtlBottomSeries_succ_eq (k : ℕ) :
    rtlBottomSeries R (k + 1) =
      airPocketRootSub R * (airPocketRootSub R - 1 + PowerSeries.X) * (airPocketRootSub R) ^ k :=
  (rtl_series_eq_cand R).2 (k + 1)

/-- Cleared-denominator closed form $z b_k(z) = (s_2(z) - 1) s_2(z)^{k - 1}$ in `R⟦X⟧`
for `1 ≤ k`. -/
theorem X_mul_rtlBottomSeries_of_pos {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.X * rtlBottomSeries R k =
      (airPocketRootSub R - 1) * (airPocketRootSub R) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, rtlBottomSeries_succ_eq]
  have hq := X_mul_rtlCandQuot R; dsimp only [rtlCandQuot] at hq
  linear_combination (airPocketRootSub R) ^ m * hq

/-- Closed form $a_k(z) = [k = 0] + (s_2(z) - 1) s_2(z)^k$ for the top-layer series in `R⟦X⟧`. -/
theorem rtlTopSeries_eq_closed (k : ℕ) :
    rtlTopSeries R k =
      (if k = 0 then 1 else 0) + (airPocketRootSub R - 1) * (airPocketRootSub R) ^ k :=
  (rtl_series_eq_cand R).1 k

/-- Closed form $a_0(z) = s_2(z)$ for the top-layer series at height `0` in `R⟦X⟧`. -/
theorem rtlTopSeries_zero_eq : rtlTopSeries R 0 = airPocketRootSub R := by
  rw [rtlTopSeries_eq_closed]; simp

/-- Closed form $a_k(z) = (s_2(z) - 1) s_2(z)^k$ for the top-layer series at positive heights
`1 ≤ k` in `R⟦X⟧`. -/
theorem rtlTopSeries_of_pos {k : ℕ} (hk : 1 ≤ k) :
    rtlTopSeries R k = (airPocketRootSub R - 1) * (airPocketRootSub R) ^ k := by
  rw [rtlTopSeries_eq_closed, ite_eq_right (by omega), zero_add]

end RtlPowerSeriesClosedForms

section RtlLaurentClosedForms

variable {K : Type*} [Field K] [CharZero K]

/-- Laurent-series boundary identity $1 + b_0(z) = s_2(z)$ in `K⸨X⸩`. -/
theorem one_add_coe_rtlBottomSeries_zero :
    1 + ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) = airPocketLaurentRootSub K := by
  rw [← PowerSeries.coe_one, ← PowerSeries.coe_add, one_add_rtlBottomSeries_zero,
    coe_airPocketRootSub]

/-- Laurent-series boundary identity $b_0(z) = z / (s_1(z) - 1)$ in `K⸨X⸩`. -/
theorem coe_rtlBottomSeries_zero_eq_div :
    ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) = laurentZ K / (airPocketLaurentRootAdd K - 1) := by
  rw [laurentZ_div_airPocketLaurentRootAdd_sub_one, rtlBottomSeries_zero_eq,
    PowerSeries.coe_sub, PowerSeries.coe_one, coe_airPocketRootSub]

/-- Laurent-series closed form $b_k(z) = \frac{s_2(z) - 1}{z} s_2(z)^{k - 1}$ in `K⸨X⸩`
for `1 ≤ k`. -/
theorem coe_rtlBottomSeries_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ((rtlBottomSeries K k : K⟦X⟧) : K⸨X⸩) =
      ((airPocketLaurentRootSub K - 1) / laurentZ K) * (airPocketLaurentRootSub K) ^ (k - 1) := by
  have hmul := congrArg (HahnSeries.ofPowerSeries ℤ K) (X_mul_rtlBottomSeries_of_pos K hk)
  simp only [map_mul, map_sub, map_one, map_pow] at hmul
  change laurentZ K * ((rtlBottomSeries K k : K⟦X⟧) : K⸨X⸩) =
    (((airPocketRootSub K : K⟦X⟧) : K⸨X⸩) - 1) *
      (((airPocketRootSub K : K⟦X⟧) : K⸨X⸩)) ^ (k - 1) at hmul
  rw [coe_airPocketRootSub] at hmul
  rw [div_mul_eq_mul_div, eq_div_iff (laurentZ_ne_zero K), mul_comm]
  exact hmul

/-- Laurent-series closed form $\frac{s_2(z) - 1}{z} s_2(z)^{k - 1}$ in `K⸨X⸩` for all
right-to-left partial air-pocket paths ending at height `k ≥ 1`. -/
theorem coe_rtlPartialAirPocketSeries_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ((rtlPartialAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      ((airPocketLaurentRootSub K - 1) / laurentZ K) * (airPocketLaurentRootSub K) ^ (k - 1) := by
  rw [rtlPartialAirPocketSeries_of_pos K hk, coe_rtlBottomSeries_of_pos hk]

end RtlLaurentClosedForms

/-! ### 2. Bivariate generating functions and reverse-kernel cancellation -/

section AbstractFieldAlgebra

variable {F : Type*} [Field F]

private lemma field_rootAdd_quadratic {z s₁ s₂ : F}
    (hs : z * (s₁ + s₂) = 1 + z - z ^ 2) (hm : z * (s₁ * s₂) = 1) :
    z * s₁ ^ 2 - (1 + z - z ^ 2) * s₁ + 1 = 0 := by
  linear_combination s₁ * hs - hm

private lemma field_bivarA_eq {u z A B b₀ : F} (hu : u ≠ 0)
    (h : u * A = u + z * (B - b₀)) : A = 1 + (z / u) * (B - b₀) := by
  field_simp [hu]; linear_combination h

private lemma field_bivarB_eq_A {u z A B b₀ : F} (hu : u ≠ 0)
    (h1u : 1 - u ≠ 0) (h : u * (1 - u) * B = z * (1 - u) * (B - b₀) + z * u ^ 2 * A) :
    B = (z / u) * (B - b₀) + (z * u / (1 - u)) * A := by
  field_simp [hu, h1u]; linear_combination h

private lemma field_bivarB_eq_elim {u z A B b₀ : F} (hu : u ≠ 0)
    (h1u : 1 - u ≠ 0) (hA : A = 1 + (z / u) * (B - b₀))
    (hB : B = (z / u) * (B - b₀) + (z * u / (1 - u)) * A) :
    B = (z / u) * (B - b₀) + z * u / (1 - u) + z ^ 2 / (1 - u) * (B - b₀) := by
  conv_lhs => rw [hB]
  rw [hA]; field_simp [hu, h1u]; ring

private lemma field_bivarB_eq_canceled {u z s₁ s₂ b₀ B : F}
    (hs₁ : s₁ ≠ 0) (hker : z - z * u + z ^ 2 * u - u + u ^ 2 ≠ 0)
    (hden : u * s₁ - z * s₁ + z ^ 2 * s₁ - s₁ + 1 ≠ 0) (hb₀ : b₀ = s₂ - 1)
    (hmul : z * (s₁ * s₂) = 1) (hq1 : z * s₁ ^ 2 - (1 + z - z ^ 2) * s₁ + 1 = 0)
    (hB : B = z * (b₀ - b₀ * u - u ^ 2 + z * b₀ * u) / (z - z * u + z ^ 2 * u - u + u ^ 2)) :
    B = z * (-u * s₁ - b₀ * s₁ + b₀ * s₁ * z - 1) / (u * s₁ - z * s₁ + z ^ 2 * s₁ - s₁ + 1) := by
  rw [hB, div_eq_div_iff hker hden, hb₀]
  have hd : u * s₁ - z * s₁ + z ^ 2 * s₁ - s₁ + 1 = s₁ * (u - z * s₁) := by linear_combination hq1
  have hc : z * (-u * s₁ - (s₂ - 1) * s₁ + (s₂ - 1) * s₁ * z - 1) =
      s₁ * (-z * u + z * s₁ - 1) := by linear_combination (z - 1) * hmul - hq1
  have hs1b : s₁ * (z - z * u + z ^ 2 * u - u + u ^ 2) = (u * s₁ - 1) * (u - z * s₁) := by
    linear_combination u * hq1
  have hs1a : s₁ * (z * ((s₂ - 1) - (s₂ - 1) * u - u ^ 2 + z * (s₂ - 1) * u)) =
      (u * s₁ - 1) * (-z * u + z * s₁ - 1) := by
    linear_combination (1 - u + z * u) * hmul - u * hq1
  apply mul_left_cancel₀ hs₁
  calc
    s₁ * (z * ((s₂ - 1) - (s₂ - 1) * u - u ^ 2 + z * (s₂ - 1) * u) *
        (u * s₁ - z * s₁ + z ^ 2 * s₁ - s₁ + 1)) =
        (s₁ * (z * ((s₂ - 1) - (s₂ - 1) * u - u ^ 2 + z * (s₂ - 1) * u))) *
          (u * s₁ - z * s₁ + z ^ 2 * s₁ - s₁ + 1) := by ring
    _ = (u * s₁ - 1) * (-z * u + z * s₁ - 1) * (s₁ * (u - z * s₁)) := by rw [hs1a, hd]
    _ = (s₁ * (-z * u + z * s₁ - 1)) * ((u * s₁ - 1) * (u - z * s₁)) := by ring
    _ = (z * (-u * s₁ - (s₂ - 1) * s₁ + (s₂ - 1) * s₁ * z - 1)) *
          (s₁ * (z - z * u + z ^ 2 * u - u + u ^ 2)) := by rw [← hc, ← hs1b]
    _ = s₁ * (z * (-u * s₁ - (s₂ - 1) * s₁ + (s₂ - 1) * s₁ * z - 1) *
          (z - z * u + z ^ 2 * u - u + u ^ 2)) := by ring

private lemma field_bivarB_eq_closed_s2 {u z s₂ b₀ B : F}
    (hz : z ≠ 0) (hs₂ : s₂ ≠ 0) (h1s2u : 1 - s₂ * u ≠ 0)
    (hker : z - z * u + z ^ 2 * u - u + u ^ 2 ≠ 0) (hb₀ : b₀ = s₂ - 1)
    (hq2 : z * s₂ ^ 2 - (1 + z - z ^ 2) * s₂ + 1 = 0)
    (hB : B = z * (b₀ - b₀ * u - u ^ 2 + z * b₀ * u) / (z - z * u + z ^ 2 * u - u + u ^ 2)) :
    B = -z + (s₂ - 1) / (z * s₂ * (1 - s₂ * u)) := by
  have hden := mul_ne_zero (mul_ne_zero hz hs₂) h1s2u
  have hrhs : -z + (s₂ - 1) / (z * s₂ * (1 - s₂ * u)) =
      (s₂ - 1 + z * s₂ * u) / (1 - s₂ * u) := by
    rw [add_div' _ _ _ hden, div_eq_div_iff hden h1s2u]
    linear_combination -(1 - s₂ * u) * hq2
  rw [hB, hb₀, hrhs, div_eq_div_iff hker h1s2u]
  linear_combination -(u + (z - 1) * u ^ 2) * hq2

private lemma field_bivarB_eq_closed_s1_s2 {u z s₁ s₂ B : F}
    (hz : z ≠ 0) (hs₂ : s₂ ≠ 0) (hs₁1 : s₁ - 1 ≠ 0) (h1s2u : 1 - s₂ * u ≠ 0)
    (hb0 : s₂ - 1 = z / (s₁ - 1))
    (hB : B = -z + (s₂ - 1) / (z * s₂ * (1 - s₂ * u))) :
    B = -z + 1 / (s₂ * (s₁ - 1) * (1 - s₂ * u)) := by
  rw [hB, hb0]; congr 1; field_simp [hz, hs₂, hs₁1, h1s2u]

private lemma field_bivarB_eq_closed_s1 {u z s₁ s₂ B : F}
    (hz : z ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₁1 : s₁ - 1 ≠ 0) (h1s2u : 1 - s₂ * u ≠ 0)
    (hmul : z * (s₁ * s₂) = 1)
    (hB : B = -z + 1 / (s₂ * (s₁ - 1) * (1 - s₂ * u))) :
    B = -z + (z * s₁) / ((s₁ - 1) * (1 - u / (z * s₁))) := by
  rw [hB]; congr 1
  have hudiv : u / (z * s₁) = s₂ * u := by
    rw [div_eq_iff (mul_ne_zero hz hs₁)]; linear_combination -u * hmul
  rw [hudiv, eq_comm,
    div_eq_div_iff (mul_ne_zero hs₁1 h1s2u) (mul_ne_zero (mul_ne_zero hs₂ hs₁1) h1s2u)]
  linear_combination (s₁ - 1) * (1 - s₂ * u) * hmul

end AbstractFieldAlgebra

section RtlBivarPowerSeries

/-- Bivariate formal power series $A(u, z) = \sum_{k \ge 0} a_k(z) u^k \in (R[\![X]\!])[\![X]\!]$
for the right-to-left top layer. -/
noncomputable def rtlBivarA (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ := PowerSeries.mk (rtlTopSeries R)
/-- Definitional expansion of `rtlBivarA`. -/
theorem rtlBivarA_def (R : Type*) [Semiring R] :
    rtlBivarA R = PowerSeries.mk (rtlTopSeries R) := rfl
/-- Coefficient of $u^k$ in `rtlBivarA`. -/
@[simp, grind =] theorem coeff_rtlBivarA (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (rtlBivarA R) = rtlTopSeries R k := PowerSeries.coeff_mk k _

/-- Bivariate formal power series $B(u, z) = \sum_{k \ge 0} b_k(z) u^k \in (R[\![X]\!])[\![X]\!]$
for the right-to-left bottom layer. -/
noncomputable def rtlBivarB (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (rtlBottomSeries R)
/-- Definitional expansion of `rtlBivarB`. -/
theorem rtlBivarB_def (R : Type*) [Semiring R] :
    rtlBivarB R = PowerSeries.mk (rtlBottomSeries R) := rfl
/-- Coefficient of $u^k$ in `rtlBivarB`. -/
@[simp, grind =] theorem coeff_rtlBivarB (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (rtlBivarB R) = rtlBottomSeries R k := PowerSeries.coeff_mk k _
/-- Constant coefficient ($u = 0$) of `rtlBivarB`. -/
@[simp, grind =] theorem constantCoeff_rtlBivarB (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (rtlBivarB R) = rtlBottomSeries R 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rtlBivarB]

variable (R : Type*) [CommRing R]

/-- Cleared-denominator bivariate top-layer equation $u A(u) = u + z(B(u) - b_0)$ in
`(R⟦X⟧)⟦X⟧`. -/
theorem X_mul_rtlBivarA :
    PowerSeries.X * rtlBivarA R =
      PowerSeries.X +
        PowerSeries.C PowerSeries.X * (rtlBivarB R - PowerSeries.C (rtlBottomSeries R 0)) := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, map_add, PowerSeries.coeff_zero_X, zero_add, PowerSeries.coeff_C_mul,
      map_sub, coeff_rtlBivarB, PowerSeries.coeff_zero_C, sub_self, mul_zero]
  | succ m =>
    have hm : (m + 1 = 1) ↔ (m = 0) := by omega
    rw [PowerSeries.coeff_succ_X_mul, coeff_rtlBivarA, map_add, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, map_sub, coeff_rtlBivarB, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero, rtlTopSeries_eq]
    simp only [hm]

/-- Cleared-denominator bivariate bottom-layer equation
$u(1 - u) B(u) = z(1 - u)(B(u) - b_0) + z u^2 A(u)$ in `(R⟦X⟧)⟦X⟧`. -/
theorem X_mul_one_sub_X_mul_rtlBivarB :
    PowerSeries.X * (1 - PowerSeries.X) * rtlBivarB R =
      PowerSeries.C PowerSeries.X * (1 - PowerSeries.X) *
          (rtlBivarB R - PowerSeries.C (rtlBottomSeries R 0)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X ^ 2 * rtlBivarA R := by
  let S : (R⟦X⟧)⟦X⟧ := PowerSeries.mk fun k ↦ ∑ j ∈ Finset.range k, rtlTopSeries R j
  have hS : (1 - PowerSeries.X) * S = PowerSeries.X * rtlBivarA R := by
    rw [one_sub_mul]
    refine PowerSeries.ext fun k ↦ ?_
    cases k with
    | zero =>
      rw [map_sub, PowerSeries.coeff_mk, Finset.range_zero, Finset.sum_empty, coeff_zero_X_mul,
        coeff_zero_X_mul, sub_zero]
    | succ m =>
      rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_X_mul, coeff_rtlBivarA, Finset.sum_range_succ, add_sub_cancel_left]
  have hB : PowerSeries.X * rtlBivarB R =
      PowerSeries.C PowerSeries.X * (rtlBivarB R - PowerSeries.C (rtlBottomSeries R 0)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * S := by
    rw [mul_comm (PowerSeries.C PowerSeries.X) PowerSeries.X, mul_assoc]
    refine PowerSeries.ext fun k ↦ ?_
    cases k with
    | zero =>
      rw [coeff_zero_X_mul, map_add, PowerSeries.coeff_C_mul, map_sub, coeff_rtlBivarB,
        PowerSeries.coeff_zero_C, sub_self, mul_zero, coeff_zero_X_mul, add_zero]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_rtlBivarB, map_add, PowerSeries.coeff_C_mul,
        map_sub, coeff_rtlBivarB, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m),
        sub_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        rtlBottomSeries_eq]
  linear_combination (1 - PowerSeries.X) * hB + PowerSeries.C PowerSeries.X * PowerSeries.X * hS

/-- Bivariate reverse-kernel equation
$(z - z u + z^2 u - u + u^2) B(u) = z(b_0 - b_0 u - u^2 + z b_0 u)$ in `(R⟦X⟧)⟦X⟧`. -/
theorem rtlBivarB_kernel_eq :
    (PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X +
        PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X - PowerSeries.X +
        PowerSeries.X ^ 2) * rtlBivarB R =
      PowerSeries.C PowerSeries.X *
        (PowerSeries.C (rtlBottomSeries R 0) -
          PowerSeries.C (rtlBottomSeries R 0) * PowerSeries.X - PowerSeries.X ^ 2 +
          PowerSeries.C (PowerSeries.X * rtlBottomSeries R 0) * PowerSeries.X) := by
  rw [map_pow, map_mul]
  linear_combination -X_mul_one_sub_X_mul_rtlBivarB R -
    PowerSeries.C PowerSeries.X * PowerSeries.X * X_mul_rtlBivarA R

end RtlBivarPowerSeries

section RtlBivarLaurentDefs

variable (K : Type*) [Semiring K]

/-- The outer Laurent indeterminate $u = X \in (K(\!(X)\!))(\!(X)\!)$ tracking ending height. -/
noncomputable def rtlLaurentU : LaurentSeries (K⸨X⸩) := HahnSeries.single 1 1
/-- Definitional expansion of `rtlLaurentU`. -/
theorem rtlLaurentU_def : rtlLaurentU K = HahnSeries.single 1 1 := rfl

/-- The inner Laurent indeterminate $z \in (K(\!(X)\!))(\!(X)\!)$ embedded as a constant series
in $u$. -/
noncomputable def rtlLaurentZ : LaurentSeries (K⸨X⸩) := HahnSeries.C (laurentZ K)
/-- Definitional expansion of `rtlLaurentZ`. -/
theorem rtlLaurentZ_def : rtlLaurentZ K = HahnSeries.C (laurentZ K) := rfl

/-- Embedding of the right-to-left top-layer bivariate series $A(u, z)$ into
`LaurentSeries (K⸨X⸩)`. -/
noncomputable def rtlLaurentBivarA : LaurentSeries (K⸨X⸩) :=
  ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (rtlBivarA K) : (K⸨X⸩)⟦X⟧) :
    LaurentSeries (K⸨X⸩))
/-- Definitional expansion of `rtlLaurentBivarA`. -/
theorem rtlLaurentBivarA_def : rtlLaurentBivarA K =
    ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (rtlBivarA K) : (K⸨X⸩)⟦X⟧) :
      LaurentSeries (K⸨X⸩)) := rfl

/-- Embedding of the right-to-left bottom-layer bivariate series $B(u, z)$ into
`LaurentSeries (K⸨X⸩)`. -/
noncomputable def rtlLaurentBivarB : LaurentSeries (K⸨X⸩) :=
  ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (rtlBivarB K) : (K⸨X⸩)⟦X⟧) :
    LaurentSeries (K⸨X⸩))
/-- Definitional expansion of `rtlLaurentBivarB`. -/
theorem rtlLaurentBivarB_def : rtlLaurentBivarB K =
    ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (rtlBivarB K) : (K⸨X⸩)⟦X⟧) :
      LaurentSeries (K⸨X⸩)) := rfl

/-- Nonnegative degree-`k` coefficient of `rtlLaurentBivarA`. -/
@[simp, grind =] theorem coeff_natCast_rtlLaurentBivarA (k : ℕ) :
    (rtlLaurentBivarA K).coeff (k : ℤ) = ((rtlTopSeries K k : K⟦X⟧) : K⸨X⸩) := by
  rw [rtlLaurentBivarA_def, PowerSeries.coeff_coe, PowerSeries.coeff_map, coeff_rtlBivarA]; rfl
/-- Nonnegative degree-`k` coefficient of `rtlLaurentBivarB`. -/
@[simp, grind =] theorem coeff_natCast_rtlLaurentBivarB (k : ℕ) :
    (rtlLaurentBivarB K).coeff (k : ℤ) = ((rtlBottomSeries K k : K⟦X⟧) : K⸨X⸩) := by
  rw [rtlLaurentBivarB_def, PowerSeries.coeff_coe, PowerSeries.coeff_map, coeff_rtlBivarB]; rfl

private noncomputable def toRtlLaurentHom : (K⟦X⟧)⟦X⟧ →+* LaurentSeries (K⸨X⸩) :=
  (HahnSeries.ofPowerSeries ℤ (K⸨X⸩)).comp (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
private lemma toRtlLaurentHom_X : toRtlLaurentHom K PowerSeries.X = rtlLaurentU K := by
  change HahnSeries.ofPowerSeries ℤ (K⸨X⸩)
      (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) PowerSeries.X) = rtlLaurentU K
  rw [PowerSeries.map_X, rtlLaurentU_def]; exact PowerSeries.coe_X
private lemma toRtlLaurentHom_C (f : K⟦X⟧) :
    toRtlLaurentHom K (PowerSeries.C f) = HahnSeries.C ((f : K⟦X⟧) : K⸨X⸩) := by
  change HahnSeries.ofPowerSeries ℤ (K⸨X⸩)
      (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (PowerSeries.C f)) =
    HahnSeries.C ((f : K⟦X⟧) : K⸨X⸩)
  rw [PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
private lemma toRtlLaurentHom_rtlBivarA :
    toRtlLaurentHom K (rtlBivarA K) = rtlLaurentBivarA K := rfl
private lemma toRtlLaurentHom_rtlBivarB :
    toRtlLaurentHom K (rtlBivarB K) = rtlLaurentBivarB K := rfl
end RtlBivarLaurentDefs

section RtlBivarLaurentNeZero

private lemma coeff_one_C {R : Type*} [Semiring R] (r : R) :
    (HahnSeries.C (Γ := ℤ) r).coeff (1 : ℤ) = 0 := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne one_ne_zero]

private lemma C_ne_zero_of_ne_zero {K : Type*} [Semiring K] {c : K⸨X⸩} (hc : c ≠ 0) :
    (HahnSeries.C (Γ := ℤ) c) ≠ 0 := by
  intro h
  have h0 := congrArg (fun F : LaurentSeries (K⸨X⸩) ↦ F.coeff (0 : ℤ)) h
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
  exact hc h0

/-- `rtlLaurentU K` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentU_ne_zero {K : Type*} [Semiring K] [Nontrivial K] : rtlLaurentU K ≠ 0 := by
  intro h
  have hc := congrArg (fun F : LaurentSeries (K⸨X⸩) ↦ F.coeff (1 : ℤ)) h
  rw [rtlLaurentU_def, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

/-- `rtlLaurentZ K` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentZ_ne_zero {K : Type*} [Semiring K] [Nontrivial K] : rtlLaurentZ K ≠ 0 := by
  rw [rtlLaurentZ_def]; exact C_ne_zero_of_ne_zero (laurentZ_ne_zero K)

variable {K : Type*} [Ring K] [Nontrivial K]

private lemma rtlLaurentU_sub_C_ne_zero (c : K⸨X⸩) : rtlLaurentU K - HahnSeries.C c ≠ 0 := by
  intro h
  have hc := congrArg (fun F : LaurentSeries (K⸨X⸩) ↦ F.coeff (1 : ℤ)) h
  rw [HahnSeries.coeff_sub, rtlLaurentU_def, HahnSeries.coeff_single_same, coeff_one_C,
    sub_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

private lemma one_sub_C_mul_rtlLaurentU_ne_zero (c : K⸨X⸩) :
    1 - HahnSeries.C c * rtlLaurentU K ≠ 0 := by
  intro h
  have hc := congrArg (fun F : LaurentSeries (K⸨X⸩) ↦ F.coeff (0 : ℤ)) h
  have hmul : (HahnSeries.C c * rtlLaurentU K).coeff (0 : ℤ) = 0 := by
    rw [rtlLaurentU_def, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_of_ne zero_ne_one, smul_zero]
  rw [HahnSeries.coeff_sub, hmul, sub_zero, ← HahnSeries.single_zero_one,
    HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

/-- `1 - rtlLaurentU K` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_rtlLaurentU_ne_zero : 1 - rtlLaurentU K ≠ 0 := by
  rw [← one_mul (rtlLaurentU K), ← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_one]
  exact one_sub_C_mul_rtlLaurentU_ne_zero (1 : K⸨X⸩)

end RtlBivarLaurentNeZero

section RtlBivarLaurentCommRing

variable {K : Type*} [CommRing K]

private lemma rtlLaurent_mul_A :
    rtlLaurentU K * rtlLaurentBivarA K =
      rtlLaurentU K +
        rtlLaurentZ K *
          (rtlLaurentBivarB K - HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩)) := by
  let φ := toRtlLaurentHom K
  have h := congrArg φ (X_mul_rtlBivarA K)
  rw [φ.map_mul, φ.map_add, φ.map_mul, φ.map_sub] at h
  dsimp only [φ] at h
  rwa [toRtlLaurentHom_X, toRtlLaurentHom_C, toRtlLaurentHom_C, toRtlLaurentHom_rtlBivarA,
    toRtlLaurentHom_rtlBivarB, ← laurentZ_def, ← rtlLaurentZ_def] at h

private lemma rtlLaurent_mul_B :
    rtlLaurentU K * (1 - rtlLaurentU K) * rtlLaurentBivarB K =
      rtlLaurentZ K * (1 - rtlLaurentU K) *
          (rtlLaurentBivarB K - HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩)) +
        rtlLaurentZ K * (rtlLaurentU K) ^ 2 * rtlLaurentBivarA K := by
  let φ := toRtlLaurentHom K
  have h := congrArg φ (X_mul_one_sub_X_mul_rtlBivarB K)
  rw [φ.map_mul, φ.map_mul, φ.map_sub, φ.map_one, φ.map_add, φ.map_mul, φ.map_mul, φ.map_sub,
    φ.map_one, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_pow] at h
  dsimp only [φ] at h
  rwa [toRtlLaurentHom_X, toRtlLaurentHom_C, toRtlLaurentHom_C, toRtlLaurentHom_rtlBivarA,
    toRtlLaurentHom_rtlBivarB, ← laurentZ_def, ← rtlLaurentZ_def] at h

private lemma rtlLaurent_kernel_mul_B :
    (rtlLaurentZ K - rtlLaurentZ K * rtlLaurentU K + (rtlLaurentZ K) ^ 2 * rtlLaurentU K -
        rtlLaurentU K + (rtlLaurentU K) ^ 2) * rtlLaurentBivarB K =
      rtlLaurentZ K *
        (HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) -
          HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) * rtlLaurentU K -
          (rtlLaurentU K) ^ 2 +
          rtlLaurentZ K * HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) * rtlLaurentU K) := by
  let φ := toRtlLaurentHom K
  have h := congrArg φ (rtlBivarB_kernel_eq K)
  rw [φ.map_mul, φ.map_add, φ.map_sub, φ.map_add, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_pow,
    φ.map_mul, φ.map_add, φ.map_sub, φ.map_sub, φ.map_mul, φ.map_pow, φ.map_mul] at h
  dsimp only [φ] at h
  rwa [toRtlLaurentHom_X, toRtlLaurentHom_C, toRtlLaurentHom_C, toRtlLaurentHom_C,
    toRtlLaurentHom_C, toRtlLaurentHom_rtlBivarB, PowerSeries.coe_pow, PowerSeries.coe_mul,
    (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_pow, (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_mul,
    ← laurentZ_def, ← rtlLaurentZ_def] at h

end RtlBivarLaurentCommRing

section RtlBivarLaurent

variable {K : Type*} [Field K] [CharZero K]

/-- The singular root factor `u - s₁⁻¹` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentU_sub_inv_rootAdd_ne_zero :
    rtlLaurentU K - (HahnSeries.C (airPocketLaurentRootAdd K))⁻¹ ≠ 0 := by
  rw [← map_inv₀ (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩))]; exact rtlLaurentU_sub_C_ne_zero _

/-- The regular root factor `u - s₂⁻¹` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentU_sub_inv_rootSub_ne_zero :
    rtlLaurentU K - (HahnSeries.C (airPocketLaurentRootSub K))⁻¹ ≠ 0 := by
  rw [← map_inv₀ (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩))]; exact rtlLaurentU_sub_C_ne_zero _

/-- The reverse quadratic kernel `z - z * u + z ^ 2 * u - u + u ^ 2` is nonzero in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurent_reverse_kernel_ne_zero :
    rtlLaurentZ K - rtlLaurentZ K * rtlLaurentU K + (rtlLaurentZ K) ^ 2 * rtlLaurentU K -
      rtlLaurentU K + (rtlLaurentU K) ^ 2 ≠ 0 := by
  rw [rtlLaurentZ_def, airPocketLaurent_bivariate_reverse_kernel_factorization]
  exact mul_ne_zero rtlLaurentU_sub_inv_rootAdd_ne_zero rtlLaurentU_sub_inv_rootSub_ne_zero

/-- The reduced denominator `u * s₁ - z * s₁ + z ^ 2 * s₁ - s₁ + 1` after dividing out the bad
factor `u - s₁⁻¹` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurent_canceled_denom_ne_zero :
    rtlLaurentU K * HahnSeries.C (airPocketLaurentRootAdd K) -
      rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K) +
      (rtlLaurentZ K) ^ 2 * HahnSeries.C (airPocketLaurentRootAdd K) -
      HahnSeries.C (airPocketLaurentRootAdd K) + 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun F : LaurentSeries (K⸨X⸩) ↦ F.coeff (1 : ℤ)) h
  have h1 : (rtlLaurentU K * HahnSeries.C (airPocketLaurentRootAdd K)).coeff (1 : ℤ) =
      airPocketLaurentRootAdd K := by
    rw [mul_comm, rtlLaurentU_def, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_same, smul_eq_mul, mul_one]
  have h2 : (rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K)).coeff (1 : ℤ) = 0 := by
    rw [rtlLaurentZ_def, ← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_mul]; exact coeff_one_C _
  have h3 : ((rtlLaurentZ K) ^ 2 * HahnSeries.C (airPocketLaurentRootAdd K)).coeff (1 : ℤ) = 0 := by
    rw [rtlLaurentZ_def, ← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_pow,
      ← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_mul]; exact coeff_one_C _
  have h4 : (1 : LaurentSeries (K⸨X⸩)).coeff (1 : ℤ) = 0 := by
    rw [← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_one]; exact coeff_one_C _
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    h1, h2, h3, coeff_one_C, h4, sub_zero, add_zero, sub_zero, add_zero,
    HahnSeries.coeff_zero] at hc
  exact airPocketLaurentRootAdd_ne_zero K hc

/-- `HahnSeries.C (airPocketLaurentRootAdd K)` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurent_rootAdd_ne_zero :
    (HahnSeries.C (airPocketLaurentRootAdd K) : LaurentSeries (K⸨X⸩)) ≠ 0 :=
  C_ne_zero_of_ne_zero (airPocketLaurentRootAdd_ne_zero K)

/-- `HahnSeries.C (airPocketLaurentRootSub K)` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurent_rootSub_ne_zero :
    (HahnSeries.C (airPocketLaurentRootSub K) : LaurentSeries (K⸨X⸩)) ≠ 0 :=
  C_ne_zero_of_ne_zero (airPocketLaurentRootSub_ne_zero K)

/-- `HahnSeries.C (airPocketLaurentRootAdd K) - 1` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurent_rootAdd_sub_one_ne_zero :
    (HahnSeries.C (airPocketLaurentRootAdd K) : LaurentSeries (K⸨X⸩)) - 1 ≠ 0 := by
  rw [← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_one,
    ← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_sub]
  exact C_ne_zero_of_ne_zero (airPocketLaurentRootAdd_sub_one_ne_zero K)

/-- `1 - u / (z * s₁)` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_rtlLaurentU_div_Z_mul_rootAdd_ne_zero :
    1 - rtlLaurentU K / (rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K)) ≠ 0 := by
  have heq : rtlLaurentU K / (rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K)) =
      HahnSeries.C ((laurentZ K * airPocketLaurentRootAdd K)⁻¹) * rtlLaurentU K := by
    rw [div_eq_mul_inv, mul_comm, rtlLaurentZ_def, ← (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_mul,
      ← map_inv₀ (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩))]
  rw [heq]; exact one_sub_C_mul_rtlLaurentU_ne_zero _

/-- `1 - s₂ * u` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_rootSub_mul_rtlLaurentU_ne_zero :
    1 - HahnSeries.C (airPocketLaurentRootSub K) * rtlLaurentU K ≠ 0 :=
  one_sub_C_mul_rtlLaurentU_ne_zero _

end RtlBivarLaurent

section RtlBivarLaurentField

variable {K : Type*} [Field K]

/-- Bivariate top-layer functional equation $A(u) = 1 + \frac{z}{u}(B(u) - b_0)$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarA_eq :
    rtlLaurentBivarA K =
      1 + (rtlLaurentZ K / rtlLaurentU K) *
        (rtlLaurentBivarB K - HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩)) :=
  field_bivarA_eq rtlLaurentU_ne_zero rtlLaurent_mul_A

/-- Bivariate bottom-layer functional equation
$B(u) = \frac{z}{u}(B(u) - b_0) + \frac{z u}{1 - u} A(u)$ in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_A :
    rtlLaurentBivarB K =
      (rtlLaurentZ K / rtlLaurentU K) *
          (rtlLaurentBivarB K - HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩)) +
        (rtlLaurentZ K * rtlLaurentU K / (1 - rtlLaurentU K)) * rtlLaurentBivarA K :=
  field_bivarB_eq_A rtlLaurentU_ne_zero one_sub_rtlLaurentU_ne_zero rtlLaurent_mul_B

/-- Eliminated bivariate equation
$B(u) = \frac{z}{u}(B(u) - b_0) + \frac{z u}{1 - u} + \frac{z^2}{1 - u}(B(u) - b_0)$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_elim :
    rtlLaurentBivarB K =
      (rtlLaurentZ K / rtlLaurentU K) *
          (rtlLaurentBivarB K - HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩)) +
        rtlLaurentZ K * rtlLaurentU K / (1 - rtlLaurentU K) +
        (rtlLaurentZ K) ^ 2 / (1 - rtlLaurentU K) *
          (rtlLaurentBivarB K - HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩)) :=
  field_bivarB_eq_elim rtlLaurentU_ne_zero one_sub_rtlLaurentU_ne_zero rtlLaurentBivarA_eq
    rtlLaurentBivarB_eq_A

end RtlBivarLaurentField

section RtlBivarLaurentKernel

variable {K : Type*} [Field K] [CharZero K]

/-- Rational kernel solution
$B(u) = \frac{z(b_0 - b_0 u - u^2 + z b_0 u)}{z - z u + z^2 u - u + u^2}$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_rational :
    rtlLaurentBivarB K =
      rtlLaurentZ K *
          (HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) -
            HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) * rtlLaurentU K -
            (rtlLaurentU K) ^ 2 +
            rtlLaurentZ K * HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) *
              rtlLaurentU K) /
        (rtlLaurentZ K - rtlLaurentZ K * rtlLaurentU K +
          (rtlLaurentZ K) ^ 2 * rtlLaurentU K - rtlLaurentU K + (rtlLaurentU K) ^ 2) := by
  rw [eq_div_iff rtlLaurent_reverse_kernel_ne_zero, mul_comm]; exact rtlLaurent_kernel_mul_B

/-- Rational kernel solution with denominator factored as $(u - s_1^{-1})(u - s_2^{-1})$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_factored :
    rtlLaurentBivarB K =
      rtlLaurentZ K *
          (HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) -
            HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) * rtlLaurentU K -
            (rtlLaurentU K) ^ 2 +
            rtlLaurentZ K * HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) *
              rtlLaurentU K) /
        ((rtlLaurentU K - (HahnSeries.C (airPocketLaurentRootAdd K))⁻¹) *
          (rtlLaurentU K - (HahnSeries.C (airPocketLaurentRootSub K))⁻¹)) := by
  rw [rtlLaurentBivarB_eq_rational]; congr 1; rw [rtlLaurentZ_def]
  exact airPocketLaurent_bivariate_reverse_kernel_factorization (rtlLaurentU K)

private lemma rtlLaurent_vieta_sum :
    rtlLaurentZ K *
        (HahnSeries.C (airPocketLaurentRootAdd K) + HahnSeries.C (airPocketLaurentRootSub K)) =
      1 + rtlLaurentZ K - (rtlLaurentZ K) ^ 2 := by
  let C := HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)
  have h := airPocketLaurentRootAdd_add_sub K
  rw [eq_div_iff (laurentZ_ne_zero K), mul_comm] at h
  have hc := congrArg C h
  rw [C.map_mul, C.map_add, C.map_sub, C.map_add, C.map_one, C.map_pow] at hc
  dsimp only [C] at hc; rwa [← rtlLaurentZ_def] at hc

private lemma rtlLaurent_vieta_mul :
    rtlLaurentZ K *
        (HahnSeries.C (airPocketLaurentRootAdd K) * HahnSeries.C (airPocketLaurentRootSub K)) =
      1 := by
  let C := HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)
  have h := airPocketLaurentRootAdd_mul_sub K
  rw [eq_div_iff (laurentZ_ne_zero K), mul_comm] at h
  have hc := congrArg C h
  rw [C.map_mul, C.map_mul, C.map_one] at hc
  dsimp only [C] at hc; rwa [← rtlLaurentZ_def] at hc

private lemma rtlLaurent_rootSub_quadratic :
    rtlLaurentZ K * (HahnSeries.C (airPocketLaurentRootSub K)) ^ 2 -
      (1 + rtlLaurentZ K - (rtlLaurentZ K) ^ 2) * HahnSeries.C (airPocketLaurentRootSub K) +
      1 = 0 := by
  let ψ := (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).comp (HahnSeries.ofPowerSeries ℤ K)
  have h := congrArg ψ (airPocketRootSub_quadratic K)
  rw [ψ.map_add, ψ.map_sub, ψ.map_mul, ψ.map_pow, ψ.map_mul, ψ.map_sub, ψ.map_add, ψ.map_one,
    ψ.map_pow, ψ.map_zero] at h
  dsimp only [ψ, RingHom.comp_apply] at h
  rwa [coe_airPocketRootSub, ← laurentZ_def, ← rtlLaurentZ_def] at h

private lemma rtlLaurent_rootAdd_quadratic :
    rtlLaurentZ K * (HahnSeries.C (airPocketLaurentRootAdd K)) ^ 2 -
      (1 + rtlLaurentZ K - (rtlLaurentZ K) ^ 2) * HahnSeries.C (airPocketLaurentRootAdd K) +
      1 = 0 :=
  field_rootAdd_quadratic rtlLaurent_vieta_sum rtlLaurent_vieta_mul

private lemma rtlLaurent_b0_eq :
    HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) =
      (HahnSeries.C (airPocketLaurentRootSub K) : LaurentSeries (K⸨X⸩)) - 1 := by
  rw [rtlBottomSeries_zero_eq, PowerSeries.coe_sub, PowerSeries.coe_one, coe_airPocketRootSub,
    (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_sub, (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)).map_one]

/-- Reduced rational form
$B(u) = \frac{z(-u s_1 - b_0 s_1 + b_0 s_1 z - 1)}{u s_1 - z s_1 + z^2 s_1 - s_1 + 1}$ after
dividing out the singular factor $u - s_1^{-1}$ in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_canceled :
    rtlLaurentBivarB K =
      rtlLaurentZ K *
          (-rtlLaurentU K * HahnSeries.C (airPocketLaurentRootAdd K) -
            HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) *
              HahnSeries.C (airPocketLaurentRootAdd K) +
            HahnSeries.C ((rtlBottomSeries K 0 : K⟦X⟧) : K⸨X⸩) *
              HahnSeries.C (airPocketLaurentRootAdd K) * rtlLaurentZ K - 1) /
        (rtlLaurentU K * HahnSeries.C (airPocketLaurentRootAdd K) -
          rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K) +
          (rtlLaurentZ K) ^ 2 * HahnSeries.C (airPocketLaurentRootAdd K) -
          HahnSeries.C (airPocketLaurentRootAdd K) + 1) :=
  field_bivarB_eq_canceled rtlLaurent_rootAdd_ne_zero rtlLaurent_reverse_kernel_ne_zero
    rtlLaurent_canceled_denom_ne_zero rtlLaurent_b0_eq rtlLaurent_vieta_mul
    rtlLaurent_rootAdd_quadratic rtlLaurentBivarB_eq_rational

/-- Closed form $B(u) = -z + \frac{s_2 - 1}{z s_2 (1 - s_2 u)}$ in terms of $s_2$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_closed_s2 :
    rtlLaurentBivarB K =
      -rtlLaurentZ K +
        (HahnSeries.C (airPocketLaurentRootSub K) - 1) /
          (rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootSub K) *
            (1 - HahnSeries.C (airPocketLaurentRootSub K) * rtlLaurentU K)) :=
  field_bivarB_eq_closed_s2 rtlLaurentZ_ne_zero rtlLaurent_rootSub_ne_zero
    one_sub_rootSub_mul_rtlLaurentU_ne_zero rtlLaurent_reverse_kernel_ne_zero rtlLaurent_b0_eq
    rtlLaurent_rootSub_quadratic rtlLaurentBivarB_eq_rational

/-- Closed form $B(u) = -z + \frac{1}{s_2 (s_1 - 1)(1 - s_2 u)}$ in `LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_closed_s1_s2 :
    rtlLaurentBivarB K =
      -rtlLaurentZ K +
        1 /
          (HahnSeries.C (airPocketLaurentRootSub K) *
            (HahnSeries.C (airPocketLaurentRootAdd K) - 1) *
            (1 - HahnSeries.C (airPocketLaurentRootSub K) * rtlLaurentU K)) := by
  refine field_bivarB_eq_closed_s1_s2 rtlLaurentZ_ne_zero rtlLaurent_rootSub_ne_zero
    rtlLaurent_rootAdd_sub_one_ne_zero one_sub_rootSub_mul_rtlLaurentU_ne_zero ?_
    rtlLaurentBivarB_eq_closed_s2
  let C := HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)
  have hc := congrArg C (laurentZ_div_airPocketLaurentRootAdd_sub_one K).symm
  rw [C.map_sub, C.map_one, map_div₀ C, C.map_sub, C.map_one] at hc
  dsimp only [C] at hc; rwa [← rtlLaurentZ_def] at hc

/-- Closed form $B(u) = -z + \frac{z s_1}{(s_1 - 1)(1 - \frac{u}{z s_1})}$ in terms of $s_1$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem rtlLaurentBivarB_eq_closed_s1 :
    rtlLaurentBivarB K =
      -rtlLaurentZ K +
        (rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K)) /
          ((HahnSeries.C (airPocketLaurentRootAdd K) - 1) *
            (1 - rtlLaurentU K /
              (rtlLaurentZ K * HahnSeries.C (airPocketLaurentRootAdd K)))) :=
  field_bivarB_eq_closed_s1 rtlLaurentZ_ne_zero rtlLaurent_rootAdd_ne_zero
    rtlLaurent_rootSub_ne_zero rtlLaurent_rootAdd_sub_one_ne_zero
    one_sub_rootSub_mul_rtlLaurentU_ne_zero rtlLaurent_vieta_mul rtlLaurentBivarB_eq_closed_s1_s2

end RtlBivarLaurentKernel

/-! ### 3. Reachability in 1 or 2 steps and divergence of the sum over levels -/

section RtlDivergence

/-- Canonical `1`-step right-to-left air-pocket path `[.up k]` reaching height `k ≥ 1`. -/
def rtlOneStepPath {k : ℕ} (hk : 1 ≤ k) : RtlAirPocketDyckPath 1 k where
  steps := [.up ⟨k, hk⟩]
  length_steps := rfl
  evalHeight_steps := congrArg some (zero_add k)
  no_adj_up := .singleton _

/-- Definitional step list of `rtlOneStepPath`. -/
@[simp, grind =]
theorem rtlOneStepPath_steps {k : ℕ} (hk : 1 ≤ k) :
    (rtlOneStepPath hk).steps = [.up ⟨k, hk⟩] := rfl

/-- Canonical `2`-step right-to-left air-pocket path `[.up (k + 1), .down]` reaching any height
`k : ℕ`. -/
def rtlTwoStepPath (k : ℕ) : RtlAirPocketDyckPath 2 k where
  steps := [.up ⟨k + 1, k.succ_pos⟩, .down]
  length_steps := rfl
  evalHeight_steps := by
    change (if 1 ≤ 0 + (k + 1) then some (0 + (k + 1) - 1) else none) = some k
    rw [zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_le_succ (Nat.zero_le k)) h),
      Nat.add_sub_cancel]
  no_adj_up := by simp

/-- Definitional step list of `rtlTwoStepPath`. -/
@[simp, grind =]
theorem rtlTwoStepPath_steps (k : ℕ) :
    (rtlTwoStepPath k).steps = [.up ⟨k + 1, k.succ_pos⟩, .down] := rfl

/-- Every positive height `k ≥ 1` is reachable in `1` step in the right-to-left model. -/
theorem nonempty_rtlAirPocketDyckPath_one_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (RtlAirPocketDyckPath 1 k) := ⟨rtlOneStepPath hk⟩

/-- Every height `k : ℕ` is reachable in `2` steps in the right-to-left model. -/
theorem nonempty_rtlAirPocketDyckPath_two (k : ℕ) :
    Nonempty (RtlAirPocketDyckPath 2 k) := ⟨rtlTwoStepPath k⟩

/-- Every state `k : ℕ` can be reached in `1` or `2` steps in the right-to-left model. -/
theorem exists_rtlAirPocketDyckPath_one_or_two (k : ℕ) :
    Nonempty (RtlAirPocketDyckPath 1 k) ∨ Nonempty (RtlAirPocketDyckPath 2 k) := by
  cases k with
  | zero => exact Or.inr (nonempty_rtlAirPocketDyckPath_two 0)
  | succ m => exact Or.inl (nonempty_rtlAirPocketDyckPath_one_of_pos m.succ_pos)

/-- Infinitely many `(k, p)` pairs of length-`1` right-to-left partial air-pocket paths exist
across ending heights `k : ℕ` (in contrast to `Fintype ((k : ℕ) × AirPocketDyckPath n k)`). -/
theorem infinite_sigma_rtlAirPocketDyckPath_one :
    Infinite ((k : ℕ) × RtlAirPocketDyckPath 1 k) :=
  Infinite.of_injective
    (fun m : ℕ ↦ (⟨m + 1, rtlOneStepPath m.succ_pos⟩ : (k : ℕ) × RtlAirPocketDyckPath 1 k))
    (fun _ _ h ↦ Nat.succ.inj (congrArg Sigma.fst h))

/-- Infinitely many `(k, p)` pairs of length-`2` right-to-left partial air-pocket paths exist
across ending heights `k : ℕ`. -/
theorem infinite_sigma_rtlAirPocketDyckPath_two :
    Infinite ((k : ℕ) × RtlAirPocketDyckPath 2 k) :=
  Infinite.of_injective
    (fun k : ℕ ↦ (⟨k, rtlTwoStepPath k⟩ : (k : ℕ) × RtlAirPocketDyckPath 2 k))
    (fun _ _ h ↦ congrArg Sigma.fst h)

open scoped PowerSeries.WithPiTopology

/-- Over any nontrivial Hausdorff topological ring `R`, the family `k ↦ rtlBottomSeries R k` is not
summable in `R⟦X⟧` equipped with the coefficientwise product topology, since `[X^1] b_{k+1} = 1`
does not tend to `0` as `k → ∞`. -/
theorem not_summable_rtlBottomSeries_of_ring (R : Type*) [Ring R] [Nontrivial R]
    [TopologicalSpace R] [IsTopologicalAddGroup R] [T2Space R] :
    ¬ Summable (fun k : ℕ ↦ rtlBottomSeries R k) := by
  intro hs
  have hc1 : Summable (fun k : ℕ ↦ PowerSeries.coeff 1 (rtlBottomSeries R k)) :=
    ((PowerSeries.WithPiTopology.summable_iff_summable_coeff R).mp hs) 1
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ PowerSeries.coeff 1 (rtlBottomSeries R (k + 1)))
      Filter.atTop (nhds (0 : R)) :=
    hc1.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have ht1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : R)) Filter.atTop (nhds (0 : R)) := by
    simpa only [coeff_one_rtlBottomSeries_of_pos R (Nat.succ_pos _)] using ht0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht1)

/-- The level sum $\sum_{k \ge 0} b_k(z)$ is not summable in `ℤ⟦X⟧` equipped with the
coefficientwise product topology. -/
theorem not_summable_rtlBottomSeries :
    ¬ Summable (fun k : ℕ ↦ rtlBottomSeries ℤ k) :=
  not_summable_rtlBottomSeries_of_ring ℤ

/-- The level sum $\sum_{k \ge 0} b_k(z)$ is not summable in `ℚ⟦X⟧` equipped with the
coefficientwise product topology. -/
theorem not_summable_rtlBottomSeries_rat :
    ¬ Summable (fun k : ℕ ↦ rtlBottomSeries ℚ k) :=
  not_summable_rtlBottomSeries_of_ring ℚ

/-- The total partial-path series sum over levels `k : ℕ` is not summable in `ℤ⟦X⟧` equipped with
the coefficientwise product topology. -/
theorem not_summable_rtlPartialAirPocketSeries :
    ¬ Summable (fun k : ℕ ↦ rtlPartialAirPocketSeries ℤ k) := by
  intro hs
  have hc1 : Summable (fun k : ℕ ↦ PowerSeries.coeff 1 (rtlPartialAirPocketSeries ℤ k)) :=
    ((PowerSeries.WithPiTopology.summable_iff_summable_coeff ℤ).mp hs) 1
  have ht0 : Filter.Tendsto
      (fun k : ℕ ↦ PowerSeries.coeff 1 (rtlPartialAirPocketSeries ℤ (k + 1)))
      Filter.atTop (nhds (0 : ℤ)) :=
    hc1.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have ht1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℤ)) Filter.atTop (nhds (0 : ℤ)) := by
    simpa only [rtlPartialAirPocketSeries_of_pos ℤ (Nat.succ_pos _),
      coeff_one_rtlBottomSeries_of_pos ℤ (Nat.succ_pos _)] using ht0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht1)

end RtlDivergence

end Papers.arxiv_2202_10205
