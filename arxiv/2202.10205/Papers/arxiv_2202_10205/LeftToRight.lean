module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
   "Partial Dyck paths with Air Pockets", arXiv:2202.10205 (v2),
   https://arxiv.org/abs/2202.10205. Original paper copyright (c) 2022
   Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2202_10205.Defs
public import Papers.arxiv_2202_10205.QuadraticKernel

/-!
# Left-to-Right Generating Functions for Partial Dyck Paths with Air Pockets

Complete formalization of Section 2 (*Generating functions*) of Helmut Prodinger,
*Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v2`):

1. **Closed-form level generating functions**: formal power series identities
   $f_k(z) = z^k s_2(z)^k$, $g_k(z) = z^k (s_2(z)^{k+1} - s_2(z)^k)$, and
   $f_k(z) + g_k(z) = z^k s_2(z)^{k+1}$ in `R⟦X⟧` over any commutative ring `R` with
   `[Invertible (2 : R)]`, together with their Laurent-series counterparts in `K⸨X⸩` and the
   shift relation $g_k = \frac{1}{z} f_{k+1} - f_k$.
2. **Bivariate generating functions and kernel method**: the `u = 1` specializations
   `ltrSumF` ($F(1, z) = \frac{1}{1 - z s_2}$) and `ltrSumG` ($G(1, z)$), bivariate power series
   `ltrBivarF` ($F(u, z)$) and `ltrBivarG` ($G(u, z)$) in `(R⟦X⟧)⟦X⟧`, the bivariate functional
   and kernel equations, and their embedding into `LaurentSeries (K⸨X⸩)` with non-vanishing
   denominators, bad-factor $(u - s_2)$ cancellation, and partial-fraction decomposition.
3. **Total generating function and OEIS A004148 expansion**: the radical formula
   $\mathrm{TOTAL}(z) = \frac{1 - z - z^2 - \sqrt{1 - 2z - z^2 - 2z^3 + z^4}}{2z^3} =
   \frac{1}{z^2} g_0(z)$, exact counts `partialAirPocketCount n 0` for $0 \le n \le 11$, and the
   degree-`12` polynomial truncation of $f_0(z) + g_0(z)$.

## Main declarations

* `upperAirPocketSeries_eq_pow`, `lowerAirPocketSeries_eq_pow_sub`,
  `partialAirPocketSeries_eq_pow`, `upperAirPocketSeries_add_lowerAirPocketSeries_eq_pow`,
  `lowerAirPocketSeries_eq_div_X`, `coe_upperAirPocketSeries_eq`, `coe_lowerAirPocketSeries_eq`,
  `coe_partialAirPocketSeries_eq`, `coe_lowerAirPocketSeries_eq_div_laurentZ`.
* `ltrSumF`, `ltrSumG`, `ltrSumF_add_ltrSumG`, `one_sub_X_mul_airPocketRootSub_mul_ltrSumF`,
  `coe_ltrSumF_eq_one_div`.
* `ltrBivarF`, `ltrBivarG`, `ltrBivarF_eq`, `one_sub_X_mul_ltrBivarG`, `ltrBivarF_kernel_eq`.
* `bivarU`, `bivarZ`, `ofBivarPowerSeries`, `ltrLaurentBivarF`, `ltrLaurentBivarG`,
  `ltrLaurentBivarG_eq_div`, `ltrLaurentBivarF_eq_div_factored`,
  `ltrLaurentBivarF_eq_div_canceled`, `ltrLaurentBivarF_eq_partial_fraction`.
* `two_mul_laurentZ_cube_ne_zero`, `laurentZ_sq_ne_zero`, `coe_totalAirPocketSeries_eq_div`,
  `coe_totalAirPocketSeries_eq_lowerZero_div`, `partialAirPocketSeries_zero_eq_airPocketRootSub`,
  `trunc_twelve_upperAirPocketSeries_zero_add_lower`.

## Source correspondence

* `main.tex`, Section 2 (lines 186–228): `ltrSumF`, `ltrSumG`,
  `ltrBivarF`, `ltrBivarG`, `ltrBivarF_eq`, `one_sub_X_mul_ltrBivarG`, `ltrBivarF_kernel_eq`,
  `ltrLaurentBivarG_eq_div`, `ltrLaurentBivarF_eq_div_factored`,
  `ltrLaurentBivarF_eq_div_canceled`, `coe_ltrSumF_eq_one_div`,
  `ltrLaurentBivarF_eq_partial_fraction`.
* `main.tex`, Section 2 (lines 229–255):
  `upperAirPocketSeries_eq_pow`, `lowerAirPocketSeries_eq_pow_sub`,
  `lowerAirPocketSeries_eq_div_X`, `coe_lowerAirPocketSeries_eq_div_laurentZ`,
  `partialAirPocketSeries_eq_pow`, `upperAirPocketSeries_add_lowerAirPocketSeries_eq_pow`,
  `coe_upperAirPocketSeries_eq`, `coe_lowerAirPocketSeries_eq`, `coe_partialAirPocketSeries_eq`.
* `main.tex`, Section 2 (lines 238–249): `ltrSumF_add_ltrSumG`,
  `coe_totalAirPocketSeries_eq_div`, `coe_totalAirPocketSeries_eq_lowerZero_div`,
  `partialAirPocketSeries_zero_eq_airPocketRootSub`, `partialAirPocketCount_zero_zero` through
  `partialAirPocketCount_eleven_zero`, `trunc_twelve_upperAirPocketSeries_zero_add_lower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_10205

open scoped PowerSeries Polynomial LaurentSeries

/-! ### 1. Closed-form level generating functions -/

section LevelVanishing
variable (R : Type*) [Semiring R]

private lemma coeff_upperAirPocketSeries_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (upperAirPocketSeries R k) = 0 := by
  have : IsEmpty (AirPocketDyckPath n k) := isEmpty_airPocketDyckPath_of_gt h
  have hc : upperAirPocketCount n k = 0 := by
    rw [upperAirPocketCount_def]; exact Fintype.card_eq_zero
  simp [hc]

private lemma coeff_lowerAirPocketSeries_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (lowerAirPocketSeries R k) = 0 := by
  have : IsEmpty (AirPocketDyckPath n k) := isEmpty_airPocketDyckPath_of_gt h
  have hc : lowerAirPocketCount n k = 0 := by
    rw [lowerAirPocketCount_def]; exact Fintype.card_eq_zero
  simp [hc]
end LevelVanishing

section LevelShift

/-- Shift identity `X * g_k(z) = f_{k+1}(z) - X * f_k(z)` in `R⟦X⟧` (`main.tex`, line 236). -/
theorem lowerAirPocketSeries_eq_div_X (R : Type*) [Ring R] (k : ℕ) :
    PowerSeries.X * lowerAirPocketSeries R k =
      upperAirPocketSeries R (k + 1) - PowerSeries.X * upperAirPocketSeries R k :=
  eq_sub_of_add_eq' (upperAirPocketSeries_succ R k).symm

/-- Telescoping step identity `g_k(z) - g_{k+1}(z) = X * f_{k+1}(z)` in `R⟦X⟧` (`main.tex`,
line 184). -/
theorem lowerAirPocketSeries_sub_succ (R : Type*) [Ring R] (k : ℕ) :
    lowerAirPocketSeries R k - lowerAirPocketSeries R (k + 1) =
      PowerSeries.X * upperAirPocketSeries R (k + 1) := by
  ext n; cases n with
  | zero =>
    rw [map_sub, coeff_zero_lowerAirPocketSeries, coeff_zero_lowerAirPocketSeries, sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [map_sub, coeff_succ_lowerAirPocketSeries, coeff_succ_lowerAirPocketSeries,
      PowerSeries.coeff_succ_X_mul]
    by_cases hkn : k + 1 ≤ n
    · have hins : Finset.Icc (k + 1) n = insert (k + 1) (Finset.Icc (k + 2) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), add_sub_cancel_right]
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        sub_self, coeff_upperAirPocketSeries_eq_zero_of_lt R (by omega)]

/-- Laurent-series shift identity `g_k(z) = (1 / z) * f_{k+1}(z) - f_k(z)` in `K⸨X⸩`
(`main.tex`, line 236). -/
theorem coe_lowerAirPocketSeries_eq_div_laurentZ (K : Type*) [Field K] (k : ℕ) :
    ((lowerAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      (1 / laurentZ K) * ((upperAirPocketSeries K (k + 1) : K⟦X⟧) : K⸨X⸩) -
        ((upperAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) := by
  have hz := laurentZ_ne_zero K
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (lowerAirPocketSeries_eq_div_X K k)
  simp only [map_mul, map_sub, ← laurentZ_def] at h
  apply mul_left_cancel₀ hz; field_simp [hz]; linear_combination h
end LevelShift

section ClosedFormPowerSeries
variable (R : Type*) [CommRing R] [Invertible (2 : R)]

private lemma coeff_lt_add_two_pow_sub_eq_zero {d m : ℕ} (hd : d < m + 2) :
    PowerSeries.coeff d
      (PowerSeries.X ^ m * ((airPocketRootSub R) ^ (m + 1) - (airPocketRootSub R) ^ m)) = 0 := by
  let s := airPocketRootSub R
  have hU := isUnit_one_sub_X_mul_airPocketRootSub R
  have hmul : PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) * (1 - PowerSeries.X * s) =
      PowerSeries.X ^ (m + 2) * s ^ (m + 1) := by
    calc PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) * (1 - PowerSeries.X * s)
        = PowerSeries.X ^ m * s ^ m * ((s - 1) * (1 - PowerSeries.X * s)) := by ring
      _ = PowerSeries.X ^ m * s ^ m * (PowerSeries.X ^ 2 * s) := by
            rw [airPocketRootSub_sub_one_mul_one_sub_X_mul]
      _ = PowerSeries.X ^ (m + 2) * s ^ (m + 1) := by ring
  have heq : PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) =
      PowerSeries.X ^ (m + 2) * (s ^ (m + 1) * (↑(hU.unit⁻¹) : R⟦X⟧)) := by
    calc PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m)
        = PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) *
            ((1 - PowerSeries.X * s) * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [IsUnit.mul_val_inv, mul_one]
      _ = (PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) * (1 - PowerSeries.X * s)) *
            (↑(hU.unit⁻¹) : R⟦X⟧) := by ring
      _ = PowerSeries.X ^ (m + 2) * (s ^ (m + 1) * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [hmul, mul_assoc]
  rw [heq, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private lemma pow_sub_step_eq (j : ℕ) :
    PowerSeries.X ^ j * ((airPocketRootSub R) ^ (j + 1) - (airPocketRootSub R) ^ j) -
        PowerSeries.X ^ (j + 1) *
          ((airPocketRootSub R) ^ (j + 2) - (airPocketRootSub R) ^ (j + 1)) =
      PowerSeries.X * (PowerSeries.X ^ (j + 1) * (airPocketRootSub R) ^ (j + 1)) := by
  let s := airPocketRootSub R
  calc PowerSeries.X ^ j * (s ^ (j + 1) - s ^ j) -
        PowerSeries.X ^ (j + 1) * (s ^ (j + 2) - s ^ (j + 1))
      = PowerSeries.X ^ j * s ^ j * ((s - 1) * (1 - PowerSeries.X * s)) := by ring
    _ = PowerSeries.X ^ j * s ^ j * (PowerSeries.X ^ 2 * s) := by
          rw [airPocketRootSub_sub_one_mul_one_sub_X_mul]
    _ = PowerSeries.X * (PowerSeries.X ^ (j + 1) * s ^ (j + 1)) := by ring

private lemma coeff_succ_pow_sub_eq_sum_Icc (n k : ℕ) :
    PowerSeries.coeff (n + 1)
        (PowerSeries.X ^ k * ((airPocketRootSub R) ^ (k + 1) - (airPocketRootSub R) ^ k)) =
      ∑ j ∈ Finset.Icc (k + 1) n,
        PowerSeries.coeff n (PowerSeries.X ^ j * (airPocketRootSub R) ^ j) := by
  by_cases hkn : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
    induction d generalizing k with
    | zero =>
      rw [Nat.add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact coeff_lt_add_two_pow_sub_eq_zero R (by omega)
    | succ d ih =>
      have hstep := congrArg (PowerSeries.coeff (k + (d + 1) + 1)) (pow_sub_step_eq R k)
      rw [map_sub, PowerSeries.coeff_succ_X_mul] at hstep
      have hsum : Finset.Icc (k + 1) (k + (d + 1)) =
          insert (k + 1) (Finset.Icc (k + 2) (k + (d + 1))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hrew : k + (d + 1) = (k + 1) + d := by omega
      rw [hsum, Finset.sum_insert (by simp), sub_eq_iff_eq_add.mp hstep]
      congr 1; simpa only [hrew] using ih (k + 1)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact coeff_lt_add_two_pow_sub_eq_zero R (by omega)

private lemma coeff_upper_and_lower_eq_pow (n : ℕ) :
    ∀ k : ℕ,
      PowerSeries.coeff n (upperAirPocketSeries R k) =
        PowerSeries.coeff n (PowerSeries.X ^ k * (airPocketRootSub R) ^ k) ∧
      PowerSeries.coeff n (lowerAirPocketSeries R k) =
        PowerSeries.coeff n
          (PowerSeries.X ^ k * ((airPocketRootSub R) ^ (k + 1) - (airPocketRootSub R) ^ k)) := by
  induction n with
  | zero =>
    intro k; refine ⟨?_, ?_⟩
    · cases k with
      | zero => simp [upperAirPocketSeries_zero]
      | succ k =>
        rw [coeff_upperAirPocketSeries_eq_zero_of_lt R k.succ_pos,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    · rw [coeff_zero_lowerAirPocketSeries, coeff_lt_add_two_pow_sub_eq_zero R (by omega)]
  | succ n ih =>
    intro k; refine ⟨?_, ?_⟩
    · cases k with
      | zero => simp [upperAirPocketSeries_zero]
      | succ k =>
        have hsum : PowerSeries.X ^ (k + 1) * (airPocketRootSub R) ^ (k + 1) =
            PowerSeries.X * (PowerSeries.X ^ k * (airPocketRootSub R) ^ k) +
              PowerSeries.X * (PowerSeries.X ^ k *
                ((airPocketRootSub R) ^ (k + 1) - (airPocketRootSub R) ^ k)) := by ring
        rw [upperAirPocketSeries_succ, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, (ih k).1, (ih k).2, hsum, map_add,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    · rw [coeff_succ_lowerAirPocketSeries, coeff_succ_pow_sub_eq_sum_Icc]
      exact Finset.sum_congr rfl fun j _ ↦ (ih j).1

/-- Closed-form level generating series $f_k(z) = z^k s_2(z)^k$ in `R⟦X⟧` for left-to-right
upper-layer partial Dyck paths with air pockets (`main.tex`, line 252). -/
theorem upperAirPocketSeries_eq_pow (k : ℕ) :
    upperAirPocketSeries R k = PowerSeries.X ^ k * (airPocketRootSub R) ^ k := by
  ext n; exact (coeff_upper_and_lower_eq_pow R n k).1

/-- Closed-form level generating series $g_k(z) = z^k (s_2(z)^{k+1} - s_2(z)^k)$ in `R⟦X⟧` for
left-to-right lower-layer partial Dyck paths with air pockets (`main.tex`, line 252). -/
theorem lowerAirPocketSeries_eq_pow_sub (k : ℕ) :
    lowerAirPocketSeries R k =
      PowerSeries.X ^ k * ((airPocketRootSub R) ^ (k + 1) - (airPocketRootSub R) ^ k) := by
  ext n; exact (coeff_upper_and_lower_eq_pow R n k).2

/-- Closed-form level generating series $f_k(z) + g_k(z) = z^k s_2(z)^{k+1}$ in `R⟦X⟧` for
left-to-right partial Dyck paths with air pockets ending at height `k` (`main.tex`, line 254). -/
theorem partialAirPocketSeries_eq_pow (k : ℕ) :
    partialAirPocketSeries R k = PowerSeries.X ^ k * (airPocketRootSub R) ^ (k + 1) := by
  rw [← upperAirPocketSeries_add_lowerAirPocketSeries, upperAirPocketSeries_eq_pow,
    lowerAirPocketSeries_eq_pow_sub]; ring

/-- Sum of upper- and lower-layer level generating series $f_k(z) + g_k(z) = z^k s_2(z)^{k+1}$ in
`R⟦X⟧` (`main.tex`, line 254). -/
theorem upperAirPocketSeries_add_lowerAirPocketSeries_eq_pow (k : ℕ) :
    upperAirPocketSeries R k + lowerAirPocketSeries R k =
      PowerSeries.X ^ k * (airPocketRootSub R) ^ (k + 1) := by
  rw [upperAirPocketSeries_add_lowerAirPocketSeries, partialAirPocketSeries_eq_pow]

/-- At level `k = 0`, `partialAirPocketSeries R 0 = airPocketRootSub R` (`f_0 + g_0 = s_2`,
`main.tex`, line 254). -/
theorem partialAirPocketSeries_zero_eq_airPocketRootSub :
    partialAirPocketSeries R 0 = airPocketRootSub R := by
  simpa using partialAirPocketSeries_eq_pow R 0
end ClosedFormPowerSeries

section ClosedFormLaurent
variable (K : Type*) [Field K] [CharZero K]

/-- Laurent-series closed form $f_k(z) = z^k s_2(z)^k$ in `K⸨X⸩` (`main.tex`, line 252). -/
theorem coe_upperAirPocketSeries_eq (k : ℕ) :
    ((upperAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      (laurentZ K) ^ k * (airPocketLaurentRootSub K) ^ k := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (upperAirPocketSeries_eq_pow K k)
  simpa only [map_mul, map_pow, ← laurentZ_def, coe_airPocketRootSub] using h

/-- Laurent-series closed form $g_k(z) = z^k (s_2(z)^{k+1} - s_2(z)^k)$ in `K⸨X⸩` (`main.tex`,
line 252). -/
theorem coe_lowerAirPocketSeries_eq (k : ℕ) :
    ((lowerAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      (laurentZ K) ^ k *
        ((airPocketLaurentRootSub K) ^ (k + 1) - (airPocketLaurentRootSub K) ^ k) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (lowerAirPocketSeries_eq_pow_sub K k)
  simpa only [map_mul, map_sub, map_pow, ← laurentZ_def, coe_airPocketRootSub] using h

/-- Laurent-series closed form $f_k(z) + g_k(z) = z^k s_2(z)^{k+1}$ in `K⸨X⸩` (`main.tex`,
line 254). -/
theorem coe_partialAirPocketSeries_eq (k : ℕ) :
    ((partialAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      (laurentZ K) ^ k * (airPocketLaurentRootSub K) ^ (k + 1) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (partialAirPocketSeries_eq_pow K k)
  simpa only [map_mul, map_pow, ← laurentZ_def, coe_airPocketRootSub] using h

/-- Intermediate coefficient-extraction identity
$f_k(z) = -\frac{1}{s_1(z)^{k+1}} \frac{1 - s_1(z)}{1 - z s_2(z)}$ in `K⸨X⸩` (`main.tex`,
line 231). -/
theorem coe_upperAirPocketSeries_eq_neg_div_pow (k : ℕ) :
    ((upperAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      -(1 / (airPocketLaurentRootAdd K) ^ (k + 1)) *
        ((1 - airPocketLaurentRootAdd K) / (1 - laurentZ K * airPocketLaurentRootSub K)) := by
  rw [coe_upperAirPocketSeries_eq]
  have hz := laurentZ_ne_zero K; have hs1 := airPocketLaurentRootAdd_ne_zero K
  have hden := one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K
  have hprod : laurentZ K * airPocketLaurentRootSub K * airPocketLaurentRootAdd K = 1 := by
    calc laurentZ K * airPocketLaurentRootSub K * airPocketLaurentRootAdd K
        = laurentZ K * (airPocketLaurentRootAdd K * airPocketLaurentRootSub K) := by ring
      _ = laurentZ K * (1 / laurentZ K) := by rw [airPocketLaurentRootAdd_mul_sub]
      _ = 1 := mul_one_div_cancel hz
  have hk : (laurentZ K) ^ k * (airPocketLaurentRootSub K) ^ k * (airPocketLaurentRootAdd K) ^ k =
      1 := by
    calc (laurentZ K) ^ k * (airPocketLaurentRootSub K) ^ k * (airPocketLaurentRootAdd K) ^ k
        = (laurentZ K * airPocketLaurentRootSub K * airPocketLaurentRootAdd K) ^ k := by ring
      _ = 1 := by rw [hprod, one_pow]
  field_simp [hs1, hden]
  linear_combination
    (1 - laurentZ K * airPocketLaurentRootSub K) * airPocketLaurentRootAdd K * hk - hprod
end ClosedFormLaurent

/-! ### 2. Bivariate generating functions and kernel derivation -/

section SumSpecializations
variable (R : Type*) [Semiring R]

/-- Specialization $F(1, z) = \sum_{k \ge 0} f_k(z) \in R[\![X]\!]$ counting left-to-right
upper-layer partial Dyck paths with air pockets ending at arbitrary height (`main.tex`,
lines 188 and 199). -/
noncomputable def ltrSumF : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upperAirPocketSeries R k)
theorem ltrSumF_def : ltrSumF R = PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upperAirPocketSeries R k) := rfl
@[simp, grind =] theorem coeff_ltrSumF (n : ℕ) : PowerSeries.coeff n (ltrSumF R) =
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upperAirPocketSeries R k) :=
  PowerSeries.coeff_mk n _

/-- Specialization $G(1, z) = \sum_{k \ge 0} g_k(z) \in R[\![X]\!]$ counting left-to-right
lower-layer partial Dyck paths with air pockets ending at arbitrary height (`main.tex`,
lines 188 and 238). -/
noncomputable def ltrSumG : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (lowerAirPocketSeries R k)
theorem ltrSumG_def : ltrSumG R = PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (lowerAirPocketSeries R k) := rfl
@[simp, grind =] theorem coeff_ltrSumG (n : ℕ) : PowerSeries.coeff n (ltrSumG R) =
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (lowerAirPocketSeries R k) :=
  PowerSeries.coeff_mk n _

/-- Layer sum decomposition $F(1, z) + G(1, z) = \mathrm{TOTAL}(z)$ in `R⟦X⟧` (`main.tex`,
line 238). -/
theorem ltrSumF_add_ltrSumG : ltrSumF R + ltrSumG R = totalAirPocketSeries R := by
  ext n
  rw [map_add, coeff_ltrSumF, coeff_ltrSumG, ← Finset.sum_add_distrib, coeff_totalAirPocketSeries,
    totalAirPocketCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_upperAirPocketSeries, coeff_lowerAirPocketSeries, ← Nat.cast_add,
    upperAirPocketCount_add_lowerAirPocketCount]
end SumSpecializations

section SumFClosedForm

/-- Boundary relation `g_0(z) = X * (F(1, z) - 1)` in `R⟦X⟧`. -/
theorem lowerAirPocketSeries_zero_eq (R : Type*) [Ring R] :
    lowerAirPocketSeries R 0 = PowerSeries.X * (ltrSumF R - 1) := by
  ext n; cases n with
  | zero =>
    rw [coeff_zero_lowerAirPocketSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [coeff_succ_lowerAirPocketSeries, PowerSeries.coeff_succ_X_mul, map_sub, coeff_ltrSumF]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Nat.zero_add, hsplit, Finset.sum_insert (by simp), upperAirPocketSeries_zero,
      add_sub_cancel_left]

/-- Formal power series identity `(1 - X * s₂(z)) * F(1, z) = 1` in `R⟦X⟧` (`main.tex`,
line 223). -/
theorem one_sub_X_mul_airPocketRootSub_mul_ltrSumF (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (1 - PowerSeries.X * airPocketRootSub R) * ltrSumF R = 1 := by
  let w : R⟦X⟧ := PowerSeries.X * airPocketRootSub R
  have hgeom : ∀ m : ℕ, (1 - w) * (∑ k ∈ Finset.range (m + 1), w ^ k) = 1 - w ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  ext n
  let S : R⟦X⟧ := ∑ k ∈ Finset.range (n + 1), w ^ k
  have hdiff : ∀ i ≤ n, PowerSeries.coeff i (ltrSumF R - S) = 0 := by
    intro i hi; rw [map_sub, coeff_ltrSumF, map_sum]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hi)
    have hvan : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range (i + 1) →
        PowerSeries.coeff i (w ^ k) = 0 := by
      intro k _ hk
      have hik : i < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      have hwk : w ^ k = PowerSeries.X ^ k * (airPocketRootSub R) ^ k := by dsimp [w]; ring
      rw [hwk, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [← Finset.sum_subset hsub hvan, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [upperAirPocketSeries_eq_pow]; dsimp [w]; ring_nf
  have hmul0 : PowerSeries.coeff n ((1 - w) * (ltrSumF R - S)) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hdiff (n - i) (Nat.sub_le n i), mul_zero]
  have hsplit : (1 - w) * ltrSumF R = (1 - w) * S + (1 - w) * (ltrSumF R - S) := by ring
  have hwn : w ^ (n + 1) = PowerSeries.X ^ (n + 1) * (airPocketRootSub R) ^ (n + 1) := by
    dsimp [w]; ring
  change PowerSeries.coeff n ((1 - w) * ltrSumF R) = PowerSeries.coeff n 1
  rw [hsplit, map_add, hmul0, add_zero, hgeom n, map_sub, hwn,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]

/-- Laurent-series closed form $F(1, z) = \frac{1}{1 - z s_2(z)}$ in `K⸨X⸩` (`main.tex`,
line 223). -/
theorem coe_ltrSumF_eq_one_div (K : Type*) [Field K] [CharZero K] :
    ((ltrSumF K : K⟦X⟧) : K⸨X⸩) = 1 / (1 - laurentZ K * airPocketLaurentRootSub K) := by
  rw [eq_div_iff (one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K)]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (one_sub_X_mul_airPocketRootSub_mul_ltrSumF K)
  simp only [map_mul, map_sub, map_one, ← laurentZ_def, coe_airPocketRootSub] at h
  linear_combination h
end SumFClosedForm

section BivariatePowerSeries

/-- Bivariate generating series $F(u, z) = \sum_{k \ge 0} u^k f_k(z) \in (R[\![X]\!])[\![X]\!]$
for left-to-right upper-layer partial Dyck paths with air pockets (`main.tex`, line 188). -/
noncomputable def ltrBivarF (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (upperAirPocketSeries R)
theorem ltrBivarF_def (R : Type*) [Semiring R] :
    ltrBivarF R = PowerSeries.mk (upperAirPocketSeries R) := rfl
@[simp, grind =] theorem coeff_ltrBivarF (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (ltrBivarF R) = upperAirPocketSeries R k := PowerSeries.coeff_mk k _

/-- Bivariate generating series $G(u, z) = \sum_{k \ge 0} u^k g_k(z) \in (R[\![X]\!])[\![X]\!]$
for left-to-right lower-layer partial Dyck paths with air pockets (`main.tex`, line 188). -/
noncomputable def ltrBivarG (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (lowerAirPocketSeries R)
theorem ltrBivarG_def (R : Type*) [Semiring R] :
    ltrBivarG R = PowerSeries.mk (lowerAirPocketSeries R) := rfl
@[simp, grind =] theorem coeff_ltrBivarG (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (ltrBivarG R) = lowerAirPocketSeries R k := PowerSeries.coeff_mk k _

variable (R : Type*) [CommRing R]

/-- Bivariate functional equation $F(u) = 1 + z u F(u) + z u G(u)$ in `(R⟦X⟧)⟦X⟧`
(`main.tex`, line 192). -/
theorem ltrBivarF_eq :
    ltrBivarF R = 1 + PowerSeries.C PowerSeries.X * PowerSeries.X * ltrBivarF R +
      PowerSeries.C PowerSeries.X * PowerSeries.X * ltrBivarG R := by
  have hcommF : PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * ltrBivarF R =
      PowerSeries.X * (PowerSeries.C PowerSeries.X * ltrBivarF R) := by ring
  have hcommG : PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * ltrBivarG R =
      PowerSeries.X * (PowerSeries.C PowerSeries.X * ltrBivarG R) := by ring
  rw [hcommF, hcommG]; refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [coeff_ltrBivarF, upperAirPocketSeries_zero]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_ltrBivarF, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_ltrBivarF, coeff_ltrBivarG, upperAirPocketSeries_succ]

/-- Bivariate geometric-sum equation $(1 - u) G(u) = z (F(1) - F(u))$ in `(R⟦X⟧)⟦X⟧`
(`main.tex`, line 199). -/
theorem one_sub_X_mul_ltrBivarG :
    (1 - PowerSeries.X) * ltrBivarG R =
      PowerSeries.C PowerSeries.X * (PowerSeries.C (ltrSumF R) - ltrBivarF R) := by
  have hexp : (1 - PowerSeries.X) * ltrBivarG R = ltrBivarG R - PowerSeries.X * ltrBivarG R :=
    sub_mul 1 PowerSeries.X (ltrBivarG R) |>.trans (by simp)
  rw [hexp]; refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [map_sub, coeff_ltrBivarG, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ltrBivarF, upperAirPocketSeries_zero,
      lowerAirPocketSeries_zero_eq]
  | succ k =>
    rw [map_sub, coeff_ltrBivarG, PowerSeries.coeff_succ_X_mul, coeff_ltrBivarG,
      PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k),
      zero_sub, coeff_ltrBivarF, mul_neg]
    linear_combination -lowerAirPocketSeries_sub_succ R k

/-- Bivariate polynomial kernel equation
$(-z u + z u^2 + z^2 u + 1 - u) F(u) = 1 - u + z^2 F(1) u$ in `(R⟦X⟧)⟦X⟧` (`main.tex`,
lines 203 and 207). -/
theorem ltrBivarF_kernel_eq :
    (-PowerSeries.C PowerSeries.X * PowerSeries.X +
        PowerSeries.C PowerSeries.X * PowerSeries.X ^ 2 +
        PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X + 1 - PowerSeries.X) * ltrBivarF R =
      1 - PowerSeries.X + PowerSeries.C (PowerSeries.X ^ 2 * ltrSumF R) * PowerSeries.X := by
  have hF := ltrBivarF_eq R; have hG := one_sub_X_mul_ltrBivarG R
  rw [map_mul, map_pow]
  linear_combination (1 - (PowerSeries.X : (R⟦X⟧)⟦X⟧)) * hF +
    PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * hG
end BivariatePowerSeries

section BivariateLaurent

/-- Outer indeterminate $u = \mathrm{single}\;1\;1 \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$
representing level in the bivariate Laurent ring (`main.tex`, line 188). -/
noncomputable def bivarU (K : Type*) [Semiring K] : LaurentSeries (K⸨X⸩) := HahnSeries.single 1 1
theorem bivarU_def (K : Type*) [Semiring K] : bivarU K = HahnSeries.single 1 1 := rfl

/-- Inner indeterminate $z = C(\mathrm{laurentZ}\;K) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$
representing step length in the bivariate Laurent ring (`main.tex`, line 188). -/
noncomputable def bivarZ (K : Type*) [Semiring K] : LaurentSeries (K⸨X⸩) :=
  HahnSeries.C (laurentZ K)
theorem bivarZ_def (K : Type*) [Semiring K] : bivarZ K = HahnSeries.C (laurentZ K) := rfl

/-- Canonical ring homomorphism `(K⟦X⟧)⟦X⟧ →+* LaurentSeries (K⸨X⸩)` embedding bivariate formal
power series into bivariate Laurent series. -/
noncomputable def ofBivarPowerSeries (K : Type*) [Semiring K] :
    (K⟦X⟧)⟦X⟧ →+* LaurentSeries (K⸨X⸩) :=
  (HahnSeries.ofPowerSeries ℤ (K⸨X⸩)).comp (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
theorem ofBivarPowerSeries_def (K : Type*) [Semiring K] : ofBivarPowerSeries K =
    (HahnSeries.ofPowerSeries ℤ (K⸨X⸩)).comp (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)) := rfl
@[simp, grind =] theorem ofBivarPowerSeries_X (K : Type*) [Semiring K] :
    ofBivarPowerSeries K PowerSeries.X = bivarU K := by simp [ofBivarPowerSeries_def, bivarU_def]
@[simp, grind =] theorem ofBivarPowerSeries_C (K : Type*) [CommSemiring K] (f : K⟦X⟧) :
    ofBivarPowerSeries K (PowerSeries.C f) = HahnSeries.C ((f : K⟦X⟧) : K⸨X⸩) := by
  simp [ofBivarPowerSeries_def]

/-- Bivariate Laurent generating series $F(u, z) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$
embedding `ltrBivarF K` (`main.tex`, line 188). -/
noncomputable def ltrLaurentBivarF (K : Type*) [Semiring K] : LaurentSeries (K⸨X⸩) :=
  ofBivarPowerSeries K (ltrBivarF K)
theorem ltrLaurentBivarF_def (K : Type*) [Semiring K] :
    ltrLaurentBivarF K = ofBivarPowerSeries K (ltrBivarF K) := rfl
@[simp, grind =] theorem coeff_natCast_ltrLaurentBivarF (K : Type*) [Semiring K] (k : ℕ) :
    (ltrLaurentBivarF K).coeff (k : ℤ) = ((upperAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) := by
  rw [ltrLaurentBivarF_def, ofBivarPowerSeries_def, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, coeff_ltrBivarF]

/-- Bivariate Laurent generating series $G(u, z) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$
embedding `ltrBivarG K` (`main.tex`, line 188). -/
noncomputable def ltrLaurentBivarG (K : Type*) [Semiring K] : LaurentSeries (K⸨X⸩) :=
  ofBivarPowerSeries K (ltrBivarG K)
theorem ltrLaurentBivarG_def (K : Type*) [Semiring K] :
    ltrLaurentBivarG K = ofBivarPowerSeries K (ltrBivarG K) := rfl
@[simp, grind =] theorem coeff_natCast_ltrLaurentBivarG (K : Type*) [Semiring K] (k : ℕ) :
    (ltrLaurentBivarG K).coeff (k : ℤ) = ((lowerAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) := by
  rw [ltrLaurentBivarG_def, ofBivarPowerSeries_def, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, coeff_ltrBivarG]

/-- Over any field `K`, `bivarZ K` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem bivarZ_ne_zero (K : Type*) [Field K] : bivarZ K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
  simp only [bivarZ_def, HahnSeries.C_apply, HahnSeries.coeff_single_same,
    HahnSeries.coeff_zero] at hc
  exact laurentZ_ne_zero K hc

/-- Over any field `K`, `bivarU K` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem bivarU_ne_zero (K : Type*) [Field K] : bivarU K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 1) h; simp [bivarU_def] at hc

/-- Over any field `K`, `1 - bivarU K` is nonzero in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_bivarU_ne_zero (K : Type*) [Field K] : 1 - bivarU K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 1) h; simp [bivarU_def] at hc

/-- Over any field `K`, `bivarU K - HahnSeries.C c` is nonzero for any scalar series `c : K⸨X⸩`. -/
theorem bivarU_sub_C_ne_zero {K : Type*} [Field K] (c : K⸨X⸩) :
    bivarU K - HahnSeries.C c ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 1) h; simp [bivarU_def] at hc

/-- Over any field `K`, `1 - bivarU K / HahnSeries.C c` is nonzero for any `c : K⸨X⸩`. -/
theorem one_sub_bivarU_div_C_ne_zero {K : Type*} [Field K] (c : K⸨X⸩) :
    1 - bivarU K / HahnSeries.C c ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
  have h1 : (1 : LaurentSeries (K⸨X⸩)).coeff 0 = 1 := by rw [← HahnSeries.C_one]; simp
  have hdiv : (bivarU K / HahnSeries.C c).coeff 0 = 0 := by
    rw [div_eq_mul_inv, ← map_inv₀ HahnSeries.C, mul_comm, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, bivarU_def, HahnSeries.coeff_single_of_ne zero_ne_one, smul_zero]
  rw [HahnSeries.coeff_sub', Pi.sub_apply, h1, hdiv, sub_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

/-- Rational identity $G(u) = \frac{z}{1 - u}(F(1) - F(u))$ in `LaurentSeries (K⸨X⸩)`
(`main.tex`, line 199). -/
theorem ltrLaurentBivarG_eq_div (K : Type*) [Field K] :
    ltrLaurentBivarG K =
      (bivarZ K / (1 - bivarU K)) *
        (HahnSeries.C ((ltrSumF K : K⟦X⟧) : K⸨X⸩) - ltrLaurentBivarF K) := by
  have hu := one_sub_bivarU_ne_zero K
  have h := congrArg (ofBivarPowerSeries K) (one_sub_X_mul_ltrBivarG K)
  simp only [map_mul, map_sub, map_one, ofBivarPowerSeries_X, ofBivarPowerSeries_C,
    ← laurentZ_def, ← bivarZ_def, ← ltrLaurentBivarG_def, ← ltrLaurentBivarF_def] at h
  apply mul_left_cancel₀ hu; field_simp [hu]; linear_combination h

/-- Eliminated bivariate equation $F(u) = 1 + z u F(u) + \frac{z^2 u}{1 - u}(F(1) - F(u))$ in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 203). -/
theorem ltrLaurentBivarF_elim_eq (K : Type*) [Field K] :
    ltrLaurentBivarF K =
      1 + bivarZ K * bivarU K * ltrLaurentBivarF K +
        ((bivarZ K) ^ 2 * bivarU K / (1 - bivarU K)) *
          (HahnSeries.C ((ltrSumF K : K⟦X⟧) : K⸨X⸩) - ltrLaurentBivarF K) := by
  have hF := congrArg (ofBivarPowerSeries K) (ltrBivarF_eq K)
  simp only [map_add, map_mul, map_one, ofBivarPowerSeries_X, ofBivarPowerSeries_C,
    ← laurentZ_def, ← bivarZ_def, ← ltrLaurentBivarF_def, ← ltrLaurentBivarG_def] at hF
  rw [ltrLaurentBivarG_eq_div] at hF; exact hF.trans (by ring)

/-- Rational expression $G(u) = \frac{F(u) - 1 - z u F(u)}{z u}$ in `LaurentSeries (K⸨X⸩)`
(`main.tex`, line 234). -/
theorem ltrLaurentBivarG_eq_sub_div (K : Type*) [Field K] :
    ltrLaurentBivarG K =
      (ltrLaurentBivarF K - 1 - bivarZ K * bivarU K * ltrLaurentBivarF K) /
        (bivarZ K * bivarU K) := by
  rw [eq_div_iff (mul_ne_zero (bivarZ_ne_zero K) (bivarU_ne_zero K))]
  have hF := congrArg (ofBivarPowerSeries K) (ltrBivarF_eq K)
  simp only [map_add, map_mul, map_one, ofBivarPowerSeries_X, ofBivarPowerSeries_C,
    ← laurentZ_def, ← bivarZ_def, ← ltrLaurentBivarF_def, ← ltrLaurentBivarG_def] at hF
  linear_combination -hF
end BivariateLaurent

section BivariateRationalIdentities
variable (K : Type*) [Field K] [CharZero K]

/-- Non-vanishing of `u - s₁(z)` in `LaurentSeries (K⸨X⸩)`. -/
theorem bivarU_sub_airPocketLaurentRootAdd_ne_zero :
    bivarU K - HahnSeries.C (airPocketLaurentRootAdd K) ≠ 0 := bivarU_sub_C_ne_zero _

/-- Non-vanishing of `u - s₂(z)` in `LaurentSeries (K⸨X⸩)`. -/
theorem bivarU_sub_airPocketLaurentRootSub_ne_zero :
    bivarU K - HahnSeries.C (airPocketLaurentRootSub K) ≠ 0 := bivarU_sub_C_ne_zero _

/-- Non-vanishing of the factored kernel `z * (u - s₁(z)) * (u - s₂(z))` in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 208). -/
theorem ltrLaurent_factored_denom_ne_zero :
    bivarZ K * (bivarU K - HahnSeries.C (airPocketLaurentRootAdd K)) *
      (bivarU K - HahnSeries.C (airPocketLaurentRootSub K)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (bivarZ_ne_zero K) (bivarU_sub_airPocketLaurentRootAdd_ne_zero K))
    (bivarU_sub_airPocketLaurentRootSub_ne_zero K)

/-- Non-vanishing of the unfactored kernel `-z u + z u^2 + z^2 u + 1 - u` in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 207). -/
theorem ltrLaurent_unfactored_denom_ne_zero :
    -bivarZ K * bivarU K + bivarZ K * (bivarU K) ^ 2 + (bivarZ K) ^ 2 * bivarU K + 1 -
      bivarU K ≠ 0 := by
  rw [bivarZ_def, airPocketLaurent_bivariate_kernel_factorization (bivarU K), ← bivarZ_def]
  exact ltrLaurent_factored_denom_ne_zero K

/-- Identification of the canceled denominator `z s₂ - z + z^2 - 1 + z u` with `z (u - s₁)` in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 219). -/
theorem ltrLaurent_canceled_denom_eq :
    bivarZ K * HahnSeries.C (airPocketLaurentRootSub K) - bivarZ K + (bivarZ K) ^ 2 - 1 +
      bivarZ K * bivarU K =
      bivarZ K * (bivarU K - HahnSeries.C (airPocketLaurentRootAdd K)) := by
  have hsum : laurentZ K * (airPocketLaurentRootAdd K + airPocketLaurentRootSub K) =
      1 + laurentZ K - (laurentZ K) ^ 2 := by
    rw [airPocketLaurentRootAdd_add_sub, mul_div_cancel₀ _ (laurentZ_ne_zero K)]
  have hc := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) hsum
  simp only [map_mul, map_add, map_sub, map_pow, map_one, ← bivarZ_def] at hc
  linear_combination hc

/-- Non-vanishing of the canceled denominator `z s₂ - z + z^2 - 1 + z u` in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 219). -/
theorem ltrLaurent_canceled_denom_ne_zero :
    bivarZ K * HahnSeries.C (airPocketLaurentRootSub K) - bivarZ K + (bivarZ K) ^ 2 - 1 +
      bivarZ K * bivarU K ≠ 0 := by
  rw [ltrLaurent_canceled_denom_eq]
  exact mul_ne_zero (bivarZ_ne_zero K) (bivarU_sub_airPocketLaurentRootAdd_ne_zero K)

/-- Non-vanishing of `1 - z * s₂(z)` in `LaurentSeries (K⸨X⸩)` (`main.tex`, line 227). -/
theorem one_sub_bivarZ_mul_airPocketLaurentRootSub_ne_zero :
    1 - bivarZ K * HahnSeries.C (airPocketLaurentRootSub K) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
  have hrew : 1 - bivarZ K * HahnSeries.C (airPocketLaurentRootSub K) =
      HahnSeries.C (1 - laurentZ K * airPocketLaurentRootSub K) := by simp [bivarZ_def]
  rw [hrew, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
  exact one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K hc

/-- Unfactored rational kernel solution
$F(u) = \frac{1 - u + z^2 u F(1)}{-z u + z u^2 + z^2 u + 1 - u}$ in `LaurentSeries (K⸨X⸩)`
(`main.tex`, line 207). -/
theorem ltrLaurentBivarF_eq_div_unfactored :
    ltrLaurentBivarF K =
      (1 - bivarU K + (bivarZ K) ^ 2 * bivarU K * HahnSeries.C ((ltrSumF K : K⟦X⟧) : K⸨X⸩)) /
        (-bivarZ K * bivarU K + bivarZ K * (bivarU K) ^ 2 + (bivarZ K) ^ 2 * bivarU K + 1 -
          bivarU K) := by
  rw [eq_div_iff (ltrLaurent_unfactored_denom_ne_zero K)]
  have h := congrArg (ofBivarPowerSeries K) (ltrBivarF_kernel_eq K)
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, ofBivarPowerSeries_X,
    ofBivarPowerSeries_C, ← laurentZ_def, ← bivarZ_def, ← ltrLaurentBivarF_def] at h
  linear_combination h

/-- Factored rational kernel solution
$F(u) = \frac{1 - u + z^2 u F(1)}{z (u - s_1(z))(u - s_2(z))}$ in `LaurentSeries (K⸨X⸩)`
(`main.tex`, line 208). -/
theorem ltrLaurentBivarF_eq_div_factored :
    ltrLaurentBivarF K =
      (1 - bivarU K + (bivarZ K) ^ 2 * bivarU K * HahnSeries.C ((ltrSumF K : K⟦X⟧) : K⸨X⸩)) /
        (bivarZ K * (bivarU K - HahnSeries.C (airPocketLaurentRootAdd K)) *
          (bivarU K - HahnSeries.C (airPocketLaurentRootSub K))) := by
  rw [ltrLaurentBivarF_eq_div_unfactored, bivarZ_def,
    airPocketLaurent_bivariate_kernel_factorization (bivarU K), ← bivarZ_def]

/-- Rational solution after canceling the bad factor $(u - s_2(z))$:
$F(u) = \frac{-1 + z^2 F(1)}{z s_2(z) - z + z^2 - 1 + z u}$ in `LaurentSeries (K⸨X⸩)`
(`main.tex`, line 219). -/
theorem ltrLaurentBivarF_eq_div_canceled :
    ltrLaurentBivarF K =
      (-1 + (bivarZ K) ^ 2 * HahnSeries.C ((ltrSumF K : K⟦X⟧) : K⸨X⸩)) /
        (bivarZ K * HahnSeries.C (airPocketLaurentRootSub K) - bivarZ K + (bivarZ K) ^ 2 - 1 +
          bivarZ K * bivarU K) := by
  rw [eq_div_iff (ltrLaurent_canceled_denom_ne_zero K), ltrLaurent_canceled_denom_eq]
  apply mul_right_cancel₀ (bivarU_sub_airPocketLaurentRootSub_ne_zero K)
  have hfac : ltrLaurentBivarF K *
      (bivarZ K * (bivarU K - HahnSeries.C (airPocketLaurentRootAdd K)) *
        (bivarU K - HahnSeries.C (airPocketLaurentRootSub K))) =
      1 - bivarU K + (bivarZ K) ^ 2 * bivarU K * HahnSeries.C ((ltrSumF K : K⟦X⟧) : K⸨X⸩) := by
    rw [ltrLaurentBivarF_eq_div_factored, div_mul_cancel₀ _ (ltrLaurent_factored_denom_ne_zero K)]
  have hs2 : (airPocketLaurentRootSub K - 1) * (1 - laurentZ K * airPocketLaurentRootSub K) =
      (laurentZ K) ^ 2 * airPocketLaurentRootSub K := by
    have hq := congrArg (HahnSeries.ofPowerSeries ℤ K)
      (airPocketRootSub_sub_one_mul_one_sub_X_mul K)
    simpa only [map_mul, map_sub, map_pow, map_one, ← laurentZ_def, coe_airPocketRootSub] using hq
  have hf1 : (1 - laurentZ K * airPocketLaurentRootSub K) * ((ltrSumF K : K⟦X⟧) : K⸨X⸩) = 1 := by
    rw [coe_ltrSumF_eq_one_div,
      mul_one_div_cancel (one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K)]
  have hrel : (laurentZ K) ^ 2 * ((ltrSumF K : K⟦X⟧) : K⸨X⸩) * airPocketLaurentRootSub K =
      airPocketLaurentRootSub K - 1 := by
    apply mul_left_cancel₀ (one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K)
    linear_combination (laurentZ K) ^ 2 * airPocketLaurentRootSub K * hf1 - hs2
  have hrelC := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) hrel
  simp only [map_mul, map_sub, map_pow, map_one, ← bivarZ_def] at hrelC
  linear_combination hfac + hrelC

/-- Evaluation at $u = 1$ of the canceled rational expression:
$F(1) = \frac{-1 + z^2 F(1)}{z s_2(z) + z^2 - 1}$ in `K⸨X⸩`, with non-vanishing denominator
(`main.tex`, line 223). -/
theorem coe_ltrSumF_eq_div_canceled :
    laurentZ K * airPocketLaurentRootSub K + (laurentZ K) ^ 2 - 1 ≠ 0 ∧
      ((ltrSumF K : K⟦X⟧) : K⸨X⸩) =
        (-1 + (laurentZ K) ^ 2 * ((ltrSumF K : K⟦X⟧) : K⸨X⸩)) /
          (laurentZ K * airPocketLaurentRootSub K + (laurentZ K) ^ 2 - 1) := by
  have hz := laurentZ_ne_zero K
  have hsum : laurentZ K * (airPocketLaurentRootAdd K + airPocketLaurentRootSub K) =
      1 + laurentZ K - (laurentZ K) ^ 2 := by
    rw [airPocketLaurentRootAdd_add_sub, mul_div_cancel₀ _ hz]
  have hden_eq : laurentZ K * airPocketLaurentRootSub K + (laurentZ K) ^ 2 - 1 =
      -laurentZ K * (airPocketLaurentRootAdd K - 1) := by linear_combination hsum
  have hden_ne : laurentZ K * airPocketLaurentRootSub K + (laurentZ K) ^ 2 - 1 ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero (neg_ne_zero.mpr hz) (airPocketLaurentRootAdd_sub_one_ne_zero K)
  refine ⟨hden_ne, ?_⟩
  rw [eq_div_iff hden_ne, coe_ltrSumF_eq_one_div]
  have h1 := one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K
  field_simp [h1]; ring

/-- Partial-fraction form $F(u) = \frac{1 - s_1(z)}{1 - z s_2(z)} \frac{1}{u - s_1(z)}$ in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 227). -/
theorem ltrLaurentBivarF_eq_partial_fraction :
    ltrLaurentBivarF K =
      ((1 - HahnSeries.C (airPocketLaurentRootAdd K)) /
          (1 - bivarZ K * HahnSeries.C (airPocketLaurentRootSub K))) *
        (1 / (bivarU K - HahnSeries.C (airPocketLaurentRootAdd K))) := by
  rw [ltrLaurentBivarF_eq_div_canceled, ltrLaurent_canceled_denom_eq]
  have hz := bivarZ_ne_zero K; have hu1 := bivarU_sub_airPocketLaurentRootAdd_ne_zero K
  have h1s2 := one_sub_bivarZ_mul_airPocketLaurentRootSub_ne_zero K
  have hf1 : (1 - laurentZ K * airPocketLaurentRootSub K) * ((ltrSumF K : K⟦X⟧) : K⸨X⸩) = 1 := by
    rw [coe_ltrSumF_eq_one_div,
      mul_one_div_cancel (one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K)]
  have hsum : laurentZ K * (airPocketLaurentRootAdd K + airPocketLaurentRootSub K) =
      1 + laurentZ K - (laurentZ K) ^ 2 := by
    rw [airPocketLaurentRootAdd_add_sub, mul_div_cancel₀ _ (laurentZ_ne_zero K)]
  have hf1C := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) hf1
  have hsumC := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) hsum
  simp only [map_mul, map_add, map_sub, map_pow, map_one, ← bivarZ_def] at hf1C hsumC
  field_simp [hz, hu1, h1s2]
  linear_combination (bivarZ K) ^ 2 * hf1C + hsumC

/-- Geometric-series form
$F(u) = -\frac{1}{s_1(z)} \frac{1 - s_1(z)}{1 - z s_2(z)} \frac{1}{1 - u / s_1(z)}$ in
`LaurentSeries (K⸨X⸩)` (`main.tex`, line 227). -/
theorem ltrLaurentBivarF_eq_geom_div :
    ltrLaurentBivarF K =
      -(1 / HahnSeries.C (airPocketLaurentRootAdd K)) *
        ((1 - HahnSeries.C (airPocketLaurentRootAdd K)) /
          (1 - bivarZ K * HahnSeries.C (airPocketLaurentRootSub K))) *
        (1 / (1 - bivarU K / HahnSeries.C (airPocketLaurentRootAdd K))) := by
  rw [ltrLaurentBivarF_eq_partial_fraction]
  have hs1 : HahnSeries.C (Γ := ℤ) (airPocketLaurentRootAdd K) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
    exact airPocketLaurentRootAdd_ne_zero K hc
  have h1s2 := one_sub_bivarZ_mul_airPocketLaurentRootSub_ne_zero K
  have hudiv := one_sub_bivarU_div_C_ne_zero (airPocketLaurentRootAdd K)
  have hden : bivarU K - HahnSeries.C (airPocketLaurentRootAdd K) =
      -HahnSeries.C (airPocketLaurentRootAdd K) *
        (1 - bivarU K / HahnSeries.C (airPocketLaurentRootAdd K)) := by field_simp [hs1]; ring
  rw [hden]; field_simp [hs1, h1s2, hudiv]
end BivariateRationalIdentities

/-! ### 3. Total generating function and OEIS A004148 expansion -/

section TotalGeneratingFunction

/-- Over any field `K`, `(laurentZ K) ^ 2` is nonzero in `K⸨X⸩`. -/
theorem laurentZ_sq_ne_zero (K : Type*) [Field K] : (laurentZ K) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (laurentZ_ne_zero K)

/-- Over a characteristic-zero field `K`, `2 * (laurentZ K) ^ 3` is nonzero in `K⸨X⸩`. -/
theorem two_mul_laurentZ_cube_ne_zero (K : Type*) [Field K] [CharZero K] :
    2 * (laurentZ K) ^ 3 ≠ 0 := by
  have h : 2 * (laurentZ K) ^ 3 = (2 * laurentZ K) * (laurentZ K) ^ 2 := by ring
  rw [h]; exact mul_ne_zero (two_mul_laurentZ_ne_zero K) (laurentZ_sq_ne_zero K)

/-- Formal power series radical clearing identity
`2 * X ^ 3 * totalAirPocketSeries R = 1 - X - X ^ 2 - posSqrt (airPocketDisc R)` in `R⟦X⟧`
(`main.tex`, line 240). -/
theorem two_mul_X_cube_mul_totalAirPocketSeries (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X ^ 3 * totalAirPocketSeries R =
      1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.posSqrt (airPocketDisc R) := by
  have hx : 2 * PowerSeries.X ^ 3 * totalAirPocketSeries R =
      2 * PowerSeries.X * (PowerSeries.X ^ 2 * totalAirPocketSeries R) := by ring
  rw [hx, X_sq_mul_totalAirPocketSeries, lowerAirPocketSeries_eq_pow_sub]
  simp only [Nat.zero_add, pow_zero, pow_one, one_mul]
  linear_combination two_mul_X_mul_airPocketRootSub R

/-- Laurent-series two-step identity $\mathrm{TOTAL}(z) = \frac{1}{z^2} g_0(z)$ in `K⸨X⸩`
(`main.tex`, line 240). -/
theorem coe_totalAirPocketSeries_eq_lowerZero_div (K : Type*) [Field K] :
    ((totalAirPocketSeries K : K⟦X⟧) : K⸨X⸩) =
      (1 / (laurentZ K) ^ 2) * ((lowerAirPocketSeries K 0 : K⟦X⟧) : K⸨X⸩) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (X_sq_mul_totalAirPocketSeries K)
  simp only [map_mul, map_pow, ← laurentZ_def] at h
  rw [one_div_mul_eq_div, eq_div_iff (laurentZ_sq_ne_zero K), mul_comm]; exact h

/-- Laurent-series radical closed form
$\mathrm{TOTAL}(z) = \frac{1 - z - z^2 - \sqrt{1 - 2z - z^2 - 2z^3 + z^4}}{2z^3}$ in `K⸨X⸩`
(`main.tex`, line 240). -/
theorem coe_totalAirPocketSeries_eq_div (K : Type*) [Field K] [CharZero K] :
    ((totalAirPocketSeries K : K⟦X⟧) : K⸨X⸩) =
      (1 - laurentZ K - (laurentZ K) ^ 2 -
          ((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩)) /
        (2 * (laurentZ K) ^ 3) := by
  rw [eq_div_iff (two_mul_laurentZ_cube_ne_zero K)]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (two_mul_X_cube_mul_totalAirPocketSeries K)
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, ← laurentZ_def] at h
  linear_combination h
end TotalGeneratingFunction

section OEISA004148

private lemma partialAirPocketCount_zero_eq_of_rat {n m : ℕ}
    (h : PowerSeries.coeff n (airPocketRootSub ℚ) = (m : ℚ)) :
    partialAirPocketCount n 0 = m := by
  apply Nat.cast_injective (R := ℚ)
  rw [← coeff_partialAirPocketSeries ℚ n 0, partialAirPocketSeries_zero_eq_airPocketRootSub, h]

/-- Full air-pocket Dyck path count `partialAirPocketCount 0 0 = 1` (OEIS A004148). -/
theorem partialAirPocketCount_zero_zero : partialAirPocketCount 0 0 = 1 :=
  partialAirPocketCount_zero_eq_of_rat (by simp)
/-- Full air-pocket Dyck path count `partialAirPocketCount 1 0 = 0` (OEIS A004148). -/
theorem partialAirPocketCount_one_zero : partialAirPocketCount 1 0 = 0 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_one_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 2 0 = 1` (OEIS A004148). -/
theorem partialAirPocketCount_two_zero : partialAirPocketCount 2 0 = 1 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_two_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 3 0 = 1` (OEIS A004148). -/
theorem partialAirPocketCount_three_zero : partialAirPocketCount 3 0 = 1 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_three_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 4 0 = 2` (OEIS A004148). -/
theorem partialAirPocketCount_four_zero : partialAirPocketCount 4 0 = 2 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_four_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 5 0 = 4` (OEIS A004148). -/
theorem partialAirPocketCount_five_zero : partialAirPocketCount 5 0 = 4 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_five_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 6 0 = 8` (OEIS A004148). -/
theorem partialAirPocketCount_six_zero : partialAirPocketCount 6 0 = 8 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_six_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 7 0 = 17` (OEIS A004148). -/
theorem partialAirPocketCount_seven_zero : partialAirPocketCount 7 0 = 17 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_seven_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 8 0 = 37` (OEIS A004148). -/
theorem partialAirPocketCount_eight_zero : partialAirPocketCount 8 0 = 37 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_eight_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 9 0 = 82` (OEIS A004148). -/
theorem partialAirPocketCount_nine_zero : partialAirPocketCount 9 0 = 82 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_nine_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 10 0 = 185` (OEIS A004148). -/
theorem partialAirPocketCount_ten_zero : partialAirPocketCount 10 0 = 185 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_ten_airPocketRootSub])
/-- Full air-pocket Dyck path count `partialAirPocketCount 11 0 = 423` (OEIS A004148). -/
theorem partialAirPocketCount_eleven_zero : partialAirPocketCount 11 0 = 423 :=
  partialAirPocketCount_zero_eq_of_rat (by simp [coeff_eleven_airPocketRootSub])

/-- Degree-`12` polynomial truncation of `partialAirPocketSeries R 0` matching the OEIS A004148
expansion $1 + z^2 + z^3 + 2z^4 + 4z^5 + 8z^6 + 17z^7 + 37z^8 + 82z^9 + 185z^{10} + 423z^{11}$
(`main.tex`, line 246). -/
theorem trunc_twelve_partialAirPocketSeries_zero (R : Type*) [Semiring R] :
    PowerSeries.trunc 12 (partialAirPocketSeries R 0) =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 +
        8 * Polynomial.X ^ 6 + 17 * Polynomial.X ^ 7 + 37 * Polynomial.X ^ 8 +
        82 * Polynomial.X ^ 9 + 185 * Polynomial.X ^ 10 + 423 * Polynomial.X ^ 11 := by
  have hmono : ∀ (k n : ℕ),
      Polynomial.monomial k (n : R) = (n : R[X]) * Polynomial.X ^ k := fun k n ↦ by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]
  iterate 12 rw [PowerSeries.trunc_succ]
  rw [PowerSeries.trunc_zero', zero_add]
  simp only [coeff_partialAirPocketSeries,
    partialAirPocketCount_zero_zero, partialAirPocketCount_one_zero,
    partialAirPocketCount_two_zero, partialAirPocketCount_three_zero,
    partialAirPocketCount_four_zero, partialAirPocketCount_five_zero,
    partialAirPocketCount_six_zero, partialAirPocketCount_seven_zero,
    partialAirPocketCount_eight_zero, partialAirPocketCount_nine_zero,
    partialAirPocketCount_ten_zero, partialAirPocketCount_eleven_zero, hmono]
  simp [add_assoc]

/-- Degree-`12` polynomial truncation of `upperAirPocketSeries R 0 + lowerAirPocketSeries R 0`
matching $f_0 + g_0 = 1 + z^2 + z^3 + 2z^4 + 4z^5 + 8z^6 + 17z^7 + 37z^8 + 82z^9 + 185z^{10} +
423z^{11} + \cdots$ (`main.tex`, line 246). -/
theorem trunc_twelve_upperAirPocketSeries_zero_add_lower (R : Type*) [Semiring R] :
    PowerSeries.trunc 12 (upperAirPocketSeries R 0 + lowerAirPocketSeries R 0) =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 +
        8 * Polynomial.X ^ 6 + 17 * Polynomial.X ^ 7 + 37 * Polynomial.X ^ 8 +
        82 * Polynomial.X ^ 9 + 185 * Polynomial.X ^ 10 + 423 * Polynomial.X ^ 11 := by
  rw [upperAirPocketSeries_add_lowerAirPocketSeries, trunc_twelve_partialAirPocketSeries_zero]
end OEISA004148

end Papers.arxiv_2202_10205
