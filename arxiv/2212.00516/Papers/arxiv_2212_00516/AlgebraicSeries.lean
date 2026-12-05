module

public import PaperLib.RingTheory.LaurentSeries.PeriodicContinuedFraction
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2212_00516.Sequence
public import TauCeti.RingTheory.PowerSeries.Christol

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Computability.AutomaticSequence.PowerBase

/-!
# Algebraic Generating Power Series of Derived Sequences

This module formalizes the generating power series
$\gamma(\varepsilon) = \sum_{n \ge 0} s(\varepsilon)_n t^{-n} \in K((1/t))$
from the final section of Alain Lasjaunias's note (`main.tex`,
lines 239–244), proving the conjectured algebraicity statement unconditionally using only
standard Lean axioms:

1. **Generating power series $\gamma(\varepsilon)$ and $d = 1$ rationality**
   (`main.tex` L240–241): definition of `seriesGamma`, its monomial series expansion, and
   rationality (with degree-$1$ annihilating polynomial over $K(t)$) whenever $\varepsilon$ has
   type $(l, 1)$.
2. **Period-doubling explicit quadratic equation** (`main.tex` L244): identification of the
   `ZMod 2` coding `periodDoublingZeroOneSeq` with `TauCeti.periodDoubling` and proof of
   $\gamma^2 + t \gamma = t^2 / (t^2 + 1)$ in $\mathbb{F}_2((1/t))$.
3. **Unconditional proof of the algebraicity conjecture** (`main.tex` L243): decomposition of
   $\gamma(\varepsilon)$ into Frobenius-shifted subseries `baseSubseries` and `modSubseries`,
   the algebraic relation of degree $2^{d-1}$ for `baseSubseries K d` when $d \ge 2$, the
   degree-$2^{d-1}$ polynomial over $K(t)$ annihilating `seriesGamma ε` for any characteristic-$2$
   field $K$, the existential `GaloisField 2 s` embedding theorem matching the conjecture, and
   the link to `PowerSeries.isAlgebraic_of_isAutomatic_coeff`.
-/

public section

namespace Papers.arxiv_2212_00516

open HahnSeries Polynomial
open scoped LaurentSeries

/-! ### Generating Power Series $\gamma(\varepsilon)$ and $d = 1$ Rationality -/

section SeriesGamma

/-- Generating power series $\gamma(\varepsilon) = \sum_{n \ge 0} s(\varepsilon)_n t^{-n}$ in
`LaurentSeries K` (identified with $K((1/t))$ via $t^{-1} = X$). -/
noncomputable def seriesGamma {K : Type*} [CommRing K] (ε : ℕ → K) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk (derivedSeq ε))

/-- Definitional unfolding of `seriesGamma`. -/
theorem seriesGamma_def {K : Type*} [CommRing K] (ε : ℕ → K) :
    seriesGamma ε = HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk (derivedSeq ε)) := by
  rfl

/-- Nonnegative coefficients of `seriesGamma ε` recover `derivedSeq ε`. -/
@[simp, grind =]
theorem seriesGamma_coeff_nat {K : Type*} [CommRing K] (ε : ℕ → K) (n : ℕ) :
    (seriesGamma ε).coeff (n : ℤ) = derivedSeq ε n := by
  rw [seriesGamma_def, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

/-- Negative-index coefficients of `seriesGamma ε` vanish. -/
theorem seriesGamma_coeff_neg {K : Type*} [CommRing K] (ε : ℕ → K) {z : ℤ} (hz : z < 0) :
    (seriesGamma ε).coeff z = 0 := by
  rw [seriesGamma_def, HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨k, hk⟩
  simp only [Nat.castOrderEmbedding_apply] at hk
  omega

/-- Monomial infinite-sum representation of `seriesGamma ε`. -/
theorem hasSum_seriesGamma {K : Type*} [Field K] (ε : ℕ → K) :
    HasSum (fun n : ℕ ↦ (HahnSeries.single (n : ℤ) (derivedSeq ε n) : LaurentSeries K))
      (seriesGamma ε) :=
  LaurentSeries.hasSum_single_ofPowerSeries (derivedSeq ε)

/-- `tsum` expansion of `seriesGamma ε`. -/
theorem seriesGamma_eq_tsum {K : Type*} [Field K] (ε : ℕ → K) :
    seriesGamma ε = ∑' n : ℕ, (HahnSeries.single (n : ℤ) (derivedSeq ε n) : LaurentSeries K) :=
  (hasSum_seriesGamma ε).tsum_eq.symm

private lemma single_one_pow {K : Type*} [Semiring K] (a : ℤ) (n : ℕ) :
    (HahnSeries.single a (1 : K) : LaurentSeries K) ^ n = HahnSeries.single (n * a) (1 : K) := by
  rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow]

private lemma ratFuncAtInf_X {K : Type*} [Field K] :
    LaurentSeries.ratFuncAtInf (RatFunc.X : RatFunc K) = HahnSeries.single (-1 : ℤ) (1 : K) := by
  rw [← RatFunc.algebraMap_X, LaurentSeries.ratFuncAtInf_algebraMap, LaurentSeries.polyAtInf_X]

private lemma ratFuncAtInf_X_inv {K : Type*} [Field K] :
    LaurentSeries.ratFuncAtInf ((RatFunc.X : RatFunc K)⁻¹) =
      HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [map_inv₀, ratFuncAtInf_X]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
  rfl

private lemma ratFuncAtInf_C {K : Type*} [Field K] (c : K) :
    LaurentSeries.ratFuncAtInf (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, LaurentSeries.ratFuncAtInf_algebraMap, LaurentSeries.polyAtInf_C]

/-- In the `d = 1` case (`IsTypeOf ε l 1`), `seriesGamma ε` is a rational function in
`LaurentSeries.ratFuncAtInf` and is annihilated by a degree-`1` polynomial over `RatFunc K`
(`main.tex` L241). -/
theorem seriesGamma_rational_of_type_one {K : Type*} [Field K] {ε : ℕ → K} {l : ℕ}
    (h : IsTypeOf ε l 1) :
    seriesGamma ε ∈ Set.range (LaurentSeries.ratFuncAtInf (K := K)) ∧
      ∃ P : Polynomial (RatFunc K), P.natDegree = 1 ∧
        Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := K)) (seriesGamma ε) P = 0 := by
  let D : ℕ := 2 ^ l
  have hDpos : 1 ≤ D := Nat.one_le_two_pow
  let Xinv : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  let numRF : RatFunc K := ∑ r ∈ Finset.range D, RatFunc.C (derivedSeq ε r) * (RatFunc.X)⁻¹ ^ r
  let denRF : RatFunc K := 1 - (RatFunc.X : RatFunc K)⁻¹ ^ D
  have hmul :
      (1 - Xinv ^ D) * seriesGamma ε =
        ∑ r ∈ Finset.range D, (HahnSeries.single (r : ℤ) (derivedSeq ε r) : LaurentSeries K) := by
    have hpow : Xinv ^ D = HahnSeries.single (D : ℤ) (1 : K) := by
      dsimp only [Xinv]
      rw [single_one_pow, mul_one]
    ext z
    rw [sub_mul, one_mul, HahnSeries.coeff_sub, hpow, HahnSeries.coeff_single_mul, one_mul,
      HahnSeries.coeff_sum]
    by_cases hz : z < 0
    · have hzD : z - (D : ℤ) < 0 := by omega
      rw [seriesGamma_coeff_neg ε hz, seriesGamma_coeff_neg ε hzD, sub_zero]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [HahnSeries.coeff_single]
      split_ifs with hr
      · omega
      · rfl
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz)
      subst hn
      rw [seriesGamma_coeff_nat]
      by_cases hnD : n < D
      · have hneg : (n : ℤ) - (D : ℤ) < 0 := by omega
        rw [seriesGamma_coeff_neg ε hneg, sub_zero]
        symm
        rw [Finset.sum_eq_single n]
        · rw [HahnSeries.coeff_single]
          split_ifs with hr
          · rfl
          · exact False.elim (hr rfl)
        · intro r _ hrn
          rw [HahnSeries.coeff_single]
          split_ifs with hr
          · exact False.elim (hrn (by omega))
          · rfl
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hnD)).elim
      · have hDn : D ≤ n := not_lt.mp hnD
        have hsub : (n : ℤ) - (D : ℤ) = ((n - D : ℕ) : ℤ) := by omega
        rw [hsub, seriesGamma_coeff_nat]
        have hper := derivedSeq_periodic_of_type_one h (n - D)
        rw [show n - D + 2 ^ l = n by dsimp only [D] at hDn; omega] at hper
        rw [hper, sub_self]
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrD : r < D := Finset.mem_range.mp hr
        rw [HahnSeries.coeff_single]
        split_ifs with hrz
        · omega
        · rfl
  have hden_ne : (1 - Xinv ^ D : LaurentSeries K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LaurentSeries K ↦ f.coeff 0) h0
    have hpow : (Xinv ^ D).coeff 0 = 0 := by
      dsimp only [Xinv]
      rw [single_one_pow, mul_one, HahnSeries.coeff_single]
      split_ifs with h0D
      · omega
      · rfl
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_one] at hc
    simp only [↓reduceIte, hpow, sub_zero, HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  have hmap_num :
      LaurentSeries.ratFuncAtInf numRF =
        ∑ r ∈ Finset.range D, (HahnSeries.single (r : ℤ) (derivedSeq ε r) : LaurentSeries K) := by
    dsimp only [numRF]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, ratFuncAtInf_C, ratFuncAtInf_X_inv, single_one_pow, mul_one,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hmap_den : LaurentSeries.ratFuncAtInf denRF = 1 - Xinv ^ D := by
    dsimp only [denRF]
    rw [map_sub, map_one, map_pow, ratFuncAtInf_X_inv]
  have hrat : seriesGamma ε = LaurentSeries.ratFuncAtInf (numRF / denRF) := by
    rw [map_div₀, hmap_num, hmap_den]
    exact eq_div_of_mul_eq hden_ne ((mul_comm _ _).trans hmul)
  refine ⟨⟨numRF / denRF, hrat.symm⟩, Polynomial.X - Polynomial.C (numRF / denRF), ?_, ?_⟩
  · exact Polynomial.natDegree_X_sub_C (numRF / denRF)
  · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hrat]

end SeriesGamma

/-! ### Period-Doubling Explicit Equation (`main.tex` L244) -/

section PeriodDoublingEq

/-- Coding `(0, 1)^∞` in `ZMod 2` generating the period-doubling sequence (`main.tex` L244). -/
def periodDoublingZeroOneSeq : ℕ → ZMod 2 :=
  fun n ↦ if n % 2 = 0 then 0 else 1

/-- Definitional unfolding of `periodDoublingZeroOneSeq`. -/
theorem periodDoublingZeroOneSeq_def :
    periodDoublingZeroOneSeq = fun n ↦ if n % 2 = 0 then 0 else 1 := by
  rfl

/-- Pointwise evaluation formula for `periodDoublingZeroOneSeq`. -/
@[simp, grind =]
theorem periodDoublingZeroOneSeq_apply (n : ℕ) :
    periodDoublingZeroOneSeq n = if n % 2 = 0 then 0 else 1 := by
  rfl

/-- Evaluation of `derivedSeq periodDoublingZeroOneSeq` in terms of `TauCeti.periodDoubling`. -/
theorem derivedSeq_periodDoublingZeroOneSeq (k : ℕ) :
    derivedSeq periodDoublingZeroOneSeq k = if TauCeti.periodDoubling k then 1 else 0 := by
  have hseq : periodDoublingZeroOneSeq = caseTwoSeq (0 : ZMod 2) 1 := by
    funext n
    rw [periodDoublingZeroOneSeq_apply, caseTwoSeq_apply]
  rw [hseq, derivedSeq_caseTwoSeq]

private lemma derivedSeq_periodDoublingZeroOneSeq_even (k : ℕ) :
    derivedSeq periodDoublingZeroOneSeq (2 * k) = 0 := by
  rw [derivedSeq_two_mul, periodDoublingZeroOneSeq_apply]
  simp

private lemma derivedSeq_periodDoublingZeroOneSeq_odd (k : ℕ) :
    derivedSeq periodDoublingZeroOneSeq (2 * k + 1) =
      derivedSeq periodDoublingZeroOneSeq k + 1 := by
  rw [derivedSeq_two_mul_add_one, derivedSeq_apply, derivedSeq_apply,
    periodDoublingZeroOneSeq_apply, periodDoublingZeroOneSeq_apply]
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (k + 1)) with hmod | hmod
  · have hmod1 : (padicValNat 2 (k + 1) + 1) % 2 = 1 := by omega
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    decide
  · have hmod1 : (padicValNat 2 (k + 1) + 1) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    decide

private lemma hasSum_pow_two_pow {K : Type*} [Field K] [CharP K 2] {ι : Type*}
    {f : ι → LaurentSeries K} {s : LaurentSeries K} (hf : HasSum f s) (k : ℕ) :
    HasSum (fun i ↦ f i ^ 2 ^ k) (s ^ 2 ^ k) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa only [← pow_mul, ← pow_succ] using LaurentSeries.hasSum_pow_char 2 ih

private lemma coeff_ofPowerSeries_pow_two_pow_eq_zero_of_neg {K : Type*} [Field K] [CharP K 2]
    (s : ℕ → K) (k : ℕ) {z : ℤ} (hz : z < 0) :
    ((HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s) ^ 2 ^ k) : LaurentSeries K).coeff z =
      0 := by
  have hhas : HasSum (fun n : ℕ ↦ (HahnSeries.single (n : ℤ) (s n) : LaurentSeries K) ^ 2 ^ k)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s) ^ 2 ^ k) :=
    hasSum_pow_two_pow (LaurentSeries.hasSum_single_ofPowerSeries s) k
  rw [HasSum] at hhas
  have ht := (TauCeti.tendsto_laurentSeries_iff_coeff _ _).mp hhas
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (ht.2 z)
  rw [← hS S le_rfl, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single]
  split_ifs with hnz
  · have hnonneg : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) * (n : ℤ) := by positivity
    omega
  · rfl

private lemma coeff_ofPowerSeries_pow_two_pow_mul {K : Type*} [Field K] [CharP K 2]
    (s : ℕ → K) (k m : ℕ) :
    ((HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s) ^ 2 ^ k) : LaurentSeries K).coeff
        ((2 ^ k * m : ℕ) : ℤ) = (s m) ^ 2 ^ k := by
  have hhas : HasSum (fun n : ℕ ↦ (HahnSeries.single (n : ℤ) (s n) : LaurentSeries K) ^ 2 ^ k)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s) ^ 2 ^ k) :=
    hasSum_pow_two_pow (LaurentSeries.hasSum_single_ofPowerSeries s) k
  rw [HasSum] at hhas
  have ht := (TauCeti.tendsto_laurentSeries_iff_coeff _ _).mp hhas
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (ht.2 ((2 ^ k * m : ℕ) : ℤ))
  let S' := insert m S
  rw [← hS S' (Finset.subset_insert m S), HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single m]
  · rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single]
    split_ifs with h
    · rfl
    · exact False.elim (h (by simp))
  · intro n _ hnm
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hne : (2 ^ k * n : ℕ) ≠ 2 ^ k * m := fun heq ↦ hnm (Nat.mul_left_cancel hpos heq)
    rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single]
    split_ifs with h
    · exfalso
      rw [← Nat.cast_mul] at h
      exact hne (Nat.cast_injective h.symm)
    · rfl
  · intro hnot
    exact (hnot (Finset.mem_insert_self m S)).elim

private lemma coeff_ofPowerSeries_pow_two_pow_of_not_dvd {K : Type*} [Field K] [CharP K 2]
    (s : ℕ → K) (k n : ℕ) (hndvd : ¬ 2 ^ k ∣ n) :
    ((HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s) ^ 2 ^ k) : LaurentSeries K).coeff
        (n : ℤ) = 0 := by
  have hhas : HasSum (fun m : ℕ ↦ (HahnSeries.single (m : ℤ) (s m) : LaurentSeries K) ^ 2 ^ k)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s) ^ 2 ^ k) :=
    hasSum_pow_two_pow (LaurentSeries.hasSum_single_ofPowerSeries s) k
  rw [HasSum] at hhas
  have ht := (TauCeti.tendsto_laurentSeries_iff_coeff _ _).mp hhas
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (ht.2 (n : ℤ))
  rw [← hS S le_rfl, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single]
  split_ifs with h
  · exfalso
    rw [← Nat.cast_mul] at h
    exact hndvd ⟨m, Nat.cast_injective h⟩
  · rfl

/-- Explicit quadratic equation satisfied by the period-doubling generating series in
`(ZMod 2)((1/t))` (`main.tex` L244):
`γ ^ 2 + t * γ = t ^ 2 / (t ^ 2 + 1)`. -/
theorem seriesGamma_periodDoubling_eq :
    (seriesGamma periodDoublingZeroOneSeq) ^ 2 +
        LaurentSeries.polyAtInf Polynomial.X * seriesGamma periodDoublingZeroOneSeq =
      LaurentSeries.ratFuncAtInf (RatFunc.X ^ 2 / (RatFunc.X ^ 2 + 1)) := by
  let γ : LaurentSeries (ZMod 2) := seriesGamma periodDoublingZeroOneSeq
  let t : LaurentSeries (ZMod 2) := LaurentSeries.polyAtInf Polynomial.X
  let Xinv : LaurentSeries (ZMod 2) := HahnSeries.single (1 : ℤ) (1 : ZMod 2)
  have ht : t = HahnSeries.single (-1 : ℤ) (1 : ZMod 2) := LaurentSeries.polyAtInf_X
  have hcoeff_sum : ∀ z : ℤ,
      (γ ^ 2 + t * γ).coeff z = if 0 ≤ z ∧ z % 2 = 0 then (1 : ZMod 2) else 0 := by
    intro z
    rw [HahnSeries.coeff_add, ht, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    by_cases hz : z < 0
    · have h1 : (γ ^ 2).coeff z = 0 := by
        have h := coeff_ofPowerSeries_pow_two_pow_eq_zero_of_neg
          (derivedSeq periodDoublingZeroOneSeq) 1 hz
        rw [pow_one, ← seriesGamma_def] at h
        exact h
      have h2 : γ.coeff (z + 1) = 0 := by
        by_cases hz1 : z + 1 < 0
        · exact seriesGamma_coeff_neg periodDoublingZeroOneSeq hz1
        · have hz_eq : z + 1 = 0 := by omega
          rw [hz_eq]
          change (seriesGamma periodDoublingZeroOneSeq).coeff ((0 : ℕ) : ℤ) = 0
          rw [seriesGamma_coeff_nat]
          exact derivedSeq_periodDoublingZeroOneSeq_even 0
      rw [h1, h2, add_zero]
      split_ifs with h
      · omega
      · rfl
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz)
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
        have h1 : (γ ^ 2).coeff ((2 * k : ℕ) : ℤ) = derivedSeq periodDoublingZeroOneSeq k := by
          have hpow := coeff_ofPowerSeries_pow_two_pow_mul
            (derivedSeq periodDoublingZeroOneSeq) 1 k
          rw [pow_one, ← seriesGamma_def, hsq] at hpow
          exact hpow
        have h2 : γ.coeff (((2 * k : ℕ) : ℤ) + 1) =
            derivedSeq periodDoublingZeroOneSeq k + 1 := by
          rw [show ((2 * k : ℕ) : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by omega,
            seriesGamma_coeff_nat, derivedSeq_periodDoublingZeroOneSeq_odd k]
        rw [h1, h2]
        have hmod : 0 ≤ ((2 * k : ℕ) : ℤ) ∧ ((2 * k : ℕ) : ℤ) % 2 = 0 := by omega
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hmod hne]
        have h2x : ∀ x : ZMod 2, x + (x + 1) = 1 := by decide
        exact h2x _
      · have hndvd : ¬ 2 ^ 1 ∣ 2 * k + 1 := by omega
        have h1 : (γ ^ 2).coeff ((2 * k + 1 : ℕ) : ℤ) = 0 := by
          have hpow := coeff_ofPowerSeries_pow_two_pow_of_not_dvd
            (derivedSeq periodDoublingZeroOneSeq) 1 (2 * k + 1) hndvd
          rw [pow_one, ← seriesGamma_def] at hpow
          exact hpow
        have h2 : γ.coeff (((2 * k + 1 : ℕ) : ℤ) + 1) = 0 := by
          rw [show ((2 * k + 1 : ℕ) : ℤ) + 1 = ((2 * (k + 1) : ℕ) : ℤ) by omega,
            seriesGamma_coeff_nat, derivedSeq_periodDoublingZeroOneSeq_even (k + 1)]
        rw [h1, h2, zero_add]
        split_ifs with h
        · omega
        · rfl
  have hmul1 : (1 + Xinv ^ 2) * (γ ^ 2 + t * γ) = 1 := by
    ext z
    have hpow : Xinv ^ 2 = HahnSeries.single (2 : ℤ) (1 : ZMod 2) := by
      dsimp only [Xinv]
      rw [single_one_pow]
      rfl
    rw [add_mul, one_mul, HahnSeries.coeff_add, hpow, HahnSeries.coeff_single_mul, one_mul,
      hcoeff_sum z, hcoeff_sum (z - 2), HahnSeries.coeff_one]
    by_cases hz : z = 0
    · subst hz
      simp
    · split_ifs <;> first | rfl | omega
  have hrat_den : t ^ 2 + 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LaurentSeries (ZMod 2) ↦ f.coeff (-2)) h0
    have hpow : t ^ 2 = HahnSeries.single (-2 : ℤ) (1 : ZMod 2) := by
      rw [ht, single_one_pow]
      rfl
    rw [HahnSeries.coeff_add, hpow, HahnSeries.coeff_single, HahnSeries.coeff_one,
      HahnSeries.coeff_zero] at hc
    split_ifs at hc with h1 h2
    · omega
    · rw [add_zero] at hc
      exact one_ne_zero hc
    · exact h1 rfl
    · exact h1 rfl
  have htX : t * Xinv = 1 := by
    rw [ht]
    dsimp only [Xinv]
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  have hmul2 : (t ^ 2 + 1) * (γ ^ 2 + t * γ) = t ^ 2 := by
    have ht2X : t ^ 2 * (1 + Xinv ^ 2) = t ^ 2 + 1 := by
      calc
        t ^ 2 * (1 + Xinv ^ 2) = t ^ 2 + (t * Xinv) ^ 2 := by ring
        _ = t ^ 2 + 1 := by rw [htX, one_pow]
    calc
      (t ^ 2 + 1) * (γ ^ 2 + t * γ)
          = t ^ 2 * ((1 + Xinv ^ 2) * (γ ^ 2 + t * γ)) := by rw [← mul_assoc, ht2X]
      _ = t ^ 2 := by rw [hmul1, mul_one]
  have hmap :
      LaurentSeries.ratFuncAtInf (RatFunc.X ^ 2 / (RatFunc.X ^ 2 + 1) : RatFunc (ZMod 2)) =
        t ^ 2 / (t ^ 2 + 1) := by
    rw [map_div₀, map_add, map_pow, map_one, ← RatFunc.algebraMap_X,
      LaurentSeries.ratFuncAtInf_algebraMap]
  rw [hmap]
  exact eq_div_of_mul_eq hrat_den ((mul_comm _ _).trans hmul2)

end PeriodDoublingEq

/-! ### Unconditional Proof of the Paper's Conjecture (`main.tex` L243) -/

section ConjectureProof

/-- Fundamental characteristic-$2$ algebraic subseries
$\sum_{n \ge 0,\, d \mid v_2(n+1)} t^{-n} \in K((1/t))$. -/
noncomputable def baseSubseries (K : Type*) [CommRing K] (d : ℕ) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.mk fun n ↦ if padicValNat 2 (n + 1) % d = 0 then 1 else 0)

/-- Definitional unfolding of `baseSubseries`. -/
theorem baseSubseries_def (K : Type*) [CommRing K] (d : ℕ) :
    baseSubseries K d =
      HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.mk fun n ↦ if padicValNat 2 (n + 1) % d = 0 then 1 else 0) := by
  rfl

/-- Residue-class subseries $\sum_{n \ge 0,\, v_2(n+1) \equiv k \pmod d} t^{-n} \in K((1/t))$. -/
noncomputable def modSubseries (K : Type*) [CommRing K] (d k : ℕ) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.mk fun n ↦ if padicValNat 2 (n + 1) % d = k then 1 else 0)

/-- Definitional unfolding of `modSubseries`. -/
theorem modSubseries_def (K : Type*) [CommRing K] (d k : ℕ) :
    modSubseries K d k =
      HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.mk fun n ↦ if padicValNat 2 (n + 1) % d = k then 1 else 0) := by
  rfl

private lemma padicValNat_two_pow_mul {k m : ℕ} (hm : 0 < m) :
    padicValNat 2 (2 ^ k * m) = k + padicValNat 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.padicValNat_def,
      multiplicity_base_mul one_lt_two (mul_ne_zero (pow_ne_zero k two_ne_zero) hm.ne'),
      ← Nat.padicValNat_def, ih]
    omega

private lemma two_pow_dvd_iff_le_padicValNat {k n : ℕ} (hn : n ≠ 0) :
    2 ^ k ∣ n ↔ k ≤ padicValNat 2 n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    constructor
    · rintro ⟨m, rfl⟩
      by_cases hm0 : m = 0
      · simp [hm0] at hn
      · have hm : 0 < m := Nat.pos_of_ne_zero hm0
        rw [padicValNat_two_pow_mul hm]
        omega
    · intro hk
      have h2dvd : 2 ∣ n := by
        by_contra hndvd
        have h0 : padicValNat 2 n = 0 := by
          rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
        omega
      obtain ⟨m, rfl⟩ := h2dvd
      have hm : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hn
        exact hn rfl
      have hval : padicValNat 2 (2 * m) = padicValNat 2 m + 1 := by
        rw [Nat.padicValNat_def, multiplicity_base_mul one_lt_two hm, ← Nat.padicValNat_def]
      have hkm : 2 ^ k ∣ m := (ih hm).mpr (by omega)
      obtain ⟨q, rfl⟩ := hkm
      exact ⟨q, by rw [pow_succ']; ring⟩

private lemma add_mod_eq_self_iff {k a d : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    (k + a) % d = k ↔ a % d = 0 := by
  constructor
  · intro h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk] at h
    have ha : a % d < d := Nat.mod_lt a hd
    by_cases hsum : k + a % d < d
    · rw [Nat.mod_eq_of_lt hsum] at h
      omega
    · have hsum2 : k + a % d - d < d := by omega
      have hmod : (k + a % d) % d = k + a % d - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsum2]
      rw [hmod] at h
      omega
  · intro h
    rw [Nat.add_mod, h, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]

/-- Each residue-class subseries `modSubseries K d k` (`k < d`) is a monomial shift of the
`2 ^ k`-th Frobenius power of `baseSubseries K d`. -/
theorem modSubseries_eq_Xinv_pow_mul_baseSubseries_pow {K : Type*} [Field K] [CharP K 2]
    {d k : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    modSubseries K d k =
      (HahnSeries.single (1 : ℤ) (1 : K)) ^ (2 ^ k - 1) * (baseSubseries K d) ^ (2 ^ k) := by
  let b : LaurentSeries K := baseSubseries K d
  let Xinv : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  have hbase : HasSum
      (fun m : ℕ ↦ (HahnSeries.single (m : ℤ)
        (if padicValNat 2 (m + 1) % d = 0 then (1 : K) else 0) : LaurentSeries K))
      b :=
    LaurentSeries.hasSum_single_ofPowerSeries _
  have hpow : HasSum
      (fun m : ℕ ↦ (HahnSeries.single (m : ℤ)
        (if padicValNat 2 (m + 1) % d = 0 then (1 : K) else 0) : LaurentSeries K) ^ 2 ^ k)
      (b ^ 2 ^ k) :=
    hasSum_pow_two_pow hbase k
  have hmul : HasSum
      (fun m : ℕ ↦ Xinv ^ (2 ^ k - 1) *
        (HahnSeries.single (m : ℤ)
          (if padicValNat 2 (m + 1) % d = 0 then (1 : K) else 0) : LaurentSeries K) ^ 2 ^ k)
      (Xinv ^ (2 ^ k - 1) * b ^ 2 ^ k) :=
    hpow.mul_left (Xinv ^ (2 ^ k - 1))
  let ψ : ℕ → ℕ := fun m ↦ 2 ^ k * m + (2 ^ k - 1)
  have hψ_inj : Function.Injective ψ := by
    intro m₁ m₂ hm
    dsimp only [ψ] at hm
    have hmul_eq : 2 ^ k * m₁ = 2 ^ k * m₂ := by omega
    exact Nat.mul_left_cancel (Nat.two_pow_pos k) hmul_eq
  have hterm : ∀ m : ℕ,
      Xinv ^ (2 ^ k - 1) *
          (HahnSeries.single (m : ℤ)
            (if padicValNat 2 (m + 1) % d = 0 then (1 : K) else 0) : LaurentSeries K) ^ 2 ^ k =
        (HahnSeries.single ((ψ m : ℕ) : ℤ)
          (if padicValNat 2 (ψ m + 1) % d = k then (1 : K) else 0) : LaurentSeries K) := by
    intro m
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hψ1 : ψ m + 1 = 2 ^ k * (m + 1) := by
      dsimp only [ψ]
      have h2k : 2 ^ k * (m + 1) = 2 ^ k * m + 2 ^ k := by ring
      omega
    have hval : padicValNat 2 (ψ m + 1) = k + padicValNat 2 (m + 1) := by
      rw [hψ1, padicValNat_two_pow_mul (Nat.succ_pos m)]
    have hcond : padicValNat 2 (ψ m + 1) % d = k ↔ padicValNat 2 (m + 1) % d = 0 := by
      rw [hval, add_mod_eq_self_iff hd hk]
    have hite_pow :
        (if padicValNat 2 (m + 1) % d = 0 then (1 : K) else 0) ^ 2 ^ k =
          if padicValNat 2 (ψ m + 1) % d = k then (1 : K) else 0 := by
      simp only [hcond]
      split_ifs <;> simp
    dsimp only [Xinv]
    rw [single_one_pow, mul_one, HahnSeries.single_pow, nsmul_eq_mul, hite_pow,
      HahnSeries.single_mul_single, one_mul, ← Nat.cast_mul, ← Nat.cast_add]
    congr 2
    dsimp only [ψ]
    rw [Nat.add_comm]
  let g : ℕ → LaurentSeries K := fun n ↦
    HahnSeries.single (n : ℤ) (if padicValNat 2 (n + 1) % d = k then (1 : K) else 0)
  have hvanish : ∀ n ∉ Set.range ψ, g n = 0 := by
    intro n hn
    dsimp only [g]
    suffices hne : padicValNat 2 (n + 1) % d ≠ k by
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), HahnSeries.single_eq_zero]
    intro heq
    apply hn
    have hle : k ≤ padicValNat 2 (n + 1) := by
      rw [← heq]
      exact Nat.mod_le _ d
    have hdvd : 2 ^ k ∣ n + 1 :=
      (two_pow_dvd_iff_le_padicValNat (by omega : n + 1 ≠ 0)).mpr hle
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have hq' : q = 0 := by omega
      rw [hq', mul_zero] at hq
      omega
    refine ⟨q - 1, ?_⟩
    dsimp only [ψ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hq_split : 2 ^ k * q = 2 ^ k * (q - 1) + 2 ^ k := by
      calc
        2 ^ k * q = 2 ^ k * (q - 1 + 1) := by congr 1; omega
        _ = 2 ^ k * (q - 1) + 2 ^ k := by ring
    omega
  have hcomp : g ∘ ψ = fun m : ℕ ↦ Xinv ^ (2 ^ k - 1) *
      (HahnSeries.single (m : ℤ)
        (if padicValNat 2 (m + 1) % d = 0 then (1 : K) else 0) : LaurentSeries K) ^ 2 ^ k := by
    funext m
    exact (hterm m).symm
  have hg : HasSum g (Xinv ^ (2 ^ k - 1) * b ^ 2 ^ k) :=
    (hψ_inj.hasSum_iff hvanish).mp (hcomp ▸ hmul)
  have hmod : HasSum g (modSubseries K d k) :=
    LaurentSeries.hasSum_single_ofPowerSeries _
  exact hmod.unique hg

/-- Summing all residue classes `k < d` gives the geometric series `(1 - t⁻¹)⁻¹`. -/
theorem sum_modSubseries_eq_inv_one_sub_Xinv {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range d, modSubseries K d k = (1 - HahnSeries.single (1 : ℤ) (1 : K))⁻¹ := by
  let S : LaurentSeries K := ∑ k ∈ Finset.range d, modSubseries K d k
  let Xinv : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  have hcoeff_S_neg : ∀ {z : ℤ}, z < 0 → S.coeff z = 0 := by
    intro z hz
    dsimp only [S]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [modSubseries_def, HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨n, hn⟩
    simp only [Nat.castOrderEmbedding_apply] at hn
    omega
  have hcoeff_S_nat : ∀ n : ℕ, S.coeff (n : ℤ) = 1 := by
    intro n
    dsimp only [S]
    rw [HahnSeries.coeff_sum]
    have hlt : padicValNat 2 (n + 1) % d < d := Nat.mod_lt _ hd
    rw [Finset.sum_eq_single (padicValNat 2 (n + 1) % d)]
    · rw [modSubseries_def, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      exact ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)
    · intro k _ hne
      rw [modSubseries_def, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hne)
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hlt)).elim
  have hmul : (1 - Xinv) * S = 1 := by
    ext z
    rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      HahnSeries.coeff_one]
    by_cases hz : z < 0
    · rw [hcoeff_S_neg hz, hcoeff_S_neg (by omega), sub_zero]
      split_ifs with h0
      · omega
      · rfl
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz)
      rcases n with _ | n
      · rw [hcoeff_S_nat 0, Nat.cast_zero, show (0 : ℤ) - 1 = -1 from rfl,
          hcoeff_S_neg (by decide), sub_zero]
        split_ifs with h0
        · rfl
        · exact False.elim (h0 rfl)
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, hcoeff_S_nat (n + 1),
          hcoeff_S_nat n, sub_self]
        split_ifs with h0
        · omega
        · rfl
  exact eq_inv_of_mul_eq_one_right hmul

/-- For `d ≥ 2`, `baseSubseries K d` satisfies a polynomial equation of exact degree `2 ^ (d - 1)`
over `RatFunc K` in characteristic `2`. -/
theorem baseSubseries_eval_poly_eq_zero {K : Type*} [Field K] [CharP K 2] {d : ℕ} (hd : 2 ≤ d) :
    ∃ Q : Polynomial (RatFunc K), Q.natDegree = 2 ^ (d - 1) ∧
      Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := K)) (baseSubseries K d) Q = 0 := by
  let XinvRF : RatFunc K := (RatFunc.X : RatFunc K)⁻¹
  let Q : Polynomial (RatFunc K) :=
    (∑ k ∈ Finset.range d, Polynomial.C (XinvRF ^ (2 ^ k - 1)) * Polynomial.X ^ (2 ^ k)) -
      Polynomial.C ((1 - XinvRF)⁻¹)
  refine ⟨Q, ?_, ?_⟩
  · have hd_split : d = (d - 1) + 1 := by omega
    let lead : Polynomial (RatFunc K) :=
      Polynomial.C (XinvRF ^ (2 ^ (d - 1) - 1)) * Polynomial.X ^ (2 ^ (d - 1))
    let rest : Polynomial (RatFunc K) :=
      (∑ k ∈ Finset.range (d - 1),
        Polynomial.C (XinvRF ^ (2 ^ k - 1)) * Polynomial.X ^ (2 ^ k)) -
        Polynomial.C ((1 - XinvRF)⁻¹)
    have hQ : Q = lead + rest := by
      dsimp only [Q, lead, rest]
      conv_lhs => rw [hd_split, Finset.sum_range_succ]
      ring
    have hlead_coeff_ne : XinvRF ^ (2 ^ (d - 1) - 1) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
    have hlead_deg : lead.natDegree = 2 ^ (d - 1) := by
      dsimp only [lead]
      rw [Polynomial.natDegree_C_mul_X_pow _ _ hlead_coeff_ne]
    have hrest_lt : rest.natDegree < lead.natDegree := by
      rw [hlead_deg]
      dsimp only [rest]
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le
          (Finset.range (d - 1)) (n := 2 ^ (d - 1) - 1) _ fun k hk ↦ ?_) ?_
        · have hklt : k < d - 1 := Finset.mem_range.mp hk
          have hle1 :
              (Polynomial.C (XinvRF ^ (2 ^ k - 1)) * Polynomial.X ^ (2 ^ k)).natDegree ≤
                2 ^ k :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
          have hpow_lt : 2 ^ k < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by omega) hklt
          omega
        · have hpos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
          omega
      · rw [Polynomial.natDegree_C]
        exact Nat.two_pow_pos (d - 1)
    rw [hQ, add_comm, Polynomial.natDegree_add_eq_right_of_natDegree_lt hrest_lt, hlead_deg]
  · dsimp only [Q]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_C]
    have hsum :
        Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := K)) (baseSubseries K d)
            (∑ k ∈ Finset.range d, Polynomial.C (XinvRF ^ (2 ^ k - 1)) * Polynomial.X ^ (2 ^ k)) =
          ∑ k ∈ Finset.range d, modSubseries K d k := by
      change (Polynomial.eval₂RingHom (LaurentSeries.ratFuncAtInf (K := K))
          (baseSubseries K d))
          (∑ k ∈ Finset.range d, Polynomial.C (XinvRF ^ (2 ^ k - 1)) * Polynomial.X ^ (2 ^ k)) =
        ∑ k ∈ Finset.range d, modSubseries K d k
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      change Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := K)) (baseSubseries K d)
          (Polynomial.C (XinvRF ^ (2 ^ k - 1)) * Polynomial.X ^ (2 ^ k)) = modSubseries K d k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_pow]
      dsimp only [XinvRF]
      rw [ratFuncAtInf_X_inv]
      exact (modSubseries_eq_Xinv_pow_mul_baseSubseries_pow (by omega)
        (Finset.mem_range.mp hk)).symm
    have hC : LaurentSeries.ratFuncAtInf ((1 - XinvRF)⁻¹) =
        (1 - HahnSeries.single (1 : ℤ) (1 : K))⁻¹ := by
      dsimp only [XinvRF]
      rw [map_inv₀, map_sub, map_one, ratFuncAtInf_X_inv]
    rw [hsum, hC, sum_modSubseries_eq_inv_one_sub_Xinv (by omega), sub_self]

/-- Exact algebraic decomposition of `seriesGamma ε` in terms of rational prefix terms and
`2 ^ l`-th powers of `modSubseries K d k` (`k < d`) for any sequence `ε` of type `(l, d)` over a
field of characteristic `2`. -/
theorem seriesGamma_decomp {K : Type*} [Field K] [CharP K 2] {ε : ℕ → K} {l d : ℕ}
    (h : IsTypeOf ε l d) :
    seriesGamma ε =
      (∑ r ∈ Finset.range l,
        LaurentSeries.polyAtInf (Polynomial.C (ε r)) *
          (HahnSeries.single (1 : ℤ) (1 : K)) ^ (2 ^ r - 1) *
          (1 - HahnSeries.single (1 : ℤ) (1 : K) ^ 2 ^ (r + 1))⁻¹) +
        ∑ k ∈ Finset.range d,
          LaurentSeries.polyAtInf (Polynomial.C (ε (l + k))) *
            (HahnSeries.single (1 : ℤ) (1 : K)) ^ (2 ^ l - 1) *
            (modSubseries K d k) ^ (2 ^ l) := by
  obtain ⟨hd_pos, hper⟩ := (isTypeOf_def ε l d).mp h
  let Xinv : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  let fPrefix : ℕ → ℕ → LaurentSeries K := fun r n ↦
    if padicValNat 2 (n + 1) = r then HahnSeries.single (n : ℤ) (ε r) else 0
  let fTail : ℕ → ℕ → LaurentSeries K := fun k n ↦
    if l ≤ padicValNat 2 (n + 1) ∧ (padicValNat 2 (n + 1) - l) % d = k then
      HahnSeries.single (n : ℤ) (ε (l + k)) else 0
  have hPref : ∀ r ∈ Finset.range l,
      HasSum (fPrefix r)
        (LaurentSeries.polyAtInf (Polynomial.C (ε r)) * Xinv ^ (2 ^ r - 1) *
          (1 - Xinv ^ 2 ^ (r + 1))⁻¹) := by
    intro r _
    have hgeom :
        HasSum (fun m : ℕ ↦ (HahnSeries.single ((2 ^ (r + 1) * m : ℕ) : ℤ) (1 : K) :
            LaurentSeries K))
          (1 - HahnSeries.single ((2 ^ (r + 1) : ℕ) : ℤ) (1 : K))⁻¹ :=
      LaurentSeries.hasSum_geom_single_pow Nat.one_le_two_pow
    have hden : (1 - HahnSeries.single ((2 ^ (r + 1) : ℕ) : ℤ) (1 : K) : LaurentSeries K) =
        1 - Xinv ^ 2 ^ (r + 1) := by
      dsimp only [Xinv]
      rw [single_one_pow, mul_one]
    rw [hden] at hgeom
    let coeff0 : LaurentSeries K :=
      LaurentSeries.polyAtInf (Polynomial.C (ε r)) * Xinv ^ (2 ^ r - 1)
    have hmul := hgeom.mul_left coeff0
    let φ : ℕ → ℕ := fun m ↦ 2 ^ (r + 1) * m + (2 ^ r - 1)
    have hφ_inj : Function.Injective φ := by
      intro m₁ m₂ hm
      dsimp only [φ] at hm
      have hmul_eq : 2 ^ (r + 1) * m₁ = 2 ^ (r + 1) * m₂ := by omega
      exact Nat.mul_left_cancel (Nat.two_pow_pos (r + 1)) hmul_eq
    have hcomp : fPrefix r ∘ φ = fun m : ℕ ↦
        coeff0 * (HahnSeries.single ((2 ^ (r + 1) * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) := by
      funext m
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hφ1 : φ m + 1 = 2 ^ r * (2 * m + 1) := by
        dsimp only [φ]
        have hcalc : 2 ^ (r + 1) * m + 2 ^ r = 2 ^ r * (2 * m + 1) := by
          rw [pow_succ']
          ring
        omega
      have hval : padicValNat 2 (φ m + 1) = r := by
        rw [hφ1, padicValNat_two_pow_mul (by omega)]
        have hndvd : ¬ 2 ∣ 2 * m + 1 := by omega
        have hv0 : padicValNat 2 (2 * m + 1) = 0 := by
          rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
        rw [hv0, add_zero]
      dsimp only [Function.comp_def, fPrefix, coeff0, Xinv]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hval hne), LaurentSeries.polyAtInf_C,
        HahnSeries.C_apply, single_one_pow, mul_one, HahnSeries.single_mul_single, zero_add,
        mul_one, HahnSeries.single_mul_single, mul_one]
      rw [← Nat.cast_add]
      congr 2
      dsimp only [φ]
      rw [Nat.add_comm]
    have hvanish : ∀ n ∉ Set.range φ, fPrefix r n = 0 := by
      intro n hn
      dsimp only [fPrefix]
      suffices hne : padicValNat 2 (n + 1) ≠ r from
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)
      intro heq
      apply hn
      have hdvd : 2 ^ r ∣ n + 1 :=
        (two_pow_dvd_iff_le_padicValNat (by omega : n + 1 ≠ 0)).mpr heq.ge
      obtain ⟨q, hq⟩ := hdvd
      have hndvd2 : ¬ 2 ^ (r + 1) ∣ n + 1 := by
        intro h2
        have hle := (two_pow_dvd_iff_le_padicValNat (by omega : n + 1 ≠ 0)).mp h2
        omega
      have hq_odd : q % 2 = 1 := by
        by_contra hq_even
        have h2q : 2 ∣ q := by omega
        obtain ⟨t, ht⟩ := h2q
        apply hndvd2
        refine ⟨t, ?_⟩
        rw [hq, ht, pow_succ']
        ring
      refine ⟨q / 2, ?_⟩
      dsimp only [φ]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hq_eq : n + 1 = 2 ^ (r + 1) * (q / 2) + 2 ^ r := by
        have hq_split : q = 2 * (q / 2) + 1 := by omega
        calc
          n + 1 = 2 ^ r * (2 * (q / 2) + 1) := by conv_lhs => rw [hq, hq_split]
          _ = 2 ^ (r + 1) * (q / 2) + 2 ^ r := by rw [pow_succ']; ring
      omega
    exact (hφ_inj.hasSum_iff hvanish).mp (hcomp ▸ hmul)
  have hTail : ∀ k ∈ Finset.range d,
      HasSum (fTail k)
        (LaurentSeries.polyAtInf (Polynomial.C (ε (l + k))) * Xinv ^ (2 ^ l - 1) *
          (modSubseries K d k) ^ (2 ^ l)) := by
    intro k _
    have hmod : HasSum
        (fun m : ℕ ↦ (HahnSeries.single (m : ℤ)
          (if padicValNat 2 (m + 1) % d = k then (1 : K) else 0) : LaurentSeries K))
        (modSubseries K d k) :=
      LaurentSeries.hasSum_single_ofPowerSeries _
    have hpow := hasSum_pow_two_pow hmod l
    let coeff0 : LaurentSeries K :=
      LaurentSeries.polyAtInf (Polynomial.C (ε (l + k))) * Xinv ^ (2 ^ l - 1)
    have hmul := hpow.mul_left coeff0
    let ψ : ℕ → ℕ := fun m ↦ 2 ^ l * m + (2 ^ l - 1)
    have hψ_inj : Function.Injective ψ := by
      intro m₁ m₂ hm
      dsimp only [ψ] at hm
      have hmul_eq : 2 ^ l * m₁ = 2 ^ l * m₂ := by omega
      exact Nat.mul_left_cancel (Nat.two_pow_pos l) hmul_eq
    have hcomp : fTail k ∘ ψ = fun m : ℕ ↦ coeff0 *
        (HahnSeries.single (m : ℤ)
          (if padicValNat 2 (m + 1) % d = k then (1 : K) else 0) : LaurentSeries K) ^ 2 ^ l := by
      funext m
      have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have hψ1 : ψ m + 1 = 2 ^ l * (m + 1) := by
        dsimp only [ψ]
        have hmul_eq : 2 ^ l * (m + 1) = 2 ^ l * m + 2 ^ l := by ring
        omega
      have hval : padicValNat 2 (ψ m + 1) = l + padicValNat 2 (m + 1) := by
        rw [hψ1, padicValNat_two_pow_mul (Nat.succ_pos m)]
      have hcond : (l ≤ padicValNat 2 (ψ m + 1) ∧ (padicValNat 2 (ψ m + 1) - l) % d = k) ↔
          padicValNat 2 (m + 1) % d = k := by
        rw [hval]
        simp
      dsimp only [Function.comp_def, fTail, coeff0, Xinv]
      rw [LaurentSeries.polyAtInf_C, HahnSeries.C_apply, single_one_pow, mul_one,
        HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.single_pow, nsmul_eq_mul,
        HahnSeries.single_mul_single]
      by_cases hm_cond : padicValNat 2 (m + 1) % d = k
      · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (hcond.mpr hm_cond) hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd hm_cond hne), one_pow, mul_one,
          ← Nat.cast_mul, ← Nat.cast_add]
        congr 2
        dsimp only [ψ]
        rw [Nat.add_comm]
      · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (hcond.mp heq) hm_cond),
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hm_cond),
          zero_pow (Nat.two_pow_pos l).ne', mul_zero, HahnSeries.single_eq_zero]
    have hvanish : ∀ n ∉ Set.range ψ, fTail k n = 0 := by
      intro n hn
      dsimp only [fTail]
      suffices hnot : ¬ (l ≤ padicValNat 2 (n + 1) ∧ (padicValNat 2 (n + 1) - l) % d = k) from
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hnot)
      rintro ⟨hle, _⟩
      apply hn
      have hdvd : 2 ^ l ∣ n + 1 :=
        (two_pow_dvd_iff_le_padicValNat (by omega : n + 1 ≠ 0)).mpr hle
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq' : q = 0 := by omega
        rw [hq', mul_zero] at hq
        omega
      refine ⟨q - 1, ?_⟩
      dsimp only [ψ]
      have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have hq_split : 2 ^ l * q = 2 ^ l * (q - 1) + 2 ^ l := by
        calc
          2 ^ l * q = 2 ^ l * (q - 1 + 1) := by congr 1; omega
          _ = 2 ^ l * (q - 1) + 2 ^ l := by ring
      omega
    exact (hψ_inj.hasSum_iff hvanish).mp (hcomp ▸ hmul)
  have hsum_all :
      HasSum (fun n : ℕ ↦ (∑ r ∈ Finset.range l, fPrefix r n) + ∑ k ∈ Finset.range d, fTail k n)
        ((∑ r ∈ Finset.range l,
          LaurentSeries.polyAtInf (Polynomial.C (ε r)) * Xinv ^ (2 ^ r - 1) *
            (1 - Xinv ^ 2 ^ (r + 1))⁻¹) +
          ∑ k ∈ Finset.range d,
            LaurentSeries.polyAtInf (Polynomial.C (ε (l + k))) * Xinv ^ (2 ^ l - 1) *
              (modSubseries K d k) ^ (2 ^ l)) :=
    (hasSum_sum hPref).add (hasSum_sum hTail)
  have hpointwise : ∀ n : ℕ,
      (∑ r ∈ Finset.range l, fPrefix r n) + ∑ k ∈ Finset.range d, fTail k n =
        HahnSeries.single (n : ℤ) (derivedSeq ε n) := by
    intro n
    let v := padicValNat 2 (n + 1)
    by_cases hvl : v < l
    · have h1 : ∑ r ∈ Finset.range l, fPrefix r n = HahnSeries.single (n : ℤ) (ε v) := by
        rw [Finset.sum_eq_single v]
        · dsimp only [fPrefix, v]
          exact ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)
        · intro r _ hrv
          dsimp only [fPrefix, v]
          exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hrv)
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hvl)).elim
      have h2 : ∑ k ∈ Finset.range d, fTail k n = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [fTail, v]
        exact ite_eq_right_iff.mpr (by omega)
      rw [h1, h2, add_zero, derivedSeq_apply]
    · have hlv : l ≤ v := not_lt.mp hvl
      have h1 : ∑ r ∈ Finset.range l, fPrefix r n = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrl : r < l := Finset.mem_range.mp hr
        dsimp only [fPrefix, v]
        exact ite_eq_right_iff.mpr (by omega)
      let k0 : ℕ := (v - l) % d
      have hk0 : k0 < d := Nat.mod_lt _ hd_pos
      have h2 : ∑ k ∈ Finset.range d, fTail k n = HahnSeries.single (n : ℤ) (ε (l + k0)) := by
        rw [Finset.sum_eq_single k0]
        · dsimp only [fTail, v, k0]
          exact ite_eq_left_iff.mpr (fun hne ↦ absurd ⟨hlv, rfl⟩ hne)
        · intro k _ hkk0
          dsimp only [fTail, v, k0]
          exact ite_eq_right_iff.mpr (by rintro ⟨_, hk'⟩; exact False.elim (hkk0 hk'.symm))
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hk0)).elim
      have heps : ε (l + k0) = ε v := by
        have hdiv : ((v - l) / d) * d + k0 = v - l := by
          dsimp only [k0]
          rw [mul_comm]
          exact Nat.div_add_mod (v - l) d
        have hv_eq : v = (l + k0) + ((v - l) / d) * d := by omega
        rw [hv_eq]
        exact (isTypeOf_add_mul h ((v - l) / d) (Nat.le_add_right l k0)).symm
      rw [h1, zero_add, h2, heps, derivedSeq_apply]
  have hgamma : HasSum (fun n : ℕ ↦ (HahnSeries.single (n : ℤ) (derivedSeq ε n) :
      LaurentSeries K)) (seriesGamma ε) :=
    hasSum_seriesGamma ε
  simp_rw [hpointwise] at hsum_all
  exact hgamma.unique hsum_all

/-- Unconditional degree-`2 ^ (d - 1)` algebraicity of `seriesGamma ε` over `RatFunc K` for any
field `K` of characteristic `2` and any `ε` of type `(l, d)` (`d ≥ 2`). -/
theorem seriesGamma_algebraic_of_isTypeOf {K : Type*} [Field K] [CharP K 2] {ε : ℕ → K}
    {l d : ℕ} (hd : 2 ≤ d) (h : IsTypeOf ε l d) :
    ∃ P : Polynomial (RatFunc K), P.natDegree = 2 ^ (d - 1) ∧
      Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := K)) (seriesGamma ε) P = 0 := by
  obtain ⟨hd_pos, _⟩ := (isTypeOf_def ε l d).mp h
  let _ : Algebra (RatFunc K) (LaurentSeries K) :=
    (LaurentSeries.ratFuncAtInf (K := K)).toAlgebra
  let b : LaurentSeries K := baseSubseries K d
  obtain ⟨Q, hQdeg, hQeval⟩ := baseSubseries_eval_poly_eq_zero (K := K) hd
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    have hpos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
    omega
  have hb_alg : IsAlgebraic (RatFunc K) b := ⟨Q, hQne, hQeval⟩
  have hb_int : IsIntegral (RatFunc K) b := hb_alg.isIntegral
  let E : IntermediateField (RatFunc K) (LaurentSeries K) :=
    IntermediateField.adjoin (RatFunc K) {b}
  have _ : FiniteDimensional (RatFunc K) E := IntermediateField.adjoin.finiteDimensional hb_int
  have hE_finrank : Module.finrank (RatFunc K) E ≤ 2 ^ (d - 1) := by
    rw [IntermediateField.adjoin.finrank hb_int, ← hQdeg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc K) b hQeval) hQne
  have hXinv_mem : HahnSeries.single (1 : ℤ) (1 : K) ∈ E := by
    rw [← ratFuncAtInf_X_inv (K := K)]
    exact E.algebraMap_mem (RatFunc.X)⁻¹
  have hC_mem : ∀ c : K, LaurentSeries.polyAtInf (Polynomial.C c) ∈ E := fun c ↦ by
    rw [← LaurentSeries.ratFuncAtInf_algebraMap (Polynomial.C c)]
    exact E.algebraMap_mem (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c))
  have hgeom_mem : ∀ r : ℕ, (1 - HahnSeries.single (1 : ℤ) (1 : K) ^ 2 ^ (r + 1))⁻¹ ∈ E :=
    fun r ↦ by
      have hrf : (1 - HahnSeries.single (1 : ℤ) (1 : K) ^ 2 ^ (r + 1))⁻¹ =
          LaurentSeries.ratFuncAtInf ((1 - (RatFunc.X : RatFunc K)⁻¹ ^ 2 ^ (r + 1))⁻¹) := by
        symm
        rw [map_inv₀, map_sub, RingHom.map_one, map_pow, ratFuncAtInf_X_inv]
      rw [hrf]
      exact E.algebraMap_mem _
  have hb_mem : b ∈ E := IntermediateField.mem_adjoin_simple_self (RatFunc K) b
  have hmod_mem : ∀ k < d, modSubseries K d k ∈ E := fun k hk ↦ by
    rw [modSubseries_eq_Xinv_pow_mul_baseSubseries_pow hd_pos hk]
    exact E.mul_mem (E.pow_mem hXinv_mem (2 ^ k - 1 : ℕ)) (E.pow_mem hb_mem (2 ^ k : ℕ))
  have hγ_mem : seriesGamma ε ∈ E := by
    rw [seriesGamma_decomp h]
    refine E.add_mem (E.sum_mem fun r _ ↦ ?_) (E.sum_mem fun k hk ↦ ?_)
    · exact E.mul_mem (E.mul_mem (hC_mem _) (E.pow_mem hXinv_mem (2 ^ r - 1 : ℕ)))
        (hgeom_mem r)
    · exact E.mul_mem (E.mul_mem (hC_mem _) (E.pow_mem hXinv_mem (2 ^ l - 1 : ℕ)))
        (E.pow_mem (hmod_mem k (Finset.mem_range.mp hk)) (2 ^ l : ℕ))
  let γE : E := ⟨seriesGamma ε, hγ_mem⟩
  have hγE_int : IsIntegral (RatFunc K) γE := Algebra.IsIntegral.isIntegral γE
  let M : Polynomial (RatFunc K) := minpoly (RatFunc K) γE
  have hM_pos : 1 ≤ M.natDegree := minpoly.natDegree_pos hγE_int
  have hM_le : M.natDegree ≤ 2 ^ (d - 1) := (minpoly.natDegree_le γE).trans hE_finrank
  have hM_ne : M ≠ 0 := minpoly.ne_zero hγE_int
  have hM_aeval : Polynomial.aeval (seriesGamma ε) M = 0 := by
    have h0 : Polynomial.aeval γE M = 0 := minpoly.aeval (RatFunc K) γE
    have h1 := congrArg E.val h0
    rw [← Polynomial.aeval_algHom_apply E.val γE M, map_zero] at h1
    exact h1
  refine ⟨M * Polynomial.X ^ (2 ^ (d - 1) - M.natDegree), ?_, ?_⟩
  · rw [Polynomial.natDegree_mul_X_pow (2 ^ (d - 1) - M.natDegree) hM_ne]
    omega
  · rw [Polynomial.eval₂_mul, show Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := K))
        (seriesGamma ε) M = Polynomial.aeval (seriesGamma ε) M from rfl,
      hM_aeval, zero_mul]

/-- **Unconditional resolution of the paper's conjecture (`main.tex` L243)**: for any `l ≥ 0`,
`d ≥ 2`, and sequence `ε` of type `(l, d)` over an arbitrary type `α`, there exist `s` with
`l + d ≤ 2 ^ s`, an embedding `ι : Set.range ε ↪ GaloisField 2 s`, and a polynomial `P` over
`(GaloisField 2 s)(t)` of degree `2 ^ (d - 1)` annihilating the induced series `seriesGamma`. -/
theorem conjecture_true_exists_galoisField {α : Type*} {ε : ℕ → α} {l d : ℕ} (hd : 2 ≤ d)
    (h : IsTypeOf ε l d) :
    ∃ (s : ℕ) (ι : Set.range ε ↪ GaloisField 2 s)
        (P : Polynomial (RatFunc (GaloisField 2 s))),
      l + d ≤ 2 ^ s ∧ P.natDegree = 2 ^ (d - 1) ∧
        Polynomial.eval₂ (LaurentSeries.ratFuncAtInf (K := GaloisField 2 s))
          (seriesGamma fun n ↦ ι ⟨ε n, n, rfl⟩) P = 0 := by
  classical
  obtain ⟨hd_pos, hper⟩ := (isTypeOf_def ε l d).mp h
  let s : ℕ := l + d
  have hs_ne : s ≠ 0 := by dsimp only [s]; omega
  have hs_le : l + d ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have hsub : Set.range ε ⊆ (Finset.image ε (Finset.range (l + d)) : Set α) := by
    rintro _ ⟨n, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    by_cases hn : n < l + d
    · exact ⟨n, Finset.mem_range.mpr hn, rfl⟩
    · have hln : l ≤ n := by omega
      let r : ℕ := (n - l) % d
      have hr : r < d := Nat.mod_lt _ hd_pos
      refine ⟨l + r, Finset.mem_range.mpr (by omega), ?_⟩
      have hdiv : ((n - l) / d) * d + r = n - l := by
        dsimp only [r]
        rw [mul_comm]
        exact Nat.div_add_mod (n - l) d
      have hmul : n = (l + r) + ((n - l) / d) * d := by omega
      conv_rhs => rw [hmul]
      exact (isTypeOf_add_mul h ((n - l) / d) (Nat.le_add_right l r)).symm
  have hfin_range : (Set.range ε).Finite :=
    ((Finset.image ε (Finset.range (l + d))).finite_toSet).subset hsub
  have _ : Fintype (Set.range ε) := hfin_range.fintype
  have _ : Fintype (GaloisField 2 s) := Fintype.ofFinite (GaloisField 2 s)
  have hcard_le : Fintype.card (Set.range ε) ≤ Fintype.card (GaloisField 2 s) := by
    have h1 : Fintype.card (Set.range ε) ≤ (Finset.image ε (Finset.range (l + d))).card := by
      rw [← Set.toFinset_card]
      exact Finset.card_le_card fun x hx ↦
        Finset.mem_coe.mp (hsub (Set.mem_toFinset.mp hx))
    have h2 : (Finset.image ε (Finset.range (l + d))).card ≤ l + d :=
      Finset.card_image_le.trans_eq (Finset.card_range (l + d))
    have h3 : Fintype.card (GaloisField 2 s) = 2 ^ s := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 s hs_ne]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hε' : IsTypeOf (fun n ↦ ι ⟨ε n, n, rfl⟩) l d := by
    rw [isTypeOf_def]
    refine ⟨hd_pos, fun n hn ↦ ?_⟩
    exact congrArg ι (Subtype.ext (hper n hn))
  obtain ⟨P, hPdeg, hPeval⟩ := seriesGamma_algebraic_of_isTypeOf hd hε'
  exact ⟨s, ι, P, hs_le, hPdeg, hPeval⟩

/-- Direct Christol-theorem algebraicity of the formal power series
`PowerSeries.mk (derivedSeq fun n ↦ ι ⟨ε n, n, rfl⟩)` over `(GaloisField 2 s)[X]`
(`main.tex` L240). -/
theorem powerSeries_isAlgebraic_via_christol {α : Type*} {ε : ℕ → α} {l d : ℕ}
    (h : IsTypeOf ε l d) (s : ℕ) (ι : Set.range ε → GaloisField 2 s) :
    IsAlgebraic (Polynomial (GaloisField 2 s))
      (PowerSeries.mk (derivedSeq fun n ↦ ι ⟨ε n, n, rfl⟩)) := by
  obtain ⟨hd_pos, hper⟩ := (isTypeOf_def ε l d).mp h
  let ε' : ℕ → GaloisField 2 s := fun n ↦ ι ⟨ε n, n, rfl⟩
  have hε' : IsTypeOf ε' l d := by
    rw [isTypeOf_def]
    refine ⟨hd_pos, fun n hn ↦ ?_⟩
    dsimp only [ε']
    congr 1
    exact Subtype.ext (hper n hn)
  have haut2 : TauCeti.IsAutomatic 2 (derivedSeq ε') := derivedSeq_isAutomatic_two hε'
  have _ : Fintype (GaloisField 2 s) := Fintype.ofFinite (GaloisField 2 s)
  let m : ℕ := Module.finrank (ZMod 2) (GaloisField 2 s)
  have hm : 0 < m := Module.finrank_pos
  have hcard : Fintype.card (GaloisField 2 s) = 2 ^ m := by
    rw [Module.card_fintype (Module.finBasis (ZMod 2) (GaloisField 2 s)), ZMod.card,
      Fintype.card_fin]
  have haut_pow : TauCeti.IsAutomatic (2 ^ m) (derivedSeq ε') :=
    (TauCeti.isAutomatic_pow_iff le_rfl hm).mpr haut2
  have haut_card : TauCeti.IsAutomatic (Fintype.card (GaloisField 2 s))
      (fun n ↦ PowerSeries.coeff n (PowerSeries.mk (derivedSeq ε'))) := by
    simp_rw [PowerSeries.coeff_mk]
    convert haut_pow using 1
  exact PowerSeries.isAlgebraic_of_isAutomatic_coeff haut_card

end ConjectureProof

end Papers.arxiv_2212_00516
