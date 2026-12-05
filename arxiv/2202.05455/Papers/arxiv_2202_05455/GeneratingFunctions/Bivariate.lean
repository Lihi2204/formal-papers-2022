module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v1), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_05455.GeneratingFunctions.Univariate

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bivariate Deepest-Node Series and Lambert Representation

This module formalizes the bivariate level generating series $p_h(z, t)$, the bivariate
deepest-node generating series $G(z, t)$, the auxiliary series $R(v, t)$, and the Lambert
double-sum transformation from Helmut Prodinger's paper
*"Deepest nodes in marked ordered trees"* (`arXiv:2202.05455v1`, Sections 2–3).

## Main declarations

- **Bivariate level and deepest-node series**:
  - `Papers.arxiv_2202_05455.bivariateLevelSeries`: level series
    $p_h(z, t) \in (R[t])\llbracket z \rrbracket$ with $p_1(z, t) = z t$,
    $p_2(z, t) = \frac{z}{1 - z t}$, and
    $p_{h+1}(z, t) = -z + \frac{z(2 - z)}{1 - p_h(z, t)}$ for $h \ge 2$.
  - `Papers.arxiv_2202_05455.evalTRingHom`, `Papers.arxiv_2202_05455.liftSeriesRingHom`:
    coefficientwise evaluation at $t = t_0$ and lifting
    $R\llbracket z \rrbracket \to+* (R[t])\llbracket z \rrbracket$,
    satisfying $p_h(z, 1) = A_h(z)$ (`evalTRingHom_one_bivariateLevelSeries`) and
    $p_h(z, 0) = p_{h-1}(z, 1)$ (`evalTRingHom_zero_bivariateLevelSeries`).
  - `Papers.arxiv_2202_05455.deepestLevelIncrement`,
    `Papers.arxiv_2202_05455.deepestPartialSum`,
    `Papers.arxiv_2202_05455.bivariateDeepestSeries`: bivariate deepest-node series
    $G(z, t) = z t + \sum_{h \ge 2} \bigl(p_h(z, t) - p_h(z, 0)\bigr)$, with
    $G(z, 1) = A(z)$ (`evalTRingHom_one_bivariateDeepestSeries`).
- **Auxiliary series $R(v, t)$ and Lambert double sum**:
  - `Papers.arxiv_2202_05455.rSeries`: auxiliary series
    $R(v, t) = \frac{-v^2 + vt - 3v + t - 1}{v^2 t - v^2 + vt - 3v - 1}$, with closed form
    `bivariateLevelSeries_subst_zSubV_rSeries` for $p_h(z(v), t)$ ($h \ge 2$).
  - `Papers.arxiv_2202_05455.bivariateLevelSeries_sub_evalAtZeroT_subst_zSubV`,
    `Papers.arxiv_2202_05455.lambertTermV`, `Papers.arxiv_2202_05455.lambertSeriesV`,
    `Papers.arxiv_2202_05455.lambert_double_sum_vSeries`: Lambert series transformation of
    $G(z(v), t) - z(v) t$.

## Source correspondence

- Section 2 (`Enumeration`, second half): `bivariateLevelSeries`,
  `evalTRingHom_zero_bivariateLevelSeries`, `evalTRingHom_one_bivariateLevelSeries`,
  `bivariateDeepestSeries`, `hasSum_bivariateDeepestSeries`,
  `evalTRingHom_one_bivariateDeepestSeries`, `rSeries`, `bivariateLevelSeries_subst_zSubV_rSeries`.
- Section 3 (`Continuing with exact analysis`, first half):
  `bivariateLevelSeries_sub_evalAtZeroT_subst_zSubV`, `lambert_double_sum_vSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2202_05455

section BivariateHelpers

private lemma inverse_eq_of_mul_eq_one' {A : Type*} [CommRing A] {u v : A} (h : u * v = 1) :
    Ring.inverse u = v := by
  have hu : IsUnit u := IsUnit.of_mul_eq_one (a := u) (b := v) h
  rw [← one_mul v, ← Ring.inverse_mul_cancel u hu, mul_assoc, h, mul_one]

private lemma isUnit_powerSeries_of_constantCoeff_eq_one' {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 1) : IsUnit u :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)

private lemma subst_inverse_of_constantCoeff_eq_one' {R : Type*} [CommRing R] {a u : R⟦X⟧}
    (ha : PowerSeries.HasSubst a) (hu : PowerSeries.constantCoeff u = 1) :
    (Ring.inverse u).subst a = Ring.inverse (u.subst a) := by
  have hunit : IsUnit u := isUnit_powerSeries_of_constantCoeff_eq_one' hu
  refine (inverse_eq_of_mul_eq_one' ?_).symm
  rw [← PowerSeries.subst_mul ha, Ring.mul_inverse_cancel u hunit, PowerSeries.subst_one]

private lemma ringHom_map_inverse {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {u : A} (hu : IsUnit u) : φ (Ring.inverse u) = Ring.inverse (φ u) := by
  refine (inverse_eq_of_mul_eq_one' ?_).symm
  rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one]

private lemma inverse_mul_inverse_of_isUnit' {A : Type*} [CommRing A] {u v : A}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u * Ring.inverse v = Ring.inverse (u * v) := by
  refine (inverse_eq_of_mul_eq_one' ?_).symm
  calc
    (u * v) * (Ring.inverse u * Ring.inverse v)
        = (u * Ring.inverse u) * (v * Ring.inverse v) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel u hu, Ring.mul_inverse_cancel v hv, mul_one]

private noncomputable def geomSeries {R : Type*} [CommRing R] (a : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (a ^ k)

private lemma coeff_geomSeries {R : Type*} [CommRing R] (a : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (geomSeries a) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (a ^ k) :=
  PowerSeries.coeff_mk n _

private lemma X_pow_dvd_geomSeries_sub_sum {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (M : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (M + 1) ∣ geomSeries a - ∑ k ∈ Finset.range (M + 1), a ^ k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_geomSeries, map_sum,
    ← Finset.sum_sdiff (Finset.range_mono (by omega : m + 1 ≤ M + 1))]
  have hzero : ∑ k ∈ Finset.range (M + 1) \ Finset.range (m + 1),
      PowerSeries.coeff m (a ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hk
    have hdvd : (PowerSeries.X : R⟦X⟧) ^ k ∣ a ^ k :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ha) k
    exact (PowerSeries.X_pow_dvd_iff.mp hdvd) m hk.2
  rw [hzero, zero_add, sub_self]

private lemma inverse_one_sub_eq_geomSeries {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) :
    Ring.inverse (1 - a) = geomSeries a := by
  refine inverse_eq_of_mul_eq_one' ?_
  ext n
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (1 - a) * geomSeries a - (1 - a) * ∑ k ∈ Finset.range (n + 1), a ^ k := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_dvd_geomSeries_sub_sum ha n) (1 - a)
  have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hcoeff
  have hgeom : (1 - a) * ∑ k ∈ Finset.range (n + 1), a ^ k = 1 - a ^ (n + 1) := by
    rw [Finset.mul_sum]
    simp_rw [sub_mul, one_mul, ← pow_succ']
    exact Finset.sum_range_sub' (fun k ↦ a ^ k) (n + 1)
  have hpow : PowerSeries.coeff n (a ^ (n + 1)) = 0 := by
    have hdvd_pow : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ a ^ (n + 1) :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ha) (n + 1)
    exact (PowerSeries.X_pow_dvd_iff.mp hdvd_pow) n (Nat.lt_succ_self n)
  rw [hcoeff, hgeom, map_sub, hpow, sub_zero]

private lemma hasSum_of_coeff_eq_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ k n, n < k → PowerSeries.coeff n (f k) = 0) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (f k)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact hf k n (Nat.lt_of_succ_le hk)

private lemma hasSum_Ico_of_coeff_eq_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ k n, n < k + 1 → PowerSeries.coeff n (f (k + 1)) = 0) :
    HasSum (fun k ↦ f (k + 1))
      (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (f k)) := by
  have h1 := hasSum_of_coeff_eq_zero (fun k ↦ f (k + 1)) fun k n hn ↦ hf k n (by omega)
  convert h1 using 2
  ext n
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, hf n n (Nat.lt_succ_self n), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k]

private lemma ringHom_powerSeries_map_subst {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : A⟦X⟧) {a : A⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.map φ (F.subst a) = (PowerSeries.map φ F).subst (PowerSeries.map φ a) := by
  have ha' : PowerSeries.constantCoeff (PowerSeries.map φ a) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_eq_sum_range _ ha,
    PowerSeries.coeff_subst_eq_sum_range _ ha', map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_map]

end BivariateHelpers

/-! ### Section 4: Bivariate Level Series, Deepest-Node Series, and $R(v, t)$ -/

section BivariateDeepest

/-- Bivariate generating series $p_h(z, t) \in (R[t])\llbracket z \rrbracket$ where
$[z^n t^i] p_h(z, t)$ counts marked ordered trees with $n$ nodes, height $\le h$, and $i$ nodes at
level $h$:
$p_1(z, t) = z t$, $p_2(z, t) = \frac{z}{1 - z t}$, and
$p_{h+1}(z, t) = -z + \frac{z(2 - z)}{1 - p_h(z, t)}$ for $h \ge 2$. -/
noncomputable def bivariateLevelSeries (R : Type*) [CommRing R] : ℕ → R[X]⟦X⟧
  | 0 => 0
  | 1 => PowerSeries.C Polynomial.X * PowerSeries.X
  | 2 => PowerSeries.X * Ring.inverse (1 - PowerSeries.C Polynomial.X * PowerSeries.X)
  | h + 3 => -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
      Ring.inverse (1 - bivariateLevelSeries R (h + 2))

/-- Base value `bivariateLevelSeries R 0 = 0`. -/
@[simp]
theorem bivariateLevelSeries_zero (R : Type*) [CommRing R] :
    bivariateLevelSeries R 0 = 0 :=
  rfl

/-- Base value `bivariateLevelSeries R 1 = C t * z`. -/
@[simp]
theorem bivariateLevelSeries_one (R : Type*) [CommRing R] :
    bivariateLevelSeries R 1 = PowerSeries.C Polynomial.X * PowerSeries.X :=
  rfl

/-- Base value `bivariateLevelSeries R 2 = z * Ring.inverse (1 - C t * z)`. -/
@[simp]
theorem bivariateLevelSeries_two (R : Type*) [CommRing R] :
    bivariateLevelSeries R 2 =
      PowerSeries.X * Ring.inverse (1 - PowerSeries.C Polynomial.X * PowerSeries.X) :=
  rfl

/-- Recurrence step for `bivariateLevelSeries R (h + 3)`. -/
theorem bivariateLevelSeries_add_three (R : Type*) [CommRing R] (h : ℕ) :
    bivariateLevelSeries R (h + 3) =
      -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
        Ring.inverse (1 - bivariateLevelSeries R (h + 2)) :=
  rfl

/-- Recurrence step for `bivariateLevelSeries R (h + 1)` whenever `2 ≤ h`. -/
theorem bivariateLevelSeries_succ_of_two_le (R : Type*) [CommRing R] {h : ℕ} (hh : 2 ≤ h) :
    bivariateLevelSeries R (h + 1) =
      -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
        Ring.inverse (1 - bivariateLevelSeries R h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact bivariateLevelSeries_add_three R k

/-- Every level series `bivariateLevelSeries R h` has constant coefficient `0` in `z`. -/
@[simp, grind =]
theorem constantCoeff_bivariateLevelSeries (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.constantCoeff (bivariateLevelSeries R h) = 0 := by
  induction h with
  | zero => simp
  | succ h _ =>
    rcases h with _ | _ | h
    · simp
    · simp
    · rw [bivariateLevelSeries_add_three]; simp

/-- Uniqueness of the bivariate level recurrence for `1 ≤ h`. -/
theorem eq_bivariateLevelSeries_of_rec {R : Type*} [CommRing R] {P : ℕ → R[X]⟦X⟧}
    (hP1 : P 1 = PowerSeries.C Polynomial.X * PowerSeries.X)
    (hP2 : P 2 = PowerSeries.X * Ring.inverse (1 - PowerSeries.C Polynomial.X * PowerSeries.X))
    (hPrec : ∀ h : ℕ, 2 ≤ h →
      P (h + 1) = -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - P h))
    {h : ℕ} (hh : 1 ≤ h) :
    P h = bivariateLevelSeries R h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | _ | h
    · simp [hP1]
    · simp [hP2]
    · have hh2 : 2 ≤ h + 2 := by omega
      rw [hPrec (h + 2) hh2, bivariateLevelSeries_add_three, ih (by omega)]

/-- Coefficientwise evaluation of the polynomial variable $t$ at $t_0 \in R$, mapping
$(R[t])\llbracket z \rrbracket \to+* R\llbracket z \rrbracket$. -/
noncomputable def evalTRingHom {R : Type*} [CommRing R] (t₀ : R) : R[X]⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom t₀)

/-- Definitional unfolding of `evalTRingHom`. -/
theorem evalTRingHom_def {R : Type*} [CommRing R] (t₀ : R) :
    evalTRingHom t₀ = PowerSeries.map (Polynomial.evalRingHom t₀) :=
  rfl

/-- Evaluation `evalTRingHom t₀ PowerSeries.X = PowerSeries.X`. -/
@[simp]
theorem evalTRingHom_X {R : Type*} [CommRing R] (t₀ : R) :
    evalTRingHom t₀ PowerSeries.X = PowerSeries.X :=
  PowerSeries.map_X _

/-- Evaluation `evalTRingHom t₀ (PowerSeries.C p) = PowerSeries.C (p.eval t₀)`. -/
@[simp]
theorem evalTRingHom_C {R : Type*} [CommRing R] (t₀ : R) (p : R[X]) :
    evalTRingHom t₀ (PowerSeries.C p) = PowerSeries.C (p.eval t₀) :=
  PowerSeries.map_C _ p

/-- Coefficientwise lift from $R\llbracket z \rrbracket$ to $(R[t])\llbracket z \rrbracket$ as
constant polynomials in $t$. -/
noncomputable def liftSeriesRingHom (R : Type*) [CommRing R] : R⟦X⟧ →+* R[X]⟦X⟧ :=
  PowerSeries.map Polynomial.C

/-- Definitional unfolding of `liftSeriesRingHom`. -/
theorem liftSeriesRingHom_def (R : Type*) [CommRing R] :
    liftSeriesRingHom R = PowerSeries.map Polynomial.C :=
  rfl

/-- Lift `liftSeriesRingHom R PowerSeries.X = PowerSeries.X`. -/
@[simp]
theorem liftSeriesRingHom_X (R : Type*) [CommRing R] :
    liftSeriesRingHom R PowerSeries.X = PowerSeries.X :=
  PowerSeries.map_X _

/-- Lift `liftSeriesRingHom R (PowerSeries.C r) = PowerSeries.C (Polynomial.C r)`. -/
@[simp]
theorem liftSeriesRingHom_C (R : Type*) [CommRing R] (r : R) :
    liftSeriesRingHom R (PowerSeries.C r) = PowerSeries.C (Polynomial.C r) :=
  PowerSeries.map_C _ r

/-- Evaluating $t_0$ after lifting $f \in R\llbracket z \rrbracket$ returns $f$. -/
@[simp]
theorem evalTRingHom_liftSeriesRingHom {R : Type*} [CommRing R] (t₀ : R) (f : R⟦X⟧) :
    evalTRingHom t₀ (liftSeriesRingHom R f) = f := by
  ext n
  simp [evalTRingHom_def, liftSeriesRingHom_def]

/-- Setting $t = 1$ in $p_h(z, t)$ recovers the height-bounded series $A_h(z)$ for all $h \ge 1$. -/
theorem evalTRingHom_one_bivariateLevelSeries (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    evalTRingHom 1 (bivariateLevelSeries R h) = heightBoundedSeries R h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | _ | h
    · simp [bivariateLevelSeries_one, heightBoundedSeries_one]
    · have hu1 : IsUnit ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, mul_zero, sub_zero])
      have hu2 : IsUnit ((1 : R⟦X⟧) - PowerSeries.X) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero])
      rw [bivariateLevelSeries_two, map_mul, evalTRingHom_X, ringHom_map_inverse _ hu1, map_sub,
        map_one, map_mul, evalTRingHom_C, Polynomial.eval_X, map_one, one_mul, evalTRingHom_X,
        heightBoundedSeries_succ_succ R 0, heightBoundedSeries_one]
      have hmul : (PowerSeries.X : R⟦X⟧) =
          (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
            Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X)) * ((1 : R⟦X⟧) - PowerSeries.X) := by
        calc
          (PowerSeries.X : R⟦X⟧)
              = -PowerSeries.X * ((1 : R⟦X⟧) - PowerSeries.X) +
                  PowerSeries.X * (2 - PowerSeries.X) * (1 : R⟦X⟧) := by ring
          _ = -PowerSeries.X * ((1 : R⟦X⟧) - PowerSeries.X) +
                PowerSeries.X * (2 - PowerSeries.X) *
                  (Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X) *
                    ((1 : R⟦X⟧) - PowerSeries.X)) := by
                rw [Ring.inverse_mul_cancel _ hu2]
          _ = (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
                Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X)) *
                ((1 : R⟦X⟧) - PowerSeries.X) := by ring
      calc
        (PowerSeries.X : R⟦X⟧) * Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X)
            = ((-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
                Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X)) * ((1 : R⟦X⟧) - PowerSeries.X)) *
                Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X) := by
              conv_lhs => arg 1; rw [hmul]
        _ = (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
              Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X)) *
              (((1 : R⟦X⟧) - PowerSeries.X) * Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X)) := by
              ring
        _ = -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
              Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X) := by
              rw [Ring.mul_inverse_cancel _ hu2, mul_one]
    · have hu : IsUnit (1 - bivariateLevelSeries R (h + 2)) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, constantCoeff_bivariateLevelSeries, sub_zero])
      rw [bivariateLevelSeries_add_three, map_add, map_neg, map_mul, map_mul, map_sub, map_ofNat,
        evalTRingHom_X, ringHom_map_inverse _ hu, map_sub, map_one, ih (by omega),
        show h + 1 + 1 + 1 = (h + 1) + 2 from rfl]
      exact (heightBoundedSeries_succ_succ R (h + 1)).symm

/-- Setting $t = 0$ in $p_h(z, t)$ for $h \ge 2$ yields $p_{h-1}(z, 1) = A_{h-1}(z)$
(trees of height $< h$). -/
theorem evalTRingHom_zero_bivariateLevelSeries (R : Type*) [CommRing R] {h : ℕ} (hh : 2 ≤ h) :
    evalTRingHom 0 (bivariateLevelSeries R h) =
      evalTRingHom 1 (bivariateLevelSeries R (h - 1)) := by
  rw [evalTRingHom_one_bivariateLevelSeries R (by omega)]
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | _ | h
    · omega
    · have hu : IsUnit ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, mul_zero, sub_zero])
      simp [bivariateLevelSeries_two, ringHom_map_inverse _ hu, heightBoundedSeries_one]
    · have hu : IsUnit (1 - bivariateLevelSeries R (h + 2)) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, constantCoeff_bivariateLevelSeries, sub_zero])
      rw [bivariateLevelSeries_add_three, map_add, map_neg, map_mul, map_mul, map_sub, map_ofNat,
        evalTRingHom_X, ringHom_map_inverse _ hu, map_sub, map_one, ih (by omega),
        show h + 2 - 1 = h + 1 by omega, show h + 3 - 1 = h + 2 by omega,
        heightBoundedSeries_succ_succ R h]

/-- The level-$h$ deepest-node increment $p_{h+1}(z, t) - p_{h+1}(z, 0)$ for $h \ge 1$. -/
noncomputable def deepestLevelIncrement (R : Type*) [CommRing R] (h : ℕ) : R[X]⟦X⟧ :=
  bivariateLevelSeries R (h + 1) -
    liftSeriesRingHom R (evalTRingHom 0 (bivariateLevelSeries R (h + 1)))

/-- Definitional unfolding of `deepestLevelIncrement`. -/
theorem deepestLevelIncrement_def (R : Type*) [CommRing R] (h : ℕ) :
    deepestLevelIncrement R h =
      bivariateLevelSeries R (h + 1) -
        liftSeriesRingHom R (evalTRingHom 0 (bivariateLevelSeries R (h + 1))) :=
  rfl

/-- Evaluating $t = 0$ on `deepestLevelIncrement R h` gives `0`. -/
@[simp]
theorem evalTRingHom_zero_deepestLevelIncrement (R : Type*) [CommRing R] (h : ℕ) :
    evalTRingHom 0 (deepestLevelIncrement R h) = 0 := by
  rw [deepestLevelIncrement_def, map_sub, evalTRingHom_liftSeriesRingHom, sub_self]

/-- Evaluating $t = 1$ on `deepestLevelIncrement R h` for $h \ge 1$ gives $A_{h+1}(z) - A_h(z)$. -/
theorem evalTRingHom_one_deepestLevelIncrement (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    evalTRingHom 1 (deepestLevelIncrement R h) =
      heightBoundedSeries R (h + 1) - heightBoundedSeries R h := by
  rw [deepestLevelIncrement_def, map_sub, evalTRingHom_one_bivariateLevelSeries R (by omega),
    evalTRingHom_liftSeriesRingHom, evalTRingHom_zero_bivariateLevelSeries R (by omega),
    show h + 1 - 1 = h by omega, evalTRingHom_one_bivariateLevelSeries R hh]

/-- For every $h \ge 1$, $z^{h+1} \mid \bigl(p_{h+1}(z, t) - p_{h+1}(z, 0)\bigr)$. -/
theorem X_pow_succ_dvd_deepestLevelIncrement (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    (PowerSeries.X : R[X]⟦X⟧) ^ (h + 1) ∣ deepestLevelIncrement R h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · have hu : IsUnit ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, mul_zero, sub_zero])
      have h0 : liftSeriesRingHom R (evalTRingHom 0 (bivariateLevelSeries R 2)) =
          PowerSeries.X := by
        rw [bivariateLevelSeries_two, map_mul, evalTRingHom_X, ringHom_map_inverse _ hu]
        simp
      rw [deepestLevelIncrement_def, h0, bivariateLevelSeries_two]
      refine ⟨PowerSeries.C Polynomial.X *
        Ring.inverse (1 - PowerSeries.C Polynomial.X * PowerSeries.X), ?_⟩
      have hinv := Ring.mul_inverse_cancel _ hu
      calc
        (PowerSeries.X : R[X]⟦X⟧) *
            Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) -
            PowerSeries.X
            = PowerSeries.X *
                Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) -
                PowerSeries.X * (1 : R[X]⟦X⟧) := by rw [mul_one]
        _ = PowerSeries.X *
              Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) -
              PowerSeries.X * (((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) *
                Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X)) := by
              rw [hinv]
        _ = PowerSeries.X ^ (1 + 1) * (PowerSeries.C Polynomial.X *
              Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X)) := by
              ring
    · have hh1 : 1 ≤ h + 1 := by omega
      set p := bivariateLevelSeries R (h + 2)
      set p0 := liftSeriesRingHom R (evalTRingHom 0 (bivariateLevelSeries R (h + 2)))
      have hp_const : PowerSeries.constantCoeff p = 0 :=
        constantCoeff_bivariateLevelSeries R (h + 2)
      have hp0_const : PowerSeries.constantCoeff p0 = 0 := by
        dsimp only [p0]
        rw [liftSeriesRingHom_def, evalTRingHom_def, ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
          hp_const, map_zero, map_zero]
      have hup : IsUnit (1 - p) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, hp_const, sub_zero])
      have hup0 : IsUnit (1 - p0) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, hp0_const, sub_zero])
      have hu_eval0 : IsUnit (1 - evalTRingHom 0 p) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'
          (by rw [map_sub, map_one, evalTRingHom_def, ← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hp_const, map_zero,
            sub_zero])
      have hp0_rec : liftSeriesRingHom R (evalTRingHom 0 (bivariateLevelSeries R (h + 3))) =
          -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - p0) := by
        rw [bivariateLevelSeries_add_three, map_add, map_neg, map_mul, map_mul, map_sub,
          map_ofNat, evalTRingHom_X, ringHom_map_inverse _ hup, map_sub, map_one, map_add,
          map_neg, map_mul, map_mul, map_sub, map_ofNat, liftSeriesRingHom_X,
          ringHom_map_inverse _ hu_eval0, map_sub, map_one]
      have hsub : deepestLevelIncrement R (h + 2) =
          PowerSeries.X * ((2 - PowerSeries.X) * Ring.inverse (1 - p) * Ring.inverse (1 - p0)) *
            deepestLevelIncrement R (h + 1) := by
        rw [deepestLevelIncrement_def, hp0_rec, bivariateLevelSeries_add_three,
          deepestLevelIncrement_def]
        change (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - p)) -
            (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - p0)) =
          PowerSeries.X * ((2 - PowerSeries.X) * Ring.inverse (1 - p) * Ring.inverse (1 - p0)) *
            (p - p0)
        have hinv : Ring.inverse (1 - p) - Ring.inverse (1 - p0) =
            (p - p0) * Ring.inverse (1 - p) * Ring.inverse (1 - p0) := by
          calc
            Ring.inverse (1 - p) - Ring.inverse (1 - p0)
                = Ring.inverse (1 - p) * ((1 - p0) * Ring.inverse (1 - p0)) -
                    ((1 - p) * Ring.inverse (1 - p)) * Ring.inverse (1 - p0) := by
                  rw [Ring.mul_inverse_cancel _ hup0, mul_one,
                    Ring.mul_inverse_cancel _ hup, one_mul]
            _ = (p - p0) * Ring.inverse (1 - p) * Ring.inverse (1 - p0) := by ring
        calc
          (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - p)) -
              (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - p0))
              = PowerSeries.X * (2 - PowerSeries.X) *
                  (Ring.inverse (1 - p) - Ring.inverse (1 - p0)) := by ring
          _ = PowerSeries.X * (2 - PowerSeries.X) *
                ((p - p0) * Ring.inverse (1 - p) * Ring.inverse (1 - p0)) := by rw [hinv]
          _ = PowerSeries.X * ((2 - PowerSeries.X) * Ring.inverse (1 - p) * Ring.inverse (1 - p0)) *
                (p - p0) := by ring
      rw [hsub, pow_succ']
      exact mul_dvd_mul (dvd_mul_right _ _) (ih hh1)

/-- Bivariate generating series $G(z, t) = z t + \sum_{h \ge 2} \bigl(p_h(z, t) - p_h(z, 0)\bigr)$
in $(R[t])\llbracket z \rrbracket$, where $[z^n t^i] G(z, t)$ ($n, i \ge 1$) counts marked ordered
trees with $n$ nodes and $i$ deepest nodes. -/
noncomputable def bivariateDeepestSeries (R : Type*) [CommRing R] : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (if n = 1 then Polynomial.X else 0) +
      ∑ h ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (deepestLevelIncrement R h)

/-- Definitional unfolding of `bivariateDeepestSeries`. -/
theorem bivariateDeepestSeries_def (R : Type*) [CommRing R] :
    bivariateDeepestSeries R =
      PowerSeries.mk fun n ↦
        (if n = 1 then Polynomial.X else 0) +
          ∑ h ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (deepestLevelIncrement R h) :=
  rfl

/-- Finite partial sum $z t + \sum_{h = 1}^{H} \bigl(p_{h+1}(z, t) - p_{h+1}(z, 0)\bigr)$ of
`bivariateDeepestSeries R`. -/
noncomputable def deepestPartialSum (R : Type*) [CommRing R] (H : ℕ) : R[X]⟦X⟧ :=
  PowerSeries.C Polynomial.X * PowerSeries.X +
    ∑ h ∈ Finset.Ico 1 (H + 1), deepestLevelIncrement R h

/-- Definitional unfolding of `deepestPartialSum`. -/
theorem deepestPartialSum_def (R : Type*) [CommRing R] (H : ℕ) :
    deepestPartialSum R H =
      PowerSeries.C Polynomial.X * PowerSeries.X +
        ∑ h ∈ Finset.Ico 1 (H + 1), deepestLevelIncrement R h :=
  rfl

/-- Coefficient truncation stability: $[z^n] G(z, t) = [z^n] S_H(z, t)$ for all $n \le H$. -/
theorem coeff_bivariateDeepestSeries_eq_partialSum (R : Type*) [CommRing R] {H n : ℕ}
    (hnH : n ≤ H) :
    PowerSeries.coeff n (bivariateDeepestSeries R) =
      PowerSeries.coeff n (deepestPartialSum R H) := by
  rw [bivariateDeepestSeries_def, PowerSeries.coeff_mk, deepestPartialSum_def, map_add, map_sum]
  congr 1
  · rcases n with _ | _ | n <;> simp
  · rw [← Finset.sum_sdiff (Finset.Ico_subset_Ico_right (Nat.succ_le_succ hnH))]
    have hzero : ∑ h ∈ Finset.Ico 1 (H + 1) \ Finset.Ico 1 (n + 1),
        PowerSeries.coeff n (deepestLevelIncrement R h) = 0 := by
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico, not_and, not_lt] at hh
      have hn1 : n + 1 ≤ h := hh.2 hh.1.1
      exact (PowerSeries.X_pow_dvd_iff.mp
        (X_pow_succ_dvd_deepestLevelIncrement R (by omega : 1 ≤ h))) n (by omega)
    rw [hzero, zero_add]

/-- Infinite series convergence
$G(z, t) - z t = \sum_{h \ge 1} \bigl(p_{h+1}(z, t) - p_{h+1}(z, 0)\bigr)$
in `PowerSeries.WithPiTopology`. -/
theorem hasSum_bivariateDeepestSeries (R : Type*) [CommRing R] [TopologicalSpace R[X]] :
    HasSum (fun h : ℕ ↦ deepestLevelIncrement R (h + 1))
      (bivariateDeepestSeries R - PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have hsum := hasSum_Ico_of_coeff_eq_zero (deepestLevelIncrement R) fun k n hn ↦
    (PowerSeries.X_pow_dvd_iff.mp
      (X_pow_succ_dvd_deepestLevelIncrement R (Nat.succ_pos k))) n (by omega)
  have heq : (PowerSeries.mk fun n ↦
      ∑ h ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (deepestLevelIncrement R h)) =
      bivariateDeepestSeries R - PowerSeries.C Polynomial.X * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_mk, map_sub, bivariateDeepestSeries_def, PowerSeries.coeff_mk]
    rcases n with _ | _ | n <;> simp
  rwa [heq] at hsum

private lemma sum_Ico_sub_telescope {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    ∑ h ∈ Finset.Ico 1 (n + 1), (f (h + 1) - f h) = f (n + 1) - f 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    abel

/-- Setting $t = 1$ in $G(z, t)$ recovers the univariate marked-tree series $A(z)$. -/
theorem evalTRingHom_one_bivariateDeepestSeries (R : Type*) [CommRing R] :
    evalTRingHom 1 (bivariateDeepestSeries R) = univariateTreeSeries R := by
  ext n
  have hG : PowerSeries.coeff n (evalTRingHom 1 (bivariateDeepestSeries R)) =
      PowerSeries.coeff n (evalTRingHom 1 (deepestPartialSum R n)) := by
    simp only [evalTRingHom_def, PowerSeries.coeff_map]
    rw [coeff_bivariateDeepestSeries_eq_partialSum R le_rfl]
  have hS : evalTRingHom 1 (deepestPartialSum R n) = heightBoundedSeries R (n + 1) := by
    rw [deepestPartialSum_def, map_add, map_sum, map_mul, evalTRingHom_C, Polynomial.eval_X,
      map_one, one_mul, evalTRingHom_X, ← heightBoundedSeries_one R]
    have hsum : ∑ h ∈ Finset.Ico 1 (n + 1), evalTRingHom 1 (deepestLevelIncrement R h) =
        ∑ h ∈ Finset.Ico 1 (n + 1), (heightBoundedSeries R (h + 1) - heightBoundedSeries R h) :=
      Finset.sum_congr rfl fun h hh ↦
        evalTRingHom_one_deepestLevelIncrement R (Finset.mem_Ico.mp hh).1
    rw [hsum, sum_Ico_sub_telescope]
    ring
  rw [hG, hS]
  have hdvd := X_pow_succ_dvd_univariateTreeSeries_sub_heightBoundedSeries R (Nat.succ_pos n)
  exact ((PowerSeries.X_pow_dvd_iff.mp hdvd) n (by omega) |> sub_eq_zero.mp).symm

/-- Denominator $1 + 3v + v^2 - t v(1 + v) \in (R[t])\llbracket v \rrbracket$ of $R(v, t)$. -/
noncomputable def rDenV (R : Type*) [CommRing R] : R[X]⟦X⟧ :=
  1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
    PowerSeries.C Polynomial.X * PowerSeries.X * (1 + PowerSeries.X)

/-- Definitional unfolding of `rDenV`. -/
theorem rDenV_def (R : Type*) [CommRing R] :
    rDenV R =
      1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
        PowerSeries.C Polynomial.X * PowerSeries.X * (1 + PowerSeries.X) :=
  rfl

/-- Numerator $1 + 3v + v^2 - t(1 + v) \in (R[t])\llbracket v \rrbracket$ of $R(v, t)$. -/
noncomputable def rNumV (R : Type*) [CommRing R] : R[X]⟦X⟧ :=
  1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
    PowerSeries.C Polynomial.X * (1 + PowerSeries.X)

/-- Definitional unfolding of `rNumV`. -/
theorem rNumV_def (R : Type*) [CommRing R] :
    rNumV R =
      1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
        PowerSeries.C Polynomial.X * (1 + PowerSeries.X) :=
  rfl

/-- Auxiliary series $R(v, t) = \frac{-v^2 + vt - 3v + t - 1}{v^2 t - v^2 + vt - 3v - 1}
= 1 + \frac{v - 1}{v}\frac{t(1 + v)z(v)}{1 - t(1 + v)z(v)}$ in $(R[t])\llbracket v \rrbracket$. -/
noncomputable def rSeries (R : Type*) [CommRing R] : R[X]⟦X⟧ :=
  rNumV R * Ring.inverse (rDenV R)

/-- Definitional unfolding of `rSeries`. -/
theorem rSeries_def (R : Type*) [CommRing R] :
    rSeries R = rNumV R * Ring.inverse (rDenV R) :=
  rfl

/-- Constant coefficient of `rDenV R` in `v` is `1`. -/
@[simp]
theorem constantCoeff_rDenV (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (rDenV R) = 1 := by
  simp [rDenV_def]

/-- Constant coefficient of `rSeries R` in `v` is `1 - t`. -/
@[simp, grind =]
theorem constantCoeff_rSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (rSeries R) = 1 - Polynomial.X := by
  have hu : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  have hc := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, map_one, constantCoeff_rDenV, one_mul] at hc
  rw [rSeries_def, map_mul, hc, mul_one]
  simp [rNumV_def]

/-- Evaluating $t = 0$ in `rSeries R` gives `1`. -/
@[simp]
theorem evalTRingHom_zero_rSeries (R : Type*) [CommRing R] :
    evalTRingHom 0 (rSeries R) = 1 := by
  have hu : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  rw [rSeries_def, map_mul, ringHom_map_inverse _ hu]
  have h1 : evalTRingHom 0 (rNumV R) = 1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 := by
    simp [rNumV_def, map_ofNat]
  have h2 : evalTRingHom 0 (rDenV R) = 1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 := by
    simp [rDenV_def, map_ofNat]
  rw [h1, h2]
  exact Ring.mul_inverse_cancel _ (isUnit_powerSeries_of_constantCoeff_eq_one' (by simp))

/-- Evaluating $t = 1$ in `rSeries R` gives `qSubV R`. -/
@[simp]
theorem evalTRingHom_one_rSeries (R : Type*) [CommRing R] :
    evalTRingHom 1 (rSeries R) = qSubV R := by
  have hu : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  rw [rSeries_def, map_mul, ringHom_map_inverse _ hu, qSubV_def]
  have h1 : evalTRingHom 1 (rNumV R) = PowerSeries.X * (2 + PowerSeries.X) := by
    simp [rNumV_def, map_ofNat]; ring
  have h2 : evalTRingHom 1 (rDenV R) = 1 + 2 * PowerSeries.X := by
    simp [rDenV_def, map_ofNat]; ring
  rw [h1, h2]

/-- Difference $R(v, t) - 1 = (v^2 - 1) t \cdot \mathrm{Ring.inverse}(1 + 3v + v^2 - t v(1 + v))$
in $(R[t])\llbracket v \rrbracket$. -/
theorem rSeries_sub_one_eq (R : Type*) [CommRing R] :
    rSeries R - 1 =
      (PowerSeries.X ^ 2 - 1) * PowerSeries.C Polynomial.X * Ring.inverse (rDenV R) := by
  have hu : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  calc
    rSeries R - 1
        = rNumV R * Ring.inverse (rDenV R) - rDenV R * Ring.inverse (rDenV R) := by
          rw [rSeries_def, Ring.mul_inverse_cancel _ hu]
    _ = (rNumV R - rDenV R) * Ring.inverse (rDenV R) := by ring
    _ = (PowerSeries.X ^ 2 - 1) * PowerSeries.C Polynomial.X * Ring.inverse (rDenV R) := by
          simp [rNumV_def, rDenV_def]; ring

/-- Multiplicative relation $v(R(v, t) - 1) = (v - 1)\frac{t(1 + v)z(v)}{1 - t(1 + v)z(v)}$. -/
theorem X_mul_rSeries_sub_one_eq (R : Type*) [CommRing R] :
    PowerSeries.X * (rSeries R - 1) =
      (PowerSeries.X - 1) * (PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * zSubV R[X]) *
        Ring.inverse (1 - PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * zSubV R[X]) := by
  have hden := zDivV_mul_denom R[X]
  have huR : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  have hfac : 1 - PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * zSubV R[X] =
      rDenV R * zDivV R[X] := by
    rw [zSubV_def, rDenV_def]
    calc
      1 - PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * (PowerSeries.X * zDivV R[X])
          = (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) -
              PowerSeries.C Polynomial.X * PowerSeries.X * (1 + PowerSeries.X) * zDivV R[X] := by
            rw [hden]; ring
      _ = (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
            PowerSeries.C Polynomial.X * PowerSeries.X * (1 + PowerSeries.X)) * zDivV R[X] := by
          ring
  have hinv : Ring.inverse (1 - PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * zSubV R[X]) =
      (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * Ring.inverse (rDenV R) := by
    rw [hfac]
    refine inverse_eq_of_mul_eq_one' ?_
    calc
      (rDenV R * zDivV R[X]) *
          ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * Ring.inverse (rDenV R))
          = (rDenV R * Ring.inverse (rDenV R)) *
              (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ huR, hden, mul_one]
  rw [rSeries_sub_one_eq, hinv, zSubV_def]
  calc
    PowerSeries.X *
        ((PowerSeries.X ^ 2 - 1) * PowerSeries.C Polynomial.X * Ring.inverse (rDenV R))
        = (PowerSeries.X - 1) *
            (PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * PowerSeries.X) *
            Ring.inverse (rDenV R) := by ring
    _ = (PowerSeries.X - 1) *
          (PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * (PowerSeries.X * zDivV R[X])) *
          ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * Ring.inverse (rDenV R)) := by
          calc
            (PowerSeries.X - 1) *
                (PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * PowerSeries.X) *
                Ring.inverse (rDenV R)
                = (PowerSeries.X - 1) *
                    (PowerSeries.C Polynomial.X * (1 + PowerSeries.X) * PowerSeries.X) *
                    (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
                    Ring.inverse (rDenV R) := by rw [hden, mul_one]
            _ = (PowerSeries.X - 1) *
                  (PowerSeries.C Polynomial.X * (1 + PowerSeries.X) *
                    (PowerSeries.X * zDivV R[X])) *
                  ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * Ring.inverse (rDenV R)) := by ring

private noncomputable def levelNumV (R : Type*) [CommRing R] (h : ℕ) : R[X]⟦X⟧ :=
  (1 + 2 * PowerSeries.X) ^ (h - 2) * rDenV R -
    PowerSeries.X ^ (h - 1) * (2 + PowerSeries.X) ^ (h - 2) * rNumV R

private noncomputable def levelDenV (R : Type*) [CommRing R] (h : ℕ) : R[X]⟦X⟧ :=
  (1 + 2 * PowerSeries.X) ^ (h - 2) * rDenV R -
    PowerSeries.X ^ h * (2 + PowerSeries.X) ^ (h - 2) * rNumV R

@[simp]
private lemma constantCoeff_levelDenV (R : Type*) [CommRing R] {h : ℕ} (hh : 2 ≤ h) :
    PowerSeries.constantCoeff (levelDenV R h) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp [levelDenV, rDenV_def]

private lemma levelDenV_rec (R : Type*) [CommRing R] (h : ℕ) :
    levelDenV R (h + 2) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) -
        PowerSeries.X * (1 + PowerSeries.X) * levelNumV R (h + 2) =
      levelDenV R (h + 3) := by
  simp only [levelDenV, levelNumV, Nat.add_sub_cancel, show h + 2 - 1 = h + 1 by omega,
    show h + 3 - 2 = h + 1 by omega]
  ring

private lemma levelNumV_rec (R : Type*) [CommRing R] (h : ℕ) :
    -PowerSeries.X * levelDenV R (h + 3) +
        PowerSeries.X * (2 * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) - PowerSeries.X) *
          levelDenV R (h + 2) =
      PowerSeries.X * (1 + PowerSeries.X) * levelNumV R (h + 3) := by
  simp only [levelDenV, levelNumV, Nat.add_sub_cancel, show h + 3 - 2 = h + 1 by omega,
    show h + 3 - 1 = h + 2 by omega]
  ring

/-- Closed form in $(R[t])\llbracket v \rrbracket$ for $p_h(z(v), t)$ for all $h \ge 2$:
$p_h(z(v), t) = z(v)(1 + v) \frac{1 - R(v, t) v q(v)^{h-2}}{1 - R(v, t) v^2 q(v)^{h-2}}$. -/
theorem bivariateLevelSeries_subst_zSubV_rSeries (R : Type*) [CommRing R] {h : ℕ} (hh : 2 ≤ h) :
    (bivariateLevelSeries R h).subst (zSubV R[X]) =
      zSubV R[X] * (1 + PowerSeries.X) *
        (1 - rSeries R * PowerSeries.X * qSubV R[X] ^ (h - 2)) *
        Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ (h - 2)) := by
  have hs : PowerSeries.HasSubst (zSubV R[X]) :=
    .of_constantCoeff_zero' (constantCoeff_zSubV R[X])
  have hden := zDivV_mul_denom R[X]
  have hu21 : IsUnit (1 + 2 * PowerSeries.X : R[X]⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  have huR : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  have hstep1 : (bivariateLevelSeries R h).subst (zSubV R[X]) =
      zSubV R[X] * (1 + PowerSeries.X) * levelNumV R h * Ring.inverse (levelDenV R h) := by
    induction h with
    | zero => omega
    | succ h ih =>
      rcases h with _ | _ | h
      · omega
      · have hP2 : levelNumV R 2 =
            (1 - PowerSeries.X) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) := by
          simp [levelNumV, rDenV_def, rNumV_def]; ring
        have hQ2 : levelDenV R 2 =
            (1 - PowerSeries.X) * (1 + PowerSeries.X) *
              (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                PowerSeries.C Polynomial.X * PowerSeries.X) := by
          simp [levelDenV, rDenV_def, rNumV_def]; ring
        have hu1x : IsUnit (1 - PowerSeries.X : R[X]⟦X⟧) :=
          isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
        have hu1px : IsUnit (1 + PowerSeries.X : R[X]⟦X⟧) :=
          isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
        have huT : IsUnit (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
            PowerSeries.C Polynomial.X * PowerSeries.X : R[X]⟦X⟧) :=
          isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
        have hsub2 : (bivariateLevelSeries R 2).subst (zSubV R[X]) =
            PowerSeries.X * Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
              PowerSeries.C Polynomial.X * PowerSeries.X) := by
          rw [bivariateLevelSeries_two, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
            subst_inverse_of_constantCoeff_eq_one' hs (by simp), PowerSeries.subst_sub hs,
            PowerSeries.subst_one, PowerSeries.subst_mul hs, PowerSeries.subst_C,
            PowerSeries.subst_X hs]
          have hfac : 1 - PowerSeries.C Polynomial.X * zSubV R[X] =
              (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                PowerSeries.C Polynomial.X * PowerSeries.X) * zDivV R[X] := by
            rw [zSubV_def]
            calc
              1 - PowerSeries.C Polynomial.X * (PowerSeries.X * zDivV R[X])
                  = (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) -
                      PowerSeries.C Polynomial.X * PowerSeries.X * zDivV R[X] := by
                    rw [hden]; ring
              _ = (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                    PowerSeries.C Polynomial.X * PowerSeries.X) * zDivV R[X] := by ring
          have hinv_sub : Ring.inverse (1 - PowerSeries.C Polynomial.X * zSubV R[X]) =
              (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
                Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                  PowerSeries.C Polynomial.X * PowerSeries.X) := by
            rw [hfac]
            refine inverse_eq_of_mul_eq_one' ?_
            calc
              (((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                  PowerSeries.C Polynomial.X * PowerSeries.X : R[X]⟦X⟧) * zDivV R[X]) *
                  ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
                    Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                      PowerSeries.C Polynomial.X * PowerSeries.X)))
                  = ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                        PowerSeries.C Polynomial.X * PowerSeries.X) *
                      Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                        PowerSeries.C Polynomial.X * PowerSeries.X)) *
                      (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) := by ring
              _ = 1 := by rw [Ring.mul_inverse_cancel _ huT, hden, mul_one]
          change zSubV R[X] * Ring.inverse (1 - PowerSeries.C Polynomial.X * zSubV R[X]) = _
          rw [hinv_sub, zSubV_def]
          calc
            PowerSeries.X * zDivV R[X] *
                ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
                  Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                    PowerSeries.C Polynomial.X * PowerSeries.X))
                = PowerSeries.X * (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
                    Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                      PowerSeries.C Polynomial.X * PowerSeries.X) := by ring
            _ = PowerSeries.X * Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                  PowerSeries.C Polynomial.X * PowerSeries.X) := by rw [hden, mul_one]
        have hinvQ2 : Ring.inverse (levelDenV R 2) =
            Ring.inverse (1 - PowerSeries.X) * Ring.inverse (1 + PowerSeries.X) *
              Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                PowerSeries.C Polynomial.X * PowerSeries.X) := by
          rw [hQ2]
          refine inverse_eq_of_mul_eq_one' ?_
          calc
            (((1 - PowerSeries.X : R[X]⟦X⟧) * (1 + PowerSeries.X) *
                (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                  PowerSeries.C Polynomial.X * PowerSeries.X)) *
                (Ring.inverse (1 - PowerSeries.X) * Ring.inverse (1 + PowerSeries.X) *
                  Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                    PowerSeries.C Polynomial.X * PowerSeries.X)))
                = ((1 - PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) *
                    ((1 + PowerSeries.X) * Ring.inverse (1 + PowerSeries.X)) *
                    ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                        PowerSeries.C Polynomial.X * PowerSeries.X) *
                      Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                        PowerSeries.C Polynomial.X * PowerSeries.X)) := by ring
            _ = 1 := by
                rw [Ring.mul_inverse_cancel _ hu1x, Ring.mul_inverse_cancel _ hu1px,
                  Ring.mul_inverse_cancel _ huT, mul_one, mul_one]
        rw [hsub2, hP2, hinvQ2, zSubV_def]
        calc
          PowerSeries.X *
              Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                PowerSeries.C Polynomial.X * PowerSeries.X)
              = PowerSeries.X * (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
                  ((1 - PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) *
                  ((1 + PowerSeries.X) * Ring.inverse (1 + PowerSeries.X)) *
                  Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                    PowerSeries.C Polynomial.X * PowerSeries.X) := by
                rw [hden, Ring.mul_inverse_cancel _ hu1x, Ring.mul_inverse_cancel _ hu1px]
                ring
          _ = PowerSeries.X * zDivV R[X] * (1 + PowerSeries.X) *
                ((1 - PowerSeries.X) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
                (Ring.inverse (1 - PowerSeries.X) * Ring.inverse (1 + PowerSeries.X) *
                  Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 -
                    PowerSeries.C Polynomial.X * PowerSeries.X)) := by ring
      · have ih' := ih (by omega)
        have huDk : ∀ k, 2 ≤ k → IsUnit (levelDenV R k) := fun k hk ↦
          isUnit_powerSeries_of_constantCoeff_eq_one' (constantCoeff_levelDenV R hk)
        have hone_sub : 1 - (bivariateLevelSeries R (h + 2)).subst (zSubV R[X]) =
            levelDenV R (h + 3) * zDivV R[X] * Ring.inverse (levelDenV R (h + 2)) := by
          rw [ih']
          have hD2 : levelDenV R (h + 2) * Ring.inverse (levelDenV R (h + 2)) = 1 :=
            Ring.mul_inverse_cancel _ (huDk (h + 2) (by omega))
          have hmul : (1 - zSubV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) *
              Ring.inverse (levelDenV R (h + 2))) * levelDenV R (h + 2) =
              levelDenV R (h + 3) * zDivV R[X] := by
            calc
              (1 - zSubV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) *
                  Ring.inverse (levelDenV R (h + 2))) * levelDenV R (h + 2)
                  = levelDenV R (h + 2) * 1 -
                      PowerSeries.X * zDivV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) *
                        (levelDenV R (h + 2) * Ring.inverse (levelDenV R (h + 2))) := by
                    rw [zSubV_def]; ring
              _ = levelDenV R (h + 2) *
                      (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) -
                    PowerSeries.X * zDivV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) * 1 := by
                    rw [hden, hD2]
              _ = (levelDenV R (h + 2) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) -
                    PowerSeries.X * (1 + PowerSeries.X) * levelNumV R (h + 2)) * zDivV R[X] := by
                    ring
              _ = levelDenV R (h + 3) * zDivV R[X] := by rw [levelDenV_rec]
          calc
            1 - zSubV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) *
                Ring.inverse (levelDenV R (h + 2))
                = (1 - zSubV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) *
                    Ring.inverse (levelDenV R (h + 2))) *
                  (levelDenV R (h + 2) * Ring.inverse (levelDenV R (h + 2))) := by
                    rw [hD2, mul_one]
            _ = ((1 - zSubV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 2) *
                  Ring.inverse (levelDenV R (h + 2))) * levelDenV R (h + 2)) *
                  Ring.inverse (levelDenV R (h + 2)) := by ring
            _ = levelDenV R (h + 3) * zDivV R[X] * Ring.inverse (levelDenV R (h + 2)) := by
                  rw [hmul]
        have hinv_one_sub :
            Ring.inverse (1 - (bivariateLevelSeries R (h + 2)).subst (zSubV R[X])) =
              (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * levelDenV R (h + 2) *
                Ring.inverse (levelDenV R (h + 3)) := by
          rw [hone_sub]
          refine inverse_eq_of_mul_eq_one' ?_
          calc
            (levelDenV R (h + 3) * zDivV R[X] * Ring.inverse (levelDenV R (h + 2))) *
                ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * levelDenV R (h + 2) *
                  Ring.inverse (levelDenV R (h + 3)))
                = (levelDenV R (h + 3) * Ring.inverse (levelDenV R (h + 3))) *
                    (levelDenV R (h + 2) * Ring.inverse (levelDenV R (h + 2))) *
                    (zDivV R[X] * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) := by ring
            _ = 1 := by
                rw [Ring.mul_inverse_cancel _ (huDk (h + 3) (by omega)),
                  Ring.mul_inverse_cancel _ (huDk (h + 2) (by omega)), hden, mul_one, mul_one]
        have hrec_sub : (bivariateLevelSeries R (h + 3)).subst (zSubV R[X]) =
            -zSubV R[X] + zSubV R[X] * (2 - zSubV R[X]) *
              Ring.inverse (1 - (bivariateLevelSeries R (h + 2)).subst (zSubV R[X])) := by
          rw [bivariateLevelSeries_add_three, PowerSeries.subst_add hs,
            ← PowerSeries.coe_substAlgHom hs, map_neg, PowerSeries.coe_substAlgHom,
            PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, PowerSeries.subst_sub hs,
            PowerSeries.subst_X hs, subst_inverse_of_constantCoeff_eq_one' hs (by simp),
            PowerSeries.subst_sub hs, PowerSeries.subst_one]
          have h2sub : PowerSeries.subst (zSubV R[X]) (2 : R[X]⟦X⟧) = 2 := by
            rw [← PowerSeries.coe_substAlgHom hs, map_ofNat]
          rw [h2sub]
        rw [hrec_sub, hinv_one_sub]
        have hN_rel : -zSubV R[X] * levelDenV R (h + 3) +
            zSubV R[X] * (2 - zSubV R[X]) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
              levelDenV R (h + 2) =
            zSubV R[X] * (1 + PowerSeries.X) * levelNumV R (h + 3) := by
          have hnum' := levelNumV_rec R h
          rw [zSubV_def]
          linear_combination zDivV R[X] * hnum' -
            (PowerSeries.X ^ 2 * zDivV R[X] * levelDenV R (h + 2)) * hden
        have hD3 : levelDenV R (h + 3) * Ring.inverse (levelDenV R (h + 3)) = 1 :=
          Ring.mul_inverse_cancel _ (huDk (h + 3) (by omega))
        linear_combination hN_rel * Ring.inverse (levelDenV R (h + 3)) + zSubV R[X] * hD3
  rw [hstep1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp only [Nat.add_sub_cancel]
  have hu21p : IsUnit ((1 + 2 * PowerSeries.X : R[X]⟦X⟧) ^ k) := hu21.pow k
  have huQ : IsUnit (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp [constantCoeff_qSubV])
  have hpowQ : (1 + 2 * PowerSeries.X : R[X]⟦X⟧) ^ k * qSubV R[X] ^ k =
      PowerSeries.X ^ k * (2 + PowerSeries.X) ^ k := by
    rw [qSubV_def, mul_pow, mul_pow]
    calc
      ((1 + 2 * PowerSeries.X : R[X]⟦X⟧) ^ k *
          (PowerSeries.X ^ k * (2 + PowerSeries.X) ^ k *
            Ring.inverse (1 + 2 * PowerSeries.X) ^ k))
          = PowerSeries.X ^ k * (2 + PowerSeries.X) ^ k *
              ((1 + 2 * PowerSeries.X : R[X]⟦X⟧) * Ring.inverse (1 + 2 * PowerSeries.X)) ^ k := by
            rw [mul_pow]; ring
      _ = PowerSeries.X ^ k * (2 + PowerSeries.X) ^ k := by
            rw [Ring.mul_inverse_cancel _ hu21, one_pow, mul_one]
  have hrelN : (1 + 2 * PowerSeries.X) ^ k * rDenV R *
      (1 - rSeries R * PowerSeries.X * qSubV R[X] ^ k) = levelNumV R (k + 2) := by
    rw [rSeries_def]
    calc
      (1 + 2 * PowerSeries.X) ^ k * rDenV R *
          (1 - rNumV R * Ring.inverse (rDenV R) * PowerSeries.X * qSubV R[X] ^ k)
          = (1 + 2 * PowerSeries.X) ^ k * rDenV R -
              PowerSeries.X * rNumV R * (rDenV R * Ring.inverse (rDenV R)) *
                ((1 + 2 * PowerSeries.X) ^ k * qSubV R[X] ^ k) := by ring
      _ = (1 + 2 * PowerSeries.X) ^ k * rDenV R -
            PowerSeries.X ^ (k + 1) * (2 + PowerSeries.X) ^ k * rNumV R := by
            rw [Ring.mul_inverse_cancel _ huR, mul_one, hpowQ]; ring
  have hrelD : (1 + 2 * PowerSeries.X) ^ k * rDenV R *
      (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k) = levelDenV R (k + 2) := by
    rw [rSeries_def]
    calc
      (1 + 2 * PowerSeries.X) ^ k * rDenV R *
          (1 - rNumV R * Ring.inverse (rDenV R) * PowerSeries.X ^ 2 * qSubV R[X] ^ k)
          = (1 + 2 * PowerSeries.X) ^ k * rDenV R -
              PowerSeries.X ^ 2 * rNumV R * (rDenV R * Ring.inverse (rDenV R)) *
                ((1 + 2 * PowerSeries.X) ^ k * qSubV R[X] ^ k) := by ring
      _ = (1 + 2 * PowerSeries.X) ^ k * rDenV R -
            PowerSeries.X ^ (k + 2) * (2 + PowerSeries.X) ^ k * rNumV R := by
            rw [Ring.mul_inverse_cancel _ huR, mul_one, hpowQ]; ring
  have hinvL : Ring.inverse (levelDenV R (k + 2)) =
      Ring.inverse ((1 + 2 * PowerSeries.X) ^ k * rDenV R) *
        Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k) := by
    rw [← hrelD]
    refine inverse_eq_of_mul_eq_one' ?_
    calc
      ((1 + 2 * PowerSeries.X) ^ k * rDenV R *
          (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k)) *
          (Ring.inverse ((1 + 2 * PowerSeries.X) ^ k * rDenV R) *
            Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k))
          = (((1 + 2 * PowerSeries.X) ^ k * rDenV R) *
              Ring.inverse ((1 + 2 * PowerSeries.X) ^ k * rDenV R)) *
              ((1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k) *
                Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k)) := by
            ring
      _ = 1 := by
          rw [Ring.mul_inverse_cancel _ (hu21p.mul huR), Ring.mul_inverse_cancel _ huQ, mul_one]
  rw [← hrelN, hinvL]
  calc
    zSubV R[X] * (1 + PowerSeries.X) *
        ((1 + 2 * PowerSeries.X) ^ k * rDenV R *
          (1 - rSeries R * PowerSeries.X * qSubV R[X] ^ k)) *
        (Ring.inverse ((1 + 2 * PowerSeries.X) ^ k * rDenV R) *
          Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k))
        = zSubV R[X] * (1 + PowerSeries.X) *
            (((1 + 2 * PowerSeries.X) ^ k * rDenV R) *
              Ring.inverse ((1 + 2 * PowerSeries.X) ^ k * rDenV R)) *
            (1 - rSeries R * PowerSeries.X * qSubV R[X] ^ k) *
            Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k) := by ring
    _ = zSubV R[X] * (1 + PowerSeries.X) *
          (1 - rSeries R * PowerSeries.X * qSubV R[X] ^ k) *
          Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ k) := by
          rw [Ring.mul_inverse_cancel _ (hu21p.mul huR), mul_one]

end BivariateDeepest

/-! ### Section 5A: Lambert Double-Sum Transformation -/

section LambertDoubleSum

/-- Lift `liftSeriesRingHom R (zDivV R) = zDivV R[X]`. -/
theorem liftSeriesRingHom_zDivV (R : Type*) [CommRing R] :
    liftSeriesRingHom R (zDivV R) = zDivV R[X] := by
  have hu : IsUnit (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  rw [zDivV_def, zDivV_def, ringHom_map_inverse _ hu]
  simp [liftSeriesRingHom_def, map_ofNat]

/-- Lift `liftSeriesRingHom R (zSubV R) = zSubV R[X]`. -/
theorem liftSeriesRingHom_zSubV (R : Type*) [CommRing R] :
    liftSeriesRingHom R (zSubV R) = zSubV R[X] := by
  rw [zSubV_def, zSubV_def, map_mul, liftSeriesRingHom_X, liftSeriesRingHom_zDivV]

/-- Lift `liftSeriesRingHom R (qSubV R) = qSubV R[X]`. -/
theorem liftSeriesRingHom_qSubV (R : Type*) [CommRing R] :
    liftSeriesRingHom R (qSubV R) = qSubV R[X] := by
  have hu : IsUnit (1 + 2 * PowerSeries.X : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  rw [qSubV_def, qSubV_def, map_mul, map_mul, liftSeriesRingHom_X, ringHom_map_inverse _ hu]
  simp [liftSeriesRingHom_def, map_ofNat]

/-- Lift `liftSeriesRingHom R (deltaSubV R) = deltaSubV R[X]`. -/
theorem liftSeriesRingHom_deltaSubV (R : Type*) [CommRing R] [Invertible (2 : R)] :
    liftSeriesRingHom R (deltaSubV R) = deltaSubV R[X] := by
  have hu : IsUnit (PowerSeries.X + 2 : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_X, zero_add,
      map_ofNat]
    exact isUnit_of_invertible (2 : R)
  rw [deltaSubV_def, deltaSubV_def, deltaDivV_def, deltaDivV_def, map_mul, map_mul,
    liftSeriesRingHom_X, ringHom_map_inverse _ hu]
  simp [liftSeriesRingHom_def, map_ofNat]

/-- Evaluation `evalTRingHom t₀ (zDivV R[X]) = zDivV R`. -/
theorem evalTRingHom_zDivV (R : Type*) [CommRing R] (t₀ : R) :
    evalTRingHom t₀ (zDivV R[X]) = zDivV R := by
  have hu : IsUnit (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R[X]⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  rw [zDivV_def, zDivV_def, ringHom_map_inverse _ hu]
  simp [evalTRingHom_def, map_ofNat]

/-- Evaluation `evalTRingHom t₀ (zSubV R[X]) = zSubV R`. -/
theorem evalTRingHom_zSubV (R : Type*) [CommRing R] (t₀ : R) :
    evalTRingHom t₀ (zSubV R[X]) = zSubV R := by
  rw [zSubV_def, zSubV_def, map_mul, evalTRingHom_X, evalTRingHom_zDivV]

/-- Evaluation `evalTRingHom t₀ (qSubV R[X]) = qSubV R`. -/
theorem evalTRingHom_qSubV (R : Type*) [CommRing R] (t₀ : R) :
    evalTRingHom t₀ (qSubV R[X]) = qSubV R := by
  have hu : IsUnit (1 + 2 * PowerSeries.X : R[X]⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp)
  rw [qSubV_def, qSubV_def, map_mul, map_mul, evalTRingHom_X, ringHom_map_inverse _ hu]
  simp [evalTRingHom_def, map_ofNat]

/-- Telescoping increment identity for $p_{m+1}(z(v), t) - p_{m+1}(z(v), 0)$ ($m \ge 1$) in terms
of $\delta(v)$, $q(v)$, and $R(v, t)$. -/
theorem bivariateLevelSeries_sub_evalAtZeroT_subst_zSubV (R : Type*) [CommRing R]
    [Invertible (2 : R)] {m : ℕ} (hm : 1 ≤ m) :
    (deepestLevelIncrement R m).subst (zSubV R[X]) =
      zDivV R[X] * (1 - PowerSeries.X ^ 2) *
        (deltaSubV R[X] * qSubV R[X] ^ m * Ring.inverse (1 - deltaSubV R[X] * qSubV R[X] ^ m) -
          rSeries R * deltaSubV R[X] * qSubV R[X] ^ m *
            Ring.inverse (1 - rSeries R * deltaSubV R[X] * qSubV R[X] ^ m)) := by
  have hzRX : PowerSeries.constantCoeff (zSubV R[X]) = 0 := constantCoeff_zSubV R[X]
  have hs : PowerSeries.HasSubst (zSubV R[X]) := .of_constantCoeff_zero' hzRX
  have hsub1 := bivariateLevelSeries_subst_zSubV_rSeries R (by omega : 2 ≤ m + 1)
  have hsub0 : (liftSeriesRingHom R (evalTRingHom 0 (bivariateLevelSeries R (m + 1)))).subst
      (zSubV R[X]) =
      zSubV R[X] * (1 + PowerSeries.X) *
        (1 - PowerSeries.X * qSubV R[X] ^ (m - 1)) *
        Ring.inverse (1 - PowerSeries.X ^ 2 * qSubV R[X] ^ (m - 1)) := by
    have h0 := congrArg (evalTRingHom 0) hsub1
    rw [evalTRingHom_def, ringHom_powerSeries_map_subst _ _ hzRX, ← evalTRingHom_def,
      evalTRingHom_zSubV] at h0
    have h1 := congrArg (liftSeriesRingHom R) h0
    rw [liftSeriesRingHom_def, ringHom_powerSeries_map_subst _ _ (constantCoeff_zSubV R),
      ← liftSeriesRingHom_def, liftSeriesRingHom_zSubV] at h1
    rw [h1]
    have huR : IsUnit (1 - rSeries R * PowerSeries.X ^ 2 * qSubV R[X] ^ (m + 1 - 2)) :=
      isUnit_powerSeries_of_constantCoeff_eq_one' (by simp [constantCoeff_qSubV])
    have hu0 : IsUnit (1 - PowerSeries.X ^ 2 * qSubV R ^ (m + 1 - 2)) :=
      isUnit_powerSeries_of_constantCoeff_eq_one' (by simp [constantCoeff_qSubV])
    simp only [map_mul, map_add, map_sub, map_one, map_pow, evalTRingHom_X, evalTRingHom_zSubV,
      evalTRingHom_zero_rSeries, evalTRingHom_qSubV, ringHom_map_inverse _ huR,
      ringHom_map_inverse _ hu0, liftSeriesRingHom_X, liftSeriesRingHom_zSubV,
      liftSeriesRingHom_qSubV, one_mul]
    rw [show m + 1 - 2 = m - 1 by omega]
  set U : R[X]⟦X⟧ := qSubV R[X] ^ (m - 1)
  have hXU : PowerSeries.X ^ 2 * U = deltaSubV R[X] * qSubV R[X] ^ m := by
    have : Invertible (2 : R[X]) :=
      ⟨Polynomial.C ⅟(2 : R),
        by rw [← map_ofNat Polynomial.C 2, ← map_mul]; simp,
        by rw [← map_ofNat Polynomial.C 2, ← map_mul]; simp⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [U, Nat.add_sub_cancel]
    rw [pow_succ' (qSubV R[X]) k, ← mul_assoc (deltaSubV R[X]), deltaSubV_mul_qSubV R[X]]
  have hu1 : IsUnit (1 - PowerSeries.X ^ 2 * U) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp [U, constantCoeff_qSubV])
  have hu2 : IsUnit (1 - rSeries R * PowerSeries.X ^ 2 * U) :=
    isUnit_powerSeries_of_constantCoeff_eq_one' (by simp [U, constantCoeff_qSubV])
  have hdiff_frac :
      (1 - rSeries R * PowerSeries.X * U) * Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
        (1 - PowerSeries.X * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U) =
      (1 - PowerSeries.X) * PowerSeries.X *
        (U * Ring.inverse (1 - PowerSeries.X ^ 2 * U) -
          rSeries R * U * Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U)) := by
    have hinv1 := Ring.mul_inverse_cancel _ hu1
    have hinv2 := Ring.mul_inverse_cancel _ hu2
    calc
      (1 - rSeries R * PowerSeries.X * U) * Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
          (1 - PowerSeries.X * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U)
          = ((1 - rSeries R * PowerSeries.X * U) * (1 - PowerSeries.X ^ 2 * U) -
              (1 - PowerSeries.X * U) * (1 - rSeries R * PowerSeries.X ^ 2 * U)) *
              Ring.inverse (1 - PowerSeries.X ^ 2 * U) *
              Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) := by
            calc
              (1 - rSeries R * PowerSeries.X * U) *
                  Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
                  (1 - PowerSeries.X * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U)
                  = (1 - rSeries R * PowerSeries.X * U) *
                      ((1 - PowerSeries.X ^ 2 * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U)) *
                      Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
                      (1 - PowerSeries.X * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U) *
                      ((1 - rSeries R * PowerSeries.X ^ 2 * U) *
                        Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U)) := by
                    rw [hinv1, hinv2, mul_one, mul_one]
              _ = ((1 - rSeries R * PowerSeries.X * U) * (1 - PowerSeries.X ^ 2 * U) -
                    (1 - PowerSeries.X * U) * (1 - rSeries R * PowerSeries.X ^ 2 * U)) *
                    Ring.inverse (1 - PowerSeries.X ^ 2 * U) *
                    Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) := by ring
      _ = (1 - PowerSeries.X) * PowerSeries.X *
            (U * (1 - rSeries R * PowerSeries.X ^ 2 * U) -
              rSeries R * U * (1 - PowerSeries.X ^ 2 * U)) *
            Ring.inverse (1 - PowerSeries.X ^ 2 * U) *
            Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) := by ring
      _ = (1 - PowerSeries.X) * PowerSeries.X *
            (U * ((1 - rSeries R * PowerSeries.X ^ 2 * U) *
                Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U)) *
              Ring.inverse (1 - PowerSeries.X ^ 2 * U) -
              rSeries R * U * ((1 - PowerSeries.X ^ 2 * U) *
                Ring.inverse (1 - PowerSeries.X ^ 2 * U)) *
              Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U)) := by ring
      _ = (1 - PowerSeries.X) * PowerSeries.X *
            (U * Ring.inverse (1 - PowerSeries.X ^ 2 * U) -
              rSeries R * U * Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U)) := by
            rw [hinv1, hinv2, mul_one, mul_one]
  rw [deepestLevelIncrement_def, PowerSeries.subst_sub hs, hsub1, hsub0,
    show m + 1 - 2 = m - 1 by omega]
  change zSubV R[X] * (1 + PowerSeries.X) * (1 - rSeries R * PowerSeries.X * U) *
        Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
      zSubV R[X] * (1 + PowerSeries.X) * (1 - PowerSeries.X * U) *
        Ring.inverse (1 - PowerSeries.X ^ 2 * U) =
    zDivV R[X] * (1 - PowerSeries.X ^ 2) *
      (deltaSubV R[X] * qSubV R[X] ^ m * Ring.inverse (1 - deltaSubV R[X] * qSubV R[X] ^ m) -
        rSeries R * deltaSubV R[X] * qSubV R[X] ^ m *
          Ring.inverse (1 - rSeries R * deltaSubV R[X] * qSubV R[X] ^ m))
  calc
    zSubV R[X] * (1 + PowerSeries.X) * (1 - rSeries R * PowerSeries.X * U) *
          Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
        zSubV R[X] * (1 + PowerSeries.X) * (1 - PowerSeries.X * U) *
          Ring.inverse (1 - PowerSeries.X ^ 2 * U)
        = zSubV R[X] * (1 + PowerSeries.X) *
            ((1 - rSeries R * PowerSeries.X * U) *
              Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U) -
              (1 - PowerSeries.X * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U)) := by ring
    _ = zSubV R[X] * (1 + PowerSeries.X) *
          ((1 - PowerSeries.X) * PowerSeries.X *
            (U * Ring.inverse (1 - PowerSeries.X ^ 2 * U) -
              rSeries R * U * Ring.inverse (1 - rSeries R * PowerSeries.X ^ 2 * U))) := by
          rw [hdiff_frac]
    _ = zDivV R[X] * (1 - PowerSeries.X ^ 2) *
          ((PowerSeries.X ^ 2 * U) * Ring.inverse (1 - PowerSeries.X ^ 2 * U) -
            rSeries R * (PowerSeries.X ^ 2 * U) *
              Ring.inverse (1 - rSeries R * (PowerSeries.X ^ 2 * U))) := by
          rw [zSubV_def, ← mul_assoc (rSeries R) (PowerSeries.X ^ 2) U]; ring
    _ = zDivV R[X] * (1 - PowerSeries.X ^ 2) *
          (deltaSubV R[X] * qSubV R[X] ^ m * Ring.inverse (1 - deltaSubV R[X] * qSubV R[X] ^ m) -
            rSeries R * deltaSubV R[X] * qSubV R[X] ^ m *
              Ring.inverse (1 - rSeries R * deltaSubV R[X] * qSubV R[X] ^ m)) := by
          rw [hXU, ← mul_assoc (rSeries R)]

/-- Individual Lambert term $\frac{\delta(v)^k q(v)^k (1 - R(v, t)^k)}{1 - q(v)^k}$ in
$(R[t])\llbracket v \rrbracket$. -/
noncomputable def lambertTermV (R : Type*) [CommRing R] (k : ℕ) : R[X]⟦X⟧ :=
  deltaSubV R[X] ^ k * qSubV R[X] ^ k * (1 - rSeries R ^ k) *
    Ring.inverse (1 - qSubV R[X] ^ k)

/-- Definitional unfolding of `lambertTermV`. -/
theorem lambertTermV_def (R : Type*) [CommRing R] (k : ℕ) :
    lambertTermV R k =
      deltaSubV R[X] ^ k * qSubV R[X] ^ k * (1 - rSeries R ^ k) *
        Ring.inverse (1 - qSubV R[X] ^ k) :=
  rfl

/-- Lambert sum $\sum_{k \ge 1} \frac{\delta(v)^k q(v)^k (1 - R(v, t)^k)}{1 - q(v)^k}$ in
$(R[t])\llbracket v \rrbracket$. -/
noncomputable def lambertSeriesV (R : Type*) [CommRing R] : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (lambertTermV R k)

/-- Definitional unfolding of `lambertSeriesV`. -/
theorem lambertSeriesV_def (R : Type*) [CommRing R] :
    lambertSeriesV R =
      PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (lambertTermV R k) :=
  rfl

private lemma X_pow_two_mul_dvd_lambertTermV (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.X : R[X]⟦X⟧) ^ (2 * k) ∣ lambertTermV R k := by
  have hd : (PowerSeries.X : R[X]⟦X⟧) ^ k ∣ deltaSubV R[X] ^ k :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_deltaSubV R[X])) k
  have hq : (PowerSeries.X : R[X]⟦X⟧) ^ k ∣ qSubV R[X] ^ k :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_qSubV R[X])) k
  rw [lambertTermV_def, two_mul, pow_add]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul hd hq) _) _

/-- Infinite series convergence for `lambertSeriesV R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_lambertSeriesV (R : Type*) [CommRing R] [TopologicalSpace R[X]] :
    HasSum (fun k : ℕ ↦ lambertTermV R (k + 1)) (lambertSeriesV R) := by
  refine hasSum_Ico_of_coeff_eq_zero (lambertTermV R) fun k n hn ↦ ?_
  exact (PowerSeries.X_pow_dvd_iff.mp (X_pow_two_mul_dvd_lambertTermV R (k + 1))) n (by omega)

/-- Double-sum Lambert identity
$G(z(v), t) - z(v) t = \frac{z(v)(1 - v^2)}{v}
\sum_{k \ge 1} \frac{\delta(v)^k q(v)^k (1 - R(v, t)^k)}{1 - q(v)^k}$
in $(R[t])\llbracket v \rrbracket$. -/
theorem lambert_double_sum_vSeries (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (bivariateDeepestSeries R - PowerSeries.C Polynomial.X * PowerSeries.X).subst (zSubV R[X]) =
      zDivV R[X] * (1 - PowerSeries.X ^ 2) * lambertSeriesV R := by
  have hz0 : PowerSeries.constantCoeff (zSubV R[X]) = 0 := constantCoeff_zSubV R[X]
  have hs : PowerSeries.HasSubst (zSubV R[X]) := .of_constantCoeff_zero' hz0
  refine PowerSeries.ext fun n ↦ ?_
  have htrunc : (bivariateDeepestSeries R - PowerSeries.C Polynomial.X * PowerSeries.X) -
      ∑ m ∈ Finset.Ico 1 (n + 1), deepestLevelIncrement R m =
      (bivariateDeepestSeries R - deepestPartialSum R n) := by
    rw [deepestPartialSum_def]
    ring
  have hdvd_diff : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
      bivariateDeepestSeries R - deepestPartialSum R n :=
    PowerSeries.X_pow_dvd_iff.mpr fun j hj ↦ by
      rw [map_sub, coeff_bivariateDeepestSeries_eq_partialSum R (by omega : j ≤ n), sub_self]
  have hsub_eq : PowerSeries.coeff n
      ((bivariateDeepestSeries R - PowerSeries.C Polynomial.X * PowerSeries.X).subst
        (zSubV R[X])) =
      PowerSeries.coeff n
        (∑ m ∈ Finset.Ico 1 (n + 1), (deepestLevelIncrement R m).subst (zSubV R[X])) := by
    have hdiff_sub : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
        ((bivariateDeepestSeries R - PowerSeries.C Polynomial.X * PowerSeries.X) -
          ∑ m ∈ Finset.Ico 1 (n + 1), deepestLevelIncrement R m).subst (zSubV R[X]) := by
      rw [htrunc]
      exact PowerSeries.X_pow_dvd_subst hz0 hdvd_diff
    have hc := (PowerSeries.X_pow_dvd_iff.mp hdiff_sub) n (Nat.lt_succ_self n)
    rw [PowerSeries.subst_sub hs, map_sub, sub_eq_zero,
      ← PowerSeries.coe_substAlgHom hs, map_sum] at hc
    simpa only [PowerSeries.coe_substAlgHom, PowerSeries.subst_sub hs] using hc
  rw [hsub_eq, map_sum]
  have hterm : ∀ m ∈ Finset.Ico 1 (n + 1),
      PowerSeries.coeff n ((deepestLevelIncrement R m).subst (zSubV R[X])) =
        PowerSeries.coeff n (zDivV R[X] * (1 - PowerSeries.X ^ 2) *
          ∑ k ∈ Finset.Ico 1 (n + 2),
            deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [bivariateLevelSeries_sub_evalAtZeroT_subst_zSubV R hm1]
    set a : R[X]⟦X⟧ := deltaSubV R[X] * qSubV R[X] ^ m
    have ha0 : PowerSeries.constantCoeff a = 0 := by simp [a, constantCoeff_deltaSubV]
    have hra0 : PowerSeries.constantCoeff (rSeries R * a) = 0 := by simp [ha0]
    have hgeom_a : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
        a * Ring.inverse (1 - a) - ∑ k ∈ Finset.Ico 1 (n + 2), a ^ k := by
      rw [inverse_one_sub_eq_geomSeries ha0]
      have hsub_s : a * geomSeries a - ∑ k ∈ Finset.Ico 1 (n + 2), a ^ k =
          a * (geomSeries a - ∑ j ∈ Finset.range (n + 1), a ^ j) := by
        rw [mul_sub, Finset.mul_sum]
        simp_rw [← pow_succ']
        rw [Finset.sum_Ico_eq_sum_range]
        simp [add_comm]
      rw [hsub_s]
      exact dvd_mul_of_dvd_right (X_pow_dvd_geomSeries_sub_sum ha0 n) a
    have hgeom_ra : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
        rSeries R * a * Ring.inverse (1 - rSeries R * a) -
          ∑ k ∈ Finset.Ico 1 (n + 2), (rSeries R * a) ^ k := by
      rw [inverse_one_sub_eq_geomSeries hra0]
      have hsub_s : (rSeries R * a) * geomSeries (rSeries R * a) -
          ∑ k ∈ Finset.Ico 1 (n + 2), (rSeries R * a) ^ k =
          (rSeries R * a) * (geomSeries (rSeries R * a) -
            ∑ j ∈ Finset.range (n + 1), (rSeries R * a) ^ j) := by
        rw [mul_sub, Finset.mul_sum]
        simp_rw [← pow_succ']
        rw [Finset.sum_Ico_eq_sum_range]
        simp [add_comm]
      rw [hsub_s]
      exact dvd_mul_of_dvd_right (X_pow_dvd_geomSeries_sub_sum hra0 n) (rSeries R * a)
    have hdvd_tot : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
        zDivV R[X] * (1 - PowerSeries.X ^ 2) *
          (a * Ring.inverse (1 - a) - rSeries R * a * Ring.inverse (1 - rSeries R * a)) -
        zDivV R[X] * (1 - PowerSeries.X ^ 2) *
          ∑ k ∈ Finset.Ico 1 (n + 2),
            deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k) := by
      have hsum_eq : (∑ k ∈ Finset.Ico 1 (n + 2), a ^ k) -
          (∑ k ∈ Finset.Ico 1 (n + 2), (rSeries R * a) ^ k) =
          ∑ k ∈ Finset.Ico 1 (n + 2),
            deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [a, mul_pow, ← pow_mul]
        ring
      rw [← hsum_eq, ← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      calc
        (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1)
            ∣ (a * Ring.inverse (1 - a) - ∑ k ∈ Finset.Ico 1 (n + 2), a ^ k) -
                (rSeries R * a * Ring.inverse (1 - rSeries R * a) -
                  ∑ k ∈ Finset.Ico 1 (n + 2), (rSeries R * a) ^ k) :=
              dvd_sub hgeom_a hgeom_ra
        _ = (a * Ring.inverse (1 - a) - rSeries R * a * Ring.inverse (1 - rSeries R * a)) -
              ((∑ k ∈ Finset.Ico 1 (n + 2), a ^ k) -
                ∑ k ∈ Finset.Ico 1 (n + 2), (rSeries R * a) ^ k) := by ring
    have hc := (PowerSeries.X_pow_dvd_iff.mp hdvd_tot) n (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at hc
    simpa only [a, mul_assoc] using hc
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hdvd_L : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
      lambertSeriesV R - ∑ k ∈ Finset.Ico 1 (n + 2), lambertTermV R k := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, lambertSeriesV_def, PowerSeries.coeff_mk, map_sum,
      ← Finset.sum_sdiff (Finset.Ico_subset_Ico_right (by omega : j + 1 ≤ n + 2))]
    have hzero : ∑ k ∈ Finset.Ico 1 (n + 2) \ Finset.Ico 1 (j + 1),
        PowerSeries.coeff j (lambertTermV R k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico, not_and, not_lt] at hk
      have hj1 : j + 1 ≤ k := hk.2 hk.1.1
      exact (PowerSeries.X_pow_dvd_iff.mp (X_pow_two_mul_dvd_lambertTermV R k)) j (by omega)
    rw [hzero, zero_add, sub_self]
  have hdvd_q : ∀ k ∈ Finset.Ico 1 (n + 2),
      (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
        (∑ m ∈ Finset.Ico 1 (n + 1),
          deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k)) -
        lambertTermV R k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    set qk : R[X]⟦X⟧ := qSubV R[X] ^ k
    have hqk0 : PowerSeries.constantCoeff qk = 0 := by
      simp [qk, constantCoeff_qSubV, Nat.ne_of_gt hk1]
    have hfac : (∑ m ∈ Finset.Ico 1 (n + 1),
          deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k)) -
        lambertTermV R k =
        (deltaSubV R[X] ^ k * (1 - rSeries R ^ k)) *
          (qk * (∑ j ∈ Finset.range n, qk ^ j - Ring.inverse (1 - qk))) := by
      rw [lambertTermV_def]
      have hsum_q : ∑ m ∈ Finset.Ico 1 (n + 1),
          deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k) =
          deltaSubV R[X] ^ k * (1 - rSeries R ^ k) * (qk * ∑ j ∈ Finset.range n, qk ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [qk, ← pow_mul, mul_comm k (1 + j)]
        ring
      rw [hsum_q]
      change deltaSubV R[X] ^ k * (1 - rSeries R ^ k) * (qk * ∑ j ∈ Finset.range n, qk ^ j) -
          deltaSubV R[X] ^ k * qk * (1 - rSeries R ^ k) * Ring.inverse (1 - qk) =
        (deltaSubV R[X] ^ k * (1 - rSeries R ^ k)) *
          (qk * (∑ j ∈ Finset.range n, qk ^ j - Ring.inverse (1 - qk)))
      ring
    rw [hfac, inverse_one_sub_eq_geomSeries hqk0]
    have hd1 : (PowerSeries.X : R[X]⟦X⟧) ^ n ∣
        ∑ j ∈ Finset.range n, qk ^ j - geomSeries qk := by
      rcases n with _ | n
      · simp
      · simpa only [neg_sub] using dvd_neg.mpr (X_pow_dvd_geomSeries_sub_sum hqk0 n)
    have hqkd : (PowerSeries.X : R[X]⟦X⟧) ∣ qk :=
      (PowerSeries.X_dvd_iff.mpr hqk0)
    rw [pow_succ']
    exact dvd_mul_of_dvd_right (mul_dvd_mul hqkd hd1) _
  have hdvd_all : (PowerSeries.X : R[X]⟦X⟧) ^ (n + 1) ∣
      zDivV R[X] * (1 - PowerSeries.X ^ 2) *
        (∑ k ∈ Finset.Ico 1 (n + 2),
          ∑ m ∈ Finset.Ico 1 (n + 1),
            deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k)) -
      zDivV R[X] * (1 - PowerSeries.X ^ 2) * lambertSeriesV R := by
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have hsplit : (∑ k ∈ Finset.Ico 1 (n + 2),
          ∑ m ∈ Finset.Ico 1 (n + 1),
            deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k)) -
        lambertSeriesV R =
        (∑ k ∈ Finset.Ico 1 (n + 2),
          ((∑ m ∈ Finset.Ico 1 (n + 1),
            deltaSubV R[X] ^ k * qSubV R[X] ^ (k * m) * (1 - rSeries R ^ k)) -
            lambertTermV R k)) -
        (lambertSeriesV R - ∑ k ∈ Finset.Ico 1 (n + 2), lambertTermV R k) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    exact dvd_sub (Finset.dvd_sum hdvd_q) hdvd_L
  have hc := (PowerSeries.X_pow_dvd_iff.mp hdvd_all) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hc
  exact hc

end LambertDoubleSum

end Papers.arxiv_2202_05455
