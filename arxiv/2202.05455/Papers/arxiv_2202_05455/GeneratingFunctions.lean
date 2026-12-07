module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2202_05455.GeneratingFunctions.Bivariate

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generating Functions for Marked Ordered Trees and Deepest Nodes

This module re-exports `Papers.arxiv_2202_05455.GeneratingFunctions.Bivariate` (and
`Papers.arxiv_2202_05455.GeneratingFunctions.Univariate`) and establishes the explicit
Lambert-binomial generating function for $G(z, t)$, differentiation with respect to $t$ at $t = 1$,
and exact low-order polynomial coefficient checks from Helmut Prodinger's paper
*"Deepest nodes in marked ordered trees"* (`arXiv:2202.05455v2`, Section 3).

## Main declarations

- **Explicit Lambert-binomial generating function**:
  - `Papers.arxiv_2202_05455.binomialLambertTermV`,
    `Papers.arxiv_2202_05455.binomialLambertSeriesV`: binomial-Lambert terms and sum
    $\sum_{1 \le i \le k} \binom{k}{i} (R(v, t) - 1)^i \frac{\delta(v)^k q(v)^k}{1 - q(v)^k}$.
  - `Papers.arxiv_2202_05455.explicit_deepest_generating_function_vSeries`,
    `Papers.arxiv_2202_05455.explicit_deepest_generating_function_vSeries_hasSum`,
    `Papers.arxiv_2202_05455.explicit_deepest_generating_function_zSeries`: explicit
    generating function formula for $G(z, t)$ in both $v$-series and $z$-series forms.
- **Differentiation with respect to $t$ at $t = 1$**:
  - `Papers.arxiv_2202_05455.partialDerivT`: formal partial derivative
    $\frac{\partial}{\partial t}$ on $(R[t])\llbracket z \rrbracket$, with Leibniz, power, inverse,
    and substitution rules.
  - `Papers.arxiv_2202_05455.hasDerivAt_deepestPartialSum_one`: analytic `HasDerivAt` at
    $t = 1$ for every finite truncation $S_H(z, t)$ over a normed field.
  - `Papers.arxiv_2202_05455.derivAtOneTTermV`,
    `Papers.arxiv_2202_05455.derivAtOneTLambertV`,
    `Papers.arxiv_2202_05455.derivAtOneT_deepest_vSeries`,
    `Papers.arxiv_2202_05455.derivAtOneT_deepest_zSeries`: closed form
    $$\left.\frac{\partial}{\partial t} G(z(v), t)\right|_{t=1}
    = z(v) + \frac{(1 - v^2)^2}{(v + 2)(2v + 1)}
      \sum_{k \ge 1} \frac{k \, v^{2k - 1} q(v)^k}{1 - q(v)^k}$$
    and its $z$-series pullback via $v(z)$.

## Source correspondence

- Section 3 (`Continuing with exact analysis`):
  `binomialLambertTermV`, `binomialLambertSeriesV`, `explicit_deepest_generating_function_vSeries`,
  `explicit_deepest_generating_function_zSeries`, `hasDerivAt_deepestPartialSum_one`,
  `evalTRingHom_one_partialDerivT_one_sub_rSeries_pow`, `derivAtOneT_deepest_vSeries`,
  `derivAtOneT_deepest_zSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2202_05455

section MainHelpers

private lemma inverse_eq_of_mul_eq_one'' {A : Type*} [CommRing A] {u v : A} (h : u * v = 1) :
    Ring.inverse u = v := by
  have hu : IsUnit u := IsUnit.of_mul_eq_one (a := u) (b := v) h
  rw [← one_mul v, ← Ring.inverse_mul_cancel u hu, mul_assoc, h, mul_one]

private lemma isUnit_powerSeries_of_constantCoeff_eq_one'' {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 1) : IsUnit u :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)

private lemma ringHom_map_inverse'' {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {u : A} (hu : IsUnit u) : φ (Ring.inverse u) = Ring.inverse (φ u) := by
  refine (inverse_eq_of_mul_eq_one'' ?_).symm
  rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one]

private lemma inverse_mul_inverse_of_isUnit'' {A : Type*} [CommRing A] {u v : A}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u * Ring.inverse v = Ring.inverse (u * v) := by
  refine (inverse_eq_of_mul_eq_one'' ?_).symm
  calc
    (u * v) * (Ring.inverse u * Ring.inverse v)
        = (u * Ring.inverse u) * (v * Ring.inverse v) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel u hu, Ring.mul_inverse_cancel v hv, mul_one]

private lemma hasSum_of_coeff_eq_zero'' {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ k n, n < k → PowerSeries.coeff n (f k) = 0) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (f k)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact hf k n (Nat.lt_of_succ_le hk)

private lemma hasSum_Ico_of_coeff_eq_zero'' {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ k n, n < k + 1 → PowerSeries.coeff n (f (k + 1)) = 0) :
    HasSum (fun k ↦ f (k + 1))
      (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (f k)) := by
  have h1 := hasSum_of_coeff_eq_zero'' (fun k ↦ f (k + 1)) fun k n hn ↦ hf k n (by omega)
  convert h1 using 2
  ext n
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, hf n n (Nat.lt_succ_self n), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k]

private lemma ringHom_powerSeries_map_subst'' {A B : Type*} [CommRing A] [CommRing B]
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

end MainHelpers

/-! ### Section 5B: Explicit Binomial-Lambert Generating Function -/

section ExplicitDeepestGF

/-- Individual binomial-Lambert term
$\left(\sum_{i=1}^k \binom{k}{i} (R(v, t) - 1)^i\right)
\frac{\delta(v)^k q(v)^k}{1 - q(v)^k}$ in $(R[t])\llbracket v \rrbracket$. -/
noncomputable def binomialLambertTermV (R : Type*) [CommRing R] (k : ℕ) : R[X]⟦X⟧ :=
  (∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i) *
    deltaSubV R[X] ^ k * qSubV R[X] ^ k * Ring.inverse (1 - qSubV R[X] ^ k)

/-- Definitional unfolding of `binomialLambertTermV`. -/
theorem binomialLambertTermV_def (R : Type*) [CommRing R] (k : ℕ) :
    binomialLambertTermV R k =
      (∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i) *
        deltaSubV R[X] ^ k * qSubV R[X] ^ k * Ring.inverse (1 - qSubV R[X] ^ k) :=
  rfl

/-- Binomial-Lambert double sum
$\sum_{1 \le i \le k} \binom{k}{i} (R(v, t) - 1)^i \frac{\delta(v)^k q(v)^k}{1 - q(v)^k}$ in
$(R[t])\llbracket v \rrbracket$. -/
noncomputable def binomialLambertSeriesV (R : Type*) [CommRing R] : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (binomialLambertTermV R k)

/-- Definitional unfolding of `binomialLambertSeriesV`. -/
theorem binomialLambertSeriesV_def (R : Type*) [CommRing R] :
    binomialLambertSeriesV R =
      PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (binomialLambertTermV R k) :=
  rfl

private lemma X_pow_two_mul_dvd_binomialLambertTermV (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.X : R[X]⟦X⟧) ^ (2 * k) ∣ binomialLambertTermV R k := by
  have hd : (PowerSeries.X : R[X]⟦X⟧) ^ k ∣ deltaSubV R[X] ^ k :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_deltaSubV R[X])) k
  have hq : (PowerSeries.X : R[X]⟦X⟧) ^ k ∣ qSubV R[X] ^ k :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_qSubV R[X])) k
  rw [binomialLambertTermV_def, two_mul, pow_add]
  calc
    (PowerSeries.X : R[X]⟦X⟧) ^ k * PowerSeries.X ^ k
        ∣ deltaSubV R[X] ^ k * qSubV R[X] ^ k := mul_dvd_mul hd hq
    _ ∣ (∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i) *
          deltaSubV R[X] ^ k * qSubV R[X] ^ k * Ring.inverse (1 - qSubV R[X] ^ k) := by
        rw [show (∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i) *
              deltaSubV R[X] ^ k * qSubV R[X] ^ k * Ring.inverse (1 - qSubV R[X] ^ k) =
            (deltaSubV R[X] ^ k * qSubV R[X] ^ k) *
              ((∑ i ∈ Finset.Ico 1 (k + 1),
                (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i) *
                Ring.inverse (1 - qSubV R[X] ^ k)) by ring]
        exact dvd_mul_right _ _

/-- Infinite series convergence for `binomialLambertSeriesV R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_binomialLambertSeriesV (R : Type*) [CommRing R] [TopologicalSpace R[X]] :
    HasSum (fun k : ℕ ↦ binomialLambertTermV R (k + 1)) (binomialLambertSeriesV R) := by
  refine hasSum_Ico_of_coeff_eq_zero'' (binomialLambertTermV R) fun k n hn ↦ ?_
  exact (PowerSeries.X_pow_dvd_iff.mp
    (X_pow_two_mul_dvd_binomialLambertTermV R (k + 1))) n (by omega)

private lemma neg_lambertTermV_eq_binomialLambertTermV (R : Type*) [CommRing R] (k : ℕ) :
    -lambertTermV R k = binomialLambertTermV R k := by
  have hbin : rSeries R ^ k - 1 =
      ∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i := by
    have h := add_pow (rSeries R - 1) (1 : R[X]⟦X⟧) k
    rw [sub_add_cancel, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one] at h
    have hsub : (∑ x ∈ Finset.Ico 1 k.succ, (rSeries R - 1) ^ x * (Nat.choose k x : R[X]⟦X⟧)) =
        ∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsub] at h
    linear_combination h
  rw [lambertTermV_def, binomialLambertTermV_def]
  calc
    -(deltaSubV R[X] ^ k * qSubV R[X] ^ k * (1 - rSeries R ^ k) *
        Ring.inverse (1 - qSubV R[X] ^ k))
        = (rSeries R ^ k - 1) * deltaSubV R[X] ^ k * qSubV R[X] ^ k *
            Ring.inverse (1 - qSubV R[X] ^ k) := by ring
    _ = (∑ i ∈ Finset.Ico 1 (k + 1), (Nat.choose k i : R[X]⟦X⟧) * (rSeries R - 1) ^ i) *
          deltaSubV R[X] ^ k * qSubV R[X] ^ k * Ring.inverse (1 - qSubV R[X] ^ k) := by rw [hbin]

/-- **Explicit generating function for deepest nodes in marked ordered trees ($v$-series form)**:
$$G\bigl(z(v), t\bigr) = z(v) t + \frac{z(v)(v^2 - 1)}{v}
\sum_{1 \le i \le k} \binom{k}{i} \bigl(R(v, t) - 1\bigr)^i \frac{\delta(v)^k q(v)^k}{1 - q(v)^k}$$
in $(R[t])\llbracket v \rrbracket$. -/
theorem explicit_deepest_generating_function_vSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    (bivariateDeepestSeries R).subst (zSubV R[X]) =
      zSubV R[X] * PowerSeries.C Polynomial.X +
        zDivV R[X] * (PowerSeries.X ^ 2 - 1) * binomialLambertSeriesV R := by
  have hs : PowerSeries.HasSubst (zSubV R[X]) :=
    .of_constantCoeff_zero' (constantCoeff_zSubV R[X])
  have hneg : -lambertSeriesV R = binomialLambertSeriesV R := by
    ext n m
    have hsum : -(∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (lambertTermV R k)) =
        ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (binomialLambertTermV R k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_neg, neg_lambertTermV_eq_binomialLambertTermV]
    rw [map_neg, lambertSeriesV_def, binomialLambertSeriesV_def, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    exact congrArg (fun p : R[X] ↦ p.coeff m) hsum
  have hlam : (bivariateDeepestSeries R).subst (zSubV R[X]) -
      PowerSeries.C Polynomial.X * zSubV R[X] =
      zDivV R[X] * (1 - PowerSeries.X ^ 2) * lambertSeriesV R := by
    have h0 := lambert_double_sum_vSeries R
    rw [PowerSeries.subst_sub hs, PowerSeries.subst_mul hs, PowerSeries.subst_C,
      PowerSeries.subst_X hs] at h0
    exact h0
  calc
    (bivariateDeepestSeries R).subst (zSubV R[X])
        = PowerSeries.C Polynomial.X * zSubV R[X] +
            ((bivariateDeepestSeries R).subst (zSubV R[X]) -
              PowerSeries.C Polynomial.X * zSubV R[X]) := by ring
    _ = PowerSeries.C Polynomial.X * zSubV R[X] +
          zDivV R[X] * (1 - PowerSeries.X ^ 2) * lambertSeriesV R := by rw [hlam]
    _ = zSubV R[X] * PowerSeries.C Polynomial.X +
          zDivV R[X] * (PowerSeries.X ^ 2 - 1) * (-lambertSeriesV R) := by ring
    _ = zSubV R[X] * PowerSeries.C Polynomial.X +
          zDivV R[X] * (PowerSeries.X ^ 2 - 1) * binomialLambertSeriesV R := by rw [hneg]

/-- Infinite-sum `HasSum` form of `explicit_deepest_generating_function_vSeries` in
`PowerSeries.WithPiTopology`. -/
theorem explicit_deepest_generating_function_vSeries_hasSum (R : Type*) [CommRing R]
    [Invertible (2 : R)] [TopologicalSpace R[X]] [IsTopologicalRing R[X]] :
    HasSum
      (fun k : ℕ ↦
        zDivV R[X] * (PowerSeries.X ^ 2 - 1) * binomialLambertTermV R (k + 1))
      ((bivariateDeepestSeries R).subst (zSubV R[X]) -
        zSubV R[X] * PowerSeries.C Polynomial.X) := by
  have h2 := (hasSum_binomialLambertSeriesV R).mul_left (zDivV R[X] * (PowerSeries.X ^ 2 - 1))
  have heq : (bivariateDeepestSeries R).subst (zSubV R[X]) -
      zSubV R[X] * PowerSeries.C Polynomial.X =
      zDivV R[X] * (PowerSeries.X ^ 2 - 1) * binomialLambertSeriesV R := by
    rw [explicit_deepest_generating_function_vSeries R]
    ring
  rwa [heq]

/-- **Explicit generating function for deepest nodes in marked ordered trees ($z$-series form)**:
substituting $v = v(z)$ (`vSeriesOfX R[X]`) into `explicit_deepest_generating_function_vSeries`
expresses $G(z, t)$ directly in $(R[t])\llbracket z \rrbracket$. -/
theorem explicit_deepest_generating_function_zSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    bivariateDeepestSeries R =
      PowerSeries.C Polynomial.X * PowerSeries.X +
        PowerSeries.subst (vSeriesOfX R[X])
          (zDivV R[X] * (PowerSeries.X ^ 2 - 1) * binomialLambertSeriesV R) := by
  have hv : PowerSeries.HasSubst (vSeriesOfX R[X]) :=
    .of_constantCoeff_zero' (constantCoeff_vSeriesOfX R[X])
  have h := congrArg (PowerSeries.subst (vSeriesOfX R[X]))
    (explicit_deepest_generating_function_vSeries R)
  rw [subst_vSeriesOfX_zSubV R[X] (bivariateDeepestSeries R),
    PowerSeries.subst_add hv, PowerSeries.subst_mul hv, zSubV_subst_vSeriesOfX R[X],
    PowerSeries.subst_C, mul_comm PowerSeries.X] at h
  exact h

end ExplicitDeepestGF

/-! ### Section 6: Differentiation with Respect to $t$ at $t = 1$ -/

section DerivAtOneT

/-- Formal partial derivative $\frac{\partial}{\partial t}$ on $(R[t])\llbracket z \rrbracket$,
applying `Polynomial.derivative` coefficientwise. -/
noncomputable def partialDerivT (R : Type*) [CommRing R] : R[X]⟦X⟧ →+ R[X]⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).derivative
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

/-- Coefficient of `partialDerivT R F`. -/
@[simp]
theorem coeff_partialDerivT (R : Type*) [CommRing R] (F : R[X]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (partialDerivT R F) = (PowerSeries.coeff n F).derivative := by
  dsimp only [partialDerivT]
  exact PowerSeries.coeff_mk n (fun m ↦ (PowerSeries.coeff m F).derivative)

/-- Partial derivative of `PowerSeries.C p` with respect to $t$ is `PowerSeries.C p.derivative`. -/
@[simp]
theorem partialDerivT_C (R : Type*) [CommRing R] (p : R[X]) :
    partialDerivT R (PowerSeries.C p) = PowerSeries.C p.derivative := by
  ext n
  rw [coeff_partialDerivT, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

/-- Partial derivative of `1` with respect to $t$ is `0`. -/
@[simp]
theorem partialDerivT_one (R : Type*) [CommRing R] :
    partialDerivT R 1 = 0 := by
  rw [← map_one PowerSeries.C, partialDerivT_C, Polynomial.derivative_one, map_zero]

/-- Partial derivative of `PowerSeries.X` with respect to $t$ is `0`. -/
@[simp]
theorem partialDerivT_X (R : Type*) [CommRing R] :
    partialDerivT R PowerSeries.X = 0 := by
  ext n
  rw [coeff_partialDerivT, PowerSeries.coeff_X]
  split_ifs <;> simp

/-- Partial derivative of any lifted series `liftSeriesRingHom R f` with respect to $t$ is `0`. -/
@[simp]
theorem partialDerivT_liftSeriesRingHom (R : Type*) [CommRing R] (f : R⟦X⟧) :
    partialDerivT R (liftSeriesRingHom R f) = 0 := by
  ext n
  simp [liftSeriesRingHom_def]

/-- Leibniz product rule for `partialDerivT`. -/
theorem partialDerivT_mul (R : Type*) [CommRing R] (F G : R[X]⟦X⟧) :
    partialDerivT R (F * G) = partialDerivT R F * G + F * partialDerivT R G := by
  ext n
  simp only [map_add, coeff_partialDerivT, PowerSeries.coeff_mul, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

/-- Power rule for `partialDerivT`. -/
theorem partialDerivT_pow (R : Type*) [CommRing R] (F : R[X]⟦X⟧) (k : ℕ) :
    partialDerivT R (F ^ k) = (k : R[X]⟦X⟧) * F ^ (k - 1) * partialDerivT R F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ, partialDerivT_mul, ih]
      push_cast
      ring

/-- Inverse rule for `partialDerivT` on a unit $U \in (R[t])\llbracket z \rrbracket$. -/
theorem partialDerivT_inverse (R : Type*) [CommRing R] {U : R[X]⟦X⟧} (hU : IsUnit U) :
    partialDerivT R (Ring.inverse U) = -partialDerivT R U * Ring.inverse U ^ 2 := by
  have h1 : partialDerivT R (Ring.inverse U * U) = 0 := by
    rw [Ring.inverse_mul_cancel _ hU]
    simp
  rw [partialDerivT_mul] at h1
  calc
    partialDerivT R (Ring.inverse U)
        = partialDerivT R (Ring.inverse U) * (U * Ring.inverse U) := by
          rw [Ring.mul_inverse_cancel _ hU, mul_one]
    _ = (partialDerivT R (Ring.inverse U) * U + Ring.inverse U * partialDerivT R U) *
          Ring.inverse U - partialDerivT R U * Ring.inverse U ^ 2 := by ring
    _ = -partialDerivT R U * Ring.inverse U ^ 2 := by rw [h1, zero_mul, zero_sub, neg_mul]

/-- `partialDerivT` commutes with substitution by any lifted series `liftSeriesRingHom R a` with
`constantCoeff a = 0`. -/
theorem partialDerivT_subst_lift (R : Type*) [CommRing R] (F : R[X]⟦X⟧) {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) :
    partialDerivT R (F.subst (liftSeriesRingHom R a)) =
      (partialDerivT R F).subst (liftSeriesRingHom R a) := by
  have ha' : PowerSeries.constantCoeff (liftSeriesRingHom R a) = 0 := by
    rw [liftSeriesRingHom_def, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero]
  refine PowerSeries.ext fun n ↦ ?_
  have hd : (∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k F • PowerSeries.coeff n (liftSeriesRingHom R a ^ k)).derivative =
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k F • PowerSeries.coeff n (liftSeriesRingHom R a ^ k)).derivative :=
    Polynomial.derivative_sum
  rw [coeff_partialDerivT, PowerSeries.coeff_subst_eq_sum_range _ ha',
    PowerSeries.coeff_subst_eq_sum_range _ ha', hd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : PowerSeries.coeff n (liftSeriesRingHom R a ^ k) =
      Polynomial.C (PowerSeries.coeff n (a ^ k)) := by
    rw [← map_pow, liftSeriesRingHom_def, PowerSeries.coeff_map]
  simp only [smul_eq_mul, hpow, Polynomial.derivative_mul, Polynomial.derivative_C,
    mul_zero, add_zero, coeff_partialDerivT]

/-- Analytic `HasDerivAt` at $t = 1$ for every truncation $S_H(z, t)$ (`deepestPartialSum 𝕜 H`)
and every degree $n \le H$ over a normed field `𝕜`. -/
theorem hasDerivAt_deepestPartialSum_one (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {H n : ℕ} (hnH : n ≤ H) :
    HasDerivAt
      (fun t : 𝕜 ↦ (PowerSeries.coeff n (deepestPartialSum 𝕜 H)).eval t)
      (PowerSeries.coeff n (evalTRingHom 1 (partialDerivT 𝕜 (bivariateDeepestSeries 𝕜))))
      1 := by
  have hderiv := (PowerSeries.coeff n (deepestPartialSum 𝕜 H)).hasDerivAt (1 : 𝕜)
  have heq : (PowerSeries.coeff n (deepestPartialSum 𝕜 H)).derivative.eval (1 : 𝕜) =
      PowerSeries.coeff n (evalTRingHom 1 (partialDerivT 𝕜 (bivariateDeepestSeries 𝕜))) := by
    rw [evalTRingHom_def, PowerSeries.coeff_map, coeff_partialDerivT, Polynomial.coe_evalRingHom,
      coeff_bivariateDeepestSeries_eq_partialSum 𝕜 hnH]
  exact heq ▸ hderiv

private lemma evalTRingHom_one_partialDerivT_rSeries (R : Type*) [CommRing R] :
    evalTRingHom 1 (partialDerivT R (rSeries R)) =
      -(1 - PowerSeries.X ^ 2) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        Ring.inverse ((1 + 2 * PowerSeries.X) ^ 2) := by
  have huR : IsUnit (rDenV R) := isUnit_powerSeries_of_constantCoeff_eq_one'' (by simp)
  have h3X : partialDerivT R (3 * PowerSeries.X : R[X]⟦X⟧) = 0 := by
    rw [show (3 : R[X]⟦X⟧) = PowerSeries.C 3 from rfl, partialDerivT_mul, partialDerivT_C,
      partialDerivT_X, Polynomial.derivative_ofNat, map_zero, zero_mul, mul_zero, add_zero]
  have hnum_d : partialDerivT R (rNumV R) = -(1 + PowerSeries.X) := by
    rw [rNumV_def, map_sub, map_add, map_add, partialDerivT_one, h3X, add_zero,
      partialDerivT_pow, partialDerivT_X, mul_zero, add_zero, partialDerivT_mul,
      partialDerivT_C, Polynomial.derivative_X, map_one, one_mul, map_add, partialDerivT_one,
      partialDerivT_X, add_zero, mul_zero, add_zero]
    ring
  have hden_d : partialDerivT R (rDenV R) = -PowerSeries.X * (1 + PowerSeries.X) := by
    rw [rDenV_def, map_sub, map_add, map_add, partialDerivT_one, h3X, add_zero,
      partialDerivT_pow, partialDerivT_X, mul_zero, add_zero, partialDerivT_mul,
      partialDerivT_mul, partialDerivT_C, Polynomial.derivative_X, map_one, one_mul,
      partialDerivT_X, mul_zero, add_zero, map_add, partialDerivT_one, partialDerivT_X,
      add_zero, mul_zero, add_zero]
    ring
  have hnum_1 : evalTRingHom 1 (rNumV R) = PowerSeries.X * (2 + PowerSeries.X) := by
    simp [rNumV_def, map_ofNat]; ring
  have hden_1 : evalTRingHom 1 (rDenV R) = 1 + 2 * PowerSeries.X := by
    simp [rDenV_def, map_ofNat]; ring
  have hr_d : partialDerivT R (rSeries R) =
      partialDerivT R (rNumV R) * Ring.inverse (rDenV R) +
        rNumV R * (-partialDerivT R (rDenV R) * Ring.inverse (rDenV R) ^ 2) := by
    rw [rSeries_def, partialDerivT_mul, partialDerivT_inverse R huR]
  have h1 := congrArg (evalTRingHom 1) hr_d
  rw [map_add, map_mul, map_mul, map_mul, map_neg, map_pow, ringHom_map_inverse'' _ huR,
    hnum_d, hden_d, hnum_1, hden_1] at h1
  have hu21 : IsUnit ((1 : R⟦X⟧) + 2 * PowerSeries.X) :=
    isUnit_powerSeries_of_constantCoeff_eq_one'' (by simp)
  have hinv_sq : Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2 =
      Ring.inverse (((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2) := by
    refine (inverse_eq_of_mul_eq_one'' ?_).symm
    rw [← mul_pow, Ring.mul_inverse_cancel _ hu21, one_pow]
  rw [h1]
  simp only [map_neg, map_add, map_one, map_mul, evalTRingHom_X]
  have hneg2 : -(-PowerSeries.X * (1 + PowerSeries.X) : R⟦X⟧) =
      PowerSeries.X * (1 + PowerSeries.X) := by ring
  calc
    -(1 + PowerSeries.X : R⟦X⟧) * Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) +
        PowerSeries.X * (2 + PowerSeries.X) *
          (-(-PowerSeries.X * (1 + PowerSeries.X)) *
            Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2)
        = -(1 + PowerSeries.X) *
            (((1 : R⟦X⟧) + 2 * PowerSeries.X) * Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X)) *
            Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) +
            PowerSeries.X ^ 2 * (2 + PowerSeries.X) * (1 + PowerSeries.X) *
              Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2 := by
          rw [Ring.mul_inverse_cancel _ hu21, hneg2]
          ring
    _ = (-(1 + PowerSeries.X) * (1 + 2 * PowerSeries.X) +
          PowerSeries.X ^ 2 * (2 + PowerSeries.X) * (1 + PowerSeries.X)) *
          Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2 := by ring
    _ = -(1 - PowerSeries.X ^ 2) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
          Ring.inverse ((1 + 2 * PowerSeries.X) ^ 2) := by
          rw [hinv_sq]; ring

/-- Formal derivative identity
$\left.\frac{d}{dt}\bigl(1 - R(v, t)^h\bigr)\right|_{t=1}
= \frac{(1 - v^2)(1 + 3v + v^2) \, h \, (v + 2)^{h-1} v^{h-1}}{(2v + 1)^{h+1}}$
for all $h \ge 1$. -/
theorem evalTRingHom_one_partialDerivT_one_sub_rSeries_pow (R : Type*) [CommRing R] {h : ℕ}
    (hh : 1 ≤ h) :
    evalTRingHom 1 (partialDerivT R (1 - rSeries R ^ h)) =
      (h : R⟦X⟧) * (1 - PowerSeries.X ^ 2) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.X + 2) ^ (h - 1) * PowerSeries.X ^ (h - 1) *
        Ring.inverse ((2 * PowerSeries.X + 1) ^ (h + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [map_sub, partialDerivT_one, zero_sub, map_neg, partialDerivT_pow, map_mul, map_mul,
    map_natCast, map_pow, evalTRingHom_one_rSeries, evalTRingHom_one_partialDerivT_rSeries,
    qSubV_def]
  have hu21 : IsUnit ((1 : R⟦X⟧) + 2 * PowerSeries.X) :=
    isUnit_powerSeries_of_constantCoeff_eq_one'' (by simp)
  have hinv_pow : Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ m *
      Ring.inverse (((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2) =
      Ring.inverse ((2 * PowerSeries.X + 1) ^ (m + 2)) := by
    refine (inverse_eq_of_mul_eq_one'' ?_).symm
    have hpow2 : (2 * PowerSeries.X + 1 : R⟦X⟧) ^ (m + 2) =
        (1 + 2 * PowerSeries.X) ^ m * (1 + 2 * PowerSeries.X) ^ 2 := by ring
    rw [hpow2, mul_mul_mul_comm, ← mul_pow, Ring.mul_inverse_cancel _ hu21,
      Ring.mul_inverse_cancel _ (hu21.pow 2), one_pow, mul_one]
  have hqpow : (PowerSeries.X * (2 + PowerSeries.X) *
      Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X)) ^ m =
      (PowerSeries.X + 2) ^ m * PowerSeries.X ^ m *
        Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ m := by
    rw [mul_pow, mul_pow, add_comm (2 : R⟦X⟧) PowerSeries.X]
    ring
  simp only [Nat.add_sub_cancel]
  rw [hqpow]
  calc
    -((↑(m + 1) : R⟦X⟧) *
        ((PowerSeries.X + 2) ^ m * PowerSeries.X ^ m *
          Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ m) *
        (-(1 - PowerSeries.X ^ 2) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
          Ring.inverse (((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2)))
        = (↑(m + 1) : R⟦X⟧) * (1 - PowerSeries.X ^ 2) *
            (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
            (PowerSeries.X + 2) ^ m * PowerSeries.X ^ m *
            (Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ m *
              Ring.inverse (((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ 2)) := by ring
    _ = (↑(m + 1) : R⟦X⟧) * (1 - PowerSeries.X ^ 2) *
          (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
          (PowerSeries.X + 2) ^ m * PowerSeries.X ^ m *
          Ring.inverse ((2 * PowerSeries.X + 1) ^ (m + 2)) := by rw [hinv_pow]

/-- Individual term $k \, v^{2k - 1} \frac{q(v)^k}{1 - q(v)^k}$ in the $t = 1$ derivative
of $G(z(v), t)$. -/
noncomputable def derivAtOneTTermV (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (k : R⟦X⟧) * PowerSeries.X ^ (2 * k - 1) * qSubV R ^ k *
    Ring.inverse (1 - qSubV R ^ k)

/-- Definitional unfolding of `derivAtOneTTermV`. -/
theorem derivAtOneTTermV_def (R : Type*) [CommRing R] (k : ℕ) :
    derivAtOneTTermV R k =
      (k : R⟦X⟧) * PowerSeries.X ^ (2 * k - 1) * qSubV R ^ k *
        Ring.inverse (1 - qSubV R ^ k) :=
  rfl

/-- Lambert series $\sum_{k \ge 1} \frac{k \, \delta(v)^k q(v)^{2k}}{v (1 - q(v)^k)} =
\sum_{k \ge 1} \frac{k \, v^{2k - 1} q(v)^k}{1 - q(v)^k}$ in $R\llbracket v \rrbracket$. -/
noncomputable def derivAtOneTLambertV (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (derivAtOneTTermV R k)

/-- Definitional unfolding of `derivAtOneTLambertV`. -/
theorem derivAtOneTLambertV_def (R : Type*) [CommRing R] :
    derivAtOneTLambertV R =
      PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff n (derivAtOneTTermV R k) :=
  rfl

private lemma X_pow_two_mul_dvd_derivAtOneTTermV (R : Type*) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    (PowerSeries.X : R⟦X⟧) ^ (2 * k) ∣ derivAtOneTTermV R k := by
  have hq : (PowerSeries.X : R⟦X⟧) ^ k ∣ qSubV R ^ k :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_qSubV R)) k
  have h1 : (PowerSeries.X : R⟦X⟧) ^ (2 * k) = PowerSeries.X ^ (2 * k - 1) * PowerSeries.X := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hfac : derivAtOneTTermV R k =
      PowerSeries.X ^ (2 * k - 1) * qSubV R ^ k *
        ((k : R⟦X⟧) * Ring.inverse (1 - qSubV R ^ k)) := by
    rw [derivAtOneTTermV_def]
    ring
  have hX : (PowerSeries.X : R⟦X⟧) ∣ qSubV R ^ k :=
    dvd_trans (by simpa using pow_dvd_pow (PowerSeries.X : R⟦X⟧) hk) hq
  rw [hfac, h1]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hX) _

/-- Infinite series convergence for `derivAtOneTLambertV R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_derivAtOneTLambertV (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ derivAtOneTTermV R (k + 1)) (derivAtOneTLambertV R) := by
  refine hasSum_Ico_of_coeff_eq_zero'' (derivAtOneTTermV R) fun k n hn ↦ ?_
  exact (PowerSeries.X_pow_dvd_iff.mp
    (X_pow_two_mul_dvd_derivAtOneTTermV R (Nat.succ_pos k))) n (by omega)

/-- **Derivative with respect to $t$ at $t = 1$ ($v$-series form)**:
$$\left.\frac{\partial}{\partial t} G\bigl(z(v), t\bigr)\right|_{t=1}
= z(v) + \frac{(1 - v^2)^2}{(v + 2)(2v + 1)}
  \sum_{k \ge 1} \frac{k \, v^{2k - 1} q(v)^k}{1 - q(v)^k}$$
in $R\llbracket v \rrbracket$. -/
theorem derivAtOneT_deepest_vSeries (R : Type*) [CommRing R] [Invertible (2 : R)] :
    evalTRingHom 1 (partialDerivT R ((bivariateDeepestSeries R).subst (zSubV R[X]))) =
      zSubV R + (1 - PowerSeries.X ^ 2) ^ 2 *
        Ring.inverse ((PowerSeries.X + 2) * (2 * PowerSeries.X + 1)) *
        derivAtOneTLambertV R := by
  have hzRX : PowerSeries.constantCoeff (zSubV R[X]) = 0 := constantCoeff_zSubV R[X]
  have hs : PowerSeries.HasSubst (zSubV R[X]) := .of_constantCoeff_zero' hzRX
  have hlam : (bivariateDeepestSeries R).subst (zSubV R[X]) -
      PowerSeries.C Polynomial.X * zSubV R[X] =
      zDivV R[X] * (1 - PowerSeries.X ^ 2) * lambertSeriesV R := by
    have h0 := lambert_double_sum_vSeries R
    rw [PowerSeries.subst_sub hs, PowerSeries.subst_mul hs, PowerSeries.subst_C,
      PowerSeries.subst_X hs] at h0
    exact h0
  have hsplit : (bivariateDeepestSeries R).subst (zSubV R[X]) =
      PowerSeries.C Polynomial.X * zSubV R[X] +
        liftSeriesRingHom R (zDivV R * (1 - PowerSeries.X ^ 2)) * lambertSeriesV R := by
    have hlift : liftSeriesRingHom R (zDivV R * (1 - PowerSeries.X ^ 2)) =
        zDivV R[X] * (1 - PowerSeries.X ^ 2) := by
      rw [map_mul, liftSeriesRingHom_zDivV, map_sub, map_one, map_pow, liftSeriesRingHom_X]
    rw [hlift]
    linear_combination hlam
  rw [hsplit, map_add, partialDerivT_mul, partialDerivT_C, Polynomial.derivative_X, map_one,
    one_mul, ← liftSeriesRingHom_zSubV, partialDerivT_liftSeriesRingHom, mul_zero, add_zero,
    partialDerivT_mul, partialDerivT_liftSeriesRingHom, zero_mul, zero_add, map_add,
    evalTRingHom_liftSeriesRingHom, map_mul, evalTRingHom_liftSeriesRingHom]
  congr 1
  ext n
  have hdvd_L : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      evalTRingHom 1 (partialDerivT R (lambertSeriesV R)) -
        ∑ k ∈ Finset.Ico 1 (n + 1), evalTRingHom 1 (partialDerivT R (lambertTermV R k)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    have hd : (∑ k ∈ Finset.Ico 1 (j + 1), PowerSeries.coeff j (lambertTermV R k)).derivative =
        ∑ k ∈ Finset.Ico 1 (j + 1), (PowerSeries.coeff j (lambertTermV R k)).derivative :=
      Polynomial.derivative_sum
    have hsum_j : PowerSeries.coeff j (evalTRingHom 1 (partialDerivT R (lambertSeriesV R))) =
        ∑ k ∈ Finset.Ico 1 (j + 1),
          PowerSeries.coeff j (evalTRingHom 1 (partialDerivT R (lambertTermV R k))) := by
      simp_rw [evalTRingHom_def, PowerSeries.coeff_map, coeff_partialDerivT]
      rw [lambertSeriesV_def, PowerSeries.coeff_mk, hd, map_sum]
    have hsplit_ico : Finset.Ico 1 (n + 1) =
        Finset.Ico 1 (j + 1) ∪ Finset.Ico (j + 1) (n + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico 1 (j + 1)) (Finset.Ico (j + 1) (n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico] at hk1 hk2
      omega
    have hzero_hi : ∀ k ∈ Finset.Ico (j + 1) (n + 1),
        PowerSeries.coeff j (evalTRingHom 1 (partialDerivT R (lambertTermV R k))) = 0 := by
      intro k hk
      have hkj : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hX_dk : (PowerSeries.X : R[X]⟦X⟧) ^ k ∣ deltaSubV R[X] ^ k :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_deltaSubV R[X])) k
      have hX_qk : (PowerSeries.X : R[X]⟦X⟧) ^ k ∣ qSubV R[X] ^ k :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_qSubV R[X])) k
      have hX : (PowerSeries.X : R[X]⟦X⟧) ^ (2 * k) ∣ lambertTermV R k := by
        rw [lambertTermV_def, two_mul, pow_add]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul hX_dk hX_qk) _) _
      have hdiv : (PowerSeries.X : R⟦X⟧) ^ (2 * k) ∣
          evalTRingHom 1 (partialDerivT R (lambertTermV R k)) := by
        have hlift : liftSeriesRingHom R (PowerSeries.X ^ (2 * k)) =
            (PowerSeries.X : R[X]⟦X⟧) ^ (2 * k) := by
          rw [map_pow, liftSeriesRingHom_X]
        obtain ⟨q, hq⟩ := hX
        refine ⟨evalTRingHom 1 (partialDerivT R q), ?_⟩
        rw [hq, partialDerivT_mul, ← hlift, partialDerivT_liftSeriesRingHom, zero_mul,
          zero_add, map_mul, evalTRingHom_liftSeriesRingHom]
      exact (PowerSeries.X_pow_dvd_iff.mp hdiv) j (by omega)
    rw [map_sub, hsum_j, map_sum, hsplit_ico, Finset.sum_union hdisj,
      Finset.sum_eq_zero hzero_hi, add_zero, sub_self]
  have hL_cong : PowerSeries.coeff n (zDivV R * (1 - PowerSeries.X ^ 2) *
        evalTRingHom 1 (partialDerivT R (lambertSeriesV R))) =
      PowerSeries.coeff n (zDivV R * (1 - PowerSeries.X ^ 2) *
        ∑ k ∈ Finset.Ico 1 (n + 1), evalTRingHom 1 (partialDerivT R (lambertTermV R k))) := by
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdvd_L _)) n (Nat.lt_succ_self n)
  rw [hL_cong, Finset.mul_sum, map_sum]
  have hu2 : IsUnit (PowerSeries.X + 2 : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_X, zero_add,
      map_ofNat]
    exact isUnit_of_invertible (2 : R)
  have hu21 : IsUnit (2 * PowerSeries.X + 1 : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one'' (by simp)
  have hterm : ∀ k ∈ Finset.Ico 1 (n + 1),
      PowerSeries.coeff n (zDivV R * (1 - PowerSeries.X ^ 2) *
        evalTRingHom 1 (partialDerivT R (lambertTermV R k))) =
      PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) ^ 2 *
        Ring.inverse ((PowerSeries.X + 2) * (2 * PowerSeries.X + 1)) *
        derivAtOneTTermV R k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
    congr 1
    have hL_eq : lambertTermV R (m + 1) =
        liftSeriesRingHom R
          (deltaSubV R ^ (m + 1) * qSubV R ^ (m + 1) * Ring.inverse (1 - qSubV R ^ (m + 1))) *
          (1 - rSeries R ^ (m + 1)) := by
      rw [lambertTermV_def, map_mul, map_mul, map_pow, map_pow, liftSeriesRingHom_deltaSubV,
        liftSeriesRingHom_qSubV]
      have huq : IsUnit (1 - qSubV R ^ (m + 1)) :=
        isUnit_powerSeries_of_constantCoeff_eq_one'' (by simp [constantCoeff_qSubV])
      rw [ringHom_map_inverse'' _ huq, map_sub, map_one, map_pow, liftSeriesRingHom_qSubV]
      ring
    rw [hL_eq, partialDerivT_mul, partialDerivT_liftSeriesRingHom, zero_mul, zero_add, map_mul,
      evalTRingHom_liftSeriesRingHom,
      evalTRingHom_one_partialDerivT_one_sub_rSeries_pow R (Nat.succ_pos m)]
    have hdq : deltaSubV R ^ (m + 1) * qSubV R ^ (m + 1) = PowerSeries.X ^ (2 * (m + 1)) := by
      rw [← mul_pow, deltaSubV_mul_qSubV, ← pow_mul, mul_comm 2 (m + 1)]
    have hinv_k : Ring.inverse ((2 * PowerSeries.X + 1 : R⟦X⟧) ^ (m + 2)) =
        Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1) *
          Ring.inverse ((2 * PowerSeries.X + 1 : R⟦X⟧)) := by
      refine inverse_eq_of_mul_eq_one'' ?_
      have h12 : (2 * PowerSeries.X + 1 : R⟦X⟧) ^ (m + 2) =
          (1 + 2 * PowerSeries.X) ^ (m + 1) * (2 * PowerSeries.X + 1) := by ring
      have hinv1 : ((1 : R⟦X⟧) + 2 * PowerSeries.X) *
          Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) = 1 :=
        Ring.mul_inverse_cancel _ (by rwa [add_comm] at hu21)
      have hinv2 : (2 * PowerSeries.X + 1 : R⟦X⟧) *
          Ring.inverse (2 * PowerSeries.X + 1 : R⟦X⟧) = 1 :=
        Ring.mul_inverse_cancel _ hu21
      rw [h12, mul_mul_mul_comm, ← mul_pow, hinv1, hinv2, one_pow, mul_one]
    have hinv_p : Ring.inverse ((PowerSeries.X + 2 : R⟦X⟧) * (2 * PowerSeries.X + 1)) =
        Ring.inverse (PowerSeries.X + 2 : R⟦X⟧) * Ring.inverse (2 * PowerSeries.X + 1 : R⟦X⟧) :=
      (inverse_mul_inverse_of_isUnit'' hu2 hu21).symm
    have hq_step : (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1)) * (PowerSeries.X + 2) ^ m *
        PowerSeries.X ^ m * Ring.inverse (1 + 2 * PowerSeries.X) ^ (m + 1) =
        PowerSeries.X ^ (2 * m + 1) * qSubV R ^ (m + 1) * Ring.inverse (PowerSeries.X + 2) := by
      rw [qSubV_def]
      have hexp : (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1)) * PowerSeries.X ^ m =
          PowerSeries.X ^ (2 * m + 1) * PowerSeries.X ^ (m + 1) := by
        rw [← pow_add, ← pow_add, show 2 * (m + 1) + m = 2 * m + 1 + (m + 1) by omega]
      calc
        (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1)) * (PowerSeries.X + 2) ^ m *
            PowerSeries.X ^ m * Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1)
            = (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1)) * (PowerSeries.X + 2) ^ m *
                PowerSeries.X ^ m *
                ((PowerSeries.X + 2 : R⟦X⟧) * Ring.inverse (PowerSeries.X + 2 : R⟦X⟧)) *
                Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1) := by
              rw [Ring.mul_inverse_cancel _ hu2, mul_one]
        _ = ((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1)) * PowerSeries.X ^ m) *
              (PowerSeries.X + 2) ^ (m + 1) *
              Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1) *
              Ring.inverse (PowerSeries.X + 2) := by ring
        _ = ((PowerSeries.X : R⟦X⟧) ^ (2 * m + 1) * PowerSeries.X ^ (m + 1)) *
              (2 + PowerSeries.X) ^ (m + 1) *
              Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1) *
              Ring.inverse (PowerSeries.X + 2) := by
              rw [hexp, add_comm (2 : R⟦X⟧) PowerSeries.X]
        _ = (PowerSeries.X : R⟦X⟧) ^ (2 * m + 1) *
              ((PowerSeries.X : R⟦X⟧) * (2 + PowerSeries.X) *
                Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X)) ^ (m + 1) *
              Ring.inverse (PowerSeries.X + 2) := by
              rw [mul_pow, mul_pow]; ring
    rw [hdq, hinv_k, hinv_p, derivAtOneTTermV_def]
    simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    calc
      zDivV R * (1 - PowerSeries.X ^ 2) *
          (PowerSeries.X ^ (2 * (m + 1)) * Ring.inverse (1 - qSubV R ^ (m + 1)) *
            ((↑(m + 1) : R⟦X⟧) * (1 - PowerSeries.X ^ 2) *
              (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
              (PowerSeries.X + 2) ^ m * PowerSeries.X ^ m *
              (Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1) *
                Ring.inverse (2 * PowerSeries.X + 1))))
          = (zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
              (1 - PowerSeries.X ^ 2) ^ 2 * (↑(m + 1) : R⟦X⟧) *
              ((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1)) * (PowerSeries.X + 2) ^ m *
                PowerSeries.X ^ m * Ring.inverse ((1 : R⟦X⟧) + 2 * PowerSeries.X) ^ (m + 1)) *
              Ring.inverse (1 - qSubV R ^ (m + 1)) * Ring.inverse (2 * PowerSeries.X + 1) := by
            ring
      _ = (1 - PowerSeries.X ^ 2) ^ 2 * (↑(m + 1) : R⟦X⟧) *
            (PowerSeries.X ^ (2 * m + 1) * qSubV R ^ (m + 1) * Ring.inverse (PowerSeries.X + 2)) *
            Ring.inverse (1 - qSubV R ^ (m + 1)) * Ring.inverse (2 * PowerSeries.X + 1) := by
          rw [zDivV_mul_denom, one_mul, hq_step]
      _ = (1 - PowerSeries.X ^ 2) ^ 2 *
            (Ring.inverse (PowerSeries.X + 2) * Ring.inverse (2 * PowerSeries.X + 1)) *
            ((↑(m + 1) : R⟦X⟧) * PowerSeries.X ^ (2 * m + 1) * qSubV R ^ (m + 1) *
              Ring.inverse (1 - qSubV R ^ (m + 1))) := by ring
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum]
  have hdvd_DL : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      derivAtOneTLambertV R - ∑ k ∈ Finset.Ico 1 (n + 1), derivAtOneTTermV R k := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, derivAtOneTLambertV_def, PowerSeries.coeff_mk, map_sum,
      ← Finset.sum_sdiff (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (by omega : j ≤ n)))]
    have hzero : ∑ k ∈ Finset.Ico 1 (n + 1) \ Finset.Ico 1 (j + 1),
        PowerSeries.coeff j (derivAtOneTTermV R k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico, not_and, not_lt] at hk
      have hk1 : 1 ≤ k := hk.1.1
      have hj1 : j + 1 ≤ k := hk.2 hk1
      exact (PowerSeries.X_pow_dvd_iff.mp
        (X_pow_two_mul_dvd_derivAtOneTTermV R hk1)) j (by omega)
    rw [hzero, zero_add, sub_self]
  have hdvd_prod : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (1 - PowerSeries.X ^ 2) ^ 2 * Ring.inverse ((PowerSeries.X + 2) * (2 * PowerSeries.X + 1)) *
        derivAtOneTLambertV R -
      (1 - PowerSeries.X ^ 2) ^ 2 * Ring.inverse ((PowerSeries.X + 2) * (2 * PowerSeries.X + 1)) *
        ∑ k ∈ Finset.Ico 1 (n + 1), derivAtOneTTermV R k := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hdvd_DL _
  have hc := (PowerSeries.X_pow_dvd_iff.mp hdvd_prod) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hc
  exact hc.symm

/-- **Derivative with respect to $t$ at $t = 1$ ($z$-series form)**:
substituting $v = v(z)$ (`vSeriesOfX R`) into `derivAtOneT_deepest_vSeries` expresses
$\left.\frac{\partial}{\partial t} G(z, t)\right|_{t=1}$ directly in $R\llbracket z \rrbracket$. -/
theorem derivAtOneT_deepest_zSeries (R : Type*) [CommRing R] [Invertible (2 : R)] :
    evalTRingHom 1 (partialDerivT R (bivariateDeepestSeries R)) =
      PowerSeries.X +
        PowerSeries.subst (vSeriesOfX R)
          ((1 - PowerSeries.X ^ 2) ^ 2 *
            Ring.inverse ((PowerSeries.X + 2) * (2 * PowerSeries.X + 1)) *
            derivAtOneTLambertV R) := by
  have hz0 : PowerSeries.constantCoeff (zSubV R) = 0 := constantCoeff_zSubV R
  have hv0 : PowerSeries.constantCoeff (vSeriesOfX R) = 0 := constantCoeff_vSeriesOfX R
  have h1 := congrArg (PowerSeries.subst (vSeriesOfX R)) (derivAtOneT_deepest_vSeries R)
  have hcomm_deriv :
      partialDerivT R ((bivariateDeepestSeries R).subst (zSubV R[X])) =
        (partialDerivT R (bivariateDeepestSeries R)).subst (zSubV R[X]) := by
    rw [← liftSeriesRingHom_zSubV]
    exact partialDerivT_subst_lift R (bivariateDeepestSeries R) hz0
  have hcomm_eval :
      evalTRingHom 1 ((partialDerivT R (bivariateDeepestSeries R)).subst (zSubV R[X])) =
        (evalTRingHom 1 (partialDerivT R (bivariateDeepestSeries R))).subst (zSubV R) := by
    rw [evalTRingHom_def, ringHom_powerSeries_map_subst'' _ _ (constantCoeff_zSubV R[X]),
      ← evalTRingHom_def, evalTRingHom_zSubV]
  rw [hcomm_deriv, hcomm_eval, PowerSeries.subst_add (.of_constantCoeff_zero' hv0),
    zSubV_subst_vSeriesOfX, subst_vSeriesOfX_zSubV] at h1
  exact h1

end DerivAtOneT

end Papers.arxiv_2202_05455
