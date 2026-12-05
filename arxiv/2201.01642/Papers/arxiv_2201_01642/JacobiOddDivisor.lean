module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Jacobi's Four-Triangular-Numbers Identity and the Odd-Divisor Lambert Series

This module establishes Jacobi's four-triangular-numbers identity
$$\psi(X)^4 = \sum_{m = 0}^{\infty} (2 m + 1) \frac{X^m}{1 - X^{2 m + 1}}
  = \sum_{n = 0}^{\infty} \sigma_1(2 n + 1) X^n$$
as an identity of formal power series in `R⟦X⟧` over an arbitrary commutative ring `R`, together
with the resulting Euler-product factorization used in Wang's generating function
$\sum_{n = 0}^{\infty} \overline{\mathrm{spt}}_\omega(2 n + 1) q^n = E(q^2)^9 / E(q)^6$.

The proof proceeds within formal power series over $\mathbb{Z}$ via bilateral Appell–Lerch sums
attached to the alternating quadratic series $\sum_{k \in \mathbb{Z}} (-1)^k X^{k(k - 1)}$ and
Jacobi's cube identity $(X^2; X^2)_\infty^3 = \sum_{m = 0}^{\infty} (-1)^m (2 m + 1) X^{m(m + 1)}$,
and transfers to any commutative ring `R` along `Int.castRingHom R`.

## Main declarations

* `oddDivisorSeries`: formal power series $\sum_{n = 0}^{\infty} \sigma_1(2 n + 1) X^n$ over any
  semiring `R`.
* `coeff_oddDivisorSeries`, `coeff_oddDivisorSeries_eq_sigma`, `constantCoeff_oddDivisorSeries`,
  `map_oddDivisorSeries`, `oddDivisorSeries_eq_dissect_lambertSeries`: coefficient,
  ring-homomorphism, and $2$-dissection characterizations of `oddDivisorSeries`.
* `hasSum_lambertTerm_oddDivisorSeries`, `hasSum_oddDivisorSeries`, `oddDivisorSeries_eq_tsum`:
  formal Lambert series convergence
  $\sum_{m = 0}^{\infty} (2 m + 1) X^m (1 - X^{2 m + 1})^{-1} = \mathrm{oddDivisorSeries}(R)$ in
  `PowerSeries.WithPiTopology` (with `oddDivisorSeries` in `Papers.arxiv_2201_01642`).
* `rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries`,
  `expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four_pentagonalSeries`: Euler-product
  identities $\varphi(-X) E(X^2) = E(X)^2$ and $\varphi(-X^2) E(X^4) = E(X^2)^2$.
* `ramanujanPsi_pow_four_eq_oddDivisorSeries`: Jacobi's identity
  `ramanujanPsi R ^ 4 = oddDivisorSeries R` over any commutative ring `R`.
* `oddDivisorSeries_eq_expand_two_pow_eight_mul_inverse_pow_four`,
  `oddDivisorSeries_mul_expand_two_div_pentagonal_sq`,
  `dissect_two_one_expand_four_mul_inverse_expand_two_sq_mul`: Euler-product and odd $2$-dissection
  identities yielding $E(X^2)^9 / E(X)^6$.

## Source correspondence

Supports the generating-function prerequisite
$\sum_{n = 0}^{\infty} \overline{\mathrm{spt}}_\omega(2 n + 1) q^n = E(q^2)^9 / E(q)^6$ cited in
Section 1 (lines 126–130) of Dazhao Tang, *A conjecture of Baruah and Begum on the smallest parts
function of restricted overpartitions*, `arXiv:2201.01642v1`.

## Formalization Notes

In `main.tex` (line 129, `arXiv:2201.01642v1`), Wang's generating
function omits the odd-index progression $2n+1$ and prints $\overline{\mathrm{spt}}_\omega(n)$ on
the left-hand side; see `Errata` (`wang_printed_generating_function_counterexample`),
`ModularRelations` (`dissect_two_one_sptOmegaSeries`), and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Odd-Divisor Generating Series and Formal Lambert Expansion -/

section OddDivisorDef
variable (R : Type*) [Semiring R]

/-- The formal power series $\sum_{n = 0}^{\infty} \sigma_1(2 n + 1) X^n$ over a semiring `R`,
whose $n$-th coefficient is the sum of positive divisors of $2 n + 1$. -/
noncomputable def oddDivisorSeries : R⟦X⟧ := mk fun n ↦ ∑ d ∈ (2 * n + 1).divisors, (d : R)

/-- Definitional unfolding of `oddDivisorSeries`. -/
lemma oddDivisorSeries_def :
    oddDivisorSeries R = mk fun n ↦ ∑ d ∈ (2 * n + 1).divisors, (d : R) := rfl

end OddDivisorDef

section OddDivisorSemiring
variable {R S : Type*} [Semiring R] [Semiring S]

@[simp, grind =]
theorem coeff_oddDivisorSeries (n : ℕ) :
    coeff n (oddDivisorSeries R) = ∑ d ∈ (2 * n + 1).divisors, (d : R) := coeff_mk n _

/-- Expression of the $n$-th coefficient of `oddDivisorSeries R` via
`ArithmeticFunction.sigma 1 (2 * n + 1)`. -/
theorem coeff_oddDivisorSeries_eq_sigma (n : ℕ) :
    coeff n (oddDivisorSeries R) = (ArithmeticFunction.sigma 1 (2 * n + 1) : R) := by
  rw [coeff_oddDivisorSeries, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]

@[simp, grind =]
theorem constantCoeff_oddDivisorSeries : constantCoeff (oddDivisorSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_oddDivisorSeries]; simp

/-- Mapping coefficients along a semiring homomorphism preserves `oddDivisorSeries`. -/
theorem map_oddDivisorSeries (φ : R →+* S) :
    map φ (oddDivisorSeries R) = oddDivisorSeries S := by ext n; simp [coeff_oddDivisorSeries]

/-- Identification of `oddDivisorSeries R` as the odd $2$-dissection of the classical
divisor-sum Lambert series $\sum_{m = 1}^{\infty} m X^m / (1 - X^m)$. -/
theorem oddDivisorSeries_eq_dissect_lambertSeries :
    oddDivisorSeries R = dissect 2 1 (lambertSeries fun m : ℕ ↦ (m : R)) := by
  ext n; rw [coeff_oddDivisorSeries, coeff_dissect, coeff_lambertSeries]

/-- In `PowerSeries.WithPiTopology`, the shifted formal Lambert terms
`lambertTerm (2 * m + 1 : R) m (2 * m + 1)` sum to `oddDivisorSeries R`. -/
theorem hasSum_lambertTerm_oddDivisorSeries [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ lambertTerm (2 * m + 1 : R) m (2 * m + 1)) (oddDivisorSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hvanish : ∀ m ∉ Finset.range (n + 1),
      coeff n (lambertTerm (2 * m + 1 : R) m (2 * m + 1)) = 0 := fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm; rw [coeff_lambertTerm]; split_ifs with h <;> [omega; rfl]
  suffices hfin : ∑ m ∈ Finset.range (n + 1),
      coeff n (lambertTerm (2 * m + 1 : R) m (2 * m + 1)) = coeff n (oddDivisorSeries R) by
    exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish
  rw [coeff_oddDivisorSeries]
  have hfilter : ∑ m ∈ Finset.range (n + 1),
        coeff n (lambertTerm (2 * m + 1 : R) m (2 * m + 1)) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ (2 * m + 1) ∣ (n - m)), (2 * m + 1 : R) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [coeff_lambertTerm]; simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)]
  rw [hfilter]
  have odd_of_dvd : ∀ {d : ℕ}, d ∣ 2 * n + 1 → d % 2 = 1 := fun {d} ⟨q, hq⟩ ↦ by
    by_contra hmod; have hd0 : d % 2 = 0 := by omega
    have hprod : (d * q) % 2 = 0 := by rw [Nat.mul_mod, hd0, zero_mul, Nat.zero_mod]
    omega
  refine Finset.sum_nbij' (fun m ↦ 2 * m + 1) (fun d ↦ d / 2) ?_ ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm; obtain ⟨hmn, r, hr⟩ := hm
    refine Nat.mem_divisors.mpr ⟨⟨2 * r + 1, ?_⟩, by omega⟩
    rw [(Nat.sub_add_cancel (Nat.lt_succ_iff.mp hmn)).symm, hr]; ring
  · intro d hd; obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_odd := odd_of_dvd hdvd; obtain ⟨q, hq⟩ := hdvd
    have hq_odd : q % 2 = 1 := odd_of_dvd ⟨d, by rw [hq, mul_comm]⟩
    have hmul : 2 * n + 1 = 2 * (d / 2 + (2 * (d / 2) + 1) * (q / 2)) + 1 := by
      calc 2 * n + 1 = d * q := hq
        _ = (2 * (d / 2) + 1) * (2 * (q / 2) + 1) := by
            rw [show 2 * (d / 2) + 1 = d by omega, show 2 * (q / 2) + 1 = q by omega]
        _ = 2 * (d / 2 + (2 * (d / 2) + 1) * (q / 2)) + 1 := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨q / 2, by omega⟩⟩
  · intro _ _; omega
  · intro d hd; have := odd_of_dvd (Nat.mem_divisors.mp hd).1; omega
  · intro _ _; push_cast; rfl

/-- Formal Lambert series expansion
$\sum_{m = 0}^{\infty} (2 m + 1) X^m (1 - X^{2 m + 1})^{-1} = \mathrm{oddDivisorSeries}(R)$ in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_oddDivisorSeries [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ (2 * m + 1 : R) • ((X : R⟦X⟧) ^ m * invOneSubXPow R (2 * m + 1)))
      (oddDivisorSeries R) := by
  refine (hasSum_lambertTerm_oddDivisorSeries (R := R)).congr_fun fun m ↦ ?_
  rw [lambertTerm_def, smul_eq_C_mul, mul_assoc]

/-- Topological sum representation of `oddDivisorSeries R` over a Hausdorff topological
semiring `R`. -/
theorem oddDivisorSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    oddDivisorSeries R =
      ∑' m : ℕ, (2 * m + 1 : R) • ((X : R⟦X⟧) ^ m * invOneSubXPow R (2 * m + 1)) :=
  (hasSum_oddDivisorSeries (R := R)).tsum_eq.symm

/-- Concrete low-degree coefficient check on `oddDivisorSeries R`:
$\sigma_1(1) = 1$, $\sigma_1(3) = 4$, $\sigma_1(5) = 6$, $\sigma_1(7) = 8$, and
$\sigma_1(9) = 13$. -/
theorem oddDivisorSeries_low_coeffs :
    coeff 0 (oddDivisorSeries R) = 1 ∧ coeff 1 (oddDivisorSeries R) = 4 ∧
      coeff 2 (oddDivisorSeries R) = 6 ∧ coeff 3 (oddDivisorSeries R) = 8 ∧
      coeff 4 (oddDivisorSeries R) = 13 := by
  have hc : ∀ (n v : ℕ), ∑ d ∈ (2 * n + 1).divisors, d = v →
      coeff n (oddDivisorSeries R) = (v : R) := fun n v hv ↦ by
    rw [coeff_oddDivisorSeries, ← Nat.cast_sum, hv]
  exact ⟨by simp, by exact_mod_cast hc 1 4 (by decide), by exact_mod_cast hc 2 6 (by decide),
    by exact_mod_cast hc 3 8 (by decide), by exact_mod_cast hc 4 13 (by decide)⟩

end OddDivisorSemiring

/-! ### Part 2: Theta–Euler Product Bridges -/

section ThetaEulerBridges
variable {R : Type*} [CommRing R]

/-- `oddDivisorSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_oddDivisorSeries : IsUnit (oddDivisorSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_oddDivisorSeries]; exact isUnit_one

private lemma expand_expand_eq {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : R⟦X⟧) :
    expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

/-- Gauss's theta–Euler identity $\varphi(-X) (X^2; X^2)_\infty = (X; X)_\infty^2$ in `R⟦X⟧`. -/
theorem rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries :
    rescale (-1 : R) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod]
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by ring
    _ = pentagonalSeries R ^ 2 := by rw [tprod_one_sub_odd_mul_expand_two]

/-- Dilated theta–Euler identity $\varphi(-X^2) (X^4; X^4)_\infty = (X^2; X^2)_\infty^2$ in
`R⟦X⟧`. -/
theorem expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four_pentagonalSeries :
    expand 2 (NeZero.ne 2) (rescale (-1 : R) (ramanujanPhi R)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
  have h := congrArg (expand 2 (NeZero.ne 2))
    (rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries (R := R))
  rwa [map_mul, map_pow, expand_expand_eq] at h

end ThetaEulerBridges

/-! ### Part 3: Bilateral Appell–Lerch Proof of Jacobi's Four-Triangular-Numbers Identity -/

section JacobiProofInt

private lemma coeff_eq_of_X_pow_dvd_sub {f g : ℤ⟦X⟧} {d : ℕ}
    (h : (X : ℤ⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 : coeff d (f - g) = 0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma dvd_zsmul_int {g f : ℤ⟦X⟧} (c : ℤ) (h : g ∣ f) : g ∣ c • f := by
  rw [zsmul_eq_mul]; exact dvd_mul_of_dvd_right h _

private lemma X_pow_dvd_mul_sub_mul {a₁ a₂ b₁ b₂ : ℤ⟦X⟧} {d : ℕ}
    (ha : (X : ℤ⟦X⟧) ^ (d + 1) ∣ a₁ - a₂) (hb : (X : ℤ⟦X⟧) ^ (d + 1) ∣ b₁ - b₂) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ a₁ * b₁ - a₂ * b₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private lemma X_pow_dvd_of_hasSum {ι : Type*} {f : ι → ℤ⟦X⟧} {s : ℤ⟦X⟧} {F : Finset ι} {d : ℕ}
    (hf : let : TopologicalSpace ℤ := ⊥; HasSum f s)
    (hdvd : ∀ i ∉ F, (X : ℤ⟦X⟧) ^ (d + 1) ∣ f i) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ s - ∑ i ∈ F, f i := by
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [WithPiTopology.hasSum_iff_hasSum_coeff] at hf
  rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, map_sum, sub_eq_zero]
  exact (hf m).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦ X_pow_dvd_iff.mp (hdvd i hi) m hm)

private lemma X_pow_dvd_invOneSubXPow_sub_one {r d : ℕ} (hr0 : r ≠ 0) (hr : d + 1 ≤ r) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ invOneSubXPow ℤ r - 1 := by
  have h1 := one_sub_X_pow_mul_invOneSubXPow (R := ℤ) hr0
  have heq : invOneSubXPow ℤ r - 1 = (X : ℤ⟦X⟧) ^ r * invOneSubXPow ℤ r := by
    calc invOneSubXPow ℤ r - 1
        = invOneSubXPow ℤ r - (1 - (X : ℤ⟦X⟧) ^ r) * invOneSubXPow ℤ r := by rw [h1]
      _ = (X : ℤ⟦X⟧) ^ r * invOneSubXPow ℤ r := by ring
  rw [heq]; exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hr) _

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma coe_negOnePow_add_one (k : ℤ) : ((k + 1).negOnePow : ℤ) = -(k.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
    mul_neg_one]

private lemma coe_negOnePow_natCast (m : ℕ) : ((m : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, coe_negOnePow_add_one, ih, pow_succ, mul_neg_one]

private lemma sum_Icc_one_sub_eq_sum_range {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (1 - (K : ℤ)) K, f k =
      ∑ m ∈ Finset.range K, (f (m + 1) + f (-(m : ℤ))) := by
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) K) (Finset.Icc (1 - (K : ℤ)) 0) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc (1 - (K : ℤ)) K =
      Finset.Icc (1 : ℤ) K ∪ Finset.Icc (1 - (K : ℤ)) 0 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_nbij' (fun x ↦ (x - 1).toNat) (fun m : ℕ ↦ (m : ℤ) + 1)
      (fun _ hx ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ hx ↦ by rw [Finset.mem_Icc] at hx; omega) (fun _ _ ↦ by omega)
      (fun _ hx ↦ by rw [Finset.mem_Icc] at hx; congr 1; omega)
  · exact Finset.sum_nbij' (fun x ↦ (-x).toNat) (fun m : ℕ ↦ -(m : ℤ))
      (fun _ hx ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ hx ↦ by rw [Finset.mem_Icc] at hx; omega) (fun _ _ ↦ by omega)
      (fun _ hx ↦ by rw [Finset.mem_Icc] at hx; congr 1; omega)

private lemma sum_Icc_split_at {M : Type*} [AddCommMonoid M] {a b k : ℤ}
    (hak : a ≤ k - 1) (hkb : k ≤ b) (f : ℤ → M) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∑ m ∈ Finset.range ((b - k).toNat + 1), f (k + m)) +
        ∑ m ∈ Finset.range ((k - 1 - a).toNat + 1), f (k - 1 - m) := by
  have hdisj : Disjoint (Finset.Icc k b) (Finset.Icc a (k - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc a b = Finset.Icc k b ∪ Finset.Icc a (k - 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]; congr 1
  · exact Finset.sum_nbij' (fun n ↦ (n - k).toNat) (fun m : ℕ ↦ k + m)
      (fun _ hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ hn ↦ by rw [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ by omega)
      (fun _ hn ↦ by rw [Finset.mem_Icc] at hn; congr 1; omega)
  · exact Finset.sum_nbij' (fun n ↦ (k - 1 - n).toNat) (fun m : ℕ ↦ k - 1 - m)
      (fun _ hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ hn ↦ by rw [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ by omega)
      (fun _ hn ↦ by rw [Finset.mem_Icc] at hn; congr 1; omega)

private lemma sum_Icc_shift_add_one {M : Type*} [AddCommMonoid M] (a b : ℤ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc a b, f (k + 1) = ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j :=
  Finset.sum_nbij' (· + 1) (· - 1)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)

private noncomputable def bilateralSum (f : ℤ → ℤ⟦X⟧) : ℤ⟦X⟧ :=
  mk fun d ↦ coeff d (∑ k ∈ Finset.Icc (-(d : ℤ)) (d + 1), f k)

private lemma X_pow_dvd_bilateralSum_sub {f : ℤ → ℤ⟦X⟧}
    (hf : ∀ e : ℕ, ∀ k ∉ Finset.Icc (-(e : ℤ)) (e + 1), (X : ℤ⟦X⟧) ^ (e + 1) ∣ f k)
    {d : ℕ} {S : Finset ℤ} (hS : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ S) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ bilateralSum f - ∑ k ∈ S, f k := by
  rw [X_pow_dvd_iff]; intro e he
  rw [map_sub, sub_eq_zero, bilateralSum, coeff_mk, map_sum, map_sum]
  exact Finset.sum_subset ((Finset.Icc_subset_Icc (by omega) (by omega)).trans hS) fun k _ hk ↦
    X_pow_dvd_iff.mp (hf e k hk) e (Nat.lt_succ_self e)

/-! #### Quadratic monomials `jExp` and `jTerm` -/

private def jExp (k : ℤ) : ℕ := (k * (k - 1)).toNat

private lemma natCast_jExp (k : ℤ) : (jExp k : ℤ) = k * (k - 1) :=
  Int.toNat_of_nonneg (by rcases le_or_gt k 0 with hk | hk <;> nlinarith)

private lemma jExp_one_sub (k : ℤ) : jExp (1 - k) = jExp k := by simp only [jExp]; congr 1; ring

private lemma jExp_succ_natCast (m : ℕ) : jExp ((m : ℤ) + 1) = 2 * (m * (m + 1) / 2) := by
  refine Int.ofNat_inj.mp ?_; rw [natCast_jExp, two_mul_tri]; push_cast; ring

private lemma le_jExp_of_notMem_Icc {e : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(e : ℤ)) (e + 1)) : e + 1 ≤ jExp k := by
  rw [Finset.mem_Icc] at hk; refine Int.ofNat_le.mp ?_
  rw [natCast_jExp, Nat.cast_add, Nat.cast_one]
  have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg e
  rcases lt_or_ge k (-(e : ℤ)) with hlt | hge
  · have hk1 : k ≤ -((e : ℤ) + 1) := by omega
    nlinarith
  · have hk2 : (e : ℤ) + 2 ≤ k := by omega
    nlinarith

private noncomputable def jTerm (k : ℤ) : ℤ⟦X⟧ := (k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ jExp k

private lemma jTerm_one_sub (k : ℤ) : jTerm (1 - k) = -jTerm k := by
  have hsign : ((1 - k).negOnePow : ℤ) = -(k.negOnePow : ℤ) := by
    rw [show 1 - k = -k + 1 by ring, coe_negOnePow_add_one, Int.negOnePow_neg]
  simp only [jTerm, jExp_one_sub, hsign, neg_smul]

private lemma sum_Icc_jTerm (K : ℕ) : ∑ k ∈ Finset.Icc (1 - (K : ℤ)) K, jTerm k = 0 := by
  rw [sum_Icc_one_sub_eq_sum_range]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [show -(m : ℤ) = 1 - ((m : ℤ) + 1) by ring, jTerm_one_sub, add_neg_cancel]

private lemma neg_sum_Icc_zsmul_jTerm (K : ℕ) :
    -(∑ k ∈ Finset.Icc (1 - (K : ℤ)) K, k • jTerm k) =
      ∑ m ∈ Finset.range K,
        ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1) / 2)) := by
  rw [sum_Icc_one_sub_eq_sum_range, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg : jTerm (-(m : ℤ)) = -jTerm ((m : ℤ) + 1) := by
    rw [show -(m : ℤ) = 1 - ((m : ℤ) + 1) by ring, jTerm_one_sub]
  have hsign : (((m : ℤ) + 1).negOnePow : ℤ) = -((-1 : ℤ) ^ m) := by
    rw [coe_negOnePow_add_one, coe_negOnePow_natCast]
  rw [hneg, smul_neg, neg_smul, neg_neg, ← add_smul, jTerm, jExp_succ_natCast, smul_smul, hsign,
    ← neg_smul]
  congr 1; ring

private lemma X_pow_dvd_expand_two_pentagonal_cube_sub {d K : ℕ} (hK : d + 1 ≤ K) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 -
      ∑ m ∈ Finset.range K,
        ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1) / 2)) := by
  rw [← map_pow, pentagonalSeries_cube_eq_jacobiCubeSeries]
  refine X_pow_dvd_of_hasSum (hf := by
      let : TopologicalSpace ℤ := ⊥
      refine (hasSum_expand (hasSum_jacobiCubeSeries ℤ) 2 (NeZero.ne 2)).congr_fun fun m ↦ ?_
      rw [map_smul, map_pow, expand_X, ← pow_mul]) fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  exact dvd_zsmul_int _ (pow_dvd_pow (X : ℤ⟦X⟧) (by rw [two_mul_tri]; nlinarith))

private lemma X_pow_dvd_phiNeg_sub {d : ℕ} {S : Finset ℤ} (hS : Finset.Icc (-(d : ℤ)) d ⊆ S) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ rescale (-1 : ℤ) (ramanujanPhi ℤ) -
      ∑ k ∈ S, (k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2 := by
  refine X_pow_dvd_of_hasSum (hf := by
      let : TopologicalSpace ℤ := ⊥
      refine (hasSum_rescale_neg_one_ramanujanPhi (R := ℤ)).congr_fun fun k ↦ ?_
      rw [Units.smul_def]) fun k hk ↦ ?_
  have hk_not : k ∉ Finset.Icc (-(d : ℤ)) d := fun h ↦ hk (hS h)
  rw [Finset.mem_Icc] at hk_not; have habs : d + 1 ≤ k.natAbs := by omega
  exact dvd_zsmul_int _ (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))

/-! #### Appell–Lerch series `appellSeries` and its shift equation -/

private noncomputable def appellTerm (n k : ℤ) : ℤ⟦X⟧ :=
  if k ≤ n then jTerm k * invOneSubXPow ℤ (2 * (n - k) + 1).toNat
  else -jTerm k * (X : ℤ⟦X⟧) ^ (2 * (k - n) - 1).toNat * invOneSubXPow ℤ (2 * (k - n) - 1).toNat

private lemma X_pow_dvd_appellTerm_of_notMem (n : ℤ) (e : ℕ) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(e : ℤ)) (e + 1)) : (X : ℤ⟦X⟧) ^ (e + 1) ∣ appellTerm n k := by
  have hj : (X : ℤ⟦X⟧) ^ (e + 1) ∣ jTerm k :=
    dvd_zsmul_int _ (pow_dvd_pow (X : ℤ⟦X⟧) (le_jExp_of_notMem_Icc hk))
  simp only [appellTerm]; split_ifs
  · exact dvd_mul_of_dvd_left hj _
  · rw [neg_mul, neg_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hj _) _)

private noncomputable def appellSeries (n : ℤ) : ℤ⟦X⟧ := bilateralSum (appellTerm n)

private lemma X_pow_dvd_appellSeries_sub (n : ℤ) {d : ℕ} {S : Finset ℤ}
    (hS : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ S) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ appellSeries n - ∑ k ∈ S, appellTerm n k :=
  X_pow_dvd_bilateralSum_sub (X_pow_dvd_appellTerm_of_notMem n) hS

private lemma appellTerm_shift_nat (n : ℕ) (k : ℤ) :
    (X : ℤ⟦X⟧) ^ (2 * n + 1) * appellTerm (n : ℤ) k + appellTerm ((n : ℤ) + 1) (k + 1) =
      jTerm (k + 1) := by
  have hsign := coe_negOnePow_add_one k
  by_cases hkn : k ≤ (n : ℤ)
  · have hkn1 : k + 1 ≤ (n : ℤ) + 1 := by omega
    set m : ℕ := (2 * ((n : ℤ) - k) + 1).toNat
    have hm_eq : (2 * (((n : ℤ) + 1) - (k + 1)) + 1).toNat = m := by dsimp only [m]; congr 1; omega
    have hexp : 2 * n + 1 + jExp k = jExp (k + 1) + m := by
      refine Int.ofNat_inj.mp ?_
      have hm_int : (m : ℤ) = 2 * ((n : ℤ) - k) + 1 := Int.toNat_of_nonneg (by omega)
      push_cast [natCast_jExp]; rw [hm_int]; ring
    have hX : (X : ℤ⟦X⟧) ^ (2 * n + 1) * jTerm k = -jTerm (k + 1) * (X : ℤ⟦X⟧) ^ m := by
      simp only [jTerm, zsmul_eq_mul, hsign, Int.cast_neg]
      calc (X : ℤ⟦X⟧) ^ (2 * n + 1) * (((k.negOnePow : ℤ) : ℤ⟦X⟧) * X ^ jExp k)
          = ((k.negOnePow : ℤ) : ℤ⟦X⟧) * (X ^ (2 * n + 1) * X ^ jExp k) := by ring
        _ = ((k.negOnePow : ℤ) : ℤ⟦X⟧) * (X ^ jExp (k + 1) * X ^ m) := by
            rw [← pow_add, hexp, pow_add]
        _ = -(-((k.negOnePow : ℤ) : ℤ⟦X⟧) * X ^ jExp (k + 1)) * X ^ m := by ring
    simp only [appellTerm, hkn, hkn1, ↓reduceIte, hm_eq]
    calc (X : ℤ⟦X⟧) ^ (2 * n + 1) * (jTerm k * invOneSubXPow ℤ m) +
            jTerm (k + 1) * invOneSubXPow ℤ m
        = ((X : ℤ⟦X⟧) ^ (2 * n + 1) * jTerm k + jTerm (k + 1)) * invOneSubXPow ℤ m := by ring
      _ = jTerm (k + 1) * ((1 - (X : ℤ⟦X⟧) ^ m) * invOneSubXPow ℤ m) := by rw [hX]; ring
      _ = jTerm (k + 1) := by rw [one_sub_X_pow_mul_invOneSubXPow (by omega), mul_one]
  · have hkn1 : ¬ (k + 1 ≤ (n : ℤ) + 1) := by omega
    set m : ℕ := (2 * (k - (n : ℤ)) - 1).toNat
    have hm_eq : (2 * ((k + 1) - ((n : ℤ) + 1)) - 1).toNat = m := by dsimp only [m]; congr 1; omega
    have hexp : 2 * n + 1 + jExp k + m = jExp (k + 1) := by
      refine Int.ofNat_inj.mp ?_
      have hm_int : (m : ℤ) = 2 * (k - (n : ℤ)) - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [natCast_jExp]; rw [hm_int]; ring
    have hX : (X : ℤ⟦X⟧) ^ (2 * n + 1) * (-jTerm k * (X : ℤ⟦X⟧) ^ m) = jTerm (k + 1) := by
      simp only [jTerm, zsmul_eq_mul, hsign, Int.cast_neg]
      calc (X : ℤ⟦X⟧) ^ (2 * n + 1) * (-(((k.negOnePow : ℤ) : ℤ⟦X⟧) * X ^ jExp k) * X ^ m)
          = -((k.negOnePow : ℤ) : ℤ⟦X⟧) * (X ^ (2 * n + 1) * X ^ jExp k * X ^ m) := by ring
        _ = -((k.negOnePow : ℤ) : ℤ⟦X⟧) * X ^ jExp (k + 1) := by rw [← pow_add, ← pow_add, hexp]
    simp only [appellTerm, hkn, hkn1, ↓reduceIte, hm_eq]
    calc (X : ℤ⟦X⟧) ^ (2 * n + 1) * (-jTerm k * X ^ m * invOneSubXPow ℤ m) +
            -jTerm (k + 1) * X ^ m * invOneSubXPow ℤ m
        = ((X : ℤ⟦X⟧) ^ (2 * n + 1) * (-jTerm k * X ^ m) - jTerm (k + 1) * X ^ m) *
            invOneSubXPow ℤ m := by ring
      _ = jTerm (k + 1) * ((1 - (X : ℤ⟦X⟧) ^ m) * invOneSubXPow ℤ m) := by rw [hX]; ring
      _ = jTerm (k + 1) := by rw [one_sub_X_pow_mul_invOneSubXPow (by omega), mul_one]

private lemma appellTerm_sub_neg_one_sub (n k : ℤ) :
    appellTerm n k - appellTerm (-n) (1 - k) = jTerm k := by
  by_cases hkn : k ≤ n
  · have hkn' : ¬ (1 - k ≤ -n) := by omega
    set m : ℕ := (2 * (n - k) + 1).toNat
    have hm_eq : (2 * ((1 - k) - (-n)) - 1).toNat = m := by dsimp only [m]; congr 1; omega
    simp only [appellTerm, hkn, hkn', ↓reduceIte, hm_eq, jTerm_one_sub, neg_neg]
    calc jTerm k * invOneSubXPow ℤ m - jTerm k * (X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ m
        = jTerm k * ((1 - (X : ℤ⟦X⟧) ^ m) * invOneSubXPow ℤ m) := by ring
      _ = jTerm k := by rw [one_sub_X_pow_mul_invOneSubXPow (by omega), mul_one]
  · have hkn' : 1 - k ≤ -n := by omega
    set m : ℕ := (2 * (k - n) - 1).toNat
    have hm_eq : (2 * ((-n) - (1 - k)) + 1).toNat = m := by dsimp only [m]; congr 1; omega
    simp only [appellTerm, hkn, hkn', ↓reduceIte, hm_eq, jTerm_one_sub]
    calc -jTerm k * (X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ m - -jTerm k * invOneSubXPow ℤ m
        = jTerm k * ((1 - (X : ℤ⟦X⟧) ^ m) * invOneSubXPow ℤ m) := by ring
      _ = jTerm k := by rw [one_sub_X_pow_mul_invOneSubXPow (by omega), mul_one]

private lemma appellSeries_shift_nat (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (2 * n + 1) * appellSeries (n : ℤ) + appellSeries ((n : ℤ) + 1) = 0 := by
  ext d
  set K : ℕ := d + 2; set S : Finset ℤ := Finset.Icc (1 - (K : ℤ)) K
  set S' : Finset ℤ := Finset.Icc (1 - (K : ℤ) + 1) ((K : ℤ) + 1)
  have hS : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ S := Finset.Icc_subset_Icc (by omega) (by omega)
  have hS' : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ S' := Finset.Icc_subset_Icc (by omega) (by omega)
  have hd1 := dvd_mul_of_dvd_right (X_pow_dvd_appellSeries_sub (n : ℤ) hS)
    ((X : ℤ⟦X⟧) ^ (2 * n + 1))
  rw [mul_sub, Finset.mul_sum] at hd1
  have hd2 := X_pow_dvd_appellSeries_sub ((n : ℤ) + 1) hS'
  rw [← sum_Icc_shift_add_one (1 - (K : ℤ)) K (appellTerm ((n : ℤ) + 1))] at hd2
  have hd_tot := dvd_add hd1 hd2
  rw [show ((X : ℤ⟦X⟧) ^ (2 * n + 1) * appellSeries (n : ℤ) -
        ∑ k ∈ S, X ^ (2 * n + 1) * appellTerm (n : ℤ) k) +
      (appellSeries ((n : ℤ) + 1) - ∑ k ∈ S, appellTerm ((n : ℤ) + 1) (k + 1)) =
    (X ^ (2 * n + 1) * appellSeries (n : ℤ) + appellSeries ((n : ℤ) + 1)) -
      ∑ k ∈ S, (X ^ (2 * n + 1) * appellTerm (n : ℤ) k + appellTerm ((n : ℤ) + 1) (k + 1)) by
    rw [Finset.sum_add_distrib]; ring] at hd_tot
  rw [coeff_eq_of_X_pow_dvd_sub hd_tot,
    Finset.sum_congr rfl fun k _ ↦ appellTerm_shift_nat n k,
    sum_Icc_shift_add_one (1 - (K : ℤ)) K jTerm]
  have hj_dvd : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ j ∈ S', jTerm j) - ∑ j ∈ Finset.Icc (1 - ((K + 1 : ℕ) : ℤ)) (K + 1 : ℕ), jTerm j := by
    have hsub : S' ⊆ Finset.Icc (1 - ((K + 1 : ℕ) : ℤ)) (K + 1 : ℕ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    rw [← Finset.sum_sdiff hsub, sub_add_cancel_right]
    refine dvd_neg.mpr (Finset.dvd_sum fun j hj ↦ ?_)
    have hj_not : j ∉ Finset.Icc (-(d : ℤ)) (d + 1) := by
      have hj' := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_Icc] at hj' ⊢; omega
    exact dvd_zsmul_int _ (pow_dvd_pow (X : ℤ⟦X⟧) (le_jExp_of_notMem_Icc hj_not))
  rw [sum_Icc_jTerm (K + 1)] at hj_dvd
  exact coeff_eq_of_X_pow_dvd_sub hj_dvd

private lemma appellSeries_nat (n : ℕ) :
    appellSeries (n : ℤ) = ((-1 : ℤ) ^ n) • ((X : ℤ⟦X⟧) ^ n ^ 2 * appellSeries 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hshift := eq_neg_of_add_eq_zero_right (appellSeries_shift_nat m)
    rw [Nat.cast_succ, hshift, ih, mul_smul_comm, ← neg_smul, pow_succ (-1 : ℤ) m, mul_neg_one,
      ← mul_assoc, ← pow_add]
    congr 3; ring

private lemma appellSeries_neg (n : ℤ) : appellSeries (-n) = appellSeries n := by
  ext d; simp only [appellSeries, bilateralSum, coeff_mk]; congr 1
  set S : Finset ℤ := Finset.Icc (-(d : ℤ)) (d + 1)
  have hbij : ∑ k ∈ S, appellTerm (-n) k = ∑ k ∈ S, appellTerm (-n) (1 - k) :=
    Finset.sum_nbij' (1 - ·) (1 - ·)
      (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by congr 1; omega)
  rw [hbij, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have heq : ∑ k ∈ S, (appellTerm (-n) (1 - k) - appellTerm n k) = -(∑ k ∈ S, jTerm k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← neg_sub, appellTerm_sub_neg_one_sub]
  have hS_eq : S = Finset.Icc (1 - ((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) := by
    dsimp only [S]; congr 1; omega
  rw [heq, hS_eq, sum_Icc_jTerm (d + 1), neg_zero]

private lemma appellSeries_eq (n : ℤ) :
    appellSeries n = (n.negOnePow : ℤ) • ((X : ℤ⟦X⟧) ^ n.natAbs ^ 2 * appellSeries 0) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, appellSeries_nat, coe_negOnePow_natCast, Int.natAbs_natCast]
  | negSucc m =>
    rw [Int.negSucc_eq, appellSeries_neg, ← Nat.cast_succ, appellSeries_nat,
      Int.negOnePow_neg, coe_negOnePow_natCast, Int.natAbs_neg, Int.natAbs_natCast]

/-! #### Step 3: Evaluating `phiNeg * appellSeries 0 = E2 ^ 3` -/

private lemma appellTerm_pair_add (k : ℤ) (m : ℕ) :
    appellTerm (k + m) k + appellTerm (k - 1 - m) k = jTerm k := by
  have hk1 : k ≤ k + (m : ℤ) := by omega
  have hk2 : ¬ (k ≤ k - 1 - (m : ℤ)) := by omega
  have hm1 : (2 * (k + (m : ℤ) - k) + 1).toNat = 2 * m + 1 := by omega
  have hm2 : (2 * (k - (k - 1 - (m : ℤ))) - 1).toNat = 2 * m + 1 := by omega
  simp only [appellTerm, hk1, hk2, ↓reduceIte, hm1, hm2]
  calc jTerm k * invOneSubXPow ℤ (2 * m + 1) +
          -jTerm k * (X : ℤ⟦X⟧) ^ (2 * m + 1) * invOneSubXPow ℤ (2 * m + 1)
      = jTerm k * ((1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) * invOneSubXPow ℤ (2 * m + 1)) := by ring
    _ = jTerm k := by rw [one_sub_X_pow_mul_invOneSubXPow (by omega), mul_one]

private lemma X_pow_dvd_sum_Icc_appellTerm_sub {d : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (1 - ((d + 2 : ℕ) : ℤ)) (d + 2 : ℕ)) :
    let B : ℕ := 2 * d + 6
    (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ n ∈ Finset.Icc (-(B : ℤ)) B, appellTerm n k) - ((B : ℤ) + 1 - k) • jTerm k := by
  intro B; rw [Finset.mem_Icc] at hk
  set U₁ : ℕ := ((B : ℤ) - k).toNat; set U₂ : ℕ := (k - 1 - -(B : ℤ)).toNat
  have hU₁ : d + 1 ≤ U₁ + 1 := by omega
  have hU₂ : d + 1 ≤ U₂ + 1 := by omega
  rw [sum_Icc_split_at (by omega : -(B : ℤ) ≤ k - 1) (by omega : k ≤ B)]
  change (X : ℤ⟦X⟧) ^ (d + 1) ∣
    ((∑ m ∈ Finset.range (U₁ + 1), appellTerm (k + m) k) +
      ∑ m ∈ Finset.range (U₂ + 1), appellTerm (k - 1 - m) k) - ((B : ℤ) + 1 - k) • jTerm k
  rw [← Finset.sum_range_add_sum_Ico _ hU₁, ← Finset.sum_range_add_sum_Ico _ hU₂]
  set P₁ := ∑ m ∈ Finset.range (d + 1), appellTerm (k + m) k
  set P₂ := ∑ m ∈ Finset.Ico (d + 1) (U₁ + 1), appellTerm (k + m) k
  set Q₁ := ∑ m ∈ Finset.range (d + 1), appellTerm (k - 1 - m) k
  set Q₂ := ∑ m ∈ Finset.Ico (d + 1) (U₂ + 1), appellTerm (k - 1 - m) k
  have hpair : P₁ + Q₁ = ((d + 1 : ℕ) : ℤ) • jTerm k := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ ↦ appellTerm_pair_add k m,
      Finset.sum_const, Finset.card_range, natCast_zsmul]
  have htail₁ : (X : ℤ⟦X⟧) ^ (d + 1) ∣ P₂ - (((U₁ + 1) - (d + 1) : ℕ) : ℤ) • jTerm k := by
    have hconst : (((U₁ + 1) - (d + 1) : ℕ) : ℤ) • jTerm k =
        ∑ _m ∈ Finset.Ico (d + 1) (U₁ + 1), jTerm k := by
      rw [Finset.sum_const, Nat.card_Ico, natCast_zsmul]
    rw [hconst, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hk1 : k ≤ k + (m : ℤ) := by omega
    have hm1 : (2 * (k + (m : ℤ) - k) + 1).toNat = 2 * m + 1 := by omega
    simp only [appellTerm, hk1, ↓reduceIte, hm1, ← mul_sub_one]
    exact dvd_mul_of_dvd_right (X_pow_dvd_invOneSubXPow_sub_one (by omega) (by omega)) _
  have htail₂ : (X : ℤ⟦X⟧) ^ (d + 1) ∣ Q₂ := by
    refine Finset.dvd_sum fun m hm ↦ ?_; rw [Finset.mem_Ico] at hm
    have hk2 : ¬ (k ≤ k - 1 - (m : ℤ)) := by omega
    have hm2 : (2 * (k - (k - 1 - (m : ℤ))) - 1).toNat = 2 * m + 1 := by omega
    simp only [appellTerm, hk2, ↓reduceIte, hm2, neg_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : d + 1 ≤ 2 * m + 1)) _) _)
  have hcount : ((B : ℤ) + 1 - k) • jTerm k =
      ((d + 1 : ℕ) : ℤ) • jTerm k + (((U₁ + 1) - (d + 1) : ℕ) : ℤ) • jTerm k := by
    rw [← add_smul]; congr 1; omega
  rw [show (P₁ + P₂ + (Q₁ + Q₂)) - ((B : ℤ) + 1 - k) • jTerm k =
      (P₂ - (((U₁ + 1) - (d + 1) : ℕ) : ℤ) • jTerm k) + Q₂ by rw [hcount, ← hpair]; abel]
  exact dvd_add htail₁ htail₂

private lemma phiNeg_mul_appellSeries_zero :
    rescale (-1 : ℤ) (ramanujanPhi ℤ) * appellSeries 0 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 := by
  ext d; set K : ℕ := d + 2; set B : ℕ := 2 * d + 6
  set Nset : Finset ℤ := Finset.Icc (-(B : ℤ)) B
  set Kset : Finset ℤ := Finset.Icc (1 - (K : ℤ)) K
  have hKsub : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ Kset := Finset.Icc_subset_Icc (by omega) (by omega)
  have hLHS1 : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      rescale (-1 : ℤ) (ramanujanPhi ℤ) * appellSeries 0 - ∑ n ∈ Nset, appellSeries n := by
    have hsum : ∑ n ∈ Nset, appellSeries n =
        (∑ n ∈ Nset, (n.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ n.natAbs ^ 2) * appellSeries 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [appellSeries_eq, smul_mul_assoc]
    rw [hsum, ← sub_mul]
    exact dvd_mul_of_dvd_left
      (X_pow_dvd_phiNeg_sub (Finset.Icc_subset_Icc (by omega) (by omega))) _
  have hLHS2 : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ n ∈ Nset, appellSeries n) - ∑ n ∈ Nset, ∑ k ∈ Kset, appellTerm n k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun n _ ↦ X_pow_dvd_appellSeries_sub n hKsub
  have hRHS1 : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ k ∈ Kset, ∑ n ∈ Nset, appellTerm n k) -
        ∑ k ∈ Kset, ((B : ℤ) + 1 - k) • jTerm k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun k hk ↦ X_pow_dvd_sum_Icc_appellTerm_sub hk
  have heval : ∑ k ∈ Kset, ((B : ℤ) + 1 - k) • jTerm k =
      ∑ m ∈ Finset.range K,
        ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1) / 2)) := by
    have hsplit : ∑ k ∈ Kset, ((B : ℤ) + 1 - k) • jTerm k =
        ((B : ℤ) + 1) • (∑ k ∈ Kset, jTerm k) - ∑ k ∈ Kset, k • jTerm k := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sub_smul ((B : ℤ) + 1) k (jTerm k)
    rw [hsplit, sum_Icc_jTerm K, smul_zero, zero_sub, neg_sum_Icc_zsmul_jTerm]
  have hd_left : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      rescale (-1 : ℤ) (ramanujanPhi ℤ) * appellSeries 0 -
        ∑ m ∈ Finset.range K,
          ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1) / 2)) := by
    rw [← heval]; have h12 := dvd_add hLHS1 hLHS2
    rw [sub_add_sub_cancel, Finset.sum_comm] at h12
    have h123 := dvd_add h12 hRHS1; rwa [sub_add_sub_cancel] at h123
  exact (coeff_eq_of_X_pow_dvd_sub hd_left).trans
    (coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_expand_two_pentagonal_cube_sub (K := K) (by omega))).symm

/-! #### Step 4: Evaluating `phiNeg * oddDivisorSeries ℤ = E2 ^ 3 * appellSeries 0` -/

private noncomputable def bTerm (n k : ℤ) : ℤ⟦X⟧ :=
  if k ≤ n then
    (k.negOnePow : ℤ) •
      ((X : ℤ⟦X⟧) ^ (k.natAbs ^ 2 + (n - k).toNat) * invOneSubXPow ℤ (2 * (n - k) + 1).toNat)
  else
    -(k.negOnePow : ℤ) •
      ((X : ℤ⟦X⟧) ^ (k.natAbs ^ 2 + (k - 1 - n).toNat) * invOneSubXPow ℤ (2 * (k - n) - 1).toNat)

private lemma X_pow_dvd_bTerm_of_notMem (n : ℤ) (e : ℕ) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(e : ℤ)) (e + 1)) : (X : ℤ⟦X⟧) ^ (e + 1) ∣ bTerm n k := by
  rw [Finset.mem_Icc] at hk; have habs : e + 1 ≤ k.natAbs := by omega
  have hexp : e + 1 ≤ k.natAbs ^ 2 := by nlinarith
  simp only [bTerm]; split_ifs
  · exact dvd_zsmul_int _ (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _)
  · rw [neg_smul]
    exact dvd_neg.mpr (dvd_zsmul_int _ (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _))

private noncomputable def bSeries (n : ℤ) : ℤ⟦X⟧ := bilateralSum (bTerm n)

private lemma X_pow_dvd_bSeries_sub (n : ℤ) {d : ℕ} {S : Finset ℤ}
    (hS : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ S) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣ bSeries n - ∑ k ∈ S, bTerm n k :=
  X_pow_dvd_bilateralSum_sub (X_pow_dvd_bTerm_of_notMem n) hS

private lemma bTerm_nat (n : ℕ) (k : ℤ) :
    bTerm (n : ℤ) k = (X : ℤ⟦X⟧) ^ n * appellTerm (n : ℤ) k := by
  by_cases hkn : k ≤ (n : ℤ)
  · have hexp : k.natAbs ^ 2 + ((n : ℤ) - k).toNat = n + jExp k := by
      refine Int.ofNat_inj.mp ?_
      have hnk : (((n : ℤ) - k).toNat : ℤ) = (n : ℤ) - k := Int.toNat_of_nonneg (by omega)
      push_cast [natCast_jExp]; rw [sq_abs, hnk]; ring
    simp only [bTerm, appellTerm, hkn, ↓reduceIte, jTerm, zsmul_eq_mul, hexp, pow_add]; ring
  · set m : ℕ := (2 * (k - (n : ℤ)) - 1).toNat
    have hexp : k.natAbs ^ 2 + (k - 1 - (n : ℤ)).toNat = n + jExp k + m := by
      refine Int.ofNat_inj.mp ?_
      have hm_int : (m : ℤ) = 2 * (k - (n : ℤ)) - 1 := Int.toNat_of_nonneg (by omega)
      have hkn_int : ((k - 1 - (n : ℤ)).toNat : ℤ) = k - 1 - (n : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      push_cast [natCast_jExp]; rw [sq_abs, hm_int, hkn_int]; ring
    simp only [bTerm, appellTerm, hkn, ↓reduceIte, jTerm, neg_smul, zsmul_eq_mul, hexp, pow_add]
    ring

private lemma bTerm_neg_sub_one_neg (n k : ℤ) : bTerm (-n - 1) (-k) = -bTerm n k := by
  by_cases hkn : k ≤ n
  · have hkn' : ¬ (-k ≤ -n - 1) := by omega
    have he1 : (-k - 1 - (-n - 1)).toNat = (n - k).toNat := by congr 1; omega
    have he2 : (2 * (-k - (-n - 1)) - 1).toNat = (2 * (n - k) + 1).toNat := by congr 1; omega
    simp only [bTerm, hkn, hkn', ↓reduceIte, Int.negOnePow_neg, Int.natAbs_neg, he1, he2, neg_smul]
  · have hkn' : -k ≤ -n - 1 := by omega
    have he1 : (-n - 1 - -k).toNat = (k - 1 - n).toNat := by congr 1; omega
    have he2 : (2 * (-n - 1 - -k) + 1).toNat = (2 * (k - n) - 1).toNat := by congr 1; omega
    simp only [bTerm, hkn, hkn', ↓reduceIte, Int.negOnePow_neg, Int.natAbs_neg, he1, he2,
      neg_smul, neg_neg]

private lemma bSeries_nat (n : ℕ) :
    bSeries (n : ℤ) = ((-1 : ℤ) ^ n) • ((X : ℤ⟦X⟧) ^ (2 * (n * (n + 1) / 2)) * appellSeries 0) := by
  have heq : bSeries (n : ℤ) = (X : ℤ⟦X⟧) ^ n * appellSeries (n : ℤ) := by
    ext d; set S : Finset ℤ := Finset.Icc (-(d : ℤ)) (d + 1)
    have h1 := X_pow_dvd_bSeries_sub (n : ℤ) (Finset.Subset.refl S)
    have h2 := dvd_mul_of_dvd_right (X_pow_dvd_appellSeries_sub (n : ℤ) (Finset.Subset.refl S))
      ((X : ℤ⟦X⟧) ^ n)
    rw [mul_sub, Finset.mul_sum] at h2
    rw [coeff_eq_of_X_pow_dvd_sub h1, coeff_eq_of_X_pow_dvd_sub h2]
    exact congrArg (coeff d) (Finset.sum_congr rfl fun k _ ↦ bTerm_nat n k)
  rw [heq, appellSeries_nat, mul_smul_comm, ← mul_assoc, ← pow_add, two_mul_tri,
    show n + n ^ 2 = n * (n + 1) by ring]

private lemma bSeries_neg_succ (m : ℕ) : bSeries (-(m : ℤ) - 1) = -bSeries (m : ℤ) := by
  ext d; set S : Finset ℤ := Finset.Icc (-((d + 1 : ℕ) : ℤ)) (d + 1 : ℕ)
  have hS : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ S := Finset.Icc_subset_Icc (by omega) (by omega)
  have h1 := X_pow_dvd_bSeries_sub (-(m : ℤ) - 1) hS
  have h2 : (X : ℤ⟦X⟧) ^ (d + 1) ∣ -bSeries (m : ℤ) - -(∑ k ∈ S, bTerm (m : ℤ) k) := by
    rw [show -bSeries (m : ℤ) - -(∑ k ∈ S, bTerm (m : ℤ) k) =
      -(bSeries (m : ℤ) - ∑ k ∈ S, bTerm (m : ℤ) k) by abel]
    exact dvd_neg.mpr (X_pow_dvd_bSeries_sub (m : ℤ) hS)
  rw [coeff_eq_of_X_pow_dvd_sub h1, coeff_eq_of_X_pow_dvd_sub h2, ← Finset.sum_neg_distrib]
  exact congrArg (coeff d) (Finset.sum_nbij' (- ·) (- ·)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun k _ ↦ by simpa using bTerm_neg_sub_one_neg (m : ℤ) (-k)))

private lemma zsmul_bTerm_pair_add (k : ℤ) (m : ℕ) :
    (k + (m : ℤ)) • bTerm (k + m) k + (k - 1 - (m : ℤ)) • bTerm (k - 1 - m) k =
      ((k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2) *
        ((2 * m + 1 : ℤ) • ((X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ (2 * m + 1))) := by
  have hk1 : k ≤ k + (m : ℤ) := by omega
  have hk2 : ¬ (k ≤ k - 1 - (m : ℤ)) := by omega
  have he1 : (k + (m : ℤ) - k).toNat = m := by omega
  have he2 : (2 * (k + (m : ℤ) - k) + 1).toNat = 2 * m + 1 := by omega
  have he3 : (k - 1 - (k - 1 - (m : ℤ))).toNat = m := by omega
  have he4 : (2 * (k - (k - 1 - (m : ℤ))) - 1).toNat = 2 * m + 1 := by omega
  have hneg : bTerm (k - 1 - m) k = -bTerm (k + m) k := by
    simp only [bTerm, hk1, hk2, ↓reduceIte, he1, he2, he3, he4, neg_smul]
  have hb : bTerm (k + m) k = ((k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2) *
      ((X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ (2 * m + 1)) := by
    simp only [bTerm, hk1, ↓reduceIte, he1, he2, pow_add, zsmul_eq_mul]; ring
  rw [hneg, smul_neg, ← sub_eq_add_neg, ← sub_smul,
    show k + (m : ℤ) - (k - 1 - (m : ℤ)) = 2 * (m : ℤ) + 1 by ring, hb, ← mul_smul_comm]

private lemma X_pow_dvd_sum_Icc_zsmul_bTerm_sub {d : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (1 - ((d + 2 : ℕ) : ℤ)) (d + 2 : ℕ)) :
    let M : ℕ := 2 * d + 6
    (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ n ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1), n • bTerm n k) -
        ((k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2) *
          ∑ m ∈ Finset.range (d + 1),
            (2 * m + 1 : ℤ) • ((X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ (2 * m + 1)) := by
  intro M; rw [Finset.mem_Icc] at hk
  set U₁ : ℕ := ((M : ℤ) - 1 - k).toNat; set U₂ : ℕ := (k - 1 - -(M : ℤ)).toNat
  have hU₁ : d + 1 ≤ U₁ + 1 := by omega
  have hU₂ : d + 1 ≤ U₂ + 1 := by omega
  rw [sum_Icc_split_at (by omega : -(M : ℤ) ≤ k - 1) (by omega : k ≤ (M : ℤ) - 1)]
  change (X : ℤ⟦X⟧) ^ (d + 1) ∣
    ((∑ m ∈ Finset.range (U₁ + 1), (k + (m : ℤ)) • bTerm (k + m) k) +
      ∑ m ∈ Finset.range (U₂ + 1), (k - 1 - (m : ℤ)) • bTerm (k - 1 - m) k) - _
  rw [← Finset.sum_range_add_sum_Ico _ hU₁, ← Finset.sum_range_add_sum_Ico _ hU₂]
  set P₁ := ∑ m ∈ Finset.range (d + 1), (k + (m : ℤ)) • bTerm (k + m) k
  set P₂ := ∑ m ∈ Finset.Ico (d + 1) (U₁ + 1), (k + (m : ℤ)) • bTerm (k + m) k
  set Q₁ := ∑ m ∈ Finset.range (d + 1), (k - 1 - (m : ℤ)) • bTerm (k - 1 - m) k
  set Q₂ := ∑ m ∈ Finset.Ico (d + 1) (U₂ + 1), (k - 1 - (m : ℤ)) • bTerm (k - 1 - m) k
  have hpair : P₁ + Q₁ = ((k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2) *
      ∑ m ∈ Finset.range (d + 1),
        (2 * m + 1 : ℤ) • ((X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ (2 * m + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ zsmul_bTerm_pair_add k m
  have htail₁ : (X : ℤ⟦X⟧) ^ (d + 1) ∣ P₂ := by
    refine Finset.dvd_sum fun m hm ↦ dvd_zsmul_int _ ?_; rw [Finset.mem_Ico] at hm
    have hk1 : k ≤ k + (m : ℤ) := by omega
    have he1 : (k + (m : ℤ) - k).toNat = m := by omega
    simp only [bTerm, hk1, ↓reduceIte, he1]
    exact dvd_zsmul_int _ (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : d + 1 ≤ k.natAbs ^ 2 + m)) _)
  have htail₂ : (X : ℤ⟦X⟧) ^ (d + 1) ∣ Q₂ := by
    refine Finset.dvd_sum fun m hm ↦ dvd_zsmul_int _ ?_; rw [Finset.mem_Ico] at hm
    have hk2 : ¬ (k ≤ k - 1 - (m : ℤ)) := by omega
    have he2 : (k - 1 - (k - 1 - (m : ℤ))).toNat = m := by omega
    simp only [bTerm, hk2, ↓reduceIte, he2, neg_smul]
    exact dvd_neg.mpr (dvd_zsmul_int _ (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : d + 1 ≤ k.natAbs ^ 2 + m)) _))
  rw [← hpair, show (P₁ + P₂ + (Q₁ + Q₂)) - (P₁ + Q₁) = P₂ + Q₂ by abel]
  exact dvd_add htail₁ htail₂

private lemma phiNeg_mul_oddDivisorSeries_int :
    rescale (-1 : ℤ) (ramanujanPhi ℤ) * oddDivisorSeries ℤ =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 * appellSeries 0 := by
  ext d; set K : ℕ := d + 2; set M : ℕ := 2 * d + 6
  set Nset : Finset ℤ := Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)
  set Kset : Finset ℤ := Finset.Icc (1 - (K : ℤ)) K
  have hKsub : Finset.Icc (-(d : ℤ)) (d + 1) ⊆ Kset := Finset.Icc_subset_Icc (by omega) (by omega)
  have hsumB : ∑ n ∈ Nset, n • bSeries n =
      (∑ m ∈ Finset.range M,
        ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) • (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1) / 2))) *
        appellSeries 0 := by
    have hbij : ∑ n ∈ Nset, n • bSeries n =
        ∑ k ∈ Finset.Icc (1 - (M : ℤ)) M, (k - 1) • bSeries (k - 1) :=
      Finset.sum_nbij' (· + 1) (· - 1)
        (fun _ hn ↦ by simp only [Nset, Finset.mem_Icc] at hn ⊢; omega)
        (fun _ hk ↦ by simp only [Nset, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by simp)
    rw [hbij, sum_Icc_one_sub_eq_sum_range M (fun x ↦ (x - 1) • bSeries (x - 1)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_sub_cancel_right, bSeries_neg_succ m, smul_neg, ← sub_eq_add_neg, ← sub_smul,
      show (m : ℤ) - (-(m : ℤ) - 1) = 2 * (m : ℤ) + 1 by ring, bSeries_nat m, smul_smul,
      mul_comm (2 * (m : ℤ) + 1), smul_mul_assoc]
  have hRHS_dvd : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 * appellSeries 0 -
        ∑ n ∈ Nset, n • bSeries n := by
    rw [hsumB, ← sub_mul]
    exact dvd_mul_of_dvd_left
      (X_pow_dvd_expand_two_pentagonal_cube_sub (K := M) (by omega)) _
  have htrunc : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ n ∈ Nset, n • bSeries n) - ∑ n ∈ Nset, ∑ k ∈ Kset, n • bTerm n k := by
    rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun n _ ↦ ?_
    rw [← Finset.smul_sum, ← smul_sub]; exact dvd_zsmul_int n (X_pow_dvd_bSeries_sub n hKsub)
  have hinner : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ k ∈ Kset, ∑ n ∈ Nset, n • bTerm n k) -
        (∑ k ∈ Kset, (k.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2) *
          ∑ m ∈ Finset.range (d + 1),
            (2 * m + 1 : ℤ) • ((X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ (2 * m + 1)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun k hk ↦ X_pow_dvd_sum_Icc_zsmul_bTerm_sub hk
  have hodd_dvd : (X : ℤ⟦X⟧) ^ (d + 1) ∣ oddDivisorSeries ℤ -
      ∑ m ∈ Finset.range (d + 1),
        (2 * m + 1 : ℤ) • ((X : ℤ⟦X⟧) ^ m * invOneSubXPow ℤ (2 * m + 1)) := by
    refine X_pow_dvd_of_hasSum (hf := by
        let : TopologicalSpace ℤ := ⊥; exact hasSum_oddDivisorSeries (R := ℤ)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    exact dvd_zsmul_int _ (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hm) _)
  have hprod_dvd := X_pow_dvd_mul_sub_mul
    (X_pow_dvd_phiNeg_sub (S := Kset) (Finset.Icc_subset_Icc (by omega) (by omega))) hodd_dvd
  have hchain1 := dvd_add hRHS_dvd htrunc
  rw [sub_add_sub_cancel, Finset.sum_comm] at hchain1
  have hchain2 := dvd_add hchain1 hinner; rw [sub_add_sub_cancel] at hchain2
  exact (coeff_eq_of_X_pow_dvd_sub hprod_dvd).trans (coeff_eq_of_X_pow_dvd_sub hchain2).symm

private lemma ramanujanPsi_pow_four_eq_oddDivisorSeries_int :
    ramanujanPsi ℤ ^ 4 = oddDivisorSeries ℤ := by
  set E1 : ℤ⟦X⟧ := pentagonalSeries ℤ
  set E2 : ℤ⟦X⟧ := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)
  set phiNeg : ℤ⟦X⟧ := rescale (-1 : ℤ) (ramanujanPhi ℤ)
  have hA : phiNeg * appellSeries 0 = E2 ^ 3 := phiNeg_mul_appellSeries_zero
  have hB : phiNeg * oddDivisorSeries ℤ = E2 ^ 3 * appellSeries 0 := phiNeg_mul_oddDivisorSeries_int
  have hphi : phiNeg * E2 = E1 ^ 2 :=
    rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries (R := ℤ)
  have hpsi : E1 * ramanujanPsi ℤ = E2 ^ 2 := pentagonalSeries_mul_ramanujanPsi (R := ℤ)
  have hsq : phiNeg ^ 2 * oddDivisorSeries ℤ = E2 ^ 6 := by
    calc phiNeg ^ 2 * oddDivisorSeries ℤ = phiNeg * (phiNeg * oddDivisorSeries ℤ) := by ring
      _ = E2 ^ 3 * (phiNeg * appellSeries 0) := by rw [hB]; ring
      _ = E2 ^ 6 := by rw [hA]; ring
  have hE1_pow : E1 ^ 4 * ramanujanPsi ℤ ^ 4 = E1 ^ 4 * oddDivisorSeries ℤ := by
    calc E1 ^ 4 * ramanujanPsi ℤ ^ 4 = (E1 * ramanujanPsi ℤ) ^ 4 := by ring
      _ = (E2 ^ 2) ^ 4 := by rw [hpsi]
      _ = (phiNeg ^ 2 * oddDivisorSeries ℤ) * E2 ^ 2 := by rw [hsq]; ring
      _ = (phiNeg * E2) ^ 2 * oddDivisorSeries ℤ := by ring
      _ = E1 ^ 4 * oddDivisorSeries ℤ := by rw [hphi]; ring
  exact ((isUnit_pentagonalSeries ℤ).pow 4).mul_left_cancel hE1_pow

private lemma map_ramanujanPsi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (ramanujanPsi R) = ramanujanPsi S := by
  ext n; rw [coeff_map, coeff_ramanujanPsi, coeff_ramanujanPsi]; dsimp only; split_ifs <;> simp

end JacobiProofInt

/-! ### Part 4: Arbitrary Commutative-Ring Theorem and Wang's Euler-Product Corollary -/

section MainResults
variable {R : Type*} [CommRing R]

/-- **Jacobi's four-triangular-numbers identity**: over any commutative ring `R`,
$$\psi(X)^4 = \sum_{n = 0}^{\infty} \sigma_1(2 n + 1) X^n.$$ -/
theorem ramanujanPsi_pow_four_eq_oddDivisorSeries :
    ramanujanPsi R ^ 4 = oddDivisorSeries R := by
  have h := congrArg (map (Int.castRingHom R)) ramanujanPsi_pow_four_eq_oddDivisorSeries_int
  rwa [map_pow, map_ramanujanPsi, map_oddDivisorSeries] at h

/-- Euler-product representation
$\mathrm{oddDivisorSeries}(R) = (X^2; X^2)_\infty^8 \cdot (X; X)_\infty^{-4}$ in `R⟦X⟧`. -/
theorem oddDivisorSeries_eq_expand_two_pow_eight_mul_inverse_pow_four :
    oddDivisorSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
        Ring.inverse (pentagonalSeries R) ^ 4 := by
  set E1 : R⟦X⟧ := pentagonalSeries R
  set E2 : R⟦X⟧ := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  have hinv : E1 * Ring.inverse E1 = 1 := Ring.mul_inverse_cancel E1 (isUnit_pentagonalSeries R)
  have hpsi : ramanujanPsi R = E2 ^ 2 * Ring.inverse E1 := by
    calc ramanujanPsi R = (E1 * Ring.inverse E1) * ramanujanPsi R := by rw [hinv, one_mul]
      _ = (E1 * ramanujanPsi R) * Ring.inverse E1 := by ring
      _ = E2 ^ 2 * Ring.inverse E1 := by rw [pentagonalSeries_mul_ramanujanPsi]
  rw [← ramanujanPsi_pow_four_eq_oddDivisorSeries, hpsi]; ring

/-- Wang's Euler-product bridge: multiplying `oddDivisorSeries R` by
$E(X^2) / E(X)^2$ yields $E(X^2)^9 / E(X)^6$ in `R⟦X⟧`. -/
theorem oddDivisorSeries_mul_expand_two_div_pentagonal_sq :
    (expand 2 (NeZero.ne 2) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) ^ 2) *
        oddDivisorSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 *
        Ring.inverse (pentagonalSeries R) ^ 6 := by
  rw [oddDivisorSeries_eq_expand_two_pow_eight_mul_inverse_pow_four]; ring

/-- Odd $2$-dissection projection for products with $E(X^4) / E(X^2)^2$ in `R⟦X⟧`. -/
theorem dissect_two_one_expand_four_mul_inverse_expand_two_sq_mul (f : R⟦X⟧) :
    dissect 2 1 (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 * f) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) ^ 2 *
        dissect 2 1 f := by
  set E1 : R⟦X⟧ := pentagonalSeries R; set E2 : R⟦X⟧ := expand 2 (NeZero.ne 2) E1
  have h1 : E1 * Ring.inverse E1 = 1 := Ring.mul_inverse_cancel E1 (isUnit_pentagonalSeries R)
  have h2 : E2 * Ring.inverse E2 = 1 :=
    Ring.mul_inverse_cancel E2 (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
  have hexp_inv : Ring.inverse E2 = expand 2 (NeZero.ne 2) (Ring.inverse E1) := by
    refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_left_cancel ?_
    have hmap := congrArg (expand 2 (NeZero.ne 2)) h1
    rw [map_mul, map_one] at hmap; exact h2.trans hmap.symm
  have hE4 : expand 4 (NeZero.ne 4) E1 = expand 2 (NeZero.ne 2) E2 :=
    (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) E1).symm
  have hfactor : expand 4 (NeZero.ne 4) E1 * Ring.inverse E2 ^ 2 =
      expand 2 (NeZero.ne 2) (E2 * Ring.inverse E1 ^ 2) := by rw [hE4, hexp_inv, map_mul, map_pow]
  rw [hfactor, dissect_expand_mul (NeZero.ne 2) (by decide : 1 < 2)]

end MainResults

end Papers.arxiv_2201_01642
