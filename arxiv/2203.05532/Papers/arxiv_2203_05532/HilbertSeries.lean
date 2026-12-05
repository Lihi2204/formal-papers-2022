module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.RingTheory.GradedAlgebra.Quotient
public import Papers.arxiv_2203_05532.AlgGeom

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert Series, Samuel Polynomials, and Graded Exact Sequences (`alg-geom.tex`)

Defines the Hilbert series `hilbSeries`, the cumulative Hilbert–Samuel series `cumHilbSeries`,
the Hilbert–Samuel polynomial `hsPoly`, and the Hilbert–Samuel multiplicity `hsMultiplicity`
for homogeneous ideals of `MvPolynomial σ K`, together with the polynomial leading-coefficient
lemmas and exact-sequence identities needed for **Proposition 3.6** (`alg-geom.tex:56-97`) in
`Papers.arxiv_2203_05532.Multiplicity`.
-/

public section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial

section PolynomialHelpers

/-- If a rational polynomial `p` of degree at most `d` is eventually nonnegative on `ℕ`, then its
degree-`d` coefficient is nonnegative. -/
theorem coeff_nonneg_of_eventually_eval_nonneg {p : Polynomial ℚ} {d : ℕ}
    (hdeg : p.natDegree ≤ d) (hpos : ∃ N : ℕ, ∀ n > N, 0 ≤ p.eval (n : ℚ)) :
    0 ≤ p.coeff d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := hpos
  have heval : ∀ x : ℚ, p.eval x =
      p.coeff d * x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, add_comm]
  rcases d with _ | d
  · have h1 := hN (N + 1) (Nat.lt_succ_self N)
    have h2 := heval ((N + 1 : ℕ) : ℚ)
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at h2
    linarith
  · set a : ℚ := -p.coeff (d + 1)
    have ha : 0 < a := by linarith
    set B : ℚ := ∑ i ∈ Finset.range (d + 1), |p.coeff i|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨M, hM⟩ := exists_nat_gt (B / a)
    set n : ℕ := max (max N M) 1 + 1
    have hnN : N < n := by omega
    have hnM : M < n := by omega
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hna : B < a * (n : ℚ) := by
      have hMn : (M : ℚ) < (n : ℚ) := by exact_mod_cast hnM
      have hdiv : B / a < (n : ℚ) := hM.trans hMn
      simpa [mul_comm] using (div_lt_iff₀ ha).mp hdiv
    have hsum_le : ∑ i ∈ Finset.range (d + 1), p.coeff i * (n : ℚ) ^ i ≤
        B * (n : ℚ) ^ d := by
      calc
        ∑ i ∈ Finset.range (d + 1), p.coeff i * (n : ℚ) ^ i
            ≤ ∑ i ∈ Finset.range (d + 1), |p.coeff i| * (n : ℚ) ^ d := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hpow_le : (n : ℚ) ^ i ≤ (n : ℚ) ^ d := pow_le_pow_right₀ hn1 hid
              calc
                p.coeff i * (n : ℚ) ^ i ≤ |p.coeff i| * (n : ℚ) ^ i :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
                _ ≤ |p.coeff i| * (n : ℚ) ^ d :=
                  mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ = B * (n : ℚ) ^ d := by rw [← Finset.sum_mul]
    have hnd_pos : 0 < (n : ℚ) ^ d := by positivity
    have hev := hN n hnN
    rw [heval (n : ℚ)] at hev
    have hneg : p.coeff (d + 1) * (n : ℚ) ^ (d + 1) + B * (n : ℚ) ^ d < 0 := by
      have hrewrite : p.coeff (d + 1) * (n : ℚ) ^ (d + 1) + B * (n : ℚ) ^ d =
          (B - a * (n : ℚ)) * (n : ℚ) ^ d := by
        dsimp only [a]; rw [pow_succ']; ring
      rw [hrewrite]
      exact mul_neg_of_neg_of_pos (by linarith) hnd_pos
    linarith

/-- Leading-term formula for `Polynomial.hilbertPoly p (d + 1)` over `ℚ`:
writing `p = (X - C 1)^r * q` with `r = p.rootMultiplicity 1 < d + 1` and `¬ (X - C 1) ∣ q`,
`hilbertPoly p (d + 1)` has degree `d - r` and normalized leading coefficient
`(d - r)! · coeff (d - r) = (-1)^r · q.eval 1 ≠ 0`. -/
theorem hilbertPoly_natDegree_and_top_coeff {p : Polynomial ℚ} {d : ℕ}
    (hp : p ≠ 0) (hr : p.rootMultiplicity 1 < d + 1) :
    let r := p.rootMultiplicity 1
    let k := d - r
    (Polynomial.hilbertPoly p (d + 1)).natDegree = k ∧
      Polynomial.hilbertPoly p (d + 1) ≠ 0 ∧
      ∃ q : Polynomial ℚ, p = (Polynomial.X - Polynomial.C 1) ^ r * q ∧
        ¬ (Polynomial.X - Polynomial.C 1) ∣ q ∧
        ((k.factorial : ℚ) * (Polynomial.hilbertPoly p (d + 1)).coeff k) =
          (-1 : ℚ) ^ r * q.eval 1 := by
  set r := p.rootMultiplicity 1
  set k := d - r
  obtain ⟨q, hq1, hq2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1
  have hdeg : (Polynomial.hilbertPoly p (d + 1)).natDegree = k := by
    have h := Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hp hr
    omega
  have heq : p = q * (-1 : Polynomial ℚ) ^ r * (1 - Polynomial.X) ^ r := by
    simp only [mul_assoc, ← mul_pow, neg_mul, one_mul, neg_sub]
    exact hq1.trans (mul_comm _ _)
  have hreduce : Polynomial.hilbertPoly p (d + 1) =
      Polynomial.hilbertPoly (q * (-1 : Polynomial ℚ) ^ r) (k + 1) := by
    have hk_add : k + 1 + r = d + 1 := by omega
    conv_lhs => rw [heq, ← hk_add]
    exact Polynomial.hilbertPoly_mul_one_sub_pow_add _ _ _
  have hcoeff : (Polynomial.hilbertPoly p (d + 1)).coeff k =
      ((-1 : ℚ) ^ r * q.eval 1) * (k.factorial : ℚ)⁻¹ := by
    rw [hreduce, Polynomial.hilbertPoly_succ]
    simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_preHilbertPoly_self, ← Finset.sum_mul]
    congr 1
    have hsum : ∑ i ∈ (q * (-1 : Polynomial ℚ) ^ r).support,
        (q * (-1 : Polynomial ℚ) ^ r).coeff i =
        (q * (-1 : Polynomial ℚ) ^ r).eval 1 := by
      rw [Polynomial.eval_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
    ring
  have hfac0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have htop : (k.factorial : ℚ) * (Polynomial.hilbertPoly p (d + 1)).coeff k =
      (-1 : ℚ) ^ r * q.eval 1 := by
    rw [hcoeff]
    field_simp [hfac0]
  have hq_eval_ne : q.eval 1 ≠ 0 := by
    intro h0
    exact hq2 (Polynomial.dvd_iff_isRoot.mpr h0)
  have hne : Polynomial.hilbertPoly p (d + 1) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero, mul_zero] at htop
    have hne' : (-1 : ℚ) ^ r * q.eval 1 ≠ 0 := mul_ne_zero (by simp) hq_eval_ne
    exact hne' htop.symm
  exact ⟨hdeg, hne, q, hq1, hq2, htop⟩

theorem hilbertPoly_succ_deg_and_top {p : Polynomial ℚ} {d : ℕ}
    (hne : Polynomial.hilbertPoly p (d + 1) ≠ 0) :
    Polynomial.hilbertPoly p (d + 2) ≠ 0 ∧
      (Polynomial.hilbertPoly p (d + 2)).natDegree =
        (Polynomial.hilbertPoly p (d + 1)).natDegree + 1 ∧
      (((Polynomial.hilbertPoly p (d + 2)).natDegree.factorial : ℚ) *
          (Polynomial.hilbertPoly p (d + 2)).leadingCoeff) =
        (((Polynomial.hilbertPoly p (d + 1)).natDegree.factorial : ℚ) *
          (Polynomial.hilbertPoly p (d + 1)).leadingCoeff) := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne (Polynomial.hilbertPoly_zero_left _)
  have hr : p.rootMultiplicity 1 < d + 1 := by
    by_contra h
    exact hne (Polynomial.hilbertPoly_eq_zero_of_le_rootMultiplicity_one (not_lt.mp h))
  have hr' : p.rootMultiplicity 1 < d + 2 := Nat.lt_succ_of_lt hr
  obtain ⟨hdeg1, _, q1, hq1_eq, _, htop1⟩ := hilbertPoly_natDegree_and_top_coeff hp hr
  obtain ⟨hdeg2, hne2, q2, hq2_eq, _, htop2⟩ := hilbertPoly_natDegree_and_top_coeff hp hr'
  have hq_eq : q1 = q2 := by
    have hmul : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ p.rootMultiplicity 1 * q1 =
        (Polynomial.X - Polynomial.C (1 : ℚ)) ^ p.rootMultiplicity 1 * q2 :=
      hq1_eq.symm.trans hq2_eq
    exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)) hmul
  refine ⟨hne2, by rw [hdeg2, hdeg1]; omega, ?_⟩
  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg1, hdeg2, htop1, htop2, hq_eq]

theorem hilbertPoly_X_pow_mul_deg_and_top {p : Polynomial ℚ} {d : ℕ} (a : ℕ)
    (hne : Polynomial.hilbertPoly p (d + 1) ≠ 0) :
    Polynomial.hilbertPoly (Polynomial.X ^ a * p) (d + 1) ≠ 0 ∧
      (Polynomial.hilbertPoly (Polynomial.X ^ a * p) (d + 1)).natDegree =
        (Polynomial.hilbertPoly p (d + 1)).natDegree ∧
      (((Polynomial.hilbertPoly (Polynomial.X ^ a * p) (d + 1)).natDegree.factorial : ℚ) *
          (Polynomial.hilbertPoly (Polynomial.X ^ a * p) (d + 1)).leadingCoeff) =
        (((Polynomial.hilbertPoly p (d + 1)).natDegree.factorial : ℚ) *
          (Polynomial.hilbertPoly p (d + 1)).leadingCoeff) := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne (Polynomial.hilbertPoly_zero_left _)
  have hXa_ne : (Polynomial.X : Polynomial ℚ) ^ a ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
  have hXp_ne : Polynomial.X ^ a * p ≠ 0 := mul_ne_zero hXa_ne hp
  have hrm_Xa : ((Polynomial.X : Polynomial ℚ) ^ a).rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp)
  have hrm : (Polynomial.X ^ a * p).rootMultiplicity 1 = p.rootMultiplicity 1 := by
    rw [Polynomial.rootMultiplicity_mul hXp_ne, hrm_Xa, zero_add]
  have hr : p.rootMultiplicity 1 < d + 1 := by
    by_contra h
    exact hne (Polynomial.hilbertPoly_eq_zero_of_le_rootMultiplicity_one (not_lt.mp h))
  have hr' : (Polynomial.X ^ a * p).rootMultiplicity 1 < d + 1 := hrm ▸ hr
  obtain ⟨hdeg1, _, q1, hq1_eq, _, htop1⟩ := hilbertPoly_natDegree_and_top_coeff hp hr
  obtain ⟨hdeg2, hne2, q2, hq2_eq, _, htop2⟩ := hilbertPoly_natDegree_and_top_coeff hXp_ne hr'
  have hq_eq : Polynomial.X ^ a * q1 = q2 := by
    have hmul : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ p.rootMultiplicity 1 *
          (Polynomial.X ^ a * q1) =
        (Polynomial.X - Polynomial.C (1 : ℚ)) ^ p.rootMultiplicity 1 * q2 := by
      calc
        _ = Polynomial.X ^ a *
            ((Polynomial.X - Polynomial.C (1 : ℚ)) ^ p.rootMultiplicity 1 * q1) := by ring
        _ = Polynomial.X ^ a * p := by rw [← hq1_eq]
        _ = (Polynomial.X - Polynomial.C (1 : ℚ)) ^
              (Polynomial.X ^ a * p).rootMultiplicity 1 * q2 := hq2_eq
        _ = (Polynomial.X - Polynomial.C (1 : ℚ)) ^ p.rootMultiplicity 1 * q2 := by rw [hrm]
    exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)) hmul
  refine ⟨hne2, by rw [hdeg2, hdeg1, hrm], ?_⟩
  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg1, hdeg2, htop1, htop2, hrm, ← hq_eq]
  simp

theorem hilbertPoly_X_pow_mul_coeff_eq_of_ge {p : Polynomial ℚ} {d D : ℕ} (a : ℕ)
    (hD : (Polynomial.hilbertPoly p (d + 1)).natDegree ≤ D) :
    (Polynomial.hilbertPoly (Polynomial.X ^ a * p) (d + 1)).coeff D =
      (Polynomial.hilbertPoly p (d + 1)).coeff D := by
  by_cases h0 : Polynomial.hilbertPoly p (d + 1) = 0
  · have h0' : Polynomial.hilbertPoly (Polynomial.X ^ a * p) (d + 1) = 0 := by
      by_cases hp : p = 0
      · simp [hp, Polynomial.hilbertPoly_zero_left]
      · have hle : d + 1 ≤ p.rootMultiplicity 1 := by
          by_contra hlt
          exact (hilbertPoly_natDegree_and_top_coeff hp (not_le.mp hlt)).2.1 h0
        have hXa_ne : (Polynomial.X : Polynomial ℚ) ^ a ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
        have hrm_Xa : ((Polynomial.X : Polynomial ℚ) ^ a).rootMultiplicity 1 = 0 :=
          Polynomial.rootMultiplicity_eq_zero (by simp)
        have hrm : (Polynomial.X ^ a * p).rootMultiplicity 1 = p.rootMultiplicity 1 := by
          rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hXa_ne hp), hrm_Xa, zero_add]
        exact Polynomial.hilbertPoly_eq_zero_of_le_rootMultiplicity_one (hrm ▸ hle)
    rw [h0, h0']
  · obtain ⟨_, hdeg, htop⟩ := hilbertPoly_X_pow_mul_deg_and_top a h0
    rcases eq_or_lt_of_le hD with rfl | hlt
    · have hfac : ((Polynomial.hilbertPoly p (d + 1)).natDegree.factorial : ℚ) ≠ 0 := by positivity
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg] at htop
      exact mul_left_cancel₀ hfac htop
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hlt)]

end PolynomialHelpers

section HilbertSeriesDefs

/-- The Hilbert series `∑_n dim_K (S / I)_n X^n ∈ ℚ⟦X⟧` of an ideal `I` in `MvPolynomial σ K`. -/
noncomputable def hilbSeries {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    (Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I n) : ℚ)

/-- The cumulative Hilbert–Samuel series `hilbSeries I * (1 - X)⁻¹ ∈ ℚ⟦X⟧`, whose `n`-th
coefficient is `∑_{k ≤ n} dim_K (S / I)_k`. -/
noncomputable def cumHilbSeries {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : PowerSeries ℚ :=
  hilbSeries I * (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)

/-- The `n`-th coefficient of `cumHilbSeries I` is the partial sum `∑_{k=0}^n dim_K (S / I)_k`. -/
theorem coeff_cumHilbSeries {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    PowerSeries.coeff n (cumHilbSeries I) =
      ∑ k ∈ Finset.range (n + 1),
        (Module.finrank K
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k) : ℚ) := by
  rw [cumHilbSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : PowerSeries.coeff (n - k) (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) = 1 := by
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    simp
  rw [h1, mul_one, hilbSeries, PowerSeries.coeff_mk]

/-- The cumulative Hilbert–Samuel polynomial `hsPoly I ∈ ℚ[X]` of a homogeneous ideal `I` in
`MvPolynomial σ K`, satisfying `(cumHilbSeries I).coeff n = (hsPoly I).eval n` for all `n ≫ 0`.
Its degree equals `dim(S / I)` (even when `dim(S / I) = 0`), and `(deg hsPoly I)!` times its
leading coefficient is the Hilbert–Samuel multiplicity `e(S / I)` (`alg-geom.tex:56-68`). -/
noncomputable def hsPoly {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Polynomial ℚ := by
  classical
  exact if h : ∃ hP : Polynomial ℚ, ∃ N : ℕ, ∀ n > N,
      PowerSeries.coeff n (cumHilbSeries I) = hP.eval (n : ℚ) then
    h.choose
  else 0

/-- **Hilbert–Samuel multiplicity** `e(S / I)` (`alg-geom.tex:60-68`):
for a proper homogeneous ideal `I` of `S = MvPolynomial σ K`, `hsMultiplicity I` is the positive
integer `(deg hsPoly I)! · leadingCoeff (hsPoly I)`. -/
noncomputable def hsMultiplicity {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : ℕ :=
  (((hsPoly I).natDegree.factorial : ℚ) * (hsPoly I).leadingCoeff).num.toNat

/-- Coefficient `n` of `hilbSeries I` is the `K`-dimension of the degree-`n` graded piece of
`S ⧸ I`. -/
theorem coeff_hilbSeries {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (n : ℕ) :
    PowerSeries.coeff n (hilbSeries I) =
      (Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I n) : ℚ) := by
  rw [hilbSeries, PowerSeries.coeff_mk]

/-- Explicit `PowerSeries.mk` formula for `hilbSeries I`. -/
theorem hilbSeries_eq_mk {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    hilbSeries I =
      PowerSeries.mk fun n ↦
        (Module.finrank K
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I n) : ℚ) := by
  ext n
  rw [coeff_hilbSeries, PowerSeries.coeff_mk]

/-- If `(deg hsPoly I)! · leadingCoeff (hsPoly I) = k` for a natural number `k`, then
`hsMultiplicity I = k`. -/
theorem hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {k : ℕ}
    (h : ((hsPoly I).natDegree.factorial : ℚ) * (hsPoly I).leadingCoeff = (k : ℚ)) :
    hsMultiplicity I = k := by
  rw [hsMultiplicity, h]
  simp

/-- Natural-number primary multiplicity `m(p)` of `p` in `I`, defaulting to `0` if `p` is not
prime so it can be summed cleanly over finsets of ideals. -/
noncomputable def primaryMultNat {R : Type*} [CommRing R] (I p : Ideal R) : ℕ := by
  classical
  exact if hp : p.IsPrime then
    have : p.IsPrime := hp
    (primaryMultiplicity I p).toNat
  else 0

theorem primaryMultNat_eq_toNat {R : Type*} [CommRing R] (I p : Ideal R) [hp : p.IsPrime] :
    primaryMultNat I p = (primaryMultiplicity I p).toNat := by
  simp [primaryMultNat, hp]

/-- Uniqueness of `hsPoly`: any rational polynomial eventually agreeing with `cumHilbSeries I`
equals `hsPoly I`. -/
theorem hsPoly_eq_of_eventually_eq {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {hP : Polynomial ℚ} {N : ℕ}
    (h : ∀ n > N, PowerSeries.coeff n (cumHilbSeries I) = hP.eval (n : ℚ)) :
    hsPoly I = hP := by
  classical
  have hex : ∃ Q : Polynomial ℚ, ∃ M : ℕ, ∀ n > M,
      PowerSeries.coeff n (cumHilbSeries I) = Q.eval (n : ℚ) := ⟨hP, N, h⟩
  simp only [hsPoly, hex, ↓reduceDIte]
  obtain ⟨M, hM⟩ := hex.choose_spec
  apply Polynomial.eq_of_infinite_eval_eq hex.choose hP
  apply ((Set.Ioi_infinite (max N M)).image Nat.cast_injective.injOn).mono
  rintro x ⟨n, hn, rfl⟩
  simp only [Set.mem_Ioi, max_lt_iff, Set.mem_ofPred_eq] at hn ⊢
  rw [← hM n hn.2, h n hn.1]

/-- If `hilbSeries I = p * invOneSubPow ℚ d`, then `hsPoly I = Polynomial.hilbertPoly p (d + 1)`
and `cumHilbSeries I` agrees with `hsPoly I` for all `n > p.natDegree`. -/
theorem hsPoly_eq_hilbertPoly_of_hilbSeries_eq {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {p : Polynomial ℚ} {d : ℕ}
    (hser : hilbSeries I = (p : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ d : PowerSeries ℚ)) :
    hsPoly I = Polynomial.hilbertPoly p (d + 1) ∧
      ∀ n > p.natDegree, PowerSeries.coeff n (cumHilbSeries I) = (hsPoly I).eval (n : ℚ) := by
  have hcum : cumHilbSeries I =
      (p : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d + 1) : PowerSeries ℚ) := by
    rw [cumHilbSeries, hser, mul_assoc, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  have hev : ∀ n > p.natDegree,
      PowerSeries.coeff n (cumHilbSeries I) = (Polynomial.hilbertPoly p (d + 1)).eval (n : ℚ) := by
    intro n hn
    rw [hcum]
    exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (d + 1) hn
  have heq : hsPoly I = Polynomial.hilbertPoly p (d + 1) := hsPoly_eq_of_eventually_eq hev
  exact ⟨heq, heq ▸ hev⟩

/-- The Hilbert series of `⊥` in `MvPolynomial σ K` is `(1 - X)^(-card σ)`. -/
theorem hilbSeries_bot (σ K : Type*) [Field K] [Fintype σ] :
    hilbSeries (⊥ : Ideal (MvPolynomial σ K)) =
      (PowerSeries.invOneSubPow ℚ (Fintype.card σ) : PowerSeries ℚ) := by
  rw [hilbSeries]
  have hcoeff : ∀ n,
      (Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) ⊥ n) : ℚ) =
      ((Fintype.card σ).multichoose n : ℚ) := by
    intro n
    rw [TauCeti.GradedAlgebra.finrank_quotientPiece_bot,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
  simp_rw [hcoeff]
  cases hN : Fintype.card σ with
  | zero =>
    ext n
    cases n <;> simp [PowerSeries.invOneSubPow_zero]
  | succ r =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    ext n
    simp only [PowerSeries.coeff_mk, Nat.multichoose_eq]
    congr 1
    rw [Nat.succ_add_sub_one, Nat.choose_symm_add]

/-- The Hilbert series of `MvPolynomial σ K` itself (`n ↦ dim_K S_n`) is `(1 - X)^(-card σ)`. -/
theorem mk_finrank_homogeneousSubmodule_eq_invOneSubPow (σ K : Type*) [Field K] [Fintype σ] :
    PowerSeries.mk (fun n ↦ (Module.finrank K (homogeneousSubmodule σ K n) : ℚ)) =
      (PowerSeries.invOneSubPow ℚ (Fintype.card σ) : PowerSeries ℚ) := by
  rw [← hilbSeries_bot σ K, hilbSeries_eq_mk]
  ext n
  simp [TauCeti.GradedAlgebra.finrank_quotientPiece_bot]

/-- The Hilbert series of `⊤` is `0`, hence `hsPoly ⊤ = 0` and `hsMultiplicity ⊤ = 0`. -/
@[simp]
theorem hilbSeries_top (σ K : Type*) [Field K] :
    hilbSeries (⊤ : Ideal (MvPolynomial σ K)) = 0 := by
  ext n
  rw [hilbSeries, PowerSeries.coeff_mk, map_zero]
  have hbot : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) ⊤ n = ⊥ :=
    (TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff _ _).mpr fun _ _ ↦ trivial
  simp [hbot]

@[simp]
theorem hsPoly_top (σ K : Type*) [Field K] :
    hsPoly (⊤ : Ideal (MvPolynomial σ K)) = 0 :=
  hsPoly_eq_of_eventually_eq (N := 0) fun n _ ↦ by simp [cumHilbSeries]

@[simp]
theorem hsMultiplicity_top (σ K : Type*) [Field K] :
    hsMultiplicity (⊤ : Ideal (MvPolynomial σ K)) = 0 := by
  simp [hsMultiplicity]

end HilbertSeriesDefs

section GradedExactSequences

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The colon of a homogeneous ideal by a homogeneous element is homogeneous. -/
theorem isHomogeneous_colon_singleton {σ K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {g : MvPolynomial σ K} {dg : ℕ} (hg : g.IsHomogeneous dg) :
    (I.colon ({g} : Set (MvPolynomial σ K))).IsHomogeneous (homogeneousSubmodule σ K) := by
  intro i x hx
  have hkey : (GradedRing.proj (homogeneousSubmodule σ K) i x : MvPolynomial σ K) =
      homogeneousComponent i x :=
    MvPolynomial.decomposition.decompose'_apply x i
  change (GradedRing.proj (homogeneousSubmodule σ K) i x : MvPolynomial σ K) ∈ I.colon {g}
  rw [hkey, Submodule.mem_colon_singleton, smul_eq_mul]
  have hxg : x * g ∈ I := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    simpa [mul_comm] using hx
  have hcomp_I : homogeneousComponent (i + dg) (x * g) ∈ I := by
    have hproj : (GradedRing.proj (homogeneousSubmodule σ K) (i + dg) (x * g) :
        MvPolynomial σ K) ∈ I := hI (i + dg) hxg
    have hkey2 : (GradedRing.proj (homogeneousSubmodule σ K) (i + dg) (x * g) :
        MvPolynomial σ K) = homogeneousComponent (i + dg) (x * g) :=
      MvPolynomial.decomposition.decompose'_apply (x * g) (i + dg)
    rwa [hkey2] at hproj
  have hmul_comp := hg.homogeneousComponent_mul_right x (i + dg)
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hmul_comp
  rw [← hmul_comp]
  exact hcomp_I

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Exact-sequence Hilbert series identity for a homogeneous ideal `I` and homogeneous `g` of
degree `dg`: `hilbSeries I = hilbSeries (I ⊔ (g)) + X^dg * hilbSeries (I : g)`. -/
theorem hilbSeries_eq_add_X_pow_mul_colon {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {g : MvPolynomial σ K} {dg : ℕ} (hg : g.IsHomogeneous dg) :
    hilbSeries I =
      hilbSeries (I ⊔ Ideal.span ({g} : Set (MvPolynomial σ K))) +
        PowerSeries.X ^ dg * hilbSeries (I.colon ({g} : Set (MvPolynomial σ K))) := by
  let P : Ideal (MvPolynomial σ K) := I.colon ({g} : Set (MvPolynomial σ K))
  let J : Ideal (MvPolynomial σ K) := I ⊔ Ideal.span ({g} : Set (MvPolynomial σ K))
  change hilbSeries I = hilbSeries J + PowerSeries.X ^ dg * hilbSeries P
  ext n
  rw [map_add, hilbSeries, hilbSeries, hilbSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    mul_comm (PowerSeries.X ^ dg), PowerSeries.coeff_mul_X_pow']
  have hleIJ : I ≤ J := le_sup_left
  let πMap (k : ℕ) :
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k →ₗ[K]
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) J k :=
    ((Ideal.Quotient.factorₐ K hleIJ).toLinearMap.domRestrict _).codRestrict _ fun x ↦ by
      obtain ⟨y, hy, hyx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp x.2
      exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨y, hy, by
        rw [LinearMap.domRestrict_apply, ← hyx]; rfl⟩
  have hpi_surj (k : ℕ) : Function.Surjective (πMap k) := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
    exact ⟨⟨Ideal.Quotient.mk I y, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hy⟩,
      Subtype.ext rfl⟩
  split_ifs with hdn
  · rw [PowerSeries.coeff_mk]
    let mulG : MvPolynomial σ K ⧸ P →ₗ[K] MvPolynomial σ K ⧸ I :=
      Submodule.liftQ (P.restrictScalars K)
        ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (LinearMap.mulRight K g))
        (fun x hx ↦ by
          change Ideal.Quotient.mk I (x * g) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hx' : x ∈ P := hx
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx'
          simpa [mul_comm] using hx')
    have hmulG_apply (x : MvPolynomial σ K) :
        mulG (Ideal.Quotient.mk P x) = Ideal.Quotient.mk I (x * g) := rfl
    have hmulG_inj : Function.Injective mulG := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Submodule.mem_colon_singleton, smul_eq_mul, ← Ideal.Quotient.eq_zero_iff_mem,
        sub_mul, map_sub, sub_eq_zero]
      rw [hmulG_apply, hmulG_apply] at hxy
      exact hxy
    let ι : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P (n - dg) →ₗ[K]
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I n :=
      (mulG.domRestrict _).codRestrict _ fun x ↦ by
        obtain ⟨y, hy, hyx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp x.2
        have hy' : y.IsHomogeneous (n - dg) := hy
        have hmem : y * g ∈ homogeneousSubmodule σ K n := by
          have h := hy'.mul hg
          rwa [Nat.sub_add_cancel hdn] at h
        refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨y * g, hmem, ?_⟩
        rw [LinearMap.domRestrict_apply, ← hyx, hmulG_apply]
    have hι_inj : Function.Injective ι := fun x y hxy ↦
      Subtype.ext (hmulG_inj (congrArg Subtype.val hxy))
    have hker : LinearMap.ker (πMap n) = LinearMap.range ι := by
      ext ⟨z, hz⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
        have hyJ : y ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)
        rw [Submodule.mem_sup] at hyJ
        obtain ⟨u, huI, v, hvG, huv⟩ := hyJ
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hvG
        have hy_hom : y.IsHomogeneous n := hy
        have hu_comp : homogeneousComponent n u ∈ I := by
          have hproj : (GradedRing.proj (homogeneousSubmodule σ K) n u : MvPolynomial σ K) ∈ I :=
            hI n huI
          have hkey : (GradedRing.proj (homogeneousSubmodule σ K) n u : MvPolynomial σ K) =
              homogeneousComponent n u :=
            MvPolynomial.decomposition.decompose'_apply u n
          rwa [hkey] at hproj
        have hcomp_eq : y = homogeneousComponent n u + homogeneousComponent (n - dg) a * g := by
          have h := congrArg (homogeneousComponent n) huv
          rw [homogeneousComponent_eq_self hy_hom, map_add, ha, mul_comm g a,
            hg.homogeneousComponent_mul_right a n] at h
          simp only [hdn, ↓reduceIte] at h
          exact h.symm
        refine ⟨⟨Ideal.Quotient.mk P (homogeneousComponent (n - dg) a),
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            (homogeneousComponent_isHomogeneous (n - dg) a)⟩, Subtype.ext ?_⟩
        change Ideal.Quotient.mk I (homogeneousComponent (n - dg) a * g) = Ideal.Quotient.mk I y
        rw [hcomp_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu_comp, zero_add]
      · rintro ⟨⟨w, hw⟩, hEq⟩
        obtain ⟨a, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hw
        have hval : Ideal.Quotient.mk I (a * g) = z := congrArg Subtype.val hEq
        apply Subtype.ext
        change Ideal.Quotient.factor hleIJ z = 0
        rw [← hval, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, mul_comm a g⟩)
    have hfin := LinearMap.finrank_range_add_finrank_ker (πMap n)
    rw [LinearMap.range_eq_top.mpr (hpi_surj n), finrank_top, hker,
      LinearMap.finrank_range_of_inj hι_inj] at hfin
    exact_mod_cast hfin.symm
  · rw [add_zero]
    have hπ_inj : Function.Injective (πMap n) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨z, hz⟩ h0
      obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
      have hyJ : y ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)
      rw [Submodule.mem_sup] at hyJ
      obtain ⟨u, huI, v, hvG, huv⟩ := hyJ
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hvG
      have hy_hom : y.IsHomogeneous n := hy
      have hu_comp : homogeneousComponent n u ∈ I := by
        have hproj : (GradedRing.proj (homogeneousSubmodule σ K) n u : MvPolynomial σ K) ∈ I :=
          hI n huI
        have hkey : (GradedRing.proj (homogeneousSubmodule σ K) n u : MvPolynomial σ K) =
            homogeneousComponent n u :=
          MvPolynomial.decomposition.decompose'_apply u n
        rwa [hkey] at hproj
      have hcomp_eq : y = homogeneousComponent n u := by
        have h := congrArg (homogeneousComponent n) huv
        rw [homogeneousComponent_eq_self hy_hom, map_add, ha, mul_comm g a,
          hg.homogeneousComponent_mul_right a n] at h
        simp only [hdn, ↓reduceIte, add_zero] at h
        exact h.symm
      apply Subtype.ext
      change Ideal.Quotient.mk I y = 0
      rw [hcomp_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu_comp
    exact congrArg (Nat.cast (R :=
      ℚ)) (LinearEquiv.ofBijective (πMap n) ⟨hπ_inj, hpi_surj n⟩).finrank_eq

/-- Krull dimension of a quotient `R ⧸ I` is the supremum of `ringKrullDim (R ⧸ p)` over minimal
primes `p ∈ I.minimalPrimes`. -/
theorem ringKrullDim_quotient_eq_iSup_minimalPrimes {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ⨆ p ∈ I.minimalPrimes, ringKrullDim (R ⧸ p) := by
  apply le_antisymm
  · rw [ringKrullDim_quotient]
    refine iSup_le fun l ↦ ?_
    have hI_le : I ≤ l.head.1.asIdeal := l.head.2
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hI_le
    let l' : LTSeries (PrimeSpectrum.zeroLocus (R := R) (p : Set R)) :=
      .mk l.length (fun i ↦ ⟨(l i).1,
        fun x hx ↦ (l.strictMono.monotone (Fin.zero_le i)) (hp_le hx)⟩)
        (fun _ _ hij ↦ l.strictMono hij)
    exact (Order.LTSeries.length_le_krullDim l').trans
      ((ringKrullDim_quotient p).symm.le.trans
        (le_iSup₂ (f := fun q (_ : q ∈ I.minimalPrimes) ↦ ringKrullDim (R ⧸ q)) p hp_min))
  · exact iSup₂_le fun p hp ↦
      ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp.1.2)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every proper homogeneous ideal of `MvPolynomial σ K` lies in `ker constantCoeff`. -/
theorem le_ker_constantCoeff_of_isHomogeneous {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hne : I ≠ ⊤) :
    I ≤ RingHom.ker MvPolynomial.constantCoeff := by
  intro f hf
  have h0 : (GradedRing.proj (homogeneousSubmodule σ K) 0 f : MvPolynomial σ K) ∈ I := hI 0 hf
  have hkey : (GradedRing.proj (homogeneousSubmodule σ K) 0 f : MvPolynomial σ K) =
      homogeneousComponent 0 f :=
    MvPolynomial.decomposition.decompose'_apply f 0
  rw [hkey, homogeneousComponent_zero] at h0
  by_contra hne0
  apply hne
  rw [Ideal.eq_top_iff_one]
  have h1 : C (constantCoeff f)⁻¹ * C (constantCoeff f) = (1 : MvPolynomial σ K) := by
    rw [← map_mul, inv_mul_cancel₀ hne0, map_one]
  exact h1 ▸ I.mul_mem_left _ h0

/-- The irrelevant ideal `(X i | i : σ)` equals `ker constantCoeff` in `MvPolynomial σ K`. -/
theorem span_range_X_eq_ker_constantCoeff (σ K : Type*) [CommRing K] :
    Ideal.span (Set.range (X : σ → MvPolynomial σ K)) = RingHom.ker MvPolynomial.constantCoeff := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hsub : f = f - C (constantCoeff f) := by simp [hf]
    rw [hsub]
    clear hf hsub
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have : p + q - C (constantCoeff (p + q)) =
          (p - C (constantCoeff p)) + (q - C (constantCoeff q)) := by
        simp; ring
      rw [this]
      exact Ideal.add_mem _ hp hq
    | mul_X p i _ =>
      simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)

/-- Every prime ideal containing `I` contains either `I ⊔ (g)` or `I.colon {g}`, so
`dim (R ⧸ I) = max (dim (R ⧸ (I ⊔ (g)))) (dim (R ⧸ (I : g)))`. -/
theorem ringKrullDim_quotient_eq_sup_colon {R : Type*} [CommRing R] (I : Ideal R) (g : R) :
    ringKrullDim (R ⧸ I) =
      max (ringKrullDim (R ⧸ (I ⊔ Ideal.span {g}))) (ringKrullDim (R ⧸ I.colon {g})) := by
  set J := I ⊔ Ideal.span ({g} : Set R)
  set P := I.colon ({g} : Set R)
  have hle_J : I ≤ J := le_sup_left
  have hle_P : I ≤ P := fun x hx ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact I.mul_mem_right g hx
  apply le_antisymm
  · rw [ringKrullDim_quotient_eq_iSup_minimalPrimes]
    refine iSup₂_le fun Q hQ ↦ ?_
    have hQp : Q.IsPrime := hQ.1.1
    by_cases hgQ : g ∈ Q
    · have hJQ : J ≤ Q := sup_le hQ.1.2 ((Ideal.span_singleton_le_iff_mem Q).mpr hgQ)
      exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJQ)).trans
        (le_max_left _ _)
    · have hPQ : P ≤ Q := fun r hr ↦ by
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
        exact (hQp.mem_or_mem (hQ.1.2 hr)).resolve_right hgQ
      exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hPQ)).trans
        (le_max_right _ _)
  · exact max_le
      (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle_J))
      (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle_P))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- In `S = MvPolynomial σ K` (`[Field K] [Finite σ]`), for a homogeneous prime ideal `P` and
variable `X i ∉ P`, `dim(S / (P ⊔ (X i))) + 1 = dim(S / P)`. -/
theorem ringKrullDim_quotient_sup_X_add_one {σ K : Type*} [Field K] [Finite σ]
    {P : Ideal (MvPolynomial σ K)} [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ K)) {i : σ} (hXi : X i ∉ P) :
    ringKrullDim (MvPolynomial σ K ⧸ (P ⊔ Ideal.span {X i})) + 1 =
      ringKrullDim (MvPolynomial σ K ⧸ P) := by
  let S := MvPolynomial σ K
  let A := S ⧸ P
  let a : A := Ideal.Quotient.mk P (X i)
  have ha0 : a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hXi
  have hP_le : P ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K)) :=
    le_ker_constantCoeff_of_isHomogeneous hP Ideal.IsPrime.ne_top'
  let m : Ideal A :=
    (RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K))).map (Ideal.Quotient.mk P)
  have hm_max : m.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hsurj : Function.Surjective (MvPolynomial.constantCoeff (σ := σ) (R := K)) :=
      fun c ↦ ⟨C c, by simp⟩
    let e1 : (S ⧸ RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K))) ≃+* K :=
      RingHom.quotientKerEquivOfSurjective hsurj
    let e2 : (A ⧸ m) ≃+* (S ⧸ RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K))) :=
      DoubleQuot.quotQuotEquivQuotOfLE hP_le
    exact (e2.trans e1).isField (Field.toIsField K)
  have ha_m : a ∈ m := Ideal.mem_map_of_mem _ (by simp)
  have hm_ht : (m.height : WithBot ℕ∞) = ringKrullDim A :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K m
  have hdim_A : ringKrullDim (A ⧸ Ideal.span ({a} : Set A)) + 1 = ringKrullDim A :=
    Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha0) hm_ht ha_m
  have hmap : Ideal.span ({a} : Set A) =
    (Ideal.span ({X i} : Set S)).map (Ideal.Quotient.mk P) := by
    rw [Ideal.map_span, Set.image_singleton]
  have heq : ringKrullDim (S ⧸ (P ⊔ Ideal.span {X i})) =
      ringKrullDim (A ⧸ Ideal.span ({a} : Set A)) := by
    rw [hmap]
    exact (ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotSup P (Ideal.span {X i}))).symm
  rw [heq, hdim_A]

end GradedExactSequences

end Papers.arxiv_2203_05532
