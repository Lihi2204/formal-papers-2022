module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Lili Liao, Huajun Lu, Chi
   Zhang, "Harrison center and products of sums of powers", arXiv:2210.03401 (v1),
   https://arxiv.org/abs/2210.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HarrisonCenter.LinearSubst

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Algebraic Preliminaries for Products of Sums of Powers (`arXiv:2210.03401v1`)

Algebraic and linear-algebraic preliminaries supporting the nonexistence theorems for products of
sums of powers in Section 3 of `arXiv:2210.03401v1` (`main.tex`):

1. **Nonvanishing and absence of `d`-th roots**: `∑ i : Fin r, X i ^ d` is nonzero for `1 ≤ r`,
   `1 ≤ d` and admits no `d`-th root in `MvPolynomial (Fin r) k` or its fraction field when
   `2 < d`, `1 < r`, and `ringChar k = 0 ∨ d < ringChar k`; plus rigid monomial identification
   `C s * X j ^ d = z ^ d`.
2. **Degree-1 homogeneous representation and basis extraction**: characterization of degree-1
   homogeneous polynomials as `MvPolynomial.linearForm`, nondegeneracy and gradient surjectivity for
   `C s * ∑ i, X i ^ d = ∑ k, z k ^ d`, `GL(n, F)` normal form when `m = n`, and
   permutation-plus-`GL(n, F)` normal form when `m = n + 1`.
3. **Linear independence of `(d - 2)`-th powers**: linear independence of
   `[X i ^ (d - 2), X j ^ (d - 2), linearForm a ^ (d - 2)]` for `(n, d) ≠ (2, 3)` and failure at
   `(n, d) = (2, 3)`.
4. **Inhomogeneous reductions and cubic counterexample**: reduction to degree-1 homogeneous
   components under vanishing constant coefficients or affine-linear degree (`totalDegree ≤ 1`),
   automatic vanishing of constant coefficients in even degree over ordered fields, and an explicit
   inhomogeneous cubic solution for `(r, n, d) = (4, 4, 3)` over `ℚ(x)`.

## Main declarations

- `Papers.arxiv_2210_03401.sum_X_pow_ne_zero`,
  `Papers.arxiv_2210_03401.algebraMap_sum_X_pow_ne_zero`,
  `Papers.arxiv_2210_03401.not_exists_pow_eq_sum_X_pow`,
  `Papers.arxiv_2210_03401.not_exists_pow_eq_algebraMap_sum_X_pow`,
  `Papers.arxiv_2210_03401.exists_eq_C_mul_X_of_C_mul_X_pow_eq_pow`
- `Papers.arxiv_2210_03401.exists_eq_linearForm_of_isHomogeneous_one`,
  `Papers.arxiv_2210_03401.isNondegenerateForm_of_sum_pow_eq`,
  `Papers.arxiv_2210_03401.forall_ne_zero_exists_eval_ne_zero`,
  `Papers.arxiv_2210_03401.exists_gl_eq_linearSubst_X_of_sum_pow_eq`,
  `Papers.arxiv_2210_03401.exists_perm_gl_of_sum_pow_eq_succ`
- `Papers.arxiv_2210_03401.linearIndependent_pow_sub_two_of_ne_two_three`,
  `Papers.arxiv_2210_03401.not_linearIndependent_pow_sub_two_fin_two_deg_three`
- `Papers.arxiv_2210_03401.sum_homogeneousComponent_one_pow_eq_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2210_03401.sum_homogeneousComponent_one_pow_eq_of_totalDegree_le_one`,
  `Papers.arxiv_2210_03401.constantCoeff_eq_zero_of_sum_pow_eq_of_even`,
  `Papers.arxiv_2210_03401.exists_inhomogeneous_sum_cubes_mul_sum_cubes_rat`

## Source correspondence

`main.tex` (`arXiv:2210.03401v1`, Section 3):
- Theorem 3.1: `Papers.arxiv_2210_03401.sum_X_pow_ne_zero`,
  `Papers.arxiv_2210_03401.algebraMap_sum_X_pow_ne_zero`,
  `Papers.arxiv_2210_03401.not_exists_pow_eq_sum_X_pow`,
  `Papers.arxiv_2210_03401.not_exists_pow_eq_algebraMap_sum_X_pow`,
  `Papers.arxiv_2210_03401.exists_eq_C_mul_X_of_C_mul_X_pow_eq_pow`,
  `Papers.arxiv_2210_03401.exists_gl_eq_linearSubst_X_of_sum_pow_eq`.
- Theorem 3.3 and Remark 3.4:
  `Papers.arxiv_2210_03401.exists_perm_gl_of_sum_pow_eq_succ`,
  `Papers.arxiv_2210_03401.linearIndependent_pow_sub_two_of_ne_two_three`,
  `Papers.arxiv_2210_03401.not_linearIndependent_pow_sub_two_fin_two_deg_three`.
- Remarks 3.2 and 3.6 (following Theorem 3.1 and Corollary 3.5; see `README.md` for details on
  inhomogeneous polynomial scope):
  `Papers.arxiv_2210_03401.sum_homogeneousComponent_one_pow_eq_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2210_03401.sum_homogeneousComponent_one_pow_eq_of_totalDegree_le_one`,
  `Papers.arxiv_2210_03401.constantCoeff_eq_zero_of_sum_pow_eq_of_even`,
  `Papers.arxiv_2210_03401.exists_inhomogeneous_sum_cubes_mul_sum_cubes_rat`.
-/

public section

namespace Papers.arxiv_2210_03401

open MvPolynomial
open scoped Matrix

private lemma natCast_ne_zero_of_ringChar {k : Type*} [Field k] {d m : ℕ}
    (hchar : ringChar k = 0 ∨ d < ringChar k) (hm₁ : 1 ≤ m) (hmd : m ≤ d) : (m : k) ≠ 0 := by
  intro hm0
  have hdvd : ringChar k ∣ m := (CharP.cast_eq_zero_iff k (ringChar k) m).mp hm0
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd; omega
  · have hle : ringChar k ≤ m := Nat.le_of_dvd (by omega) hdvd; omega

/-! ### 1. Nonvanishing and Absence of `d`-th Roots -/

section SumPowersRoots

private lemma coeff_C_mul_X_add_C_pow {R : Type*} [CommSemiring R] (a b : R) (d j : ℕ)
    (hj : j ≤ d) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ d).coeff j =
      a ^ j * b ^ (d - j) * (d.choose j : R) := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single j]
  · have hterm :
        (Polynomial.C a * Polynomial.X) ^ j * Polynomial.C b ^ (d - j) *
            (d.choose j : Polynomial R) =
          Polynomial.C (a ^ j * b ^ (d - j) * (d.choose j : R)) * Polynomial.X ^ j := by
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        map_mul, map_mul]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro m _ hmj
    have hterm :
        (Polynomial.C a * Polynomial.X) ^ m * Polynomial.C b ^ (d - m) *
            (d.choose m : Polynomial R) =
          Polynomial.C (a ^ m * b ^ (d - m) * (d.choose m : R)) * Polynomial.X ^ m := by
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        map_mul, map_mul]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hmj)]
  · intro hjmem
    exact False.elim (hjmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- For `1 ≤ r` and `1 ≤ d`, the power sum `∑ i : Fin r, X i ^ d` is nonzero. -/
theorem sum_X_pow_ne_zero {k : Type*} [Field k] {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (∑ i : Fin r, (X i : MvPolynomial (Fin r) k) ^ d) ≠ 0 := by
  intro h0
  let i₀ : Fin r := ⟨0, hr⟩
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) k ↦ p.coeff (Finsupp.single i₀ d)) h0
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hsum : ∑ i : Fin r, ((X i : MvPolynomial (Fin r) k) ^ d).coeff (Finsupp.single i₀ d) =
      1 := by
    rw [Finset.sum_eq_single i₀]
    · rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
    · intro i _ hi
      rw [X_pow_eq_monomial, coeff_monomial]
      have hne : Finsupp.single i d ≠ Finsupp.single i₀ d := fun heq ↦
        hi ((Finsupp.single_left_inj (by omega : d ≠ 0)).mp heq)
      exact ite_eq_right hne
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
  rw [hsum] at hcoeff
  exact one_ne_zero hcoeff

/-- Over a field `k`, for `1 ≤ r` and `1 ≤ d`, the image of `∑ i : Fin r, X i ^ d` in
`FractionRing (MvPolynomial (Fin r) k)` is nonzero. -/
theorem algebraMap_sum_X_pow_ne_zero {k : Type*} [Field k] {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
      (∑ i : Fin r, X i ^ d) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin r) k)
    (FractionRing (MvPolynomial (Fin r) k)))]
  exact sum_X_pow_ne_zero hr hd

/-- When `2 < d`, `1 < r`, and `ringChar k = 0 ∨ d < ringChar k`, the power sum
`∑ i : Fin r, X i ^ d` has no `d`-th root in `MvPolynomial (Fin r) k`. -/
theorem not_exists_pow_eq_sum_X_pow {k : Type*} [Field k] {d r : ℕ} (hd : 2 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) (hr : 1 < r) :
    ¬ ∃ p : MvPolynomial (Fin r) k, p ^ d = ∑ i : Fin r, X i ^ d := by
  rintro ⟨p, hp⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, hr⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let v : Fin r → Polynomial k :=
    fun i ↦ if i.1 = 0 then Polynomial.X else if i.1 = 1 then 1 else 0
  let q : Polynomial k := aeval v p
  have hqd : q ^ d = Polynomial.X ^ d + 1 := by
    have h := congrArg (aeval v) hp
    rw [map_pow, map_sum] at h
    have hrhs : ∑ i : Fin r, aeval v ((X i : MvPolynomial (Fin r) k) ^ d) =
        Polynomial.X ^ d + 1 := by
      simp_rw [map_pow, aeval_X]
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin r)))]
      · rw [Finset.sum_pair hi₀₁]
        simp [v, i₀, i₁, one_pow]
      · intro i _ hi
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : i.1 ≠ 0 := fun hv ↦ hi.1 (Fin.ext hv)
        have h1 : i.1 ≠ 1 := fun hv ↦ hi.2 (Fin.ext hv)
        simp [v, h0, h1, zero_pow (by omega : d ≠ 0)]
    exact h.trans hrhs
  have hdeg_rhs : (Polynomial.X ^ d + (1 : Polynomial k)).natDegree = d := by
    have hlt : (1 : Polynomial k).natDegree < (Polynomial.X ^ d : Polynomial k).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdeg_q : q.natDegree = 1 := by
    have hmul : d * q.natDegree = d := by
      have h1 := congrArg Polynomial.natDegree hqd
      rw [Polynomial.natDegree_pow, hdeg_rhs] at h1
      exact h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by simpa only [mul_one] using hmul)
  obtain ⟨a, b, hq_eq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg_q.le
  have hpow : (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ d = Polynomial.X ^ d + 1 := by
    rwa [← hq_eq]
  have ha : a ≠ 0 := by
    have hcd := congrArg (fun f : Polynomial k ↦ f.coeff d) hpow
    rw [coeff_C_mul_X_add_C_pow a b d d le_rfl, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_one, ite_eq_right (by omega : d ≠ 0), add_zero] at hcd
    intro ha0
    rw [ha0, zero_pow (by omega : d ≠ 0)] at hcd
    exact zero_ne_one hcd
  have hb : b ≠ 0 := by
    have hc0 := congrArg (fun f : Polynomial k ↦ f.coeff 0) hpow
    rw [coeff_C_mul_X_add_C_pow a b d 0 (Nat.zero_le d), pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : 0 ≠ d), zero_add, AddMonoidAlgebra.coeff_one_zero] at hc0
    intro hb0
    rw [hb0, zero_pow (by omega : d ≠ 0)] at hc0
    exact zero_ne_one hc0
  have hc1 := congrArg (fun f : Polynomial k ↦ f.coeff 1) hpow
  rw [coeff_C_mul_X_add_C_pow a b d 1 (by omega), pow_one, Nat.choose_one_right,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega : 1 ≠ d),
    Polynomial.coeff_one, ite_eq_right (by omega : 1 ≠ 0), add_zero] at hc1
  have hd_ne : (d : k) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) le_rfl
  exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero (d - 1) hb)) hd_ne hc1

/-- When `2 < d`, `1 < r`, and `ringChar k = 0 ∨ d < ringChar k`, the power sum
`∑ i : Fin r, X i ^ d` has no `d`-th root in `FractionRing (MvPolynomial (Fin r) k)`. -/
theorem not_exists_pow_eq_algebraMap_sum_X_pow {k : Type*} [Field k] {d r : ℕ} (hd : 2 < d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) (hr : 1 < r) :
    ¬ ∃ c : FractionRing (MvPolynomial (Fin r) k),
      c ^ d = algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))
        (∑ i : Fin r, X i ^ d) := by
  rintro ⟨c, hc⟩
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  have hint : IsIntegral R c := by
    refine ⟨Polynomial.X ^ d - Polynomial.C (∑ i : Fin r, X i ^ d),
      Polynomial.monic_X_pow_sub_C _ (by omega : d ≠ 0), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hc
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply not_exists_pow_eq_sum_X_pow hd hchar hr
  refine ⟨p, IsFractionRing.injective R K ?_⟩
  rw [map_pow, hp, hc]

/-- Over a field `F`, for `1 ≤ d`, if a degree-1 homogeneous polynomial `z` satisfies
`C s * X j ^ d = z ^ d`, then `z = C c * X j` and `s = c ^ d` for some `c : F`. -/
theorem exists_eq_C_mul_X_of_C_mul_X_pow_eq_pow {F : Type*} [Field F] {d n : ℕ} (hd : 1 ≤ d)
    {s : F} {j : Fin n} {z : MvPolynomial (Fin n) F} (hz : z.IsHomogeneous 1)
    (heq : C s * X j ^ d = z ^ d) :
    ∃ c : F, z = C c * X j ∧ s = c ^ d := by
  let v : Fin n → F := fun i ↦ z.coeff (Finsupp.single i 1)
  have hz_eq : z = linearForm v := by
    conv_lhs => rw [← homogeneousComponent_eq_self hz, homogeneousComponent_one_eq_sum]
    rw [linearForm_def]
    simp only [smul_eq_C_mul, v]
  have hv_zero : ∀ i : Fin n, i ≠ j → v i = 0 := by
    intro i hij
    let e : Fin n → F := Pi.single i (1 : F)
    have hev := congrArg (eval e) heq
    dsimp only [e] at hev
    rw [map_mul, map_pow, eval_C, eval_X, Pi.single_eq_of_ne hij.symm, zero_pow (by omega),
      mul_zero, map_pow, hz_eq, eval_linearForm] at hev
    have hsum : ∑ k : Fin n, v k * e k = v i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro k _ hki
        simp [e, Pi.single_eq_of_ne hki]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i))
    rw [hsum] at hev
    exact eq_zero_of_pow_eq_zero hev.symm
  have hz_j : z = C (v j) * X j := by
    rw [hz_eq, linearForm_def, Finset.sum_eq_single j]
    · intro i _ hij
      rw [hv_zero i hij, map_zero, zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
  have hs_eq : s = v j ^ d := by
    let ej : Fin n → F := Pi.single j (1 : F)
    have hev := congrArg (eval ej) heq
    dsimp only [ej] at hev
    rw [hz_j, map_mul, map_pow, eval_C, eval_X, Pi.single_eq_same, one_pow, mul_one,
      map_pow, map_mul, eval_C, eval_X, Pi.single_eq_same, mul_one] at hev
    exact hev
  exact ⟨v j, hz_j, hs_eq⟩

end SumPowersRoots

/-! ### 2. Degree-1 Homogeneous Forms and Basis Extraction -/

section BasisExtraction

/-- Over a commutative semiring in finitely many variables, a polynomial is homogeneous of degree
`1` if and only if it is a `linearForm`. -/
theorem exists_eq_linearForm_of_isHomogeneous_one {σ R : Type*} [CommSemiring R] [Fintype σ]
    {p : MvPolynomial σ R} :
    p.IsHomogeneous 1 ↔ ∃ v : σ → R, p = linearForm v := by
  refine ⟨fun hp ↦ ⟨fun i ↦ p.coeff (Finsupp.single i 1), ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  · conv_lhs => rw [← homogeneousComponent_eq_self hp, homogeneousComponent_one_eq_sum]
    rw [linearForm_def]
    simp only [smul_eq_C_mul]
  · rw [hv]
    exact isHomogeneous_linearForm v

/-- If `C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin m, z k ^ d` with `s ≠ 0`, `2 ≤ d`, and
`ringChar F = 0 ∨ d < ringChar F`, then `∑ k : Fin m, z k ^ d` is a nondegenerate form. -/
theorem isNondegenerateForm_of_sum_pow_eq {F : Type*} [Field F] {d n m : ℕ} (hd : 2 ≤ d)
    (hchar : ringChar F = 0 ∨ d < ringChar F) {s : F} (hs : s ≠ 0)
    {z : Fin m → MvPolynomial (Fin n) F}
    (heq : C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin m, z k ^ d) :
    (∑ k : Fin m, z k ^ d).IsNondegenerateForm := by
  rw [← heq, Finset.mul_sum]
  exact isNondegenerateForm_sum_C_mul_X_pow hd hchar (fun _ ↦ hs)

/-- Given `C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin m, z k ^ d` with `2 < d`,
`ringChar F = 0 ∨ d < ringChar F`, `s ≠ 0`, and each `z k` homogeneous of degree `1`, every nonzero
vector `u : Fin n → F` satisfies `eval u (z k) ≠ 0` for some `k : Fin m`. -/
theorem forall_ne_zero_exists_eval_ne_zero {F : Type*} [Field F] {d n m : ℕ} (hd : 2 < d)
    (hchar : ringChar F = 0 ∨ d < ringChar F) {s : F} (hs : s ≠ 0)
    {z : Fin m → MvPolynomial (Fin n) F} (hz : ∀ k, (z k).IsHomogeneous 1)
    (heq : C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin m, z k ^ d)
    {u : Fin n → F} (hu : u ≠ 0) :
    ∃ k : Fin m, eval u (z k) ≠ 0 := by
  classical
  let f : MvPolynomial (Fin n) F := ∑ k : Fin m, z k ^ d
  have hnd : f.IsNondegenerateForm :=
    isNondegenerateForm_of_sum_pow_eq (by omega) hchar hs heq
  have hf_hom : f.IsHomogeneous d := by
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    simpa only [one_mul] using (hz k).pow d
  have hli : LinearIndependent F (fun i : Fin n ↦ pderiv i f) :=
    (isNondegenerateForm_iff_linearIndependent_pderiv hchar hf_hom).mp hnd
  choose w hw using fun k ↦ exists_eq_linearForm_of_isHomogeneous_one.mp (hz k)
  by_contra! hzero
  have hcomb : ∑ i : Fin n, u i • pderiv i f = 0 := by
    have hpderiv : ∀ i : Fin n, pderiv i f =
        ∑ k : Fin m, C ((d : F) * w k i) * z k ^ (d - 1) := by
      intro i
      simp only [f, map_sum, pderiv_pow, hw, pderiv_linearForm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← C_eq_natCast, map_mul]
      ring
    simp_rw [hpderiv, smul_eq_C_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcoeff_sum : ∑ i : Fin n, C (u i) * (C ((d : F) * w k i) * z k ^ (d - 1)) =
        C ((d : F) * eval u (z k)) * z k ^ (d - 1) := by
      rw [hw k, eval_linearForm, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul]
      ring
    rw [hcoeff_sum, hzero k, mul_zero, map_zero, zero_mul]
  have hu0 : ∀ i : Fin n, u i = 0 := Fintype.linearIndependent_iff.mp hli u hcomb
  exact hu (funext hu0)

/-- When `m = n` in `C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin n, z k ^ d` (with `2 < d`,
`ringChar F = 0 ∨ d < ringChar F`, `s ≠ 0`, and each `z k` homogeneous of degree `1`), there exists
`P : Matrix.GeneralLinearGroup (Fin n) F` such that `z k = linearSubst P.1 (X k)` for all `k`. -/
theorem exists_gl_eq_linearSubst_X_of_sum_pow_eq {F : Type*} [Field F] {d n : ℕ} (hd : 2 < d)
    (hchar : ringChar F = 0 ∨ d < ringChar F) {s : F} (hs : s ≠ 0)
    {z : Fin n → MvPolynomial (Fin n) F} (hz : ∀ k, (z k).IsHomogeneous 1)
    (heq : C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin n, z k ^ d) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) F, ∀ k : Fin n, z k = linearSubst P.1 (X k) := by
  choose w hw using fun k ↦ exists_eq_linearForm_of_isHomogeneous_one.mp (hz k)
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun k j ↦ w k j
  have hinj : Function.Injective A.mulVec := by
    intro u₁ u₂ hu
    have hdiff : A *ᵥ (u₁ - u₂) = 0 := by
      rw [Matrix.mulVec_sub, hu, sub_self]
    suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
    by_contra hne
    obtain ⟨k, hk⟩ := forall_ne_zero_exists_eval_ne_zero hd hchar hs hz heq hne
    have hrow : eval (u₁ - u₂) (z k) = (A *ᵥ (u₁ - u₂)) k := by
      rw [hw k, eval_linearForm, Matrix.mulVec]
      rfl
    rw [hrow, hdiff, Pi.zero_apply] at hk
    exact hk rfl
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hunit.unit, fun k ↦ ?_⟩
  rw [linearSubst_X, hw k, linearForm_def]
  rfl

/-- When `m = n + 1` in `C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin (n + 1), z k ^ d` (with `2 < d`,
`ringChar F = 0 ∨ d < ringChar F`, `s ≠ 0`, and each `z k` homogeneous of degree `1`), there exist
`σ : Equiv.Perm (Fin (n + 1))`, `P : Matrix.GeneralLinearGroup (Fin n) F`, and `a : Fin n → F`
such that `z (σ (Fin.castSucc i)) = linearSubst P.1 (X i)` for all `i` and
`z (σ (Fin.last n)) = linearSubst P.1 (linearForm a)`. -/
theorem exists_perm_gl_of_sum_pow_eq_succ {F : Type*} [Field F] {d n : ℕ} (hd : 2 < d)
    (hchar : ringChar F = 0 ∨ d < ringChar F) {s : F} (hs : s ≠ 0)
    {z : Fin (n + 1) → MvPolynomial (Fin n) F} (hz : ∀ k, (z k).IsHomogeneous 1)
    (heq : C s * ∑ i : Fin n, X i ^ d = ∑ k : Fin (n + 1), z k ^ d) :
    ∃ (σ : Equiv.Perm (Fin (n + 1))) (P : Matrix.GeneralLinearGroup (Fin n) F) (a : Fin n → F),
      (∀ i : Fin n, z (σ (Fin.castSucc i)) = linearSubst P.1 (X i)) ∧
        z (σ (Fin.last n)) = linearSubst P.1 (linearForm a) := by
  choose w hw using fun k ↦ exists_eq_linearForm_of_isHomogeneous_one.mp (hz k)
  have hspan : Submodule.span F (Set.range w) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let u : Fin n → F := fun j ↦ φ (Pi.single j 1)
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hφ_ne
      ext j
      exact congrFun hu0 j
    obtain ⟨k, hk⟩ := forall_ne_zero_exists_eval_ne_zero hd hchar hs hz heq hu_ne
    have hmem : w k ∈ LinearMap.ker φ := hφ_ker (Submodule.subset_span ⟨k, rfl⟩)
    rw [LinearMap.mem_ker] at hmem
    have hdecomp : w k = ∑ j : Fin n, w k j • Pi.single j (1 : F) := by
      ext j
      simp [Pi.single_apply]
    have heval : eval u (z k) = φ (w k) := by
      conv_rhs => rw [hdecomp]
      rw [map_sum, hw k, eval_linearForm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [heval, hmem] at hk
    exact hk rfl
  obtain ⟨κ, b, hb_inj, hb_span, hb_li⟩ := exists_linearIndependent' F w
  have : Finite κ := Finite.of_injective b hb_inj
  cases nonempty_fintype κ
  have hsp_top : Submodule.span F (Set.range (w ∘ b)) = ⊤ := hb_span.trans hspan
  let bas : Module.Basis κ F (Fin n → F) := Module.Basis.mk hb_li hsp_top.ge
  have hcard : Fintype.card κ = n := by
    have h1 := (Module.finrank_eq_card_basis bas).symm
    rwa [Module.finrank_fin_fun] at h1
  let eκ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin n → Fin (n + 1) := b ∘ eκ
  have hf_inj : Function.Injective f := hb_inj.comp eκ.injective
  let I : Finset (Fin (n + 1)) := Finset.univ.image f
  have hI_card : I.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hcompl_card : (Finset.univ \ I).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin, hI_card,
      Nat.add_sub_cancel_left]
  obtain ⟨k_last, hk_last_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hk_last_notMem : k_last ∉ I := by
    have hmem : k_last ∈ Finset.univ \ I := by rw [hk_last_eq]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp hmem).2
  let g : Fin (n + 1) → Fin (n + 1) := Fin.lastCases k_last f
  have hg_inj : Function.Injective g := by
    intro x y hxy
    cases x using Fin.lastCases with
    | last =>
      cases y using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        exact False.elim (hk_last_notMem (hxy ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)))
    | cast i =>
      cases y using Fin.lastCases with
      | last =>
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        exact False.elim
          (hk_last_notMem (hxy.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)))
      | cast j =>
        simp only [g, Fin.lastCases_castSucc] at hxy
        rw [hf_inj hxy]
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ w (f i) j
  have hA_li : LinearIndependent F A.row := by
    have hrow : A.row = (w ∘ b) ∘ eκ := rfl
    rw [hrow]
    exact hb_li.comp eκ eκ.injective
  have hA_unit : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.mp hA_li
  let P : Matrix.GeneralLinearGroup (Fin n) F := hA_unit.unit
  let a : Fin n → F := w (σ (Fin.last n)) ᵥ* (P⁻¹).1
  refine ⟨σ, P, a, fun i ↦ ?_, ?_⟩
  · have hσi : σ (Fin.castSucc i) = f i := by
      change g (Fin.castSucc i) = f i
      simp [g]
    rw [hσi, hw (f i), linearSubst_X, linearForm_def]
    rfl
  · rw [linearSubst_apply_linearForm, Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.vecMul_one, hw]

end BasisExtraction

/-! ### 3. Linear Independence of `(d - 2)`-th Powers and the `(2, 3)` Obstruction -/

section LinearIndependencePowers

/-- Over a field `F`, for `1 < n`, `2 < d`, `(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`,
nonzero `a : Fin n → F`, and distinct `i ≠ j`, the polynomials
`X i ^ (d - 2)`, `X j ^ (d - 2)`, and `linearForm a ^ (d - 2)` are `F`-linearly independent. -/
theorem linearIndependent_pow_sub_two_of_ne_two_three {F : Type*} [Field F] {n d : ℕ}
    (hn : 1 < n) (hd : 2 < d) (hnd : (n, d) ≠ (2, 3))
    (hchar : ringChar F = 0 ∨ d < ringChar F) {a : Fin n → F} (ha : ∀ k, a k ≠ 0)
    {i j : Fin n} (hij : i ≠ j) :
    LinearIndependent F
      ![(X i : MvPolynomial (Fin n) F) ^ (d - 2), X j ^ (d - 2), linearForm a ^ (d - 2)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set m := d - 2
  have hm1 : 1 ≤ m := by omega
  have hsum : C (c 0) * X i ^ m + C (c 1) * X j ^ m + C (c 2) * linearForm a ^ m = 0 := by
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_C_mul] using hc
  have hc2 : c 2 = 0 := by
    by_cases hn3 : 3 ≤ n
    · have hcard : ({i, j} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        rw [Finset.card_pair hij, Fintype.card_fin]
        omega
      obtain ⟨l, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hnl : l ∉ ({i, j} : Finset (Fin n)) := hl.2
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnl
      let el : Fin n → F := Pi.single l (1 : F)
      have hev := congrArg (eval el) hsum
      dsimp only [el] at hev
      rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        eval_C, eval_C, eval_C, eval_X, eval_X, eval_linearForm,
        Pi.single_eq_of_ne (Ne.symm hnl.1), Pi.single_eq_of_ne (Ne.symm hnl.2),
        zero_pow (by omega), mul_zero, mul_zero, add_zero, zero_add, map_zero] at hev
      have hlin : ∑ k : Fin n, a k * el k = a l := by
        rw [Finset.sum_eq_single l]
        · simp [el]
        · intro k _ hkl
          simp [el, Pi.single_eq_of_ne hkl]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l))
      rw [hlin] at hev
      exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero m (ha l))
    · have hn2 : n = 2 := by omega
      have hd4 : 4 ≤ d := by
        by_contra hlt
        exact hnd (Prod.ext hn2 (by omega))
      have hm2 : 2 ≤ m := by omega
      have huniv : ({i, j} : Finset (Fin n)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_pair hij, Fintype.card_fin, hn2]
      let v : Fin n → Polynomial F := fun k ↦ if k = i then Polynomial.X else 1
      have hvi : v i = Polynomial.X := ite_eq_left rfl
      have hvj : v j = 1 := ite_eq_right hij.symm
      have hlin_poly :
          aeval v (linearForm a) = Polynomial.C (a i) * Polynomial.X + Polynomial.C (a j) := by
        rw [linearForm_def, map_sum, ← huniv, Finset.sum_pair hij]
        simp [hvi, hvj]
      have hpoly := congrArg (aeval v) hsum
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, hlin_poly, hvi, hvj, one_pow,
        mul_one, map_zero, Polynomial.algebraMap_eq] at hpoly
      have hc1 := congrArg (fun f : Polynomial F ↦ f.coeff 1) hpoly
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by omega : 1 ≠ m), Polynomial.coeff_C, ite_eq_right one_ne_zero, zero_add,
        Polynomial.coeff_C_mul, coeff_C_mul_X_add_C_pow (a i) (a j) m 1 (by omega),
        pow_one, Nat.choose_one_right, Polynomial.coeff_zero, zero_add] at hc1
      have hm_ne : (m : F) ≠ 0 := natCast_ne_zero_of_ringChar hchar hm1 (by omega)
      exact (mul_eq_zero.mp hc1).resolve_right
        (mul_ne_zero (mul_ne_zero (ha i) (pow_ne_zero (m - 1) (ha j))) hm_ne)
  have hsum' : C (c 0) * X i ^ m + C (c 1) * X j ^ m = 0 := by
    simpa only [hc2, map_zero, zero_mul, add_zero] using hsum
  have hc0 : c 0 = 0 := by
    let ei : Fin n → F := Pi.single i (1 : F)
    have hev := congrArg (eval ei) hsum'
    simpa [ei, hij.symm, zero_pow (by omega : m ≠ 0)] using hev
  have hc1 : c 1 = 0 := by
    let ej : Fin n → F := Pi.single j (1 : F)
    have hev := congrArg (eval ej) hsum'
    simpa [ej, hij, zero_pow (by omega : m ≠ 0)] using hev
  intro t
  fin_cases t
  · exact hc0
  · exact hc1
  · exact hc2

/-- Over any field `F` and for any `a : Fin 2 → F`, the degree-1 polynomials
`X 0 ^ (3 - 2)`, `X 1 ^ (3 - 2)`, and `linearForm a ^ (3 - 2)` are linearly dependent. -/
theorem not_linearIndependent_pow_sub_two_fin_two_deg_three {F : Type*} [Field F]
    (a : Fin 2 → F) :
    ¬ LinearIndependent F
      ![(X 0 : MvPolynomial (Fin 2) F) ^ (3 - 2), X 1 ^ (3 - 2), linearForm a ^ (3 - 2)] := by
  intro hli
  let c : Fin 3 → F := ![a 0, a 1, -1]
  have hcomb : ∑ t : Fin 3,
      c t • ![(X 0 : MvPolynomial (Fin 2) F) ^ (3 - 2), X 1 ^ (3 - 2),
        linearForm a ^ (3 - 2)] t = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.reduceSub, pow_one,
      linearForm_def, Fin.sum_univ_two, c, smul_eq_C_mul]
    rw [map_neg, map_one]
    ring
  have hc2 := Fintype.linearIndependent_iff.mp hli c hcomb 2
  exact one_ne_zero (neg_eq_zero.mp hc2)

end LinearIndependencePowers

/-! ### 4. Inhomogeneous Reductions and Cubic Counterexample -/

section InhomogeneousReduction

private lemma degree_ge_of_coeff_mul_ne_zero {R σ : Type*} [CommRing R]
    {f g : MvPolynomial σ R} {m n : ℕ}
    (hf : ∀ α : σ →₀ ℕ, f.coeff α ≠ 0 → m ≤ α.degree)
    (hg : ∀ β : σ →₀ ℕ, g.coeff β ≠ 0 → n ≤ β.degree)
    {γ : σ →₀ ℕ} (hγ : (f * g).coeff γ ≠ 0) : m + n ≤ γ.degree := by
  classical
  rw [coeff_mul] at hγ
  obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hα : p.1.degree ≥ m := hf p.1 (left_ne_zero_of_mul hp_ne)
  have hβ : p.2.degree ≥ n := hg p.2 (right_ne_zero_of_mul hp_ne)
  have hsum : p.1 + p.2 = γ := Finset.mem_antidiagonal.mp hp_mem
  rw [← hsum, map_add]
  omega

private lemma degree_ge_of_coeff_pow_ne_zero {R σ : Type*} [CommRing R]
    {f : MvPolynomial σ R} {m : ℕ}
    (hf : ∀ α : σ →₀ ℕ, f.coeff α ≠ 0 → m ≤ α.degree) :
    ∀ k : ℕ, ∀ γ : σ →₀ ℕ, (f ^ k).coeff γ ≠ 0 → k * m ≤ γ.degree
  | 0, γ, _ => by simp
  | k + 1, γ, hγ => by
    rw [pow_succ'] at hγ
    have hge := degree_ge_of_coeff_mul_ne_zero hf
      (degree_ge_of_coeff_pow_ne_zero hf k) hγ
    rw [Nat.succ_mul]
    omega

private lemma homogeneousComponent_pow_succ_eq_of_constantCoeff_eq_zero {R σ : Type*}
    [CommRing R] (d : ℕ) {q : MvPolynomial σ R} (hq0 : constantCoeff q = 0) :
    homogeneousComponent (d + 1) (q ^ (d + 1)) = homogeneousComponent 1 q ^ (d + 1) := by
  let l : MvPolynomial σ R := homogeneousComponent 1 q
  let r : MvPolynomial σ R := q - l
  have hl_deg : ∀ α : σ →₀ ℕ, l.coeff α ≠ 0 → 1 ≤ α.degree := by
    intro α hα
    rw [coeff_homogeneousComponent] at hα
    split_ifs at hα with h
    · omega
    · exact False.elim (hα rfl)
  have hr_deg : ∀ α : σ →₀ ℕ, r.coeff α ≠ 0 → 2 ≤ α.degree := by
    intro α hα
    by_contra hlt
    have hcase : α.degree = 0 ∨ α.degree = 1 := by omega
    rcases hcase with h0 | h1
    · have hα0 : α = 0 := by
        ext i
        rw [Finsupp.zero_apply]
        have hle : α i ≤ α.degree := by
          rw [Finsupp.degree_apply]
          by_cases hi : i ∈ α.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          · simp [Finsupp.notMem_support_iff.mp hi]
        omega
      subst hα0
      have hq_0 : q.coeff 0 = 0 := by rwa [← constantCoeff_eq]
      have hl_0 : l.coeff 0 = 0 := by
        rw [coeff_homogeneousComponent, ite_eq_right (by simp)]
      apply hα
      rw [coeff_sub, hq_0, hl_0, sub_zero]
    · have hl_1 : l.coeff α = q.coeff α := by
        rw [coeff_homogeneousComponent, ite_eq_left h1]
      apply hα
      rw [coeff_sub, hl_1, sub_self]
  have hq_split : q = l + r := (add_sub_cancel l q).symm
  conv_lhs => rw [hq_split]
  rw [add_pow, map_sum, Finset.sum_eq_single (d + 1)]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    exact homogeneousComponent_eq_self
      (by simpa only [one_mul] using (homogeneousComponent_isHomogeneous 1 q).pow (d + 1))
  · intro j hj hjd
    have hj_lt : j < d + 1 := by
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    have hl_pow := degree_ge_of_coeff_pow_ne_zero hl_deg j
    have hr_pow := degree_ge_of_coeff_pow_ne_zero hr_deg (d + 1 - j)
    have hprod_deg : ∀ γ : σ →₀ ℕ, (l ^ j * r ^ (d + 1 - j)).coeff γ ≠ 0 →
        j * 1 + (d + 1 - j) * 2 ≤ γ.degree :=
      fun _ hγ ↦ degree_ge_of_coeff_mul_ne_zero hl_pow hr_pow hγ
    have hterm_deg : ∀ γ : σ →₀ ℕ,
        (l ^ j * r ^ (d + 1 - j) * ((d + 1).choose j : MvPolynomial σ R)).coeff γ ≠ 0 →
          j * 1 + (d + 1 - j) * 2 ≤ γ.degree := by
      intro γ hγ
      have h0 : ∀ δ : σ →₀ ℕ, ((d + 1).choose j : MvPolynomial σ R).coeff δ ≠ 0 → 0 ≤ δ.degree :=
        fun _ _ ↦ Nat.zero_le _
      have := degree_ge_of_coeff_mul_ne_zero hprod_deg h0 hγ
      omega
    ext γ
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hγd
    · by_contra hne
      have := hterm_deg γ hne
      omega
    · rfl
  · intro hdmem
    exact False.elim (hdmem (Finset.mem_range.mpr (Nat.lt_succ_self (d + 1))))

/-- If a degree-`d` homogeneous polynomial `p` (`1 ≤ d`) equals `∑ k : Fin m, z k ^ d` and every
`z k` has zero constant coefficient, then `p = ∑ k : Fin m, homogeneousComponent 1 (z k) ^ d`. -/
theorem sum_homogeneousComponent_one_pow_eq_of_constantCoeff_eq_zero {R σ : Type*} [CommRing R]
    {d m : ℕ} (hd : 1 ≤ d) {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    {z : Fin m → MvPolynomial σ R} (hz0 : ∀ k, constantCoeff (z k) = 0)
    (heq : p = ∑ k : Fin m, z k ^ d) :
    p = ∑ k : Fin m, homogeneousComponent 1 (z k) ^ d := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  have hcomp := congrArg (homogeneousComponent (d' + 1)) heq
  rw [homogeneousComponent_eq_self hp, map_sum] at hcomp
  rw [hcomp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact homogeneousComponent_pow_succ_eq_of_constantCoeff_eq_zero d' (hz0 k)

private lemma eq_C_constantCoeff_add_homogeneousComponent_one {R σ : Type*} [CommRing R]
    {q : MvPolynomial σ R} (hq : q.totalDegree ≤ 1) :
    q = C (constantCoeff q) + homogeneousComponent 1 q := by
  classical
  ext α
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_C,
    coeff_homogeneousComponent]
  by_cases hα0 : α = 0
  · subst hα0
    simp [constantCoeff_eq]
  · have hdeg_ne0 : α.degree ≠ 0 := by
      intro hdeg
      apply hα0
      ext i
      rw [Finsupp.zero_apply]
      have hle : α i ≤ α.degree := by
        rw [Finsupp.degree_apply]
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      omega
    by_cases hα1 : α.degree = 1
    · simp [Ne.symm hα0, hα1]
    · have hqα : q.coeff α = 0 := by
        by_contra hne
        have hle : α.degree ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        omega
      simp [Ne.symm hα0, hα1, hqα]

private lemma homogeneousComponent_pow_eq_of_totalDegree_le_one {R σ : Type*} [CommRing R]
    (d : ℕ) {q : MvPolynomial σ R} (hq : q.totalDegree ≤ 1) :
    homogeneousComponent d (q ^ d) = homogeneousComponent 1 q ^ d := by
  let l : MvPolynomial σ R := homogeneousComponent 1 q
  let c : MvPolynomial σ R := C (constantCoeff q)
  have hq_split : q = l + c := by
    rw [add_comm]
    exact eq_C_constantCoeff_add_homogeneousComponent_one hq
  conv_lhs => rw [hq_split]
  rw [add_pow, map_sum, Finset.sum_eq_single d]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    exact homogeneousComponent_eq_self
      (by simpa only [one_mul] using (homogeneousComponent_isHomogeneous 1 q).pow d)
  · intro j hj hjd
    have hj_lt : j < d := by
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    have hl_hom : (l ^ j).IsHomogeneous j := by
      simpa only [one_mul] using (homogeneousComponent_isHomogeneous 1 q).pow j
    have hc_hom : (c ^ (d - j) * (d.choose j : MvPolynomial σ R)).IsHomogeneous 0 := by
      rw [← C_pow, ← C_eq_natCast, ← map_mul]
      exact isHomogeneous_C σ _
    have hterm_hom :
        (l ^ j * c ^ (d - j) * (d.choose j : MvPolynomial σ R)).IsHomogeneous j := by
      rw [mul_assoc]
      simpa only [add_zero] using hl_hom.mul hc_hom
    ext α
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hα
    · exact hterm_hom.coeff_eq_zero (by omega)
    · rfl
  · intro hdmem
    exact False.elim (hdmem (Finset.mem_range.mpr (Nat.lt_succ_self d)))

/-- If a degree-`d` homogeneous polynomial `p` equals `∑ k : Fin m, z k ^ d` and every `z k` has
`totalDegree ≤ 1`, then `p = ∑ k : Fin m, homogeneousComponent 1 (z k) ^ d`. -/
theorem sum_homogeneousComponent_one_pow_eq_of_totalDegree_le_one {R σ : Type*} [CommRing R]
    {d m : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    {z : Fin m → MvPolynomial σ R} (hz : ∀ k, (z k).totalDegree ≤ 1)
    (heq : p = ∑ k : Fin m, z k ^ d) :
    p = ∑ k : Fin m, homogeneousComponent 1 (z k) ^ d := by
  have hcomp := congrArg (homogeneousComponent d) heq
  rw [homogeneousComponent_eq_self hp, map_sum] at hcomp
  rw [hcomp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact homogeneousComponent_pow_eq_of_totalDegree_le_one d (hz k)

/-- Over an ordered field `k`, if a degree-`d` homogeneous polynomial (`1 ≤ d`, `Even d`) over
`FractionRing (MvPolynomial (Fin r) k)` equals `∑ j : Fin m, z j ^ d`, then every `z j` has zero
constant coefficient. -/
theorem constantCoeff_eq_zero_of_sum_pow_eq_of_even {k : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] {r n m d : ℕ} (hd : 1 ≤ d) (heven : Even d)
    {p : MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k))} (hp : p.IsHomogeneous d)
    {z : Fin m → MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin r) k))}
    (heq : p = ∑ j : Fin m, z j ^ d) :
    ∀ j : Fin m, constantCoeff (z j) = 0 := by
  let R := MvPolynomial (Fin r) k
  let K := FractionRing R
  have hconst := congrArg constantCoeff heq
  rw [hp.constantCoeff_eq_zero (by omega), map_sum] at hconst
  simp_rw [map_pow] at hconst
  let c : Fin m → K := fun j ↦ constantCoeff (z j)
  let s : Fin m → R × nonZeroDivisors R := fun j ↦ IsLocalization.sec (nonZeroDivisors R) (c j)
  let den : R := ∏ j : Fin m, ((s j).2 : R)
  have hden_ne : den ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact nonZeroDivisors.ne_zero (s j).2.2
  let num : Fin m → R := fun j ↦ (s j).1 * ∏ l ∈ Finset.univ.erase j, ((s l).2 : R)
  have hnum_spec : ∀ j : Fin m, algebraMap R K (num j) = c j * algebraMap R K den := by
    intro j
    have hsec : algebraMap R K (s j).1 = c j * algebraMap R K ((s j).2 : R) := by
      exact (IsLocalization.sec_spec (nonZeroDivisors R) (c j)).symm
    have hden_split : den = ((s j).2 : R) * ∏ l ∈ Finset.univ.erase j, ((s l).2 : R) :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ ((s l).2 : R)) (Finset.mem_univ j)).symm
    calc algebraMap R K (num j)
        = algebraMap R K (s j).1 * algebraMap R K (∏ l ∈ Finset.univ.erase j, ((s l).2 : R)) := by
            rw [map_mul]
      _ = c j * (algebraMap R K ((s j).2 : R) *
            algebraMap R K (∏ l ∈ Finset.univ.erase j, ((s l).2 : R))) := by
            rw [hsec, mul_assoc]
      _ = c j * algebraMap R K den := by
            rw [← map_mul, ← hden_split]
  have hsum_R : ∑ j : Fin m, num j ^ d = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, map_sum]
    simp_rw [map_pow, hnum_spec, mul_pow]
    rw [← Finset.sum_mul]
    dsimp only [c]
    rw [← hconst, zero_mul]
  obtain ⟨t, ht⟩ := heven
  have hnum_zero : ∀ j : Fin m, num j = 0 := by
    intro j
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have hx_sum : ∑ l : Fin m, ((eval x (num l)) ^ t) ^ 2 = 0 := by
      have hx := congrArg (eval x) hsum_R
      rw [map_sum, map_zero] at hx
      refine Eq.trans ?_ hx
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_pow, ht, ← two_mul, mul_comm 2 t, pow_mul]
    have hterm : ((eval x (num j)) ^ t) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hx_sum j
        (Finset.mem_univ j)
    have hpow_t : (eval x (num j)) ^ t = 0 := sq_eq_zero_iff.mp hterm
    exact eq_zero_of_pow_eq_zero hpow_t
  intro j
  have hmul : c j * algebraMap R K den = 0 := by
    rw [← hnum_spec j, hnum_zero j, map_zero]
  have hden_K : algebraMap R K den ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact hden_ne
  exact (mul_eq_zero.mp hmul).resolve_right hden_K

/-- Explicit inhomogeneous cubic solution `(r, n, d) = (4, 4, 3)` over `ℚ(x)` showing that
arbitrary polynomials `z_j ∈ ℚ(x)[y]` can realize `(∑ i, x_i^3)(∑ j, y_j^3) = ∑ j, z_j^3`. -/
theorem exists_inhomogeneous_sum_cubes_mul_sum_cubes_rat :
    ∃ z : Fin 4 → MvPolynomial (Fin 4) (FractionRing (MvPolynomial (Fin 4) ℚ)),
      C (algebraMap (MvPolynomial (Fin 4) ℚ)
          (FractionRing (MvPolynomial (Fin 4) ℚ)) (∑ i : Fin 4, X i ^ 3)) *
        (∑ j : Fin 4, X j ^ 3) =
      ∑ j : Fin 4, z j ^ 3 := by
  let R := MvPolynomial (Fin 4) ℚ
  let K := FractionRing R
  let S : K := algebraMap R K (∑ i : Fin 4, X i ^ 3)
  let A : MvPolynomial (Fin 4) K := C ((6 : K)⁻¹ * S) * ∑ j : Fin 4, X j ^ 3
  refine ⟨![A + 1, A - 1, -A, -A], ?_⟩
  have h6_ne : (6 : K) ≠ 0 := by
    have hC6 : algebraMap R K (C (6 : ℚ)) = (6 : K) := by
      rw [map_ofNat C 6, map_ofNat]
    rw [← hC6, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K), C_eq_zero]
    norm_num
  have hsum : ∑ j : Fin 4, (![A + 1, A - 1, -A, -A] j) ^ 3 = (6 : MvPolynomial (Fin 4) K) * A := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hsum]
  dsimp only [A]
  rw [← mul_assoc, ← map_ofNat (C : K →+* MvPolynomial (Fin 4) K) 6, ← map_mul]
  have h6_eq : (6 : K) * ((6 : K)⁻¹ * S) = S := by
    rw [← mul_assoc, mul_inv_cancel₀ h6_ne, one_mul]
  rw [h6_eq]

end InhomogeneousReduction

end Papers.arxiv_2210_03401
