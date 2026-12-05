module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
public import Papers.arxiv_2210_12781.CoordinateRing

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Factorization and Degree Lemmas on Veronese Generators

This module provides the UFD factorization chain and `X_0`-degree constraints on images of the
Veronese generators `X_0^{n - i} X_1^i` under an automorphism of `veroneseSubalgebra n K`, used
in the proof of Theorem `\label{t1}` of Bakhyt Aitzhanova and Ualbai Umirbaev,
"Automorphisms of affine Veronese surfaces" (`arXiv:2210.12781`).

## Main declarations

- `Papers.«arxiv-2210.12781».veroneseGenElem`: the `i`-th Veronese generator `X_0^{n - i} X_1^i`
  as an element of `veroneseSubalgebra n K`.
- `Papers.«arxiv-2210.12781».exists_factor_chain_of_pow_eq`: UFD factorization of a sequence
  `f_0, ..., f_n` satisfying `f_i^n = f_0^{n - i} f_n^i` and `f_{i + 1}^2 = f_i f_{i + 2}` as
  `f_i = p^{n - i} q^i u` with `IsRelPrime p q`.
- `Papers.«arxiv-2210.12781».isUnit_of_veroneseGen_eq_mul`: any common factor `u` of all
  generator images `φ(X_0^{n - i} X_1^i) = p^{n - i} q^i u` is a unit in `K[X_0, X_1]`.
- `Papers.«arxiv-2210.12781».exists_linear_X_zero_of_veroneseGen_eq`: when `deg_{X_0}(p) = 1`
  and `deg_{X_0}(q) = 0`, `p` has the triangular form `a X_0 + B(X_1)` with `a ≠ 0`.
- `Papers.«arxiv-2210.12781».exists_scalar_X_one_of_veroneseGen_eq`: when `p = X_0` and
  `deg_{X_0}(q) = 0`, `q` is a nonzero scalar multiple `e X_1`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial

open scoped Polynomial

section VeroneseFactorization

/-- The `i`-th Veronese generator `X_0^{n - i} X_1^i` viewed inside `veroneseSubalgebra n K`. -/
noncomputable def veroneseGenElem (n : ℕ) (K : Type*) [Field K]
    (i : ℕ) (hi : i ≤ n) : veroneseSubalgebra n K :=
  ⟨(X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * X 1 ^ i,
    Algebra.subset_adjoin ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩⟩

/-- The underlying polynomial of `veroneseGenElem n K i hi` is `X_0^{n - i} * X_1^i`. -/
lemma veroneseGenElem_coe (n : ℕ) (K : Type*) [Field K] (i : ℕ) (hi : i ≤ n) :
    (veroneseGenElem n K i hi : MvPolynomial (Fin 2) K) =
      (X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * X 1 ^ i :=
  rfl

/-- The `n`-th power of the `i`-th Veronese generator equals `(X_0^n)^{n - i} (X_1^n)^i`. -/
lemma veroneseGenElem_pow_eq (n : ℕ) (K : Type*) [Field K] (i : ℕ) (hi : i ≤ n) :
    veroneseGenElem n K i hi ^ n =
      veroneseGenElem n K 0 (Nat.zero_le n) ^ (n - i) * veroneseGenElem n K n le_rfl ^ i := by
  ext1
  simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, veroneseGenElem_coe,
    Nat.sub_zero, Nat.sub_self]
  ring

/-- A polynomial in `K[X_0, X_1]` over a field `K` is a unit iff it is a nonzero constant. -/
lemma isUnit_mvPolynomial_fin2_iff {K : Type*} [Field K]
    (r : MvPolynomial (Fin 2) K) :
    IsUnit r ↔ ∃ c : K, c ≠ 0 ∧ C c = r := by
  refine ⟨fun hr ↦ ?_, fun ⟨c, hc, hcr⟩ ↦ hcr ▸ RingHom.isUnit_map C hc.isUnit⟩
  obtain ⟨s, hrs⟩ := hr.exists_right_inv
  have hr0 : r ≠ 0 := hr.ne_zero
  have hs0 : s ≠ 0 := right_ne_zero_of_mul_eq_one hrs
  have hdeg : r.totalDegree + s.totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain hr0 hs0, hrs, totalDegree_one]
  have hrdeg : r.totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hrc : r = C (r.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hrdeg
  refine ⟨r.coeff 0, ?_, hrc.symm⟩
  intro h0
  rw [h0, map_zero] at hrc
  exact hr0 hrc

private lemma exists_gcd_coprime_mvPolynomial {K : Type*} [Field K]
    (a b : MvPolynomial (Fin 2) K) (ha : a ≠ 0) :
    ∃ p q u : MvPolynomial (Fin 2) K,
      a = p * u ∧ b = q * u ∧ IsRelPrime p q := by
  classical
  obtain ⟨p, q, u, hrel, hp, hq⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha b
  exact ⟨p, q, u, by rw [← hp, mul_comm], by rw [← hq, mul_comm], hrel⟩

/-- Partial derivative in `X_0` of a power `p ^ m` in `K[X_0, X_1]`. -/
lemma pderiv_zero_pow {K : Type*} [Field K]
    (p : MvPolynomial (Fin 2) K) (m : ℕ) :
    pderiv 0 (p ^ m) = C (m : K) * p ^ (m - 1) * pderiv 0 p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [pow_succ, pderiv_mul, ih, Nat.add_sub_cancel, Nat.add_sub_cancel]
      simp only [Nat.cast_succ, C_add, C_1]
      ring

private lemma finSuccEquiv_pderiv_zero {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    MvPolynomial.finSuccEquiv K 1 (pderiv 0 f) =
      (MvPolynomial.finSuccEquiv K 1 f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [pderiv_C, map_zero]
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, Polynomial.derivative_C]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha =>
    rw [Derivation.leibniz (pderiv 0) a (X i), map_add, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, ha]
    fin_cases i
    · dsimp
      rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, pderiv_X_self, map_one, mul_one,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      ring
    · dsimp
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hi : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [map_mul, pderiv_X_of_ne hne, map_zero, mul_zero, zero_add, hi,
        MvPolynomial.finSuccEquiv_X_succ]
      simp [mul_comm]

private lemma degreeOf_zero_eq_natDegree_finSuccEquiv {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) :
    degreeOf 0 f = (MvPolynomial.finSuccEquiv K 1 f).natDegree := by
  classical
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] (MvPolynomial (Fin 1) K)[X] :=
    MvPolynomial.finSuccEquiv K 1
  by_cases hf0 : f = 0
  · simp [hf0, degreeOf_zero]
  have hef0 : e f ≠ 0 := by
    intro h0
    exact hf0 (e.injective (h0.trans (map_zero e).symm))
  refine le_antisymm ?_ ?_
  · rw [degreeOf_le_iff]
    intro d hd
    let dtail : Fin 1 →₀ ℕ := Finsupp.onFinset (Finset.univ : Finset (Fin 1))
      (fun j ↦ d j.succ) (fun _ _ ↦ Finset.mem_univ _)
    have hdtail_apply : ∀ j : Fin 1, dtail j = d j.succ := fun _ ↦ rfl
    have hcons : Finsupp.cons (d 0) dtail = d := by
      ext i; refine Fin.cases rfl (fun j ↦ hdtail_apply j) i
    have hc : (((e f).coeff (d 0)).coeff dtail) ≠ 0 := by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, hcons]
      exact mem_support_iff.mp hd
    have hcoeff_ne : (e f).coeff (d 0) ≠ 0 := fun h0 ↦ hc (by simp [h0])
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have hmem : Finsupp.cons k m ∈ f.support := mem_support_iff.mpr hne
    have hle := le_degreeOf_of_mem_support 0 hmem
    simp only [Finsupp.cons_zero] at hle
    omega

/-- In characteristic zero, differentiating in `X_0` drops `degreeOf 0` by `1` whenever
`1 ≤ degreeOf 0 f`. -/
lemma degreeOf_zero_pderiv_zero {K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 2) K) (hf : 1 ≤ degreeOf 0 f) :
    degreeOf 0 (pderiv 0 f) + 1 = degreeOf 0 f := by
  classical
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] (MvPolynomial (Fin 1) K)[X] :=
    MvPolynomial.finSuccEquiv K 1
  rw [degreeOf_zero_eq_natDegree_finSuccEquiv, degreeOf_zero_eq_natDegree_finSuccEquiv,
    finSuccEquiv_pderiv_zero]
  have hf' : 1 ≤ (e f).natDegree := by
    rwa [← degreeOf_zero_eq_natDegree_finSuccEquiv]
  have hlc : (e f).leadingCoeff ≠ 0 := by
    intro h0
    have hdeg0 : e f = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hdeg0, Polynomial.natDegree_zero] at hf'
    omega
  have hcoeff_top : ((e f).derivative).coeff ((e f).natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hf', Polynomial.coeff_natDegree]
    intro h0
    have hne : (e f).natDegree ≠ 0 := by omega
    have hmul : (e f).leadingCoeff * ((e f).natDegree : MvPolynomial (Fin 1) K) = 0 := by
      have h0' : (e f).leadingCoeff * (((e f).natDegree - 1 + 1 : ℕ) : MvPolynomial (Fin 1) K) =
          0 := by
        simpa [nsmul_eq_mul] using h0
      rwa [Nat.sub_add_cancel hf'] at h0'
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hlc h1
    · rw [← C_eq_natCast] at h2
      have hnc : ((e f).natDegree : K) = 0 := by
        simpa using C_injective (Fin 1) K (h2.trans (map_zero C).symm)
      exact (Nat.cast_ne_zero.mpr hne) hnc
  have hge : (e f).natDegree - 1 ≤ (e f).derivative.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_top
  have hle : (e f).derivative.natDegree ≤ (e f).natDegree - 1 :=
    Polynomial.natDegree_derivative_le (e f)
  change (e f).derivative.natDegree + 1 = (e f).natDegree
  omega

/-- A polynomial in `K[X_0, X_1]` has `degreeOf 0 f = 0` iff it is a univariate polynomial
in `X_1`. -/
lemma degreeOf_zero_eq_zero_iff_aeval_X_one {K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 2) K) :
    degreeOf 0 f = 0 ↔ ∃ P : K[X], f = Polynomial.aeval (X 1) P := by
  constructor
  · intro hf
    have hp0 : pderiv 0 f = 0 := by
      ext d
      rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hmem : d + Finsupp.single 0 1 ∈ f.support
      · exfalso
        have hle := le_degreeOf_of_mem_support 0 hmem
        simp [hf] at hle
      · rw [notMem_support_iff.mp hmem, zero_mul]
    exact MvPolynomial.PlaneAutomorphism.exists_aeval_X_one_of_pderiv_zero_eq_zero hp0
  · rintro ⟨P, rfl⟩
    rw [← Nat.le_zero, degreeOf_le_iff]
    intro d hd
    by_contra h0
    rw [mem_support_iff, MvPolynomial.PlaneAutomorphism.coeff_aeval_X_one,
      ite_eq_right (by omega : d 0 ≠ 0)] at hd
    exact hd rfl

/-- Additivity of `degreeOf 0` for nonzero products in `K[X_0, X_1]`. -/
lemma degreeOf_zero_mul {K : Type*} [Field K]
    {a b : MvPolynomial (Fin 2) K} (ha : a ≠ 0) (hb : b ≠ 0) :
    degreeOf 0 (a * b) = degreeOf 0 a + degreeOf 0 b := by
  classical
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] (MvPolynomial (Fin 1) K)[X] :=
    MvPolynomial.finSuccEquiv K 1
  have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (h0.trans (map_zero e).symm))
  have heb : e b ≠ 0 := fun h0 ↦ hb (e.injective (h0.trans (map_zero e).symm))
  rw [degreeOf_zero_eq_natDegree_finSuccEquiv, degreeOf_zero_eq_natDegree_finSuccEquiv,
    degreeOf_zero_eq_natDegree_finSuccEquiv, map_mul, Polynomial.natDegree_mul hea heb]

/-- Multiplicativity of `degreeOf 0` on powers of nonzero polynomials in `K[X_0, X_1]`. -/
lemma degreeOf_zero_pow {K : Type*} [Field K]
    {a : MvPolynomial (Fin 2) K} (ha : a ≠ 0) (m : ℕ) :
    degreeOf 0 (a ^ m) = m * degreeOf 0 a := by
  induction m with
  | zero => simp [degreeOf_one]
  | succ m ih =>
    rw [pow_succ, degreeOf_zero_mul (pow_ne_zero m ha) ha, ih, Nat.succ_mul]

/-- If `f 0, ..., f n` satisfy `f i ^ n = f 0 ^ (n - i) * f n ^ i` and
`f (i + 1) ^ 2 = f i * f (i + 2)` with `f 0 ≠ 0` and `f 1 ≠ 0`, then there exist coprime `p, q`
and a common factor `u` such that `f i = p ^ (n - i) * q ^ i * u` for all `i ≤ n`. -/
lemma exists_factor_chain_of_pow_eq {K : Type*} [Field K]
    {n : ℕ} (hn : 2 ≤ n) (f : ℕ → MvPolynomial (Fin 2) K)
    (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0)
    (hpow : ∀ i ≤ n, f i ^ n = f 0 ^ (n - i) * f n ^ i)
    (hquad : ∀ i : ℕ, i + 2 ≤ n → f (i + 1) ^ 2 = f i * f (i + 2)) :
    ∃ p q u : MvPolynomial (Fin 2) K,
      IsRelPrime p q ∧ ∀ i ≤ n, f i = p ^ (n - i) * q ^ i * u := by
  classical
  obtain ⟨p, q, w, hf0_eq, hf1_eq, hrel⟩ := exists_gcd_coprime_mvPolynomial (f 0) (f 1) hf0
  have hp0 : p ≠ 0 := left_ne_zero_of_mul (hf0_eq ▸ hf0)
  have hw0 : w ≠ 0 := right_ne_zero_of_mul (hf0_eq ▸ hf0)
  have h1_rel := hpow 1 (by omega)
  rw [hf0_eq, hf1_eq] at h1_rel
  have hq_pow : q ^ n * w = p ^ (n - 1) * f n := by
    have hmul : w ^ (n - 1) * (q ^ n * w) = w ^ (n - 1) * (p ^ (n - 1) * f n) := by
      have hn1 : (n - 1) + 1 = n := by omega
      calc
        w ^ (n - 1) * (q ^ n * w) = q ^ n * (w ^ (n - 1) * w) := by ring
        _ = q ^ n * w ^ ((n - 1) + 1) := by rw [pow_succ]
        _ = (q * w) ^ n := by rw [hn1, mul_pow]
        _ = (p * w) ^ (n - 1) * f n := by simpa using h1_rel
        _ = w ^ (n - 1) * (p ^ (n - 1) * f n) := by rw [mul_pow]; ring
    exact mul_left_cancel₀ (pow_ne_zero (n - 1) hw0) hmul
  have hdvd_w : p ^ (n - 1) ∣ w :=
    ((hrel.pow_left).pow_right).dvd_of_dvd_mul_left ⟨f n, hq_pow⟩
  obtain ⟨u, rfl⟩ := hdvd_w
  have hfn_eq : f n = q ^ n * u := by
    have hmul : p ^ (n - 1) * f n = p ^ (n - 1) * (q ^ n * u) := by
      calc
        p ^ (n - 1) * f n = q ^ n * (p ^ (n - 1) * u) := hq_pow.symm
        _ = p ^ (n - 1) * (q ^ n * u) := by ring
    exact mul_left_cancel₀ (pow_ne_zero (n - 1) hp0) hmul
  refine ⟨p, q, u, hrel, fun i hi ↦ ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [Nat.sub_zero, pow_zero, mul_one, hf0_eq]
      have hn1 : (n - 1) + 1 = n := by omega
      calc
        p * (p ^ (n - 1) * u) = p ^ ((n - 1) + 1) * u := by rw [pow_succ]; ring
        _ = p ^ n * u := by rw [hn1]
    rcases eq_or_ne i 1 with rfl | hi1
    · rw [hf1_eq, pow_one]; ring
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have hm_eq := ih m (by omega) (by omega)
    have hm1_eq := ih (m + 1) (by omega) (by omega)
    have hq_m := hquad m hi
    rw [hm1_eq, hm_eq] at hq_m
    have hfm_ne : p ^ (n - m) * q ^ m * u ≠ 0 := by
      have hu0 : u ≠ 0 := right_ne_zero_of_mul hw0
      have hq0 : q ≠ 0 := left_ne_zero_of_mul (hf1_eq ▸ hf1)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)) hu0
    have hmul : (p ^ (n - m) * q ^ m * u) * f (m + 2) =
        (p ^ (n - m) * q ^ m * u) * (p ^ (n - (m + 2)) * q ^ (m + 2) * u) := by
      calc
        (p ^ (n - m) * q ^ m * u) * f (m + 2) =
            (p ^ (n - (m + 1)) * q ^ (m + 1) * u) ^ 2 := hq_m.symm
        _ = p ^ (2 * (n - (m + 1))) * q ^ (2 * (m + 1)) * u ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ = p ^ ((n - m) + (n - (m + 2))) * q ^ (m + (m + 2)) * u ^ 2 := by
            congr 2
            · congr 1; omega
            · congr 1; omega
        _ = (p ^ (n - m) * q ^ m * u) * (p ^ (n - (m + 2)) * q ^ (m + 2) * u) := by
            rw [pow_add, pow_add, sq]; ring
    exact mul_left_cancel₀ hfm_ne hmul

private lemma veroneseSubalgebra_le_of_veroneseGen_mem {K : Type*} [Field K]
    (n : ℕ) (ψ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K)
    (M : Subalgebra K (MvPolynomial (Fin 2) K))
    (hgen : ∀ (j : ℕ) (hj : j ≤ n),
      (ψ (veroneseGenElem n K j hj) : MvPolynomial (Fin 2) K) ∈ M) :
    veroneseSubalgebra n K ≤ M := by
  let R := MvPolynomial (Fin 2) K
  change Algebra.adjoin K (Set.range fun i : Fin (n + 1) ↦
    (X 0 : R) ^ (n - i.1) * X 1 ^ i.1) ≤ M
  rw [Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  have hψ_inv : (ψ (ψ.symm (veroneseGenElem n K i.1 hi)) : R) =
      (X 0 : R) ^ (n - i.1) * X 1 ^ i.1 := by
    rw [ψ.apply_symm_apply]; rfl
  suffices h : ∀ z : R, (hz : z ∈ veroneseSubalgebra n K) →
      (ψ ⟨z, hz⟩ : R) ∈ M by
    rw [← hψ_inv]
    exact h _ (ψ.symm (veroneseGenElem n K i.1 hi)).2
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    have hgen_eq : (⟨(X 0 : R) ^ (n - j.1) * X 1 ^ j.1,
        Algebra.subset_adjoin ⟨j, rfl⟩⟩ : veroneseSubalgebra n K) =
        veroneseGenElem n K j.1 hj := rfl
    rw [hgen_eq]
    exact hgen j.1 hj
  | algebraMap c =>
    have hc_eq : (⟨algebraMap K R c, (veroneseSubalgebra n K).algebraMap_mem c⟩ :
        veroneseSubalgebra n K) = algebraMap K (veroneseSubalgebra n K) c := rfl
    rw [hc_eq, ψ.commutes]
    exact M.algebraMap_mem c
  | add x y hx hy hix hiy =>
    have ha_eq : (⟨x + y, add_mem hx hy⟩ : veroneseSubalgebra n K) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
    rw [ha_eq, map_add]
    exact M.add_mem hix hiy
  | mul x y hx hy hix hiy =>
    have ha_eq : (⟨x * y, mul_mem hx hy⟩ : veroneseSubalgebra n K) =
        ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
    rw [ha_eq, map_mul]
    exact M.mul_mem hix hiy

/-- Any common factor `u` of all Veronese generator images `ψ(X_0^{n - i} X_1^i) = p^{n - i} q^i u`
under an automorphism `ψ` of `veroneseSubalgebra n K` must be a unit. -/
lemma isUnit_of_veroneseGen_eq_mul {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (ψ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K)
    {p q u : MvPolynomial (Fin 2) K}
    (hψ : ∀ (i : ℕ) (hi : i ≤ n), (ψ (veroneseGenElem n K i hi) : MvPolynomial (Fin 2) K) =
      p ^ (n - i) * q ^ i * u) :
    IsUnit u := by
  let R := MvPolynomial (Fin 2) K
  let M : Subalgebra K R :=
    { carrier := { z : R | ∃ c : K, u ∣ z - C c }
      mul_mem' := fun {z₁ z₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
        refine ⟨c₁ * c₂, ?_⟩
        rw [map_mul]
        have hid : z₁ * z₂ - C c₁ * C c₂ = (z₁ - C c₁) * z₂ + C c₁ * (z₂ - C c₂) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left h₁ z₂) (dvd_mul_of_dvd_right h₂ _)
      one_mem' := ⟨1, by simp⟩
      add_mem' := fun {z₁ z₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
        refine ⟨c₁ + c₂, ?_⟩
        rw [map_add, add_sub_add_comm]
        exact dvd_add h₁ h₂
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨c, by rw [algebraMap_eq, sub_self]; exact dvd_zero u⟩ }
  have hAM : veroneseSubalgebra n K ≤ M := by
    refine veroneseSubalgebra_le_of_veroneseGen_mem n ψ M fun j hj ↦ ?_
    rw [hψ j hj]
    exact ⟨0, by rw [map_zero, sub_zero]; exact ⟨p ^ (n - j) * q ^ j, by ring⟩⟩
  obtain ⟨c₀, hc₀⟩ := hAM (veroneseGenElem n K 0 (Nat.zero_le n)).2
  obtain ⟨c₁, hc₁⟩ := hAM (veroneseGenElem n K n le_rfl).2
  rw [veroneseGenElem_coe, Nat.sub_zero, pow_zero, mul_one] at hc₀
  rw [veroneseGenElem_coe, Nat.sub_self, pow_zero, one_mul] at hc₁
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_dvd_iff] at hc₀
    have hcoeff := congr_arg (fun f : R ↦ f.coeff (Finsupp.single 0 n)) hc₀
    rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, C_apply, coeff_monomial,
      ite_eq_right (by intro h; have := DFunLike.congr_fun h 0; simp at this; omega), sub_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg0 : degreeOf 0 u = 0 := by
    obtain ⟨w₁, hw₁⟩ := hc₁
    have hrhs_ne : (X 1 : R) ^ n - C c₁ ≠ 0 := by
      intro h0
      have hcoeff := congr_arg (fun f : R ↦ f.coeff (Finsupp.single 1 n)) h0
      rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, C_apply, coeff_monomial,
        ite_eq_right (by intro h; have := DFunLike.congr_fun h 1; simp at this; omega), sub_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      exact one_ne_zero hcoeff
    have hw₁_ne : w₁ ≠ 0 := right_ne_zero_of_mul (hw₁ ▸ hrhs_ne)
    have hdeg_rhs : degreeOf 0 ((X 1 : R) ^ n - C c₁) = 0 := by
      rw [← Nat.le_zero, degreeOf_le_iff]
      intro d hd
      by_contra hd0
      have hc := mem_support_iff.mp hd
      rw [coeff_sub, X_pow_eq_monomial, coeff_monomial,
        ite_eq_right (by intro h; subst h; simp at hd0), C_apply, coeff_monomial,
        ite_eq_right (by intro h; subst h; simp at hd0), sub_self] at hc
      exact hc rfl
    have hdeg_mul := congr_arg (degreeOf 0) hw₁
    rw [hdeg_rhs, degreeOf_zero_mul hu_ne hw₁_ne] at hdeg_mul
    omega
  have hu_aeval : ∃ P : K[X], u = Polynomial.aeval (X 1) P := by
    have hp0 : pderiv 0 u = 0 := by
      ext d
      rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hmem : d + Finsupp.single 0 1 ∈ u.support
      · exfalso
        have hle := le_degreeOf_of_mem_support 0 hmem
        simp [hdeg0] at hle
      · rw [notMem_support_iff.mp hmem, zero_mul]
    exact MvPolynomial.PlaneAutomorphism.exists_aeval_X_one_of_pderiv_zero_eq_zero hp0
  obtain ⟨P, rfl⟩ := hu_aeval
  have hP0 : P ≠ 0 := fun h0 ↦ hu_ne (by simp [h0])
  obtain ⟨w₀, hw₀⟩ := hc₀
  have hP_deg : P.natDegree = 0 := by
    by_cases hc0_ne : c₀ = 0
    · subst hc0_ne
      rw [map_zero, sub_zero] at hw₀
      let ev1 : R →ₐ[K] K[X] := aeval ![1, Polynomial.X]
      have hev1_X0 : ev1 (X 0 : R) = 1 := by dsimp [ev1]; rw [aeval_X]; rfl
      have hev1_X1 : ev1 (X 1 : R) = Polynomial.X := by dsimp [ev1]; rw [aeval_X]; rfl
      have hev1_aeval : ∀ Q : K[X], ev1 (Polynomial.aeval (X (1 : Fin 2)) Q) = Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes, Polynomial.algebraMap_apply,
            hev1_X1]
          rfl
      have h1 := congr_arg ev1 hw₀
      rw [map_pow, hev1_X0, one_pow, map_mul, hev1_aeval P] at h1
      exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr ⟨ev1 w₀, h1⟩)
    · let evY : R →ₐ[K] K[X] := aeval ![0, Polynomial.X]
      have hevY_X0 : evY (X 0 : R) = 0 := by dsimp [evY]; rw [aeval_X]; rfl
      have hevY_X1 : evY (X 1 : R) = Polynomial.X := by dsimp [evY]; rw [aeval_X]; rfl
      have hevY_aeval : ∀ Q : K[X], evY (Polynomial.aeval (X (1 : Fin 2)) Q) = Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes, Polynomial.algebraMap_apply,
            hevY_X1]
          rfl
      have hev0 := congr_arg evY hw₀
      rw [map_sub, map_pow, hevY_X0, zero_pow (by omega : n ≠ 0), zero_sub,
        ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
        map_mul, hevY_aeval P] at hev0
      have hP_dvd : P ∣ Polynomial.C c₀ := ⟨-evY w₀, by linear_combination -hev0⟩
      have hdeg_le := Polynomial.natDegree_le_of_dvd hP_dvd (Polynomial.C_ne_zero.mpr hc0_ne)
      rw [Polynomial.natDegree_C] at hdeg_le
      omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hP_deg, Polynomial.aeval_C, algebraMap_eq] at hu_ne ⊢
  exact RingHom.isUnit_map C (Ne.isUnit fun h0 ↦ hu_ne (by simp [h0]))

/-- If `φ(X_0^{n - i} X_1^i) = p^{n - i} q^i` with `degreeOf 0 p = 1` and `degreeOf 0 q = 0`,
then `p = C a * X 0 + Polynomial.aeval (X 1) B` for some `a ≠ 0` and `B : K[X]`. -/
lemma exists_linear_X_zero_of_veroneseGen_eq {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (φ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K)
    {p q : MvPolynomial (Fin 2) K}
    (hp_deg : degreeOf 0 p = 1) (hq_deg : degreeOf 0 q = 0)
    (hφ : ∀ (i : ℕ) (hi : i ≤ n), (φ (veroneseGenElem n K i hi) : MvPolynomial (Fin 2) K) =
      p ^ (n - i) * q ^ i) :
    ∃ (a : K) (B : K[X]), a ≠ 0 ∧ p = C a * X 0 + Polynomial.aeval (X 1) B := by
  let R := MvPolynomial (Fin 2) K
  let R₁ := MvPolynomial (Fin 1) K
  let e : R ≃ₐ[K] R₁[X] := MvPolynomial.finSuccEquiv K 1
  have hp_natDeg : (e p).natDegree = 1 := by
    rw [← degreeOf_zero_eq_natDegree_finSuccEquiv, hp_deg]
  let a₁ : R₁ := (e p).coeff 1
  let b₁ : R₁ := (e p).coeff 0
  have hep_eq : e p = Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ := by
    have hdeg_le : (e p).natDegree ≤ 1 := by omega
    ext m
    rcases m with _ | _ | m
    · simp [b₁]
    · simp [a₁]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have ha₁_ne : a₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, zero_add] at hep_eq
    have hle : (e p).natDegree = 0 := by rw [hep_eq]; exact Polynomial.natDegree_C _
    omega
  let M : Subalgebra K R :=
    { carrier := { z : R | ∃ F : K[X], p ∣ z - Polynomial.aeval (X 1) F }
      mul_mem' := fun {z₁ z₂} ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ ↦ by
        refine ⟨F₁ * F₂, ?_⟩
        rw [map_mul (Polynomial.aeval (X (1 : Fin 2) : R))]
        set g₁ : R := Polynomial.aeval (X 1) F₁
        set g₂ : R := Polynomial.aeval (X 1) F₂
        have hid : z₁ * z₂ - g₁ * g₂ = (z₁ - g₁) * z₂ + g₁ * (z₂ - g₂) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left h₁ z₂) (dvd_mul_of_dvd_right h₂ _)
      one_mem' := ⟨(1 : K[X]), by simp⟩
      add_mem' := fun {z₁ z₂} ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ ↦ by
        refine ⟨F₁ + F₂, ?_⟩
        rw [map_add (Polynomial.aeval (X 1)), add_sub_add_comm]
        exact dvd_add h₁ h₂
      zero_mem' := ⟨(0 : K[X]), by simp⟩
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, by
        rw [Polynomial.aeval_C (x := X 1) c, sub_self]
        exact dvd_zero p⟩ }
  obtain ⟨Q, hq_eq⟩ := (degreeOf_zero_eq_zero_iff_aeval_X_one q).mp hq_deg
  have hAM : veroneseSubalgebra n K ≤ M := by
    refine veroneseSubalgebra_le_of_veroneseGen_mem n φ M fun j hj ↦ ?_
    rw [hφ j hj]
    rcases eq_or_ne j n with hjn | hjn
    · rw [hjn, Nat.sub_self, pow_zero, one_mul, hq_eq, ← map_pow]
      exact ⟨Q ^ n, by rw [sub_self]; exact dvd_zero p⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      rw [hk, pow_succ']
      exact ⟨p ^ k * q ^ j, by ring⟩
  obtain ⟨F, hF_dvd⟩ := hAM (veroneseGenElem n K 0 (Nat.zero_le n)).2
  rw [veroneseGenElem_coe, Nat.sub_zero, pow_zero, mul_one] at hF_dvd
  have he_aeval : e (Polynomial.aeval (X 1 : R) F) =
      Polynomial.C (R := R₁) (Polynomial.aeval (X 0 : R₁) F) := by
    clear hF_dvd
    induction F using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add (Polynomial.aeval (X 1 : R)), map_add e, ha, hb,
        map_add (Polynomial.aeval (X 0 : R₁)), map_add (Polynomial.C (R := R₁))]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (Polynomial.aeval (X 1 : R)),
        map_pow (Polynomial.aeval (X 1 : R)), Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul e, map_pow e, AlgEquiv.commutes e c,
        show (X (1 : Fin 2) : R) = X (0 : Fin 1).succ from rfl,
        MvPolynomial.finSuccEquiv_X_succ,
        map_mul (Polynomial.aeval (X 0 : R₁)), map_pow (Polynomial.aeval (X 0 : R₁)),
        Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul (Polynomial.C (R := R₁)), map_pow (Polynomial.C (R := R₁))]
      rfl
  have he_dvd :
      e p ∣ (Polynomial.X : R₁[X]) ^ n -
        Polynomial.C (R := R₁) (Polynomial.aeval (X 0 : R₁) F) := by
    have hm : e p ∣ e ((X 0 : R) ^ n - Polynomial.aeval (X 1 : R) F) :=
      map_dvd e.toRingHom hF_dvd
    rwa [map_sub, map_pow, MvPolynomial.finSuccEquiv_X_zero, he_aeval] at hm
  obtain ⟨H, hH⟩ := he_dvd
  have hlc_eq := congr_arg Polynomial.leadingCoeff hH
  have hmonic :
      ((Polynomial.X : R₁[X]) ^ n -
        Polynomial.C (R := R₁) (Polynomial.aeval (X 0 : R₁) F)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hep_monic_lc : (e p).leadingCoeff = a₁ := by
    rw [Polynomial.leadingCoeff, hp_natDeg]
  rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hep_monic_lc] at hlc_eq
  have ha₁_unit : IsUnit a₁ := isUnit_iff_dvd_one.mpr ⟨H.leadingCoeff, hlc_eq⟩
  have ha₁_deg : a₁.totalDegree = 0 := by
    obtain ⟨s, hs⟩ := ha₁_unit.exists_right_inv
    have hdeg := congr_arg totalDegree hs
    rw [totalDegree_mul_of_isDomain ha₁_ne (right_ne_zero_of_mul_eq_one hs),
      totalDegree_one] at hdeg
    omega
  let a : K := a₁.coeff 0
  have ha₁_eq : a₁ = C a := totalDegree_eq_zero_iff_eq_C.mp ha₁_deg
  have ha_ne : a ≠ 0 := fun h0 ↦ ha₁_ne (by simp [ha₁_eq, h0])
  have hb₁_deg0 : degreeOf 0 (e.symm (Polynomial.C b₁)) = 0 := by
    rw [degreeOf_zero_eq_natDegree_finSuccEquiv, e.apply_symm_apply, Polynomial.natDegree_C]
  obtain ⟨B, hB⟩ := (degreeOf_zero_eq_zero_iff_aeval_X_one
    (e.symm (Polynomial.C b₁))).mp hb₁_deg0
  refine ⟨a, B, ha_ne, e.injective ?_⟩
  rw [hep_eq, ha₁_eq, map_add, map_mul, MvPolynomial.finSuccEquiv_X_zero, ← hB,
    e.apply_symm_apply, add_left_inj]
  have hCa : e (C a) = Polynomial.C (C a) := by
    rw [← algebraMap_eq, AlgEquiv.commutes]; rfl
  rw [hCa]

/-- If `ψ(X_0^{n - i} X_1^i) = X_0^{n - i} q^i` with `2 ≤ n` and `degreeOf 0 q = 0`, then
`q = C e * X 1` for some nonzero `e : K`. -/
lemma exists_scalar_X_one_of_veroneseGen_eq {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) (ψ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K)
    {q : MvPolynomial (Fin 2) K} (hq_deg : degreeOf 0 q = 0)
    (hψ : ∀ (i : ℕ) (hi : i ≤ n), (ψ (veroneseGenElem n K i hi) : MvPolynomial (Fin 2) K) =
      (X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * q ^ i) :
    ∃ e : K, e ≠ 0 ∧ q = C e * X 1 := by
  let R := MvPolynomial (Fin 2) K
  let M : Subalgebra K R :=
    { carrier := { z : R | ∃ G : K[X], (X 0 : R) ∣ z - Polynomial.aeval (q ^ n) G }
      mul_mem' := fun {z₁ z₂} ⟨G₁, h₁⟩ ⟨G₂, h₂⟩ ↦ by
        refine ⟨G₁ * G₂, ?_⟩
        rw [map_mul]
        set g₁ := Polynomial.aeval (q ^ n) G₁
        set g₂ := Polynomial.aeval (q ^ n) G₂
        have hid : z₁ * z₂ - g₁ * g₂ = (z₁ - g₁) * z₂ + g₁ * (z₂ - g₂) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left h₁ z₂) (dvd_mul_of_dvd_right h₂ _)
      one_mem' := ⟨(1 : K[X]), by simp⟩
      add_mem' := fun {z₁ z₂} ⟨G₁, h₁⟩ ⟨G₂, h₂⟩ ↦ by
        refine ⟨G₁ + G₂, ?_⟩
        rw [map_add, add_sub_add_comm]
        exact dvd_add h₁ h₂
      zero_mem' := ⟨(0 : K[X]), by simp⟩
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, by
        rw [Polynomial.aeval_C (x := q ^ n) c, sub_self]
        exact dvd_zero _⟩ }
  have hAM : veroneseSubalgebra n K ≤ M := by
    refine veroneseSubalgebra_le_of_veroneseGen_mem n ψ M fun j hj ↦ ?_
    rw [hψ j hj]
    rcases eq_or_ne j n with hjn | hjn
    · rw [hjn, Nat.sub_self, pow_zero, one_mul]
      exact ⟨Polynomial.X, by simp⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      rw [hk, pow_succ']
      exact ⟨(X 0 : R) ^ k * q ^ j, by ring⟩
  obtain ⟨G, hG_dvd⟩ := hAM (veroneseGenElem n K n le_rfl).2
  rw [veroneseGenElem_coe, Nat.sub_self, pow_zero, one_mul] at hG_dvd
  have hqn_eq := hψ n le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hqn_eq
  have hqn_ne : q ^ n ≠ 0 := by
    intro h0
    rw [h0] at hqn_eq
    have hinj := ψ.injective (Subtype.ext (hqn_eq.trans (by simp : (0 : R) = (ψ 0 : R))))
    have hcoeff := congr_arg (fun z : veroneseSubalgebra n K ↦
      (z : R).coeff (Finsupp.single 1 n)) hinj
    rw [veroneseGenElem_coe, Nat.sub_self, pow_zero, one_mul, X_pow_eq_monomial, coeff_monomial,
      ite_eq_left rfl, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  have hq_ne : q ≠ 0 := fun h0 ↦ hqn_ne (by simp [h0]; omega)
  let evY : R →ₐ[K] K[X] := aeval ![0, Polynomial.X]
  have hevY_X0 : evY (X 0 : R) = 0 := by dsimp [evY]; rw [aeval_X]; rfl
  have hevY_X1 : evY (X 1 : R) = Polynomial.X := by dsimp [evY]; rw [aeval_X]; rfl
  have hevY_aeval : ∀ Q : K[X], evY (Polynomial.aeval (q ^ n) Q) = Q.comp (evY q ^ n) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, Polynomial.add_comp]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, map_pow, AlgHom.commutes]
      simp [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_comp]
  obtain ⟨H, hH⟩ := hG_dvd
  have hevG := congr_arg evY hH
  rw [map_sub, map_pow, hevY_X1, map_mul, hevY_X0, zero_mul, hevY_aeval G,
    sub_eq_zero] at hevG
  set Q₀ : K[X] := evY q
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0), Polynomial.comp_zero] at hevG
    have hcoeff := congr_arg (fun f : K[X] ↦ f.coeff n) hevG
    rw [Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_C,
      ite_eq_right (by omega : n ≠ 0)] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg_comp : (G.comp (Q₀ ^ n)).natDegree = G.natDegree * (n * Q₀.natDegree) := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_pow]
  rw [← hevG, Polynomial.natDegree_X_pow] at hdeg_comp
  have hpos_G : 1 ≤ G.natDegree := by
    by_contra h0
    have hG0 : G.natDegree = 0 := by omega
    rw [hG0, zero_mul] at hdeg_comp
    omega
  have hpos_Q : 1 ≤ Q₀.natDegree := by
    by_contra h0
    have hQ0 : Q₀.natDegree = 0 := by omega
    rw [hQ0, mul_zero, mul_zero] at hdeg_comp
    omega
  have hQ₀_deg1 : Q₀.natDegree = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ Q₀.natDegree := by omega
    have hle : 2 * n ≤ G.natDegree * (n * Q₀.natDegree) := by
      calc
        2 * n = 1 * (n * 2) := by ring
        _ ≤ G.natDegree * (n * Q₀.natDegree) :=
            Nat.mul_le_mul hpos_G (Nat.mul_le_mul_left n hge2)
    omega
  have hG_deg1 : G.natDegree = 1 := by
    rw [hQ₀_deg1, mul_one] at hdeg_comp
    have hmul : G.natDegree * n = 1 * n := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hmul
  have hG_eq : G = Polynomial.C (G.coeff 1) * Polynomial.X + Polynomial.C (G.coeff 0) := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hQ₀_eq : Q₀ = Polynomial.C (Q₀.coeff 1) * Polynomial.X + Polynomial.C (Q₀.coeff 0) := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hG1_ne : G.coeff 1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, zero_add] at hG_eq
    have : G.natDegree = 0 := by rw [hG_eq]; exact Polynomial.natDegree_C _
    omega
  have hQ1_ne : Q₀.coeff 1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, zero_add] at hQ₀_eq
    have : Q₀.natDegree = 0 := by rw [hQ₀_eq]; exact Polynomial.natDegree_C _
    omega
  have hcomp_eq : Polynomial.X ^ n =
      Polynomial.C (G.coeff 1) * Q₀ ^ n + Polynomial.C (G.coeff 0) := by
    have hc := hevG
    conv_rhs at hc => rw [hG_eq]
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.C_comp] at hc
    exact hc
  have hQ0_const : Q₀.coeff 0 = 0 := by
    by_contra hb0
    have hcoeff1 := congr_arg (fun f : K[X] ↦ f.coeff 1) hcomp_eq
    rw [Polynomial.coeff_X_pow, ite_eq_right (by omega : 1 ≠ n), Polynomial.coeff_add,
      Polynomial.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero,
      Polynomial.coeff_C_mul] at hcoeff1
    have hpow_coeff1 : (Q₀ ^ n).coeff 1 = (n : K) * Q₀.coeff 0 ^ (n - 1) * Q₀.coeff 1 := by
      have hd1 : (Q₀ ^ n).coeff 1 = ((Q₀ ^ n).derivative).coeff 0 := by
        rw [Polynomial.coeff_derivative]; simp
      have hd2 : Q₀.coeff 1 = (Q₀.derivative).coeff 0 := by
        rw [Polynomial.coeff_derivative]; simp
      rw [hd1, hd2, Polynomial.derivative_pow, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      simp [Polynomial.eval_natCast]
    rw [hpow_coeff1] at hcoeff1
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases mul_eq_zero.mp hcoeff1.symm with hG | h1
    · exact hG1_ne hG
    · rcases mul_eq_zero.mp h1 with h2 | hQ1
      · rcases mul_eq_zero.mp h2 with hn0 | hb
        · exact hn_ne hn0
        · exact hb0 (eq_zero_of_pow_eq_zero hb)
      · exact hQ1_ne hQ1
  have hQ₀_mon : Q₀ = Polynomial.C (Q₀.coeff 1) * Polynomial.X := by
    conv_lhs => rw [hQ₀_eq]
    rw [hQ0_const, map_zero, add_zero]
  have hG0_const : G.coeff 0 = 0 := by
    have heval0 := congr_arg (Polynomial.eval 0) hcomp_eq
    rw [Polynomial.eval_X_pow, zero_pow (by omega : n ≠ 0), Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_C,
      hQ₀_mon, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
      zero_pow (by omega : n ≠ 0), mul_zero, zero_add] at heval0
    exact heval0.symm
  have hGc_eq : G.coeff 1 * Q₀.coeff 1 ^ n = 1 := by
    have hcoeffn := congr_arg (fun f : K[X] ↦ f.coeff n) hcomp_eq
    rw [Polynomial.coeff_X_pow, ite_eq_left rfl, hG0_const, map_zero, add_zero, hQ₀_mon,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one] at hcoeffn
    exact hcoeffn.symm
  obtain ⟨P, hqP⟩ := (degreeOf_zero_eq_zero_iff_aeval_X_one q).mp hq_deg
  have hQ₀_eq_P : Q₀ = P := by
    dsimp only [Q₀]
    rw [hqP]
    clear hqP
    induction P using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes, Polynomial.algebraMap_apply,
        hevY_X1]
      rfl
  refine ⟨Q₀.coeff 1, hQ1_ne, ?_⟩
  have hP_mon : P = Polynomial.C (Q₀.coeff 1) * Polynomial.X := hQ₀_eq_P.symm.trans hQ₀_mon
  rw [hqP, hP_mon, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]

end VeroneseFactorization

end Papers.arxiv_2210_12781
