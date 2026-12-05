module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v1), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Multivariate Polynomial Divisibility and Determinant Factorization

Reusable multivariate polynomial divisibility, partial-degree determinant bounds, variable
substitution invariance, and unique top-weighted-monomial coefficient tracking over commutative
rings and integral domains (`arXiv:2208.04159v1`).

## Main declarations

* **Determinant degree bounds and column divisibility**:
  `Papers.arxiv_2208_04159.degreeOf_det_le`,
  `Papers.arxiv_2208_04159.X_sub_X_pow_dvd_det_of_cols`.
* **Substitution invariance and degree-zero rigidity**:
  `Papers.arxiv_2208_04159.aeval_update_X_eq_self_of_degreeOf_eq_zero`,
  `Papers.arxiv_2208_04159.degreeOf_aeval_eq_zero`,
  `Papers.arxiv_2208_04159.eq_C_of_forall_degreeOf_eq_zero`,
  `Papers.arxiv_2208_04159.degreeOf_eq_zero_of_mul_degreeOf_le`,
  `Papers.arxiv_2208_04159.degreeOf_right_le_of_mul`.
* **Linear difference polynomials `X u - X v`**:
  `Papers.arxiv_2208_04159.X_sub_X_ne_zero`,
  `Papers.arxiv_2208_04159.degreeOf_X_sub_X_left`,
  `Papers.arxiv_2208_04159.degreeOf_X_sub_X_right`,
  `Papers.arxiv_2208_04159.degreeOf_X_sub_X_of_ne`,
  `Papers.arxiv_2208_04159.X_sub_X_dvd_iff`,
  `Papers.arxiv_2208_04159.prime_X_sub_X`,
  `Papers.arxiv_2208_04159.not_dvd_X_sub_X`,
  `Papers.arxiv_2208_04159.not_dvd_of_degreeOf_eq_zero`,
  `Papers.arxiv_2208_04159.prod_X_sub_X_pow_dvd`.
* **Unique top-weighted-monomial tracking & `ℤ`-specialization**:
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial`,
  `Papers.arxiv_2208_04159.hasUniqueTopMonomial_iff`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.coeff_eq`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.weight_lt`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.weight_le`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.eq_of_ne_zero`,
  `Papers.arxiv_2208_04159.hasUniqueTopMonomial_C`,
  `Papers.arxiv_2208_04159.hasUniqueTopMonomial_one`,
  `Papers.arxiv_2208_04159.hasUniqueTopMonomial_monomial`,
  `Papers.arxiv_2208_04159.hasUniqueTopMonomial_X`,
  `Papers.arxiv_2208_04159.hasUniqueTopMonomial_X_sub_X`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.mul`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.C_mul`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.pow`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.prod`,
  `Papers.arxiv_2208_04159.HasUniqueTopMonomial.add_of_weight_lt`,
  `Papers.arxiv_2208_04159.eq_coeff_of_eq_C_mul_hasUniqueTopMonomial`,
  `Papers.arxiv_2208_04159.det_map_eval₂_intCast_ne_zero`.

## Source correspondence

`main.tex` (`arXiv:2208.04159v1`): `Lemma \ref{lm:det}`
multivariable polynomial factorization infrastructure (lines 1208–1310).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

/-! ### Determinant partial-degree bounds and column factor extraction -/

/-- If every entry in column `j` of a square matrix `M` over `MvPolynomial σ R` has degree in `x`
at most `d j`, then `M.det` has degree in `x` at most `∑ j, d j`. -/
theorem degreeOf_det_le {σ ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι (MvPolynomial σ R)) (x : σ) (d : ι → ℕ)
    (hM : ∀ i j, (M i j).degreeOf x ≤ d j) :
    M.det.degreeOf x ≤ ∑ j, d j := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le x Finset.univ _).trans (Finset.sup_le fun π _ ↦ ?_)
  have hcast : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ R) =
      MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : R) :=
    (map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R) (Equiv.Perm.sign π : ℤ)).symm
  rw [hcast]
  refine (MvPolynomial.degreeOf_C_mul_le _ x _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le x Finset.univ _).trans ?_
  exact Finset.sum_le_sum fun j _ ↦ hM (π j) j

/-- If `(X u - X v)` divides every entry in every column `j ∈ s` of a square matrix `M` over
`MvPolynomial σ R`, then `(X u - X v) ^ s.card` divides `M.det`. -/
theorem X_sub_X_pow_dvd_det_of_cols {σ ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {u v : σ} (s : Finset ι) (M : Matrix ι ι (MvPolynomial σ R))
    (hcol : ∀ j ∈ s, ∀ i, (MvPolynomial.X u - MvPolynomial.X v) ∣ M i j) :
    (MvPolynomial.X u - MvPolynomial.X v) ^ s.card ∣ M.det := by
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun π _ ↦ dvd_mul_of_dvd_right ?_ _
  have hsub : (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) ^ s.card ∣
      ∏ j ∈ s, M (π j) j := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd
      (fun _ ↦ MvPolynomial.X u - MvPolynomial.X v) (fun j ↦ M (π j) j)
      fun j hj ↦ hcol j hj (π j)
  refine hsub.trans ?_
  rw [← Finset.prod_sdiff (Finset.subset_univ s)]
  exact dvd_mul_left _ _

/-! ### Variable substitution invariance and degree-zero rigidity -/

/-- Substituting another polynomial for `X x` leaves `p` unchanged whenever `p.degreeOf x = 0`. -/
theorem aeval_update_X_eq_self_of_degreeOf_eq_zero {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {x : σ} {q p : MvPolynomial σ R} (hdeg : p.degreeOf x = 0) :
    MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) x q) p = p := by
  have hx : x ∉ p.vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    exact hdeg
  calc
    MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) x q) p
      = MvPolynomial.eval₂Hom MvPolynomial.C
          (Function.update (MvPolynomial.X (R := R)) x q) p := rfl
    _ = MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X p := by
        refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ ?_) rfl
        have hix : i ≠ x := fun h ↦ hx (h ▸ hi)
        exact Function.update_of_ne hix q MvPolynomial.X
    _ = p := MvPolynomial.eval₂_eta p

/-- If every variable occurring in `p` maps to a polynomial of degree `0` in `x`, then `aeval f p`
has degree `0` in `x`. -/
theorem degreeOf_aeval_eq_zero {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (x : τ) {p : MvPolynomial σ R}
    (h : ∀ y ∈ p.vars, (f y).degreeOf x = 0) :
    (MvPolynomial.aeval f p).degreeOf x = 0 := by
  classical
  rw [MvPolynomial.as_sum p, map_sum, ← Nat.le_zero]
  refine (MvPolynomial.degreeOf_sum_le x p.support _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.degreeOf_C_mul_le _ x _).trans ?_
  rw [Finsupp.prod]
  refine (MvPolynomial.degreeOf_prod_le x m.support _).trans ?_
  refine Nat.le_zero.mpr (Finset.sum_eq_zero fun y hy ↦ ?_)
  have hy_vars : y ∈ p.vars := (MvPolynomial.mem_vars_iff_mem_support y).mpr ⟨m, hm, hy⟩
  exact Nat.le_zero.mp ((MvPolynomial.degreeOf_pow_le x (f y) (m y)).trans (by simp [h y hy_vars]))

/-- A multivariate polynomial whose degree in every variable is `0` is a constant polynomial. -/
theorem eq_C_of_forall_degreeOf_eq_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hdeg : ∀ x, p.degreeOf x = 0) :
    ∃ c : R, p = MvPolynomial.C c := by
  refine ⟨p.coeff 0, MvPolynomial.vars_eq_empty_iff_eq_C.mp ?_⟩
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hx (hdeg x)

/-- Over a commutative semiring without zero divisors, if `h₁ ≠ 0` and
`(h₁ * h₂).degreeOf x ≤ h₁.degreeOf x`, then `h₂.degreeOf x = 0`. -/
theorem degreeOf_eq_zero_of_mul_degreeOf_le {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {h₁ h₂ : MvPolynomial σ R} {x : σ} (h1 : h₁ ≠ 0)
    (hle : (h₁ * h₂).degreeOf x ≤ h₁.degreeOf x) :
    h₂.degreeOf x = 0 := by
  by_cases h2 : h₂ = 0
  · simp [h2]
  · rw [MvPolynomial.degreeOf_mul_eq h1 h2] at hle
    exact Nat.le_zero.mp (Nat.add_le_add_iff_left.mp hle)

/-- Over a commutative semiring without zero divisors, if `h₁ ≠ 0`, then
`h₂.degreeOf x ≤ (h₁ * h₂).degreeOf x`. -/
theorem degreeOf_right_le_of_mul {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {h₁ h₂ : MvPolynomial σ R} (x : σ) (h1 : h₁ ≠ 0) :
    h₂.degreeOf x ≤ (h₁ * h₂).degreeOf x := by
  by_cases h2 : h₂ = 0
  · simp [h2]
  · rw [MvPolynomial.degreeOf_mul_eq h1 h2]
    exact Nat.le_add_left _ _

/-! ### Linear difference polynomials `X u - X v`: degree, divisibility, and primality -/

/-- Over a nontrivial commutative ring, `X u - X v ≠ 0` whenever `u ≠ v`. -/
theorem X_sub_X_ne_zero {σ R : Type*} [CommRing R] [Nontrivial R] {u v : σ} (huv : u ≠ v) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) ≠ 0 := by
  intro h
  exact huv (MvPolynomial.X_injective (sub_eq_zero.mp h))

/-- Over a nontrivial commutative ring, `(X u - X v).degreeOf u = 1` whenever `u ≠ v`. -/
theorem degreeOf_X_sub_X_left {σ R : Type*} [CommRing R] [Nontrivial R] {u v : σ} (huv : u ≠ v) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R).degreeOf u = 1 := by
  rw [sub_eq_add_neg]
  have hlt : (-MvPolynomial.X v : MvPolynomial σ R).degreeOf u <
      (MvPolynomial.X u : MvPolynomial σ R).degreeOf u := by
    rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X_of_ne huv,
      MvPolynomial.degreeOf_X_self]
    exact Nat.zero_lt_one
  rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt hlt, MvPolynomial.degreeOf_X_self]

/-- Over a nontrivial commutative ring, `(X u - X v).degreeOf v = 1` whenever `u ≠ v`. -/
theorem degreeOf_X_sub_X_right {σ R : Type*} [CommRing R] [Nontrivial R] {u v : σ} (huv : u ≠ v) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R).degreeOf v = 1 := by
  rw [← MvPolynomial.degreeOf_neg, neg_sub]
  exact degreeOf_X_sub_X_left huv.symm

/-- For `w ≠ u` and `w ≠ v`, `(X u - X v).degreeOf w = 0`. -/
theorem degreeOf_X_sub_X_of_ne {σ R : Type*} [CommRing R] {u v w : σ}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R).degreeOf w = 0 := by
  refine Nat.le_zero.mp ((MvPolynomial.degreeOf_sub_le w _ _).trans ?_)
  rw [MvPolynomial.degreeOf_X_of_ne hwu, MvPolynomial.degreeOf_X_of_ne hwv, max_self]

private noncomputable def splitVarEquiv (R : Type*) [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (u : σ) : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {w : σ // w ≠ u} R) :=
  (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe u).symm).trans
    (MvPolynomial.optionEquivLeft R {w : σ // w ≠ u})

private theorem splitVarEquiv_X_self {σ R : Type*} [DecidableEq σ] [CommSemiring R] (u : σ) :
    splitVarEquiv R u (MvPolynomial.X u) = Polynomial.X := by
  simp [splitVarEquiv]

private theorem splitVarEquiv_X_of_ne {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {u w : σ} (hw : w ≠ u) :
    splitVarEquiv R u (MvPolynomial.X w) = Polynomial.C (MvPolynomial.X ⟨w, hw⟩) := by
  simp [splitVarEquiv, Equiv.optionSubtypeNe_symm_of_ne hw]

private theorem rename_eval_splitVarEquiv {σ R : Type*} [DecidableEq σ] [CommRing R]
    {u v : σ} (huv : u ≠ v) (p : MvPolynomial σ R) :
    MvPolynomial.rename Subtype.val
        ((splitVarEquiv R u p).eval (MvPolynomial.X ⟨v, huv.symm⟩)) =
      MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) u (MvPolynomial.X v)) p := by
  let v' : {w : σ // w ≠ u} := ⟨v, huv.symm⟩
  let f : MvPolynomial σ R →+* MvPolynomial σ R :=
    (MvPolynomial.rename Subtype.val).toRingHom.comp
      ((Polynomial.evalRingHom (MvPolynomial.X v')).comp
        (splitVarEquiv R u).toRingEquiv.toRingHom)
  have hcomp : f =
      (MvPolynomial.aeval
        (Function.update (MvPolynomial.X (R := R)) u (MvPolynomial.X v))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, splitVarEquiv]
    · intro w
      by_cases hwu : w = u
      · subst hwu
        simp [f, v', splitVarEquiv_X_self]
      · simp [f, splitVarEquiv_X_of_ne hwu, Function.update_of_ne hwu]
  simpa [f, v'] using RingHom.congr_fun hcomp p

/-- Divisibility by `X u - X v` is equivalent to vanishing after replacing `X u` by `X v`. -/
theorem X_sub_X_dvd_iff {σ R : Type*} [DecidableEq σ] [CommRing R]
    {u v : σ} (huv : u ≠ v) (p : MvPolynomial σ R) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) ∣ p ↔
      MvPolynomial.aeval
        (Function.update (MvPolynomial.X (R := R)) u (MvPolynomial.X v)) p = 0 := by
  let v' : {w : σ // w ≠ u} := ⟨v, huv.symm⟩
  have hmap : splitVarEquiv R u (MvPolynomial.X u - MvPolynomial.X v) =
      Polynomial.X - Polynomial.C (MvPolynomial.X v') := by
    rw [map_sub, splitVarEquiv_X_self, splitVarEquiv_X_of_ne huv.symm]
  have hdvd : (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) ∣ p ↔
      Polynomial.X - Polynomial.C (MvPolynomial.X v') ∣ splitVarEquiv R u p := by
    rw [← hmap]
    exact (_root_.map_dvd_iff (splitVarEquiv R u)).symm
  rw [hdvd, ← Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C _),
    Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.C_eq_zero,
    ← MvPolynomial.rename_eq_zero_iff_of_injective _ Subtype.val_injective,
    rename_eval_splitVarEquiv huv p]

/-- Over an integral domain, `X u - X v` is prime whenever `u ≠ v`. -/
theorem prime_X_sub_X {σ R : Type*} [CommRing R] [IsDomain R] {u v : σ} (huv : u ≠ v) :
    Prime (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) := by
  classical
  let v' : {w : σ // w ≠ u} := ⟨v, huv.symm⟩
  have hprime : Prime (Polynomial.X - Polynomial.C (MvPolynomial.X v') :
      Polynomial (MvPolynomial {w : σ // w ≠ u} R)) :=
    Polynomial.prime_X_sub_C _
  have hmap : splitVarEquiv R u (MvPolynomial.X u - MvPolynomial.X v) =
      Polynomial.X - Polynomial.C (MvPolynomial.X v') := by
    rw [map_sub, splitVarEquiv_X_self, splitVarEquiv_X_of_ne huv.symm]
  rw [← hmap] at hprime
  exact (MulEquiv.prime_iff (splitVarEquiv R u).toRingEquiv.toMulEquiv).mp hprime

/-- Two distinct unordered pairs `{u₁, v₁} ≠ {u₂, v₂}` give non-dividing linear differences
`¬ (X u₁ - X v₁) ∣ (X u₂ - X v₂)` over any nontrivial commutative ring. -/
theorem not_dvd_X_sub_X {σ R : Type*} [CommRing R] [Nontrivial R] {u₁ v₁ u₂ v₂ : σ}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (hne : ({u₁, v₁} : Set σ) ≠ {u₂, v₂}) :
    ¬ (MvPolynomial.X u₁ - MvPolynomial.X v₁ : MvPolynomial σ R) ∣
      (MvPolynomial.X u₂ - MvPolynomial.X v₂) := by
  classical
  intro hdvd
  have haeval := (X_sub_X_dvd_iff h1 _).mp hdvd
  simp only [map_sub, MvPolynomial.aeval_X] at haeval
  have heq := sub_eq_zero.mp haeval
  by_cases hu : u₂ = u₁ <;> by_cases hv : v₂ = u₁
  · exact h2 (hu.trans hv.symm)
  · rw [hu, Function.update_self, Function.update_of_ne hv] at heq
    have hv12 : v₁ = v₂ := MvPolynomial.X_injective heq
    exact hne (by rw [hu, hv12])
  · rw [hv, Function.update_self, Function.update_of_ne hu] at heq
    have hu21 : u₂ = v₁ := MvPolynomial.X_injective heq
    exact hne (by rw [← hv, ← hu21, Set.pair_comm])
  · rw [Function.update_of_ne hu, Function.update_of_ne hv] at heq
    exact h2 (MvPolynomial.X_injective heq)

/-- If `p ≠ 0` has degree `0` in `u` and `u ≠ v`, then `(X u - X v)` does not divide `p`. -/
theorem not_dvd_of_degreeOf_eq_zero {σ R : Type*} [CommRing R] {u v : σ} (huv : u ≠ v)
    {p : MvPolynomial σ R} (hp0 : p ≠ 0) (hdeg : p.degreeOf u = 0) :
    ¬ (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R) ∣ p := by
  classical
  intro hdvd
  have haeval := (X_sub_X_dvd_iff huv p).mp hdvd
  rw [aeval_update_X_eq_self_of_degreeOf_eq_zero hdeg] at haeval
  exact hp0 haeval

/-- Over an integral domain, if `p` is divisible by `(X (f a) - X (g a)) ^ e a` for each
`a ∈ s`, with `f a ≠ g a` and pairwise distinct unordered pairs `{f a, g a}`, then `p` is
divisible by the product `∏ a ∈ s, (X (f a) - X (g a)) ^ e a`. -/
theorem prod_X_sub_X_pow_dvd {σ ι R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f g : ι → σ) (e : ι → ℕ) (p : MvPolynomial σ R)
    (hne : ∀ a ∈ s, f a ≠ g a)
    (hinj : Set.InjOn (fun a ↦ ({f a, g a} : Set σ)) s)
    (hdvd : ∀ a ∈ s, (MvPolynomial.X (f a) - MvPolynomial.X (g a) : MvPolynomial σ R) ^ e a ∣ p) :
    (∏ a ∈ s, (MvPolynomial.X (f a) - MvPolynomial.X (g a)) ^ e a) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hne_s : ∀ b ∈ s', f b ≠ g b := fun b hb ↦ hne b (Finset.mem_insert_of_mem hb)
    have hinj_s : Set.InjOn (fun b ↦ ({f b, g b} : Set σ)) s' :=
      hinj.mono (Finset.subset_insert a s')
    have hdvd_s : ∀ b ∈ s',
        (MvPolynomial.X (f b) - MvPolynomial.X (g b) : MvPolynomial σ R) ^ e b ∣ p :=
      fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb)
    obtain ⟨q, hq⟩ := ih hne_s hinj_s hdvd_s
    have hpa : (MvPolynomial.X (f a) - MvPolynomial.X (g a) : MvPolynomial σ R) ^ e a ∣
        (∏ b ∈ s', (MvPolynomial.X (f b) - MvPolynomial.X (g b)) ^ e b) * q := by
      rw [← hq]
      exact hdvd a (Finset.mem_insert_self a s')
    have hp_prime : Prime (MvPolynomial.X (f a) - MvPolynomial.X (g a) : MvPolynomial σ R) :=
      prime_X_sub_X (hne a (Finset.mem_insert_self a s'))
    have hndvd : ¬ (MvPolynomial.X (f a) - MvPolynomial.X (g a) : MvPolynomial σ R) ∣
        ∏ b ∈ s', (MvPolynomial.X (f b) - MvPolynomial.X (g b)) ^ e b := by
      refine Prime.not_dvd_finsetProd hp_prime fun b hb hdvd_b ↦ ?_
      have hdvd_lin := hp_prime.dvd_of_dvd_pow hdvd_b
      have hne_pair : ({f a, g a} : Set σ) ≠ {f b, g b} :=
        hinj.ne (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))
      exact not_dvd_X_sub_X (hne a (Finset.mem_insert_self a s')) (hne_s b hb) hne_pair hdvd_lin
    obtain ⟨r, hr⟩ := hp_prime.pow_dvd_of_dvd_mul_left (e a) hndvd hpa
    refine ⟨r, ?_⟩
    rw [Finset.prod_insert ha, hq, hr]
    ring

/-! ### Unique top-weighted-monomial tracking -/

/-- `HasUniqueTopMonomial w p m c` asserts that the `m`-th coefficient of `p` is `c`, and every
other monomial `n ∈ p.support` has strictly smaller `w`-weight than `m`. -/
def HasUniqueTopMonomial {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (p : MvPolynomial σ R) (m : σ →₀ ℕ) (c : R) : Prop :=
  p.coeff m = c ∧ ∀ n ∈ p.support, n ≠ m → Finsupp.weight w n < Finsupp.weight w m

/-- Characterization of `HasUniqueTopMonomial`. -/
theorem hasUniqueTopMonomial_iff {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R} :
    HasUniqueTopMonomial w p m c ↔
      p.coeff m = c ∧ ∀ n ∈ p.support, n ≠ m → Finsupp.weight w n < Finsupp.weight w m :=
  Iff.rfl

/-- Extracts the coefficient equality `p.coeff m = c` from `HasUniqueTopMonomial`. -/
theorem HasUniqueTopMonomial.coeff_eq {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R}
    (hp : HasUniqueTopMonomial w p m c) :
    p.coeff m = c :=
  hp.1

/-- Strict weight bound for any monomial in `p.support` distinct from `m`. -/
theorem HasUniqueTopMonomial.weight_lt {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R}
    (hp : HasUniqueTopMonomial w p m c) {n : σ →₀ ℕ} (hn : n ∈ p.support) (hnm : n ≠ m) :
    Finsupp.weight w n < Finsupp.weight w m :=
  hp.2 n hn hnm

/-- Weak weight bound for any monomial in `p.support`. -/
theorem HasUniqueTopMonomial.weight_le {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R}
    (hp : HasUniqueTopMonomial w p m c) {n : σ →₀ ℕ} (hn : n ∈ p.support) :
    Finsupp.weight w n ≤ Finsupp.weight w m := by
  by_cases hnm : n = m
  · subst hnm
    exact le_rfl
  · exact (hp.weight_lt hn hnm).le

/-- Uniqueness of the nonzero top monomial and its coefficient. -/
theorem HasUniqueTopMonomial.eq_of_ne_zero {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p : MvPolynomial σ R} {m₁ m₂ : σ →₀ ℕ} {c₁ c₂ : R}
    (h1 : HasUniqueTopMonomial w p m₁ c₁) (h2 : HasUniqueTopMonomial w p m₂ c₂)
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) :
    m₁ = m₂ ∧ c₁ = c₂ := by
  have hm1 : m₁ ∈ p.support := MvPolynomial.mem_support_iff.mpr (h1.coeff_eq.symm ▸ hc1)
  have hm2 : m₂ ∈ p.support := MvPolynomial.mem_support_iff.mpr (h2.coeff_eq.symm ▸ hc2)
  by_cases hm_eq : m₁ = m₂
  · subst hm_eq
    exact ⟨rfl, h1.coeff_eq.symm.trans h2.coeff_eq⟩
  · exfalso
    exact lt_asymm (h2.weight_lt hm1 hm_eq) (h1.weight_lt hm2 (Ne.symm hm_eq))

/-- A constant polynomial `C c` has unique top monomial `0` with coefficient `c`. -/
theorem hasUniqueTopMonomial_C {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (c : R) :
    HasUniqueTopMonomial w (MvPolynomial.C c : MvPolynomial σ R) 0 c := by
  classical
  refine ⟨by simp, fun n hn hnm ↦ ?_⟩
  exfalso
  rw [MvPolynomial.C_apply] at hn
  exact hnm (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn))

/-- The multiplicative identity `1` has unique top monomial `0` with coefficient `1`. -/
theorem hasUniqueTopMonomial_one {σ R : Type*} [CommSemiring R] (w : σ → ℕ) :
    HasUniqueTopMonomial w (1 : MvPolynomial σ R) 0 1 := by
  rw [← MvPolynomial.C_1]
  exact hasUniqueTopMonomial_C w 1

/-- A single monomial `monomial m c` has unique top monomial `m` with coefficient `c`. -/
theorem hasUniqueTopMonomial_monomial {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (m : σ →₀ ℕ) (c : R) :
    HasUniqueTopMonomial w (MvPolynomial.monomial m c : MvPolynomial σ R) m c := by
  classical
  refine ⟨by simp, fun n hn hnm ↦ ?_⟩
  exfalso
  exact hnm (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn))

/-- A single variable `X u` has unique top monomial `Finsupp.single u 1` with coefficient `1`. -/
theorem hasUniqueTopMonomial_X {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (u : σ) :
    HasUniqueTopMonomial w (MvPolynomial.X u : MvPolynomial σ R) (Finsupp.single u 1) 1 :=
  hasUniqueTopMonomial_monomial w (Finsupp.single u 1) 1

/-- If `w v < w u`, then `X u - X v` has unique top monomial `Finsupp.single u 1` with
coefficient `1`. -/
theorem hasUniqueTopMonomial_X_sub_X {σ R : Type*} [CommRing R] {u v : σ} {w : σ → ℕ}
    (hw : w v < w u) :
    HasUniqueTopMonomial w (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ R)
      (Finsupp.single u 1) 1 := by
  classical
  have huv : u ≠ v := fun h ↦ (lt_irrefl (w u)) (h ▸ hw)
  have hsingle : Finsupp.single v (1 : ℕ) ≠ Finsupp.single u 1 := by
    intro h
    have hv := DFunLike.congr_fun h v
    simp [huv.symm] at hv
  refine ⟨?_, fun n hn hnm ↦ ?_⟩
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_same, MvPolynomial.coeff_X,
      ite_eq_right hsingle, sub_zero]
  · have hsub : n ∈ ({Finsupp.single u 1} : Finset (σ →₀ ℕ)) ∪ {Finsupp.single v 1} := by
      have h1 := MvPolynomial.support_sub σ (MvPolynomial.X u : MvPolynomial σ R)
        (MvPolynomial.X v) hn
      rcases Finset.mem_union.mp h1 with hu | hv
      · rw [MvPolynomial.X] at hu
        exact Finset.mem_union_left _ (MvPolynomial.support_monomial_subset hu)
      · rw [MvPolynomial.X] at hv
        exact Finset.mem_union_right _ (MvPolynomial.support_monomial_subset hv)
    rcases Finset.mem_union.mp hsub with hu | hv
    · exact absurd (Finset.mem_singleton.mp hu) hnm
    · rw [Finset.mem_singleton.mp hv, Finsupp.weight_single, Finsupp.weight_single, one_smul,
        one_smul]
      exact hw

/-- Products preserve `HasUniqueTopMonomial`, adding exponents and multiplying coefficients. -/
theorem HasUniqueTopMonomial.mul {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {p q : MvPolynomial σ R} {m₁ m₂ : σ →₀ ℕ} {c d : R}
    (hp : HasUniqueTopMonomial w p m₁ c) (hq : HasUniqueTopMonomial w q m₂ d) :
    HasUniqueTopMonomial w (p * q) (m₁ + m₂) (c * d) := by
  classical
  refine ⟨?_, fun n hn hnm ↦ ?_⟩
  · have hsingle : (p * q).coeff (m₁ + m₂) = p.coeff m₁ * q.coeff m₂ := by
      rw [MvPolynomial.coeff_mul]
      have hm_mem : (m₁, m₂) ∈ Finset.antidiagonal (m₁ + m₂) :=
        Finset.mem_antidiagonal.mpr rfl
      refine Finset.sum_eq_single_of_mem (m₁, m₂) hm_mem ?_
      rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_contra hnz
      have ha : a ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
      have hb : b ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
      have hlt : Finsupp.weight w (a + b) < Finsupp.weight w (m₁ + m₂) := by
        rw [map_add, map_add]
        by_cases ha_eq : a = m₁
        · have hb_ne : b ≠ m₂ := fun hb_eq ↦ hne (Prod.ext ha_eq hb_eq)
          exact Nat.add_lt_add_of_le_of_lt (ha_eq ▸ le_rfl) (hq.weight_lt hb hb_ne)
        · exact Nat.add_lt_add_of_lt_of_le (hp.weight_lt ha ha_eq) (hq.weight_le hb)
      rw [hab] at hlt
      exact (lt_irrefl _) hlt
    rw [hsingle, hp.coeff_eq, hq.coeff_eq]
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hn
    obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hb : b ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    rw [← hab, map_add, map_add]
    by_cases ha_eq : a = m₁
    · have hb_ne : b ≠ m₂ := fun hb_eq ↦ hnm (hab ▸ congrArg₂ (· + ·) ha_eq hb_eq)
      exact Nat.add_lt_add_of_le_of_lt (ha_eq ▸ le_rfl) (hq.weight_lt hb hb_ne)
    · exact Nat.add_lt_add_of_lt_of_le (hp.weight_lt ha ha_eq) (hq.weight_le hb)

/-- Scalar multiplication by `C c` preserves the unique top monomial while multiplying its
coefficient by `c`. -/
theorem HasUniqueTopMonomial.C_mul {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {p : MvPolynomial σ R} {m : σ →₀ ℕ} {c d : R}
    (hp : HasUniqueTopMonomial w p m d) :
    HasUniqueTopMonomial w (MvPolynomial.C c * p) m (c * d) := by
  simpa using (hasUniqueTopMonomial_C w c).mul hp

/-- Natural powers preserve `HasUniqueTopMonomial`, scaling exponents by `k` and raising the
coefficient to `c ^ k`. -/
theorem HasUniqueTopMonomial.pow {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {p : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R}
    (hp : HasUniqueTopMonomial w p m c) (k : ℕ) :
    HasUniqueTopMonomial w (p ^ k) (k • m) (c ^ k) := by
  induction k with
  | zero => simpa using hasUniqueTopMonomial_one w
  | succ k ih =>
    rw [pow_succ, pow_succ, add_smul, one_smul]
    exact ih.mul hp

/-- Finite products preserve `HasUniqueTopMonomial`, summing exponents and multiplying
coefficients. -/
theorem HasUniqueTopMonomial.prod {σ ι R : Type*} [CommSemiring R] {w : σ → ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (m : ι → (σ →₀ ℕ)) (c : ι → R)
    (h : ∀ a ∈ s, HasUniqueTopMonomial w (f a) (m a) (c a)) :
    HasUniqueTopMonomial w (∏ a ∈ s, f a) (∑ a ∈ s, m a) (∏ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasUniqueTopMonomial_one w
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s')).mul
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Adding lower-weight terms preserves `HasUniqueTopMonomial`. -/
theorem HasUniqueTopMonomial.add_of_weight_lt {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {p q : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R}
    (hp : HasUniqueTopMonomial w p m c)
    (hq : ∀ n ∈ q.support, Finsupp.weight w n < Finsupp.weight w m) :
    HasUniqueTopMonomial w (p + q) m c := by
  classical
  have hqm : q.coeff m = 0 := by
    by_contra hnz
    exact (lt_irrefl _) (hq m (MvPolynomial.mem_support_iff.mpr hnz))
  refine ⟨?_, fun n hn hnm ↦ ?_⟩
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.coeff_eq, hqm, add_zero]
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with hp_mem | hq_mem
    · exact hp.weight_lt hp_mem hnm
    · exact hq n hq_mem

/-- If `p = C c * h` and `h` has unique top monomial `m` with coefficient `1`, then
`c = p.coeff m`. -/
theorem eq_coeff_of_eq_C_mul_hasUniqueTopMonomial {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {p h : MvPolynomial σ R} {m : σ →₀ ℕ} {c : R}
    (hp : p = MvPolynomial.C c * h) (hh : HasUniqueTopMonomial w h m 1) :
    c = p.coeff m := by
  have hch : HasUniqueTopMonomial w (MvPolynomial.C c * h) m (c * 1) := hh.C_mul
  rw [mul_one, ← hp] at hch
  exact hch.coeff_eq.symm

/-- If an integer-coefficient polynomial matrix `M` has determinant
`C c * ∏ (X (f a) - X (g a)) ^ e a` with `c = 1 ∨ c = -1`, then its specialization under any
valuation `val : σ → S` into an integral domain `S` satisfying `val (f a) ≠ val (g a)` for all
`a ∈ s` has nonzero determinant. -/
theorem det_map_eval₂_intCast_ne_zero {σ ι S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing S] [IsDomain S] (M : Matrix ι ι (MvPolynomial σ ℤ)) (val : σ → S)
    {ι' : Type*} (s : Finset ι') (f g : ι' → σ) (e : ι' → ℕ) {c : ℤ}
    (hdet : M.det = MvPolynomial.C c *
      ∏ a ∈ s, (MvPolynomial.X (f a) - MvPolynomial.X (g a)) ^ e a)
    (hc : c = 1 ∨ c = -1) (hval : ∀ a ∈ s, val (f a) ≠ val (g a)) :
    (M.map (MvPolynomial.eval₂ (Int.castRingHom S) val)).det ≠ 0 := by
  let φ : MvPolynomial σ ℤ →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) val
  have hmap : (M.map (MvPolynomial.eval₂ (Int.castRingHom S) val)).det = φ M.det := by
    simpa [φ] using (RingHom.map_det φ M).symm
  rw [hmap, hdet, map_mul, map_prod]
  refine mul_ne_zero ?_ ?_
  · have hc_eq : φ (MvPolynomial.C c) = (c : S) := by
      simp [φ]
    rw [hc_eq]
    rcases hc with rfl | rfl <;> simp
  · rw [Finset.prod_ne_zero_iff]
    intro a ha
    rw [map_pow, map_sub]
    have hxa : φ (MvPolynomial.X (f a)) = val (f a) := by simp [φ]
    have hxb : φ (MvPolynomial.X (g a)) = val (g a) := by simp [φ]
    rw [hxa, hxb]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hval a ha))

end Papers.arxiv_2208_04159
