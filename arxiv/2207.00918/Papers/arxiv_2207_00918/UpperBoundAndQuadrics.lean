module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear families of smooth hypersurfaces over finitely generated fields",
   arXiv:2207.00918, https://arxiv.org/abs/2207.00918. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00918.SmoothLinearSystem
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Perfect

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Upper Bound on Smooth Linear Systems and Characteristic-2 Quadrics

This module formalizes the upper bound on the dimension of `K`-smooth linear systems, the
characteristic-2 quadric obstruction in odd projective dimension, and the characteristic-3 plane
cubic example from Asgarli, Ghioca, and Reichstein, *Linear families of smooth hypersurfaces over
finitely generated fields* (`arXiv:2207.00918`):

- `truncCoord` and `truncMap`: the `K`-linear truncation map extracting the degree-`d` part
  divisible by `x₀^{d-1}`, together with `truncMap_monomial`, `truncMap_two_eq`, and
  `truncCoord_eq_zero_iff_singular_at_e0`.
- `not_isKSmoothLinearSystem_of_le`: no `K`-smooth linear system of degree `d ≥ 2` and projective
  dimension `r ≥ n + 1` exists in `ℙ^n` over any field `K`.
- `exists_singular_point_add_sq_of_charP_two` and `not_isKSmoothHypersurface_add_sq_of_charP_two`:
  every quadric `x₀² + G(x₁, …, x_n)` in odd projective dimension `n` over a field of
  characteristic `2` is singular at some point over `AlgebraicClosure K` (and over `K` itself when
  `K` is perfect, via `exists_rational_singular_point_add_sq_of_charP_two`), whereas in even
  projective dimension `2k` the quadric `smoothEvenQuadric K k` is smooth.
- `not_isKSmoothLinearSystem_quadric_of_odd_of_charP_two` and `not_forall_ge_two_thm_quadrics`:
  no `n`-dimensional `K`-smooth linear system of quadrics exists in `ℙ^n` for odd `n` and
  `char(K) = 2`, together with a counterexample in degree `4` over `𝔽₂` showing that the degree
  hypothesis `d = 2` cannot be relaxed to `d ≥ 2`.
- `example9F` and `example9_isKSmoothLinearSystem`: a `2`-dimensional `𝔽₃`-smooth linear system of
  plane cubics in `ℙ²`, showing that the condition `p ∤ gcd(d, n + 1)` is not necessary when
  `p = 3`.

## Source correspondence

- `main.tex`, Section 2 (`sect:main-result`, lines 138–160) and
  Section 5 (`sect:quadrics`, lines 291–401).

## Formalization Notes

- In `main.tex` (Section 5, lines 295–299), the nonexistence
  theorem for `n`-dimensional `K`-smooth linear systems in odd projective dimension `n` over a
  field `K` of characteristic `2` is stated "for any `d ≥ 2`", even though the proof and
  surrounding prose restrict to quadrics (`d = 2`). Here
  `not_isKSmoothLinearSystem_quadric_of_odd_of_charP_two` proves the theorem for `d = 2`, while
  `not_forall_ge_two_thm_quadrics` disproves the universal statement for `d ≥ 2` via a
  `1`-dimensional `𝔽₂`-smooth linear system of quartics in `ℙ¹`.
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2207_00918

section UpperBound

/-- Coordinate vector in `K^{n+1}` of the degree-`d` truncation along `x₀^{d-1}`, extracting the
coefficient of `x₀^d` at index `0` and of `x₀^{d-1} x_j` at index `j ≠ 0`. -/
noncomputable def truncCoord (n d : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin (n + 1)) K →ₗ[K] (Fin (n + 1) → K) where
  toFun F j :=
    if j = 0 then F.coeff (Finsupp.single 0 d)
    else F.coeff (Finsupp.single 0 (d - 1) + Finsupp.single j 1)
  map_add' F G := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  map_smul' c F := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]

@[simp, grind =]
theorem truncCoord_apply_zero (n d : ℕ) (K : Type*) [Field K]
    (F : MvPolynomial (Fin (n + 1)) K) :
    truncCoord n d K F 0 = F.coeff (Finsupp.single 0 d) := by
  simp [truncCoord]

@[simp, grind =]
theorem truncCoord_apply_succ (n d : ℕ) (K : Type*) [Field K]
    (F : MvPolynomial (Fin (n + 1)) K) (j : Fin n) :
    truncCoord n d K F j.succ = F.coeff (Finsupp.single 0 (d - 1) + Finsupp.single j.succ 1) := by
  simp [truncCoord, Fin.succ_ne_zero j]

theorem truncCoord_apply_ne_zero {n d : ℕ} {K : Type*} [Field K]
    (F : MvPolynomial (Fin (n + 1)) K) {j : Fin (n + 1)} (hj : j ≠ 0) :
    truncCoord n d K F j = F.coeff (Finsupp.single 0 (d - 1) + Finsupp.single j 1) := by
  simp [truncCoord, hj]

/-- Polynomial truncation map sending `F` to its degree-`d` part divisible by `x₀^{d-1}`. -/
noncomputable def truncMap (n d : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin (n + 1)) K →ₗ[K] MvPolynomial (Fin (n + 1)) K where
  toFun F := truncCoord n d K F 0 • X 0 ^ d +
    ∑ j : Fin n, truncCoord n d K F j.succ • (X 0 ^ (d - 1) * X j.succ)
  map_add' F G := by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c F := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      RingHom.id_apply, smul_add]

/-- On a monomial of degree `d ≥ 1`, `truncMap` keeps the monomial when the exponent of `x₀` is at
least `d - 1` and annihilates it otherwise. -/
theorem truncMap_monomial (n d : ℕ) (K : Type*) [Field K] (hd : 1 ≤ d)
    {s : Fin (n + 1) →₀ ℕ} (hs : s.degree = d) (c : K) :
    truncMap n d K (monomial s c) = if d - 1 ≤ s 0 then monomial s c else 0 := by
  classical
  have hsum : s 0 + ∑ j : Fin n, s j.succ = d := by
    rw [← Fin.sum_univ_succ (f := fun i ↦ s i), ← Finsupp.degree_eq_sum]
    exact hs
  have h0_eq : X (R := K) (0 : Fin (n + 1)) ^ d = monomial (Finsupp.single 0 d) 1 := by
    rw [X_pow_eq_monomial]
  have hj_eq : ∀ j : Fin n, X (R := K) (0 : Fin (n + 1)) ^ (d - 1) * X j.succ =
      monomial (Finsupp.single 0 (d - 1) + Finsupp.single j.succ 1) 1 := fun j ↦ by
    have hXj : X (R := K) j.succ = monomial (Finsupp.single j.succ 1) 1 := rfl
    rw [X_pow_eq_monomial, hXj, monomial_mul_monomial, one_mul]
  change truncCoord n d K (monomial s c) 0 • X 0 ^ d +
      ∑ j : Fin n, truncCoord n d K (monomial s c) j.succ • (X 0 ^ (d - 1) * X j.succ) =
    if d - 1 ≤ s 0 then monomial s c else 0
  simp_rw [truncCoord_apply_zero, truncCoord_apply_succ, coeff_monomial, h0_eq, hj_eq,
    smul_monomial, smul_eq_mul, mul_one]
  by_cases hge : d - 1 ≤ s 0
  · rw [ite_eq_left hge]
    have hcases : s 0 = d ∨ s 0 = d - 1 := by omega
    rcases hcases with hs0 | hs0
    · have hrest : ∑ j : Fin n, s j.succ = 0 := by omega
      have hj0 : ∀ j : Fin n, s j.succ = 0 := fun j ↦
        Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_univ j)
      have hs_single : s = Finsupp.single 0 d := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [hs0]
        · simp [hj0 j]
      have hj_ne : ∀ j : Fin n, s ≠ Finsupp.single 0 (d - 1) + Finsupp.single j.succ 1 := by
        intro j hj
        have hval := DFunLike.congr_fun hj j.succ
        simp [hj0 j] at hval
      rw [ite_eq_left hs_single]
      have hsum0 : ∑ x : Fin n, (monomial (Finsupp.single 0 (d - 1) + Finsupp.single x.succ 1))
          (if s = Finsupp.single 0 (d - 1) + Finsupp.single x.succ 1 then c else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (hj_ne j), monomial_zero]
      rw [hsum0, add_zero, hs_single]
    · have hrest : ∑ j : Fin n, s j.succ = 1 := by omega
      obtain ⟨j₀, _, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
        ∑ j ∈ (Finset.univ : Finset (Fin n)), s j.succ ≠ 0)
      have hj₀_le : s j₀.succ ≤ ∑ j : Fin n, s j.succ :=
        Finset.single_le_sum (f := fun j : Fin n ↦ s j.succ) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j₀)
      have hj₀ : s j₀.succ = 1 := by omega
      have hj_other : ∀ j : Fin n, j ≠ j₀ → s j.succ = 0 := by
        intro j hij
        have hle2 : s j₀.succ + s j.succ ≤ ∑ m : Fin n, s m.succ :=
          Finset.add_le_sum (f := fun m : Fin n ↦ s m.succ) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j₀) (Finset.mem_univ j) hij.symm
        omega
      have hs_single : s = Finsupp.single 0 (d - 1) + Finsupp.single j₀.succ 1 := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [hs0]
        · by_cases hij : j = j₀
          · subst hij; simp [hj₀]
          · simp [hij, hj_other j hij]
      have h0_ne : s ≠ Finsupp.single (0 : Fin (n + 1)) d := by
        intro h
        have hval := DFunLike.congr_fun h 0
        simp only [Finsupp.single_eq_same] at hval
        omega
      rw [ite_eq_right h0_ne, monomial_zero, zero_add, Finset.sum_eq_single j₀]
      · rw [ite_eq_left hs_single, hs_single]
      · intro j _ hij
        have hj_ne : s ≠ Finsupp.single 0 (d - 1) + Finsupp.single j.succ 1 := by
          intro h
          have hval := DFunLike.congr_fun h j.succ
          have hzero : s j.succ = 0 := hj_other j hij
          simp [hzero] at hval
        rw [ite_eq_right hj_ne, monomial_zero]
      · intro hj₀_mem
        exact absurd (Finset.mem_univ j₀) hj₀_mem
  · rw [ite_eq_right hge]
    have h0_ne : s ≠ Finsupp.single (0 : Fin (n + 1)) d := by
      intro h
      have hval := DFunLike.congr_fun h 0
      simp only [Finsupp.single_eq_same] at hval
      omega
    have hj_ne : ∀ j : Fin n, s ≠ Finsupp.single 0 (d - 1) + Finsupp.single j.succ 1 := by
      intro j h
      have hval := DFunLike.congr_fun h 0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm, add_zero] at hval
      omega
    rw [ite_eq_right h0_ne, monomial_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (hj_ne j), monomial_zero]

/-- In degree `2`, `truncMap` removes the `x₀`-free part `F(0, x₁, …, x_n)` from `F`. -/
theorem truncMap_two_eq (n : ℕ) (K : Type*) [Field K]
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous 2) :
    truncMap n 2 K F =
      F - aeval (Fin.cons (0 : MvPolynomial (Fin (n + 1)) K) (fun j : Fin n ↦ X j.succ)) F := by
  let z : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := Fin.cons 0 (fun j : Fin n ↦ X j.succ)
  have hmono : ∀ (s : Fin (n + 1) →₀ ℕ) (c : K),
      monomial s c - aeval z (monomial s c) = if 2 - 1 ≤ s 0 then monomial s c else 0 := by
    intro s c
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
    simp only [z, Fin.cons_zero, Fin.cons_succ]
    by_cases hs0 : s 0 = 0
    · have hnot : ¬ (2 - 1 ≤ s 0) := by omega
      rw [ite_eq_right hnot, hs0, pow_zero, one_mul]
      have hprod : C c * ∏ j : Fin n, X j.succ ^ s j.succ = monomial s c := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ, hs0, pow_zero,
          one_mul]
      rw [hprod, sub_self]
    · have hle : 2 - 1 ≤ s 0 := by omega
      rw [ite_eq_left hle, zero_pow hs0, zero_mul, mul_zero, sub_zero]
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hs)
  rw [truncMap_monomial n 2 K (by decide) hdeg (F.coeff s), hmono s (F.coeff s)]

private lemma isHomogeneous_pderiv {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (i : σ) :
    (pderiv i p).IsHomogeneous (d - 1) := by
  intro t ht
  rw [coeff_pderiv] at ht
  have hp' : p.coeff (t + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul ht
  have hw := hp hp'
  rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hw
  omega

/-- For a homogeneous polynomial `F` of degree `d ≥ 2`, `truncCoord n d K F = 0` if and only if
`[1 : 0 : … : 0]` is a singular point of `F` over `AlgebraicClosure K`. -/
theorem truncCoord_eq_zero_iff_singular_at_e0 {n d : ℕ} {K : Type*} [Field K]
    (hd : 2 ≤ d) {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    truncCoord n d K F = 0 ↔
      eval (Pi.single 0 (1 : AlgebraicClosure K))
        (F.map (algebraMap K (AlgebraicClosure K))) = 0 ∧
      ∀ j : Fin (n + 1),
        eval (Pi.single 0 (1 : AlgebraicClosure K))
          (pderiv j (F.map (algebraMap K (AlgebraicClosure K)))) = 0 := by
  classical
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  let Fbar : MvPolynomial (Fin (n + 1)) Kbar := F.map φ
  let e₀ : Fin (n + 1) → Kbar := Pi.single 0 1
  have hFbar : Fbar.IsHomogeneous d := hF.map φ
  have hevalF : eval e₀ Fbar = φ (truncCoord n d K F 0) := by
    rw [← hFbar.coeff_single_eq_eval 0, coeff_map, truncCoord_apply_zero]
  have heval0 : eval e₀ (pderiv 0 Fbar) = φ (truncCoord n d K F 0) * (d : Kbar) := by
    rw [← (isHomogeneous_pderiv hFbar 0).coeff_single_eq_eval 0, coeff_pderiv,
      Finsupp.single_eq_same, ← Finsupp.single_add, Nat.sub_add_cancel (by omega), coeff_map,
      truncCoord_apply_zero, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have heval_ne : ∀ j : Fin (n + 1), j ≠ 0 →
      eval e₀ (pderiv j Fbar) = φ (truncCoord n d K F j) := fun j hj ↦ by
    rw [← (isHomogeneous_pderiv hFbar j).coeff_single_eq_eval 0, coeff_pderiv,
      Finsupp.single_eq_of_ne hj, Nat.cast_zero, zero_add, mul_one, coeff_map,
      truncCoord_apply_ne_zero F hj]
  constructor
  · intro h0
    rw [h0] at hevalF heval0
    simp only [Pi.zero_apply, map_zero, zero_mul] at hevalF heval0
    refine ⟨hevalF, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj; exact heval0
    · rw [heval_ne j hj, h0, Pi.zero_apply, map_zero]
  · rintro ⟨hF0, hp0⟩
    ext j
    by_cases hj : j = 0
    · subst hj
      rw [hevalF, map_eq_zero_iff φ φ.injective] at hF0
      exact hF0
    · have hpj := hp0 j
      rw [heval_ne j hj, map_eq_zero_iff φ φ.injective] at hpj
      exact hpj

private lemma exists_ne_zero_map_eq_zero_of_finrank_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (hlt : Module.finrank K W < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K W :=
    Submodule.finrank_le (LinearMap.range f)
  have hpos : 0 < Module.finrank K (LinearMap.ker f) := by omega
  have : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.ker f)
  exact ⟨v, fun h ↦ hv0 (Subtype.ext h), hv⟩

/-- No `K`-smooth linear system of degree `d ≥ 2` in `ℙ^n` can have projective dimension
`r ≥ n + 1`. -/
theorem not_isKSmoothLinearSystem_of_le {K : Type*} [Field K] {n r d : ℕ}
    (hr : n + 1 ≤ r) (hd : 2 ≤ d)
    (F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K) :
    ¬ IsKSmoothLinearSystem d F := by
  rintro ⟨hhom, _, hcomb⟩
  let L : (Fin (r + 1) → K) →ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun a ↦ truncCoord n d K (∑ i, a i • F i)
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have hlt : Module.finrank K (Fin (n + 1) → K) < Module.finrank K (Fin (r + 1) → K) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  obtain ⟨a, ha, hLa⟩ := exists_ne_zero_map_eq_zero_of_finrank_lt L hlt
  let H : MvPolynomial (Fin (n + 1)) K := ∑ i, a i • F i
  have hH : H.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin (n + 1)) (a i)).mul (hhom i)
  obtain ⟨heval, hpderiv⟩ := (truncCoord_eq_zero_iff_singular_at_e0 hd hH).mp hLa
  have he₀ : (Pi.single (0 : Fin (n + 1)) (1 : AlgebraicClosure K) :
      Fin (n + 1) → AlgebraicClosure K) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : AlgebraicClosure K) ≠ 0)
      (by simpa using congrFun h (0 : Fin (n + 1)))
  obtain ⟨j, hj⟩ := (hcomb a ha).exists_pderiv_ne_zero he₀ heval
  exact hj (hpderiv j)

end UpperBound

section QuadricsInCharTwo

private lemma det_eq_zero_of_skew_odd {L : Type*} [Field L] {n : ℕ} (hn : Odd n)
    (M : Matrix (Fin n) (Fin n) L) (hdiag : ∀ i, M i i = 0)
    (hsym : ∀ i j, M i j = -M j i) :
    M.det = 0 := by
  classical
  let R := MvPolynomial (Fin n × Fin n) ℤ
  let A : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if i < j then X (i, j) else if j < i then -X (j, i) else 0
  have hAt : A.transpose = -A := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij, ite_eq_left hij]
    · simp
    · rw [ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij, neg_neg]
  have hdet : A.det = -A.det := by
    calc A.det
        = A.transpose.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hAt]
      _ = (-1 : R) ^ Fintype.card (Fin n) * A.det := Matrix.det_neg A
      _ = (-1 : R) ^ n * A.det := by rw [Fintype.card_fin]
      _ = (-1 : R) * A.det := by rw [hn.neg_one_pow]
      _ = -A.det := neg_one_mul A.det
  have h2 : (2 : R) * A.det = 0 := by
    calc (2 : R) * A.det
        = A.det + A.det := two_mul A.det
      _ = A.det + -A.det := by nth_rw 2 [hdet]
      _ = 0 := add_neg_cancel A.det
  have hA0 : A.det = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let φ : R →+* L := eval₂Hom (Int.castRingHom L) fun p : Fin n × Fin n ↦ M p.1 p.2
  have hmap : φ.mapMatrix A = M := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_left hij]
      exact eval₂Hom_X' _ _ (i, j)
    · simp [hdiag i]
    · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij, map_neg, eval₂Hom_X' _ _ (j, i)]
      exact (hsym i j).symm
  rw [← hmap, ← RingHom.map_det, hA0, map_zero]

private lemma pderiv_pderiv_self_eq_zero_of_charP_two {σ L : Type*} [CommRing L] [CharP L 2]
    (i : σ) (p : MvPolynomial σ L) :
    pderiv i (pderiv i p) = 0 := by
  ext t
  rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  have hi : (t + Finsupp.single i (1 : ℕ)) i = t i + 1 := by simp
  have hcast : (((t + Finsupp.single i (1 : ℕ)) i : L) + 1) * ((t i : L) + 1) =
      (((t i + 2) * (t i + 1) : ℕ) : L) := by
    rw [hi]
    push_cast
    ring
  have h2 : (2 : L) = 0 := by
    rw [← Nat.cast_ofNat, CharP.cast_eq_zero L 2]
  rw [mul_assoc, hcast]
  rcases Nat.even_or_odd (t i) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hev : (t i + 2) * (t i + 1) = 2 * ((k + 1) * (2 * k + 1)) := by
      rw [hk]; ring
    rw [hev, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, mul_zero]
    rfl
  · have hev : (t i + 2) * (t i + 1) = 2 * ((2 * k + 3) * (k + 1)) := by
      rw [hk]; ring
    rw [hev, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, mul_zero]
    rfl

private lemma eq_C_constantCoeff_of_isHomogeneous_zero {σ R : Type*} [CommSemiring R]
    {q : MvPolynomial σ R} (hq : q.IsHomogeneous 0) :
    q = C (constantCoeff q) := by
  classical
  ext s
  by_cases hs : s = 0
  · subst hs
    simp [constantCoeff_eq]
  · have hdeg : s.degree ≠ 0 := by
      intro h0
      apply hs
      ext k
      have hk := Finset.sum_eq_zero_iff.mp h0 k
      by_cases hks : k ∈ s.support
      · exact absurd (hk hks) (Finsupp.mem_support_iff.mp hks)
      · exact Finsupp.notMem_support_iff.mp hks
    rw [hq.coeff_eq_zero hdeg, coeff_C, ite_eq_right (Ne.symm hs)]

private lemma pderiv_zero_rename_succ {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    pderiv 0 (rename Fin.succ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero, add_zero, h]

private lemma pderiv_succ_rename_succ {R : Type*} [CommRing R] {n : ℕ}
    (j : Fin n) (p : MvPolynomial (Fin n) R) :
    pderiv j.succ (rename Fin.succ p) = rename Fin.succ (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k h =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, h, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hkj' : k.succ ≠ j.succ := fun heq ↦ hkj (Fin.succ_inj.mp heq)
      simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj']

private lemma exists_singular_point_add_sq_aux {L : Type*} [Field L] [CharP L 2]
    (hsqrt : ∀ c : L, ∃ r : L, r ^ 2 = c) {n : ℕ} (hn : Odd n)
    {H : MvPolynomial (Fin n) L} (hH : H.IsHomogeneous 2) :
    ∃ t : Fin (n + 1) → L, t ≠ 0 ∧
      eval t (X 0 ^ 2 + rename Fin.succ H) = 0 ∧
      ∀ i : Fin (n + 1), eval t (pderiv i (X 0 ^ 2 + rename Fin.succ H)) = 0 := by
  let M : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i j ↦ constantCoeff (pderiv j (pderiv i H))
  have hdiag : ∀ i, M i i = 0 := fun i ↦ by
    simp [M, pderiv_pderiv_self_eq_zero_of_charP_two]
  have hsym : ∀ i j, M i j = -M j i := fun i j ↦ by
    simp only [M, Matrix.of_apply, pderiv_comm j i H]
    exact eq_neg_of_add_eq_zero_left
      (by rw [← two_mul, ← Nat.cast_ofNat, CharP.cast_eq_zero L 2, zero_mul])
  have hdet : M.det = 0 := det_eq_zero_of_skew_odd hn M hdiag hsym
  obtain ⟨u, hu, hMu⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  have hpderiv_u : ∀ i : Fin n, eval u (pderiv i H) = 0 := by
    intro i
    have hpi : (pderiv i H).IsHomogeneous 1 := isHomogeneous_pderiv hH i
    have heuler := congrArg (eval u) hpi.sum_X_mul_pderiv
    rw [one_smul, map_sum] at heuler
    have hsum_eq : ∑ j : Fin n, eval u (X j * pderiv j (pderiv i H)) = Matrix.mulVec M u i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpij : (pderiv j (pderiv i H)).IsHomogeneous 0 := isHomogeneous_pderiv hpi j
      rw [eq_C_constantCoeff_of_isHomogeneous_zero hpij, map_mul, eval_X, eval_C, mul_comm]
      rfl
    rw [← heuler, hsum_eq, (congrFun hMu i).trans (Pi.zero_apply i)]
  obtain ⟨t₀, ht₀⟩ := hsqrt (eval u H)
  let t : Fin (n + 1) → L := Fin.cons t₀ u
  refine ⟨t, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    exact fun h ↦ hj (by simpa [t] using congrFun h j.succ)
  · have hren : eval t (rename Fin.succ H) = eval u H := by
      rw [eval_rename]
      rfl
    have ht0 : t 0 = t₀ := rfl
    rw [map_add, map_pow, eval_X, ht0, ht₀, hren, ← two_mul, ← Nat.cast_ofNat,
      CharP.cast_eq_zero L 2, zero_mul]
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h2 : (2 : L) = 0 := by
        rw [← Nat.cast_ofNat, CharP.cast_eq_zero L 2]
      simp [h2, pderiv_zero_rename_succ]
    · have h0j : pderiv j.succ (X (R := L) (0 : Fin (n + 1)) ^ 2) = 0 := by
        rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, mul_zero]
      have hren : eval t (rename Fin.succ (pderiv j H)) = eval u (pderiv j H) := by
        rw [eval_rename]
        rfl
      rw [map_add, h0j, zero_add, pderiv_succ_rename_succ, hren, hpderiv_u j]

/-- Every quadric `x₀² + G(x₁, …, x_n)` in odd projective dimension `n` over a field `K` of
characteristic `2` has a singular point over `AlgebraicClosure K`. -/
theorem exists_singular_point_add_sq_of_charP_two
    {K : Type*} [Field K] [CharP K 2] {n : ℕ} (hn : Odd n)
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous 2) :
    ∃ t : Fin (n + 1) → AlgebraicClosure K, t ≠ 0 ∧
      eval t ((X 0 ^ 2 + rename Fin.succ G).map (algebraMap K (AlgebraicClosure K))) = 0 ∧
      ∀ i : Fin (n + 1),
        eval t (pderiv i ((X 0 ^ 2 + rename Fin.succ G).map
          (algebraMap K (AlgebraicClosure K)))) = 0 := by
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  have : CharP Kbar 2 := charP_of_injective_algebraMap φ.injective 2
  have hsqrt : ∀ c : Kbar, ∃ r : Kbar, r ^ 2 = c := fun c ↦ by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C c).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by decide) c]
      simp
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) hdeg
    exact ⟨r, by simpa [sub_eq_zero] using hr⟩
  have hmap : (X 0 ^ 2 + rename Fin.succ G).map φ =
      X 0 ^ 2 + rename Fin.succ (G.map φ) := by
    simp [map_rename]
  rw [hmap]
  exact exists_singular_point_add_sq_aux hsqrt hn (hG.map φ)

/-- Every quadric `x₀² + G(x₁, …, x_n)` in odd projective dimension `n` over a field `K` of
characteristic `2` fails to be `K`-smooth. -/
theorem not_isKSmoothHypersurface_add_sq_of_charP_two
    {K : Type*} [Field K] [CharP K 2] {n : ℕ} (hn : Odd n)
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous 2) :
    ¬ IsKSmoothHypersurface 2 (X 0 ^ 2 + rename Fin.succ G) := by
  intro hsm
  obtain ⟨t, ht, heval, hpderiv⟩ := exists_singular_point_add_sq_of_charP_two hn hG
  obtain ⟨i, hi⟩ := hsm.exists_pderiv_ne_zero ht heval
  exact hi (hpderiv i)

/-- Over a perfect field `K` of characteristic `2` and odd projective dimension `n`, every quadric
`x₀² + G(x₁, …, x_n)` possesses a `K`-rational singular point. -/
theorem exists_rational_singular_point_add_sq_of_charP_two
    {K : Type*} [Field K] [CharP K 2] [PerfectField K] {n : ℕ} (hn : Odd n)
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous 2) :
    ∃ t : Fin (n + 1) → K, t ≠ 0 ∧
      eval t (X 0 ^ 2 + rename Fin.succ G) = 0 ∧
      ∀ i : Fin (n + 1), eval t (pderiv i (X 0 ^ 2 + rename Fin.succ G)) = 0 := by
  have hsqrt : ∀ c : K, ∃ r : K, r ^ 2 = c := fun c ↦ by
    obtain ⟨r, hr⟩ := surjective_frobenius K 2 c
    exact ⟨r, by simpa [frobenius_def] using hr⟩
  exact exists_singular_point_add_sq_aux hsqrt hn hG

/-- Nondegenerate quadric form `x₀² + x₁ x₂ + x₃ x₄ + … + x_{2k-1} x_{2k}` in `2k + 1` variables
over a field `K`. -/
noncomputable def smoothEvenQuadric (K : Type*) [Field K] (k : ℕ) :
    MvPolynomial (Fin (2 * k + 1)) K :=
  X 0 ^ 2 + ∑ j : Fin k, X ⟨2 * j.1 + 1, by omega⟩ * X ⟨2 * j.1 + 2, by omega⟩

/-- `smoothEvenQuadric K k` is homogeneous of degree `2`. -/
theorem smoothEvenQuadric_isHomogeneous (K : Type*) [Field K] (k : ℕ) :
    (smoothEvenQuadric K k).IsHomogeneous 2 := by
  refine (isHomogeneous_X_pow (0 : Fin (2 * k + 1)) 2).add
    (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_)
  exact (isHomogeneous_X K (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k + 1))).mul
    (isHomogeneous_X K (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * k + 1)))

private lemma pderiv_smoothEvenQuadric_odd {K : Type*} [Field K] (k : ℕ) (m : Fin k) :
    pderiv ⟨2 * m.1 + 1, by omega⟩ (smoothEvenQuadric K k) =
      X ⟨2 * m.1 + 2, by omega⟩ := by
  have hp0 : pderiv (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * k + 1)) (X (R := K) 0 ^ 2) = 0 := by
    rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne (by simp [Fin.ext_iff]), mul_zero]
  rw [smoothEvenQuadric, map_add, hp0, zero_add, map_sum, Finset.sum_eq_single m]
  · have hne : (⟨2 * m.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * m.1 + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [pderiv_mul, pderiv_X, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      one_mul, mul_zero, add_zero]
  · intro j _ hjm
    have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * m.1 + 1, by omega⟩ := by
      intro h
      apply hjm
      ext
      have := Fin.mk.inj h
      omega
    have hne2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * m.1 + 1, by omega⟩ := by
      intro h
      have := Fin.mk.inj h
      omega
    rw [pderiv_mul, pderiv_X, pderiv_X, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
      zero_mul, mul_zero, add_zero]
  · intro hm_mem
    exact absurd (Finset.mem_univ m) hm_mem

private lemma pderiv_smoothEvenQuadric_even {K : Type*} [Field K] (k : ℕ) (m : Fin k) :
    pderiv ⟨2 * m.1 + 2, by omega⟩ (smoothEvenQuadric K k) =
      X ⟨2 * m.1 + 1, by omega⟩ := by
  have hp0 : pderiv (⟨2 * m.1 + 2, by omega⟩ : Fin (2 * k + 1)) (X (R := K) 0 ^ 2) = 0 := by
    rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne (by simp [Fin.ext_iff]), mul_zero]
  rw [smoothEvenQuadric, map_add, hp0, zero_add, map_sum, Finset.sum_eq_single m]
  · have hne : (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * m.1 + 2, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [pderiv_mul, pderiv_X, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      zero_mul, zero_add, mul_one]
  · intro j _ hjm
    have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * m.1 + 2, by omega⟩ := by
      intro h
      have := Fin.mk.inj h
      omega
    have hne2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * m.1 + 2, by omega⟩ := by
      intro h
      apply hjm
      ext
      have := Fin.mk.inj h
      omega
    rw [pderiv_mul, pderiv_X, pderiv_X, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
      zero_mul, mul_zero, add_zero]
  · intro hm_mem
    exact absurd (Finset.mem_univ m) hm_mem

/-- For any field `K` and `k : ℕ`, the quadric `smoothEvenQuadric K k` in `ℙ^{2k}` is
`K`-smooth. -/
theorem isKSmoothHypersurface_smoothEvenQuadric (K : Type*) [Field K] (k : ℕ) :
    IsKSmoothHypersurface 2 (smoothEvenQuadric K k) := by
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  have hmap : (smoothEvenQuadric K k).map φ = smoothEvenQuadric Kbar k := by
    simp [smoothEvenQuadric]
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  refine ⟨(smoothEvenQuadric_isHomogeneous K k).map φ, fun b hb hbQ ↦ ?_⟩
  rw [hmap] at hbQ ⊢
  by_contra! hall
  have hodd : ∀ m : Fin k, b ⟨2 * m.1 + 2, by omega⟩ = 0 := fun m ↦ by
    have hm := hall ⟨2 * m.1 + 1, by omega⟩
    rwa [pderiv_smoothEvenQuadric_odd, eval_X] at hm
  have heven : ∀ m : Fin k, b ⟨2 * m.1 + 1, by omega⟩ = 0 := fun m ↦ by
    have hm := hall ⟨2 * m.1 + 2, by omega⟩
    rwa [pderiv_smoothEvenQuadric_even, eval_X] at hm
  have hb0 : b 0 = 0 := by
    rw [smoothEvenQuadric, map_add, map_pow, eval_X, map_sum] at hbQ
    have hsum0 : ∑ j : Fin k, eval b ((X ⟨2 * j.1 + 1, by omega⟩ :
        MvPolynomial (Fin (2 * k + 1)) Kbar) * X ⟨2 * j.1 + 2, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [map_mul, eval_X, eval_X, heven j, zero_mul]
    rw [hsum0, add_zero] at hbQ
    exact eq_zero_of_pow_eq_zero hbQ
  apply hb
  ext i
  rcases i with ⟨val, hval⟩
  rcases val with _ | r
  · exact hb0
  · let m : Fin k := ⟨r / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have hi_eq : (⟨r + 1, hval⟩ : Fin (2 * k + 1)) = ⟨2 * m.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      exact (congrArg b hi_eq).trans (heven m)
    · have hi_eq : (⟨r + 1, hval⟩ : Fin (2 * k + 1)) = ⟨2 * m.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      exact (congrArg b hi_eq).trans (hodd m)

/-- No `n`-dimensional `K`-smooth linear system of quadrics exists in `ℙ^n` when `n` is odd
and `char(K) = 2`. -/
theorem not_isKSmoothLinearSystem_quadric_of_odd_of_charP_two
    {K : Type*} [Field K] [CharP K 2] {n : ℕ} (hn : Odd n)
    (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) :
    ¬ IsKSmoothLinearSystem 2 F := by
  rintro ⟨hhom, _, hcomb⟩
  let T : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun a ↦ truncCoord n 2 K (∑ i, a i • F i)
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a hTa
    by_contra ha
    let H : MvPolynomial (Fin (n + 1)) K := ∑ i, a i • F i
    have hH : H.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (n + 1)) (a i)).mul (hhom i)
    obtain ⟨heval, hpderiv⟩ := (truncCoord_eq_zero_iff_singular_at_e0 (by decide) hH).mp hTa
    have he₀ : (Pi.single (0 : Fin (n + 1)) (1 : AlgebraicClosure K) :
        Fin (n + 1) → AlgebraicClosure K) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : AlgebraicClosure K) ≠ 0)
        (by simpa using congrFun h (0 : Fin (n + 1)))
    obtain ⟨j, hj⟩ := (hcomb a ha).exists_pderiv_ne_zero he₀ heval
    exact hj (hpderiv j)
  have hTsurj : Function.Surjective T := LinearMap.surjective_of_injective hTinj
  obtain ⟨a, hTa⟩ := hTsurj (Pi.single 0 1)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hTa
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hTa (0 : Fin (n + 1)))
  let H : MvPolynomial (Fin (n + 1)) K := ∑ i, a i • F i
  have hH : H.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin (n + 1)) (a i)).mul (hhom i)
  have htrunc : truncMap n 2 K H = X 0 ^ 2 := by
    rw [truncMap, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : truncCoord n 2 K H 0 = 1 := by
      simpa [T, truncCoord, H] using congrFun hTa (0 : Fin (n + 1))
    have hj : ∀ j : Fin n, truncCoord n 2 K H j.succ = 0 := fun j ↦ by
      simpa [T, truncCoord, H, Fin.succ_ne_zero j] using congrFun hTa j.succ
    simp [h0, hj]
  have htwo := truncMap_two_eq n K hH
  rw [htrunc] at htwo
  let f : Fin (n + 1) → MvPolynomial (Fin n) K := Fin.cons 0 X
  let G : MvPolynomial (Fin n) K := aeval f H
  have hG : G.IsHomogeneous 2 := by
    have hcons : ∀ i : Fin (n + 1), (f i).IsHomogeneous 1 := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact isHomogeneous_zero (Fin n) K 1
      · exact isHomogeneous_X K j
    exact hH.aeval f hcons
  let f' : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := Fin.cons 0 (fun j : Fin n ↦ X j.succ)
  have hren : rename Fin.succ G = aeval f' H := by
    have hcomp : (rename (R := K) Fin.succ).comp (aeval f) = aeval f' := by
      refine algHom_ext fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [f, f']
    exact AlgHom.congr_fun hcomp H
  have hH_eq : H = X 0 ^ 2 + rename Fin.succ G := by
    rw [hren]
    exact eq_add_of_sub_eq htwo.symm
  have hnot := not_isKSmoothHypersurface_add_sq_of_charP_two hn hG
  rw [← hH_eq] at hnot
  exact hnot (hcomb a ha)

/-- First quartic generator in `𝔽₂[x₀, x₁]` for the `1`-dimensional `𝔽₂`-smooth linear system in
`ℙ¹`. -/
noncomputable def erratum2F0 : MvPolynomial (Fin 2) (ZMod 2) :=
  X 0 ^ 4 + X 0 * X 1 ^ 3

/-- Second quartic generator in `𝔽₂[x₀, x₁]` for the `1`-dimensional `𝔽₂`-smooth linear system in
`ℙ¹`. -/
noncomputable def erratum2F1 : MvPolynomial (Fin 2) (ZMod 2) :=
  X 0 ^ 3 * X 1 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4

private lemma erratum2F0_hom : erratum2F0.IsHomogeneous 4 :=
  (isHomogeneous_X_pow (0 : Fin 2) 4).add
    ((isHomogeneous_X (ZMod 2) (0 : Fin 2)).mul (isHomogeneous_X_pow (1 : Fin 2) 3))

private lemma erratum2F1_hom : erratum2F1.IsHomogeneous 4 :=
  ((isHomogeneous_X_pow (0 : Fin 2) 3).mul (isHomogeneous_X (ZMod 2) (1 : Fin 2))).add
    ((isHomogeneous_X_pow (0 : Fin 2) 2).mul (isHomogeneous_X_pow (1 : Fin 2) 2)) |>.add
    (isHomogeneous_X_pow (1 : Fin 2) 4)

private lemma isKSmoothHypersurface_erratum2F0 :
    IsKSmoothHypersurface 4 erratum2F0 := by
  let Kbar := AlgebraicClosure (ZMod 2)
  let φ : ZMod 2 →+* Kbar := algebraMap (ZMod 2) Kbar
  have : CharP Kbar 2 := charP_of_injective_algebraMap φ.injective 2
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  refine ⟨erratum2F0_hom.map φ, fun b hb hbF ↦ ?_⟩
  by_contra! hall
  have h4 : (4 : Kbar) = 0 := by
    rw [← Nat.cast_ofNat, show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul, CharP.cast_eq_zero,
      zero_mul]
  have hp0 : eval b (pderiv 0 (erratum2F0.map φ)) = 0 := hall 0
  have hb1_cubed : b 1 ^ 3 = 0 := by
    simpa [erratum2F0, pderiv_mul, pderiv_X, pderiv_pow, h4] using hp0
  have hb1 : b 1 = 0 := eq_zero_of_pow_eq_zero hb1_cubed
  have hb0_pow : b 0 ^ 4 = 0 := by
    simpa [erratum2F0, hb1] using hbF
  have hb0 : b 0 = 0 := eq_zero_of_pow_eq_zero hb0_pow
  apply hb
  ext i
  fin_cases i <;> assumption

private lemma isKSmoothHypersurface_erratum2F1 :
    IsKSmoothHypersurface 4 erratum2F1 := by
  let Kbar := AlgebraicClosure (ZMod 2)
  let φ : ZMod 2 →+* Kbar := algebraMap (ZMod 2) Kbar
  have : CharP Kbar 2 := charP_of_injective_algebraMap φ.injective 2
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  refine ⟨erratum2F1_hom.map φ, fun b hb hbF ↦ ?_⟩
  by_contra! hall
  have h2 : (2 : Kbar) = 0 := by
    rw [← Nat.cast_ofNat, CharP.cast_eq_zero]
  have h4 : (4 : Kbar) = 0 := by
    rw [← Nat.cast_ofNat, show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul, CharP.cast_eq_zero,
      zero_mul]
  have hp1 : eval b (pderiv 1 (erratum2F1.map φ)) = 0 := hall 1
  have hb0_cubed : b 0 ^ 3 = 0 := by
    simpa [erratum2F1, pderiv_mul, pderiv_X, pderiv_pow, h2, h4] using hp1
  have hb0 : b 0 = 0 := eq_zero_of_pow_eq_zero hb0_cubed
  have hb1_pow : b 1 ^ 4 = 0 := by
    simpa [erratum2F1, hb0] using hbF
  have hb1 : b 1 = 0 := eq_zero_of_pow_eq_zero hb1_pow
  apply hb
  ext i
  fin_cases i <;> assumption

private lemma isKSmoothHypersurface_erratum2F0_add_F1 :
    IsKSmoothHypersurface 4 (erratum2F0 + erratum2F1) := by
  let Kbar := AlgebraicClosure (ZMod 2)
  let φ : ZMod 2 →+* Kbar := algebraMap (ZMod 2) Kbar
  have : CharP Kbar 2 := charP_of_injective_algebraMap φ.injective 2
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  refine ⟨(erratum2F0_hom.add erratum2F1_hom).map φ, fun b hb hbF ↦ ?_⟩
  by_contra! hall
  have h2 : (2 : Kbar) = 0 := by
    rw [← Nat.cast_ofNat, CharP.cast_eq_zero]
  have h3 : (3 : Kbar) = 1 := by
    rw [← Nat.cast_ofNat, show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, Nat.cast_one,
      CharP.cast_eq_zero, zero_add]
  have h4 : (4 : Kbar) = 0 := by
    rw [← Nat.cast_ofNat, show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul, CharP.cast_eq_zero,
      zero_mul]
  have hp0 : eval b (pderiv 0 ((erratum2F0 + erratum2F1).map φ)) = 0 := hall 0
  have hfac : b 1 * (b 1 ^ 2 + b 0 ^ 2) = 0 := by
    have hcalc : eval b (pderiv 0 ((erratum2F0 + erratum2F1).map φ)) =
        b 1 ^ 3 + b 0 ^ 2 * b 1 := by
      simp only [erratum2F0, erratum2F1, map_add, map_mul, map_pow, map_X, pderiv_mul, pderiv_X,
        pderiv_pow, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        eval_X, map_zero, map_one, Nat.cast_ofNat, map_ofNat]
      rw [h2, h3, h4]
      ring
    rw [hcalc] at hp0
    have hring : b 1 * (b 1 ^ 2 + b 0 ^ 2) = b 1 ^ 3 + b 0 ^ 2 * b 1 := by ring
    rwa [hring]
  have heval_eq : b 0 ^ 4 + b 0 ^ 3 * b 1 + b 0 ^ 2 * b 1 ^ 2 + b 0 * b 1 ^ 3 + b 1 ^ 4 = 0 := by
    rw [← hbF]
    simp only [erratum2F0, erratum2F1, map_add, map_mul, map_pow, map_X, eval_X]
    ring
  rcases mul_eq_zero.mp hfac with hb1 | hsq
  · have hb0_pow : b 0 ^ 4 = 0 := by simpa [hb1] using heval_eq
    have hb0 : b 0 = 0 := eq_zero_of_pow_eq_zero hb0_pow
    apply hb
    ext i
    fin_cases i <;> assumption
  · have hsq_eq : b 0 ^ 2 = b 1 ^ 2 := by
      calc b 0 ^ 2
          = b 0 ^ 2 + (b 1 ^ 2 + b 0 ^ 2) := by rw [hsq, add_zero]
        _ = b 1 ^ 2 + (b 0 ^ 2 + b 0 ^ 2) := by ring
        _ = b 1 ^ 2 + 2 * b 0 ^ 2 := by rw [two_mul]
        _ = b 1 ^ 2 := by rw [h2, zero_mul, add_zero]
    have hb1_pow : b 1 ^ 4 = 0 := by
      calc b 1 ^ 4
          = (b 1 ^ 4 + b 1 ^ 4) + (b 0 * b 1 ^ 3 + b 0 * b 1 ^ 3) + b 1 ^ 4 := by
              rw [← two_mul (b 1 ^ 4), ← two_mul (b 0 * b 1 ^ 3), h2, zero_mul, zero_mul,
                zero_add, zero_add]
        _ = (b 0 ^ 2) ^ 2 + (b 0 ^ 2) * (b 0 * b 1) + (b 0 ^ 2) * b 1 ^ 2 +
              b 0 * b 1 ^ 3 + b 1 ^ 4 := by rw [hsq_eq]; ring
        _ = b 0 ^ 4 + b 0 ^ 3 * b 1 + b 0 ^ 2 * b 1 ^ 2 + b 0 * b 1 ^ 3 + b 1 ^ 4 := by ring
        _ = 0 := heval_eq
    have hb1 : b 1 = 0 := eq_zero_of_pow_eq_zero hb1_pow
    have hb0 : b 0 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [hsq_eq, hb1]; norm_num)
    apply hb
    ext i
    fin_cases i <;> assumption

private lemma zmod2_ne_zero_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by
  decide

/-- Disproof of the universal degree `d ≥ 2` claim in the odd-dimensional characteristic-`2`
nonexistence theorem: over `𝔽₂`, the `1`-dimensional linear system of quartics in `ℙ¹` spanned by
`x₀⁴ + x₀ x₁³` and `x₀³ x₁ + x₀² x₁² + x₁⁴` is `𝔽₂`-smooth. -/
theorem not_forall_ge_two_thm_quadrics :
    ¬ (∀ (n : ℕ), Odd n → ∀ (K : Type) [Field K] [CharP K 2] (d : ℕ), 2 ≤ d →
      ¬ ∃ F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F) := by
  intro hall
  refine hall 1 odd_one (ZMod 2) 4 (by decide) ⟨![erratum2F0, erratum2F1], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact erratum2F0_hom
    · exact erratum2F1_hom
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    have ha' : a 0 • erratum2F0 + a 1 • erratum2F1 = 0 := by
      simpa [Fin.sum_univ_two] using ha
    have h0 : a 0 = 0 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (Finsupp.single 0 4)) ha'
      have hf0 : erratum2F0.coeff (Finsupp.single 0 4) = 1 := by
        rw [erratum2F0_hom.coeff_single_eq_eval 0]
        simp [erratum2F0]
      have hf1 : erratum2F1.coeff (Finsupp.single 0 4) = 0 := by
        rw [erratum2F1_hom.coeff_single_eq_eval 0]
        simp [erratum2F1]
      simpa [hf0, hf1] using hc
    have h1 : a 1 = 0 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (Finsupp.single 1 4)) ha'
      have hf0 : erratum2F0.coeff (Finsupp.single 1 4) = 0 := by
        rw [erratum2F0_hom.coeff_single_eq_eval 1]
        simp [erratum2F0]
      have hf1 : erratum2F1.coeff (Finsupp.single 1 4) = 1 := by
        rw [erratum2F1_hom.coeff_single_eq_eval 1]
        simp [erratum2F1]
      simpa [hf0, hf1] using hc
    fin_cases i <;> assumption
  · intro a ha
    rw [Fin.sum_univ_two]
    rcases eq_or_ne (a 0) 0 with ha0 | ha0 <;> rcases eq_or_ne (a 1) 0 with ha1 | ha1
    · exact absurd (by ext i; fin_cases i <;> assumption) ha
    · have ha1' := zmod2_ne_zero_eq_one (a 1) ha1
      simpa [ha0, ha1'] using isKSmoothHypersurface_erratum2F1
    · have ha0' := zmod2_ne_zero_eq_one (a 0) ha0
      simpa [ha0', ha1] using isKSmoothHypersurface_erratum2F0
    · have ha0' := zmod2_ne_zero_eq_one (a 0) ha0
      have ha1' := zmod2_ne_zero_eq_one (a 1) ha1
      simpa [ha0', ha1'] using isKSmoothHypersurface_erratum2F0_add_F1

/-- First cubic generator of the `𝔽₃`-smooth net in `ℙ²`. -/
noncomputable def example9F0 : MvPolynomial (Fin 3) (ZMod 3) :=
  X 0 ^ 3 + X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2 + X 1 ^ 3 +
    X 0 ^ 2 * X 2 + X 0 * X 1 * X 2 + X 1 ^ 2 * X 2 - X 0 * X 2 ^ 2 + X 2 ^ 3

/-- Second cubic generator of the `𝔽₃`-smooth net in `ℙ²`. -/
noncomputable def example9F1 : MvPolynomial (Fin 3) (ZMod 3) :=
  X 0 ^ 3 + X 0 ^ 2 * X 1 - X 0 ^ 2 * X 2 - X 0 * X 1 * X 2 + X 1 ^ 2 * X 2 + X 2 ^ 3

/-- Third cubic generator of the `𝔽₃`-smooth net in `ℙ²`. -/
noncomputable def example9F2 : MvPolynomial (Fin 3) (ZMod 3) :=
  X 0 ^ 3 - X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 + X 1 ^ 3 +
    X 0 ^ 2 * X 2 + X 0 * X 1 * X 2 + X 1 ^ 2 * X 2 - X 1 * X 2 ^ 2

/-- Three cubic forms in `𝔽₃[x₀, x₁, x₂]` spanning a `2`-dimensional `𝔽₃`-smooth linear system in
`ℙ²`. -/
noncomputable def example9F : Fin 3 → MvPolynomial (Fin 3) (ZMod 3) :=
  ![example9F0, example9F1, example9F2]

private structure Cubic3 (R : Type*) where
  c300 : R
  c030 : R
  c003 : R
  c210 : R
  c201 : R
  c120 : R
  c021 : R
  c102 : R
  c012 : R
  c111 : R
  deriving DecidableEq

private structure Quartic3 (R : Type*) where
  c400 : R
  c040 : R
  c004 : R
  c310 : R
  c301 : R
  c130 : R
  c031 : R
  c103 : R
  c013 : R
  c220 : R
  c202 : R
  c022 : R
  c211 : R
  c121 : R
  c112 : R
  deriving DecidableEq

private structure Cert3 (R : Type*) where
  q0 : R
  q1 : R
  q2 : R
  r00 : R
  r01 : R
  r02 : R
  r03 : R
  r04 : R
  r05 : R
  r10 : R
  r11 : R
  r12 : R
  r13 : R
  r14 : R
  r15 : R
  r20 : R
  r21 : R
  r22 : R
  r23 : R
  r24 : R
  r25 : R

private noncomputable def Cubic3.toMvPoly {R : Type*} [CommRing R] (g : Cubic3 R) :
    MvPolynomial (Fin 3) R :=
  C g.c300 * X 0 ^ 3 + C g.c030 * X 1 ^ 3 + C g.c003 * X 2 ^ 3 +
    C g.c210 * (X 0 ^ 2 * X 1) + C g.c201 * (X 0 ^ 2 * X 2) +
    C g.c120 * (X 0 * X 1 ^ 2) + C g.c021 * (X 1 ^ 2 * X 2) +
    C g.c102 * (X 0 * X 2 ^ 2) + C g.c012 * (X 1 * X 2 ^ 2) +
    C g.c111 * (X 0 * X 1 * X 2)

private lemma Cubic3.toMvPoly_isHomogeneous {R : Type*} [CommRing R] (g : Cubic3 R) :
    g.toMvPoly.IsHomogeneous 3 := by
  have h1 : ∀ i : Fin 3, (X (R := R) i).IsHomogeneous 1 := isHomogeneous_X R
  have h3 : ∀ i : Fin 3, (X (R := R) i ^ 3).IsHomogeneous 3 := fun i ↦ isHomogeneous_X_pow i 3
  have h21 : ∀ i j : Fin 3, (X (R := R) i ^ 2 * X j).IsHomogeneous 3 := fun i j ↦
    (isHomogeneous_X_pow i 2).mul (h1 j)
  have h12 : ∀ i j : Fin 3, (X (R := R) i * X j ^ 2).IsHomogeneous 3 := fun i j ↦
    (h1 i).mul (isHomogeneous_X_pow j 2)
  have h111 : (X (R := R) (0 : Fin 3) * X (R := R) (1 : Fin 3) *
      X (R := R) (2 : Fin 3)).IsHomogeneous 3 :=
    ((h1 0).mul (h1 1)).mul (h1 2)
  have hC : ∀ (c : R) (p : MvPolynomial (Fin 3) R), p.IsHomogeneous 3 →
      (C c * p).IsHomogeneous 3 := fun c p hp ↦ by
    simpa using (isHomogeneous_C (Fin 3) c).mul hp
  rw [Cubic3.toMvPoly]
  repeat refine IsHomogeneous.add ?_ ?_
  · exact hC _ _ (h3 0)
  · exact hC _ _ (h3 1)
  · exact hC _ _ (h3 2)
  · exact hC _ _ (h21 0 1)
  · exact hC _ _ (h21 0 2)
  · exact hC _ _ (h12 0 1)
  · exact hC _ _ (h21 1 2)
  · exact hC _ _ (h12 0 2)
  · exact hC _ _ (h12 1 2)
  · exact hC _ _ h111

private def Cubic3.add {R : Type*} [Add R] (a b : Cubic3 R) : Cubic3 R where
  c300 := a.c300 + b.c300
  c030 := a.c030 + b.c030
  c003 := a.c003 + b.c003
  c210 := a.c210 + b.c210
  c201 := a.c201 + b.c201
  c120 := a.c120 + b.c120
  c021 := a.c021 + b.c021
  c102 := a.c102 + b.c102
  c012 := a.c012 + b.c012
  c111 := a.c111 + b.c111

private def Cubic3.smul {R : Type*} [Mul R] (s : R) (a : Cubic3 R) : Cubic3 R where
  c300 := s * a.c300
  c030 := s * a.c030
  c003 := s * a.c003
  c210 := s * a.c210
  c201 := s * a.c201
  c120 := s * a.c120
  c021 := s * a.c021
  c102 := s * a.c102
  c012 := s * a.c012
  c111 := s * a.c111

private lemma Cubic3.toMvPoly_add {R : Type*} [CommRing R] (a b : Cubic3 R) :
    (a.add b).toMvPoly = a.toMvPoly + b.toMvPoly := by
  simp only [Cubic3.toMvPoly, Cubic3.add, map_add]
  ring

private lemma Cubic3.toMvPoly_smul {R : Type*} [CommRing R] (s : R) (a : Cubic3 R) :
    (a.smul s).toMvPoly = s • a.toMvPoly := by
  simp only [Cubic3.toMvPoly, Cubic3.smul, map_mul, smul_eq_C_mul]
  ring

private noncomputable def Quartic3.toMvPoly {R : Type*} [CommRing R] (w : Quartic3 R) :
    MvPolynomial (Fin 3) R :=
  C w.c400 * X 0 ^ 4 + C w.c040 * X 1 ^ 4 + C w.c004 * X 2 ^ 4 +
    C w.c310 * X 0 ^ 3 * X 1 + C w.c301 * X 0 ^ 3 * X 2 +
    C w.c130 * X 0 * X 1 ^ 3 + C w.c031 * X 1 ^ 3 * X 2 +
    C w.c103 * X 0 * X 2 ^ 3 + C w.c013 * X 1 * X 2 ^ 3 +
    C w.c220 * X 0 ^ 2 * X 1 ^ 2 + C w.c202 * X 0 ^ 2 * X 2 ^ 2 +
    C w.c022 * X 1 ^ 2 * X 2 ^ 2 + C w.c211 * X 0 ^ 2 * X 1 * X 2 +
    C w.c121 * X 0 * X 1 ^ 2 * X 2 + C w.c112 * X 0 * X 1 * X 2 ^ 2

private def Quartic3.target {R : Type*} [CommRing R] : Fin 3 → Quartic3 R
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private lemma Quartic3.toMvPoly_target {R : Type*} [CommRing R] (m : Fin 3) :
    (Quartic3.target m : Quartic3 R).toMvPoly = X m ^ 4 := by
  fin_cases m <;> simp [Quartic3.target, Quartic3.toMvPoly]

private noncomputable def Cert3.q {R : Type*} [CommRing R] (c : Cert3 R) :
    MvPolynomial (Fin 3) R :=
  C c.q0 * X 0 + C c.q1 * X 1 + C c.q2 * X 2

private noncomputable def Cert3.quad {R : Type*} [CommRing R]
    (a0 a1 a2 a3 a4 a5 : R) : MvPolynomial (Fin 3) R :=
  C a0 * X 0 ^ 2 + C a1 * X 1 ^ 2 + C a2 * X 2 ^ 2 +
    C a3 * X 0 * X 1 + C a4 * X 0 * X 2 + C a5 * X 1 * X 2

private def Cert3.apply {R : Type*} [CommRing R] (g : Cubic3 R) (c : Cert3 R) : Quartic3 R where
  c400 := c.q0 * g.c300 + 3 * c.r00 * g.c300 + c.r10 * g.c210 + c.r20 * g.c201
  c040 := c.q1 * g.c030 + c.r01 * g.c120 + 3 * c.r11 * g.c030 + c.r21 * g.c021
  c004 := c.q2 * g.c003 + c.r02 * g.c102 + c.r12 * g.c012 + 3 * c.r22 * g.c003
  c310 :=
    c.q0 * g.c210 + c.q1 * g.c300 + 2 * c.r00 * g.c210 + 3 * c.r03 * g.c300 +
    2 * c.r10 * g.c120 + c.r13 * g.c210 + c.r20 * g.c111 + c.r23 * g.c201
  c301 :=
    c.q0 * g.c201 + c.q2 * g.c300 + 2 * c.r00 * g.c201 + 3 * c.r04 * g.c300 +
    c.r10 * g.c111 + c.r14 * g.c210 + 2 * c.r20 * g.c102 + c.r24 * g.c201
  c130 :=
    c.q0 * g.c030 + c.q1 * g.c120 + 2 * c.r01 * g.c210 + c.r03 * g.c120 +
    2 * c.r11 * g.c120 + 3 * c.r13 * g.c030 + c.r21 * g.c111 + c.r23 * g.c021
  c031 :=
    c.q1 * g.c021 + c.q2 * g.c030 + c.r01 * g.c111 + c.r05 * g.c120 +
    2 * c.r11 * g.c021 + 3 * c.r15 * g.c030 + 2 * c.r21 * g.c012 + c.r25 * g.c021
  c103 :=
    c.q0 * g.c003 + c.q2 * g.c102 + 2 * c.r02 * g.c201 + c.r04 * g.c102 +
    c.r12 * g.c111 + c.r14 * g.c012 + 2 * c.r22 * g.c102 + 3 * c.r24 * g.c003
  c013 :=
    c.q1 * g.c003 + c.q2 * g.c012 + c.r02 * g.c111 + c.r05 * g.c102 +
    2 * c.r12 * g.c021 + c.r15 * g.c012 + 2 * c.r22 * g.c012 + 3 * c.r25 * g.c003
  c220 :=
    c.q0 * g.c120 + c.q1 * g.c210 + c.r00 * g.c120 + 3 * c.r01 * g.c300 +
    2 * c.r03 * g.c210 + 3 * c.r10 * g.c030 + c.r11 * g.c210 + 2 * c.r13 * g.c120 +
    c.r20 * g.c021 + c.r21 * g.c201 + c.r23 * g.c111
  c202 :=
    c.q0 * g.c102 + c.q2 * g.c201 + c.r00 * g.c102 + 3 * c.r02 * g.c300 +
    2 * c.r04 * g.c201 + c.r10 * g.c012 + c.r12 * g.c210 + c.r14 * g.c111 +
    3 * c.r20 * g.c003 + c.r22 * g.c201 + 2 * c.r24 * g.c102
  c022 :=
    c.q1 * g.c012 + c.q2 * g.c021 + c.r01 * g.c102 + c.r02 * g.c120 +
    c.r05 * g.c111 + c.r11 * g.c012 + 3 * c.r12 * g.c030 + 2 * c.r15 * g.c021 +
    3 * c.r21 * g.c003 + c.r22 * g.c021 + 2 * c.r25 * g.c012
  c211 :=
    c.q0 * g.c111 + c.q1 * g.c201 + c.q2 * g.c210 + c.r00 * g.c111 +
    2 * c.r03 * g.c201 + 2 * c.r04 * g.c210 + 3 * c.r05 * g.c300 + 2 * c.r10 * g.c021 +
    c.r13 * g.c111 + 2 * c.r14 * g.c120 + c.r15 * g.c210 + 2 * c.r20 * g.c012 +
    2 * c.r23 * g.c102 + c.r24 * g.c111 + c.r25 * g.c201
  c121 :=
    c.q0 * g.c021 + c.q1 * g.c111 + c.q2 * g.c120 + 2 * c.r01 * g.c201 +
    c.r03 * g.c111 + c.r04 * g.c120 + 2 * c.r05 * g.c210 + c.r11 * g.c111 +
    2 * c.r13 * g.c021 + 3 * c.r14 * g.c030 + 2 * c.r15 * g.c120 + 2 * c.r21 * g.c102 +
    2 * c.r23 * g.c012 + c.r24 * g.c021 + c.r25 * g.c111
  c112 :=
    c.q0 * g.c012 + c.q1 * g.c102 + c.q2 * g.c111 + 2 * c.r02 * g.c210 +
    c.r03 * g.c102 + c.r04 * g.c111 + 2 * c.r05 * g.c201 + 2 * c.r12 * g.c120 +
    c.r13 * g.c012 + 2 * c.r14 * g.c021 + c.r15 * g.c111 + c.r22 * g.c111 +
    3 * c.r23 * g.c003 + 2 * c.r24 * g.c012 + 2 * c.r25 * g.c102

private lemma pderiv_zero_cubic3 {R : Type*} [CommRing R] (g : Cubic3 R) :
    pderiv 0 g.toMvPoly =
      C (3 * g.c300) * X 0 ^ 2 + C g.c120 * X 1 ^ 2 + C g.c102 * X 2 ^ 2 +
        C (2 * g.c210) * X 0 * X 1 + C (2 * g.c201) * X 0 * X 2 +
        C g.c111 * X 1 * X 2 := by
  simp only [Cubic3.toMvPoly, map_add, map_mul, map_ofNat, pderiv_mul, pderiv_C, pderiv_pow,
    pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    mul_zero, zero_mul, add_zero, zero_add, mul_one, Nat.cast_ofNat]
  ring

private lemma pderiv_one_cubic3 {R : Type*} [CommRing R] (g : Cubic3 R) :
    pderiv 1 g.toMvPoly =
      C g.c210 * X 0 ^ 2 + C (3 * g.c030) * X 1 ^ 2 + C g.c012 * X 2 ^ 2 +
        C (2 * g.c120) * X 0 * X 1 + C g.c111 * X 0 * X 2 +
        C (2 * g.c021) * X 1 * X 2 := by
  simp only [Cubic3.toMvPoly, map_add, map_mul, map_ofNat, pderiv_mul, pderiv_C, pderiv_pow,
    pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    mul_zero, zero_mul, add_zero, zero_add, mul_one, Nat.cast_ofNat]
  ring

private lemma pderiv_two_cubic3 {R : Type*} [CommRing R] (g : Cubic3 R) :
    pderiv 2 g.toMvPoly =
      C g.c201 * X 0 ^ 2 + C g.c021 * X 1 ^ 2 + C (3 * g.c003) * X 2 ^ 2 +
        C g.c111 * X 0 * X 1 + C (2 * g.c102) * X 0 * X 2 +
        C (2 * g.c012) * X 1 * X 2 := by
  simp only [Cubic3.toMvPoly, map_add, map_mul, map_ofNat, pderiv_mul, pderiv_C, pderiv_pow,
    pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    mul_zero, zero_mul, add_zero, zero_add, mul_one, Nat.cast_ofNat]
  ring

private lemma quartic3_toMvPoly_apply {R : Type*} [CommRing R]
    (g : Cubic3 R) (c : Cert3 R) :
    (c.apply g).toMvPoly =
      c.q * g.toMvPoly +
        Cert3.quad c.r00 c.r01 c.r02 c.r03 c.r04 c.r05 * pderiv 0 g.toMvPoly +
        Cert3.quad c.r10 c.r11 c.r12 c.r13 c.r14 c.r15 * pderiv 1 g.toMvPoly +
        Cert3.quad c.r20 c.r21 c.r22 c.r23 c.r24 c.r25 * pderiv 2 g.toMvPoly := by
  rw [pderiv_zero_cubic3, pderiv_one_cubic3, pderiv_two_cubic3]
  simp only [Quartic3.toMvPoly, Cert3.apply, Cert3.q, Cert3.quad, Cubic3.toMvPoly,
    map_add, map_mul, map_ofNat]
  ring

private lemma isKSmoothHypersurface_of_cubic3_certs {K : Type*} [Field K]
    (g : Cubic3 K) (cert : Fin 3 → Cert3 K)
    (hcert : ∀ m : Fin 3, (cert m).apply g = Quartic3.target m) :
    IsKSmoothHypersurface 3 g.toMvPoly := by
  let Kbar := AlgebraicClosure K
  let φ : K →+* Kbar := algebraMap K Kbar
  rw [isKSmoothHypersurface_def, isSmoothHypersurfaceForm_iff]
  refine ⟨g.toMvPoly_isHomogeneous.map φ, fun b hb hbG ↦ ?_⟩
  by_contra! hall
  have hbm : ∀ m : Fin 3, b m = 0 := by
    intro m
    have hid := congrArg (MvPolynomial.map φ ∘ Quartic3.toMvPoly) (hcert m)
    simp only [Function.comp_apply, Quartic3.toMvPoly_target, map_pow, map_X] at hid
    rw [quartic3_toMvPoly_apply] at hid
    simp only [map_add, map_mul, ← pderiv_map] at hid
    have heval := congrArg (eval b) hid
    have h0 : eval b (pderiv 0 (g.toMvPoly.map φ)) = 0 := hall 0
    have h1 : eval b (pderiv 1 (g.toMvPoly.map φ)) = 0 := hall 1
    have h2 : eval b (pderiv 2 (g.toMvPoly.map φ)) = 0 := hall 2
    simp only [map_add, map_mul, eval_pow, eval_X, Kbar, φ, hbG, h0, h1, h2, mul_zero,
      add_zero] at heval
    exact eq_zero_of_pow_eq_zero heval.symm
  apply hb
  ext m
  exact hbm m

private def example9Rep : Fin 13 → (Fin 3 → ZMod 3)
  | 0 => ![0, 0, 1]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 1]
  | 3 => ![0, 1, 2]
  | 4 => ![1, 0, 0]
  | 5 => ![1, 0, 1]
  | 6 => ![1, 0, 2]
  | 7 => ![1, 1, 0]
  | 8 => ![1, 1, 1]
  | 9 => ![1, 1, 2]
  | 10 => ![1, 2, 0]
  | 11 => ![1, 2, 1]
  | 12 => ![1, 2, 2]

private def cubicF0 : Cubic3 (ZMod 3) :=
  ⟨1, 1, 1, 1, 1, 2, 1, 2, 0, 1⟩

private def cubicF1 : Cubic3 (ZMod 3) :=
  ⟨1, 0, 1, 1, 2, 0, 1, 0, 0, 2⟩

private def cubicF2 : Cubic3 (ZMod 3) :=
  ⟨1, 1, 0, 2, 1, 1, 1, 0, 2, 1⟩

private lemma cubicF0_toMvPoly : cubicF0.toMvPoly = example9F0 := by
  have h2 : (C (2 : ZMod 3) : MvPolynomial (Fin 3) (ZMod 3)) = -1 := by
    rw [← C_1, ← C_neg]
    rfl
  simp only [cubicF0, Cubic3.toMvPoly, example9F0, C_0, C_1, h2]
  ring

private lemma cubicF1_toMvPoly : cubicF1.toMvPoly = example9F1 := by
  have h2 : (C (2 : ZMod 3) : MvPolynomial (Fin 3) (ZMod 3)) = -1 := by
    rw [← C_1, ← C_neg]
    rfl
  simp only [cubicF1, Cubic3.toMvPoly, example9F1, C_0, C_1, h2]
  ring

private lemma cubicF2_toMvPoly : cubicF2.toMvPoly = example9F2 := by
  have h2 : (C (2 : ZMod 3) : MvPolynomial (Fin 3) (ZMod 3)) = -1 := by
    rw [← C_1, ← C_neg]
    rfl
  simp only [cubicF2, Cubic3.toMvPoly, example9F2, C_0, C_1, h2]
  ring

private def example9RepCubic (k : Fin 13) : Cubic3 (ZMod 3) :=
  (cubicF0.smul (example9Rep k 0)).add
    ((cubicF1.smul (example9Rep k 1)).add (cubicF2.smul (example9Rep k 2)))

private lemma example9RepCubic_toMvPoly (k : Fin 13) :
    (example9RepCubic k).toMvPoly = ∑ i : Fin 3, example9Rep k i • example9F i := by
  rw [example9RepCubic, Cubic3.toMvPoly_add, Cubic3.toMvPoly_add, Cubic3.toMvPoly_smul,
    Cubic3.toMvPoly_smul, Cubic3.toMvPoly_smul, cubicF0_toMvPoly, cubicF1_toMvPoly,
    cubicF2_toMvPoly, Fin.sum_univ_three, add_assoc]
  rfl

private def example9Cert (k : Fin 13) (m : Fin 3) : Cert3 (ZMod 3) :=
  match k.1, m.1 with
  | 0, 0 => ⟨1, 1, 1, 1, 2, 1, 0, 2, 0, 1, 1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0⟩
  | 0, 1 => ⟨2, 1, 2, 1, 0, 2, 2, 2, 2, 1, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0⟩
  | 0, 2 => ⟨2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
  | 1, 0 => ⟨1, 1, 0, 2, 0, 0, 2, 1, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 1, 1 => ⟨2, 2, 0, 2, 2, 0, 1, 2, 0, 1, 0, 2, 1, 1, 0, 0, 1, 0, 0, 0, 0⟩
  | 1, 2 => ⟨2, 2, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 2, 0 => ⟨2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0⟩
  | 2, 1 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2, 2 => ⟨0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0⟩
  | 3, 0 => ⟨0, 0, 2, 1, 0, 1, 0, 2, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0⟩
  | 3, 1 => ⟨0, 1, 0, 0, 1, 2, 0, 1, 1, 2, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0⟩
  | 3, 2 => ⟨0, 1, 0, 2, 2, 2, 0, 0, 2, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 4, 0 => ⟨2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 4, 1 => ⟨2, 0, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0⟩
  | 4, 2 => ⟨2, 2, 1, 0, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 5, 0 => ⟨1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0⟩
  | 5, 1 => ⟨0, 1, 0, 1, 0, 1, 2, 2, 2, 1, 0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0⟩
  | 5, 2 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 6, 0 => ⟨1, 2, 1, 0, 0, 2, 0, 2, 0, 2, 2, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0⟩
  | 6, 1 => ⟨1, 2, 1, 1, 1, 2, 0, 2, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0⟩
  | 6, 2 => ⟨0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0⟩
  | 7, 0 => ⟨1, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0⟩
  | 7, 1 => ⟨0, 2, 0, 2, 1, 0, 0, 0, 2, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0⟩
  | 7, 2 => ⟨1, 2, 2, 1, 2, 0, 0, 0, 2, 2, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0⟩
  | 8, 0 => ⟨0, 0, 1, 1, 2, 0, 2, 1, 2, 1, 0, 2, 1, 0, 0, 0, 2, 0, 0, 0, 0⟩
  | 8, 1 => ⟨2, 2, 1, 2, 1, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 8, 2 => ⟨0, 0, 2, 2, 1, 0, 1, 2, 1, 0, 0, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0⟩
  | 9, 0 => ⟨1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 9, 1 => ⟨0, 0, 0, 0, 1, 2, 1, 1, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 9, 2 => ⟨0, 0, 1, 2, 0, 2, 1, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 10, 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0⟩
  | 10, 1 => ⟨0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 10, 2 => ⟨0, 0, 1, 0, 0, 2, 1, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩
  | 11, 0 => ⟨2, 0, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0⟩
  | 11, 1 => ⟨2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0⟩
  | 11, 2 => ⟨0, 1, 0, 2, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | 12, 0 => ⟨0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0⟩
  | 12, 1 => ⟨0, 0, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 2, 0, 0, 2, 2, 1, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩

private lemma example9Cert_valid :
    ∀ p : Fin 13 × Fin 3,
      (example9Cert p.1 p.2).apply (example9RepCubic p.1) = Quartic3.target p.2 := by
  decide

private lemma exists_smul_example9Rep :
    ∀ a : Fin 3 → ZMod 3, a ≠ 0 → ∃ k : Fin 13, ∃ c : ZMod 3, c ≠ 0 ∧ a = c • example9Rep k := by
  decide

/-- The three cubic forms `example9F` in `𝔽₃[x₀, x₁, x₂]` span a `2`-dimensional `𝔽₃`-smooth linear
system in `ℙ²`. -/
theorem example9_isKSmoothLinearSystem : IsKSmoothLinearSystem 3 example9F := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change example9F0.IsHomogeneous 3
      rw [← cubicF0_toMvPoly]
      exact cubicF0.toMvPoly_isHomogeneous
    · change example9F1.IsHomogeneous 3
      rw [← cubicF1_toMvPoly]
      exact cubicF1.toMvPoly_isHomogeneous
    · change example9F2.IsHomogeneous 3
      rw [← cubicF2_toMvPoly]
      exact cubicF2.toMvPoly_isHomogeneous
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    have ha' : a 0 • example9F0 + a 1 • example9F1 + a 2 • example9F2 = 0 := by
      simpa [example9F, Fin.sum_univ_three, add_assoc] using ha
    have hc1 : a 0 + a 2 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 3) ↦ p.coeff (Finsupp.single 1 3)) ha'
      have hf0 : example9F0.coeff (Finsupp.single 1 3) = 1 := by
        rw [← cubicF0_toMvPoly, cubicF0.toMvPoly_isHomogeneous.coeff_single_eq_eval 1]
        simp [Cubic3.toMvPoly, cubicF0]
      have hf1 : example9F1.coeff (Finsupp.single 1 3) = 0 := by
        rw [← cubicF1_toMvPoly, cubicF1.toMvPoly_isHomogeneous.coeff_single_eq_eval 1]
        simp [Cubic3.toMvPoly, cubicF1]
      have hf2 : example9F2.coeff (Finsupp.single 1 3) = 1 := by
        rw [← cubicF2_toMvPoly, cubicF2.toMvPoly_isHomogeneous.coeff_single_eq_eval 1]
        simp [Cubic3.toMvPoly, cubicF2]
      simpa [hf0, hf1, hf2] using h
    have hc2 : a 0 + a 1 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 3) ↦ p.coeff (Finsupp.single 2 3)) ha'
      have hf0 : example9F0.coeff (Finsupp.single 2 3) = 1 := by
        rw [← cubicF0_toMvPoly, cubicF0.toMvPoly_isHomogeneous.coeff_single_eq_eval 2]
        simp [Cubic3.toMvPoly, cubicF0]
      have hf1 : example9F1.coeff (Finsupp.single 2 3) = 1 := by
        rw [← cubicF1_toMvPoly, cubicF1.toMvPoly_isHomogeneous.coeff_single_eq_eval 2]
        simp [Cubic3.toMvPoly, cubicF1]
      have hf2 : example9F2.coeff (Finsupp.single 2 3) = 0 := by
        rw [← cubicF2_toMvPoly, cubicF2.toMvPoly_isHomogeneous.coeff_single_eq_eval 2]
        simp [Cubic3.toMvPoly, cubicF2]
      simpa [hf0, hf1, hf2] using h
    have hc0 : a 0 + a 1 + a 2 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 3) ↦ p.coeff (Finsupp.single 0 3)) ha'
      have hf0 : example9F0.coeff (Finsupp.single 0 3) = 1 := by
        rw [← cubicF0_toMvPoly, cubicF0.toMvPoly_isHomogeneous.coeff_single_eq_eval 0]
        simp [Cubic3.toMvPoly, cubicF0]
      have hf1 : example9F1.coeff (Finsupp.single 0 3) = 1 := by
        rw [← cubicF1_toMvPoly, cubicF1.toMvPoly_isHomogeneous.coeff_single_eq_eval 0]
        simp [Cubic3.toMvPoly, cubicF1]
      have hf2 : example9F2.coeff (Finsupp.single 0 3) = 1 := by
        rw [← cubicF2_toMvPoly, cubicF2.toMvPoly_isHomogeneous.coeff_single_eq_eval 0]
        simp [Cubic3.toMvPoly, cubicF2]
      simpa [hf0, hf1, hf2] using h
    have ha2 : a 2 = 0 := by rw [hc2, zero_add] at hc0; exact hc0
    have ha0 : a 0 = 0 := by rw [ha2, add_zero] at hc1; exact hc1
    have ha1 : a 1 = 0 := by rw [ha0, zero_add] at hc2; exact hc2
    fin_cases i <;> assumption
  · intro a ha
    obtain ⟨k, c, hc, rfl⟩ := exists_smul_example9Rep a ha
    have hsum : (∑ i : Fin 3, (c • example9Rep k) i • example9F i) =
        c • (example9RepCubic k).toMvPoly := by
      rw [example9RepCubic_toMvPoly, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [hsum]
    exact (isKSmoothHypersurface_of_cubic3_certs (example9RepCubic k) (example9Cert k)
      fun m ↦ example9Cert_valid (k, m)).smul hc

end QuadricsInCharTwo

end Papers.arxiv_2207_00918

end
