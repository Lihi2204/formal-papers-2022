module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2209_04932.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Quadratic Forms, Polarization, and Essential Rank (§2.3)

Homogeneous parts of degree-$\le 2$ multivariate polynomials, associated symmetric bilinear form
`quadBilinForm`, polarization identity, diagonal quadratic polynomials `diagQuad`, and the essential
rank inequality $\mathrm{erk}(q) \le \mathrm{erk}(b)$ for Gowers and Karam (`arXiv:2209.04932`,
Section 2.3) under standard Lean axioms.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 2.3):
- Quadratic/linear/constant decomposition and polarization: `quadPart`, `linPart`, `constPart`,
  `eq_quadPart_add_linPart_add_constPart`, `quadBilinForm`, `poly_polarization_eq`.
- Definition `\label{Essential rank of a quadratic form}` (line 348): `diagQuad`, `IsDiagQuad`,
  `quadEssentialRank`, `bilinEssentialRank`.
- Lemma `\label{The Essential rank of a quadratic form is at least the essential rank of the
  associated bilinear form}` (line 350): `quadEssentialRank_le_bilinEssentialRank`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2209_04932

/-! ### Homogeneous components and associated symmetric bilinear form -/

section QuadBilin

/-- The degree-$2$ homogeneous component of a multivariate polynomial. -/
noncomputable def quadPart {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    MvPolynomial σ R := MvPolynomial.homogeneousComponent 2 P

lemma quadPart_def {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    quadPart P = MvPolynomial.homogeneousComponent 2 P := by rfl

/-- The degree-$1$ homogeneous component of a multivariate polynomial. -/
noncomputable def linPart {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    MvPolynomial σ R := MvPolynomial.homogeneousComponent 1 P

lemma linPart_def {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    linPart P = MvPolynomial.homogeneousComponent 1 P := by rfl

/-- The degree-$0$ (constant) homogeneous component of a multivariate polynomial. -/
noncomputable def constPart {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    MvPolynomial σ R := MvPolynomial.homogeneousComponent 0 P

lemma constPart_def {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    constPart P = MvPolynomial.homogeneousComponent 0 P := by rfl

lemma quadPart_isHomogeneous {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    (quadPart P).IsHomogeneous 2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 P

lemma linPart_isHomogeneous {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    (linPart P).IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 P

lemma constPart_isHomogeneous {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    (constPart P).IsHomogeneous 0 := MvPolynomial.homogeneousComponent_isHomogeneous 0 P

lemma totalDegree_quadPart_le {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    (quadPart P).totalDegree ≤ 2 := (quadPart_isHomogeneous P).totalDegree_le

lemma totalDegree_linPart_le {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    (linPart P).totalDegree ≤ 1 := (linPart_isHomogeneous P).totalDegree_le

lemma totalDegree_constPart_le {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    (constPart P).totalDegree ≤ 0 := (constPart_isHomogeneous P).totalDegree_le

lemma constPart_eq_C {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    constPart P = MvPolynomial.C (P.coeff 0) := MvPolynomial.homogeneousComponent_zero P

/-- Decomposition of a polynomial of total degree at most $2$ into its quadratic, linear, and
constant homogeneous parts. -/
theorem eq_quadPart_add_linPart_add_constPart {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} (hP : P.totalDegree ≤ 2) :
    P = quadPart P + linPart P + constPart P := by
  ext m
  change P.coeff m = (MvPolynomial.homogeneousComponent 2 P).coeff m +
    (MvPolynomial.homogeneousComponent 1 P).coeff m +
    (MvPolynomial.homogeneousComponent 0 P).coeff m
  simp only [MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : m.degree ≤ 2
  · have : m.degree = 0 ∨ m.degree = 1 ∨ m.degree = 2 := by omega
    rcases this with hd | hd | hd <;> simp [hd]
  · rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (by have := Finsupp.degree_apply m; omega)]
    simp [show m.degree ≠ 0 by omega, show m.degree ≠ 1 by omega, show m.degree ≠ 2 by omega]

private lemma finsupp_eq_single_of_degree_eq_one {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 1) :
    ∃ i : Fin n, m = Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ := (Finsupp.support_nonempty_iff (f := m)).mpr (by rintro rfl; simp at hm)
  refine ⟨i, Finsupp.ext fun k ↦ ?_⟩
  have hle : m i ≤ m.degree :=
    (Finsupp.degree_apply m) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  have hi1 : m i = 1 := by
    have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi); omega
  by_cases hki : k = i
  · subst k; simp [hi1]
  · rw [Finsupp.single_eq_of_ne hki]; by_contra hk0
    have hsum : m i + m k ≤ m.degree := by
      rw [← Finset.sum_pair (Ne.symm hki), Finsupp.degree_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hi
        · rwa [Finset.mem_singleton.mp hu', Finsupp.mem_support_iff]) fun _ _ _ ↦ Nat.zero_le _
    have := Nat.one_le_iff_ne_zero.mpr hk0; omega

private lemma finsupp_eq_single_add_single_of_degree_eq_two {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.degree = 2) : ∃ i j : Fin n, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  obtain ⟨i, hi⟩ := (Finsupp.support_nonempty_iff (f := m)).mpr (by rintro rfl; simp at hm)
  have hi1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
    ext k; by_cases hki : k = i <;> simp [hki, Nat.add_sub_of_le hi1]
  have hm'1 : (m - Finsupp.single i 1).degree = 1 := by
    have hd := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single, hm] at hd; omega
  obtain ⟨j, hj⟩ := finsupp_eq_single_of_degree_eq_one hm'1
  exact ⟨i, j, by rw [← hadd, hj]⟩

/-- Expansion of `linPart P` as a linear combination of coordinate indeterminates. -/
lemma linPart_eq_sum {n : ℕ} {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin n) R) :
    linPart P = ∑ i : Fin n, MvPolynomial.C (P.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  ext m
  have hterm : ∀ i : Fin n,
      (MvPolynomial.C (P.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff m =
        if m = Finsupp.single i 1 then P.coeff (Finsupp.single i 1) else 0 := fun i ↦ by
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : Finsupp.single i 1 = m
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  simp only [linPart_def, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, hterm]
  by_cases hm : m.degree = 1
  · obtain ⟨i₀, rfl⟩ := finsupp_eq_single_of_degree_eq_one hm
    simp only [Finsupp.degree_single, ↓reduceIte]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      (hne (Finsupp.single_left_injective (by decide) h.symm)).elim) (by simp)]
    simp
  · simp only [hm, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hm (by rw [h, Finsupp.degree_single])).elim

/-- Evaluation of an affine polynomial (`totalDegree ≤ 1`) as constant plus linear combination. -/
lemma eval_eq_affine_of_totalDegree_le_one {n : ℕ} {R : Type*} [CommRing R]
    {A : MvPolynomial (Fin n) R} (hA : A.totalDegree ≤ 1) (x : Fin n → R) :
    MvPolynomial.eval x A = A.coeff 0 + ∑ i : Fin n, A.coeff (Finsupp.single i 1) * x i := by
  have hq0 : quadPart A = 0 := by
    ext m
    change (MvPolynomial.homogeneousComponent 2 A).coeff m = 0
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by have := Finsupp.degree_apply m; omega)
    · rfl
  have h := eq_quadPart_add_linPart_add_constPart (hA.trans (by decide))
  rw [hq0, zero_add] at h
  conv_lhs => rw [h, map_add, linPart_eq_sum, constPart_eq_C, map_sum, MvPolynomial.eval_C]
  simp [mul_comm, add_comm]

private lemma eval_linPart_add {n : ℕ} {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin n) R)
    (x y : Fin n → R) :
    MvPolynomial.eval (x + y) (linPart P) =
      MvPolynomial.eval x (linPart P) + MvPolynomial.eval y (linPart P) := by
  rw [linPart_eq_sum]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  omega

/-- The symmetric bilinear form associated with a degree-$2$ polynomial `q` over
$\mathbb{Z}/p\mathbb{Z}$ for prime $p \ge 3$. -/
noncomputable def quadBilinForm {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (q : MvPolynomial (Fin n) (ZMod p)) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  let half : ZMod p := ((IsUnit.mk0 (2 : ZMod p) (two_ne_zero_zmod hp)).unit⁻¹ : (ZMod p)ˣ)
  Matrix.toLinearMap₂' (ZMod p) (Matrix.of fun i j ↦
    if i = j then q.coeff (Finsupp.single i 2)
    else half * q.coeff (Finsupp.single i 1 + Finsupp.single j 1))

lemma quadBilinForm_def {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (q : MvPolynomial (Fin n) (ZMod p)) :
    quadBilinForm hp q =
      Matrix.toLinearMap₂' (ZMod p) (Matrix.of fun i j ↦
        if i = j then q.coeff (Finsupp.single i 2)
        else (2 : ZMod p)⁻¹ * q.coeff (Finsupp.single i 1 + Finsupp.single j 1)) := by
  have hu := (IsUnit.mk0 (2 : ZMod p) (two_ne_zero_zmod hp)).unit_spec
  have hmul : (2 : ZMod p) *
      (((IsUnit.mk0 (2 : ZMod p) (two_ne_zero_zmod hp)).unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    simpa [hu] using Units.mul_inv (IsUnit.mk0 (2 : ZMod p) (two_ne_zero_zmod hp)).unit
  unfold quadBilinForm; ext i j; simp [(inv_eq_of_mul_eq_one_right hmul).symm]

lemma quadBilinForm_apply {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (q : MvPolynomial (Fin n) (ZMod p)) (x y : Fin n → ZMod p) :
    quadBilinForm hp q x y =
      ∑ i : Fin n, ∑ j : Fin n, y j * (x i *
        (if i = j then q.coeff (Finsupp.single i 2)
         else (2 : ZMod p)⁻¹ * q.coeff (Finsupp.single i 1 + Finsupp.single j 1))) := by
  rw [quadBilinForm_def, Matrix.toLinearMap₂'_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [smul_eq_mul, Matrix.of_apply]; ring

@[simp] lemma quadBilinForm_single {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (q : MvPolynomial (Fin n) (ZMod p)) (i j : Fin n) :
    quadBilinForm hp q (Pi.single i 1) (Pi.single j 1) =
      if i = j then q.coeff (Finsupp.single i 2)
      else (2 : ZMod p)⁻¹ * q.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [quadBilinForm_apply, Finset.sum_eq_single i (fun u _ hui ↦
    Finset.sum_eq_zero fun v _ ↦ by simp [Pi.single_eq_of_ne hui]) (by simp),
    Finset.sum_eq_single j (fun v _ hvj ↦ by simp [Pi.single_eq_of_ne hvj]) (by simp)]
  simp

/-- Symmetry of the bilinear form `quadBilinForm`. -/
theorem quadBilinForm_symm {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (q : MvPolynomial (Fin n) (ZMod p)) (x y : Fin n → ZMod p) :
    quadBilinForm hp q x y = quadBilinForm hp q y x := by
  rw [quadBilinForm_apply, quadBilinForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; ring
  · simp only [hij, Ne.symm hij, ↓reduceIte]; rw [add_comm (Finsupp.single i 1)]; ring

private lemma single_add_single_ne_single_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (u : Fin n) :
    (Finsupp.single i 1 : Fin n →₀ ℕ) + Finsupp.single j 1 ≠ Finsupp.single u 2 := by
  intro h; have := DFunLike.congr_fun h i; by_cases hui : u = i <;> simp [hui, hij] at this

private lemma single_add_single_eq_iff {n : ℕ} (i j u v : Fin n) :
    (Finsupp.single i 1 : Fin n →₀ ℕ) + Finsupp.single j 1 =
      Finsupp.single u 1 + Finsupp.single v 1 ↔ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]⟩
  have hu := DFunLike.congr_fun h u
  rcases eq_or_ne u i with rfl | hui
  · exact Or.inl ⟨rfl, (Finsupp.single_left_injective one_ne_zero (add_left_cancel h)).symm⟩
  · have huj : u = j := by
      by_contra huj; by_cases hvu : v = u <;> simp [Ne.symm hui, Ne.symm huj, hvu] at hu
    subst u; rw [add_comm] at h
    exact Or.inr ⟨rfl, (Finsupp.single_left_injective one_ne_zero (add_left_cancel h)).symm⟩

private lemma eval_monomial_single_add_single {n : ℕ} {F : Type*} [CommRing F]
    (u v : Fin n) (c : F) (x : Fin n → F) :
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) c) =
      c * (x u * x v) := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

private lemma sum_sum_ite_and {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (i j : α) (a : M) : (∑ u : α, ∑ v : α, if u = i ∧ v = j then a else 0) = a := by
  simp_rw [ite_and]
  rw [Finset.sum_eq_single i (fun u _ hu ↦ by simp [hu]) (by simp),
    Finset.sum_eq_single j (fun v _ hv ↦ by simp [hv]) (by simp)]
  simp

private lemma quadBilinForm_diag_monomial {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (i j : Fin n) (c : ZMod p) (x : Fin n → ZMod p) :
    quadBilinForm hp (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) c) x x =
      MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) c) := by
  rw [quadBilinForm_apply, eval_monomial_single_add_single]
  by_cases hij : i = j
  · subst hij
    have h2 : (Finsupp.single i 1 : Fin n →₀ ℕ) + Finsupp.single i 1 = Finsupp.single i 2 := by
      ext k; by_cases hki : k = i <;> simp [hki]
    rw [h2, Finset.sum_eq_single i (fun u _ hui ↦ Finset.sum_eq_zero fun v _ ↦ by
      by_cases huv : u = v
      · subst huv
        simp [MvPolynomial.coeff_monomial, show Finsupp.single i 2 ≠ Finsupp.single u 2 from
          fun h ↦ hui (Finsupp.single_left_injective (by decide) h.symm)]
      · simp [huv, MvPolynomial.coeff_monomial, (single_add_single_ne_single_two huv i).symm])
      (by simp), Finset.sum_eq_single i (fun v _ hvi ↦ by
      simp [Ne.symm hvi, MvPolynomial.coeff_monomial,
        (single_add_single_ne_single_two (Ne.symm hvi) i).symm]) (by simp)]
    simp [mul_left_comm, mul_comm]
  · have hpair : ∀ u v : Fin n,
        x v * (x u * (if u = v then
          (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) c).coeff
            (Finsupp.single u 2)
        else (2 : ZMod p)⁻¹ * (MvPolynomial.monomial
          (Finsupp.single i 1 + Finsupp.single j 1) c).coeff
          (Finsupp.single u 1 + Finsupp.single v 1))) =
        (if u = i ∧ v = j then (2 : ZMod p)⁻¹ * c * (x i * x j) else 0) +
          (if u = j ∧ v = i then (2 : ZMod p)⁻¹ * c * (x i * x j) else 0) := by
      intro u v; by_cases huv : u = v
      · subst huv
        simp [show ¬ (u = i ∧ u = j) from fun h ↦ hij (h.1.symm.trans h.2),
          show ¬ (u = j ∧ u = i) from fun h ↦ hij (h.2.symm.trans h.1),
          MvPolynomial.coeff_monomial, single_add_single_ne_single_two hij u]
      · simp only [huv, ↓reduceIte, MvPolynomial.coeff_monomial, single_add_single_eq_iff]
        by_cases h1 : u = i ∧ v = j
        · rcases h1 with ⟨rfl, rfl⟩; simp [hij]; ring
        · by_cases h2 : u = j ∧ v = i
          · rcases h2 with ⟨rfl, rfl⟩; simp [Ne.symm hij]; ring
          · simp [h1, h2]
    rw [Finset.sum_congr rfl fun u _ ↦ (Finset.sum_congr rfl fun v _ ↦ hpair u v).trans
      (Finset.sum_add_distrib), Finset.sum_add_distrib, sum_sum_ite_and, sum_sum_ite_and]
    have hmul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp)
    calc (2 : ZMod p)⁻¹ * c * (x i * x j) + (2 : ZMod p)⁻¹ * c * (x i * x j)
        = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (c * (x i * x j)) := by ring
      _ = c * (x i * x j) := by rw [hmul, one_mul]

/-- Diagonal evaluation of `quadBilinForm hp q` for a homogeneous quadratic polynomial `q`. -/
theorem quadBilinForm_diag_of_isHomogeneous {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {q : MvPolynomial (Fin n) (ZMod p)} (hq : q.IsHomogeneous 2) (x : Fin n → ZMod p) :
    quadBilinForm hp q x x = MvPolynomial.eval x q := by
  classical
  have hlin : ∀ P₁ P₂ : MvPolynomial (Fin n) (ZMod p),
      quadBilinForm hp (P₁ + P₂) x x = quadBilinForm hp P₁ x x + quadBilinForm hp P₂ x x := by
    intro P₁ P₂; simp only [quadBilinForm_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hsum : ∀ (A : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) (ZMod p)),
      quadBilinForm hp (∑ m ∈ A, f m) x x = ∑ m ∈ A, quadBilinForm hp (f m) x x := by
    intro A f; induction A using Finset.induction_on with
    | empty => simp [quadBilinForm_apply]
    | insert m A hm ih => rw [Finset.sum_insert hm, hlin, ih, Finset.sum_insert hm]
  conv_lhs => rw [q.as_sum, hsum]
  conv_rhs => rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨i, j, rfl⟩ := finsupp_eq_single_add_single_of_degree_eq_two
    (by rw [Finsupp.degree_eq_weight_one]; exact hq (MvPolynomial.mem_support_iff.mp hm))
  exact quadBilinForm_diag_monomial hp i j _ x

/-- Diagonal evaluation of `quadBilinForm hp (quadPart P)`. -/
theorem quadBilinForm_diag {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    quadBilinForm hp (quadPart P) x x = MvPolynomial.eval x (quadPart P) :=
  quadBilinForm_diag_of_isHomogeneous hp (quadPart_isHomogeneous P) x

/-- Polarization identity for polynomials of total degree at most $2$ over $\mathbb{Z}/p\mathbb{Z}$
($p \ge 3$ prime). -/
theorem poly_polarization_eq {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    (x x' y y' : Fin n → ZMod p) :
    MvPolynomial.eval (x + y) P - MvPolynomial.eval (x + y') P -
        MvPolynomial.eval (x' + y) P + MvPolynomial.eval (x' + y') P =
      2 * quadBilinForm hp (quadPart P) (x - x') (y - y') := by
  have hdecomp : ∀ z : Fin n → ZMod p, MvPolynomial.eval z P =
      quadBilinForm hp (quadPart P) z z + MvPolynomial.eval z (linPart P) + P.coeff 0 := fun z ↦ by
    conv_lhs => rw [eq_quadPart_add_linPart_add_constPart hP]
    rw [map_add, map_add, quadBilinForm_diag hp P z, constPart_eq_C, MvPolynomial.eval_C]
  rw [hdecomp (x + y), hdecomp (x + y'), hdecomp (x' + y), hdecomp (x' + y'),
    eval_linPart_add, eval_linPart_add, eval_linPart_add, eval_linPart_add]
  set b := quadBilinForm hp (quadPart P)
  have hb_exp : ∀ u v : Fin n → ZMod p, b (u + v) (u + v) = b u u + 2 * b u v + b v v :=
    fun u v ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [quadBilinForm_symm hp (quadPart P) v u]; ring
  rw [hb_exp x y, hb_exp x y', hb_exp x' y, hb_exp x' y']
  have hsub : b (x - x') (y - y') = b x y - b x y' - b x' y + b x' y' := by
    simp only [sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]; ring
  rw [hsub]; ring

end QuadBilin

/-! ### Essential rank of quadratic and bilinear forms -/

section EssentialRank

/-- Diagonal quadratic polynomial $\sum_{i=1}^n c_i X_i^2$. -/
noncomputable def diagQuad {n : ℕ} {F : Type*} [CommRing F] (c : Fin n → F) :
    MvPolynomial (Fin n) F := ∑ i : Fin n, MvPolynomial.C (c i) * (MvPolynomial.X i) ^ 2

lemma diagQuad_def {n : ℕ} {F : Type*} [CommRing F] (c : Fin n → F) :
    diagQuad c = ∑ i : Fin n, MvPolynomial.C (c i) * (MvPolynomial.X i) ^ 2 := by rfl

@[simp] lemma eval_diagQuad {n : ℕ} {F : Type*} [CommRing F] (c : Fin n → F) (x : Fin n → F) :
    MvPolynomial.eval x (diagQuad c) = ∑ i : Fin n, c i * x i ^ 2 := by simp [diagQuad_def]

@[simp] lemma diagQuad_zero {n : ℕ} {F : Type*} [CommRing F] :
    diagQuad (0 : Fin n → F) = 0 := by simp [diagQuad_def]

lemma diagQuad_neg {n : ℕ} {F : Type*} [CommRing F] (c : Fin n → F) :
    diagQuad (-c) = -diagQuad c := by simp [diagQuad_def, Finset.sum_neg_distrib]

lemma diagQuad_isHomogeneous {n : ℕ} {F : Type*} [CommRing F] (c : Fin n → F) :
    (diagQuad c).IsHomogeneous 2 := by
  rw [diagQuad_def]
  exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun i _ ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (c i)).mul
      ((MvPolynomial.isHomogeneous_X F i).pow 2)

lemma totalDegree_diagQuad_le {n : ℕ} {F : Type*} [CommRing F] (c : Fin n → F) :
    (diagQuad c).totalDegree ≤ 2 := (diagQuad_isHomogeneous c).totalDegree_le

lemma polyRankDeg_two_diagQuad_le {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) :
    polyRankDeg 2 (diagQuad c) ≤ (Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)).card := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  have hX : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := fun i ↦ by
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
  have hCX : ∀ i : Fin n, (MvPolynomial.C (c i) * MvPolynomial.X i).totalDegree ≤ 1 := fun i ↦ by
    rw [MvPolynomial.C_mul_X_eq_monomial]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
  rw [polyRankDeg_le_iff (totalDegree_diagQuad_le c), hasPolyRankDegLe_iff_of_two_le (by decide)]
  refine ⟨fun k ↦ MvPolynomial.C (c (e k).1) * MvPolynomial.X (e k).1,
    fun k ↦ MvPolynomial.X (e k).1, fun k ↦ (hCX _).trans_lt (by decide),
    fun k ↦ (hX _).trans_lt (by decide),
    fun k ↦ by have h1 := hCX (e k).1; have h2 := hX (e k).1; dsimp only; omega, ?_⟩
  rw [diagQuad_def, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
    have h0 : c i = 0 := by simpa [S] using hi
    simp [h0]), ← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Predicate asserting that `q` is a diagonal quadratic polynomial. -/
def IsDiagQuad {n : ℕ} {F : Type*} [CommRing F] (q : MvPolynomial (Fin n) F) : Prop :=
  ∃ c : Fin n → F, q = diagQuad c

lemma isDiagQuad_def {n : ℕ} {F : Type*} [CommRing F] (q : MvPolynomial (Fin n) F) :
    IsDiagQuad q = ∃ c : Fin n → F, q = diagQuad c := by rfl

lemma isDiagQuad_iff {n : ℕ} {F : Type*} [CommRing F] {q : MvPolynomial (Fin n) F} :
    IsDiagQuad q ↔ ∃ c : Fin n → F, q = diagQuad c := by rfl

/-- Essential rank $\mathrm{erk}(q) = \min_{c} \mathrm{rk}_2(q + \sum_i c_i X_i^2)$ of a quadratic
polynomial `q`. -/
noncomputable def quadEssentialRank {n : ℕ} {F : Type*} [CommRing F]
    (q : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k : ℕ | ∃ c : Fin n → F, polyRankDeg 2 (q + diagQuad c) = k}

lemma quadEssentialRank_def {n : ℕ} {F : Type*} [CommRing F] (q : MvPolynomial (Fin n) F) :
    quadEssentialRank q = sInf {k : ℕ | ∃ c : Fin n → F, polyRankDeg 2 (q + diagQuad c) = k} := by
  rfl

lemma exists_diagQuad_polyRankDeg_eq {n : ℕ} {F : Type*} [CommRing F]
    (q : MvPolynomial (Fin n) F) :
    ∃ c : Fin n → F, polyRankDeg 2 (q + diagQuad c) = quadEssentialRank q :=
  Nat.sInf_mem (s := {k : ℕ | ∃ c : Fin n → F, polyRankDeg 2 (q + diagQuad c) = k})
    ⟨polyRankDeg 2 q, 0, by simp⟩

lemma quadEssentialRank_le_polyRankDeg {n : ℕ} {F : Type*} [CommRing F]
    (q : MvPolynomial (Fin n) F) :
    quadEssentialRank q ≤ polyRankDeg 2 q := Nat.sInf_le ⟨0, by simp⟩

/-- Essential rank $\mathrm{erk}(b)$ of a bilinear form `b`, defined via the essential partition
rank of its coordinate matrix tensor. -/
noncomputable def bilinEssentialRank {n : ℕ} {F : Type*} [CommRing F]
    (b : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) : ℕ :=
  TensorRank.essentialPartitionRank (fun x : Fin 2 → Fin n ↦
    b (Pi.single (x 0) 1) (Pi.single (x 1) 1))

lemma bilinEssentialRank_def {n : ℕ} {F : Type*} [CommRing F]
    (b : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) :
    bilinEssentialRank b = TensorRank.essentialPartitionRank (fun x : Fin 2 → Fin n ↦
      b (Pi.single (x 0) 1) (Pi.single (x 1) 1)) := by rfl

private lemma coeff_single_two_eq_eval {n : ℕ} {F : Type*} [CommRing F]
    {P : MvPolynomial (Fin n) F} (hP : P.IsHomogeneous 2) (i : Fin n) :
    P.coeff (Finsupp.single i 2) = MvPolynomial.eval (Pi.single i 1) P := by
  classical
  conv_rhs => rw [P.as_sum, map_sum]
  rw [Finset.sum_eq_single (Finsupp.single i 2) (fun m hm hne ↦ by
    obtain ⟨u, v, rfl⟩ := finsupp_eq_single_add_single_of_degree_eq_two
      (by rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hm))
    rw [eval_monomial_single_add_single]
    have huv : u ≠ i ∨ v ≠ i := by
      by_contra h; push Not at h; rcases h with ⟨hui, hvi⟩
      exact hne (by rw [hui, hvi]; ext w; by_cases hw : w = i <;> simp [hw])
    rcases huv with hu | hv
    · simp [Pi.single_eq_of_ne hu]
    · simp [Pi.single_eq_of_ne hv])
    (fun hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot])]
  simp [MvPolynomial.eval_monomial, Finsupp.prod_single_index]

private lemma coeff_single_add_single_eq_eval {n : ℕ} {F : Type*} [CommRing F]
    {P : MvPolynomial (Fin n) F} (hP : P.IsHomogeneous 2) {i j : Fin n} (hij : i ≠ j) :
    P.coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      MvPolynomial.eval (Pi.single i 1 + Pi.single j 1) P -
        MvPolynomial.eval (Pi.single i 1) P - MvPolynomial.eval (Pi.single j 1) P := by
  classical
  let ei : Fin n → F := Pi.single i 1
  let ej : Fin n → F := Pi.single j 1
  let m₀ : Fin n →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hterm : ∀ m ∈ P.support,
      MvPolynomial.eval (ei + ej) (MvPolynomial.monomial m (P.coeff m)) -
        MvPolynomial.eval ei (MvPolynomial.monomial m (P.coeff m)) -
        MvPolynomial.eval ej (MvPolynomial.monomial m (P.coeff m)) =
      if m = m₀ then P.coeff m else 0 := by
    intro m hm
    obtain ⟨u, v, rfl⟩ := finsupp_eq_single_add_single_of_degree_eq_two
      (by rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hm))
    repeat rw [eval_monomial_single_add_single]
    let c := P.coeff (Finsupp.single u 1 + Finsupp.single v 1)
    have hid : c * ((ei + ej) u * (ei + ej) v) - c * (ei u * ei v) -
        c * (ej u * ej v) = c * (ei u * ej v + ej u * ei v) := by
      simp only [Pi.add_apply]; ring
    have hm₀_iff : Finsupp.single u 1 + Finsupp.single v 1 = m₀ ↔
        (u = i ∧ v = j) ∨ (u = j ∧ v = i) :=
      eq_comm.trans (single_add_single_eq_iff i j u v)
    rw [hid]; simp only [hm₀_iff]
    by_cases h1 : u = i ∧ v = j
    · rcases h1 with ⟨rfl, rfl⟩
      simp [c, ei, ej, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
    · by_cases h2 : u = j ∧ v = i
      · rcases h2 with ⟨rfl, rfl⟩
        simp [c, ei, ej, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
      · have h0 : ei u * ej v + ej u * ei v = 0 := by
          by_cases hui : u = i <;> by_cases huj : u = j <;>
            by_cases hvi : v = i <;> by_cases hvj : v = j <;>
            simp_all [ei, ej, Pi.single_eq_of_ne]
        simp [h1, h2, h0]
  conv_rhs => rw [P.as_sum, map_sum, map_sum, map_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
  by_cases hm₀ : m₀ ∈ P.support
  · simp [hm₀]; rfl
  · simpa [hm₀] using MvPolynomial.notMem_support_iff.mp hm₀

private lemma eq_of_isHomogeneous_two_of_eval_eq {n : ℕ} {F : Type*} [CommRing F]
    {P₁ P₂ : MvPolynomial (Fin n) F} (h₁ : P₁.IsHomogeneous 2) (h₂ : P₂.IsHomogeneous 2)
    (heval : ∀ x : Fin n → F, MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂) : P₁ = P₂ := by
  ext m
  by_cases hm : m.degree = 2
  · obtain ⟨i, j, rfl⟩ := finsupp_eq_single_add_single_of_degree_eq_two hm
    by_cases hij : i = j
    · subst hij
      have h2 : (Finsupp.single i 1 : Fin n →₀ ℕ) + Finsupp.single i 1 = Finsupp.single i 2 := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [h2, coeff_single_two_eq_eval h₁ i, coeff_single_two_eq_eval h₂ i, heval]
    · rw [coeff_single_add_single_eq_eval h₁ hij, coeff_single_add_single_eq_eval h₂ hij,
        heval, heval, heval]
  · rw [h₁.coeff_eq_zero hm, h₂.coeff_eq_zero hm]

/-- Lemma L350 (`main.tex`, line 350): $\mathrm{erk}(q) \le \mathrm{erk}(b)$ whenever
$b(x, x) = q(x)$ for all $x \in F^n$. -/
theorem quadEssentialRank_le_bilinEssentialRank {n : ℕ} {F : Type*} [Field F]
    {q : MvPolynomial (Fin n) F} (hq : q.IsHomogeneous 2)
    (b : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (hqb : ∀ x : Fin n → F, MvPolynomial.eval x q = b x x) :
    quadEssentialRank q ≤ bilinEssentialRank b := by
  classical
  let T : (Fin 2 → Fin n) → F := fun idx ↦ b (Pi.single (idx 0) 1) (Pi.single (idx 1) 1)
  obtain ⟨V, hVdiag, hVrank⟩ := Nat.sInf_mem
    (s := {k | ∃ V, TensorRank.IsDiagSupported V ∧ PaperLib.Function.partitionRank (T + V) = k})
    ⟨PaperLib.Function.partitionRank T, 0, TensorRank.isDiagSupported_zero, by simp⟩
  rw [bilinEssentialRank_def, TensorRank.essentialPartitionRank_def]
  set k : ℕ :=
    sInf {k | ∃ V, TensorRank.IsDiagSupported V ∧ PaperLib.Function.partitionRank (T + V) = k}
  have htr : TensorRank.HasTensorRankLe k (T + V) := by
    rw [← hVrank, TensorRank.partitionRank_two_eq_tensorRank]
    exact TensorRank.hasTensorRankLe_tensorRank (by decide) (T + V)
  obtain ⟨f, hf1, hsumf⟩ := TensorRank.hasTensorRankLe_iff.mp htr
  have hprod : ∀ j : Fin k, ∃ α β : Fin n → F, ∀ u v : Fin n, f j ![u, v] = α u * β v := fun j ↦ by
    obtain ⟨a, ha⟩ := TensorRank.isTensorRankOne_iff.mp (hf1 j)
    exact ⟨a 0, a 1, fun u v ↦ by simpa [Fin.prod_univ_two] using ha ![u, v]⟩
  choose α β hαβ using hprod
  let c : Fin n → F := fun i ↦ V ![i, i]
  let L : Fin k → MvPolynomial (Fin n) F := fun j ↦
    ∑ u : Fin n, MvPolynomial.C (α j u) * MvPolynomial.X u
  let R : Fin k → MvPolynomial (Fin n) F := fun j ↦
    ∑ v : Fin n, MvPolynomial.C (β j v) * MvPolynomial.X v
  have hLhom : ∀ j, (L j).IsHomogeneous 1 := fun j ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun u _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (α j u)).mul
        (MvPolynomial.isHomogeneous_X F u)
  have hRhom : ∀ j, (R j).IsHomogeneous 1 := fun j ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun v _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (β j v)).mul
        (MvPolynomial.isHomogeneous_X F v)
  have hsum_hom : (∑ j : Fin k, L j * R j).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun j _ ↦ (hLhom j).mul (hRhom j)
  have heval_eq : ∀ x : Fin n → F,
      MvPolynomial.eval x (q + diagQuad c) = MvPolynomial.eval x (∑ j : Fin k, L j * R j) := by
    intro x
    have hx_exp : x = ∑ u : Fin n, x u • Pi.single u (1 : F) := by
      ext i; rw [Finset.sum_apply]; simp [Pi.single_apply, smul_eq_mul]
    have hbxx : b x x = ∑ u : Fin n, ∑ v : Fin n, x u * x v * T ![u, v] := by
      conv_lhs => rw [hx_exp]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, T, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hVsum : ∑ i : Fin n, c i * x i ^ 2 = ∑ u : Fin n, ∑ v : Fin n, x u * x v * V ![u, v] := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (by simp)]
      · simp [c]; ring
      · have hinj : Function.Injective (![u, v] : Fin 2 → Fin n) := fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd hab (Ne.symm hvu) | exact absurd hab hvu
        rw [TensorRank.isDiagSupported_iff.mp hVdiag _ hinj, mul_zero]
    rw [map_add, hqb x, eval_diagQuad, hbxx, hVsum, ← Finset.sum_add_distrib]
    have hcomb : (∑ u : Fin n, ((∑ v, x u * x v * T ![u, v]) + ∑ v, x u * x v * V ![u, v])) =
        ∑ j : Fin k, (∑ u, α j u * x u) * (∑ v, β j v * x v) := by
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
      have hTV : ∀ u v, x u * x v * (T ![u, v] + V ![u, v]) =
          ∑ j : Fin k, (α j u * x u) * (β j v * x v) := fun u v ↦ by
        have := congrFun hsumf ![u, v]
        simp only [Pi.add_apply, Finset.sum_apply, hαβ] at this
        rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hTV]
      have hswap : ∀ u : Fin n,
          (∑ v : Fin n, ∑ j : Fin k, (α j u * x u) * (β j v * x v)) =
            ∑ j : Fin k, ∑ v : Fin n, (α j u * x u) * (β j v * x v) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hcomb, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [L, R, mul_comm]
  have hpoly_eq : q + diagQuad c = ∑ j : Fin k, L j * R j :=
    eq_of_isHomogeneous_two_of_eval_eq (hq.add (diagQuad_isHomogeneous c)) hsum_hom heval_eq
  have hdeg_le : polyRankDeg 2 (q + diagQuad c) ≤ k := by
    rw [polyRankDeg_le_iff (hpoly_eq ▸ hsum_hom.totalDegree_le),
      hasPolyRankDegLe_iff_of_two_le (by decide)]
    exact ⟨L, R, fun j ↦ (hLhom j).totalDegree_le.trans_lt (by decide),
      fun j ↦ (hRhom j).totalDegree_le.trans_lt (by decide),
      fun j ↦ by have h1 := (hLhom j).totalDegree_le; have h2 := (hRhom j).totalDegree_le; omega,
      hpoly_eq⟩
  rw [quadEssentialRank_def]
  exact (Nat.sInf_le (s := {k | ∃ c, polyRankDeg 2 (q + diagQuad c) = k}) ⟨c, rfl⟩).trans hdeg_le

end EssentialRank

end Papers.arxiv_2209_04932
