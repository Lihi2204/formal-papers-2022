module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PoissonMoment
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.Reflection
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.RudinStout
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.Boundary
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.AbsMax

/-!
# Slice Polynomial Decomposition and Slice Matrices for Polydegree $(n, 1)$ RIFs

This module develops the last-coordinate slice decomposition, the finite-singularity polydegree
$(n, 1)$ polynomial predicate, the $2 \times 2$ slice matrix and slice determinant
characterizations of constant slices and boundary singularities, and the Möbius--Poisson
coordinate-derivative identities for rational inner functions on `unitPolydisc (m + 1)`.
All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Slice polynomial decomposition**: `slicePoly₁`, `slicePoly₂`, `sliceRefl₁`, `sliceRefl₂`,
  `sliceRefl₁_def`, `sliceRefl₂_def`, `eval_slicePoly₁`, `eval_slicePoly₂`,
  `degreeOf_slicePoly₁_le`, `degreeOf_slicePoly₂_le`, `degreeOf_sliceRefl₁_le`,
  `degreeOf_sliceRefl₂_le`, `eq_slicePoly₁_add_X_mul_slicePoly₂`,
  `eval_snoc_eq_of_degreeOf_last_le_one`, `reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁`,
  `eval_snoc_reflection_eq`.
* **Finite-singularity polydegree $(n, 1)$ predicate**: `IsFiniteSingularityPoly`,
  `IsFiniteSingularityPoly.ne_zero`, `IsFiniteSingularityPoly.singularitySet_eq`,
  `IsFiniteSingularityPoly.pos_dim`, `norm_eval_slicePoly₂_le_of_mem_closedBall`,
  `eval_slicePoly₁_ne_zero_of_mem_unitPolydisc`, `eval_slicePoly₁_ne_zero_of_mem_polytorus`,
  `eval_sliceRefl₁_ne_zero_of_mem_polytorus`, `norm_eval_sliceRefl₂_le_of_mem_polytorus`,
  `norm_ratInner_lt_one_of_mem_unitPolydisc`, `isFiniteSingularityPoly_bidiscExampleDenom`.
* **Slice matrix, determinant, and singularity detection**: `sliceMatrixPoly`, `sliceMatrix`,
  `sliceDetPoly`, `sliceDet`, `sliceDet_eq_polytorus`, `norm_sliceDet_eq_polytorus`,
  `norm_sliceDet_eq_polytorus_of_isStable`, `sliceDetPoly_ne_zero`,
  `sliceFun_const_iff_sliceDet_eq_zero`, `sliceDet_eq_zero_iff_exists_singularity`,
  `sliceDet_eq_zero_iff_existsUnique_singularity`.
* **Möbius slice factorization and $z_d$-derivative identity**: `sliceMobiusU`,
  `norm_sliceMobiusU`, `sliceZeroPole`, `one_sub_norm_sq_sliceZeroPole`,
  `norm_sliceZeroPole_lt_one`, `ratInner_snoc_eq_moebius`, `partialDeriv_last_ratInner_eq`,
  `norm_partialDeriv_last_ratInner_eq_poissonKernel`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Equations `\eqref{pdecomp}` and `\eqref{tpdecomp}`: `slicePoly₁`, `slicePoly₂`, `sliceRefl₁`,
  `sliceRefl₂`, `eq_slicePoly₁_add_X_mul_slicePoly₂`,
  `reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁`.
* Section 2 finite-singularity polydegree $(n, 1)$ assumptions and nonvanishing of $\tilde{p}_1$:
  `IsFiniteSingularityPoly`, `eval_slicePoly₁_ne_zero_of_mem_polytorus`,
  `eval_sliceRefl₁_ne_zero_of_mem_polytorus`, `norm_ratInner_lt_one_of_mem_unitPolydisc`.
* Definition `\label{matrixdef}` and Section 2 Lemma (`main.tex:189-193`, first two assertions and
  determinant identity): `sliceMatrixPoly`, `sliceMatrix`, `sliceDetPoly`, `sliceDet`,
  `sliceDet_eq_polytorus`, `sliceFun_const_iff_sliceDet_eq_zero`,
  `sliceDet_eq_zero_iff_exists_singularity`.
* Slice zero-pole parameter and Möbius--Poisson derivative identity (`main.tex:163-172`):
  `sliceMobiusU`, `sliceZeroPole`, `one_sub_norm_sq_sliceZeroPole`, `ratInner_snoc_eq_moebius`,
  `partialDeriv_last_ratInner_eq`, `norm_partialDeriv_last_ratInner_eq_poissonKernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter Metric Set
open scoped Topology

/-! ### Slice polynomial decomposition -/

section SliceDecomp

/-- The degree-$0$ coefficient polynomial $p_1(\hat{z})$ in the last-variable decomposition
$p(\hat{z}, z_d) = p_1(\hat{z}) + z_d p_2(\hat{z})$. -/
noncomputable def slicePoly₁ {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (finSuccEquiv' ℂ (Fin.last m) p).coeff 0

theorem slicePoly₁_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    slicePoly₁ p = (finSuccEquiv' ℂ (Fin.last m) p).coeff 0 := rfl

/-- The degree-$1$ coefficient polynomial $p_2(\hat{z})$ in the last-variable decomposition
$p(\hat{z}, z_d) = p_1(\hat{z}) + z_d p_2(\hat{z})$. -/
noncomputable def slicePoly₂ {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (finSuccEquiv' ℂ (Fin.last m) p).coeff 1

theorem slicePoly₂_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    slicePoly₂ p = (finSuccEquiv' ℂ (Fin.last m) p).coeff 1 := rfl

/-- The ambient-multidegree reflection $\tilde{p}_1(\hat{z})$ of `slicePoly₁ p` with respect to
`(fun i ↦ p.degreeOf i.castSucc)`. -/
noncomputable def sliceRefl₁ {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (slicePoly₁ p).reflectWith (fun i ↦ p.degreeOf i.castSucc)

theorem sliceRefl₁_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    sliceRefl₁ p = (slicePoly₁ p).reflectWith (fun i ↦ p.degreeOf i.castSucc) := rfl

/-- The ambient-multidegree reflection $\tilde{p}_2(\hat{z})$ of `slicePoly₂ p` with respect to
`(fun i ↦ p.degreeOf i.castSucc)`. -/
noncomputable def sliceRefl₂ {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (slicePoly₂ p).reflectWith (fun i ↦ p.degreeOf i.castSucc)

theorem sliceRefl₂_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    sliceRefl₂ p = (slicePoly₂ p).reflectWith (fun i ↦ p.degreeOf i.castSucc) := rfl

@[simp]
theorem slicePoly₁_zero {m : ℕ} : slicePoly₁ (0 : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
  simp [slicePoly₁_def]

@[simp]
theorem slicePoly₂_zero {m : ℕ} : slicePoly₂ (0 : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
  simp [slicePoly₂_def]

@[simp]
theorem sliceRefl₁_zero {m : ℕ} : sliceRefl₁ (0 : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
  simp [sliceRefl₁_def]

@[simp]
theorem sliceRefl₂_zero {m : ℕ} : sliceRefl₂ (0 : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
  simp [sliceRefl₂_def]

private lemma slicePoly₁_pderiv_last {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    slicePoly₁ (pderiv (Fin.last m) p) = slicePoly₂ p := by
  rw [slicePoly₁_def, slicePoly₂_def, finSuccEquiv'_pderiv, Polynomial.coeff_derivative]
  simp

/-- Evaluation of `slicePoly₁ p` at `ξ` equals evaluation of `p` at `Fin.snoc ξ 0`. -/
@[simp]
theorem eval_slicePoly₁ {m : ℕ} (ξ : Fin m → ℂ) (p : MvPolynomial (Fin (m + 1)) ℂ) :
    eval ξ (slicePoly₁ p) = eval (Fin.snoc ξ 0) p := by
  have hev := polynomial_eval_map_finSuccEquiv' (RingHom.id ℂ) (Fin.last m) ξ 0 p
  rw [Fin.insertNth_last', ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
    coe_eval₂Hom] at hev
  exact hev

/-- Evaluation of `slicePoly₂ p` at `ξ` equals evaluation of `pderiv (Fin.last m) p` at
`Fin.snoc ξ 0`. -/
@[simp]
theorem eval_slicePoly₂ {m : ℕ} (ξ : Fin m → ℂ) (p : MvPolynomial (Fin (m + 1)) ℂ) :
    eval ξ (slicePoly₂ p) = eval (Fin.snoc ξ 0) (pderiv (Fin.last m) p) := by
  rw [← slicePoly₁_pderiv_last, eval_slicePoly₁]

private lemma finSuccEquiv'_last_monomial {m : ℕ} (s : Fin (m + 1) →₀ ℕ) (r : ℂ) :
    finSuccEquiv' ℂ (Fin.last m) (monomial s r) =
      Polynomial.C (C r * ∏ j : Fin m, X j ^ s j.castSucc) *
        Polynomial.X ^ s (Fin.last m) := by
  rw [monomial_eq, map_mul, finSuccEquiv'_C,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_castSucc, map_mul, map_prod,
    map_pow, finSuccEquiv'_X_self]
  have hprod : (∏ j : Fin m, finSuccEquiv' ℂ (Fin.last m) (X j.castSucc ^ s j.castSucc)) =
      Polynomial.C (∏ j : Fin m, X j ^ s j.castSucc) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, ← Fin.succAbove_last, finSuccEquiv'_X_succAbove, ← map_pow]
  rw [hprod, ← mul_assoc, ← Polynomial.C_mul]

private lemma degreeOf_coeff_finSuccEquiv'_last_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (i : Fin m) (k : ℕ) :
    ((finSuccEquiv' ℂ (Fin.last m) p).coeff k).degreeOf i ≤ p.degreeOf i.castSucc := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  change (Polynomial.lcoeff (MvPolynomial (Fin m) ℂ) k
    (∑ s ∈ p.support, finSuccEquiv' ℂ (Fin.last m) (monomial s (p.coeff s)))).degreeOf i ≤
    p.degreeOf i.castSucc
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [finSuccEquiv'_last_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · refine (degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le i _ _).trans ?_
    rw [Finset.sum_eq_single i]
    · exact (degreeOf_pow_le i _ _).trans (by simp [monomial_le_degreeOf i.castSucc hs])
    · intro j _ hij
      exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le i _ _).trans (by simp [degreeOf_X, hij.symm]))
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp

/-- The degree of `slicePoly₁ p` in variable `i` is at most `p.degreeOf i.castSucc`. -/
theorem degreeOf_slicePoly₁_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (i : Fin m) :
    (slicePoly₁ p).degreeOf i ≤ p.degreeOf i.castSucc :=
  degreeOf_coeff_finSuccEquiv'_last_le p i 0

/-- The degree of `slicePoly₂ p` in variable `i` is at most `p.degreeOf i.castSucc`. -/
theorem degreeOf_slicePoly₂_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (i : Fin m) :
    (slicePoly₂ p).degreeOf i ≤ p.degreeOf i.castSucc :=
  degreeOf_coeff_finSuccEquiv'_last_le p i 1

/-- The degree of `sliceRefl₁ p` in variable `i` is at most `p.degreeOf i.castSucc`. -/
theorem degreeOf_sliceRefl₁_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (i : Fin m) :
    (sliceRefl₁ p).degreeOf i ≤ p.degreeOf i.castSucc := by
  rw [sliceRefl₁_def]
  exact degreeOf_reflectWith_le _ _ i

/-- The degree of `sliceRefl₂ p` in variable `i` is at most `p.degreeOf i.castSucc`. -/
theorem degreeOf_sliceRefl₂_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (i : Fin m) :
    (sliceRefl₂ p).degreeOf i ≤ p.degreeOf i.castSucc := by
  rw [sliceRefl₂_def]
  exact degreeOf_reflectWith_le _ _ i

private lemma natDegree_finSuccEquiv'_last_le {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {d : ℕ} (hp : p.degreeOf (Fin.last m) ≤ d) :
    (finSuccEquiv' ℂ (Fin.last m) p).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  change Polynomial.lcoeff (MvPolynomial (Fin m) ℂ) k
    (∑ s ∈ p.support, finSuccEquiv' ℂ (Fin.last m) (monomial s (p.coeff s))) = 0
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [finSuccEquiv'_last_monomial, Polynomial.coeff_C_mul_X_pow]
  have hs_le : s (Fin.last m) ≤ d := (monomial_le_degreeOf (Fin.last m) hs).trans hp
  simp [show k ≠ s (Fin.last m) by omega]

/-- When `p.degreeOf (Fin.last m) ≤ 1`, `p` decomposes as
`rename Fin.castSucc (slicePoly₁ p) + X (Fin.last m) * rename Fin.castSucc (slicePoly₂ p)`. -/
theorem eq_slicePoly₁_add_X_mul_slicePoly₂ {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) ≤ 1) :
    p = rename Fin.castSucc (slicePoly₁ p) +
      X (Fin.last m) * rename Fin.castSucc (slicePoly₂ p) := by
  let q : Polynomial (MvPolynomial (Fin m) ℂ) := finSuccEquiv' ℂ (Fin.last m) p
  have hq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (natDegree_finSuccEquiv'_last_le hp)
  have hsymm := congrArg (finSuccEquiv' ℂ (Fin.last m)).symm hq
  rw [AlgEquiv.symm_apply_apply] at hsymm
  simp only [map_add, map_mul, finSuccEquiv'_symm_C, finSuccEquiv'_symm_X,
    Fin.succAbove_last] at hsymm
  conv_lhs => rw [hsymm]
  rw [slicePoly₁_def, slicePoly₂_def]
  change rename Fin.castSucc (q.coeff 1) * X (Fin.last m) + rename Fin.castSucc (q.coeff 0) =
    rename Fin.castSucc (q.coeff 0) + X (Fin.last m) * rename Fin.castSucc (q.coeff 1)
  ring

/-- When `p.degreeOf (Fin.last m) ≤ 1`, evaluating `p` at `Fin.snoc ξ w` gives
`eval ξ (slicePoly₁ p) + w * eval ξ (slicePoly₂ p)`. -/
theorem eval_snoc_eq_of_degreeOf_last_le_one {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) ≤ 1) (ξ : Fin m → ℂ) (w : ℂ) :
    eval (Fin.snoc ξ w) p = eval ξ (slicePoly₁ p) + w * eval ξ (slicePoly₂ p) := by
  conv_lhs => rw [eq_slicePoly₁_add_X_mul_slicePoly₂ hp]
  have hcomp : Fin.snoc ξ w ∘ Fin.castSucc = ξ := by
    ext i; simp
  simp [eval_rename, hcomp]

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-- Evaluation of `sliceRefl₁ p` on `Complex.polytorus (Fin m)` equals
`(∏ i, ζ' i ^ p.degreeOf i.castSucc) * star (eval ζ' (slicePoly₁ p))`. -/
theorem eval_sliceRefl₁_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    eval ζ' (sliceRefl₁ p) =
      (∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) * star (eval ζ' (slicePoly₁ p)) := by
  rw [sliceRefl₁_def]
  exact eval_reflectWith_polytorus (degreeOf_slicePoly₁_le p) hζ

/-- Evaluation of `sliceRefl₂ p` on `Complex.polytorus (Fin m)` equals
`(∏ i, ζ' i ^ p.degreeOf i.castSucc) * star (eval ζ' (slicePoly₂ p))`. -/
theorem eval_sliceRefl₂_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    eval ζ' (sliceRefl₂ p) =
      (∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) * star (eval ζ' (slicePoly₂ p)) := by
  rw [sliceRefl₂_def]
  exact eval_reflectWith_polytorus (degreeOf_slicePoly₂_le p) hζ

/-- On `Complex.polytorus (Fin m)`, `eval ζ' (sliceRefl₁ p)` and `eval ζ' (slicePoly₁ p)` have
equal modulus. -/
theorem norm_eval_sliceRefl₁_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    ‖eval ζ' (sliceRefl₁ p)‖ = ‖eval ζ' (slicePoly₁ p)‖ := by
  rw [sliceRefl₁_def]
  exact norm_eval_reflectWith_polytorus (degreeOf_slicePoly₁_le p) hζ

/-- On `Complex.polytorus (Fin m)`, `eval ζ' (sliceRefl₂ p)` and `eval ζ' (slicePoly₂ p)` have
equal modulus. -/
theorem norm_eval_sliceRefl₂_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    ‖eval ζ' (sliceRefl₂ p)‖ = ‖eval ζ' (slicePoly₂ p)‖ := by
  rw [sliceRefl₂_def]
  exact norm_eval_reflectWith_polytorus (degreeOf_slicePoly₂_le p) hζ

/-- When `p.degreeOf (Fin.last m) = 1`, `p.reflection` decomposes as
`rename Fin.castSucc (sliceRefl₂ p) + X (Fin.last m) * rename Fin.castSucc (sliceRefl₁ p)`. -/
theorem reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : p.degreeOf (Fin.last m) = 1) :
    p.reflection =
      rename Fin.castSucc (sliceRefl₂ p) + X (Fin.last m) * rename Fin.castSucc (sliceRefl₁ p) := by
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  let ξ : Fin m → ℂ := Fin.init ζ
  let w : ℂ := ζ (Fin.last m)
  have hζ_eq : ζ = Fin.snoc ξ w := (Fin.snoc_init_self ζ).symm
  have hξ_torus : ξ ∈ Complex.polytorus (Fin m) :=
    Complex.mem_polytorus_iff.mpr fun i ↦ Complex.mem_polytorus_iff.mp hζ i.castSucc
  have hw_conj : w * star w = 1 :=
    star_mul_eq_one_of_norm_eq_one (Complex.mem_polytorus_iff.mp hζ (Fin.last m))
  rw [eval_reflection_polytorus p hζ, Fin.prod_univ_castSucc, hp, pow_one]
  have hξ_prod : (∏ i : Fin m, ζ i.castSucc ^ p.degreeOf i.castSucc) =
      ∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc :=
    Finset.prod_congr rfl fun i _ ↦ rfl
  have hev_p : eval ζ p = eval ξ (slicePoly₁ p) + w * eval ξ (slicePoly₂ p) := by
    rw [hζ_eq]; exact eval_snoc_eq_of_degreeOf_last_le_one hp.le ξ w
  rw [hξ_prod, hev_p, star_add, star_mul']
  have hr1 := eval_sliceRefl₁_polytorus p hξ_torus
  have hr2 := eval_sliceRefl₂_polytorus p hξ_torus
  have hcomp : ζ ∘ Fin.castSucc = ξ := by ext i; rfl
  simp only [map_add, map_mul, eval_rename, hcomp, eval_X]
  rw [hr1, hr2]
  change ((∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * w) *
      (star (eval ξ (slicePoly₁ p)) + star w * star (eval ξ (slicePoly₂ p))) =
    (∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * star (eval ξ (slicePoly₂ p)) +
      w * ((∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * star (eval ξ (slicePoly₁ p)))
  calc ((∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * w) *
        (star (eval ξ (slicePoly₁ p)) + star w * star (eval ξ (slicePoly₂ p)))
      = (w * star w) * ((∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) *
          star (eval ξ (slicePoly₂ p))) +
          w * ((∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * star (eval ξ (slicePoly₁ p))) := by
        ring
    _ = (∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * star (eval ξ (slicePoly₂ p)) +
          w * ((∏ i : Fin m, ξ i ^ p.degreeOf i.castSucc) * star (eval ξ (slicePoly₁ p))) := by
        rw [hw_conj, one_mul]

/-- When `p.degreeOf (Fin.last m) = 1`, evaluating `p.reflection` at `Fin.snoc ξ w` gives
`eval ξ (sliceRefl₂ p) + w * eval ξ (sliceRefl₁ p)`. -/
theorem eval_snoc_reflection_eq {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) = 1) (ξ : Fin m → ℂ) (w : ℂ) :
    eval (Fin.snoc ξ w) p.reflection = eval ξ (sliceRefl₂ p) + w * eval ξ (sliceRefl₁ p) := by
  conv_lhs => rw [reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ hp]
  have hcomp : Fin.snoc ξ w ∘ Fin.castSucc = ξ := by ext i; simp
  simp [eval_rename, hcomp]

end SliceDecomp

/-! ### Finite-singularity polydegree `(n, 1)` predicate -/

section FiniteSingularity

private noncomputable def unitCircleSeq (n : ℕ) : ℂ :=
  Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)

private lemma norm_unitCircleSeq (n : ℕ) : ‖unitCircleSeq n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma unitCircleSeq_injective : Function.Injective unitCircleSeq := by
  intro a b hab
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
  let x : ℝ := 1 / ((a : ℝ) + 1)
  let y : ℝ := 1 / ((b : ℝ) + 1)
  have hI : ((x - y : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hk' : (x : ℂ) * Complex.I = (y : ℂ) * Complex.I +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    push_cast
    linear_combination hk'
  have him : x - y = (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
  have hk0 : k = 0 := by
    have hlt1 : |x - y| < 1 := by
      have hx0 : 0 < x := by positivity
      have hx1 : x ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hy0 : 0 < y := by positivity
      have hy1 : y ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [abs_lt]; constructor <;> linarith
    have h2pi : (2 : ℝ) * Real.pi > 1 := by linarith [Real.two_le_pi]
    by_contra hkn
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
    have hbig : (1 : ℝ) < |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    rw [him] at hlt1
    linarith
  rw [hk0] at him
  simp only [Int.cast_zero, zero_mul] at him
  have ha0 : (a : ℝ) + 1 ≠ 0 := by positivity
  have hb0 : (b : ℝ) + 1 ≠ 0 := by positivity
  have h1 : x = y := sub_eq_zero.mp him
  dsimp [x, y] at h1
  field_simp [ha0, hb0] at h1
  exact Nat.cast_injective (by linarith : (a : ℝ) = b)

/-- A polynomial `p : MvPolynomial (Fin (m + 1)) ℂ` is a *finite-singularity polydegree `(n, 1)`*
denominator if it is irreducible, stable on `unitPolydisc (m + 1)`, atoral, has degree `1` in
`Fin.last m`, and `ratInner p 1 0` has a nonempty finite boundary singularity set on
`polytorus (Fin (m + 1))`. -/
def IsFiniteSingularityPoly {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) : Prop :=
  Irreducible p ∧ p.IsStableOnPolydisc ∧ p.IsAtoral ∧ p.degreeOf (Fin.last m) = 1 ∧
    (Complex.polydiscSingularitySet (Complex.ratInner p 1 0)).Nonempty ∧
    (Complex.polydiscSingularitySet (Complex.ratInner p 1 0)).Finite

theorem isFiniteSingularityPoly_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    IsFiniteSingularityPoly p =
      (Irreducible p ∧ p.IsStableOnPolydisc ∧ p.IsAtoral ∧ p.degreeOf (Fin.last m) = 1 ∧
        (Complex.polydiscSingularitySet (Complex.ratInner p 1 0)).Nonempty ∧
        (Complex.polydiscSingularitySet (Complex.ratInner p 1 0)).Finite) := rfl

@[simp, grind =]
theorem isFiniteSingularityPoly_iff {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ} :
    IsFiniteSingularityPoly p ↔
      (Irreducible p ∧ p.IsStableOnPolydisc ∧ p.IsAtoral ∧ p.degreeOf (Fin.last m) = 1 ∧
        (Complex.polydiscSingularitySet (Complex.ratInner p 1 0)).Nonempty ∧
        (Complex.polydiscSingularitySet (Complex.ratInner p 1 0)).Finite) := Iff.rfl

/-- Every finite-singularity polydegree `(n, 1)` polynomial is nonzero. -/
theorem IsFiniteSingularityPoly.ne_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) : p ≠ 0 :=
  hp.2.1.ne_zero

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and unimodular `c`, the boundary
singularity set of `ratInner p c 0` equals the zero locus of `p` on `polytorus (Fin (m + 1))`. -/
theorem IsFiniteSingularityPoly.singularitySet_eq {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) :
    Complex.polydiscSingularitySet (Complex.ratInner p c 0) =
      {ζ ∈ Complex.polytorus (Fin (m + 1)) | eval ζ p = 0} :=
  Complex.polydiscSingularitySet_ratInner_eq hp.2.1 hp.2.2.1 hc 0 fun _ _ ↦ rfl

/-- Any finite-singularity polydegree `(n, 1)` polynomial in `m + 1` variables requires `0 < m`
(ambient dimension at least `2`). -/
theorem IsFiniteSingularityPoly.pos_dim {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) : 0 < m := by
  by_contra hm0
  have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
  subst hm
  obtain ⟨ζ, hζ⟩ := hp.2.2.2.2.1
  have hζ_mem : ζ ∈ Complex.polytorus (Fin 1) ∧ eval ζ p = 0 := by
    have hset := hp.singularitySet_eq (c := 1) norm_one
    rw [hset] at hζ
    exact hζ
  have hζ0_conj : ζ 0 * star (ζ 0) = 1 :=
    star_mul_eq_one_of_norm_eq_one (Complex.mem_polytorus_iff.mp hζ_mem.1 0)
  let a : ℂ := (slicePoly₁ p).coeff 0
  let b : ℂ := (slicePoly₂ p).coeff 0
  have h1 : slicePoly₁ p = C a := eq_C_of_isEmpty (slicePoly₁ p)
  have h2 : slicePoly₂ p = C b := eq_C_of_isEmpty (slicePoly₂ p)
  have hp_eq : p = C a + X 0 * C b := by
    have hd := eq_slicePoly₁_add_X_mul_slicePoly₂ hp.2.2.2.1.le
    rw [h1, h2, rename_C, rename_C] at hd
    simpa [Fin.last] using hd
  have hdeg0 : p.degreeOf 0 = 1 := hp.2.2.2.1
  have hb : b ≠ 0 := by
    intro hb0
    rw [hp_eq, hb0, map_zero, mul_zero, add_zero, degreeOf_C] at hdeg0
    exact one_ne_zero hdeg0.symm
  have ha_eq : a = -(ζ 0 * b) := by
    have h := hζ_mem.2
    rw [hp_eq] at h
    simp only [map_add, map_mul, eval_C, eval_X] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdvd : p ∣ p.reflection := by
    refine ⟨C (-star (ζ 0) * (star b / b)), ?_⟩
    refine eq_of_eval_eq_on_polytorus fun u hu ↦ ?_
    have hu_conj : u 0 * star (u 0) = 1 :=
      star_mul_eq_one_of_norm_eq_one (Complex.mem_polytorus_iff.mp hu 0)
    rw [eval_reflection_polytorus p hu, Fin.prod_univ_one, hdeg0, pow_one, map_mul, eval_C,
      hp_eq, ha_eq]
    simp only [Fin.isValue, map_add, map_mul, map_neg, eval_C, eval_X, star_add, star_neg,
      star_mul']
    calc u 0 * (-(star (ζ 0) * star b) + star (u 0) * star b)
        = (u 0 * star (u 0)) * star b - star (ζ 0) * star b * u 0 := by ring
      _ = star b - star (ζ 0) * star b * u 0 := by rw [hu_conj, one_mul]
      _ = (star b / b) * (b - star (ζ 0) * b * u 0) := by field_simp [hb]
      _ = (star b / b) * ((ζ 0 * star (ζ 0)) * b - star (ζ 0) * b * u 0) := by
          rw [hζ0_conj, one_mul]
      _ = (-(ζ 0 * b) + u 0 * b) * (-star (ζ 0) * (star b / b)) := by ring
  exact hp.1.not_isUnit (hp.2.2.1 dvd_rfl hdvd)

/-- If `p` is polydisc-stable, then `slicePoly₁ p` is zero-free on `unitPolydisc m`. -/
theorem eval_slicePoly₁_ne_zero_of_mem_unitPolydisc {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.IsStableOnPolydisc) {ξ : Fin m → ℂ} (hξ : ξ ∈ unitPolydisc m) :
    eval ξ (slicePoly₁ p) ≠ 0 := by
  rw [eval_slicePoly₁]
  refine hp _ (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simpa using mem_unitPolydisc_iff.mp hξ j

private lemma norm_eval_slicePoly₂_le_of_mem_unitPolydisc {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : p.IsStableOnPolydisc)
    (hdeg : p.degreeOf (Fin.last m) ≤ 1) {ξ : Fin m → ℂ} (hξ : ξ ∈ unitPolydisc m) :
    ‖eval ξ (slicePoly₂ p)‖ ≤ ‖eval ξ (slicePoly₁ p)‖ := by
  by_contra hlt
  push Not at hlt
  have h2_ne : eval ξ (slicePoly₂ p) ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_nonneg _).trans_lt hlt).ne'
  let w : ℂ := -(eval ξ (slicePoly₁ p) / eval ξ (slicePoly₂ p))
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_neg, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr h2_ne)).mpr hlt
  have hsnoc_mem : Fin.snoc ξ w ∈ unitPolydisc (m + 1) :=
    mem_unitPolydisc_iff.mpr fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hw_lt
      | cast j => simpa using mem_unitPolydisc_iff.mp hξ j
  have hzero : eval (Fin.snoc ξ w) p = 0 := by
    rw [eval_snoc_eq_of_degreeOf_last_le_one hdeg]
    dsimp [w]
    field_simp [h2_ne]
    ring
  exact hp (Fin.snoc ξ w) hsnoc_mem hzero

/-- If `p` is polydisc-stable and `p.degreeOf (Fin.last m) ≤ 1`, then
`‖eval ξ (slicePoly₂ p)‖ ≤ ‖eval ξ (slicePoly₁ p)‖` on the closed unit polydisc
`closedBall (0 : Fin m → ℂ) 1`. -/
theorem norm_eval_slicePoly₂_le_of_mem_closedBall {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.IsStableOnPolydisc) (hdeg : p.degreeOf (Fin.last m) ≤ 1)
    {ξ : Fin m → ℂ} (hξ : ξ ∈ closedBall (0 : Fin m → ℂ) 1) :
    ‖eval ξ (slicePoly₂ p)‖ ≤ ‖eval ξ (slicePoly₁ p)‖ := by
  have hξ_coord : ∀ i : Fin m, ‖ξ i‖ ≤ 1 := fun i ↦
    (norm_le_pi_norm ξ i).trans (mem_closedBall_zero_iff.mp hξ)
  have hle_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖eval ((r : ℂ) • ξ) (slicePoly₂ p)‖ ≤ ‖eval ((r : ℂ) • ξ) (slicePoly₁ p)‖ := by
    intro r ⟨hr0, hr1⟩
    refine norm_eval_slicePoly₂_le_of_mem_unitPolydisc hp hdeg (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [hξ_coord i]
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1,
      ‖eval ((r : ℂ) • ξ) (slicePoly₂ p)‖ ≤ ‖eval ((r : ℂ) • ξ) (slicePoly₁ p)‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using hle_r r hr
  have htend : ∀ q : MvPolynomial (Fin m) ℂ,
      Tendsto (fun r : ℝ ↦ ‖eval ((r : ℂ) • ξ) q‖) (𝓝[<] 1) (𝓝 ‖eval ξ q‖) := fun q ↦ by
    have hcont : Continuous fun r : ℝ ↦ ‖eval ((r : ℂ) • ξ) q‖ :=
      ((continuous_eval q).comp ((Complex.continuous_ofReal.smul continuous_const :
        Continuous fun r : ℝ ↦ (r : ℂ) • ξ))).norm
    have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using h1
  exact le_of_tendsto_of_tendsto (htend (slicePoly₂ p)) (htend (slicePoly₁ p)) hev

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p`, `slicePoly₁ p` has no zeros on
`Complex.polytorus (Fin m)`. -/
theorem eval_slicePoly₁_ne_zero_of_mem_polytorus {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    eval ζ' (slicePoly₁ p) ≠ 0 := by
  intro h0
  have hζ_cl : ζ' ∈ closedBall (0 : Fin m → ℂ) 1 :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i ↦ (Complex.mem_polytorus_iff.mp hζ i).le)
  have h2_le := norm_eval_slicePoly₂_le_of_mem_closedBall hp.2.1 hp.2.2.2.1.le hζ_cl
  rw [h0, norm_zero] at h2_le
  have h2_0 : eval ζ' (slicePoly₂ p) = 0 := norm_eq_zero.mp (le_antisymm h2_le (norm_nonneg _))
  let f : ℕ → Fin (m + 1) → ℂ := fun n ↦ Fin.snoc ζ' (unitCircleSeq n)
  have hf_inj : Function.Injective f := fun a b hab ↦
    unitCircleSeq_injective (by simpa [f] using congrFun hab (Fin.last m))
  have hf_mem : ∀ n : ℕ, f n ∈ Complex.polydiscSingularitySet (Complex.ratInner p 1 0) := by
    intro n
    rw [hp.singularitySet_eq norm_one]
    refine ⟨Complex.mem_polytorus_iff.mpr fun i ↦ ?_, ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa [f] using norm_unitCircleSeq n
      | cast j => simpa [f] using Complex.mem_polytorus_iff.mp hζ j
    · dsimp [f]
      rw [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le, h0, h2_0, mul_zero, add_zero]
  exact (Set.infinite_of_injective_forall_mem hf_inj hf_mem) hp.2.2.2.2.2

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p`, `sliceRefl₁ p` has no zeros on
`Complex.polytorus (Fin m)`. -/
theorem eval_sliceRefl₁_ne_zero_of_mem_polytorus {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    eval ζ' (sliceRefl₁ p) ≠ 0 := by
  intro h0
  have hn := norm_eval_sliceRefl₁_polytorus p hζ
  rw [h0, norm_zero] at hn
  exact eval_slicePoly₁_ne_zero_of_mem_polytorus hp hζ (norm_eq_zero.mp hn.symm)

/-- For a polydisc-stable polynomial `p` with `p.degreeOf (Fin.last m) ≤ 1`,
`‖eval ζ' (sliceRefl₂ p)‖ ≤ ‖eval ζ' (sliceRefl₁ p)‖` on `Complex.polytorus (Fin m)`. -/
theorem norm_eval_sliceRefl₂_le_of_mem_polytorus {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.IsStableOnPolydisc) (hdeg : p.degreeOf (Fin.last m) ≤ 1)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ Complex.polytorus (Fin m)) :
    ‖eval ζ' (sliceRefl₂ p)‖ ≤ ‖eval ζ' (sliceRefl₁ p)‖ := by
  rw [norm_eval_sliceRefl₂_polytorus p hζ, norm_eval_sliceRefl₁_polytorus p hζ]
  have hζ_cl : ζ' ∈ closedBall (0 : Fin m → ℂ) 1 :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i ↦ (Complex.mem_polytorus_iff.mp hζ i).le)
  exact norm_eval_slicePoly₂_le_of_mem_closedBall hp hdeg hζ_cl

end FiniteSingularity

section FiniteSingularityPolydisc

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and `‖c‖ = 1`, the rational inner
function `ratInner p c 0` takes values strictly inside the open unit disc on
`unitPolydisc (m + 1)`. -/
theorem norm_ratInner_lt_one_of_mem_unitPolydisc {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {z : Fin (m + 1) → ℂ}
    (hz : z ∈ unitPolydisc (m + 1)) :
    ‖ratInner p c 0 z‖ < 1 := by
  have hinner : IsPolydiscInner (ratInner p c 0) :=
    isPolydiscInner_reflection_div hp.2.1 hc 0 fun w _ ↦ by simp [ratInner_apply]
  refine lt_of_le_of_ne (hinner.2.1 z hz) ?_
  intro hmax_val
  have hconv : Convex ℝ (unitPolydisc (m + 1)) := by
    have heq : unitPolydisc (m + 1) = univ.pi fun _ : Fin (m + 1) ↦ ball (0 : ℂ) 1 := by
      ext w; simp [mem_unitPolydisc_iff]
    rw [heq]
    exact convex_pi fun _ _ ↦ convex_ball 0 1
  have hmax : IsMaxOn (norm ∘ ratInner p c 0) (unitPolydisc (m + 1)) z := fun w hw ↦ by
    dsimp only [Function.comp_apply]
    rw [hmax_val]
    exact hinner.2.1 w hw
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconv.isPreconnected
    (isOpen_unitPolydisc (m + 1)) hinner.1 hz hmax
  let a : ℂ := ratInner p c 0 z
  have hpoly_eq : C c * p.reflection = C a * p := by
    refine eq_of_eval_eq_on_nonempty_open (isOpen_unitPolydisc (m + 1))
      ⟨0, zero_mem_unitPolydisc (m + 1)⟩ fun w hw ↦ ?_
    have hwa := hconst hw
    dsimp only [Function.const_apply] at hwa
    have hwp : eval w p ≠ 0 := hp.2.1 w hw
    have hw_rat : ratInner p c 0 w = c * eval w p.reflection / eval w p := by
      simp [ratInner_apply]
    rw [hw_rat] at hwa
    have hmul : c * eval w p.reflection = a * eval w p := by
      calc c * eval w p.reflection = (c * eval w p.reflection / eval w p) * eval w p :=
            (div_mul_cancel₀ _ hwp).symm
        _ = a * eval w p := by rw [hwa]
    simpa [map_mul, eval_C] using hmul
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hdvd : p ∣ p.reflection := by
    refine ⟨C (c⁻¹ * a), ?_⟩
    have hmul := congrArg (fun q : MvPolynomial (Fin (m + 1)) ℂ ↦ C c⁻¹ * q) hpoly_eq
    calc p.reflection = (C c⁻¹ * C c) * p.reflection := by
          rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = C c⁻¹ * (C c * p.reflection) := by ring
      _ = C c⁻¹ * (C a * p) := hmul
      _ = p * C (c⁻¹ * a) := by rw [map_mul]; ring
  exact hp.1.not_isUnit (hp.2.2.1 dvd_rfl hdvd)

/-- The canonical bidisc denominator `bidiscExampleDenom = 2 - z₀ - z₁` is a non-degenerate
witness for `IsFiniteSingularityPoly`. -/
theorem isFiniteSingularityPoly_bidiscExampleDenom :
    IsFiniteSingularityPoly bidiscExampleDenom := by
  let f : Polynomial (MvPolynomial (Fin 1) ℂ) := finSuccEquiv ℂ 1 bidiscExampleDenom
  have hirr_f : Irreducible f := by
    have hf_eq : f = Polynomial.C (-1 : MvPolynomial (Fin 1) ℂ) * Polynomial.X +
        Polynomial.C (C 2 - X 0) := by
      dsimp [f]
      rw [bidiscExampleDenom_def, map_sub, map_sub, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, finSuccEquiv_X_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
        finSuccEquiv_X_succ,
        show (algebraMap ℂ (Polynomial (MvPolynomial (Fin 1) ℂ))) 2 = Polynomial.C (C 2) from by
          simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]]
      simp only [map_sub, map_neg, map_one]
      ring
    have h1_deg : (Polynomial.C (-1 : MvPolynomial (Fin 1) ℂ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X (-1) (by norm_num)
    have h2_deg : (Polynomial.C (C 2 - X 0 : MvPolynomial (Fin 1) ℂ)).natDegree < 1 := by
      rw [Polynomial.natDegree_C]; exact zero_lt_one
    have hdeg_f : f.natDegree = 1 := by
      rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1_deg]; exact h2_deg),
        h1_deg]
    have hlead_f : f.leadingCoeff = (-1 : MvPolynomial (Fin 1) ℂ) := by
      rw [Polynomial.leadingCoeff, hdeg_f, hf_eq]
      simp
    have hne_f : f ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hdeg_f; exact one_ne_zero hdeg_f.symm
    refine ⟨fun hu ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hdeg_f] at h0
      exact one_ne_zero h0
    · have ha0 : a ≠ 0 := fun h0 ↦ hne_f (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ hne_f (by rw [hab, h0, mul_zero])
      have hdeg_sum : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg_f]
      have hlead_mul : a.leadingCoeff * b.leadingCoeff = (-1 : MvPolynomial (Fin 1) ℂ) := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hlead_f]
      rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha_deg | hb_deg
      · left
        have haC : a = Polynomial.C a.leadingCoeff := by
          rw [Polynomial.leadingCoeff, ha_deg]
          exact Polynomial.eq_C_of_natDegree_eq_zero ha_deg
        rw [haC]
        exact IsUnit.map Polynomial.C
          (isUnit_iff_exists_inv.mpr ⟨-b.leadingCoeff, by linear_combination -hlead_mul⟩)
      · right
        have hbC : b = Polynomial.C b.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hb_deg]
          exact Polynomial.eq_C_of_natDegree_eq_zero hb_deg
        rw [hbC]
        exact IsUnit.map Polynomial.C
          (isUnit_iff_exists_inv.mpr ⟨-a.leadingCoeff, by linear_combination -hlead_mul⟩)
  have hirr : Irreducible bidiscExampleDenom :=
    (MulEquiv.irreducible_iff (f := (finSuccEquiv ℂ 1).toMulEquiv)).mp hirr_f
  have hdeg1 : bidiscExampleDenom.degreeOf (Fin.last 1) = 1 := by
    have hle : bidiscExampleDenom.degreeOf 1 ≤ 1 := by
      rw [bidiscExampleDenom_def]
      refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans ?_) ?_)
      · rw [degreeOf_C, degreeOf_X_of_ne (by decide)]; simp
      · rw [degreeOf_X]; simp
    have hge : 1 ≤ bidiscExampleDenom.degreeOf 1 := by
      have hcoeff : bidiscExampleDenom.coeff (Finsupp.single 1 1) = -1 := by
        rw [bidiscExampleDenom_def, coeff_sub, coeff_sub, coeff_C, coeff_X, coeff_X]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have hs0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; exact h01 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)
        have h0s : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
        simp [h0s, hs0]
      calc (1 : ℕ) = (Finsupp.single (1 : Fin 2) 1) 1 := by simp
        _ ≤ bidiscExampleDenom.degreeOf 1 :=
          monomial_le_degreeOf 1 (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
    exact le_antisymm hle hge
  have hsing_eq : polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) =
      {(fun _ : Fin 2 ↦ (1 : ℂ))} := by
    rw [← polydiscSingularitySet_bidiscExampleFun]
    refine polydiscSingularitySet_congr fun z _ ↦ ?_
    rw [ratInner_apply, reflection_bidiscExampleDenom]
    simp [bidiscExampleFun_apply, bidiscExampleDenom_def]
  refine ⟨hirr, isStableOnPolydisc_bidiscExampleDenom, isAtoral_bidiscExampleDenom, hdeg1, ?_, ?_⟩
  · rw [hsing_eq]; exact ⟨_, rfl⟩
  · rw [hsing_eq]; exact Set.finite_singleton _

end FiniteSingularityPolydisc

/-! ### Slice matrix, slice determinant, and Section 2 Lemma -/

section SliceMatrix

/-- The $2 \times 2$ polynomial slice matrix `M_φ` associated with `p` and phase factor `c`,
with rows `(C c * sliceRefl₁ p, C c * sliceRefl₂ p)` and `(slicePoly₂ p, slicePoly₁ p)`. -/
noncomputable def sliceMatrixPoly {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => C c * sliceRefl₁ p
    | 0, 1 => C c * sliceRefl₂ p
    | 1, 0 => slicePoly₂ p
    | 1, 1 => slicePoly₁ p

theorem sliceMatrixPoly_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceMatrixPoly p c = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => C c * sliceRefl₁ p
      | 0, 1 => C c * sliceRefl₂ p
      | 1, 0 => slicePoly₂ p
      | 1, 1 => slicePoly₁ p := rfl

@[simp]
theorem sliceMatrixPoly_zero_zero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceMatrixPoly p c 0 0 = C c * sliceRefl₁ p := rfl

@[simp]
theorem sliceMatrixPoly_zero_one {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceMatrixPoly p c 0 1 = C c * sliceRefl₂ p := rfl

@[simp]
theorem sliceMatrixPoly_one_zero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceMatrixPoly p c 1 0 = slicePoly₂ p := rfl

@[simp]
theorem sliceMatrixPoly_one_one {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceMatrixPoly p c 1 1 = slicePoly₁ p := rfl

/-- The $2 \times 2$ complex slice matrix `M_φ(ζ')` obtained by evaluating `sliceMatrixPoly p c`
at `ζ' : Fin m → ℂ`. -/
noncomputable def sliceMatrix {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (ζ' : Fin m → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (sliceMatrixPoly p c).map (eval ζ')

theorem sliceMatrix_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (ζ' : Fin m → ℂ) :
    sliceMatrix p c ζ' = (sliceMatrixPoly p c).map (eval ζ') := rfl

@[simp]
theorem sliceMatrix_apply {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (ζ' : Fin m → ℂ) (i j : Fin 2) :
    sliceMatrix p c ζ' i j = eval ζ' (sliceMatrixPoly p c i j) := rfl

/-- The slice determinant polynomial `P_φ = det (sliceMatrixPoly p c)` in `m` variables. -/
noncomputable def sliceDetPoly {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (sliceMatrixPoly p c).det

theorem sliceDetPoly_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceDetPoly p c = (sliceMatrixPoly p c).det := rfl

/-- Explicit expansion of `sliceDetPoly p c`. -/
theorem sliceDetPoly_eq {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceDetPoly p c = C c * sliceRefl₁ p * slicePoly₁ p - C c * sliceRefl₂ p * slicePoly₂ p := by
  rw [sliceDetPoly_def, Matrix.det_fin_two]
  simp

/-- The complex slice determinant `P_φ(ζ') = det (sliceMatrix p c ζ')`. -/
noncomputable def sliceDet {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (ζ' : Fin m → ℂ) : ℂ :=
  (sliceMatrix p c ζ').det

theorem sliceDet_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (ζ' : Fin m → ℂ) :
    sliceDet p c ζ' = (sliceMatrix p c ζ').det := rfl

/-- Evaluating `sliceDetPoly p c` at `ζ'` gives `sliceDet p c ζ'`. -/
@[simp]
theorem eval_sliceDetPoly {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (ζ' : Fin m → ℂ) :
    eval ζ' (sliceDetPoly p c) = sliceDet p c ζ' := by
  rw [sliceDetPoly_def, sliceDet_def, sliceMatrix_def, (eval ζ').map_det]
  rfl

/-- Explicit expansion of `sliceDet p c ζ'`. -/
theorem sliceDet_eq {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (ζ' : Fin m → ℂ) :
    sliceDet p c ζ' =
      c * (eval ζ' (sliceRefl₁ p) * eval ζ' (slicePoly₁ p) -
        eval ζ' (sliceRefl₂ p) * eval ζ' (slicePoly₂ p)) := by
  rw [← eval_sliceDetPoly, sliceDetPoly_eq]
  simp [mul_sub, mul_assoc]

/-- On `polytorus (Fin m)`, the slice determinant factors as
`c * (∏ i, ζ' i ^ p.degreeOf i.castSucc) *`
`(‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2)`. -/
theorem sliceDet_eq_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ polytorus (Fin m)) :
    sliceDet p c ζ' = c * (∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) *
      ((‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star (eval ζ' (slicePoly₁ p)) * eval ζ' (slicePoly₁ p) =
      ((‖eval ζ' (sliceRefl₁ p)‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_eval_sliceRefl₁_polytorus p hζ, mul_comm, ← starRingEnd_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h2 : star (eval ζ' (slicePoly₂ p)) * eval ζ' (slicePoly₂ p) =
      ((‖eval ζ' (sliceRefl₂ p)‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_eval_sliceRefl₂_polytorus p hζ, mul_comm, ← starRingEnd_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  conv_lhs => rw [sliceDet_eq, eval_sliceRefl₁_polytorus p hζ, eval_sliceRefl₂_polytorus p hζ]
  calc c * (((∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) * star (eval ζ' (slicePoly₁ p))) *
          eval ζ' (slicePoly₁ p) -
        ((∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) * star (eval ζ' (slicePoly₂ p))) *
          eval ζ' (slicePoly₂ p))
      = c * (∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) *
          (star (eval ζ' (slicePoly₁ p)) * eval ζ' (slicePoly₁ p) -
            star (eval ζ' (slicePoly₂ p)) * eval ζ' (slicePoly₂ p)) := by ring
    _ = c * (∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc) *
          ((‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1, h2]; push_cast; ring

/-- Modulus of `sliceDet p c ζ'` on `polytorus (Fin m)`. -/
theorem norm_sliceDet_eq_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ polytorus (Fin m)) :
    ‖sliceDet p c ζ'‖ = ‖c‖ *
      |‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2| := by
  rw [sliceDet_eq_polytorus p c hζ, norm_mul, norm_mul, norm_prod,
    Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, mem_polytorus_iff.mp hζ i, one_pow],
    mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- When `p` is polydisc-stable with `p.degreeOf (Fin.last m) ≤ 1`, the modulus of `sliceDet p c ζ'`
on `polytorus (Fin m)` drops the absolute value. -/
theorem norm_sliceDet_eq_polytorus_of_isStable {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.IsStableOnPolydisc) (hdeg : p.degreeOf (Fin.last m) ≤ 1) (c : ℂ)
    {ζ' : Fin m → ℂ} (hζ : ζ' ∈ polytorus (Fin m)) :
    ‖sliceDet p c ζ'‖ = ‖c‖ *
      (‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2) := by
  rw [norm_sliceDet_eq_polytorus p c hζ]
  congr 1
  refine abs_of_nonneg (sub_nonneg.mpr ?_)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_eval_sliceRefl₂_le_of_mem_polytorus hp hdeg hζ)

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and `c ≠ 0`, `sliceDetPoly p c`
is a nonzero polynomial. -/
theorem sliceDetPoly_ne_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : c ≠ 0) :
    sliceDetPoly p c ≠ 0 := by
  intro h0
  let i₀ : Fin m := ⟨0, hp.pos_dim⟩
  let g : ℕ → Fin m → ℂ := fun n i ↦ if i = i₀ then unitCircleSeq n else 1
  have hg_torus : ∀ n : ℕ, g n ∈ polytorus (Fin m) := fun n ↦
    mem_polytorus_iff.mpr fun i ↦ by
      dsimp [g]
      split_ifs
      · exact norm_unitCircleSeq n
      · exact norm_one
  have hg_inj : Function.Injective g := fun a b hab ↦
    unitCircleSeq_injective (by simpa [g] using congrFun hab i₀)
  let f : ℕ → Fin (m + 1) → ℂ := fun n ↦
    Fin.snoc (g n) (-(eval (g n) (slicePoly₁ p) / eval (g n) (slicePoly₂ p)))
  have hf_inj : Function.Injective f := fun a b hab ↦
    hg_inj (by simpa [f] using congrArg Fin.init hab)
  have hf_mem : ∀ n : ℕ, f n ∈ polydiscSingularitySet (ratInner p 1 0) := by
    intro n
    have hdet : sliceDet p c (g n) = 0 := by
      rw [← eval_sliceDetPoly, h0, map_zero]
    have hnorm := norm_sliceDet_eq_polytorus p c (hg_torus n)
    rw [hdet, norm_zero] at hnorm
    have hsq : |‖eval (g n) (sliceRefl₁ p)‖ ^ 2 - ‖eval (g n) (sliceRefl₂ p)‖ ^ 2| = 0 :=
      (mul_eq_zero.mp hnorm.symm).resolve_left (norm_ne_zero_iff.mpr hc)
    have hnorm_eq : ‖eval (g n) (slicePoly₁ p)‖ = ‖eval (g n) (slicePoly₂ p)‖ := by
      have h12 : ‖eval (g n) (sliceRefl₁ p)‖ ^ 2 = ‖eval (g n) (sliceRefl₂ p)‖ ^ 2 :=
        sub_eq_zero.mp (abs_eq_zero.mp hsq)
      rw [norm_eval_sliceRefl₁_polytorus p (hg_torus n),
        norm_eval_sliceRefl₂_polytorus p (hg_torus n)] at h12
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h12
    have h1_ne : eval (g n) (slicePoly₁ p) ≠ 0 :=
      eval_slicePoly₁_ne_zero_of_mem_polytorus hp (hg_torus n)
    have h2_ne : eval (g n) (slicePoly₂ p) ≠ 0 :=
      norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr h1_ne)
    rw [hp.singularitySet_eq norm_one]
    refine ⟨mem_polytorus_iff.mpr fun i ↦ ?_, ?_⟩
    · cases i using Fin.lastCases with
      | last =>
        simp only [f, Fin.snoc_last, norm_neg, norm_div, hnorm_eq]
        exact div_self (norm_ne_zero_iff.mpr h2_ne)
      | cast j => simpa [f] using mem_polytorus_iff.mp (hg_torus n) j
    · dsimp [f]
      rw [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le]
      field_simp [h2_ne]
      ring
  exact (Set.infinite_of_injective_forall_mem hf_inj hf_mem) hp.2.2.2.2.2

private lemma eval_snoc_ne_zero_of_mem_polytorus_of_mem_ball {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    eval (Fin.snoc ξ' w) p ≠ 0 := by
  have h1_ne := eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ
  have hξ_cl : ξ' ∈ closedBall (0 : Fin m → ℂ) 1 :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i ↦ (mem_polytorus_iff.mp hξ i).le)
  have h2_le := norm_eval_slicePoly₂_le_of_mem_closedBall hp.2.1 hp.2.2.2.1.le hξ_cl
  rw [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le]
  intro h0
  have hlt : ‖w * eval ξ' (slicePoly₂ p)‖ < ‖eval ξ' (slicePoly₁ p)‖ := by
    rw [norm_mul]
    calc ‖w‖ * ‖eval ξ' (slicePoly₂ p)‖ ≤ ‖w‖ * ‖eval ξ' (slicePoly₁ p)‖ :=
          mul_le_mul_of_nonneg_left h2_le (norm_nonneg w)
      _ < 1 * ‖eval ξ' (slicePoly₁ p)‖ :=
          mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hw) (norm_pos_iff.mpr h1_ne)
      _ = ‖eval ξ' (slicePoly₁ p)‖ := one_mul _
  have hEq : eval ξ' (slicePoly₁ p) = -(w * eval ξ' (slicePoly₂ p)) := eq_neg_of_add_eq_zero_left h0
  rw [hEq, norm_neg] at hlt
  exact lt_irrefl _ hlt

private lemma ratInner_snoc_sub_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) (c : ℂ) {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ratInner p c 0 (Fin.snoc ξ' w) - ratInner p c 0 (Fin.snoc ξ' 0) =
      sliceDet p c ξ' * w / (eval (Fin.snoc ξ' w) p * eval ξ' (slicePoly₁ p)) := by
  have h1_ne := eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ
  have hw_ne := eval_snoc_ne_zero_of_mem_polytorus_of_mem_ball hp hξ hw
  rw [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le] at hw_ne
  simp only [ratInner_apply, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  rw [eval_snoc_reflection_eq hp.2.2.2.1, eval_snoc_reflection_eq hp.2.2.2.1,
    eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le,
    eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le]
  simp only [zero_mul, add_zero]
  rw [sliceDet_eq, div_sub_div _ _ hw_ne h1_ne]
  congr 1
  ring

/-- **Section 2 Lemma (first assertion)**: for a finite-singularity polydegree `(n, 1)`
polynomial `p` and `ξ' ∈ polytorus (Fin m)`, the slice function `w ↦ ratInner p c 0 (Fin.snoc ξ' w)`
is constant on the open unit disc `ball 0 1` if and only if `sliceDet p c ξ' = 0`. -/
theorem sliceFun_const_iff_sliceDet_eq_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) (c : ℂ) {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m)) :
    (∃ a : ℂ, ∀ w ∈ ball (0 : ℂ) 1, ratInner p c 0 (Fin.snoc ξ' w) = a) ↔
      sliceDet p c ξ' = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have h0 := ha 0 (mem_ball_self zero_lt_one)
    have hhalf_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hhalf := ha (1 / 2) hhalf_mem
    have hdiff := ratInner_snoc_sub_zero hp c hξ hhalf_mem
    rw [h0, hhalf, sub_self] at hdiff
    have hw_ne := eval_snoc_ne_zero_of_mem_polytorus_of_mem_ball hp hξ hhalf_mem
    have h1_ne := eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ
    have hden_ne : eval (Fin.snoc ξ' (1 / 2 : ℂ)) p * eval ξ' (slicePoly₁ p) ≠ 0 :=
      mul_ne_zero hw_ne h1_ne
    have hnum : sliceDet p c ξ' * (1 / 2 : ℂ) = 0 :=
      (div_eq_zero_iff.mp hdiff.symm).resolve_right hden_ne
    exact (mul_eq_zero.mp hnum).resolve_right (by norm_num)
  · intro hdet
    refine ⟨ratInner p c 0 (Fin.snoc ξ' 0), fun w hw ↦ ?_⟩
    have hdiff := ratInner_snoc_sub_zero hp c hξ hw
    rw [hdet, zero_mul, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff

/-- **Section 2 Lemma (second assertion)**: for a finite-singularity polydegree `(n, 1)`
polynomial `p`, `‖c‖ = 1`, and `ξ' ∈ polytorus (Fin m)`, `sliceDet p c ξ' = 0` if and only if
`Fin.snoc ξ' η` is a boundary singularity of `ratInner p c 0` for some `η` on the unit circle. -/
theorem sliceDet_eq_zero_iff_exists_singularity {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m)) :
    sliceDet p c ξ' = 0 ↔
      ∃ η : ℂ, ‖η‖ = 1 ∧ IsPolydiscBoundarySingularity (ratInner p c 0) (Fin.snoc ξ' η) := by
  constructor
  · intro hdet
    have hnorm := norm_sliceDet_eq_polytorus p c hξ
    rw [hdet, norm_zero, hc, one_mul] at hnorm
    have h12 : ‖eval ξ' (sliceRefl₁ p)‖ ^ 2 = ‖eval ξ' (sliceRefl₂ p)‖ ^ 2 :=
      sub_eq_zero.mp (abs_eq_zero.mp hnorm.symm)
    rw [norm_eval_sliceRefl₁_polytorus p hξ, norm_eval_sliceRefl₂_polytorus p hξ] at h12
    have hnorm_eq : ‖eval ξ' (slicePoly₁ p)‖ = ‖eval ξ' (slicePoly₂ p)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h12
    have h1_ne := eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ
    have h2_ne : eval ξ' (slicePoly₂ p) ≠ 0 :=
      norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr h1_ne)
    let η : ℂ := -(eval ξ' (slicePoly₁ p) / eval ξ' (slicePoly₂ p))
    have hη_norm : ‖η‖ = 1 := by
      dsimp [η]; rw [norm_neg, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr h2_ne)]
    refine ⟨η, hη_norm, ?_⟩
    rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc]
    refine ⟨mem_polytorus_iff.mpr fun i ↦ ?_, ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa using hη_norm
      | cast j => simpa using mem_polytorus_iff.mp hξ j
    · rw [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le]
      dsimp [η]
      field_simp [h2_ne]
      ring
  · rintro ⟨η, hη_norm, hsing⟩
    rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc] at hsing
    have hp0 : eval ξ' (slicePoly₁ p) + η * eval ξ' (slicePoly₂ p) = 0 := by
      have h := hsing.2
      rwa [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le] at h
    have hnorm_eq : ‖eval ξ' (slicePoly₁ p)‖ = ‖eval ξ' (slicePoly₂ p)‖ := by
      have heq : eval ξ' (slicePoly₁ p) = -(η * eval ξ' (slicePoly₂ p)) :=
        eq_neg_of_add_eq_zero_left hp0
      rw [heq, norm_neg, norm_mul, hη_norm, one_mul]
    rw [sliceDet_eq_polytorus p c hξ, norm_eval_sliceRefl₁_polytorus p hξ,
      norm_eval_sliceRefl₂_polytorus p hξ, hnorm_eq, sub_self, Complex.ofReal_zero, mul_zero]

/-- Uniqueness refinement of `sliceDet_eq_zero_iff_exists_singularity`: at most one `η` on the
unit circle makes `(ξ', η)` a boundary singularity of `ratInner p c 0`. -/
theorem sliceDet_eq_zero_iff_existsUnique_singularity {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m)) :
    sliceDet p c ξ' = 0 ↔
      ∃! η : ℂ, ‖η‖ = 1 ∧ IsPolydiscBoundarySingularity (ratInner p c 0) (Fin.snoc ξ' η) := by
  rw [sliceDet_eq_zero_iff_exists_singularity hp hc hξ]
  constructor
  · rintro ⟨η, hη_norm, hsing⟩
    refine ⟨η, ⟨hη_norm, hsing⟩, fun η' ⟨_, hsing'⟩ ↦ ?_⟩
    rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc] at hsing hsing'
    have h0 : eval ξ' (slicePoly₁ p) + η * eval ξ' (slicePoly₂ p) = 0 := by
      have h := hsing.2
      rwa [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le] at h
    have h0' : eval ξ' (slicePoly₁ p) + η' * eval ξ' (slicePoly₂ p) = 0 := by
      have h := hsing'.2
      rwa [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le] at h
    have h2_ne : eval ξ' (slicePoly₂ p) ≠ 0 := by
      intro h2
      rw [h2, mul_zero, add_zero] at h0
      exact eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ h0
    have hdiff : (η' - η) * eval ξ' (slicePoly₂ p) = 0 := by linear_combination h0' - h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h2_ne)
  · rintro ⟨η, hη, _⟩; exact ⟨η, hη⟩

end SliceMatrix

/-! ### Möbius slice formula and $z_d$-derivative identity -/

section MoebiusSlice

/-- The unimodular rotation constant
$u(\hat{\zeta}) = c \tilde{p}_1(\hat{\zeta}) / p_1(\hat{\zeta})$ in the Möbius factorization
of the slice $w \mapsto \mathrm{ratInner}(p, c, 0)(\hat{\zeta}, w)$. -/
noncomputable def sliceMobiusU {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (ζ' : Fin m → ℂ) : ℂ :=
  c * (eval ζ' (sliceRefl₁ p) / eval ζ' (slicePoly₁ p))

theorem sliceMobiusU_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (ζ' : Fin m → ℂ) :
    sliceMobiusU p c ζ' = c * (eval ζ' (sliceRefl₁ p) / eval ζ' (slicePoly₁ p)) := rfl

/-- On `polytorus (Fin m)` away from the zeros of `slicePoly₁ p`, `sliceMobiusU p c ζ'` is
unimodular when `‖c‖ = 1`. -/
theorem norm_sliceMobiusU {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) {ζ' : Fin m → ℂ} (hζ : ζ' ∈ polytorus (Fin m))
    (h1 : eval ζ' (slicePoly₁ p) ≠ 0) :
    ‖sliceMobiusU p c ζ'‖ = 1 := by
  rw [sliceMobiusU_def, norm_mul, hc, one_mul, norm_div, norm_eval_sliceRefl₁_polytorus p hζ,
    div_self (norm_ne_zero_iff.mpr h1)]

/-- The Möbius zero parameter
$\psi^0(\hat{\zeta}) = -\tilde{p}_2(\hat{\zeta}) / \tilde{p}_1(\hat{\zeta})$ for the coordinate
slice $w \mapsto \mathrm{ratInner}(p, c, 0)(\hat{\zeta}, w)$. -/
noncomputable def sliceZeroPole {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (ζ' : Fin m → ℂ) : ℂ :=
  -(eval ζ' (sliceRefl₂ p) / eval ζ' (sliceRefl₁ p))

theorem sliceZeroPole_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (ζ' : Fin m → ℂ) :
    sliceZeroPole p ζ' = -(eval ζ' (sliceRefl₂ p) / eval ζ' (sliceRefl₁ p)) := rfl

/-- Exact identity for $1 - |\psi^0(\hat{\zeta})|^2$ in terms of `sliceRefl₁` and `sliceRefl₂`. -/
theorem one_sub_norm_sq_sliceZeroPole {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {ζ' : Fin m → ℂ} (hB₁ : eval ζ' (sliceRefl₁ p) ≠ 0) :
    1 - ‖sliceZeroPole p ζ'‖ ^ 2 =
      (‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2) /
        ‖eval ζ' (sliceRefl₁ p)‖ ^ 2 := by
  rw [sliceZeroPole_def, norm_neg, norm_div, div_pow]
  have hne : ‖eval ζ' (sliceRefl₁ p)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hB₁)
  field_simp [hne]

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p`, at every `ζ' ∈ polytorus (Fin m)`
where `sliceDet p c ζ' ≠ 0`, the Möbius zero parameter satisfies `‖sliceZeroPole p ζ'‖ < 1`. -/
theorem norm_sliceZeroPole_lt_one {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} {ζ' : Fin m → ℂ}
    (hζ : ζ' ∈ polytorus (Fin m)) (hdet : sliceDet p c ζ' ≠ 0) :
    ‖sliceZeroPole p ζ'‖ < 1 := by
  have hB₁ := eval_sliceRefl₁_ne_zero_of_mem_polytorus hp hζ
  have hnorm := norm_sliceDet_eq_polytorus_of_isStable hp.2.1 hp.2.2.2.1.le c hζ
  have hdet_pos : 0 < ‖sliceDet p c ζ'‖ := norm_pos_iff.mpr hdet
  rw [hnorm] at hdet_pos
  have hdiff_pos : 0 < ‖eval ζ' (sliceRefl₁ p)‖ ^ 2 - ‖eval ζ' (sliceRefl₂ p)‖ ^ 2 :=
    pos_of_mul_pos_right hdet_pos (norm_nonneg c)
  have hden_pos : 0 < ‖eval ζ' (sliceRefl₁ p)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB₁)
  have h1sub : 0 < 1 - ‖sliceZeroPole p ζ'‖ ^ 2 := by
    rw [one_sub_norm_sq_sliceZeroPole p hB₁]
    exact div_pos hdiff_pos hden_pos
  have hsq : ‖sliceZeroPole p ζ'‖ ^ 2 < 1 ^ 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- **Möbius slice factorization**: when `p.degreeOf (Fin.last m) = 1`, `ζ' ∈ polytorus (Fin m)`,
and `eval ζ' (sliceRefl₁ p) ≠ 0`, the slice `w ↦ ratInner p c 0 (Fin.snoc ζ' w)` factors as
`sliceMobiusU p c ζ' * ((w - sliceZeroPole p ζ') /`
`(1 - starRingEnd ℂ (sliceZeroPole p ζ') * w))`. -/
theorem ratInner_snoc_eq_moebius {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hdeg : p.degreeOf (Fin.last m) = 1) (c : ℂ) {ζ' : Fin m → ℂ} (hζ : ζ' ∈ polytorus (Fin m))
    (hB₁ : eval ζ' (sliceRefl₁ p) ≠ 0) (w : ℂ) :
    ratInner p c 0 (Fin.snoc ζ' w) =
      sliceMobiusU p c ζ' * ((w - sliceZeroPole p ζ') /
        (1 - (starRingEnd ℂ) (sliceZeroPole p ζ') * w)) := by
  have hA₁ : eval ζ' (slicePoly₁ p) ≠ 0 := by
    intro h0
    have hn := norm_eval_sliceRefl₁_polytorus p hζ
    rw [h0, norm_zero] at hn
    exact hB₁ (norm_eq_zero.mp hn)
  let ω : ℂ := ∏ i : Fin m, ζ' i ^ p.degreeOf i.castSucc
  have hω_conj : ω * star ω = 1 := by
    have hω_norm : ‖ω‖ = 1 := by
      dsimp [ω]; rw [norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, mem_polytorus_iff.mp hζ i, one_pow]
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow,
      Complex.ofReal_one]
  have hB₁_eq : eval ζ' (sliceRefl₁ p) = ω * star (eval ζ' (slicePoly₁ p)) :=
    eval_sliceRefl₁_polytorus p hζ
  have hB₂_eq : eval ζ' (sliceRefl₂ p) = ω * star (eval ζ' (slicePoly₂ p)) :=
    eval_sliceRefl₂_polytorus p hζ
  have hA₁_eq : eval ζ' (slicePoly₁ p) = ω * star (eval ζ' (sliceRefl₁ p)) := by
    rw [hB₁_eq, star_mul', star_star]
    calc eval ζ' (slicePoly₁ p) = (ω * star ω) * eval ζ' (slicePoly₁ p) := by rw [hω_conj, one_mul]
      _ = ω * (star ω * eval ζ' (slicePoly₁ p)) := by ring
  have hA₂_eq : eval ζ' (slicePoly₂ p) = ω * star (eval ζ' (sliceRefl₂ p)) := by
    rw [hB₂_eq, star_mul', star_star]
    calc eval ζ' (slicePoly₂ p) = (ω * star ω) * eval ζ' (slicePoly₂ p) := by rw [hω_conj, one_mul]
      _ = ω * (star ω * eval ζ' (slicePoly₂ p)) := by ring
  have hnum : c * eval (Fin.snoc ζ' w) p.reflection =
      c * eval ζ' (sliceRefl₁ p) * (w - sliceZeroPole p ζ') := by
    rw [eval_snoc_reflection_eq hdeg, sliceZeroPole_def]
    field_simp [hB₁]
    ring
  have hden : eval (Fin.snoc ζ' w) p =
      eval ζ' (slicePoly₁ p) * (1 - (starRingEnd ℂ) (sliceZeroPole p ζ') * w) := by
    rw [eval_snoc_eq_of_degreeOf_last_le_one hdeg.le, sliceZeroPole_def, map_neg, map_div₀]
    have hstarB₁ : (starRingEnd ℂ) (eval ζ' (sliceRefl₁ p)) ≠ 0 := star_ne_zero.mpr hB₁
    rw [hA₁_eq, hA₂_eq]
    simp only [starRingEnd_apply] at hstarB₁ ⊢
    field_simp [hstarB₁]
    ring
  rw [ratInner_apply]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  rw [hnum, hden, sliceMobiusU_def, mul_div_mul_comm, mul_div_assoc]

private lemma differentiableAt_ratInner_of_eval_ne_zero {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} {c : ℂ} {z : Fin (m + 1) → ℂ} (hz : eval z p ≠ 0) :
    DifferentiableAt ℂ (ratInner p c 0) z := by
  have hrat_eq : ratInner p c 0 = fun w ↦ c * eval w p.reflection * (eval w p)⁻¹ := by
    ext w; simp [ratInner_apply, div_eq_mul_inv]
  rw [hrat_eq]
  have hnum : DifferentiableAt ℂ (fun w ↦ c * eval w p.reflection) z :=
    (differentiable_eval p.reflection z).const_mul c
  have hden : DifferentiableAt ℂ (fun w ↦ eval w p) z := differentiable_eval p z
  exact hnum.mul (hden.inv hz)

private lemma update_last_eq_snoc_init {m : ℕ} (z : Fin (m + 1) → ℂ) (s : ℂ) :
    Function.update z (Fin.last m) s = Fin.snoc (Fin.init z) s := by
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, Fin.snoc_castSucc]
    rfl

/-- **Last-coordinate partial derivative identity**: when `p.degreeOf (Fin.last m) = 1` and
`eval z p ≠ 0`, `TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) z` equals
`sliceDet p c (Fin.init z) / (eval z p) ^ 2`. -/
theorem partialDeriv_last_ratInner_eq {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hdeg : p.degreeOf (Fin.last m) = 1) (c : ℂ) {z : Fin (m + 1) → ℂ} (hz : eval z p ≠ 0) :
    TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) z =
      sliceDet p c (Fin.init z) / (eval z p) ^ 2 := by
  rw [TauCeti.partialDeriv_eq_deriv_update (differentiableAt_ratInner_of_eval_ne_zero hz)
    (Fin.last m)]
  let ξ : Fin m → ℂ := Fin.init z
  let w₀ : ℂ := z (Fin.last m)
  have hfun_eq : (fun s : ℂ ↦ ratInner p c 0 (Function.update z (Fin.last m) s)) =
      fun s : ℂ ↦
        (c * (eval ξ (sliceRefl₂ p) + s * eval ξ (sliceRefl₁ p))) /
          (eval ξ (slicePoly₁ p) + s * eval ξ (slicePoly₂ p)) := by
    ext s
    rw [update_last_eq_snoc_init z s, ratInner_apply]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [eval_snoc_reflection_eq hdeg, eval_snoc_eq_of_degreeOf_last_le_one hdeg.le]
  have hz_snoc : Fin.snoc ξ w₀ = z := Fin.snoc_init_self z
  have hden_w₀ : eval ξ (slicePoly₁ p) + w₀ * eval ξ (slicePoly₂ p) = eval z p := by
    rw [← eval_snoc_eq_of_degreeOf_last_le_one hdeg.le, hz_snoc]
  have hnum_deriv : HasDerivAt
      (fun s : ℂ ↦ c * (eval ξ (sliceRefl₂ p) + s * eval ξ (sliceRefl₁ p)))
      (c * eval ξ (sliceRefl₁ p)) w₀ := by
    have hs : HasDerivAt (fun s : ℂ ↦ eval ξ (sliceRefl₂ p) + s * eval ξ (sliceRefl₁ p))
        (eval ξ (sliceRefl₁ p)) w₀ := by
      simpa using ((hasDerivAt_id w₀).mul_const (eval ξ (sliceRefl₁ p))).const_add
        (eval ξ (sliceRefl₂ p))
    exact hs.const_mul c
  have hden_deriv : HasDerivAt
      (fun s : ℂ ↦ eval ξ (slicePoly₁ p) + s * eval ξ (slicePoly₂ p))
      (eval ξ (slicePoly₂ p)) w₀ := by
    simpa using ((hasDerivAt_id w₀).mul_const (eval ξ (slicePoly₂ p))).const_add
      (eval ξ (slicePoly₁ p))
  have hquot : HasDerivAt
      (fun s : ℂ ↦ c * (eval ξ (sliceRefl₂ p) + s * eval ξ (sliceRefl₁ p)) /
        (eval ξ (slicePoly₁ p) + s * eval ξ (slicePoly₂ p)))
      ((c * eval ξ (sliceRefl₁ p) * (eval ξ (slicePoly₁ p) + w₀ * eval ξ (slicePoly₂ p)) -
        c * (eval ξ (sliceRefl₂ p) + w₀ * eval ξ (sliceRefl₁ p)) * eval ξ (slicePoly₂ p)) /
        (eval ξ (slicePoly₁ p) + w₀ * eval ξ (slicePoly₂ p)) ^ 2) w₀ :=
    hnum_deriv.div hden_deriv (hden_w₀ ▸ hz)
  rw [hfun_eq, show z (Fin.last m) = w₀ from rfl, hquot.deriv, hden_w₀, sliceDet_eq]
  congr 1
  rw [← hden_w₀]
  ring

/-- **Möbius--Poisson derivative identity**: for a finite-singularity polydegree `(n, 1)`
polynomial `p`, `‖c‖ = 1`, `ζ' ∈ polytorus (Fin m)` with `sliceDet p c ζ' ≠ 0`, and `‖ζd‖ = 1`,
`‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (Fin.snoc ζ' ζd)‖` equals
`poissonKernel 0 (sliceZeroPole p ζ') ζd`. -/
theorem norm_partialDeriv_last_ratInner_eq_poissonKernel {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {ζ' : Fin m → ℂ} (hζ : ζ' ∈ polytorus (Fin m))
    (hdet : sliceDet p c ζ' ≠ 0) {ζd : ℂ} (hζd : ‖ζd‖ = 1) :
    ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (Fin.snoc ζ' ζd)‖ =
      poissonKernel 0 (sliceZeroPole p ζ') ζd := by
  have h1_ne : eval ζ' (slicePoly₁ p) ≠ 0 := eval_slicePoly₁_ne_zero_of_mem_polytorus hp hζ
  have hB₁_ne : eval ζ' (sliceRefl₁ p) ≠ 0 := eval_sliceRefl₁_ne_zero_of_mem_polytorus hp hζ
  have hu_norm : ‖sliceMobiusU p c ζ'‖ = 1 := norm_sliceMobiusU hc hζ h1_ne
  have ha_lt : ‖sliceZeroPole p ζ'‖ < 1 := norm_sliceZeroPole_lt_one hp hζ hdet
  have hz_ne : eval (Fin.snoc ζ' ζd) p ≠ 0 := by
    intro h0
    have hsing : IsPolydiscBoundarySingularity (ratInner p c 0) (Fin.snoc ζ' ζd) := by
      rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc]
      refine ⟨mem_polytorus_iff.mpr fun i ↦ ?_, h0⟩
      cases i using Fin.lastCases with
      | last => simpa using hζd
      | cast j => simpa using mem_polytorus_iff.mp hζ j
    exact hdet ((sliceDet_eq_zero_iff_exists_singularity hp hc hζ).mpr ⟨ζd, hζd, hsing⟩)
  rw [TauCeti.partialDeriv_eq_deriv_update (differentiableAt_ratInner_of_eval_ne_zero hz_ne)
    (Fin.last m)]
  have hupd : (fun s : ℂ ↦ ratInner p c 0 (Function.update (Fin.snoc ζ' ζd) (Fin.last m) s)) =
      fun s : ℂ ↦ sliceMobiusU p c ζ' * ((s - sliceZeroPole p ζ') /
        (1 - (starRingEnd ℂ) (sliceZeroPole p ζ') * s)) := by
    ext s
    rw [update_last_eq_snoc_init, Fin.init_snoc]
    exact ratInner_snoc_eq_moebius hp.2.2.2.1 c hζ hB₁_ne s
  rw [hupd, Fin.snoc_last]
  exact norm_deriv_moebius_mul_eq_poissonKernel hu_norm ha_lt hζd

end MoebiusSlice

end Papers.arxiv_2207_08961
