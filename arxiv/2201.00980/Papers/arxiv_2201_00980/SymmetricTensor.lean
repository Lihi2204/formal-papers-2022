module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2201_00980.Defs
public import TauCeti.Analysis.InnerProductSpace.Frame
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Symmetric Tensor Powers for Banach and Hilbert Welch Bounds

Canonical symmetric-tensor-power carriers `SymPow 𝕜 X m`, symmetric tensor powers `symTensorPow`
and `symDualPow`, the dimension formula Theorem 2.6, and the
Euclidean inner-product realization `symPowEuclideanEquiv` on finite-dimensional Hilbert spaces for
K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with Applications*
(`arXiv:2201.00980`), proved under standard Lean axioms.

## Main declarations

- `SymPow`: degree-`m` homogeneous submodule of `SymmetricAlgebra 𝕜 X`.
- `symTensorPow`, `symDualPow`, `symDualPow_apply_symTensorPow`: `τ^{⊗ m}` and `f^{⊗ m}` with
  evaluation identity `f^{⊗ m}(τ^{⊗ m}) = f(τ)^m`.
- `finrank_symPow`: dimension formula `dim(Sym^m(X)) = Nat.choose (d + m - 1) m` (Theorem 2.6).
- `symPowEuclideanEquiv`, `inner_symPowEuclideanEquiv_symTensorPow`: Euclidean inner-product
  realization of `Sym^m(H)` for a finite-dimensional Hilbert space `H`.
- `hilbert_symPow_linFrameOp_isDiagNonnegSpec`: positivity and nonnegative spectral
  diagonalizability of the lifted discrete symmetric-power frame operator on `Sym^m(H)`.

## Source correspondence

- `WELCH.tex` Section 2, Theorem 2.6, Theorem 2.7 setup,
  Corollary 2.8 setup, and Theorem 4.7 setup.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2201_00980

section SymmetricPower

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The `m`-th symmetric tensor power `Sym^m(X)` realized canonically as the degree-`m`
homogeneous submodule of `SymmetricAlgebra 𝕜 X`. -/
abbrev SymPow (m : ℕ) : Type _ :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 X m

variable {𝕜 X}

private theorem pow_ι_mem_homogeneousSubmodule (τ : X) (m : ℕ) :
    (SymmetricAlgebra.ι 𝕜 X τ) ^ m ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 X m := by
  have h1 : SymmetricAlgebra.ι 𝕜 X τ ∈ LinearMap.range (SymmetricAlgebra.ι 𝕜 X) :=
    LinearMap.mem_range_self (SymmetricAlgebra.ι 𝕜 X) τ
  exact Submodule.pow_mem_pow _ h1 m

/-- The `m`-th symmetric tensor power `τ^{⊗ m} ∈ Sym^m(X)` of a vector `τ ∈ X`. -/
noncomputable def symTensorPow (τ : X) (m : ℕ) : SymPow 𝕜 X m :=
  ⟨(SymmetricAlgebra.ι 𝕜 X τ) ^ m, pow_ι_mem_homogeneousSubmodule τ m⟩

@[simp]
theorem coe_symTensorPow (τ : X) (m : ℕ) :
    ((symTensorPow τ m : SymPow 𝕜 X m) : SymmetricAlgebra 𝕜 X) =
      (SymmetricAlgebra.ι 𝕜 X τ) ^ m := by
  rfl

/-- The `m`-th symmetric tensor power `f^{⊗ m} : Sym^m(X) →ₗ[𝕜] 𝕜` of a continuous linear
functional `f ∈ X^*`. -/
noncomputable def symDualPow (f : StrongDual 𝕜 X) (m : ℕ) : SymPow 𝕜 X m →ₗ[𝕜] 𝕜 :=
  (SymmetricAlgebra.lift (Algebra.linearMap 𝕜 𝕜 ∘ₗ f.toLinearMap)).toLinearMap.comp
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 X m).subtype

/-- Evaluation of `f^{⊗ m}` on `τ^{⊗ m}` equals `f(τ)^m`. -/
@[simp]
theorem symDualPow_apply_symTensorPow (f : StrongDual 𝕜 X) (τ : X) (m : ℕ) :
    symDualPow f m (symTensorPow τ m) = f τ ^ m := by
  simp [symDualPow, symTensorPow]

/-- Dimension formula `dim(Sym^m(X)) = Nat.choose (d + m - 1) m` for a finite-dimensional space
`X` of dimension `d`. -/
theorem finrank_symPow [FiniteDimensional 𝕜 X] (m : ℕ) :
    Module.finrank 𝕜 (SymPow 𝕜 X m) = Nat.choose (Module.finrank 𝕜 X + m - 1) m := by
  rw [TauCeti.SymmetricAlgebra.finrank_homogeneousSubmodule, Nat.multichoose_eq]

section HilbertSymPow

variable (𝕜)
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private noncomputable def symMult (m : ℕ) (s : Sym (Fin (Module.finrank 𝕜 H)) m) : ℝ :=
  by
    classical
    exact (Nat.multinomial Finset.univ (fun i : Fin (Module.finrank 𝕜 H) ↦ s.1.count i) : ℝ)

private lemma symMult_pos (m : ℕ) (s : Sym (Fin (Module.finrank 𝕜 H)) m) :
    0 < symMult 𝕜 H m s := by
  classical
  exact Nat.cast_pos.mpr (Nat.multinomial_pos _ _)

variable [FiniteDimensional 𝕜 H]

/-- Multinomial-weighted linear equivalence identifying `Sym^m(H)` with a finite-dimensional
Euclidean space so that symmetric dual powers of `innerSL 𝕜 v` coincide with Euclidean inner
products against `symTensorPow v m`. -/
noncomputable def symPowEuclideanEquiv (m : ℕ) :
    SymPow 𝕜 H m ≃ₗ[𝕜] EuclideanSpace 𝕜 (Sym (Fin (Module.finrank 𝕜 H)) m) := by
  classical
  let d := Module.finrank 𝕜 H
  let e : OrthonormalBasis (Fin d) 𝕜 H := stdOrthonormalBasis 𝕜 H
  let bm : Module.Basis (Sym (Fin d) m) 𝕜 (SymPow 𝕜 H m) :=
    e.toBasis.symmetricAlgebraHomogeneous m
  exact bm.repr.trans
    ((Finsupp.linearEquivFunOnFinite 𝕜 𝕜 (Sym (Fin d) m)).trans
      ((LinearEquiv.piCongrRight fun s ↦
        LinearEquiv.smulOfNeZero 𝕜 𝕜 ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜)
          (RCLike.ofReal_ne_zero.mpr
            (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (symMult_pos 𝕜 H m s))))).trans
        (WithLp.linearEquiv 2 𝕜 (Sym (Fin d) m → 𝕜)).symm))

variable {𝕜 H}

/-- Under `symPowEuclideanEquiv 𝕜 H m`, the Euclidean inner product with `symTensorPow v m` equals
`(innerSL 𝕜 v)^{⊗ m}` (linear in `u` and conjugate-linear in `v`, matching
`symDualPow (innerSL 𝕜 v) m u`). -/
theorem inner_symPowEuclideanEquiv_symTensorPow (m : ℕ) (v : H) (u : SymPow 𝕜 H m) :
    ⟪symPowEuclideanEquiv 𝕜 H m (symTensorPow v m), symPowEuclideanEquiv 𝕜 H m u⟫_𝕜 =
      symDualPow (innerSL 𝕜 v) m u := by
  classical
  let d := Module.finrank 𝕜 H
  let e : OrthonormalBasis (Fin d) 𝕜 H := stdOrthonormalBasis 𝕜 H
  let bm : Module.Basis (Sym (Fin d) m) 𝕜 (SymPow 𝕜 H m) :=
    e.toBasis.symmetricAlgebraHomogeneous m
  have hmult_def : ∀ s : Sym (Fin d) m,
      symMult 𝕜 H m s =
        (Nat.multinomial Finset.univ (fun i : Fin d ↦ (s : Multiset (Fin d)).count i) : ℝ) :=
    fun s ↦ by
      simp only [symMult]
      congr
  have hcoord : ∀ t : Sym (Fin d) m,
      bm.repr (symTensorPow v m) t =
        (symMult 𝕜 H m t : 𝕜) * ∏ i : Fin d, (e.repr v i) ^ ((t : Multiset (Fin d)).count i) := by
    intro t
    let K : Fin d →₀ ℕ := (Sym.equivFinsuppDegree (Fin d) m t).1
    have hpoly : SymmetricAlgebra.equivMvPolynomial e.toBasis
        ((symTensorPow v m : SymPow 𝕜 H m) : SymmetricAlgebra 𝕜 H) =
        (∑ i : Fin d, MvPolynomial.C (e.repr v i) * MvPolynomial.X i) ^ m := by
      rw [coe_symTensorPow, map_pow, SymmetricAlgebra.equivMvPolynomial_ι]
      congr 1
      conv_lhs => rw [← e.sum_repr v]
      simp [map_sum, map_smul, MvPolynomial.smul_eq_C_mul]
    rw [Finset.sum_pow_eq_sum_piAntidiag] at hpoly
    have hcoeff := congrArg (fun p : MvPolynomial (Fin d) 𝕜 ↦ p.coeff K) hpoly
    have hbm_poly : ∀ s : Sym (Fin d) m, SymmetricAlgebra.equivMvPolynomial e.toBasis
        (bm s : SymmetricAlgebra 𝕜 H) =
        MvPolynomial.monomial (Sym.equivFinsuppDegree (Fin d) m s).1 1 :=
      fun s ↦ TauCeti.SymmetricAlgebra.equivMvPolynomial_symmetricAlgebraHomogeneous_apply
        𝕜 H e.toBasis m s
    have hsym_expand : (symTensorPow v m : SymPow 𝕜 H m) =
        ∑ s : Sym (Fin d) m, bm.repr (symTensorPow v m) s • bm s :=
      (bm.sum_repr (symTensorPow v m)).symm
    have hpoly_lhs :
        (SymmetricAlgebra.equivMvPolynomial e.toBasis
          ((symTensorPow v m : SymPow 𝕜 H m) : SymmetricAlgebra 𝕜 H)).coeff K =
        bm.repr (symTensorPow v m) t := by
      rw [hsym_expand, Submodule.coe_sum, map_sum, MvPolynomial.coeff_sum]
      simp_rw [Submodule.coe_smul, map_smul, hbm_poly,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single t]
      · simp [K]
      · intro s _ hst
        have hne : (Sym.equivFinsuppDegree (Fin d) m s).1 ≠ K :=
          fun h ↦ hst ((Sym.equivFinsuppDegree (Fin d) m).injective (Subtype.ext h))
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro ht; exact absurd (Finset.mem_univ t) ht
    have hterm_coeff : ∀ k : Fin d → ℕ,
        ((Nat.multinomial Finset.univ k : MvPolynomial (Fin d) 𝕜) *
            ∏ i : Fin d, (MvPolynomial.C (e.repr v i) * MvPolynomial.X i) ^ k i).coeff K =
          if k = ⇑K then
            (Nat.multinomial Finset.univ k : 𝕜) * ∏ i : Fin d, (e.repr v i) ^ k i
          else 0 := by
      intro k
      have hprod_split : (∏ i : Fin d, (MvPolynomial.C (e.repr v i) * MvPolynomial.X i) ^ k i) =
          MvPolynomial.C (∏ i : Fin d, (e.repr v i) ^ k i) *
            ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) 𝕜) ^ k i := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
      have hnat_C : (Nat.multinomial Finset.univ k : MvPolynomial (Fin d) 𝕜) =
          MvPolynomial.C (Nat.multinomial Finset.univ k : 𝕜) := by
        simp
      rw [hprod_split, hnat_C, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_prod_univ_X_pow]
      by_cases hkK : k = ⇑K
      · subst hkK; simp
      · have hnot : ¬ ∀ i : Fin d, k i = K i := fun hall ↦ hkK (funext hall)
        simp [hkK, hnot]
    dsimp only at hcoeff
    rw [hpoly_lhs, MvPolynomial.coeff_sum] at hcoeff
    simp_rw [hterm_coeff] at hcoeff
    rw [Finset.sum_eq_single (⇑K)] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have hcount : ∀ i : Fin d, K i = (t : Multiset (Fin d)).count i :=
        fun i ↦ by simp [K, Sym.coe_equivFinsuppDegree_apply]
      have hmult_eq : (Nat.multinomial Finset.univ (⇑K) : 𝕜) = (symMult 𝕜 H m t : 𝕜) := by
        rw [hmult_def t, show (⇑K : Fin d → ℕ) = fun i ↦ (t : Multiset (Fin d)).count i from
          funext hcount]
        exact (RCLike.ofReal_natCast _).symm
      rw [hcoeff, hmult_eq]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcount]
    · intro k _ hkK
      simp [hkK]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hdeg : K.degree = m := (Sym.equivFinsuppDegree (Fin d) m t).2
      rw [Finsupp.degree_eq_sum] at hdeg
      exact hdeg
  have heuclid_apply : ∀ (w : SymPow 𝕜 H m) (s : Sym (Fin d) m),
      (symPowEuclideanEquiv 𝕜 H m w : Sym (Fin d) m → 𝕜) s =
        ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) * bm.repr w s := by
    intro w s
    simp [symPowEuclideanEquiv, bm, e, d]
  have hbasis : ∀ s : Sym (Fin d) m,
      ⟪symPowEuclideanEquiv 𝕜 H m (symTensorPow v m), symPowEuclideanEquiv 𝕜 H m (bm s)⟫_𝕜 =
        symDualPow (innerSL 𝕜 v) m (bm s) := by
    intro s
    have heuclid_bm : symPowEuclideanEquiv 𝕜 H m (bm s) =
        EuclideanSpace.single s ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) := by
      ext t
      by_cases hts : t = s
      · subst hts; simp [symPowEuclideanEquiv, bm, e, d]
      · simp [symPowEuclideanEquiv, bm, e, d, hts]
    rw [heuclid_bm, EuclideanSpace.inner_single_right]
    have hval : (symPowEuclideanEquiv 𝕜 H m (symTensorPow v m)) s =
        ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) * bm.repr (symTensorPow v m) s :=
      heuclid_apply (symTensorPow v m) s
    change ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) *
        starRingEnd 𝕜 ((symPowEuclideanEquiv 𝕜 H m (symTensorPow v m)) s) =
      symDualPow (innerSL 𝕜 v) m (bm s)
    rw [hval, hcoord s, map_mul, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal, map_prod]
    have hprod_conj : (∏ x : Fin d, (starRingEnd 𝕜) (e.repr v x ^ (s : Multiset (Fin d)).count x)) =
        ∏ i : Fin d, (starRingEnd 𝕜 (e.repr v i)) ^ (s : Multiset (Fin d)).count i :=
      Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
    rw [hprod_conj]
    have hsqrt_cancel :
        ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) *
          (((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) * (symMult 𝕜 H m s : 𝕜)) = 1 := by
      rw [← mul_assoc, ← RCLike.ofReal_mul, one_div_mul_one_div,
        Real.mul_self_sqrt (symMult_pos 𝕜 H m s).le, ← RCLike.ofReal_mul,
        one_div_mul_cancel (symMult_pos 𝕜 H m s).ne', RCLike.ofReal_one]
    have hdual : symDualPow (innerSL 𝕜 v) m (bm s) =
        ∏ i : Fin d, (starRingEnd 𝕜 (e.repr v i)) ^ ((s : Multiset (Fin d)).count i) := by
      rw [symDualPow, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
      rw [show (bm s : SymmetricAlgebra 𝕜 H) =
          ((s : Multiset (Fin d)).map fun i ↦ SymmetricAlgebra.ι 𝕜 H (e i)).prod from
        Module.Basis.coe_symmetricAlgebraHomogeneous_apply e.toBasis m s]
      rw [map_multiset_prod, Multiset.map_map, Function.comp_def]
      have hmap_eq : (fun x : Fin d ↦
          (SymmetricAlgebra.lift (Algebra.linearMap 𝕜 𝕜 ∘ₗ (innerSL 𝕜 v).toLinearMap))
            (SymmetricAlgebra.ι 𝕜 H (e x))) =
          fun i : Fin d ↦ starRingEnd 𝕜 (e.repr v i) := by
        ext i
        simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, innerSL_apply_apply, Algebra.linearMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
        rw [← inner_conj_symm, e.repr_apply_apply]
      rw [hmap_eq, Finset.prod_multiset_map_count]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [Multiset.mem_toFinset] at hi
      simp [Multiset.count_eq_zero.mpr hi]
    rw [hdual]
    calc ((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) *
          (((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) *
            ((symMult 𝕜 H m s : 𝕜) *
              ∏ i : Fin d, (starRingEnd 𝕜 (e.repr v i)) ^ (s : Multiset (Fin d)).count i))
        = (((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) *
            (((1 / Real.sqrt (symMult 𝕜 H m s) : ℝ) : 𝕜) * (symMult 𝕜 H m s : 𝕜))) *
            ∏ i : Fin d, (starRingEnd 𝕜 (e.repr v i)) ^ (s : Multiset (Fin d)).count i := by ring
      _ = 1 * ∏ i : Fin d, (starRingEnd 𝕜 (e.repr v i)) ^ (s : Multiset (Fin d)).count i := by
          rw [hsqrt_cancel]
      _ = ∏ i : Fin d, (starRingEnd 𝕜 (e.repr v i)) ^ (s : Multiset (Fin d)).count i := one_mul _
  rw [← bm.sum_repr u, map_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_right, hbasis s, smul_eq_mul]

/-- In a finite-dimensional inner product space `H`, the lifted symmetric-power frame operator
`S^{(m)}` of any finite family `τ : Fin n → H` with dual functionals `f_j = innerSL 𝕜 (τ j)` is
diagonalizable with nonnegative eigenvalues. -/
theorem hilbert_symPow_linFrameOp_isDiagNonnegSpec {n : ℕ} (τ : Fin n → H) (m : ℕ) :
    IsDiagNonnegSpec
      (linFrameOp (fun j ↦ symDualPow (innerSL 𝕜 (τ j)) m) (fun j ↦ symTensorPow (τ j) m)) := by
  let equivEuclid := symPowEuclideanEquiv 𝕜 H m
  let w : Fin n → EuclideanSpace 𝕜 (Sym (Fin (Module.finrank 𝕜 H)) m) :=
    fun j ↦ equivEuclid (symTensorPow (τ j) m)
  have hconj : equivEuclid.conj
      (linFrameOp (fun j ↦ symDualPow (innerSL 𝕜 (τ j)) m) (fun j ↦ symTensorPow (τ j) m)) =
      TauCeti.frameOperator 𝕜 w := by
    apply LinearMap.ext
    intro y
    obtain ⟨u, rfl⟩ := equivEuclid.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      linFrameOp_apply, map_sum, TauCeti.frameOperator_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← inner_symPowEuclideanEquiv_symTensorPow m (τ j) u]
  have hdiag_euclid : IsDiagNonnegSpec (TauCeti.frameOperator 𝕜 w) :=
    isDiagNonnegSpec_of_isPositive (TauCeti.isPositive_frameOperator w)
  rw [← hconj] at hdiag_euclid
  simpa using hdiag_euclid.conj equivEuclid.symm

end HilbertSymPow

end SymmetricPower

end Papers.arxiv_2201_00980
