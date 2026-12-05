module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Brochard, "Independent sequences
   and freeness criteria", arXiv:2204.07006, https://arxiv.org/abs/2204.07006, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.001. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Quotient
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.Tactic.FinCases
public import TauCeti.RingTheory.LocalRing.Module

import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Augmented Artinian Polynomial Quotient Utilities

Reusable paper-local utilities for quotients of multivariate polynomial rings over a field `k`
by ideals containing a power of the homogeneous maximal ideal `(X_i)_i`, including local-ring
recognition, explicit monomial bases, `k`-dimension formulas for `B` and `m_B • S`, and
finite-dimensional coordinate helpers used in the examples of Sylvain Brochard, *Independent
sequences and freeness criteria* (`arXiv:2204.07006`).

## Main declarations

* `Papers.arxiv_2204_07006.augQuotHom`: augmentation $k[X_i] \⧸ I \to k$.
* `Papers.arxiv_2204_07006.isLocalRing_of_augSpan_pow_le`: local-ring instance on quotients
  $k[X_i] \⧸ I$ with $\mathfrak{m}^m \le I \le \mathfrak{m}$.
* `Papers.arxiv_2204_07006.quotientEquivPiOfMonomials`: explicit $k$-linear isomorphism
  $k[X_i] \⧸ I \simeq_k (Fin d \to k)$ determined by a finite basis of monomials.

## Source correspondence

Internal helper infrastructure for Section 4 (`Example 4.10` and `Example 4.15`,
`balanced.tex:930–943, 1082–1085`) of `arXiv:2204.07006`.

## Formalization Notes

None.
-/

public noncomputable section

open IsLocalRing
open scoped Pointwise

namespace Papers.arxiv_2204_07006

section AugPolyHelpers

/-- The homogeneous maximal ideal `(X_i)_i` in `MvPolynomial σ k`. -/
abbrev augSpan (σ : Type*) (k : Type*) [CommRing k] : Ideal (MvPolynomial σ k) :=
  Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k))

/-- `augSpan σ k` equals the kernel of `MvPolynomial.constantCoeff`. -/
theorem augSpan_eq_ker_constantCoeff (σ : Type*) (k : Type*) [CommRing k] :
    augSpan σ k = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ k →+* k) := by
  refine le_antisymm (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ by subst hi; simp [RingHom.mem_ker])
    fun f hf ↦ ?_
  rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq] at hf
  rw [f.as_sum]; refine sum_mem fun d hd ↦ ?_
  have hd0 : d ≠ 0 := fun h0 ↦ (MvPolynomial.mem_support_iff.mp hd) (h0 ▸ hf)
  obtain ⟨i, hi⟩ : ∃ i : σ, d i ≠ 0 := by by_contra! hall; exact hd0 (Finsupp.ext hall)
  have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have hmon : MvPolynomial.monomial d (f.coeff d) =
      MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hmon]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Membership in `augSpan σ k` is vanishing constant coefficient. -/
theorem mem_augSpan_iff {σ : Type*} {k : Type*} [CommRing k] (f : MvPolynomial σ k) :
    f ∈ augSpan σ k ↔ MvPolynomial.constantCoeff f = 0 := by
  rw [augSpan_eq_ker_constantCoeff, RingHom.mem_ker]

/-- Elements of `(augSpan σ k) ^ m` have vanishing coefficients in total degree `< m`. -/
theorem coeff_eq_zero_of_mem_augSpan_pow {σ : Type*} {m : ℕ} {k : Type*} [CommRing k]
    {f : MvPolynomial σ k} (hf : f ∈ augSpan σ k ^ m) {d : σ →₀ ℕ} (hd : d.degree < m) :
    f.coeff d = 0 := by
  classical
  induction m generalizing f d with
  | zero => omega
  | succ m ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun g hg h hh ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero])
    rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_eq : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, ← MvPolynomial.constantCoeff_eq, (mem_augSpan_iff h).mp hh, mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, x.2 j ≠ 0 := by by_contra! hall; exact hx2 (Finsupp.ext hall)
      have hdeg2 : x.2 j ≤ x.2.degree := Finset.single_le_sum (f := fun i ↦ x.2 i)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      have hdeg_sum : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx_eq]
      rw [ih hg (by omega), zero_mul]

/-- Every monomial of total degree at least `m` belongs to `augSpan σ k ^ m`. -/
theorem monomial_mem_augSpan_pow {σ : Type*} {m : ℕ} {k : Type*} [CommRing k]
    (d : σ →₀ ℕ) (hd : m ≤ d.degree) (c : k) : MvPolynomial.monomial d c ∈ augSpan σ k ^ m := by
  refine Ideal.pow_le_pow_right hd ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.degree]
  refine Ideal.mul_mem_left _ _ ?_
  have hprod : ∀ s : Finset σ,
      ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ k) ^ d i ∈ augSpan σ k ^ (∑ i ∈ s, d i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) _) ih
  exact hprod d.support

/-- Coefficient of `monomial d₀ 1 * f` at multi-index `d`. -/
theorem coeff_monomial_one_mul {σ : Type*} {k : Type*} [CommRing k]
    (d₀ d : σ →₀ ℕ) (f : MvPolynomial σ k) :
    (MvPolynomial.monomial d₀ 1 * f).coeff d = if d₀ ≤ d then f.coeff (d - d₀) else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]; split_ifs with hle
  · rw [Finset.sum_eq_single (d₀, d - d₀)
      (fun x hx hne ↦ by
        have hx1 : d₀ ≠ x.1 := fun h1 ↦ hne (Prod.ext h1.symm (by
          rw [← Finset.mem_antidiagonal.mp hx, ← h1, add_tsub_cancel_left]))
        rw [MvPolynomial.coeff_monomial, ite_eq_right hx1, zero_mul])
      (fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle))).elim),
      MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul]
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : d₀ ≠ x.1 := fun h1 ↦ hle (by
      rw [← Finset.mem_antidiagonal.mp hx, h1]; exact le_self_add)
    rw [MvPolynomial.coeff_monomial, ite_eq_right hx1, zero_mul]

/-- Multiples of `monomial e₀ 1` vanish at multi-indices `d` not bounded below by `e₀`. -/
theorem coeff_eq_zero_of_mem_span_monomial {σ : Type*} {k : Type*}
    [CommRing k] {e₀ d : σ →₀ ℕ} {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span {MvPolynomial.monomial e₀ (1 : k)}) (hnot : ¬ e₀ ≤ d) :
    f.coeff d = 0 := by
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [coeff_monomial_one_mul, ite_eq_right hnot]

/-- Augmentation $k[X_i] \⧸ I \to k$ induced by evaluation at $0$ when `I ≤ augSpan σ k`. -/
@[expose] def augQuotHom {σ : Type*} {k : Type*} [CommRing k] {I : Ideal (MvPolynomial σ k)}
    (hI : I ≤ augSpan σ k) : (MvPolynomial σ k ⧸ I) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval (0 : σ → k)) fun f hf ↦ by
    change MvPolynomial.aeval (0 : σ → k) f = 0; rw [MvPolynomial.aeval_zero]
    exact (mem_augSpan_iff f).mp (hI hf)

/-- Evaluation of `augQuotHom` on a quotient class gives its constant coefficient. -/
theorem augQuotHom_mk {σ : Type*} {k : Type*} [CommRing k] {I : Ideal (MvPolynomial σ k)}
    (hI : I ≤ augSpan σ k) (f : MvPolynomial σ k) :
    augQuotHom hI (Ideal.Quotient.mk I f) = MvPolynomial.constantCoeff f := by
  change MvPolynomial.aeval (0 : σ → k) f = _; rw [MvPolynomial.aeval_zero]; rfl

/-- If `augSpan σ k ^ m ≤ I ≤ augSpan σ k` over a field `k`, then `MvPolynomial σ k ⧸ I` is
local. -/
theorem isLocalRing_of_augSpan_pow_le {σ : Type*} {m : ℕ} {k : Type*} [Field k]
    {I : Ideal (MvPolynomial σ k)} (hI : I ≤ augSpan σ k) (hpow : augSpan σ k ^ m ≤ I) :
    IsLocalRing (MvPolynomial σ k ⧸ I) := by
  let R := MvPolynomial σ k ⧸ I
  have : Nontrivial R := ⟨1, 0, fun h ↦ one_ne_zero
    ((map_one (augQuotHom hI)).symm.trans ((congrArg (augQuotHom hI) h).trans (map_zero _)))⟩
  have hnil (r : R) (hr : augQuotHom hI r = 0) : IsNilpotent r := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [augQuotHom_mk, ← mem_augSpan_iff] at hr
    refine ⟨m, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hpow (Ideal.pow_mem_pow hr m)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases ha : augQuotHom hI a = 0
  · exact Or.inr (hnil a ha).isUnit_one_sub
  · refine Or.inl (isUnit_of_mul_isUnit_right (x := algebraMap k R (augQuotHom hI a)⁻¹) ?_)
    have hu0 : augQuotHom hI (1 - algebraMap k R (augQuotHom hI a)⁻¹ * a) = 0 := by
      rw [map_sub, map_one, map_mul, (augQuotHom hI).commutes]
      change 1 - (augQuotHom hI a)⁻¹ * augQuotHom hI a = 0; rw [inv_mul_cancel₀ ha, sub_self]
    simpa [sub_sub_cancel] using (hnil _ hu0).isUnit_one_sub

/-- The maximal ideal of `MvPolynomial σ k ⧸ I` equals `RingHom.ker (augQuotHom hI).toRingHom`. -/
theorem maximalIdeal_eq_ker_augQuotHom {σ : Type*} {k : Type*} [Field k]
    {I : Ideal (MvPolynomial σ k)} (hI : I ≤ augSpan σ k) [IsLocalRing (MvPolynomial σ k ⧸ I)] :
    maximalIdeal (MvPolynomial σ k ⧸ I) = RingHom.ker (augQuotHom hI).toRingHom :=
  (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨algebraMap k _ c, (augQuotHom hI).commutes c⟩)).symm

/-- The maximal ideal of `MvPolynomial σ k ⧸ I` equals `(augSpan σ k).map (Ideal.Quotient.mk I)`. -/
theorem maximalIdeal_eq_map_augSpan {σ : Type*} {k : Type*} [Field k]
    {I : Ideal (MvPolynomial σ k)} (hI : I ≤ augSpan σ k) [IsLocalRing (MvPolynomial σ k ⧸ I)] :
    maximalIdeal (MvPolynomial σ k ⧸ I) = (augSpan σ k).map (Ideal.Quotient.mk I) := by
  rw [maximalIdeal_eq_ker_augQuotHom hI]; ext r
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, augQuotHom_mk,
    ← mem_augSpan_iff, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, hg, hgf⟩ ↦ by
    simpa using add_mem (hI (Ideal.Quotient.eq.mp hgf.symm)) hg⟩

/-- A `k`-algebra morphism `φ : k[X]⧸I₁ →ₐ[k] k[Y]⧸I₂` mapping variables into the maximal ideal is
a local homomorphism. -/
theorem isLocalHom_of_augQuotHom_comp {σ₁ σ₂ : Type*} {k : Type*} [Field k]
    {I₁ : Ideal (MvPolynomial σ₁ k)} {I₂ : Ideal (MvPolynomial σ₂ k)}
    (hI₁ : I₁ ≤ augSpan σ₁ k) (hI₂ : I₂ ≤ augSpan σ₂ k)
    [IsLocalRing (MvPolynomial σ₁ k ⧸ I₁)] [IsLocalRing (MvPolynomial σ₂ k ⧸ I₂)]
    (φ : (MvPolynomial σ₁ k ⧸ I₁) →ₐ[k] (MvPolynomial σ₂ k ⧸ I₂))
    (hX : ∀ i : σ₁,
      φ (Ideal.Quotient.mk I₁ (MvPolynomial.X i)) ∈ maximalIdeal (MvPolynomial σ₂ k ⧸ I₂)) :
    IsLocalHom φ.toRingHom := by
  have hcomp : (augQuotHom hI₂).comp φ = augQuotHom hI₁ := by
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
    have hi := hX i; rw [maximalIdeal_eq_ker_augQuotHom hI₂, RingHom.mem_ker] at hi
    simpa [augQuotHom_mk] using hi
  refine ⟨fun r hr ↦ ?_⟩; by_contra hnot
  have hmem₁ : r ∈ maximalIdeal _ := by rwa [mem_maximalIdeal, mem_nonunits_iff]
  rw [maximalIdeal_eq_ker_augQuotHom hI₁, RingHom.mem_ker] at hmem₁
  have hmem₂ : φ.toRingHom r ∈ maximalIdeal _ := by
    rw [maximalIdeal_eq_ker_augQuotHom hI₂, RingHom.mem_ker]
    exact (AlgHom.congr_fun hcomp r).trans hmem₁
  exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hmem₂)) hr

/-- Scalar tower `IsScalarTower k A B` induced by a `k`-algebra map `A →ₐ[k] B`. -/
theorem isScalarTower_of_algHom {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] (φ : A →ₐ[k] B)
    (hφ : algebraMap A B = φ.toRingHom) : IsScalarTower k A B :=
  ⟨fun c a b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
      mul_assoc, hφ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φ.commutes]⟩

/-- Explicit `k`-linear equivalence `(MvPolynomial σ k ⧸ I) ≃ₗ[k] (Fin d → k)` from a finite
complement set of monomials `mon : Fin d → (σ →₀ ℕ)`. -/
@[expose] def quotientEquivPiOfMonomials {σ : Type*} [DecidableEq σ] {d : ℕ} {k : Type*} [Field k]
    (I : Ideal (MvPolynomial σ k)) (mon : Fin d → (σ →₀ ℕ)) (hmon_inj : Function.Injective mon)
    (hvanish : ∀ f ∈ I, ∀ j : Fin d, f.coeff (mon j) = 0)
    (hspan : ∀ e : σ →₀ ℕ, e ∉ Set.range mon → MvPolynomial.monomial e 1 ∈ I) :
    (MvPolynomial σ k ⧸ I) ≃ₗ[k] (Fin d → k) :=
  let raw : MvPolynomial σ k →ₗ[k] (Fin d → k) := LinearMap.pi fun j ↦ MvPolynomial.lcoeff k (mon j)
  let toFun : (MvPolynomial σ k ⧸ I) →ₗ[k] (Fin d → k) :=
    ((I.restrictScalars k).liftQ raw fun f hf ↦ by ext j; exact hvanish f hf j) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  let invFun : (Fin d → k) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
    Fintype.linearCombination k fun j ↦ Ideal.Quotient.mk I (MvPolynomial.monomial (mon j) 1)
  LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun v ↦ by
      ext j
      change (toFun (∑ i : Fin d, v i • Ideal.Quotient.mk I (MvPolynomial.monomial (mon i) 1))) j =
        v j
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change v i * (MvPolynomial.monomial (mon i) (1 : k)).coeff (mon j) = 0
          rw [MvPolynomial.coeff_monomial, ite_eq_right (hmon_inj.ne hij), mul_zero])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim), map_smul, Pi.smul_apply, smul_eq_mul]
      change v j * (MvPolynomial.monomial (mon j) (1 : k)).coeff (mon j) = v j
      rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one])
    (LinearMap.ext fun r ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      change ∑ j : Fin d, f.coeff (mon j) •
        Ideal.Quotient.mk I (MvPolynomial.monomial (mon j) 1) = Ideal.Quotient.mk I f
      conv_rhs => rw [f.as_sum]
      rw [map_sum]; symm
      rw [← Finset.sum_subset (s₁ := f.support ∩ Finset.univ.image mon) Finset.inter_subset_left
        (fun x hx_sup hx_int ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
          have hx_not : x ∉ Set.range mon := fun ⟨j, hj⟩ ↦ hx_int (Finset.mem_inter.mpr
            ⟨hx_sup, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩⟩)
          have hmul : MvPolynomial.C (f.coeff x) * MvPolynomial.monomial x 1 =
              MvPolynomial.monomial x (f.coeff x) := by rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [← hmul]; exact I.mul_mem_left _ (hspan x hx_not))),
        Finset.sum_subset Finset.inter_subset_right (fun x _ hx ↦ by
          rw [Finset.mem_inter, not_and] at hx
          rw [MvPolynomial.notMem_support_iff.mp (fun hs ↦ hx hs (by simp_all)), map_zero,
            map_zero]),
        Finset.sum_image (fun _ _ _ _ hij ↦ hmon_inj hij)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (Ideal.Quotient.mkₐ k I) (MvPolynomial.monomial (mon j) (f.coeff (mon j))) =
        f.coeff (mon j) • (Ideal.Quotient.mkₐ k I) (MvPolynomial.monomial (mon j) 1)
      rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one])

/-- Coordinate evaluation of `quotientEquivPiOfMonomials` on a quotient class. -/
theorem quotientEquivPi_apply_mk {σ : Type*} [DecidableEq σ] {d : ℕ} {k : Type*} [Field k]
    (I : Ideal (MvPolynomial σ k)) (mon : Fin d → (σ →₀ ℕ)) (hmon_inj : Function.Injective mon)
    (hvanish : ∀ f ∈ I, ∀ j : Fin d, f.coeff (mon j) = 0)
    (hspan : ∀ e : σ →₀ ℕ, e ∉ Set.range mon → MvPolynomial.monomial e 1 ∈ I)
    (f : MvPolynomial σ k) (j : Fin d) :
    quotientEquivPiOfMonomials I mon hmon_inj hvanish hspan (Ideal.Quotient.mk I f) j =
      f.coeff (mon j) := rfl

/-- Image of standard basis vectors under `(quotientEquivPiOfMonomials ...).symm`. -/
theorem quotientEquivPi_symm_single {σ : Type*} [DecidableEq σ] {d : ℕ} {k : Type*}
    [Field k] (I : Ideal (MvPolynomial σ k)) (mon : Fin d → (σ →₀ ℕ))
    (hmon_inj : Function.Injective mon) (hvanish : ∀ f ∈ I, ∀ j : Fin d, f.coeff (mon j) = 0)
    (hspan : ∀ e : σ →₀ ℕ, e ∉ Set.range mon → MvPolynomial.monomial e 1 ∈ I) (j : Fin d) :
    (quotientEquivPiOfMonomials I mon hmon_inj hvanish hspan).symm (Pi.single j 1) =
      Ideal.Quotient.mk I (MvPolynomial.monomial (mon j) 1) := by
  let v : Fin d → k := Pi.single j 1; change ∑ i : Fin d, v i • _ = _
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [v, Pi.single_eq_of_ne hij])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [v]

/-- Dimension of a subspace `S` spanned by a subset `idx` of coordinates under `eV`. -/
theorem finrank_submodule_of_coords {V : Type*} [AddCommGroup V] {k : Type*} [Field k]
    [Module k V] {d s : ℕ} (eV : V ≃ₗ[k] (Fin d → k)) (S : Submodule k V) (idx : Fin s → Fin d)
    (hidx_inj : Function.Injective idx) (hmem : ∀ j : Fin s, eV.symm (Pi.single (idx j) 1) ∈ S)
    (hzero : ∀ x ∈ S, ∀ l : Fin d, l ∉ Set.range idx → eV x l = 0) : Module.finrank k S = s := by
  let toFun : S →ₗ[k] (Fin s → k) :=
    { toFun := fun x j ↦ eV x.1 (idx j), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  let invFun : (Fin s → k) →ₗ[k] S :=
    { toFun := fun w ↦ ⟨∑ j : Fin s, w j • eV.symm (Pi.single (idx j) 1),
        sum_mem fun j _ ↦ S.smul_mem _ (hmem j)⟩,
      map_add' := fun _ _ ↦ by ext1; simp [add_smul, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by ext1; simp [Finset.smul_sum, mul_smul] }
  refine (LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext fun w ↦ ?_)
    (LinearMap.ext fun x ↦ ?_)).finrank_eq.trans (Module.finrank_fin_fun k)
  · ext j; simp only [toFun, invFun, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne (hidx_inj.ne hij.symm)])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
  · ext1; apply eV.injective; ext l
    simp only [toFun, invFun, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hl : l ∈ Set.range idx
    · obtain ⟨j, rfl⟩ := hl
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne (hidx_inj.ne hij.symm)])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
    · rw [hzero x.1 x.2 l hl, Finset.sum_eq_zero]
      intro j _; simp [Pi.single_eq_of_ne (fun h ↦ hl ⟨j, h.symm⟩ : l ≠ idx j)]

/-- Over an augmented local $k$-algebra `MvPolynomial σ k ⧸ I` with residue field `k`,
`S.spanFinrank + finrank k (𝔪 • S) = finrank k S`. -/
theorem spanFinrank_add_finrank_maximalIdeal_smul {σ : Type*} {k : Type*} [Field k]
    {I : Ideal (MvPolynomial σ k)} (hI : I ≤ augSpan σ k) [IsLocalRing (MvPolynomial σ k ⧸ I)]
    {N : Type*} [AddCommGroup N] [Module (MvPolynomial σ k ⧸ I) N] [Module k N]
    [IsScalarTower k (MvPolynomial σ k ⧸ I) N] [FiniteDimensional k N]
    (S : Submodule (MvPolynomial σ k ⧸ I) N) :
    S.spanFinrank +
        Module.finrank k ((maximalIdeal (MvPolynomial σ k ⧸ I) • S).restrictScalars k) =
      Module.finrank k (S.restrictScalars k) := by
  let R := MvPolynomial σ k ⧸ I
  have : FiniteDimensional k S :=
    FiniteDimensional.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite k R S
  rw [IsLocalRing.spanFinrank_eq_finrank_quotient S (Module.Finite.iff_fg.mp inferInstance)]
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  let Q := S ⧸ (maximalIdeal R • (⊤ : Submodule R S))
  have hker_aug := maximalIdeal_eq_ker_augQuotHom hI
  let eRes : (R ⧸ maximalIdeal R) ≃ₗ[k] k := LinearEquiv.ofLinearMap
    ((((maximalIdeal R).restrictScalars k).liftQ (augQuotHom hI).toLinearMap (fun r hr ↦ by
      have hr' : r ∈ maximalIdeal R := hr; rwa [hker_aug, RingHom.mem_ker] at hr')) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k (maximalIdeal R)).symm.toLinearMap)
    (Algebra.linearMap k (R ⧸ maximalIdeal R)) (LinearMap.ext fun c ↦ (augQuotHom hI).commutes c)
    (LinearMap.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (maximalIdeal R) (algebraMap k R (augQuotHom hI r)) =
        Ideal.Quotient.mk (maximalIdeal R) r
      rw [Ideal.Quotient.eq, hker_aug, RingHom.mem_ker]; simp)
  have hmul := Module.finrank_mul_finrank k (R ⧸ maximalIdeal R) Q
  rw [eRes.finrank_eq, Module.finrank_self, one_mul] at hmul
  change Module.finrank (R ⧸ maximalIdeal R) Q +
    Module.finrank k ((maximalIdeal R • S).restrictScalars k) = Module.finrank k S
  rw [hmul]
  let M_sub : Submodule k S := (maximalIdeal R • (⊤ : Submodule R S)).restrictScalars k
  have hquot : Module.finrank k Q + Module.finrank k M_sub = Module.finrank k S :=
    Submodule.finrank_quotient_add_finrank M_sub
  have hmap : Submodule.map (S.subtype.restrictScalars k) M_sub =
      (maximalIdeal R • S).restrictScalars k := by
    ext x; rw [Submodule.mem_map]
    change (∃ y : S, y ∈ maximalIdeal R • (⊤ : Submodule R S) ∧ S.subtype y = x) ↔
      x ∈ maximalIdeal R • S
    rw [← Submodule.mem_map, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  have heq_sub : Module.finrank k M_sub =
      Module.finrank k ((maximalIdeal R • S).restrictScalars k) := by
    rw [← hmap]; exact (Submodule.equivMapOfInjective _ Subtype.val_injective M_sub).finrank_eq
  omega

/-- Restriction of `(I.map (algebraMap A B) • ⊤)` to `A` equals `I • ⊤`. -/
theorem map_algebraMap_smul_top {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] (I : Ideal A) :
    (I.map (algebraMap A B) • (⊤ : Submodule B M)).restrictScalars A = I • (⊤ : Submodule A M) := by
  ext m; change m ∈ I.map (algebraMap A B) • (⊤ : Submodule B M) ↔ m ∈ I • (⊤ : Submodule A M)
  refine ⟨fun hm ↦ Submodule.smul_induction_on hm (fun b hb x _ ↦
    Submodule.span_induction (p := fun b _ ↦ ∀ y : M, b • y ∈ I • (⊤ : Submodule A M))
      (by rintro _ ⟨a, ha, rfl⟩ y; rw [algebraMap_smul]; exact Submodule.smul_mem_smul ha trivial)
      (fun y ↦ by simp) (fun _ _ _ _ h₁ h₂ y ↦ by rw [add_smul]; exact add_mem (h₁ y) (h₂ y))
      (fun c z _ hz y ↦ by change (c * z) • y ∈ _; rw [mul_comm, mul_smul]; exact hz (c • y)) hb x)
    (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂),
    fun hm ↦ Submodule.smul_induction_on hm (fun a ha x _ ↦ by
      rw [← algebraMap_smul B a x]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial)
    (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)⟩

/-- Componentwise characterization of `I • (⊤ : Submodule R (Fin d → R))`. -/
theorem mem_ideal_smul_top_pi_iff {R : Type*} [CommRing R] {d : ℕ} (I : Ideal R)
    (v : Fin d → R) : v ∈ I • (⊤ : Submodule R (Fin d → R)) ↔ ∀ i : Fin d, v i ∈ I := by
  refine ⟨fun hv ↦ Submodule.smul_induction_on hv (fun r hr w _ i ↦ I.mul_mem_right (w i) hr)
    (fun _ _ h₁ h₂ i ↦ add_mem (h₁ i) (h₂ i)), fun hv ↦ ?_⟩
  have hsum : v = ∑ i : Fin d, v i • Pi.single i 1 := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
  rw [hsum]; exact sum_mem fun i _ ↦ Submodule.smul_mem_smul (hv i) trivial

/-- A linear map `V →ₗ[k] (Fin m → k)` hitting every standard basis vector is surjective. -/
theorem surjective_of_basis_images {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m : ℕ} (f : V →ₗ[k] (Fin m → k)) {x : Fin m → V}
    (hx : ∀ i : Fin m, f (x i) = Pi.single i 1) : Function.Surjective f := fun w ↦ by
  refine ⟨∑ i : Fin m, w i • x i, ?_⟩; ext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j
    (fun i _ hij ↦ by simp [hx, Pi.single_eq_of_ne hij.symm])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [hx]

/-- Decomposition of a multi-index on `Fin 2`. -/
theorem finsupp_fin_two_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp

/-- Degree formula on `Fin 2`. -/
theorem degree_fin_two (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  conv_lhs => rw [finsupp_fin_two_eq e]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- Decomposition of a multi-index on `Fin 3`. -/
theorem finsupp_fin_three_eq (e : Fin 3 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) := by
  ext i; fin_cases i <;> simp

/-- Degree formula on `Fin 3`. -/
theorem degree_fin_three (e : Fin 3 →₀ ℕ) : e.degree = e 0 + e 1 + e 2 := by
  conv_lhs => rw [finsupp_fin_three_eq e]
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]

end AugPolyHelpers

end Papers.arxiv_2204_07006
