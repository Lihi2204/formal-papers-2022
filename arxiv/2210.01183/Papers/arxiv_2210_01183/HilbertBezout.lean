module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2210_01183.AffineVariety
public import Papers.arxiv_2210_01183.HilbertPolynomial

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Homogenization, Projective Degree, and Bézout's Hypersurface Inequality

Develops ideal homogenization $I^{\mathrm{hom}} \subseteq K[x_0, \dots, x_n]$, proves the Krull
dimension shift $\dim(K[x_0, \dots, x_n] / P^{\mathrm{hom}}) = \dim(K[x_1, \dots, x_n] / P) + 1$,
defines projective degree `projDeg`, and establishes Bézout's hypersurface inequality.

## Main definitions

* `Papers.arxiv_2210_01183.dehom`: dehomogenization $K[x_0, \dots, x_n] \to_K K[x_1, \dots, x_n]$.
* `Papers.arxiv_2210_01183.homogenizePoly`: homogenization of a polynomial.
* `Papers.arxiv_2210_01183.homogenizeIdeal`: homogenization $I^{\mathrm{hom}}$ of an ideal.
* `Papers.arxiv_2210_01183.projDeg`: projective degree of an affine variety.

## Main results

* `Papers.arxiv_2210_01183.ringKrullDim_homogenizeIdeal`: dimension shift under homogenization.
* `Papers.arxiv_2210_01183.bezout_hypersurface`: Bézout's hypersurface degree inequality.
* `Papers.arxiv_2210_01183.projDeg_univ`: $\deg(\mathbb{A}^n_K) = 1$.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Part 4: Homogenization, projective degree, and Bézout's hypersurface inequality -/

section HomogenizationAndBezout

/-- Dehomogenization `K[Option (Fin n)] →ₐ[K] K[Fin n]` setting `X none ↦ 1` and
`X (some i) ↦ X i`. -/
noncomputable def dehom {n : ℕ} {K : Type*} [CommRing K] :
    MvPolynomial (Option (Fin n)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Option.elim' 1 MvPolynomial.X)

/-- Homogenization of a polynomial `f ∈ K[Fin n]` into `K[Option (Fin n)]` of degree
`f.totalDegree`. -/
noncomputable def homogenizePoly {n : ℕ} {K : Type*} [CommRing K] (f : MvPolynomial (Fin n) K) :
    MvPolynomial (Option (Fin n)) K :=
  ∑ d ∈ Finset.range (f.totalDegree + 1),
    MvPolynomial.X none ^ (f.totalDegree - d) *
      MvPolynomial.rename some (MvPolynomial.homogeneousComponent d f)

private lemma degree_eq_of_isHomogeneous {σ K : Type*} [CommRing K]
    {F : MvPolynomial σ K} {D : ℕ} (hF : F.IsHomogeneous D) {m : σ →₀ ℕ} (hm : m ∈ F.support) :
    m.degree = D := by
  have h := hF (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h

private lemma homogenizePoly_isHomogeneous {n : ℕ} {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin n) K) : (homogenizePoly f).IsHomogeneous f.totalDegree := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hd' : d ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h1 : (MvPolynomial.X (R := K) (none : Option (Fin n)) ^ (f.totalDegree - d)).IsHomogeneous
      (f.totalDegree - d) := MvPolynomial.isHomogeneous_X_pow none _
  have h2 : (MvPolynomial.rename some (MvPolynomial.homogeneousComponent d f)).IsHomogeneous d :=
    (MvPolynomial.homogeneousComponent_isHomogeneous d f).rename_isHomogeneous
  simpa only [Nat.sub_add_cancel hd'] using h1.mul h2

private lemma dehom_rename_some {n : ℕ} {K : Type*} [CommRing K] (f : MvPolynomial (Fin n) K) :
    dehom (MvPolynomial.rename some f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dehom]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, ha, MvPolynomial.rename_X]; simp [dehom]

private lemma dehom_homogenizePoly {n : ℕ} {K : Type*} [CommRing K] (f : MvPolynomial (Fin n) K) :
    dehom (homogenizePoly f) = f := by
  simp only [homogenizePoly, map_sum, map_mul, map_pow, dehom_rename_some]
  have hX :
      dehom (MvPolynomial.X (none : Option (Fin n)) : MvPolynomial (Option (Fin n)) K) = 1 := by
    simp [dehom]
  simp only [hX, one_pow, one_mul, MvPolynomial.sum_homogeneousComponent]

private lemma eq_X_none_pow_mul_homogenizePoly {n : ℕ} {K : Type*} [CommRing K]
    {F : MvPolynomial (Option (Fin n)) K} {D : ℕ} (hF : F.IsHomogeneous D) :
    (dehom F).totalDegree ≤ D ∧
      F = MvPolynomial.X none ^ (D - (dehom F).totalDegree) * homogenizePoly (dehom F) := by
  classical
  -- Express `dehom (monomial m c)` as `monomial (m ∘ some) c`.
  let proj : (Option (Fin n) →₀ ℕ) →+ (Fin n →₀ ℕ) :=
    Finsupp.comapDomain.addMonoidHom (Option.some_injective (Fin n))
  have hdehom_mon (m : Option (Fin n) →₀ ℕ) (c : K) :
      dehom (MvPolynomial.monomial m c) = MvPolynomial.monomial (proj m) c := by
    rw [MvPolynomial.monomial_eq, map_mul, dehom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_finsuppProd, MvPolynomial.monomial_eq]
    congr 1
    simp only [map_pow, MvPolynomial.aeval_X, Finsupp.prod]
    have hsplit : m.support =
        (if m none = 0 then ∅ else {none}) ∪ (proj m).support.image some := by
      ext u
      cases u with
      | none =>
        simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image,
          Option.some_ne_none, and_false, exists_false, or_false]
        split_ifs with h0
        · simp [h0]
        · simp [h0]
      | some i =>
        simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image, Option.some.injEq,
          exists_eq_right, proj, Finsupp.comapDomain.addMonoidHom_apply, Finsupp.comapDomain_apply]
        split_ifs with h0
        · simp
        · simp
    rw [hsplit, Finset.prod_union (by
      rw [Finset.disjoint_left]
      intro u hu
      split_ifs at hu with h0
      · exact absurd hu (Finset.notMem_empty _)
      · rw [Finset.mem_singleton] at hu; subst hu
        simp)]
    have hleft : ∏ u ∈ (if m none = 0 then (∅ : Finset (Option (Fin n))) else {none}),
        Option.elim' (1 : MvPolynomial (Fin n) K) MvPolynomial.X u ^ m u = 1 := by
      split_ifs <;> simp
    rw [hleft, one_mul, Finset.prod_image (fun a _ b _ h ↦ Option.some_injective _ h)]
    refine Finset.prod_congr rfl fun i _ ↦ rfl
  have hdeg_proj (m : Option (Fin n) →₀ ℕ) : m.degree = m none + (proj m).degree := by
    simp only [Finsupp.degree_apply]
    have hsplit : m.support =
        (if m none = 0 then ∅ else {none}) ∪ (proj m).support.image some := by
      ext u
      cases u with
      | none =>
        simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image,
          Option.some_ne_none, and_false, exists_false, or_false]
        split_ifs with h0 <;> simp [h0]
      | some i =>
        simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image, Option.some.injEq,
          exists_eq_right, proj, Finsupp.comapDomain.addMonoidHom_apply, Finsupp.comapDomain_apply]
        split_ifs with h0 <;> simp
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro u hu
      split_ifs at hu with h0
      · exact absurd hu (Finset.notMem_empty _)
      · rw [Finset.mem_singleton] at hu; subst hu; simp)]
    have hleft : ∑ u ∈ (if m none = 0 then (∅ : Finset (Option (Fin n))) else {none}), m u =
        m none := by
      split_ifs with h0
      · simp [h0]
      · simp
    rw [hleft, Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)]
    rfl
  have hcoeff_dehom (m : Option (Fin n) →₀ ℕ) (hm : m.degree = D) :
      (dehom F).coeff (proj m) = F.coeff m := by
    conv_lhs => rw [F.as_sum, map_sum]
    simp_rw [hdehom_mon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : m ∈ F.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hne
        refine ite_eq_right_iff.mpr fun hproj ↦ absurd ?_ hne
        have hdm' : m'.degree = D := degree_eq_of_isHomogeneous hF hm'
        ext u
        cases u with
        | none =>
          have h1 := hdeg_proj m
          have h2 := hdeg_proj m'
          rw [hm] at h1; rw [hdm', hproj] at h2
          omega
        | some i =>
          have := DFunLike.congr_fun hproj i
          exact this
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m' hm' ↦ ite_eq_right_iff.mpr fun hproj ↦ absurd ?_ hmem
      have hdm' : m'.degree = D := degree_eq_of_isHomogeneous hF hm'
      have heq : m' = m := by
        ext u
        cases u with
        | none =>
          have h1 := hdeg_proj m
          have h2 := hdeg_proj m'
          rw [hm] at h1; rw [hdm', hproj] at h2
          omega
        | some i => exact DFunLike.congr_fun hproj i
      exact heq ▸ hm'
  have htd_le : (dehom F).totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m' hm'
    rw [F.as_sum, map_sum] at hm'
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm') with ⟨m, hmF, hmin⟩
    rw [hdehom_mon] at hmin
    have hmeq : m' = proj m := by
      have h0 : MvPolynomial.monomial (proj m) (F.coeff m) ≠ 0 := fun h ↦ by
        simp [h] at hmin
      have := MvPolynomial.support_monomial_subset hmin
      exact Finset.mem_singleton.mp this
    rw [hmeq]
    have hdm : m.degree = D := degree_eq_of_isHomogeneous hF hmF
    have := hdeg_proj m
    change (proj m).degree ≤ D
    omega
  refine ⟨htd_le, ?_⟩
  -- Compare coefficients of both homogeneous degree-`D` polynomials at every `m`.
  have hRHS_hom : (MvPolynomial.X none ^ (D - (dehom F).totalDegree) *
      homogenizePoly (dehom F)).IsHomogeneous D := by
    have h1 := MvPolynomial.isHomogeneous_X_pow (R := K) (none : Option (Fin n))
      (D - (dehom F).totalDegree)
    have h2 := homogenizePoly_isHomogeneous (dehom F)
    simpa only [Nat.sub_add_cancel htd_le] using h1.mul h2
  ext m
  by_cases hm : m.degree = D
  · -- Compute RHS coeff at `m` by applying `dehom` to the RHS!
    have hRHS_dehom : dehom (MvPolynomial.X none ^ (D - (dehom F).totalDegree) *
        homogenizePoly (dehom F)) = dehom F := by
      rw [map_mul, map_pow, show dehom (MvPolynomial.X (none : Option (Fin n)) :
        MvPolynomial (Option (Fin n)) K) = 1 by simp [dehom], one_pow, one_mul,
        dehom_homogenizePoly]
    -- Apply the same `hcoeff_dehom` logic to `RHS`: `(dehom RHS).coeff (proj m) = RHS.coeff m`!
    have hcoeff_RHS : (dehom (MvPolynomial.X none ^ (D - (dehom F).totalDegree) *
        homogenizePoly (dehom F))).coeff (proj m) =
        (MvPolynomial.X none ^ (D - (dehom F).totalDegree) *
          homogenizePoly (dehom F)).coeff m := by
      set G := MvPolynomial.X none ^ (D - (dehom F).totalDegree) * homogenizePoly (dehom F)
      conv_lhs => rw [G.as_sum, map_sum]
      simp_rw [hdehom_mon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hmem : m ∈ G.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m' hm' hne
          refine ite_eq_right_iff.mpr fun hproj ↦ absurd ?_ hne
          have hdm' : m'.degree = D := degree_eq_of_isHomogeneous hRHS_hom hm'
          ext u
          cases u with
          | none =>
            have h1 := hdeg_proj m; have h2 := hdeg_proj m'
            rw [hm] at h1; rw [hdm', hproj] at h2; omega
          | some i => exact DFunLike.congr_fun hproj i
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun m' hm' ↦ ite_eq_right_iff.mpr fun hproj ↦ absurd ?_ hmem
        have hdm' : m'.degree = D := degree_eq_of_isHomogeneous hRHS_hom hm'
        have heq : m' = m := by
          ext u
          cases u with
          | none =>
            have h1 := hdeg_proj m; have h2 := hdeg_proj m'
            rw [hm] at h1; rw [hdm', hproj] at h2; omega
          | some i => exact DFunLike.congr_fun hproj i
        exact heq ▸ hm'
    rw [← hcoeff_RHS, hRHS_dehom, hcoeff_dehom m hm]
  · rw [hF.coeff_eq_zero hm, hRHS_hom.coeff_eq_zero hm]

/-- The **homogenization** $I^{\mathrm{hom}} \subseteq K[x_0, x_1, \dots, x_n]$ of an ideal
$I \subseteq K[x_1, \dots, x_n]$: $F \in I^{\mathrm{hom}}$ iff every homogeneous component of $F$
dehomogenizes into $I$. -/
noncomputable def homogenizeIdeal {n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Option (Fin n)) K) where
  carrier := {F | ∀ d : ℕ, dehom (MvPolynomial.homogeneousComponent d F) ∈ I}
  zero_mem' d := by simp
  add_mem' {F G} hF hG d := by
    rw [map_add, map_add]
    exact Ideal.add_mem I (hF d) (hG d)
  smul_mem' H F hF d := by
    change dehom (MvPolynomial.homogeneousComponent d (H * F)) ∈ I
    rw [← MvPolynomial.sum_homogeneousComponent (φ := H),
      ← MvPolynomial.sum_homogeneousComponent (φ := F), Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    refine Ideal.sum_mem I fun i _ ↦ Ideal.sum_mem I fun j _ ↦ ?_
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous i H).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j F))]
    split_ifs
    · rw [map_mul]
      exact Ideal.mul_mem_left I _ (hF j)
    · rw [map_zero]; exact Ideal.zero_mem I

private lemma mem_homogenizeIdeal_iff {n : ℕ} {K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial (Fin n) K)} {F : MvPolynomial (Option (Fin n)) K} :
    F ∈ homogenizeIdeal I ↔ ∀ d : ℕ, dehom (MvPolynomial.homogeneousComponent d F) ∈ I :=
  Iff.rfl

private lemma isHomogIdeal_homogenizeIdeal {n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (MvPolynomial (Fin n) K)) : IsHomogIdeal (homogenizeIdeal I) := by
  rw [isHomogIdeal_iff]
  intro F hF k d
  rw [MvPolynomial.homogeneousComponent_of_mem
    (MvPolynomial.homogeneousComponent_isHomogeneous k F)]
  split_ifs with h
  · exact h ▸ hF k
  · rw [map_zero]; exact Ideal.zero_mem I

private lemma homogenizePoly_mem_homogenizeIdeal {n : ℕ} {K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial (Fin n) K)} {f : MvPolynomial (Fin n) K} (hf : f ∈ I) :
    homogenizePoly f ∈ homogenizeIdeal I := by
  intro d
  rw [MvPolynomial.homogeneousComponent_of_mem (homogenizePoly_isHomogeneous f)]
  split_ifs
  · rwa [dehom_homogenizePoly]
  · rw [map_zero]; exact Ideal.zero_mem I

private lemma homogenizeIdeal_mono {n : ℕ} {K : Type*} [CommRing K]
    {I J : Ideal (MvPolynomial (Fin n) K)} (h : I ≤ J) :
    homogenizeIdeal I ≤ homogenizeIdeal J := fun _ hF d ↦ h (hF d)

private lemma homogenizeIdeal_injective {n : ℕ} {K : Type*} [CommRing K] :
    Function.Injective (homogenizeIdeal (n := n) (K := K)) := by
  intro I J hIJ
  ext f
  constructor
  · intro hf
    have hmem : homogenizePoly f ∈ homogenizeIdeal J := hIJ ▸ homogenizePoly_mem_homogenizeIdeal hf
    have hcomp := hmem f.totalDegree
    rw [MvPolynomial.homogeneousComponent_eq_self (homogenizePoly_isHomogeneous f),
      dehom_homogenizePoly] at hcomp
    exact hcomp
  · intro hf
    have hmem : homogenizePoly f ∈ homogenizeIdeal I :=
      hIJ.symm ▸ homogenizePoly_mem_homogenizeIdeal hf
    have hcomp := hmem f.totalDegree
    rw [MvPolynomial.homogeneousComponent_eq_self (homogenizePoly_isHomogeneous f),
      dehom_homogenizePoly] at hcomp
    exact hcomp

private lemma homogenizeIdeal_bot {n : ℕ} {K : Type*} [CommRing K] :
    homogenizeIdeal (⊥ : Ideal (MvPolynomial (Fin n) K)) = ⊥ := by
  ext F
  simp only [mem_homogenizeIdeal_iff, Ideal.mem_bot]
  constructor
  · intro hF
    rw [← MvPolynomial.sum_homogeneousComponent (φ := F)]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have h0 := hF d
    have hdecomp := (eq_X_none_pow_mul_homogenizePoly
      (MvPolynomial.homogeneousComponent_isHomogeneous d F)).2
    rw [h0, show homogenizePoly (0 : MvPolynomial (Fin n) K) = 0 by simp [homogenizePoly],
      mul_zero] at hdecomp
    exact hdecomp
  · intro h0 d; rw [h0, map_zero, map_zero]

private lemma X_none_notMem_homogenizeIdeal {n : ℕ} {K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial (Fin n) K)} (hne : I ≠ ⊤) :
    MvPolynomial.X (none : Option (Fin n)) ∉ homogenizeIdeal I := by
  intro hmem
  have h1 := hmem 1
  rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X K none)] at h1
  have hde :
      dehom (MvPolynomial.X (none : Option (Fin n)) : MvPolynomial (Option (Fin n)) K) = 1 := by
    simp [dehom]
  rw [hde] at h1
  exact hne (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

private lemma isPrime_homogenizeIdeal {n : ℕ} {K : Type*} [CommRing K]
    {P : Ideal (MvPolynomial (Fin n) K)} [P.IsPrime] : (homogenizeIdeal P).IsPrime := by
  refine isPrime_of_isHomogIdeal_of_homog_mul (isHomogIdeal_homogenizeIdeal P) ?_ ?_
  · intro htop
    exact X_none_notMem_homogenizeIdeal ‹P.IsPrime›.ne_top (htop ▸ trivial)
  · intro u v du dv hu hv huv
    have h1 := huv (du + dv)
    rw [MvPolynomial.homogeneousComponent_eq_self (hu.mul hv), map_mul] at h1
    rcases ‹P.IsPrime›.mem_or_mem h1 with hdu | hdv
    · left
      intro d
      rw [MvPolynomial.homogeneousComponent_of_mem hu]
      split_ifs
      · exact hdu
      · rw [map_zero]; exact Ideal.zero_mem P
    · right
      intro d
      rw [MvPolynomial.homogeneousComponent_of_mem hv]
      split_ifs
      · exact hdv
      · rw [map_zero]; exact Ideal.zero_mem P

/-- **Krull dimension shift under homogenization**: for every prime ideal
$P \subseteq K[x_1,\dots,x_n]$,
$\dim(K[x_0, x_1, \dots, x_n] / P^{\mathrm{hom}}) = \dim(K[x_1, \dots, x_n] / P) + 1$. -/
theorem ringKrullDim_homogenizeIdeal {n : ℕ} {K : Type*} [Field K]
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] :
    ringKrullDim (MvPolynomial (Option (Fin n)) K ⧸ homogenizeIdeal P) =
      ringKrullDim (MvPolynomial (Fin n) K ⧸ P) + 1 := by
  have : (homogenizeIdeal P).IsPrime := isPrime_homogenizeIdeal
  let A := MvPolynomial (Fin n) K ⧸ P
  let B := MvPolynomial (Option (Fin n)) K ⧸ homogenizeIdeal P
  have : IsDomain A := Ideal.Quotient.isDomain P
  have : IsDomain B := Ideal.Quotient.isDomain (homogenizeIdeal P)
  have : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K B := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K (homogenizeIdeal P)) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : Algebra.FiniteType K (Polynomial A) := by
    have hftA : Algebra.FiniteType A (Polynomial A) := by
      refine ⟨⟨{Polynomial.X}, ?_⟩⟩
      suffices ∀ p : Polynomial A,
          p ∈ Algebra.adjoin A (({Polynomial.X} : Finset (Polynomial A)) : Set (Polynomial A)) by
        exact eq_top_iff.mpr fun p _ ↦ this p
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) k)
    exact Algebra.FiniteType.trans (R := K) (S := A) (A := Polynomial A) inferInstance hftA
  -- Homomorphism `φ : K[Option (Fin n)] →ₐ[K] A[T]` sending `X none ↦ T`, `X (some i) ↦ x_i * T`.
  let φ : MvPolynomial (Option (Fin n)) K →ₐ[K] Polynomial A :=
    MvPolynomial.aeval (Option.elim' Polynomial.X fun i ↦
      Polynomial.C (Ideal.Quotient.mk P (MvPolynomial.X i)) * Polynomial.X)
  have hφ_hom {F : MvPolynomial (Option (Fin n)) K} {d : ℕ} (hF : F.IsHomogeneous d) :
      φ F = Polynomial.C (Ideal.Quotient.mk P (dehom F)) * Polynomial.X ^ d := by
    rw [F.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdm : m.degree = d := degree_eq_of_isHomogeneous hF hm
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
      ← MvPolynomial.algebraMap_eq, φ.commutes, dehom.commutes, MvPolynomial.algebraMap_eq]
    have hC : algebraMap K (Polynomial A) (F.coeff m) =
        Polynomial.C (Ideal.Quotient.mk P (MvPolynomial.C (F.coeff m))) := by
      rw [IsScalarTower.algebraMap_apply K A (Polynomial A), Polynomial.algebraMap_eq,
        ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
    rw [hC, map_finsuppProd, map_finsuppProd, map_finsuppProd, map_finsuppProd]
    have hprod : (m.prod fun u k ↦ φ (MvPolynomial.X u) ^ k) =
        Polynomial.C (m.prod fun u k ↦ Ideal.Quotient.mk P (dehom (MvPolynomial.X u)) ^ k) *
          Polynomial.X ^ m.degree := by
      simp only [Finsupp.prod, Finsupp.degree_apply, map_prod, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      cases u with
      | none => simp [φ, dehom]
      | some i => simp [φ, dehom, mul_pow]
    simp_rw [map_pow]
    rw [hprod, hdm, map_finsuppProd]
    simp_rw [map_pow]
    ring
  have hφ_coeff (F : MvPolynomial (Option (Fin n)) K) (d : ℕ) :
      (φ F).coeff d = Ideal.Quotient.mk P (dehom (MvPolynomial.homogeneousComponent d F)) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := F), map_sum]
    rw [show (∑ x ∈ Finset.range (F.totalDegree + 1),
        φ (MvPolynomial.homogeneousComponent x F)).coeff d =
      ∑ x ∈ Finset.range (F.totalDegree + 1),
        (φ (MvPolynomial.homogeneousComponent x F)).coeff d from
        map_sum (Polynomial.lcoeff A d) _ _]
    have hterm (i : ℕ) : (φ (MvPolynomial.homogeneousComponent i F)).coeff d =
        if d = i then Ideal.Quotient.mk P (dehom (MvPolynomial.homogeneousComponent i F))
        else 0 := by
      rw [hφ_hom (MvPolynomial.homogeneousComponent_isHomogeneous i F),
        Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hlt : d < F.totalDegree + 1
    · rw [Finset.sum_eq_single d]
      · simp
      · intro i _ hne; exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hhc0 : MvPolynomial.homogeneousComponent d F = 0 := by
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
        split_ifs with hm
        · exact MvPolynomial.notMem_support_iff.mp fun hsupp ↦ by
            have hle : m.degree ≤ F.totalDegree := Finset.le_sup (f := Finsupp.degree) hsupp
            omega
        · rfl
      rw [hhc0, map_zero, map_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      exact ite_eq_right_iff.mpr (by omega)
  have hker : RingHom.ker φ.toRingHom = homogenizeIdeal P := by
    ext F
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_homogenizeIdeal_iff]
    constructor
    · intro hF d
      have h0 := congrArg (fun p : Polynomial A ↦ p.coeff d) hF
      rw [hφ_coeff, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact h0
    · intro hF
      ext d
      rw [hφ_coeff, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hF d
  let φbar : B →ₐ[K] Polynomial A :=
    Ideal.Quotient.liftₐ (homogenizeIdeal P) φ fun F hF ↦ RingHom.mem_ker.mp (hker.symm ▸ hF)
  have hφbar_inj : Function.Injective φbar := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : F ∈ homogenizeIdeal P := hker ▸ hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let x0 : B := Ideal.Quotient.mk (homogenizeIdeal P) (MvPolynomial.X none)
  have hx0_ne : x0 ≠ 0 := fun h0 ↦
    X_none_notMem_homogenizeIdeal ‹P.IsPrime›.ne_top (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hT_ne : (Polynomial.X : Polynomial A) ≠ 0 := Polynomial.X_ne_zero
  have hφbar_x0 : φbar x0 = Polynomial.X := by
    change φ (MvPolynomial.X none) = Polynomial.X
    simp [φ]
  -- Induced isomorphism `Localization.Away x0 ≃+* Localization.Away Polynomial.X`.
  let LB := Localization.Away x0
  let LA := Localization.Away (Polynomial.X : Polynomial A)
  let f1 : B →+* LA := (algebraMap (Polynomial A) LA).comp φbar.toRingHom
  have hf1_unit : IsUnit (f1 x0) := by
    change IsUnit (algebraMap (Polynomial A) LA (φbar x0))
    rw [hφbar_x0]
    exact IsLocalization.Away.algebraMap_isUnit Polynomial.X
  let gBA : LB →+* LA := IsLocalization.Away.lift (x := x0) (g := f1) hf1_unit
  have hgBA_inj : Function.Injective gBA := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨b, ⟨s, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers x0) z
    have h1 : gBA (z * algebraMap B LB (x0 ^ k)) = 0 := by rw [map_mul, hz, zero_mul]
    rw [hb, IsLocalization.Away.lift_eq] at h1
    have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hT_ne
    have hφb0 : φbar b = 0 :=
      IsLocalization.injective LA hle (h1.trans (map_zero _).symm)
    have hb0 : b = 0 := hφbar_inj (hφb0.trans (map_zero _).symm)
    rw [hb0, map_zero] at hb
    have hu : IsUnit (algebraMap B LB (x0 ^ k)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit x0).pow k
    exact hu.mul_left_eq_zero.mp hb
  have hgBA_surj : Function.Surjective gBA := by
    have hT_mem : algebraMap (Polynomial A) LA Polynomial.X ∈ Set.range gBA := by
      refine ⟨algebraMap B LB x0, ?_⟩
      rw [IsLocalization.Away.lift_eq]
      change algebraMap (Polynomial A) LA (φbar x0) = _
      rw [hφbar_x0]
    have hTinv_mem : IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) ∈ Set.range gBA := by
      refine ⟨IsLocalization.Away.invSelf x0, ?_⟩
      have h1 : algebraMap (Polynomial A) LA Polynomial.X *
          gBA (IsLocalization.Away.invSelf x0) = 1 := by
        have h2 := congrArg gBA (IsLocalization.Away.mul_invSelf x0)
        rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h2
        simpa only [f1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hφbar_x0] using h2
      exact (IsLocalization.Away.algebraMap_isUnit Polynomial.X).mul_left_cancel
        (h1.trans (IsLocalization.Away.mul_invSelf Polynomial.X).symm)
    have hC_mem : ∀ a : A, algebraMap (Polynomial A) LA (Polynomial.C a) ∈ Set.range gBA := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨algebraMap B LB (Ideal.Quotient.mk (homogenizeIdeal P) (MvPolynomial.C c)), ?_⟩
        rw [IsLocalization.Away.lift_eq]
        change algebraMap (Polynomial A) LA (φ (MvPolynomial.C c)) = _
        congr 1
        rw [← MvPolynomial.algebraMap_eq, φ.commutes,
          IsScalarTower.algebraMap_apply K A (Polynomial A), Polynomial.algebraMap_eq,
          ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      | add p₁ p₂ h₁ h₂ =>
        rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
        exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, ← map_add, ← map_add, ← map_add]⟩
      | mul_X p₁ i h₁ =>
        rcases h₁ with ⟨r₁, hr₁⟩
        rcases hTinv_mem with ⟨tinv, htinv⟩
        have hXi : algebraMap (Polynomial A) LA
            (Polynomial.C (Ideal.Quotient.mk P (MvPolynomial.X i))) ∈ Set.range gBA := by
          refine ⟨algebraMap B LB (Ideal.Quotient.mk (homogenizeIdeal P) (MvPolynomial.X (some i)))
            * tinv, ?_⟩
          rw [map_mul, IsLocalization.Away.lift_eq, htinv]
          change algebraMap (Polynomial A) LA (φ (MvPolynomial.X (some i))) * _ = _
          simp only [φ, MvPolynomial.aeval_X, Option.elim'_some, map_mul, mul_assoc,
            IsLocalization.Away.mul_invSelf, mul_one]
        rcases hXi with ⟨r₂, hr₂⟩
        exact ⟨r₁ * r₂, by rw [map_mul, hr₁, hr₂, ← map_mul, ← map_mul, ← map_mul]⟩
    have hpoly_mem : ∀ q : Polynomial A, algebraMap (Polynomial A) LA q ∈ Set.range gBA := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
        exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, map_add]⟩
      | monomial k a =>
        rcases hC_mem a with ⟨r₁, hr₁⟩
        rcases hT_mem with ⟨r₂, hr₂⟩
        refine ⟨r₁ * r₂ ^ k, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hr₁, hr₂]
    intro w
    obtain ⟨⟨q, ⟨s, k, rfl⟩⟩, hq⟩ :=
      IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial A)) w
    rcases hpoly_mem q with ⟨r₁, hr₁⟩
    rcases hTinv_mem with ⟨r₂, hr₂⟩
    refine ⟨r₁ * r₂ ^ k, ?_⟩
    rw [map_mul, map_pow, hr₁, hr₂]
    have hmul : w * algebraMap (Polynomial A) LA (Polynomial.X ^ k) =
        algebraMap (Polynomial A) LA q := hq
    rw [← hmul, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  let eLoc : LB ≃+* LA := RingEquiv.ofBijective gBA ⟨hgBA_inj, hgBA_surj⟩
  calc ringKrullDim B
      = ringKrullDim LB := (TauCeti.ringKrullDim_localization_away K hx0_ne LB).symm
    _ = ringKrullDim LA := ringKrullDim_eq_of_ringEquiv eLoc
    _ = ringKrullDim (Polynomial A) := TauCeti.ringKrullDim_localization_away K hT_ne LA
    _ = ringKrullDim A + 1 := Polynomial.ringKrullDim_of_isNoetherianRing

private lemma homogenizeIdeal_mem_minimalPrimes {n : ℕ} {K : Type*} [Field K]
    {P Q : Ideal (MvPolynomial (Fin n) K)} {f : MvPolynomial (Fin n) K}
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    homogenizeIdeal Q ∈ (homogenizeIdeal P ⊔ Ideal.span {homogenizePoly f}).minimalPrimes := by
  have : Q.IsPrime := hQ.1.1
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have hfQ : f ∈ Q := hQ.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  refine ⟨⟨isPrime_homogenizeIdeal, sup_le (homogenizeIdeal_mono hPQ)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (homogenizePoly_mem_homogenizeIdeal hfQ)))⟩,
    ?_⟩
  intro P' ⟨hP'prime, hleP'⟩ hP'Q
  have : P'.IsPrime := hP'prime
  have hx0_not_Q : MvPolynomial.X (none : Option (Fin n)) ∉ homogenizeIdeal Q :=
    X_none_notMem_homogenizeIdeal ‹Q.IsPrime›.ne_top
  have hx0_not_P' : MvPolynomial.X (none : Option (Fin n)) ∉ P' := fun h ↦ hx0_not_Q (hP'Q h)
  -- Pull `P'` back to `K[Fin n]` via `ψ : K[Fin n] →+* Localization.Away (X none)`.
  let S := MvPolynomial (Option (Fin n)) K
  let L := Localization.Away (MvPolynomial.X (none : Option (Fin n)) : S)
  let x0L : L := algebraMap S L (MvPolynomial.X none)
  let x0Inv : L := IsLocalization.Away.invSelf (MvPolynomial.X (none : Option (Fin n)) : S)
  have hx0_mul : x0L * x0Inv = 1 := IsLocalization.Away.mul_invSelf _
  let ψ : MvPolynomial (Fin n) K →+* L :=
    MvPolynomial.eval₂Hom ((algebraMap S L).comp MvPolynomial.C)
      (fun i ↦ algebraMap S L (MvPolynomial.X (some i)) * x0Inv)
  have hψ_hom (g : MvPolynomial (Fin n) K) :
      ψ g = algebraMap S L (homogenizePoly g) * x0Inv ^ g.totalDegree := by
    have hcomp (d : ℕ) (hd : d ≤ g.totalDegree) :
        ψ (MvPolynomial.homogeneousComponent d g) =
          algebraMap S L (MvPolynomial.rename some (MvPolynomial.homogeneousComponent d g)) *
            x0Inv ^ d := by
      set q := MvPolynomial.homogeneousComponent d g
      have hq : q.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d g
      conv_lhs => rw [q.as_sum, map_sum]
      conv_rhs => rw [q.as_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdm : m.degree = d := degree_eq_of_isHomogeneous hq hm
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_finsuppProd, map_finsuppProd,
        map_finsuppProd]
      simp only [ψ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        MvPolynomial.rename_C, MvPolynomial.rename_X, map_pow, Finsupp.prod, ← hdm,
        Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, mul_pow, ← Finset.prod_mul_distrib,
        mul_assoc]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := g), map_sum]
    simp only [homogenizePoly, map_sum, map_mul, map_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd' : d ≤ g.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [hcomp d hd']
    have hpow : x0L ^ (g.totalDegree - d) * x0Inv ^ g.totalDegree = x0Inv ^ d := by
      conv_lhs => arg 2; rw [show g.totalDegree = (g.totalDegree - d) + d by omega]
      rw [pow_add, ← mul_assoc, ← mul_pow, hx0_mul, one_pow, one_mul]
    change algebraMap S L (MvPolynomial.rename some (MvPolynomial.homogeneousComponent d g)) *
        x0Inv ^ d =
      x0L ^ (g.totalDegree - d) *
        algebraMap S L (MvPolynomial.rename some (MvPolynomial.homogeneousComponent d g)) *
        x0Inv ^ g.totalDegree
    rw [mul_comm (x0L ^ (g.totalDegree - d)), mul_assoc, hpow]
  have hloc : IsLocalization (Submonoid.powers (MvPolynomial.X (none : Option (Fin n)) : S)) L :=
    Localization.isLocalization
  have hcomap_prime : ∀ (R : Ideal S) [R.IsPrime], MvPolynomial.X (none : Option (Fin n)) ∉ R →
      (Ideal.map (algebraMap S L) R).comap (algebraMap S L) = R := fun R _ hx0R ↦ by
    ext s
    rw [Ideal.mem_comap,
      @IsLocalization.algebraMap_mem_map_algebraMap_iff _ _ (Submonoid.powers _) L _ _ hloc R s]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hmem⟩
      exact (‹R.IsPrime›.mem_or_mem hmem).resolve_left fun h ↦
        hx0R (‹R.IsPrime›.mem_of_pow_mem k h)
    · intro hs; exact ⟨1, Submonoid.one_mem _, by simpa using hs⟩
  have hdisj : Disjoint (Submonoid.powers (MvPolynomial.X (none : Option (Fin n)) : S) : Set S)
      (P' : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact hx0_not_P' (‹P'.IsPrime›.mem_of_pow_mem k hmem)
  let P'L : Ideal L := Ideal.map (algebraMap S L) P'
  have : P'L.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) L P'
    ‹P'.IsPrime› hdisj
  have hcomap_P' : P'L.comap (algebraMap S L) = P' := hcomap_prime P' hx0_not_P'
  let Q' : Ideal (MvPolynomial (Fin n) K) := P'L.comap ψ
  have hQ'prime : Q'.IsPrime := Ideal.IsPrime.comap _
  have hPQ' : P ≤ Q' := fun g hg ↦ by
    change ψ g ∈ P'L
    rw [hψ_hom g]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      ((le_sup_left.trans hleP') (homogenizePoly_mem_homogenizeIdeal hg)))
  have hfQ' : f ∈ Q' := by
    change ψ f ∈ P'L
    rw [hψ_hom f]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      ((le_sup_right.trans hleP') (Ideal.subset_span rfl)))
  have hQ'Q : Q' ≤ Q := fun g hg ↦ by
    have hmemL : ψ g ∈ Ideal.map (algebraMap S L) (homogenizeIdeal Q) :=
      Ideal.map_mono hP'Q hg
    rw [hψ_hom g] at hmemL
    have hmul : algebraMap S L (homogenizePoly g) ∈
        Ideal.map (algebraMap S L) (homogenizeIdeal Q) := by
      have := Ideal.mul_mem_right (x0L ^ g.totalDegree) _ hmemL
      rw [mul_assoc, ← mul_pow, mul_comm x0Inv x0L, hx0_mul, one_pow, mul_one] at this
      exact this
    have : (homogenizeIdeal Q).IsPrime := isPrime_homogenizeIdeal
    have hhomQ : homogenizePoly g ∈ homogenizeIdeal Q := by
      have hcom := hcomap_prime (homogenizeIdeal Q) hx0_not_Q
      rw [← hcom]
      exact hmul
    have hcomp := hhomQ g.totalDegree
    rw [MvPolynomial.homogeneousComponent_eq_self (homogenizePoly_isHomogeneous g),
      dehom_homogenizePoly] at hcomp
    exact hcomp
  have hQ_le_Q' : Q ≤ Q' :=
    hQ.2 ⟨hQ'prime, sup_le hPQ' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfQ'))⟩ hQ'Q
  intro F hFQ
  rw [← MvPolynomial.sum_homogeneousComponent (φ := F)]
  refine Ideal.sum_mem P' fun d _ ↦ ?_
  set Fd := MvPolynomial.homogeneousComponent d F
  have hFd_hom : Fd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
  have hde_mem : dehom Fd ∈ Q' := hQ_le_Q' (hFQ d)
  have hpsi : ψ (dehom Fd) ∈ P'L := hde_mem
  rw [hψ_hom (dehom Fd)] at hpsi
  obtain ⟨htd, hdecomp⟩ := eq_X_none_pow_mul_homogenizePoly hFd_hom
  have hFd_L : algebraMap S L Fd ∈ P'L := by
    have h1 := Ideal.mul_mem_right (x0L ^ d) P'L hpsi
    have heq : algebraMap S L (homogenizePoly (dehom Fd)) * x0Inv ^ (dehom Fd).totalDegree *
        x0L ^ d = algebraMap S L Fd := by
      conv_rhs => rw [hdecomp, map_mul, map_pow]
      change _ = x0L ^ (d - (dehom Fd).totalDegree) *
        algebraMap S L (homogenizePoly (dehom Fd))
      conv_lhs => rw [show d = (dehom Fd).totalDegree + (d - (dehom Fd).totalDegree) by omega]
      rw [pow_add, ← mul_assoc, mul_assoc (algebraMap S L _), ← mul_pow, mul_comm x0Inv x0L,
        hx0_mul, one_pow, mul_one, mul_comm]
    rwa [heq] at h1
  rw [← hcomap_P']
  exact hFd_L

/-- **Bézout's hypersurface inequality**: if $P \subseteq K[x_1, \dots, x_n]$ is a prime ideal
with $\dim(K[x]/P) \ge 1$ and $f \notin P$, then
$\sum_{Q \in \mathrm{minPrimes}(P + (f))} \deg(Q^{\mathrm{hom}}) \le
\deg(P^{\mathrm{hom}}) \cdot \deg(f)$. -/
theorem bezout_hypersurface {n : ℕ} {K : Type*} [Field K]
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] {k : ℕ}
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ P) = ((k + 1 : ℕ) : WithBot ℕ∞))
    (f : MvPolynomial (Fin n) K) (hfP : f ∉ P) :
    let hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (P ⊔ Ideal.span {f})
    ∑ Q ∈ hfin.toFinset, homogDegree (homogenizeIdeal Q) ≤
      homogDegree (homogenizeIdeal P) * f.totalDegree := by
  classical
  intro hfin
  by_cases hdeg0 : f.totalDegree = 0
  · -- `f` is a nonzero constant unit, so `P ⊔ span {f} = ⊤` and `minimalPrimes = ∅`.
    have hf0 : f ≠ 0 := fun h0 ↦ hfP (h0 ▸ Ideal.zero_mem P)
    have hC : f = MvPolynomial.C (f.coeff 0) := by
      have hhom := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mp hdeg0
      have := MvPolynomial.homogeneousComponent_eq_self hhom
      rw [MvPolynomial.homogeneousComponent_zero] at this
      exact this.symm
    have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf0 (by rw [hC, h0, map_zero])
    have hunit : IsUnit f := by
      rw [hC]
      exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    have htop : P ⊔ Ideal.span {f} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl)) hunit
    have hemp : hfin.toFinset = ∅ := by
      ext Q
      simp [htop, Ideal.minimalPrimes_top]
    simp [hemp]
  have hf_pos : 1 ≤ f.totalDegree := Nat.pos_of_ne_zero hdeg0
  set d := f.totalDegree
  set F := homogenizePoly f
  set Ph := homogenizeIdeal P
  have : Ph.IsPrime := isPrime_homogenizeIdeal
  have hPh_hom : IsHomogIdeal Ph := isHomogIdeal_homogenizeIdeal P
  have hF_hom : F.IsHomogeneous d := homogenizePoly_isHomogeneous f
  have hF_not_Ph : F ∉ Ph := fun hmem ↦ by
    have hcomp := hmem d
    rw [MvPolynomial.homogeneousComponent_eq_self hF_hom, dehom_homogenizePoly] at hcomp
    exact hfP hcomp
  have hPh_dim : ringKrullDim (MvPolynomial (Option (Fin n)) K ⧸ Ph) =
      (((k + 1) + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_homogenizeIdeal P, hdim]
    simp only [Nat.cast_add, Nat.cast_one]
  obtain ⟨_, HP, TP, hHP_deg, hHP_lc, hHP_eval⟩ := homogDegree_spec hPh_hom hPh_dim
  -- Exact sequence: `hilbertFun (Ph ⊔ span {F}) t + hilbertFun Ph (t - d) = hilbertFun Ph t`.
  have hcol : Ph.colon (Ideal.span {F}) = Ph := by
    ext G
    simp only [Ideal.mem_colon_span_singleton]
    exact ⟨fun hG ↦ (‹Ph.IsPrime›.mem_or_mem hG).resolve_right hF_not_Ph,
      fun hG ↦ Ideal.mul_mem_right _ _ hG⟩
  set J := Ph ⊔ Ideal.span {F}
  have hJhom : IsHomogIdeal J := isHomogIdeal_sup_span_singleton hPh_hom hF_hom
  obtain ⟨L, hLmem, hLprod, hLhilb⟩ := exists_homog_prime_filtration J hJhom
  -- Every `Q ∈ hfin.toFinset` has `Q^hom` appearing in `L` at some index `idx Q : Fin L.length`.
  have hex_idx : ∀ Q ∈ hfin.toFinset, ∃ i : Fin L.length, (L.get i).1 = homogenizeIdeal Q := by
    intro Q hQ
    have hQmin : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := hfin.mem_toFinset.mp hQ
    have hQh_min : homogenizeIdeal Q ∈ J.minimalPrimes := homogenizeIdeal_mem_minimalPrimes hQmin
    obtain ⟨a, haL⟩ := mem_filtration_of_mem_minimalPrimes
      (fun pa hpa ↦ ⟨(hLmem pa hpa).2.1, (hLmem pa hpa).2.2⟩) hLprod hQh_min
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp haL
    exact ⟨i, by rw [hi]⟩
  by_cases hemp : hfin.toFinset = ∅
  · simp [hemp]
  obtain ⟨Q₀, hQ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  obtain ⟨i₀, _⟩ := hex_idx Q₀ hQ₀
  let idx' (Q : Ideal (MvPolynomial (Fin n) K)) : Fin L.length :=
    if h : Q ∈ hfin.toFinset then (hex_idx Q h).choose else i₀
  have hidx_eq : ∀ Q ∈ hfin.toFinset, (L.get (idx' Q)).1 = homogenizeIdeal Q := fun Q hQ ↦ by
    simp only [idx', hQ, ↓reduceDIte]
    exact (hex_idx Q hQ).choose_spec
  have hidx_inj : Set.InjOn idx' (hfin.toFinset : Set _) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    have h1 := hidx_eq Q₁ hQ₁
    have h2 := hidx_eq Q₂ hQ₂
    rw [heq] at h1
    exact homogenizeIdeal_injective (h1.symm.trans h2)
  -- For every `t ≥ d`, summing over `Q ∈ hfin.toFinset` is bounded by `hilbertFun J t`.
  have hsum_le (t : ℕ) (ht : d ≤ t) :
      ∑ Q ∈ hfin.toFinset,
          (if (L.get (idx' Q)).2 ≤ t then hilbertFun (homogenizeIdeal Q) (t - (L.get (idx' Q)).2)
            else 0) + hilbertFun Ph (t - d) ≤ hilbertFun Ph t := by
    rw [hilbertFun_exact_seq hPh_hom hF_hom ht, hcol]
    refine Nat.add_le_add_right ?_ _
    rw [hLhilb t]
    have hlist_sum : (L.map fun pa ↦ if pa.2 ≤ t then hilbertFun pa.1 (t - pa.2) else 0).sum =
        ∑ i : Fin L.length,
          if (L.get i).2 ≤ t then hilbertFun (L.get i).1 (t - (L.get i).2) else 0 := by
      have hgen : ∀ (l : List (Ideal (MvPolynomial (Option (Fin n)) K) × ℕ)),
          (l.map fun pa ↦ if pa.2 ≤ t then hilbertFun pa.1 (t - pa.2) else 0).sum =
          ∑ i : Fin l.length,
            if (l.get i).2 ≤ t then hilbertFun (l.get i).1 (t - (l.get i).2) else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ihtl =>
          rw [List.map_cons, List.sum_cons, ihtl]
          symm
          exact Fin.sum_univ_succ (n := tl.length) fun i ↦
            if ((hd :: tl).get i).2 ≤ t then
              hilbertFun ((hd :: tl).get i).1 (t - ((hd :: tl).get i).2)
            else 0
      exact hgen L
    rw [hlist_sum]
    calc ∑ Q ∈ hfin.toFinset,
            (if (L.get (idx' Q)).2 ≤ t then
              hilbertFun (homogenizeIdeal Q) (t - (L.get (idx' Q)).2) else 0)
        = ∑ Q ∈ hfin.toFinset,
            (if (L.get (idx' Q)).2 ≤ t then
              hilbertFun (L.get (idx' Q)).1 (t - (L.get (idx' Q)).2) else 0) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ by rw [hidx_eq Q hQ]
      _ = ∑ i ∈ hfin.toFinset.image idx',
            (if (L.get i).2 ≤ t then hilbertFun (L.get i).1 (t - (L.get i).2) else 0) := by
          rw [Finset.sum_image hidx_inj]
      _ ≤ ∑ i : Fin L.length,
            (if (L.get i).2 ≤ t then hilbertFun (L.get i).1 (t - (L.get i).2) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  -- Collect the shifted Hilbert polynomials for every `Q ∈ hfin.toFinset`.
  have hQ_poly : ∀ Q ∈ hfin.toFinset, ∃ (HQ : Polynomial ℚ) (TQ : ℕ),
      HQ.natDegree = k ∧
      HQ.leadingCoeff = (homogDegree (homogenizeIdeal Q) : ℚ) / (k.factorial : ℚ) ∧
      ∀ t : ℕ, TQ ≤ t →
        ((if (L.get (idx' Q)).2 ≤ t then
          hilbertFun (homogenizeIdeal Q) (t - (L.get (idx' Q)).2) else 0 : ℕ) : ℚ) =
          HQ.eval (t : ℚ) := by
    intro Q hQ
    have hQmin : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := hfin.mem_toFinset.mp hQ
    have : Q.IsPrime := hQmin.1.1
    have : (homogenizeIdeal Q).IsPrime := isPrime_homogenizeIdeal
    have hQdim : ringKrullDim (MvPolynomial (Option (Fin n)) K ⧸ homogenizeIdeal Q) =
        ((k + 1 : ℕ) : WithBot ℕ∞) := by
      have hadd := ringKrullDim_minimalPrime_add_one hfP hQmin
      rw [ringKrullDim_homogenizeIdeal Q, hadd, hdim]
    obtain ⟨_, H0, T0, hH0_deg, hH0_lc, hH0_eval⟩ :=
      homogDegree_spec (isHomogIdeal_homogenizeIdeal Q) hQdim
    set aQ := (L.get (idx' Q)).2
    let HQ := H0.comp (Polynomial.X - Polynomial.C (aQ : ℚ))
    have ⟨hHQ_deg, hHQ_lc⟩ := comp_X_sub_C_natDegree_and_leadingCoeff H0 (aQ : ℚ)
    refine ⟨HQ, T0 + aQ, by rw [hHQ_deg, hH0_deg], by rwa [hHQ_lc], fun t ht ↦ ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : aQ ≤ t) h, hH0_eval (t - aQ) (by omega)]
    simp only [HQ, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_sub (by omega : aQ ≤ t)]
  let HQfn (Q : Ideal (MvPolynomial (Fin n) K)) : Polynomial ℚ :=
    if h : Q ∈ hfin.toFinset then (hQ_poly Q h).choose else 0
  let TQfn (Q : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
    if h : Q ∈ hfin.toFinset then (hQ_poly Q h).choose_spec.choose else 0
  let Dpoly : Polynomial ℚ :=
    (HP - HP.comp (Polynomial.X - Polynomial.C (d : ℚ))) - ∑ Q ∈ hfin.toFinset, HQfn Q
  have hDiff := sub_comp_X_sub_C_degree_and_coeff HP k (d : ℚ) hHP_deg
  have hD_deg : Dpoly.natDegree ≤ k := by
    have hsum_deg : (∑ Q ∈ hfin.toFinset, HQfn Q).natDegree ≤ k := by
      refine (Polynomial.natDegree_sum_le ..).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun Q hQ ↦ ?_⟩
      dsimp only [Function.comp_apply, HQfn]
      split_ifs with hQ'
      · exact (hQ_poly Q hQ').choose_spec.choose_spec.1.le
      · exact absurd hQ hQ'
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hDiff.1 hsum_deg)
  set Tmax : ℕ := max (TP + d) (hfin.toFinset.sup TQfn)
  have hD_nonneg : ∀ t : ℕ, Tmax ≤ t → 0 ≤ Dpoly.eval (t : ℚ) := by
    intro t ht
    have htd : d ≤ t := by omega
    have htTP : TP ≤ t := by omega
    have htTPd : TP ≤ t - d := by omega
    have hnat := hsum_le t htd
    have hq : (∑ Q ∈ hfin.toFinset,
        ((if (L.get (idx' Q)).2 ≤ t then
            hilbertFun (homogenizeIdeal Q) (t - (L.get (idx' Q)).2) else 0 : ℕ) : ℚ)) +
        (hilbertFun Ph (t - d) : ℚ) ≤ (hilbertFun Ph t : ℚ) := by
      exact_mod_cast hnat
    have hsum_eval : ∑ Q ∈ hfin.toFinset,
        ((if (L.get (idx' Q)).2 ≤ t then
            hilbertFun (homogenizeIdeal Q) (t - (L.get (idx' Q)).2) else 0 : ℕ) : ℚ) =
        (∑ Q ∈ hfin.toFinset, HQfn Q).eval (t : ℚ) := by
      rw [show (∑ Q ∈ hfin.toFinset, HQfn Q).eval (t : ℚ) =
          ∑ Q ∈ hfin.toFinset, (HQfn Q).eval (t : ℚ) from
        map_sum (Polynomial.evalRingHom (t : ℚ)) _ _]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have htQ : TQfn Q ≤ t := (Finset.le_sup (f := TQfn) hQ).trans (le_trans (le_max_right _ _) ht)
      simp only [TQfn, HQfn, hQ, ↓reduceDIte] at htQ ⊢
      exact (hQ_poly Q hQ).choose_spec.choose_spec.2.2 t htQ
    rw [hsum_eval, hHP_eval t htTP, hHP_eval (t - d) htTPd, Nat.cast_sub htd] at hq
    simp only [Dpoly, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_C]
    linarith
  have hcoeff_nonneg :=
    coeff_nonneg_of_natDegree_le_of_eventually_nonneg Dpoly k Tmax hD_deg hD_nonneg
  have hD_coeff : Dpoly.coeff k =
      ((homogDegree Ph * d : ℚ) - ∑ Q ∈ hfin.toFinset, (homogDegree (homogenizeIdeal Q) : ℚ)) /
        (k.factorial : ℚ) := by
    simp only [Dpoly, Polynomial.coeff_sub, hDiff.2, hHP_lc]
    rw [show (∑ Q ∈ hfin.toFinset, HQfn Q).coeff k = ∑ Q ∈ hfin.toFinset, (HQfn Q).coeff k from
      map_sum (Polynomial.lcoeff ℚ k) _ _]
    have hsum_c : ∑ Q ∈ hfin.toFinset, (HQfn Q).coeff k =
        (∑ Q ∈ hfin.toFinset, (homogDegree (homogenizeIdeal Q) : ℚ)) / (k.factorial : ℚ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      dsimp only [Function.comp_apply, HQfn]
      split_ifs with hQ'
      · let HQ := (hQ_poly Q hQ').choose
        have hdeg : HQ.natDegree = k := (hQ_poly Q hQ').choose_spec.choose_spec.1
        have hlc : HQ.leadingCoeff = (homogDegree (homogenizeIdeal Q) : ℚ) / (k.factorial : ℚ) :=
          (hQ_poly Q hQ').choose_spec.choose_spec.2.1
        change HQ.coeff k = _
        rw [← div_eq_mul_inv, ← hlc, Polynomial.leadingCoeff, hdeg]
      · exact absurd hQ hQ'
    rw [hsum_c, Nat.factorial_succ]
    push_cast
    have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hk1, hkf]
  rw [hD_coeff] at hcoeff_nonneg
  have hkf_pos : (0 : ℚ) < (k.factorial : ℚ) := by positivity
  have hnum : (0 : ℚ) ≤
      (homogDegree Ph * d : ℚ) - ∑ Q ∈ hfin.toFinset, (homogDegree (homogenizeIdeal Q) : ℚ) :=
    (div_nonneg_iff.mp hcoeff_nonneg).resolve_right (fun h ↦ by linarith) |>.1
  have hq_le : (∑ Q ∈ hfin.toFinset, (homogDegree (homogenizeIdeal Q) : ℚ)) ≤
      (homogDegree Ph * d : ℚ) := by linarith
  exact_mod_cast hq_le

/-- The **projective degree** of an affine subset $W \subseteq K^n$, defined as the Hilbert degree
of the homogenization of its vanishing ideal $I(W)^{\mathrm{hom}}$. -/
noncomputable def projDeg (K : Type*) [Field K] {n : ℕ} (W : Set (Fin n → K)) : ℕ :=
  homogDegree (homogenizeIdeal (varietyIdeal K W))

theorem projDeg_eq (K : Type*) [Field K] {n : ℕ} (W : Set (Fin n → K)) :
    projDeg K W = homogDegree (homogenizeIdeal (varietyIdeal K W)) := by
  rfl

theorem projDeg_univ (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    projDeg K (Set.univ : Set (Fin n → K)) = 1 := by
  have hbot : varietyIdeal K (Set.univ : Set (Fin n → K)) = ⊥ := by
    ext f
    rw [varietyIdeal_eq, MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_bot]
    constructor
    · intro hf
      refine MvPolynomial.funext fun x ↦ ?_
      simpa [MvPolynomial.aeval_eq_eval] using hf x (Set.mem_univ x)
    · rintro rfl x _
      simp
  rw [projDeg, hbot, homogenizeIdeal_bot, homogDegree_bot]

theorem projDeg_pos_of_isIrreducibleVariety {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {W : Set (Fin n → K)} (hW : IsIrreducibleVariety K W) : 0 < projDeg K W := by
  have : (varietyIdeal K W).IsPrime := (isIrreducibleVariety_iff_isPrime hW.1).mp hW
  have : (homogenizeIdeal (varietyIdeal K W)).IsPrime := isPrime_homogenizeIdeal
  have hdim : ringKrullDim (MvPolynomial (Option (Fin n)) K ⧸
      homogenizeIdeal (varietyIdeal K W)) = ((varietyDim K W + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_homogenizeIdeal, ← varietyDim_cast_eq_ringKrullDim hW.1 hW.2.1]
    simp only [Nat.cast_add, Nat.cast_one, WithBot.coe_natCast]
  exact (homogDegree_spec (isHomogIdeal_homogenizeIdeal _) hdim).1

end HomogenizationAndBezout


end Papers.arxiv_2210_01183
