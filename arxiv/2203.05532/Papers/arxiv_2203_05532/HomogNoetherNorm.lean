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

public import Papers.arxiv_2203_05532.Multiplicity

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Homogeneous Noether Normalization and Multiplicity Rank Bound

Support infrastructure for the classification of low-multiplicity height-2 homogeneous primes in
Section 3.2 of `arXiv:2203.05532`:

* `exists_homogeneous_noether_normalization`: degree-preserving Noether normalization over any
  infinite field `K`.
* `card_le_hsMultiplicity_of_linearIndependent`: if `r` homogeneous elements of `S ⧸ I` are
  linearly independent over the Noether normalization polynomial subring, then `r ≤ e(S / I)`.
* `quotientHomogComp`: homogeneous-component projections on `S ⧸ I` for a homogeneous ideal `I`.
* `mem_range_of_mul_eq_algHom`, `dvd_of_sq_dvd_sq_mul_squarefree`, `height_span_pair_linearForms`,
  `eq_of_le_of_height_eq_of_isPrime`, `finrank_inf_linearForms_add_quotientPiece_one`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section HomogeneousNoetherNormalization

/-- Any `K`-algebra homomorphism sending every variable to a degree-1 homogeneous polynomial
preserves homogeneity of every degree `m`. -/
theorem isHomogeneous_aeval_of_linear {σ τ K : Type*} [CommSemiring K]
    {v : σ → MvPolynomial τ K} (hv : ∀ i, (v i).IsHomogeneous 1)
    {p : MvPolynomial σ K} {m : ℕ} (hp : p.IsHomogeneous m) :
    (MvPolynomial.aeval v p).IsHomogeneous m := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [aeval_monomial]
  have hdeg : ∑ i ∈ s.support, s i = m := (hp.degree_eq_sum_deg_support hs).symm
  have hprod : (s.prod fun i e ↦ v i ^ e).IsHomogeneous m := by
    rw [Finsupp.prod, ← hdeg]
    exact MvPolynomial.IsHomogeneous.prod s.support (fun i ↦ v i ^ s i) (fun i ↦ s i)
      fun i _ ↦ by simpa [one_mul] using (hv i).pow (s i)
  simpa [Algebra.smul_def] using hprod.C_mul (p.coeff s)

/-- Any `K`-algebra homomorphism `g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K ⧸ I` sending every
variable `X i` into the degree-1 graded piece sends every degree-`m` form into the degree-`m`
graded piece. -/
private lemma algHom_mem_quotientPiece_of_X {σ τ K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial τ K)} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K ⧸ I)
    (hX : ∀ i, g (X i) ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule τ K) I 1)
    {p : MvPolynomial σ K} {m : ℕ} (hp : p.IsHomogeneous m) :
    g p ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule τ K) I m := by
  classical
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hdeg : ∑ i ∈ s.support, s i = m := (hp.degree_eq_sum_deg_support hs).symm
  have hprod : g (s.prod fun i e ↦ X i ^ e) ∈
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule τ K) I m := by
    rw [Finsupp.prod, map_prod, ← hdeg]
    have haux : ∀ (t : Finset σ),
        (∏ i ∈ t, g (X i ^ s i)) ∈
          TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule τ K) I (∑ i ∈ t, s i) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_one τ K)
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_mem : g (X a ^ s a) ∈
            TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule τ K) I (s a) := by
          rw [map_pow]
          induction s a with
          | zero =>
            simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule τ K) I
              (isHomogeneous_one τ K)
          | succ k ihk =>
            rw [pow_succ]
            exact TauCeti.GradedAlgebra.quotientPiece_mul_quotientPiece_le
              (𝒜 := homogeneousSubmodule τ K) (I := I) k 1 (Submodule.mul_mem_mul ihk (hX a))
        exact TauCeti.GradedAlgebra.quotientPiece_mul_quotientPiece_le
          (𝒜 := homogeneousSubmodule τ K) (I := I) (s a) (∑ i ∈ t, s i)
          (Submodule.mul_mem_mul ha_mem ih)
    exact haux s.support
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hprod

/-- Degree-preserving shear automorphism `X 0 ↦ X 0`, `X j ↦ X j + w j • X 0` (`j ≠ 0`) on
`MvPolynomial (Fin (d + 1)) K`. -/
private def linearShearEquiv {K : Type*} [CommRing K] {d : ℕ} (w : Fin (d + 1) → K) :
    MvPolynomial (Fin (d + 1)) K ≃ₐ[K] MvPolynomial (Fin (d + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun j ↦ if j = 0 then X 0 else X j + w j • X 0)
    (MvPolynomial.aeval fun j ↦ if j = 0 then X 0 else X j - w j • X 0)
    (MvPolynomial.algHom_ext fun j ↦ by by_cases hj : j = 0 <;> simp [hj])
    (MvPolynomial.algHom_ext fun j ↦ by by_cases hj : j = 0 <;> simp [hj])

private lemma isHomogeneous_linearShearEquiv {K : Type*} [CommRing K] {d : ℕ}
    (w : Fin (d + 1) → K) {p : MvPolynomial (Fin (d + 1)) K} {m : ℕ} (hp : p.IsHomogeneous m) :
    (linearShearEquiv w p).IsHomogeneous m := by
  refine isHomogeneous_aeval_of_linear (fun j ↦ ?_) hp
  by_cases hj : j = 0
  · simp [hj, isHomogeneous_X]
  · simp only [hj, ↓reduceIte]
    exact (isHomogeneous_X K j).add
      (Submodule.smul_mem (homogeneousSubmodule (Fin (d + 1)) K 1) (w j) (isHomogeneous_X K 0))

private lemma isHomogeneous_linearShearEquiv_symm {K : Type*} [CommRing K] {d : ℕ}
    (w : Fin (d + 1) → K) {p : MvPolynomial (Fin (d + 1)) K} {m : ℕ} (hp : p.IsHomogeneous m) :
    ((linearShearEquiv w).symm p).IsHomogeneous m := by
  refine isHomogeneous_aeval_of_linear (fun j ↦ ?_) hp
  by_cases hj : j = 0
  · simp [hj, isHomogeneous_X]
  · simp only [hj, ↓reduceIte]
    exact (isHomogeneous_X K j).sub
      (Submodule.smul_mem (homogeneousSubmodule (Fin (d + 1)) K 1) (w j) (isHomogeneous_X K 0))

/-- For a homogeneous polynomial `f` of degree `D` in `Fin (d + 1)` variables with nonzero
`X 0 ^ D` coefficient, `finSuccEquiv K d f` has unit leading coefficient `C (f.coeff (single 0 D))`
in `MvPolynomial (Fin d) K`. -/
private lemma isUnit_leadingCoeff_finSuccEquiv_of_coeff_single {K : Type*} [Field K] {d D : ℕ}
    {f : MvPolynomial (Fin (d + 1)) K} (hf : f.IsHomogeneous D)
    (hc : f.coeff (Finsupp.single 0 D) ≠ 0) :
    IsUnit (MvPolynomial.finSuccEquiv K d f).leadingCoeff := by
  classical
  set P := MvPolynomial.finSuccEquiv K d f
  have hcoeff_val (k : ℕ) (s : Fin d →₀ ℕ) :
      (P.coeff k).coeff s = f.coeff (Finsupp.cons k s) :=
    MvPolynomial.finSuccEquiv_coeff_coeff s f k
  have hzero_gt : ∀ k > D, P.coeff k = 0 := by
    intro k hk
    ext s
    rw [hcoeff_val, AddMonoidAlgebra.coeff_zero]
    apply hf.coeff_eq_zero
    intro hsum
    have hdeg : (Finsupp.cons k s).degree = k + s.sum fun _ e ↦ e := by
      change (Finsupp.cons k s).sum (fun _ e ↦ e) = _
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ, Finsupp.cons_zero]
      simp [Finsupp.sum_fintype]
    rw [hdeg] at hsum
    omega
  have hcoeff_D : P.coeff D = C (f.coeff (Finsupp.single 0 D)) := by
    ext s
    rw [hcoeff_val, MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs
      congr 1
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    · apply hf.coeff_eq_zero
      intro hsum
      have hdeg : (Finsupp.cons D s).degree = D + s.sum fun _ e ↦ e := by
        change (Finsupp.cons D s).sum (fun _ e ↦ e) = _
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ, Finsupp.cons_zero]
        simp [Finsupp.sum_fintype]
      rw [hdeg] at hsum
      have hs0 : s.sum (fun _ e ↦ e) = 0 := by omega
      apply hs
      ext j
      have hle : s j ≤ s.sum fun _ e ↦ e := by
        by_cases hj : j ∈ s.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        · simp [Finsupp.notMem_support_iff.mp hj]
      simp [show s j = 0 by omega]
  have hdeg : P.natDegree = D := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hzero_gt k hk
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hcoeff_D]
      exact C_ne_zero.mpr hc
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_D]
  exact (hc.isUnit).map MvPolynomial.C

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Homogeneous Noether normalization on `Fin n` over an infinite field `K`. -/
private theorem exists_homogeneous_noether_normalization_fin {K : Type*} [Field K] [Infinite K]
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hIne : I ≠ ⊤) :
    ∃ s ≤ n, ∃ g : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I,
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ j : Fin s, g (X j) ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K)
        I 1 := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, Ideal.Quotient.mkₐ K I, fun a b hab ↦ ?_,
      RingHom.isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective K I),
      fun j ↦ Fin.elim0 j⟩
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at hab
    by_contra hne
    have heq := MvPolynomial.eq_C_of_isEmpty (a - b)
    have hc : (a - b).coeff 0 ≠ 0 := fun h ↦ by
      apply sub_ne_zero.mpr hne
      rw [heq, h, map_zero]
    have h1 : C ((a - b).coeff 0)⁻¹ * (a - b) = 1 := by
      nth_rw 2 [heq]
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    exact hIne ((Ideal.eq_top_iff_one I).mpr (h1 ▸ I.mul_mem_left _ hab))
  | succ d ih =>
    by_cases hbot : I = ⊥
    · have hbij : Function.Bijective (Ideal.Quotient.mkₐ K I) :=
        (Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hbot
      exact ⟨d + 1, le_rfl, Ideal.Quotient.mkₐ K I, hbij.1,
        RingHom.isIntegral_of_surjective _ hbij.2, fun j ↦
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_X K j)⟩
    · obtain ⟨f₀, hf₀I, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      set D := f₀.totalDegree
      set f := homogeneousComponent D f₀
      have hf_hom : f.IsHomogeneous D := homogeneousComponent_isHomogeneous D f₀
      have hf_ne : f ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero f₀ hf₀_ne
      have hf_I : f ∈ I := by
        have hproj : (GradedRing.proj (homogeneousSubmodule (Fin (d + 1)) K) D f₀ :
            MvPolynomial (Fin (d + 1)) K) ∈ I := hI D hf₀I
        have hkey : (GradedRing.proj (homogeneousSubmodule (Fin (d + 1)) K) D f₀ :
            MvPolynomial (Fin (d + 1)) K) = f := MvPolynomial.decomposition.decompose'_apply f₀ D
        rwa [hkey] at hproj
      have hD_pos : 1 ≤ D := by
        by_contra hD0
        have hD : D = 0 := by omega
        have hf0_hom : f.IsHomogeneous 0 := hD ▸ hf_hom
        have hfC : f = C (constantCoeff f) := by
          nth_rw 1 [← homogeneousComponent_eq_self hf0_hom]
          exact homogeneousComponent_zero f
        have hc0 : constantCoeff f ≠ 0 := fun h0 ↦ hf_ne (by rw [hfC, h0, map_zero])
        have h1 : C (constantCoeff f)⁻¹ * f = 1 := by
          nth_rw 2 [hfC]
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        exact hIne ((Ideal.eq_top_iff_one I).mpr (h1 ▸ I.mul_mem_left _ hf_I))
      obtain ⟨v, hv⟩ := MvPolynomial.exists_eval_ne_zero hf_ne
      have hi₀ : ∃ i₀ : Fin (d + 1), v i₀ ≠ 0 := by
        by_contra! hv0
        have hev0 : eval v f = 0 := by
          have : v = 0 := funext hv0
          rw [this, MvPolynomial.eval_zero, hf_hom.constantCoeff_eq_zero (by omega)]
        exact hv hev0
      obtain ⟨i₀, hvi₀⟩ := hi₀
      let eSwap : Fin (d + 1) ≃ Fin (d + 1) := Equiv.swap 0 i₀
      let w : Fin (d + 1) → K := fun j ↦ (v i₀)⁻¹ * v (eSwap j)
      have hw0 : w 0 = 1 := by
        dsimp only [w, eSwap]
        simp [inv_mul_cancel₀ hvi₀]
      let Φ : MvPolynomial (Fin (d + 1)) K ≃ₐ[K] MvPolynomial (Fin (d + 1)) K :=
        (MvPolynomial.renameEquiv K eSwap.symm).trans (linearShearEquiv w)
      have hΦ_hom : ∀ (m : ℕ) (p : MvPolynomial (Fin (d + 1)) K),
          p.IsHomogeneous m → (Φ p).IsHomogeneous m := fun m p hp ↦
        isHomogeneous_linearShearEquiv w hp.rename_isHomogeneous
      have hΦ_symm_hom : ∀ (m : ℕ) (p : MvPolynomial (Fin (d + 1)) K),
          p.IsHomogeneous m → (Φ.symm p).IsHomogeneous m := fun m p hp ↦
        (isHomogeneous_linearShearEquiv_symm w hp).rename_isHomogeneous
      set f' := Φ f
      have hf'_hom : f'.IsHomogeneous D := hΦ_hom D f hf_hom
      have hf'_eval : eval (Pi.single 0 1) f' ≠ 0 := by
        have hcomp : ∀ q : MvPolynomial (Fin (d + 1)) K,
            eval (Pi.single 0 1) (linearShearEquiv w q) = eval w q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a => simp [linearShearEquiv]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p j hp =>
            simp only [map_mul, hp]
            congr 1
            have hX : linearShearEquiv w (X j) = if j = 0 then X 0 else X j + w j • X 0 :=
              MvPolynomial.aeval_X _ j
            rw [hX, eval_X]
            by_cases hj : j = 0
            · simp [hj, hw0]
            · simp [hj]
        rw [show f' = linearShearEquiv w (rename eSwap.symm f) from rfl, hcomp,
          MvPolynomial.eval_rename]
        have hweq : (w ∘ eSwap.symm) = (v i₀)⁻¹ • v := by
          ext j
          simp [w, Function.comp]
        rw [hweq, hf_hom.eval_smul]
        exact mul_ne_zero (pow_ne_zero D (inv_ne_zero hvi₀)) hv
      have hc' : f'.coeff (Finsupp.single 0 D) ≠ 0 := by
        rw [hf'_hom.coeff_single_eq_eval 0]
        exact hf'_eval
      have hu : IsUnit (MvPolynomial.finSuccEquiv K d f').leadingCoeff :=
        isUnit_leadingCoeff_finSuccEquiv_of_coeff_single hf'_hom hc'
      let liftMap : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin (d + 1)) K :=
        Φ.symm.toAlgHom.comp (MvPolynomial.rename Fin.succ)
      let h : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin (d + 1)) K ⧸ I :=
        (Ideal.Quotient.mkₐ K I).comp liftMap
      have h_hom_lift : ∀ (m : ℕ) (p : MvPolynomial (Fin d) K),
          p.IsHomogeneous m → (liftMap p).IsHomogeneous m := fun m p hp ↦
        hΦ_symm_hom m _ hp.rename_isHomogeneous
      have h_int : h.IsIntegral := by
        let J1 : Ideal (MvPolynomial (Fin (d + 1)) K) := I.map Φ
        let J2 : Ideal (Polynomial (MvPolynomial (Fin d) K)) :=
          J1.map (MvPolynomial.finSuccEquiv K d)
        let hom1 : MvPolynomial (Fin d) K →ₐ[MvPolynomial (Fin d) K]
            Polynomial (MvPolynomial (Fin d) K) ⧸ J2 :=
          (Ideal.Quotient.mkₐ (MvPolynomial (Fin d) K) J2).comp
            (Algebra.ofId (MvPolynomial (Fin d) K) (Polynomial (MvPolynomial (Fin d) K)))
        have h1_int : hom1.IsIntegral :=
          (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu).quotient_isIntegral <|
            Submodule.smul_of_tower_mem _ hu.unit⁻¹.val <|
              Ideal.mem_map_of_mem _ <| Ideal.mem_map_of_mem _ hf_I
        let e1 : (Polynomial (MvPolynomial (Fin d) K) ⧸ J2) ≃ₐ[K]
            (MvPolynomial (Fin (d + 1)) K ⧸ J1) :=
          (Ideal.quotientEquivAlg J1 J2 (MvPolynomial.finSuccEquiv K d) rfl).symm
        let e2 : (MvPolynomial (Fin (d + 1)) K ⧸ J1) ≃ₐ[K]
            (MvPolynomial (Fin (d + 1)) K ⧸ I) :=
          (Ideal.quotientEquivAlg I J1 Φ rfl).symm
        let h_alt : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin (d + 1)) K ⧸ I :=
          e2.toAlgHom.comp (e1.toAlgHom.comp (hom1.restrictScalars K))
        have hh_eq : h = h_alt := MvPolynomial.algHom_ext fun j ↦ by
          dsimp only [h, h_alt, liftMap, e1, e2, hom1, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            AlgHom.restrictScalars_apply]
          symm
          rw [AlgEquiv.symm_apply_eq, AlgEquiv.symm_apply_eq, MvPolynomial.rename_X]
          change Ideal.Quotient.mk J2 (Polynomial.C (X j)) =
            Ideal.Quotient.mk J2 (MvPolynomial.finSuccEquiv K d (Φ (Φ.symm (X j.succ))))
          rw [Φ.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
        rw [hh_eq]
        exact (h1_int.trans _ _ (RingHom.isIntegral_of_surjective _ e1.surjective)).trans _ _
          (RingHom.isIntegral_of_surjective _ e2.surjective)
      set K_ker := RingHom.ker h.toRingHom
      have hker_hom : K_ker.IsHomogeneous (homogeneousSubmodule (Fin d) K) := by
        intro m p hp
        have hkey : (GradedRing.proj (homogeneousSubmodule (Fin d) K) m p :
            MvPolynomial (Fin d) K) = homogeneousComponent m p :=
          MvPolynomial.decomposition.decompose'_apply p m
        change (GradedRing.proj (homogeneousSubmodule (Fin d) K) m p :
            MvPolynomial (Fin d) K) ∈ K_ker
        rw [hkey, RingHom.mem_ker]
        have hpI : liftMap p ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hp
        have hcompI : homogeneousComponent m (liftMap p) ∈ I := by
          have hproj : (GradedRing.proj (homogeneousSubmodule (Fin (d + 1)) K) m (liftMap p) :
              MvPolynomial (Fin (d + 1)) K) ∈ I := hI m hpI
          have hkey2 : (GradedRing.proj (homogeneousSubmodule (Fin (d + 1)) K) m (liftMap p) :
              MvPolynomial (Fin (d + 1)) K) = homogeneousComponent m (liftMap p) :=
            MvPolynomial.decomposition.decompose'_apply (liftMap p) m
          rwa [hkey2] at hproj
        have hcomm : homogeneousComponent m (liftMap p) = liftMap (homogeneousComponent m p) := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
          rw [map_sum, map_sum, Finset.sum_eq_single m]
          · exact homogeneousComponent_eq_self
              (h_hom_lift m _ (homogeneousComponent_isHomogeneous m p))
          · intro k _ hkm
            ext s
            rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
            split_ifs with hdeg
            · apply (h_hom_lift k _ (homogeneousComponent_isHomogeneous k p)).coeff_eq_zero
              intro heq; exact hkm (heq.symm.trans hdeg)
            · rfl
          · intro hm
            rw [Finset.mem_range] at hm
            rw [homogeneousComponent_eq_zero m p (by omega), map_zero, map_zero]
        rw [hcomm] at hcompI
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hcompI
      have hker_ne : K_ker ≠ ⊤ := by
        have : Nontrivial (MvPolynomial (Fin (d + 1)) K ⧸ I) :=
          Ideal.Quotient.nontrivial_iff.mpr hIne
        exact RingHom.ker_ne_top h.toRingHom
      obtain ⟨s, hs_le, g₀, hg₀_inj, hg₀_int, hg₀_X⟩ := ih K_ker hker_hom hker_ne
      let φ : MvPolynomial (Fin d) K ⧸ K_ker →ₐ[K] MvPolynomial (Fin (d + 1)) K ⧸ I :=
        Ideal.Quotient.liftₐ K_ker h fun _ hx ↦ hx
      have hφ_inj : Function.Injective φ := RingHom.kerLift_injective h.toRingHom
      have hφ_int : φ.IsIntegral := h_int.kerLift
      refine ⟨s, Nat.le_succ_of_le hs_le, φ.comp g₀, hφ_inj.comp hg₀_inj,
        hg₀_int.trans _ _ hφ_int, fun j ↦ ?_⟩
      obtain ⟨q, hq_hom, hqg⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp (hg₀_X j)
      refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨liftMap q,
        h_hom_lift 1 q hq_hom,
        ?_⟩
      change Ideal.Quotient.mk I (liftMap q) = φ (g₀ (X j))
      rw [← hqg]
      rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Homogeneous Noether normalization** for `MvPolynomial σ K` (`[Field K] [Infinite K]
[Fintype σ]`): every proper homogeneous ideal `I` admits `d ≤ Fintype.card σ` and an injective
integral `K`-algebra homomorphism `g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K ⧸ I`
preserving every graded piece, with `ringKrullDim (S ⧸ I) = d`. -/
theorem exists_homogeneous_noether_normalization {σ K : Type*} [Field K] [Infinite K] [Fintype σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hIne : I ≠ ⊤) :
    ∃ d ≤ Fintype.card σ,
      ∃ g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K ⧸ I,
        Function.Injective g ∧ g.IsIntegral ∧
        (∀ (m : ℕ) (b : MvPolynomial (Fin d) K), b.IsHomogeneous m →
          g b ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I m) ∧
        ringKrullDim (MvPolynomial σ K ⧸ I) = d := by
  let e := Fintype.equivFin σ
  let Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial (Fin (Fintype.card σ)) K :=
    MvPolynomial.renameEquiv K e
  let I' : Ideal (MvPolynomial (Fin (Fintype.card σ)) K) := I.map Φ.toRingHom
  have hI'_hom : I'.IsHomogeneous (homogeneousSubmodule (Fin (Fintype.card σ)) K) := by
    intro m p hp
    have hkey : (GradedRing.proj (homogeneousSubmodule (Fin (Fintype.card σ)) K) m p :
        MvPolynomial (Fin (Fintype.card σ)) K) = homogeneousComponent m p :=
      MvPolynomial.decomposition.decompose'_apply p m
    change (GradedRing.proj (homogeneousSubmodule (Fin (Fintype.card σ)) K) m p :
        MvPolynomial (Fin (Fintype.card σ)) K) ∈ I'
    rw [hkey]
    obtain ⟨q, hqI, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Φ.surjective).mp hp
    have hcomp_I : homogeneousComponent m q ∈ I := by
      have hproj : (GradedRing.proj (homogeneousSubmodule σ K) m q : MvPolynomial σ K) ∈ I :=
        hI m hqI
      have hkey2 : (GradedRing.proj (homogeneousSubmodule σ K) m q : MvPolynomial σ K) =
          homogeneousComponent m q := MvPolynomial.decomposition.decompose'_apply q m
      rwa [hkey2] at hproj
    have hcomm : homogeneousComponent m (Φ q) = Φ (homogeneousComponent m q) :=
      (MvPolynomial.rename_homogeneousComponent (φ := e) m q).symm
    rw [hcomm]
    exact Ideal.mem_map_of_mem _ hcomp_I
  have hI'_ne : I' ≠ ⊤ := by
    intro htop
    apply hIne
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : MvPolynomial (Fin (Fintype.card σ)) K) ∈ I' := htop ▸ Submodule.mem_top
    obtain ⟨q, hqI, hq1⟩ := (Ideal.mem_map_iff_of_surjective _ Φ.surjective).mp h1
    have hq_one : q = 1 := Φ.injective (hq1.trans (map_one Φ).symm)
    exact hq_one ▸ hqI
  obtain ⟨d, hd_le, g', hg'_inj, hg'_int, hg'_X⟩ :=
    exists_homogeneous_noether_normalization_fin (Fintype.card σ) I' hI'_hom hI'_ne
  let qEquiv : (MvPolynomial (Fin (Fintype.card σ)) K ⧸ I') ≃ₐ[K] (MvPolynomial σ K ⧸ I) :=
    (Ideal.quotientEquivAlg I I' Φ rfl).symm
  let g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K ⧸ I := qEquiv.toAlgHom.comp g'
  have hg_inj : Function.Injective g := qEquiv.injective.comp hg'_inj
  have hg_int : g.IsIntegral :=
    hg'_int.trans _ _ (RingHom.isIntegral_of_surjective _ qEquiv.surjective)
  have hg_X : ∀ j : Fin d,
      g (X j) ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I 1 := by
    intro j
    obtain ⟨q, hq_hom, hqg⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp (hg'_X j)
    refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
      ⟨Φ.symm q, hq_hom.rename_isHomogeneous, ?_⟩
    change Ideal.Quotient.mk I (Φ.symm q) = qEquiv (g' (X j))
    rw [← hqg]
    dsimp only [qEquiv]
    symm
    rw [AlgEquiv.symm_apply_eq]
    change Ideal.Quotient.mk I' q = Ideal.Quotient.mk I' (Φ (Φ.symm q))
    rw [Φ.apply_symm_apply]
  have hdim : ringKrullDim (MvPolynomial σ K ⧸ I) = d := by
    let _ : Algebra (MvPolynomial (Fin d) K) (MvPolynomial σ K ⧸ I) := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin d) K) (MvPolynomial σ K ⧸ I) := ⟨hg_int⟩
    have : FaithfulSMul (MvPolynomial (Fin d) K) (MvPolynomial σ K ⧸ I) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg_inj
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := MvPolynomial (Fin d) K),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨d, hd_le, g, hg_inj, hg_int, fun m b hb ↦ algHom_mem_quotientPiece_of_X g hg_X hb, hdim⟩

end HomogeneousNoetherNormalization

section MultiplicityRankBound

/-- Cumulative sum identity for multichoose:
`∑ j ∈ range (m + 1), d.multichoose j = (d + 1).multichoose m`. -/
private lemma sum_range_multichoose (d m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), d.multichoose j = (d + 1).multichoose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]

/-- Pochhammer identity `d! * (d + 1).multichoose m = (ascPochhammer ℕ d).eval (m + 1)`. -/
private lemma factorial_mul_multichoose_succ (d m : ℕ) :
    d.factorial * (d + 1).multichoose m = (ascPochhammer ℕ d).eval (m + 1) := by
  induction d with
  | zero => simp [ascPochhammer_zero]
  | succ d ih =>
    rw [ascPochhammer_succ_eval, ← ih, Nat.factorial_succ, Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : d + 1 + 1 + m - 1 = m + d + 1 := by omega
    have h2 : d + 1 + m - 1 = m + d := by omega
    rw [h1, h2]
    have hstep : (d + 1) * (m + d + 1).choose (d + 1) = (m + d + 1) * (m + d).choose d := by
      have h := Nat.add_one_mul_choose_eq (m + d) d
      linarith
    have hsym1 : (m + d + 1).choose m = (m + d + 1).choose (d + 1) := by
      have h := Nat.choose_symm_add (a := m) (b := d + 1)
      simpa [add_comm, add_assoc] using h
    have hsym2 : (m + d).choose m = (m + d).choose d := by
      have h := Nat.choose_symm_add (a := m) (b := d)
      simpa [add_comm] using h
    rw [hsym1, hsym2]
    calc
      (d + 1) * d.factorial * (m + d + 1).choose (d + 1)
          = d.factorial * ((d + 1) * (m + d + 1).choose (d + 1)) := by ring
      _ = d.factorial * ((m + d + 1) * (m + d).choose d) := by rw [hstep]
      _ = d.factorial * (m + d).choose d * (m + 1 + d) := by ring

private lemma monic_ascPochhammer (d : ℕ) : (ascPochhammer ℚ d).Monic := by
  induction d with
  | zero => simp [ascPochhammer_zero]
  | succ m ihm =>
    rw [ascPochhammer_succ_right]
    exact ihm.mul (Polynomial.monic_X_add_C (m : ℚ))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Multiplicity rank bound**: if `g : K[Fin d] →ₐ[K] S ⧸ I` preserves graded pieces and
`ringKrullDim (S ⧸ I) = d`, then any `r` homogeneous elements `a : Fin r → S ⧸ I` that are
linearly independent over `K[Fin d]` satisfy `r ≤ e(S / I)`. -/
theorem card_le_hsMultiplicity_of_linearIndependent {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (hIne : I ≠ ⊤)
    {d r : ℕ} (g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K ⧸ I)
    (hg_hom : ∀ (m : ℕ) (b : MvPolynomial (Fin d) K), b.IsHomogeneous m →
      g b ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I m)
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ I) = d)
    {deg : Fin r → ℕ} {a : Fin r → MvPolynomial σ K ⧸ I}
    (ha_hom : ∀ i, a i ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I (deg i))
    (ha_ind : ∀ c : Fin r → MvPolynomial (Fin d) K,
      (∑ i, g (c i) * a i = 0) → ∀ i, c i = 0) :
    r ≤ hsMultiplicity I := by
  classical
  obtain ⟨_, ⟨N, hN⟩, _, hdimI, htopI, _, _⟩ := hsPoly_structure_of_isHomogeneous I hI hIne
  have hdegI : (hsPoly I).natDegree = d := by
    have h : ((hsPoly I).natDegree : WithBot ℕ∞) = (d : WithBot ℕ∞) := hdimI.trans hdim
    exact_mod_cast h
  have hpiece_le : ∀ k : ℕ,
      ∑ i : Fin r, (if deg i ≤ k then d.multichoose (k - deg i) else 0) ≤
        Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k) := by
    intro k
    let S_k : Finset (Fin r) := Finset.univ.filter (fun i ↦ deg i ≤ k)
    let Ψ : (∀ i : S_k, homogeneousSubmodule (Fin d) K (k - deg i.1)) →ₗ[K]
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k :=
      { toFun := fun c ↦
          ⟨∑ i : S_k, g (c i).1 * a i.1, Submodule.sum_mem _ fun i _ ↦ by
            have hle : deg i.1 ≤ k := (Finset.mem_filter.mp i.2).2
            have hmul := TauCeti.GradedAlgebra.quotientPiece_mul_quotientPiece_le
              (𝒜 := homogeneousSubmodule σ K) (I := I) (k - deg i.1) (deg i.1)
              (Submodule.mul_mem_mul (hg_hom _ (c i).1 (c i).2) (ha_hom i.1))
            rwa [Nat.sub_add_cancel hle] at hmul⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
          simp [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun α c ↦ Subtype.ext <| by
          simp [map_smul, Finset.smul_sum] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have h0 : ∑ i : S_k, g (c i).1 * a i.1 = 0 := congrArg Subtype.val hc
      let c_ext : Fin r → MvPolynomial (Fin d) K := fun j ↦
        if hj : j ∈ S_k then (c ⟨j, hj⟩).1 else 0
      have h0_ext : ∑ j : Fin r, g (c_ext j) * a j = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S_k) (fun j _ hj ↦ by simp [c_ext, hj])]
        rw [← Finset.sum_attach S_k (f := fun j ↦ g (c_ext j) * a j)]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
        simp [c_ext, j.2]
      funext i
      apply Subtype.ext
      have hci := ha_ind c_ext h0_ext i.1
      simpa [c_ext, i.2] using hci
    have hfin := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rw [Module.finrank_pi_fintype] at hfin
    have hsum_eq :
        ∑ i : S_k, Module.finrank K (homogeneousSubmodule (Fin d) K (k - deg i.1)) =
          ∑ i : Fin r, if deg i ≤ k then d.multichoose (k - deg i) else 0 := by
      simp_rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
      rw [Finset.univ_eq_attach, Finset.sum_attach S_k (fun i ↦ d.multichoose (k - deg i)),
        Finset.sum_filter]
    rwa [hsum_eq] at hfin
  set M : ℕ := Finset.univ.sup deg
  let P_i (i : Fin r) : Polynomial ℚ :=
    (ascPochhammer ℚ d).comp (Polynomial.X + Polynomial.C (1 - (deg i : ℚ)))
  let R_poly : Polynomial ℚ :=
    Polynomial.C (d.factorial : ℚ) * hsPoly I - ∑ i : Fin r, P_i i
  have hPi_deg (i : Fin r) : (P_i i).natDegree = d := by
    dsimp only [P_i]
    rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  have hPi_coeff (i : Fin r) : (P_i i).coeff d = 1 := by
    have hmon : (P_i i).Monic :=
      (monic_ascPochhammer d).comp (Polynomial.monic_X_add_C _)
        (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
    rw [← hPi_deg i]
    exact hmon.leadingCoeff
  have hR_deg : R_poly.natDegree ≤ d := by
    dsimp only [R_poly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hdegI])
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (hPi_deg i).le
  have hR_nonneg : ∀ n > max N M, 0 ≤ R_poly.eval (n : ℚ) := by
    intro n hn
    have hnN : N < n := lt_of_le_of_lt (le_max_left _ _) hn
    have hnM : M < n := lt_of_le_of_lt (le_max_right _ _) hn
    have hcum_ge :
        ∑ k ∈ Finset.range (n + 1),
            (∑ i : Fin r, (if deg i ≤ k then (d.multichoose (k - deg i) : ℚ) else 0)) ≤
          (hsPoly I).eval (n : ℚ) := by
      rw [← hN n hnN, coeff_cumHilbSeries]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle := hpiece_le k
      have hcast : (∑ i : Fin r, (if deg i ≤ k then (d.multichoose (k - deg i) : ℚ) else 0)) =
          ((∑ i : Fin r, if deg i ≤ k then d.multichoose (k - deg i) else 0 : ℕ) : ℚ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hcast]
      exact_mod_cast hle
    have hterm (i : Fin r) :
        (d.factorial : ℚ) *
          ∑ k ∈ Finset.range (n + 1),
            (if deg i ≤ k then (d.multichoose (k - deg i) : ℚ) else 0) =
          (P_i i).eval (n : ℚ) := by
      have hdi_n : deg i ≤ n := (Finset.le_sup (Finset.mem_univ i)).trans hnM.le
      have hsum_eq :
          ∑ k ∈ Finset.range (n + 1),
            (if deg i ≤ k then (d.multichoose (k - deg i) : ℚ) else 0) =
          ∑ j ∈ Finset.range (n - deg i + 1), (d.multichoose j : ℚ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k - deg i) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
          rw [Finset.mem_range] at hk1 ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨j + deg i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
            Nat.add_sub_cancel j _⟩
        · intro _ _; rfl
      rw [hsum_eq]
      have hnat : d.factorial * ∑ j ∈ Finset.range (n - deg i + 1), d.multichoose j =
          (ascPochhammer ℕ d).eval (n - deg i + 1) := by
        rw [sum_range_multichoose, factorial_mul_multichoose_succ]
      have hcast : ((d.factorial : ℚ) *
          ∑ j ∈ Finset.range (n - deg i + 1), (d.multichoose j : ℚ)) =
          (((ascPochhammer ℕ d).eval (n - deg i + 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [hcast, ascPochhammer_eval_cast]
      dsimp only [P_i]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      congr 1
      rw [Nat.cast_add, Nat.cast_sub hdi_n, Nat.cast_one]
      ring
    have hmul := mul_le_mul_of_nonneg_left hcum_ge (by positivity : (0 : ℚ) ≤ d.factorial)
    rw [Finset.sum_comm, Finset.mul_sum] at hmul
    simp_rw [hterm] at hmul
    dsimp only [R_poly]
    have hsum_eval : (∑ i : Fin r, P_i i).eval (n : ℚ) = ∑ i : Fin r, (P_i i).eval (n : ℚ) :=
      map_sum (Polynomial.evalRingHom (n : ℚ)) _ _
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hsum_eval]
    linarith
  have hcoeff := coeff_nonneg_of_eventually_eval_nonneg hR_deg ⟨max N M, hR_nonneg⟩
  dsimp only [R_poly] at hcoeff
  have hsum_coeff : (∑ i : Fin r, P_i i).coeff d = ∑ i : Fin r, (P_i i).coeff d :=
    map_sum (Polynomial.lcoeff ℚ d) _ _
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hsum_coeff] at hcoeff
  have hr_eq : ∑ i : Fin r, (P_i i).coeff d = (r : ℚ) := by simp [hPi_coeff]
  rw [hr_eq, sub_nonneg, ← hdegI, ← Polynomial.leadingCoeff, htopI] at hcoeff
  exact_mod_cast hcoeff

end MultiplicityRankBound

section GradedComponentsAndIntegrality

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Degree-`m` homogeneous projection on `MvPolynomial σ K ⧸ I` for a homogeneous ideal `I`. -/
def quotientHomogComp {σ K : Type*} [CommRing K] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (m : ℕ) :
    (MvPolynomial σ K ⧸ I) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
  Submodule.liftQ (I.restrictScalars K)
    ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (homogeneousComponent m))
    (fun f hf ↦ by
      change Ideal.Quotient.mk I (homogeneousComponent m f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hproj : (GradedRing.proj (homogeneousSubmodule σ K) m f : MvPolynomial σ K) ∈ I :=
        hI m hf
      have hkey : (GradedRing.proj (homogeneousSubmodule σ K) m f : MvPolynomial σ K) =
          homogeneousComponent m f := MvPolynomial.decomposition.decompose'_apply f m
      rwa [hkey] at hproj)

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem quotientHomogComp_mk {σ K : Type*} [CommRing K] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (m : ℕ) (f : MvPolynomial σ K) :
    quotientHomogComp hI m (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I (homogeneousComponent m f) := by
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem quotientHomogComp_of_mem_quotientPiece {σ K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {m k : ℕ} {a : MvPolynomial σ K ⧸ I}
    (ha : a ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k) :
    quotientHomogComp hI m a = if m = k then a else 0 := by
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  rw [quotientHomogComp_mk]
  have hf' : f.IsHomogeneous k := hf
  split_ifs with hmk
  · subst hmk
    rw [homogeneousComponent_eq_self hf']
  · have hz : homogeneousComponent m f = 0 := by
      ext s
      rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hdeg
      · exact hf'.coeff_eq_zero fun heq ↦ hmk (hdeg.symm.trans heq)
      · rfl
    rw [hz, map_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem quotientHomogComp_algHom {σ K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {d : ℕ} (g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K ⧸ I)
    (hg_hom : ∀ (k : ℕ) (b : MvPolynomial (Fin d) K), b.IsHomogeneous k →
      g b ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k)
    (m : ℕ) (b : MvPolynomial (Fin d) K) :
    quotientHomogComp hI m (g b) = g (homogeneousComponent m b) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent b]
  rw [map_sum, map_sum, Finset.sum_eq_single m]
  · simp [quotientHomogComp_of_mem_quotientPiece hI
      (hg_hom m _ (homogeneousComponent_isHomogeneous m b))]
  · intro k _ hkm
    rw [quotientHomogComp_of_mem_quotientPiece hI
      (hg_hom k _ (homogeneousComponent_isHomogeneous k b))]
    simp [Ne.symm hkm]
  · intro hm
    rw [Finset.mem_range] at hm
    rw [homogeneousComponent_eq_zero m b (by omega), map_zero, map_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem quotientHomogComp_algHom_mul_one {σ K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {d : ℕ} (g : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K ⧸ I)
    (hg_hom : ∀ (k : ℕ) (b : MvPolynomial (Fin d) K), b.IsHomogeneous k →
      g b ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k)
    (m : ℕ) (b : MvPolynomial (Fin d) K) {z : MvPolynomial σ K ⧸ I}
    (hz : z ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I 1) :
    quotientHomogComp hI (m + 1) (g b * z) = g (homogeneousComponent m b) * z := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent b]
  rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single m]
  · have hmem := TauCeti.GradedAlgebra.quotientPiece_mul_quotientPiece_le
      (𝒜 := homogeneousSubmodule σ K) (I := I) m 1
      (Submodule.mul_mem_mul (hg_hom m _ (homogeneousComponent_isHomogeneous m b)) hz)
    simp [quotientHomogComp_of_mem_quotientPiece hI hmem]
  · intro k _ hkm
    have hmem := TauCeti.GradedAlgebra.quotientPiece_mul_quotientPiece_le
      (𝒜 := homogeneousSubmodule σ K) (I := I) k 1
      (Submodule.mul_mem_mul (hg_hom k _ (homogeneousComponent_isHomogeneous k b)) hz)
    rw [quotientHomogComp_of_mem_quotientPiece hI hmem]
    simp [Ne.symm hkm]
  · intro hm
    rw [Finset.mem_range] at hm
    rw [homogeneousComponent_eq_zero m b (by omega), map_zero, zero_mul, map_zero]

/-- If `g : B →ₐ[K] A` is an injective integral homomorphism from `B = MvPolynomial (Fin d) K`
into an integral domain `A` and `g b₂ * a = g b₁` with `b₂ ≠ 0`, then `a ∈ Set.range g`. -/
theorem mem_range_of_mul_eq_algHom {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {d : ℕ} (g : MvPolynomial (Fin d) K →ₐ[K] A)
    (hg_inj : Function.Injective g) (hg_int : g.IsIntegral)
    {a : A} {b₁ b₂ : MvPolynomial (Fin d) K} (hb₂ : b₂ ≠ 0) (heq : g b₂ * a = g b₁) :
    a ∈ Set.range g := by
  let _ : Algebra (MvPolynomial (Fin d) K) A := g.toRingHom.toAlgebra
  have : Module.IsTorsionFree (MvPolynomial (Fin d) K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hg_inj
  have ha_int : IsIntegral (MvPolynomial (Fin d) K) a := hg_int a
  let p : Polynomial (MvPolynomial (Fin d) K) :=
    Polynomial.C b₂ * Polynomial.X - Polynomial.C b₁
  have hp_root : Polynomial.aeval a p = 0 := by
    dsimp only [p]
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change g b₂ * a - g b₁ = 0
    exact sub_eq_zero.mpr heq
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial _ ↦ q.coeff 1) h0
    exact hb₂ (by simpa [p] using hc)
  have hdvd : minpoly (MvPolynomial (Fin d) K) a ∣ p :=
    minpoly.isIntegrallyClosed_dvd ha_int hp_root
  have hdeg_le : (minpoly (MvPolynomial (Fin d) K) a).natDegree ≤ 1 := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hp_ne
    have h2 : p.natDegree ≤ 1 := by
      dsimp only [p]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    exact h1.trans h2
  have hdeg_pos : 0 < (minpoly (MvPolynomial (Fin d) K) a).natDegree :=
    minpoly.natDegree_pos ha_int
  have hdeg1 : (minpoly (MvPolynomial (Fin d) K) a).natDegree = 1 := by omega
  have hmon := minpoly.monic ha_int
  have hlin : minpoly (MvPolynomial (Fin d) K) a =
      Polynomial.X + Polynomial.C ((minpoly (MvPolynomial (Fin d) K) a).coeff 0) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rcases k with _ | _ | k
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
      change (minpoly (MvPolynomial (Fin d) K) a).coeff 1 = Polynomial.X.coeff 1
      rw [Polynomial.coeff_X_one, ← hdeg1]
      exact hmon.leadingCoeff
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X,
        show (1 : ℕ) ≠ k + 2 by omega, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hroot := minpoly.aeval (MvPolynomial (Fin d) K) a
  rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
  refine ⟨-((minpoly (MvPolynomial (Fin d) K) a).coeff 0), ?_⟩
  rw [map_neg]
  exact eq_of_sub_eq_zero (by linear_combination -hroot)

/-- UFD cancellation for squares: if `f` is squarefree and `b ^ 2 ∣ a ^ 2 * f`, then `b ∣ a`. -/
theorem dvd_of_sq_dvd_sq_mul_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b f : R} (hf : Squarefree f) (hdvd : b ^ 2 ∣ a ^ 2 * f) :
    b ∣ a := by
  induction b using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ =>
    rw [zero_pow (by omega), zero_dvd_iff, mul_eq_zero, sq_eq_zero_iff] at hdvd
    rcases hdvd with rfl | hf0
    · exact dvd_refl 0
    · exact (hf.ne_zero hf0).elim
  | h₂ u hu => exact hu.dvd
  | h₃ b' p hb' hp ih =>
    have hp_sq_dvd : p ^ 2 ∣ a ^ 2 * f :=
      dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _) hdvd
    have hp_dvd_a : p ∣ a := by
      by_contra hnot
      have hp_dvd_af : p ∣ a ^ 2 * f := dvd_trans (dvd_pow_self p (by omega)) hp_sq_dvd
      have hp_not_a2 : ¬ p ∣ a ^ 2 := fun h ↦ hnot (hp.dvd_of_dvd_pow h)
      have hp_dvd_f : p ∣ f := (hp.dvd_or_dvd hp_dvd_af).resolve_left hp_not_a2
      obtain ⟨f', rfl⟩ := hp_dvd_f
      obtain ⟨q, hq⟩ := hp_sq_dvd
      have hq' : p * q = a ^ 2 * f' := mul_left_cancel₀ hp.ne_zero (by linear_combination -hq)
      have hp_dvd_af' : p ∣ a ^ 2 * f' := ⟨q, hq'.symm⟩
      have hp_dvd_f' : p ∣ f' := (hp.dvd_or_dvd hp_dvd_af').resolve_left hp_not_a2
      obtain ⟨f'', rfl⟩ := hp_dvd_f'
      exact (squarefree_iff_no_irreducibles hf.ne_zero).mp hf p hp.irreducible
        ⟨f'', by ring⟩
    obtain ⟨a', rfl⟩ := hp_dvd_a
    have hsub : b' ^ 2 ∣ a' ^ 2 * f := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) ?_⟩
      linear_combination hq
    exact mul_dvd_mul_left p (ih hsub)

/-- The height of an ideal generated by two linearly independent linear forms is `2`. -/
theorem height_span_pair_linearForms {σ K : Type*} [Field K] [Finite σ]
    {x y : MvPolynomial σ K} (hx : x ∈ linearForms σ K) (hy : y ∈ linearForms σ K)
    (hind : LinearIndependent K ![x, y]) :
    (Ideal.span ({x, y} : Set (MvPolynomial σ K))).height = 2 := by
  have hx0 : x ≠ 0 := by
    have := hind.ne_zero 0
    simpa using this
  have hx_prime : Prime x :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_mem_linearForms hx hx0)
  have hy_not_x : y ∉ Ideal.span ({x} : Set (MvPolynomial σ K)) := by
    intro hmem
    have hsub : (K ∙ x) ≤ linearForms σ K := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hx
    have hy_in : y ∈ Ideal.span ((K ∙ x : Submodule K (MvPolynomial σ K)) : Set _) := by
      rwa [ideal_span_coe_submodule_eq]
    have hy_span := (mem_ideal_span_subspace_iff_mem hsub hy).mp hy_in
    rcases Submodule.mem_span_singleton.mp hy_span with ⟨c, hc⟩
    have hdep := Fintype.linearIndependent_iff.mp hind ![c, -1] (by
      simp [Fin.sum_univ_two, hc])
    have h1 := hdep 1
    simp at h1
  have hxy_prime : (Ideal.span ({x, y} : Set (MvPolynomial σ K))).IsPrime :=
    isPrime_span_pair_linearForms hx hy
  have hreg : IsRingRegularSequence (MvPolynomial σ K) [x, y] := by
    change RingTheory.Sequence.IsRegular (MvPolynomial σ K) [x, y]
    rw [TauCeti.isRegular_cons_iff_isRegular_quotient]
    refine ⟨IsSMulRegular.of_ne_zero hx0, ?_⟩
    simp only [List.map_cons, List.map_nil]
    rw [TauCeti.isRegular_cons_iff_isRegular_quotient]
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hmem : y * (p - q) ∈ Ideal.span ({x} : Set (MvPolynomial σ K)) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
        exact hab
      rw [Ideal.mem_span_singleton] at hmem
      have hdvd : x ∣ p - q :=
        (hx_prime.dvd_or_dvd hmem).resolve_left
          (fun hdx ↦ hy_not_x (Ideal.mem_span_singleton.mpr hdx))
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        sub_eq_zero] at hdvd
      exact hdvd
    · simp only [List.map_nil]
      have hproper : Ideal.span ({Ideal.Quotient.mk (Ideal.span {x}) y} :
          Set (MvPolynomial σ K ⧸ Ideal.span {x})) ≠ ⊤ := by
        intro htop
        apply hxy_prime.ne_top
        rw [Ideal.eq_top_iff_one] at htop ⊢
        have hmap : Ideal.span ({Ideal.Quotient.mk (Ideal.span {x}) y} :
              Set (MvPolynomial σ K ⧸ Ideal.span {x})) =
            (Ideal.span ({y} : Set (MvPolynomial σ K))).map
              (Ideal.Quotient.mk (Ideal.span {x})) := by
          rw [Ideal.map_span, Set.image_singleton]
        rw [hmap] at htop
        have hcomap : (1 : MvPolynomial σ K) ∈
            ((Ideal.span ({y} : Set _)).map (Ideal.Quotient.mk (Ideal.span {x}))).comap
              (Ideal.Quotient.mk (Ideal.span {x})) := Ideal.mem_comap.mpr htop
        rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
          sup_comm, ← Ideal.span_union, Set.singleton_union] at hcomap
        exact hcomap
      have : Nontrivial ((MvPolynomial σ K ⧸ Ideal.span {x}) ⧸
          Ideal.span ({Ideal.Quotient.mk (Ideal.span {x}) y} :
            Set (MvPolynomial σ K ⧸ Ideal.span {x}))) :=
        Ideal.Quotient.nontrivial_iff.mpr hproper
      exact RingTheory.Sequence.IsRegular.nil _ _
  have hht := (associatedPrimes_eq_minimalPrimes_and_height_of_isWeaklyRegular
    hreg.toIsWeaklyRegular).2 (Ideal.span {x, y}) (by
      rw [ofList_pair_eq_span, Ideal.minimalPrimes_eq_subsingleton_self]
      exact Set.mem_singleton _)
  simpa using hht

/-- Two prime ideals `Q ≤ P` in `MvPolynomial σ K` with equal finite height are equal. -/
theorem eq_of_le_of_height_eq_of_isPrime {σ K : Type*} [Field K] [Finite σ]
    {Q P : Ideal (MvPolynomial σ K)} [Q.IsPrime] [P.IsPrime]
    (hQP : Q ≤ P) (hht : Q.height = P.height) : Q = P := by
  by_contra hne
  have hlt : Q < P := lt_of_le_of_ne hQP hne
  have hdim_lt := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  have hQ_eq := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Q
  have hP_eq := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ringKrullDim (MvPolynomial σ K) = N := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    exact ⟨Nat.card σ, rfl⟩
  obtain ⟨dQ, hdQ⟩ : ∃ dQ : ℕ, ringKrullDim (MvPolynomial σ K ⧸ Q) = dQ :=
    ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg K _⟩
  obtain ⟨dP, hdP⟩ : ∃ dP : ℕ, ringKrullDim (MvPolynomial σ K ⧸ P) = dP :=
    ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg K _⟩
  have hP_fin : P.height ≠ ⊤ := by
    intro htop
    rw [htop, hdP, hN] at hP_eq
    have hbot : (⊤ : ℕ∞) + (dP : ℕ∞) = ⊤ := top_add (dP : ℕ∞)
    exact (WithBot.coe_injective.ne (ENat.natCast_ne_top N)).symm (by simpa [hbot] using hP_eq)
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hP_fin
  rw [← hh, hdP, hN] at hP_eq
  rw [hht, ← hh, hdQ, hN] at hQ_eq
  rw [hdP, hdQ] at hdim_lt
  have h1 : h + dP = N := by exact_mod_cast hP_eq
  have h2 : h + dQ = N := by exact_mod_cast hQ_eq
  have h3 : dP + 1 ≤ dQ := by exact_mod_cast hdim_lt
  omega

/-- Exact `finrank` identity for the degree-1 quotient piece `quotientPiece P 1`. -/
theorem finrank_inf_linearForms_add_quotientPiece_one {σ K : Type*} [Field K] [Fintype σ]
    (P : Ideal (MvPolynomial σ K)) :
    Module.finrank K (P.restrictScalars K ⊓ linearForms σ K : Submodule K (MvPolynomial σ K)) +
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 1) =
    Fintype.card σ := by
  let f : linearForms σ K →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 1 :=
    ((Ideal.Quotient.mkₐ K P).toLinearMap.domRestrict (linearForms σ K)).codRestrict _ fun x ↦
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ x.2
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
    exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  have hker_eq : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (P.restrictScalars K ⊓ linearForms σ K : Submodule K (MvPolynomial σ K))
        := by
    let e : LinearMap.ker f ≃ₗ[K]
        (P.restrictScalars K ⊓ linearForms σ K : Submodule K (MvPolynomial σ K)) :=
      { toFun := fun ⟨⟨y, hy⟩, hker⟩ ↦
          ⟨y, Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hker), hy⟩
        invFun := fun ⟨y, hyP, hylin⟩ ↦
          ⟨⟨y, hylin⟩, Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hyP)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  have htot := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hker_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, add_comm] at htot
  simpa [Nat.multichoose_eq] using htot

end GradedComponentsAndIntegrality

end Papers.arxiv_2203_05532

end
