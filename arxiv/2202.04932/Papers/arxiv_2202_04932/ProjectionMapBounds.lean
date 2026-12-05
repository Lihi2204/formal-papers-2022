module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04932.ProjectionMap
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Generic Coprimality, Independence, and Dimension Recovery for `projMap`

This module completes Section 2.3 of Peleg–Shpilka (arXiv:2202.04932), proving Claims 2.16, 2.17,
and 2.19 for the projection homomorphism `projMap` defined in `ProjectionMap.lean`.

## Main results

* `Papers.arxiv_2202_04932.projMap_common_factor_mem_z`: Claim 2.16 (`cla:res-z-ampping`).
* `Papers.arxiv_2202_04932.projMap_linearIndependent_ae`: Claim 2.17 (`cla:still-indep`).
* `Papers.arxiv_2202_04932.finrank_minSpaceSet_le_of_projMap`: Claim 2.19 (`cla:z-map-dimension`).
* `Papers.arxiv_2202_04932.finrank_minSpaceSet_le_of_projMap_zero`: `Δ = 0` companion bound.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial MeasureTheory

/-! ### Claims 2.16 and 2.17 (`cla:res-z-ampping`, `cla:still-indep`) -/

/-- Helper via Gauss's lemma for a `NormalizedGCDMonoid`: if `f, g ∈ R[X]` share no common
irreducible factor in `R[X]`, then they are coprime in `(FractionRing R)[X]`. -/
private lemma isCoprime_map_fractionRing_aux {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [UniqueFactorizationMonoid R] {f g : Polynomial R}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hno : ∀ P : Polynomial R, Irreducible P → ¬ (P ∣ f ∧ P ∣ g)) :
    IsCoprime (f.map (algebraMap R (FractionRing R))) (g.map (algebraMap R (FractionRing R))) := by
  classical
  let K := FractionRing R
  let fK := f.map (algebraMap R K)
  let gK := g.map (algebraMap R K)
  have hfK : fK ≠ 0 := fun h0 =>
    hf (Polynomial.map_injective _ (IsFractionRing.injective R K) (by simpa [fK] using h0))
  have hgK : gK ≠ 0 := fun h0 =>
    hg (Polynomial.map_injective _ (IsFractionRing.injective R K) (by simpa [gK] using h0))
  by_contra hnot
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd fK gK) := by
    intro hu
    apply hnot
    refine ⟨EuclideanDomain.gcdA fK gK * ((hu.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K),
      EuclideanDomain.gcdB fK gK * ((hu.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab fK gK
    calc EuclideanDomain.gcdA fK gK * ((hu.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K) * fK +
          EuclideanDomain.gcdB fK gK * ((hu.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K) * gK
        = (fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK) *
            ((hu.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K) := by ring
      _ = EuclideanDomain.gcd fK gK * ((hu.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K) := by
          rw [← hbez]
      _ = 1 := hu.mul_val_inv
  have hgcd_ne : EuclideanDomain.gcd fK gK ≠ 0 := fun h0 =>
    hfK (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left fK gK))
  obtain ⟨h, hh_irr, hh_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne
  have hh_fK : h ∣ fK := hh_dvd.trans (EuclideanDomain.gcd_dvd_left fK gK)
  have hh_gK : h ∣ gK := hh_dvd.trans (EuclideanDomain.gcd_dvd_right fK gK)
  let hR := (IsLocalization.integerNormalization (nonZeroDivisors R) h).primPart
  have hR_prim : hR.IsPrimitive := Polynomial.isPrimitive_primPart _
  have hR_assoc : Associated (hR.map (algebraMap R K)) h := by
    obtain ⟨c, hc, hce⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) h
    have hnorm_eq :=
      (IsLocalization.integerNormalization (nonZeroDivisors R) h).eq_C_content_mul_primPart
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hca : (algebraMap R K c) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0
    have hcont0 : (IsLocalization.integerNormalization (nonZeroDivisors R) h).content ≠ 0 := by
      intro h0
      rw [Polynomial.content_eq_zero_iff] at h0
      rw [h0, Polynomial.map_zero] at hce
      have h1 : Polynomial.C (algebraMap R K c) * h = 0 := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R K (Polynomial K),
          ← Algebra.smul_def]
        exact hce.symm
      exact hh_irr.ne_zero ((mul_eq_zero.mp h1).resolve_left (by simp [hca]))
    have hunit : IsUnit (Polynomial.C ((algebraMap R K)
        (IsLocalization.integerNormalization (nonZeroDivisors R) h).content /
        algebraMap R K c)) := by
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (div_ne_zero ?_ hca))
      exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hcont0
    refine ⟨hunit.unit, ?_⟩
    have hmap := congrArg (Polynomial.map (algebraMap R K)) hnorm_eq
    rw [Polynomial.map_mul, Polynomial.map_C, hce, Algebra.smul_def] at hmap
    change hR.map (algebraMap R K) *
        Polynomial.C (algebraMap R K
          (IsLocalization.integerNormalization (nonZeroDivisors R) h).content /
          algebraMap R K c) = h
    rw [div_eq_mul_inv, Polynomial.C_mul, ← mul_assoc, mul_comm (hR.map _), ← hmap,
      IsScalarTower.algebraMap_apply R K (Polynomial K), Polynomial.algebraMap_eq,
      mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hca, Polynomial.C_1, one_mul]
  have hR_irrK : Irreducible (hR.map (algebraMap R K)) :=
    (Associated.irreducible_iff hR_assoc).mpr hh_irr
  have hR_irr : Irreducible hR :=
    (hR_prim.irreducible_iff_irreducible_map_fraction_map (K := K)).mpr hR_irrK
  have hR_dvd_f : hR ∣ f :=
    hR_prim.dvd_of_fraction_map_dvd_fraction_map (K := K) (hR_assoc.dvd_iff_dvd_left.mpr hh_fK)
  have hR_dvd_g : hR ∣ g :=
    hR_prim.dvd_of_fraction_map_dvd_fraction_map (K := K) (hR_assoc.dvd_iff_dvd_left.mpr hh_gK)
  exact hno hR hR_irr ⟨hR_dvd_f, hR_dvd_g⟩

/-- Helper via Gauss's lemma: if two polynomials in `R[X]` over a UFD `R` share no common
irreducible factor in `R[X]`, they are coprime in `(FractionRing R)[X]`. -/
private lemma isCoprime_map_fractionRing_of_no_common_irred {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g : Polynomial R} (hf : f ≠ 0) (hg : g ≠ 0)
    (hno : ∀ P : Polynomial R, Irreducible P → ¬ (P ∣ f ∧ P ∣ g)) :
    IsCoprime (f.map (algebraMap R (FractionRing R))) (g.map (algebraMap R (FractionRing R))) := by
  classical
  let normInst : NormalizationMonoid R :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  let gcdInst : NormalizedGCDMonoid R :=
    @UniqueFactorizationMonoid.toNormalizedGCDMonoid R _ _ normInst
  exact @isCoprime_map_fractionRing_aux R _ _ gcdInst _ f g hf hg hno

/-- If every monomial in `q : MvPolynomial (Fin (n + 1)) ℂ` uses only the last variable
`zVar n = X (Fin.last n)`, then `q ∈ polySubalg (span {zVar n})`. -/
private lemma mem_polySubalg_zVar_of_support {n : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hq : ∀ m ∈ q.support, ∀ i : Fin n, m i.castSucc = 0) :
    q ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
  rw [q.as_sum]
  refine Subalgebra.sum_mem _ fun m hm => ?_
  have hm_eq : m = Finsupp.single (Fin.last n) (m (Fin.last n)) := by
    ext k
    cases k using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [hq m hm i, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]
  rw [hm_eq, ← C_mul_X_pow_eq_monomial]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact Subalgebra.algebraMap_mem _ (q.coeff (Finsupp.single (Fin.last n) (m (Fin.last n))))
  · exact Algebra.subset_adjoin (Submodule.subset_span (Set.mem_singleton (zVar n)))

/-- Split `MvPolynomial (Fin n) ℂ` as univariate polynomials in `X j`. -/
private noncomputable def splitVar {n : ℕ} (j : Fin n) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial {i : Fin n // i ≠ j} ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe j).symm).trans
    (MvPolynomial.optionEquivLeft ℂ _)

/-- Split `MvPolynomial (Fin (n + 1)) ℂ` as univariate polynomials in `X j.castSucc`. -/
private noncomputable def splitVar1 {n : ℕ} (j : Fin n) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ]
      Polynomial (MvPolynomial {i : Fin (n + 1) // i ≠ j.castSucc} ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe j.castSucc).symm).trans
    (MvPolynomial.optionEquivLeft ℂ _)

/-- If `(splitVar1 j q).natDegree = 0`, then no monomial in `q` involves `X j.castSucc`. -/
private lemma coeff_castSucc_eq_zero_of_splitVar1_natDegree_eq_zero {n : ℕ} (j : Fin n)
    {q : MvPolynomial (Fin (n + 1)) ℂ} (hdeg : (splitVar1 j q).natDegree = 0)
    {m : Fin (n + 1) →₀ ℕ} (hm : m ∈ q.support) : m j.castSucc = 0 := by
  by_contra hpos
  have hce : (splitVar1 j q).coeff (m j.castSucc) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 : (splitVar1 j q).coeff (m j.castSucc) =
      ∑ d ∈ q.support,
        if d j.castSucc = m j.castSucc then
          monomial ((d.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm).some) (q.coeff d)
        else 0 := by
    conv_lhs =>
      rw [q.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [splitVar1, AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial,
      optionEquivLeft_monomial, Polynomial.coeff_monomial]
    have hnone : (d.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm) none = d j.castSucc := by
      rw [Finsupp.mapDomain_equiv_apply]; simp
    rw [hnone, Finsupp.single_apply]
  have hcm : ((splitVar1 j q).coeff (m j.castSucc)).coeff
      ((m.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm).some) = q.coeff m := by
    rw [h1, coeff_sum, Finset.sum_eq_single m]
    · simp
    · intro d _ hdm
      split_ifs with hdj
      · have hne_some : (d.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm).some ≠
            (m.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm).some := by
          intro heq_s
          apply hdm
          apply Finsupp.mapDomain_injective (Equiv.optionSubtypeNe j.castSucc).symm.injective
          ext x
          cases x with
          | none =>
            have hd' : (d.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm) none =
                d j.castSucc := by
              rw [Finsupp.mapDomain_equiv_apply]; simp
            have hm' : (m.mapDomain (Equiv.optionSubtypeNe j.castSucc).symm) none =
                m j.castSucc := by
              rw [Finsupp.mapDomain_equiv_apply]; simp
            rw [hd', hm', hdj]
          | some k => exact congrFun (congrArg DFunLike.coe heq_s) k
        rw [coeff_monomial]
        split_ifs with h
        · exact absurd h hne_some
        · rfl
      · simp
    · intro hnot; exact absurd hm hnot
  have h0 : q.coeff m = 0 := by simpa [hce] using hcm.symm
  exact (MvPolynomial.mem_support_iff.mp hm) h0

/-- Coordinate projection on all variables other than `X j` (`Δ ≤ j`). -/
private noncomputable def coordProjSub {n Δ : ℕ} (j : Fin n) (α : Fin Δ → ℂ) :
    MvPolynomial {i : Fin n // i ≠ j} ℂ →ₐ[ℂ]
      MvPolynomial {i : Fin (n + 1) // i ≠ j.castSucc} ℂ :=
  MvPolynomial.aeval fun i =>
    if hi : i.1.val < Δ then
      C (α ⟨i.1.val, hi⟩) * X ⟨Fin.last n, (Fin.castSucc_ne_last j).symm⟩
    else X ⟨i.1.castSucc, fun h => i.2 (Fin.castSucc_injective _ h)⟩

private lemma splitVar1_coordProj {n Δ : ℕ} (j : Fin n) (hj : Δ ≤ j.val)
    (α : Fin Δ → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    splitVar1 j (coordProj α p) =
      (splitVar j p).map (coordProjSub j α).toRingHom := by
  have hcomp : (splitVar1 j).toAlgHom.comp (coordProj α) =
      (Polynomial.mapAlgHom (coordProjSub j α)).comp (splitVar j).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i.val < Δ := Nat.not_lt_of_ge hj
      simp [splitVar1, splitVar, coordProj_X, hnot]
    · have hne1 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
      have hopt : (Equiv.optionSubtypeNe j).symm i = some ⟨i, hij⟩ := by
        apply (Equiv.optionSubtypeNe j).injective; rw [Equiv.apply_symm_apply]; rfl
      have hopt1 : (Equiv.optionSubtypeNe j.castSucc).symm i.castSucc =
          some ⟨i.castSucc, hne1⟩ := by
        apply (Equiv.optionSubtypeNe j.castSucc).injective; rw [Equiv.apply_symm_apply]; rfl
      have hoptL : (Equiv.optionSubtypeNe j.castSucc).symm (Fin.last n) =
          some ⟨Fin.last n, (Fin.castSucc_ne_last j).symm⟩ := by
        apply (Equiv.optionSubtypeNe j.castSucc).injective; rw [Equiv.apply_symm_apply]; rfl
      by_cases hi : i.val < Δ
      · simp [splitVar1, splitVar, coordProj_X, coordProjSub, rename_zVar, hi, hopt, hoptL]
      · simp [splitVar1, splitVar, coordProj_X, coordProjSub, hi, hopt, hopt1]
  exact AlgHom.congr_fun hcomp p

private lemma volume_coordProjSub_eq_zero {n Δ : ℕ} (hΔ : Δ ≤ n) (j : Fin n)
    {r : MvPolynomial {i : Fin n // i ≠ j} ℂ} (hr : r ≠ 0) :
    volume {α : Fin Δ → ℝ | coordProjSub j (fun i => (α i : ℂ)) r = 0} = 0 := by
  let r' : MvPolynomial (Fin n) ℂ := rename Subtype.val r
  have hr' : r' ≠ 0 := fun h0 => hr ((MvPolynomial.rename_injective _ Subtype.val_injective)
    (by simpa [r'] using h0))
  have hsub : {α : Fin Δ → ℝ | coordProjSub j (fun i => (α i : ℂ)) r = 0} ⊆
      {α : Fin Δ → ℝ | coordProj (fun i => (α i : ℂ)) r' = 0} := by
    intro α hα
    have hcomp : (coordProj (fun i => (α i : ℂ))).comp (rename Subtype.val) =
        (rename Subtype.val).comp (coordProjSub j (fun i => (α i : ℂ))) := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : i.1.val < Δ
      · simp only [AlgHom.comp_apply, rename_X, coordProj_X, coordProjSub, aeval_X, hi,
          ↓reduceDIte, map_mul, rename_C]
        rfl
      · simp [coordProj_X, coordProjSub, hi]
    have heq := AlgHom.congr_fun hcomp r
    simp only [AlgHom.comp_apply] at heq
    change coordProj (fun i => (α i : ℂ)) r' = 0
    rw [heq, hα, map_zero]
  exact measure_mono_null hsub (volume_coordProj_eq_zero hΔ hr')

private lemma splitVar1_coordProj_lt_natDegree_zero {n Δ : ℕ} (i : Fin n)
    (hi : i.val < Δ) (α : Fin Δ → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (splitVar1 i (coordProj α p)).natDegree = 0 := by
  have hmem : ∀ q : MvPolynomial (Fin n) ℂ,
      ∃ c, splitVar1 i (coordProj α q) = Polynomial.C c := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨C c, by simp [splitVar1]⟩
    | add q₁ q₂ h1 h2 =>
      rcases h1 with ⟨c₁, h1⟩; rcases h2 with ⟨c₂, h2⟩
      exact ⟨c₁ + c₂, by rw [map_add, map_add, h1, h2, Polynomial.C_add]⟩
    | mul_X q k hq =>
      rcases hq with ⟨c₁, hq⟩
      by_cases hk : k.val < Δ
      · have hoptL : (Equiv.optionSubtypeNe i.castSucc).symm (Fin.last n) =
            some ⟨Fin.last n, (Fin.castSucc_ne_last i).symm⟩ := by
          apply (Equiv.optionSubtypeNe i.castSucc).injective; rw [Equiv.apply_symm_apply]; rfl
        refine ⟨c₁ * (C (α ⟨k.val, hk⟩) * X ⟨Fin.last n, (Fin.castSucc_ne_last i).symm⟩), ?_⟩
        rw [map_mul, map_mul, hq]
        simp [splitVar1, coordProj_X, rename_zVar, hk, hoptL]
      · have hne : k.castSucc ≠ i.castSucc := fun h => by
          have := congrArg Fin.val (Fin.castSucc_injective _ h); omega
        have hopt : (Equiv.optionSubtypeNe i.castSucc).symm k.castSucc =
            some ⟨k.castSucc, hne⟩ := by
          apply (Equiv.optionSubtypeNe i.castSucc).injective; rw [Equiv.apply_symm_apply]; rfl
        refine ⟨c₁ * X ⟨k.castSucc, hne⟩, ?_⟩
        rw [map_mul, map_mul, hq]
        simp [splitVar1, coordProj_X, hk, hopt]
  rcases hmem p with ⟨c, hc⟩
  rw [hc, Polynomial.natDegree_C]

private lemma extendAlgEquiv_mem_polySubalg_zVar_iff {n : ℕ}
    (e : LinearForms n ≃ₗ[ℂ] LinearForms n) (D : MvPolynomial (Fin (n + 1)) ℂ) :
    extendAlgEquiv e D ∈
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) ↔
    D ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
  have hfix : extendAlgEquiv e (zVar n) = zVar n := extendAlgEquiv_zVar e
  have hfix_symm : (extendAlgEquiv e).symm (zVar n) = zVar n := by
    apply (extendAlgEquiv e).injective; simp [hfix]
  have hmap : ∀ (φ : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ),
      φ (zVar n) = zVar n →
      ∀ q ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))),
        φ q ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
    intro φ hφ q hq
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
    · intro x hx
      have hx' : x ∈ Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := hx
      rw [Submodule.mem_span_singleton] at hx'
      rcases hx' with ⟨c, rfl⟩
      rw [map_smul, hφ]
      exact Algebra.subset_adjoin (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    · intro r; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
    · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
  exact ⟨fun h => by simpa using hmap (extendAlgEquiv e).symm hfix_symm _ h,
    hmap (extendAlgEquiv e) hfix D⟩

/-- Claim 2.16 (`cla:res-z-ampping`): if `F, G ∈ ℂ[x₁,...,xₙ]` share no common irreducible factor,
then with probability `1` over `α ∈ [0, 1]^Δ` (i.e. outside a set of Lebesgue measure zero), every
common divisor of `T_{α, V}(F)` and `T_{α, V}(G)` belongs to `ℂ[z]`. -/
theorem projMap_common_factor_mem_z {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    {F G : MvPolynomial (Fin n) ℂ}
    (hno : ∀ P : MvPolynomial (Fin n) ℂ, Irreducible P → ¬ (P ∣ F ∧ P ∣ G)) :
    volume {α : Fin (Module.finrank ℂ V) → ℝ |
      ¬ ∀ D : MvPolynomial (Fin (n + 1)) ℂ,
        D ∣ projMap V hV b (fun i => (α i : ℂ)) F →
        D ∣ projMap V hV b (fun i => (α i : ℂ)) G →
        D ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))} = 0 := by
  classical
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  let Δ := Module.finrank ℂ V
  have hΔ : Δ ≤ n := (Submodule.finrank_mono hV).trans_eq (linearForms_finrank n)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp : {α : Fin Δ → ℝ | ¬ ∀ D : MvPolynomial (Fin 1) ℂ,
        D ∣ projMap V hV b (fun i => (α i : ℂ)) F →
        D ∣ projMap V hV b (fun i => (α i : ℂ)) G →
        D ∈ polySubalg (Submodule.span ℂ ({zVar 0} : Set (MvPolynomial (Fin 1) ℂ)))} = ∅ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro D _ _
      exact mem_polySubalg_zVar_of_support fun _ _ i => Fin.elim0 i
    rw [hemp, measure_empty]
  let e := adaptedEquiv hV b
  let E := algEquivOfLinearEquiv e
  let Eext := extendAlgEquiv e
  let F' := E F
  let G' := E G
  have hno' : ∀ P : MvPolynomial (Fin n) ℂ, Irreducible P → ¬ (P ∣ F' ∧ P ∣ G') := by
    intro P hP ⟨hPF, hPG⟩
    exact hno (E.symm P) (hP.map E.symm.toMulEquiv)
      ⟨by simpa [F'] using map_dvd E.symm hPF, by simpa [G'] using map_dvd E.symm hPG⟩
  have hX0_irr : Irreducible (X (⟨0, hn_pos⟩ : Fin n) : MvPolynomial (Fin n) ℂ) :=
    irreducible_of_mem_linearForms (isHomogeneous_X ℂ _) (X_ne_zero _)
  by_cases hF0 : F' = 0
  · have hGunit : IsUnit G' := by
      by_contra hnu
      have hG0 : G' ≠ 0 := fun hg0 => hno' _ hX0_irr ⟨hF0.symm ▸ dvd_zero _, hg0.symm ▸ dvd_zero _⟩
      obtain ⟨P, hP, hPG⟩ := WfDvdMonoid.exists_irreducible_factor hnu hG0
      exact hno' P hP ⟨hF0.symm ▸ dvd_zero P, hPG⟩
    have hemp : {α : Fin Δ → ℝ | ¬ ∀ D : MvPolynomial (Fin (n + 1)) ℂ,
        D ∣ projMap V hV b (fun i => (α i : ℂ)) F →
        D ∣ projMap V hV b (fun i => (α i : ℂ)) G →
        D ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))} = ∅ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro D _ hDG
      have hG_u : IsUnit (projMap V hV b (fun i => (α i : ℂ)) G) := by
        have h1 : IsUnit (coordProj (fun i => (α i : ℂ)) G') :=
          hGunit.map (coordProj (fun i => (α i : ℂ)))
        rw [← extendAlgEquiv_comp_projMap hV b hΔ] at h1
        simpa [Eext] using Eext.symm.toRingHom.isUnit_map h1
      obtain ⟨c, _, rfl⟩ := isUnit_mvPoly_iff.mp (isUnit_of_dvd_unit hDG hG_u)
      exact Subalgebra.algebraMap_mem _ c
    rw [hemp, measure_empty]
  by_cases hG0 : G' = 0
  · have hFunit : IsUnit F' := by
      by_contra hnu
      obtain ⟨P, hP, hPF⟩ := WfDvdMonoid.exists_irreducible_factor hnu hF0
      exact hno' P hP ⟨hPF, hG0.symm ▸ dvd_zero P⟩
    have hemp : {α : Fin Δ → ℝ | ¬ ∀ D : MvPolynomial (Fin (n + 1)) ℂ,
        D ∣ projMap V hV b (fun i => (α i : ℂ)) F →
        D ∣ projMap V hV b (fun i => (α i : ℂ)) G →
        D ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))} = ∅ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro D hDF _
      have hF_u : IsUnit (projMap V hV b (fun i => (α i : ℂ)) F) := by
        have h1 : IsUnit (coordProj (fun i => (α i : ℂ)) F') :=
          hFunit.map (coordProj (fun i => (α i : ℂ)))
        rw [← extendAlgEquiv_comp_projMap hV b hΔ] at h1
        simpa [Eext] using Eext.symm.toRingHom.isUnit_map h1
      obtain ⟨c, _, rfl⟩ := isUnit_mvPoly_iff.mp (isUnit_of_dvd_unit hDF hF_u)
      exact Subalgebra.algebraMap_mem _ c
    rw [hemp, measure_empty]
  -- Both `F'` and `G'` are nonzero. Build the finite union of measure-zero bad sets.
  let badF : Set (Fin Δ → ℝ) := {α | coordProj (fun i => (α i : ℂ)) F' = 0}
  let badG : Set (Fin Δ → ℝ) := {α | coordProj (fun i => (α i : ℂ)) G' = 0}
  let badVar : ∀ j : Fin n, Set (Fin Δ → ℝ) := fun j =>
    if _ : Δ ≤ j.val then
      if _ : 0 < (splitVar j F').natDegree ∧ 0 < (splitVar j G').natDegree then
        {α | coordProjSub j (fun i => (α i : ℂ)) (splitVar j F').leadingCoeff = 0} ∪
        {α | coordProjSub j (fun i => (α i : ℂ)) (splitVar j G').leadingCoeff = 0} ∪
        {α | coordProjSub j (fun i => (α i : ℂ))
          (Polynomial.resultant (splitVar j F') (splitVar j G')) = 0}
      else ∅
    else ∅
  let badAll : Set (Fin Δ → ℝ) := badF ∪ badG ∪ ⋃ j : Fin n, badVar j
  have hvol_badAll : volume badAll = 0 := by
    refine measure_union_null (measure_union_null (volume_coordProj_eq_zero hΔ hF0)
      (volume_coordProj_eq_zero hΔ hG0)) (measure_iUnion_null fun j => ?_)
    dsimp only [badVar]
    split_ifs with hj hdeg
    · have hfp0 : splitVar j F' ≠ 0 := fun h0 =>
        hF0 ((splitVar j).injective (by rw [h0, map_zero]))
      have hgp0 : splitVar j G' ≠ 0 := fun h0 =>
        hG0 ((splitVar j).injective (by rw [h0, map_zero]))
      have hlcF : (splitVar j F').leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfp0
      have hlcG : (splitVar j G').leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgp0
      have hres0 : Polynomial.resultant (splitVar j F') (splitVar j G') ≠ 0 := by
        let R := MvPolynomial {i : Fin n // i ≠ j} ℂ
        let K := FractionRing R
        have hno_sp : ∀ P : Polynomial R, Irreducible P →
            ¬ (P ∣ splitVar j F' ∧ P ∣ splitVar j G') := by
          intro P hP ⟨hPF, hPG⟩
          exact hno' ((splitVar j).symm P) (hP.map (splitVar j).symm.toMulEquiv)
            ⟨by simpa using map_dvd (splitVar j).symm hPF,
              by simpa using map_dvd (splitVar j).symm hPG⟩
        have hcop : IsCoprime ((splitVar j F').map (algebraMap R K))
            ((splitVar j G').map (algebraMap R K)) :=
          isCoprime_map_fractionRing_of_no_common_irred hfp0 hgp0 hno_sp
        intro hres
        have hmap_res : Polynomial.resultant ((splitVar j F').map (algebraMap R K))
            ((splitVar j G').map (algebraMap R K)) = 0 := by
          have hndF : ((splitVar j F').map (algebraMap R K)).natDegree =
              (splitVar j F').natDegree :=
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) _
          have hndG : ((splitVar j G').map (algebraMap R K)).natDegree =
              (splitVar j G').natDegree :=
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) _
          change ((splitVar j F').map (algebraMap R K)).resultant
              ((splitVar j G').map (algebraMap R K))
              ((splitVar j F').map (algebraMap R K)).natDegree
              ((splitVar j G').map (algebraMap R K)).natDegree = 0
          rw [hndF, hndG, Polynomial.resultant_map_map, hres, map_zero]
        exact ((Polynomial.resultant_eq_zero_iff.mp hmap_res).2) hcop
      exact measure_union_null (measure_union_null (volume_coordProjSub_eq_zero hΔ j hlcF)
        (volume_coordProjSub_eq_zero hΔ j hlcG)) (volume_coordProjSub_eq_zero hΔ j hres0)
    · exact measure_empty
    · exact measure_empty
  refine measure_mono_null (fun α hα => ?_) hvol_badAll
  by_contra hnot_bad
  apply hα
  intro D hDF hDG
  rw [← extendAlgEquiv_mem_polySubalg_zVar_iff e D]
  let D' := Eext D
  have hDF' : D' ∣ coordProj (fun i => (α i : ℂ)) F' := by
    rw [← extendAlgEquiv_comp_projMap hV b hΔ]; exact map_dvd Eext hDF
  have hDG' : D' ∣ coordProj (fun i => (α i : ℂ)) G' := by
    rw [← extendAlgEquiv_comp_projMap hV b hΔ]; exact map_dvd Eext hDG
  have hnotF : coordProj (fun i => (α i : ℂ)) F' ≠ 0 := fun h0 =>
    hnot_bad (Set.mem_union_left _ (Set.mem_union_left _ h0))
  have hnotG : coordProj (fun i => (α i : ℂ)) G' ≠ 0 := fun h0 =>
    hnot_bad (Set.mem_union_left _ (Set.mem_union_right _ h0))
  have hD'0 : D' ≠ 0 := fun h0 => hnotF (zero_dvd_iff.mp (h0 ▸ hDF'))
  refine mem_polySubalg_zVar_of_support fun m hm i => ?_
  apply coeff_castSucc_eq_zero_of_splitVar1_natDegree_eq_zero i _ hm
  have hspD0 : splitVar1 i D' ≠ 0 := fun h0 => hD'0 ((splitVar1 i).injective (by rw [h0, map_zero]))
  have hspF0 : splitVar1 i (coordProj (fun k => (α k : ℂ)) F') ≠ 0 := fun h0 =>
    hnotF ((splitVar1 i).injective (by rw [h0, map_zero]))
  have hspG0 : splitVar1 i (coordProj (fun k => (α k : ℂ)) G') ≠ 0 := fun h0 =>
    hnotG ((splitVar1 i).injective (by rw [h0, map_zero]))
  have hdvd_F : splitVar1 i D' ∣ splitVar1 i (coordProj (fun k => (α k : ℂ)) F') :=
    map_dvd (splitVar1 i) hDF'
  have hdvd_G : splitVar1 i D' ∣ splitVar1 i (coordProj (fun k => (α k : ℂ)) G') :=
    map_dvd (splitVar1 i) hDG'
  by_cases hi : i.val < Δ
  · have hdeg0 := splitVar1_coordProj_lt_natDegree_zero i hi (fun k => (α k : ℂ)) F'
    have hle := Polynomial.natDegree_le_of_dvd hdvd_F hspF0
    change (splitVar1 i D').natDegree = 0
    rw [hdeg0] at hle
    exact Nat.eq_zero_of_le_zero hle
  · have hge : Δ ≤ i.val := Nat.le_of_not_lt hi
    by_cases hpos : 0 < (splitVar i F').natDegree ∧ 0 < (splitVar i G').natDegree
    · have hnot_i : α ∉ badVar i := fun hi_mem =>
        hnot_bad (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hi_mem⟩))
      dsimp only [badVar] at hnot_i
      simp only [hge, hpos.1, hpos.2, and_self, ↓reduceDIte, Set.mem_union, not_or] at hnot_i
      rcases hnot_i with ⟨⟨hlcF_ne, hlcG_ne⟩, hres_ne⟩
      let φ := (coordProjSub i (fun k => (α k : ℂ))).toRingHom
      have hndF : ((splitVar i F').map φ).natDegree = (splitVar i F').natDegree :=
        Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlcF_ne)
      have hndG : ((splitVar i G').map φ).natDegree = (splitVar i G').natDegree :=
        Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlcG_ne)
      have hres_map : Polynomial.resultant ((splitVar i F').map φ) ((splitVar i G').map φ) ≠ 0 := by
        change ((splitVar i F').map φ).resultant ((splitVar i G').map φ)
            ((splitVar i F').map φ).natDegree ((splitVar i G').map φ).natDegree ≠ 0
        rw [hndF, hndG, Polynomial.resultant_map_map]
        exact hres_ne
      let R' := MvPolynomial {k : Fin (n + 1) // k ≠ i.castSucc} ℂ
      let K' := FractionRing R'
      let ι := algebraMap R' K'
      have hcop : IsCoprime (((splitVar i F').map φ).map ι) (((splitVar i G').map φ).map ι) := by
        by_contra hnc
        have h0 : Polynomial.resultant (((splitVar i F').map φ).map ι)
            (((splitVar i G').map φ).map ι) = 0 := by
          refine Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl ?_, hnc⟩
          rw [← splitVar1_coordProj i hge]
          exact fun h0 => hspF0
            (Polynomial.map_injective _ (IsFractionRing.injective R' K') (by simpa [ι] using h0))
        have hnd1 : (((splitVar i F').map φ).map ι).natDegree =
            ((splitVar i F').map φ).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R' K') _
        have hnd2 : (((splitVar i G').map φ).map ι).natDegree =
            ((splitVar i G').map φ).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R' K') _
        change (((splitVar i F').map φ).map ι).resultant (((splitVar i G').map φ).map ι)
            (((splitVar i F').map φ).map ι).natDegree
            (((splitVar i G').map φ).map ι).natDegree = 0 at h0
        rw [hnd1, hnd2, Polynomial.resultant_map_map] at h0
        exact hres_map (IsFractionRing.injective R' K' (by rw [h0, map_zero]))
      rw [splitVar1_coordProj i hge] at hdvd_F hdvd_G
      have hunitD : IsUnit ((splitVar1 i D').map ι) :=
        hcop.isUnit_of_dvd' (Polynomial.map_dvd ι hdvd_F) (Polynomial.map_dvd ι hdvd_G)
      have hnd_eq : ((splitVar1 i D').map ι).natDegree = (splitVar1 i D').natDegree :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R' K') _
      rw [← hnd_eq]
      exact Polynomial.natDegree_eq_zero_of_isUnit hunitD
    · rw [not_and_or, not_lt, not_lt, Nat.le_zero, Nat.le_zero] at hpos
      rcases hpos with hFdeg | hGdeg
      · rw [splitVar1_coordProj i hge] at hdvd_F hspF0
        have hle := (Polynomial.natDegree_le_of_dvd hdvd_F hspF0).trans Polynomial.natDegree_map_le
        change (splitVar1 i D').natDegree = 0
        omega
      · rw [splitVar1_coordProj i hge] at hdvd_G hspG0
        have hle := (Polynomial.natDegree_le_of_dvd hdvd_G hspG0).trans Polynomial.natDegree_map_le
        change (splitVar1 i D').natDegree = 0
        omega

private lemma pderiv_castSucc_coordProj {n Δ : ℕ} (j : Fin n) (hj : Δ ≤ j.val)
    (α : Fin Δ → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    pderiv j.castSucc (coordProj α p) = coordProj α (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 1
    by_cases hk : k.val < Δ
    · have hkj : k ≠ j := fun h => by subst h; omega
      simp [coordProj_X, pderiv_castSucc_zVar, hk, pderiv_X, hkj]
    · by_cases hkj : k = j
      · subst hkj; simp [coordProj_X, hk, pderiv_X]
      · have hne : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_injective _ h)
        simp [coordProj_X, hk, pderiv_X, hne, hkj]

private lemma pderiv_last_coordProj {n Δ : ℕ} (hΔ : Δ ≤ n) (α : Fin Δ → ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    pderiv (Fin.last n) (coordProj α p) =
      ∑ k : Fin Δ, C (α k) * coordProj α (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p m hp =>
    rw [map_mul, pderiv_mul, hp, Finset.sum_mul]
    simp_rw [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, ← mul_assoc]
    have h1 : (∑ k : Fin Δ, C (α k) * coordProj α (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ p) *
          coordProj α (X m)) =
        (∑ k : Fin Δ, C (α k) *
          (coordProj α (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ p) *
            coordProj α (X m))) := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    congr 1
    by_cases hm : m.val < Δ
    · rw [Finset.sum_eq_single (⟨m.val, hm⟩ : Fin Δ)]
      · simp [coordProj_X, pderiv_last_zVar, hm, pderiv_X, mul_comm]
      · intro k _ hkm
        have hne : m ≠ (⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ : Fin n) := fun h =>
          hkm (Fin.ext (congrArg Fin.val h).symm)
        simp [pderiv_X, hne]
      · intro hnot; exact absurd (mem_univ _) hnot
    · have hzero : pderiv (Fin.last n) (coordProj α (X m)) = 0 := by
        simp [coordProj_X, hm, pderiv_X, Fin.castSucc_ne_last m]
      rw [hzero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : m ≠ (⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ : Fin n) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [pderiv_X, hne]

private lemma pderiv_castSucc_eq_zero_of_mem_polySubalg_zVar {n : ℕ} (j : Fin n)
    {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hq : q ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))) :
    pderiv j.castSucc q = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
  · intro x hx
    have hx' : x ∈ Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := hx
    rw [Submodule.mem_span_singleton] at hx'
    rcases hx' with ⟨c, rfl⟩
    rw [← C_mul', pderiv_C_mul, pderiv_castSucc_zVar, mul_zero]
  · intro r; simp
  · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro _ _ _ _ ha hb; rw [pderiv_mul, ha, hb, zero_mul, mul_zero, add_zero]

/-- Claim 2.17 (`cla:still-indep`): if `F` and `G` are linearly independent irreducible
homogeneous quadratic polynomials with `Lin(F) ⊈ V` and `Lin(G) ⊈ V`, then outside a set of
Lebesgue measure zero, `T_{α, V}(F)` and `T_{α, V}(G)` are linearly independent. -/
theorem projMap_linearIndependent_ae {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    {F G : MvPolynomial (Fin n) ℂ}
    (hF2 : F.IsHomogeneous 2) (_hG2 : G.IsHomogeneous 2)
    (hF_irr : Irreducible F) (hG_irr : Irreducible G)
    (hFG_li : LinearIndependent ℂ ![F, G])
    (hFV : ¬ minSpace F ≤ V) (_hGV : ¬ minSpace G ≤ V) :
    volume {α : Fin (Module.finrank ℂ V) → ℝ |
      ¬ LinearIndependent ℂ
        ![projMap V hV b (fun i => (α i : ℂ)) F, projMap V hV b (fun i => (α i : ℂ)) G]} = 0 := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  let Δ := Module.finrank ℂ V
  have hΔ : Δ ≤ n := (Submodule.finrank_mono hV).trans_eq (linearForms_finrank n)
  have hno : ∀ P : MvPolynomial (Fin n) ℂ, Irreducible P → ¬ (P ∣ F ∧ P ∣ G) := by
    intro P hP ⟨hPF, hPG⟩
    rcases hPF with ⟨u1, hu1⟩
    rcases hF_irr.isUnit_or_isUnit hu1 with hPu | hu1u
    · exact hP.not_isUnit hPu
    rcases hPG with ⟨u2, hu2⟩
    rcases hG_irr.isUnit_or_isUnit hu2 with hPu | hu2u
    · exact hP.not_isUnit hPu
    have h1 : Associated P F := ⟨hu1u.unit, hu1.symm⟩
    have h2 : Associated P G := ⟨hu2u.unit, hu2.symm⟩
    rcases h1.symm.trans h2 with ⟨u, hu⟩
    obtain ⟨c, _, huc⟩ := isUnit_mvPoly_iff.mp u.isUnit
    have hG_eq : G = c • F := by
      rw [← hu, huc, mul_comm, C_mul']
    have hdep : (c • F + (-1 : ℂ) • G) = 0 := by
      rw [hG_eq, neg_one_smul, add_neg_cancel]
    have h0 := (Fintype.linearIndependent_iff.mp hFG_li) ![c, -1] (by
      simpa [Fin.sum_univ_two] using hdep) 1
    simp at h0
  let e := adaptedEquiv hV b
  let E := algEquivOfLinearEquiv e
  let Eext := extendAlgEquiv e
  let F' := E F
  have hF'_notV : ∃ j : Fin n, Δ ≤ j.val ∧ pderiv j F' ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hFV
    rw [← mem_quadInSubspace_iff_minSpace_le hV hF2]
    refine ⟨?_, hF2⟩
    have hF'_in : F' ∈ polySubalg (Submodule.span ℂ {p | ∃ k : Fin Δ, p = X ⟨k.val,
        lt_of_lt_of_le k.isLt hΔ⟩}) := by
      have hF'2 : F'.IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous e hF2
      have heuler := hF'2.sum_X_mul_pderiv
      have h2F' : F' = ((2 : ℂ)⁻¹) • ∑ i : Fin n, X i * pderiv i F' := by
        rw [heuler, ← Nat.cast_smul_eq_nsmul ℂ 2 F', Nat.cast_ofNat, smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [h2F']
      refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => ?_) _
      by_cases hi : i.val < Δ
      · refine Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)) ?_
        have hpd_lin : pderiv i F' ∈ LinearForms n := hF'2.pderiv
        rw [← mkLinearForm_linearVec hpd_lin, mkLinearForm_apply]
        refine Subalgebra.sum_mem _ fun k _ => ?_
        by_cases hk : k.val < Δ
        · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
            (Algebra.subset_adjoin (Submodule.subset_span ⟨⟨k.val, hk⟩, rfl⟩))
        · have hsym : pderiv k (pderiv i F') = pderiv i (pderiv k F') := by
            rw [pderiv_comm]
          have h0 : pderiv k F' = 0 := hall k (Nat.le_of_not_lt hk)
          have hlc0 : linearVec (pderiv i F') k = 0 := by
            have h1 := pderiv_linearForm hpd_lin k
            rw [hsym, h0, map_zero] at h1
            exact MvPolynomial.C_injective (Fin n) ℂ (h1.symm.trans (map_zero _).symm)
          simp [hlc0]
      · rw [hall i (Nat.le_of_not_lt hi), mul_zero]; exact zero_mem _
    have hmap : ∀ q ∈ polySubalg (Submodule.span ℂ {p | ∃ k : Fin Δ, p = X ⟨k.val,
        lt_of_lt_of_le k.isLt hΔ⟩}), E.symm q ∈ polySubalg V := by
      intro q hq
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
      · intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨k, rfl⟩
          have hbk : E.symm (X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩) = (b k).1 := by
            apply E.injective
            rw [AlgEquiv.apply_symm_apply, algEquivOfLinearEquiv_apply_linear e (hV (b k).2)]
            exact (adaptedEquiv_apply_basis hV b hΔ k).symm
          rw [hbk]
          exact Algebra.subset_adjoin (b k).2
        · rw [map_zero]; exact zero_mem _
        · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
        · intro c _ _ ha; rw [map_smul]; exact Subalgebra.smul_mem _ ha c
      · intro r; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
      · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    simpa [F'] using hmap F' hF'_in
  obtain ⟨j, hj, hpd_ne⟩ := hF'_notV
  let bad1 := {α : Fin Δ → ℝ |
    ¬ ∀ D : MvPolynomial (Fin (n + 1)) ℂ,
      D ∣ projMap V hV b (fun i => (α i : ℂ)) F →
      D ∣ projMap V hV b (fun i => (α i : ℂ)) G →
      D ∈ polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))}
  let bad2 := {α : Fin Δ → ℝ | coordProj (fun i => (α i : ℂ)) (pderiv j F') = 0}
  have hvol : volume (bad1 ∪ bad2) = 0 :=
    measure_union_null (projMap_common_factor_mem_z hV b hno) (volume_coordProj_eq_zero hΔ hpd_ne)
  refine measure_mono_null (fun α hα => ?_) hvol
  by_contra hnot
  rcases not_or.mp hnot with ⟨hgood1, hgood2⟩
  simp only [bad1, Set.mem_ofPred_eq, not_not] at hgood1
  simp only [bad2, Set.mem_ofPred_eq] at hgood2
  have hnot_z : projMap V hV b (fun i => (α i : ℂ)) F ∉
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
    intro hmem
    rw [← extendAlgEquiv_mem_polySubalg_zVar_iff e] at hmem
    rw [extendAlgEquiv_comp_projMap hV b hΔ] at hmem
    have h0 := pderiv_castSucc_eq_zero_of_mem_polySubalg_zVar j hmem
    rw [pderiv_castSucc_coordProj j hj] at h0
    exact hgood2 h0
  apply hα
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcomb : c 0 • projMap V hV b (fun i => (α i : ℂ)) F +
      c 1 • projMap V hV b (fun i => (α i : ℂ)) G = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hc1 : c 1 = 0 := by
    by_contra hc1
    have hG_eq : projMap V hV b (fun i => (α i : ℂ)) G =
        C (-c 0 / c 1) * projMap V hV b (fun i => (α i : ℂ)) F := by
      have h1 : c 1 • projMap V hV b (fun i => (α i : ℂ)) G =
          (-c 0) • projMap V hV b (fun i => (α i : ℂ)) F := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcomb
      have h2 := congrArg ((c 1)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul] at h2
      rw [h2, C_mul']
      congr 1; ring
    have hdvdG : projMap V hV b (fun i => (α i : ℂ)) F ∣
        projMap V hV b (fun i => (α i : ℂ)) G := ⟨C (-c 0 / c 1), by rw [hG_eq, mul_comm]⟩
    exact hnot_z (hgood1 _ dvd_rfl hdvdG)
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hcomb
    rcases smul_eq_zero.mp hcomb with h | hF0
    · exact h
    · exfalso; apply hnot_z; rw [hF0]; exact zero_mem _
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-! ### Claim 2.19 (`cla:z-map-dimension`): dimension recovery from `Δ` projections -/

private lemma minSpace_algEquiv {n : ℕ} (e : LinearForms n ≃ₗ[ℂ] LinearForms n)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    minSpace (algEquivOfLinearEquiv e Q) =
      (minSpace Q).map (algEquivOfLinearEquiv e).toLinearMap := by
  have hEQ2 : (algEquivOfLinearEquiv e Q).IsHomogeneous 2 :=
    algEquivOfLinearEquiv_isHomogeneous e hQ
  have hmap_le : ∀ (e' : LinearForms n ≃ₗ[ℂ] LinearForms n) {P : MvPolynomial (Fin n) ℂ},
      P.IsHomogeneous 2 →
      minSpace (algEquivOfLinearEquiv e' P) ≤
        (minSpace P).map (algEquivOfLinearEquiv e').toLinearMap := by
    intro e' P hP
    obtain ⟨f, g, hf, hg, hrep⟩ := hasQuadRep_sRank hP
    have hP_in : P ∈ quadInSubspace (minSpace P) :=
      (mem_quadInSubspace_iff_minSpace_le (minSpace_le_linearForms hP) hP).mpr le_rfl
    have hW_le : (minSpace P).map (algEquivOfLinearEquiv e').toLinearMap ≤ LinearForms n := by
      rintro _ ⟨a, ha, rfl⟩
      have ha_lin : a ∈ LinearForms n := minSpace_le_linearForms hP ha
      change algEquivOfLinearEquiv e' a ∈ LinearForms n
      rw [algEquivOfLinearEquiv_apply_linear e' ha_lin]
      exact (e' ⟨a, ha_lin⟩).2
    rw [← mem_quadInSubspace_iff_minSpace_le hW_le (algEquivOfLinearEquiv_isHomogeneous e' hP)]
    refine ⟨?_, algEquivOfLinearEquiv_isHomogeneous e' hP⟩
    have hmem : ∀ q ∈ polySubalg (minSpace P),
        algEquivOfLinearEquiv e' q ∈
          polySubalg ((minSpace P).map (algEquivOfLinearEquiv e').toLinearMap) := by
      intro q hq
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
      · intro x hx
        exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      · intro r; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
      · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    exact hmem P hP_in.1
  refine le_antisymm (hmap_le e hQ) ?_
  have hrev := hmap_le e.symm hEQ2
  have hcomp : algEquivOfLinearEquiv e.symm (algEquivOfLinearEquiv e Q) = Q := by
    rw [← algEquivOfLinearEquiv_symm, AlgEquiv.symm_apply_apply]
  rw [hcomp] at hrev
  rintro _ ⟨a, ha, rfl⟩
  rcases hrev ha with ⟨b, hb, hba⟩
  change algEquivOfLinearEquiv e.symm b = a at hba
  have hEq : (algEquivOfLinearEquiv e).toLinearMap a = b := by
    change algEquivOfLinearEquiv e a = b
    rw [← hba, ← algEquivOfLinearEquiv_symm, AlgEquiv.apply_symm_apply]
  rwa [hEq]

private lemma minSpace_extendAlgEquiv {n : ℕ} (e : LinearForms n ≃ₗ[ℂ] LinearForms n)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q.IsHomogeneous 2) :
    minSpace (extendAlgEquiv e Q) = (minSpace Q).map (extendAlgEquiv e).toLinearMap := by
  let eExt : LinearForms (n + 1) ≃ₗ[ℂ] LinearForms (n + 1) :=
    { toFun := fun a => ⟨extendAlgEquiv e a.1, extendAlgEquiv_isHomogeneous e a.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      invFun := fun a => ⟨(extendAlgEquiv e).symm a.1, extendAlgEquiv_symm_isHomogeneous e a.2⟩
      left_inv := fun a => Subtype.ext ((extendAlgEquiv e).symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext ((extendAlgEquiv e).apply_symm_apply a.1) }
  have heq : extendAlgEquiv e = algEquivOfLinearEquiv eExt := by
    apply AlgEquiv.ext
    intro p
    have hcomp : (extendAlgEquiv e).toAlgHom = (algEquivOfLinearEquiv eExt).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      change extendAlgEquiv e (X j) = algEquivOfLinearEquiv eExt (X j)
      rw [algEquivOfLinearEquiv_apply_linear eExt (isHomogeneous_X ℂ j)]
      rfl
    exact AlgHom.congr_fun hcomp p
  rw [heq]
  exact minSpace_algEquiv eExt hQ

/-- Claim 2.19 (`cla:z-map-dimension`): if `V ≤ LinearForms n` has positive dimension `Δ` and
`α : Fin Δ → Fin Δ → ℂ` are `Δ` linearly independent vectors such that
`dim(Lin(T_{α_t, V}(𝒬))) ≤ σ` for every `t`, then `dim(Lin(𝒬)) ≤ (σ + 1) * Δ`. -/
theorem finrank_minSpaceSet_le_of_projMap {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (hΔpos : 0 < Module.finrank ℂ V)
    {𝒬 : Set (MvPolynomial (Fin n) ℂ)} (h𝒬 : ∀ Q ∈ 𝒬, Q.IsHomogeneous 2)
    (α : Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ)
    (hα : LinearIndependent ℂ α) (σ : ℕ)
    (hσ : ∀ t, Module.finrank ℂ (minSpaceSet (projMap V hV b (α t) '' 𝒬)) ≤ σ) :
    Module.finrank ℂ (minSpaceSet 𝒬) ≤ (σ + 1) * Module.finrank ℂ V := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_linearForms (n + 1)
  have := finiteDimensional_of_le_linearForms hV
  let Δ := Module.finrank ℂ V
  have hΔ : Δ ≤ n := (Submodule.finrank_mono hV).trans_eq (linearForms_finrank n)
  let e := adaptedEquiv hV b
  let E := algEquivOfLinearEquiv e
  let Eext := extendAlgEquiv e
  let 𝒬' : Set (MvPolynomial (Fin n) ℂ) := E '' 𝒬
  have h𝒬' : ∀ Q ∈ 𝒬', Q.IsHomogeneous 2 := by
    rintro _ ⟨Q, hQ, rfl⟩; exact algEquivOfLinearEquiv_isHomogeneous e (h𝒬 Q hQ)
  have hms_eq : minSpaceSet 𝒬' = (minSpaceSet 𝒬).map E.toLinearMap :=
    minSpaceSet_image_eq_map E.toLinearMap 𝒬 fun Q hQ => minSpace_algEquiv e (h𝒬 Q hQ)
  have hdim_eq : Module.finrank ℂ (minSpaceSet 𝒬') = Module.finrank ℂ (minSpaceSet 𝒬) := by
    rw [hms_eq]
    exact LinearEquiv.finrank_map_eq E.toLinearEquiv (minSpaceSet 𝒬)
  rw [← hdim_eq]
  have hσ' : ∀ t : Fin Δ, Module.finrank ℂ (minSpaceSet (coordProj (α t) '' 𝒬')) ≤ σ := by
    intro t
    have himg : coordProj (α t) '' 𝒬' = Eext '' (projMap V hV b (α t) '' 𝒬) := by
      ext p
      simp only [Set.mem_image, 𝒬']
      constructor
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        exact ⟨projMap V hV b (α t) Q, ⟨Q, hQ, rfl⟩,
          extendAlgEquiv_comp_projMap hV b hΔ (α t) Q⟩
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        exact ⟨E Q, ⟨Q, hQ, rfl⟩, (extendAlgEquiv_comp_projMap hV b hΔ (α t) Q).symm⟩
    have hms_t : minSpaceSet (coordProj (α t) '' 𝒬') =
        (minSpaceSet (projMap V hV b (α t) '' 𝒬)).map Eext.toLinearMap := by
      rw [himg]
      refine minSpaceSet_image_eq_map Eext.toLinearMap _ ?_
      rintro _ ⟨Q, hQ, rfl⟩
      exact minSpace_extendAlgEquiv e (projMap_isHomogeneous hV b (α t) (h𝒬 Q hQ))
    rw [hms_t, LinearEquiv.finrank_map_eq Eext.toLinearEquiv]
    exact hσ t
  let πu : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0)
  let πtail : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval fun j => if j.val < Δ then 0 else X j
  have hπ_comp : ∀ β : Fin Δ → ℂ, ∀ p : MvPolynomial (Fin n) ℂ,
      πu (coordProj β p) = πtail p := by
    intro β p
    have hcomp : πu.comp (coordProj β) = πtail := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j.val < Δ
      · simp [πu, πtail, coordProj_X, aeval_zVar, hj]
      · simp [πu, πtail, coordProj_X, hj]
    exact AlgHom.congr_fun hcomp p
  let V₀ : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    Submodule.span ℂ (Set.range fun k : Fin Δ => (X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ :
      MvPolynomial (Fin n) ℂ))
  let W : Fin Δ → Submodule ℂ (MvPolynomial (Fin n) ℂ) := fun t =>
    (minSpaceSet (coordProj (α t) '' 𝒬')).map πu.toLinearMap
  have hV₀_le : V₀ ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact isHomogeneous_X ℂ _
  have hW_le : ∀ t, W t ≤ LinearForms n := by
    intro t
    rintro _ ⟨a, ha, rfl⟩
    have ha_lin : a ∈ LinearForms (n + 1) := by
      refine minSpaceSet_le_linearForms ?_ ha
      rintro _ ⟨Q, hQ, rfl⟩
      exact coordProj_isHomogeneous (α t) (h𝒬' Q hQ)
    change (MvPolynomial.aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0) a).IsHomogeneous 1
    have h := ha_lin.aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0) fun j => by
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using isHomogeneous_zero (Fin n) ℂ 1
      | cast i => simpa only [Fin.snoc_castSucc] using isHomogeneous_X ℂ i
    rwa [one_mul] at h
  have hsub_V₀ : ∀ {a : MvPolynomial (Fin n) ℂ}, a ∈ LinearForms n → a - πtail a ∈ V₀ := by
    intro a ha
    have ha_eq := (mkLinearForm_linearVec ha).symm
    rw [ha_eq, mkLinearForm_apply]
    simp only [map_sum, map_mul, aeval_C, aeval_X, πtail, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem V₀ fun i _ => ?_
    by_cases hi : i.val < Δ
    · simp only [hi, ↓reduceIte, mul_zero, sub_zero, C_mul']
      exact Submodule.smul_mem V₀ _ (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
    · simp [hi]
  have hA_unit : IsUnit (Matrix.of α).det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have htr : (Matrix.of α).transpose.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr
    apply hv0
    ext t
    exact (Fintype.linearIndependent_iff.mp hα) v (by
      ext k
      have hk := congrFun hv k
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk) t
  let Ainv : Matrix (Fin Δ) (Fin Δ) ℂ := (Matrix.of α)⁻¹
  have hAinv_mul : Ainv * Matrix.of α = 1 := Matrix.nonsing_inv_mul (Matrix.of α) hA_unit
  have hms_le : minSpaceSet 𝒬' ≤ V₀ ⊔ ⨆ t : Fin Δ, W t := by
    refine iSup₂_le fun Q hQ => minSpace_le_iff.mpr fun i => ?_
    have hpd_lin : pderiv i Q ∈ LinearForms n := (h𝒬' Q hQ).pderiv
    have hdiff : pderiv i Q - πtail (pderiv i Q) ∈ V₀ := hsub_V₀ hpd_lin
    have htail_mem : πtail (pderiv i Q) ∈ ⨆ t : Fin Δ, W t := by
      by_cases hi : i.val < Δ
      · let k₀ : Fin Δ := ⟨i.val, hi⟩
        have hlin_t : ∀ t : Fin Δ,
            ∑ k : Fin Δ, α t k • πtail (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ Q) ∈
              ⨆ s : Fin Δ, W s := by
          intro t
          have hmem_Wt : πu (pderiv (Fin.last n) (coordProj (α t) Q)) ∈ W t :=
            ⟨pderiv (Fin.last n) (coordProj (α t) Q),
              Submodule.mem_iSup_of_mem (coordProj (α t) Q)
                (Submodule.mem_iSup_of_mem ⟨Q, hQ, rfl⟩
                  (Submodule.subset_span ⟨Fin.last n, rfl⟩)), rfl⟩
          have heq_t : πu (pderiv (Fin.last n) (coordProj (α t) Q)) =
              ∑ k : Fin Δ, α t k • πtail (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ Q) := by
            rw [pderiv_last_coordProj hΔ (α t) Q, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, show πu (C (α t k)) = C (α t k) from aeval_C _ _, hπ_comp, C_mul']
          rw [← heq_t]
          exact Submodule.mem_iSup_of_mem t hmem_Wt
        have hsum_mem : ∑ t : Fin Δ, Ainv k₀ t •
            (∑ k : Fin Δ, α t k • πtail (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ Q)) ∈
              ⨆ s : Fin Δ, W s :=
          Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hlin_t t)
        have hrecover : ∑ t : Fin Δ, Ainv k₀ t •
            (∑ k : Fin Δ, α t k • πtail (pderiv ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ Q)) =
            πtail (pderiv i Q) := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_smul]
          rw [Finset.sum_eq_single k₀]
          · have h1 : ∑ t : Fin Δ, Ainv k₀ t * α t k₀ = (Ainv * Matrix.of α) k₀ k₀ := rfl
            rw [h1, hAinv_mul, Matrix.one_apply_eq, one_smul]
          · intro k _ hk
            have h1 : ∑ t : Fin Δ, Ainv k₀ t * α t k = (Ainv * Matrix.of α) k₀ k := rfl
            rw [h1, hAinv_mul, Matrix.one_apply_ne (Ne.symm hk), zero_smul]
          · intro hnot; exact absurd (mem_univ k₀) hnot
        rwa [← hrecover]
      · let t₀ : Fin Δ := ⟨0, hΔpos⟩
        have hmem_Wt : πu (pderiv i.castSucc (coordProj (α t₀) Q)) ∈ W t₀ :=
          ⟨pderiv i.castSucc (coordProj (α t₀) Q),
            Submodule.mem_iSup_of_mem (coordProj (α t₀) Q)
              (Submodule.mem_iSup_of_mem ⟨Q, hQ, rfl⟩
                (Submodule.subset_span ⟨i.castSucc, rfl⟩)), rfl⟩
        rw [pderiv_castSucc_coordProj i (Nat.le_of_not_lt hi), hπ_comp] at hmem_Wt
        exact Submodule.mem_iSup_of_mem t₀ hmem_Wt
    have hsplit : pderiv i Q = (pderiv i Q - πtail (pderiv i Q)) + πtail (pderiv i Q) := by ring
    rw [hsplit]
    exact Submodule.add_mem_sup hdiff htail_mem
  have : FiniteDimensional ℂ (V₀ ⊔ ⨆ t : Fin Δ, W t : Submodule ℂ _) :=
    finiteDimensional_of_le_linearForms (sup_le hV₀_le (iSup_le hW_le))
  have : FiniteDimensional ℂ V₀ := finiteDimensional_of_le_linearForms hV₀_le
  have : FiniteDimensional ℂ (⨆ t : Fin Δ, W t : Submodule ℂ _) :=
    finiteDimensional_of_le_linearForms (iSup_le hW_le)
  have h1 : Module.finrank ℂ (minSpaceSet 𝒬') ≤
      Module.finrank ℂ (V₀ ⊔ ⨆ t : Fin Δ, W t : Submodule ℂ _) :=
    Submodule.finrank_mono hms_le
  have h2 : Module.finrank ℂ (V₀ ⊔ ⨆ t : Fin Δ, W t : Submodule ℂ _) ≤
      Module.finrank ℂ V₀ + Module.finrank ℂ (⨆ t : Fin Δ, W t : Submodule ℂ _) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq V₀ (⨆ t : Fin Δ, W t)
    omega
  have hV₀_dim : Module.finrank ℂ V₀ ≤ Δ := by
    have hV₀_eq : V₀ = Submodule.span ℂ
        ((univ.image fun k : Fin Δ => (X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ :
          MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) := by
      simp [V₀]
    rw [hV₀_eq]
    exact (finrank_span_finset_le_card _).trans
      ((Finset.card_image_le (s := univ)).trans (by simp))
  have hW_dim : ∀ t : Fin Δ, Module.finrank ℂ (W t) ≤ σ := fun t => by
    have : FiniteDimensional ℂ (minSpaceSet (coordProj (α t) '' 𝒬')) :=
      finiteDimensional_of_le_linearForms (minSpaceSet_le_linearForms (by
        rintro _ ⟨Q, hQ, rfl⟩; exact coordProj_isHomogeneous (α t) (h𝒬' Q hQ)))
    exact (Submodule.finrank_map_le _ _).trans (hσ' t)
  have hiSup_dim : Module.finrank ℂ (⨆ t : Fin Δ, W t : Submodule ℂ _) ≤
      ∑ t : Fin Δ, Module.finrank ℂ (W t) := by
    have haux : ∀ s : Finset (Fin Δ),
        Module.finrank ℂ (⨆ t ∈ s, W t : Submodule ℂ _) ≤ ∑ t ∈ s, Module.finrank ℂ (W t) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        have hbot : (⨆ t ∈ (∅ : Finset (Fin Δ)), W t : Submodule ℂ _) = ⊥ := by simp
        rw [hbot, finrank_bot]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have heq : (⨆ t ∈ insert a s, W t : Submodule ℂ _) =
            W a ⊔ (⨆ t ∈ s, W t : Submodule ℂ _) :=
          Finset.iSup_insert a s W
        rw [heq]
        have := finiteDimensional_of_le_linearForms (hW_le a)
        have hle_s : (⨆ t ∈ s, W t : Submodule ℂ _) ≤ LinearForms n := iSup₂_le fun t _ => hW_le t
        have := finiteDimensional_of_le_linearForms hle_s
        have := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ t ∈ s, W t)
        omega
    have heq : (⨆ t : Fin Δ, W t : Submodule ℂ _) = ⨆ t ∈ (univ : Finset (Fin Δ)), W t := by
      simp
    rw [heq]
    exact haux univ
  have hsum_le : ∑ t : Fin Δ, Module.finrank ℂ (W t) ≤ Δ * σ := by
    calc ∑ t : Fin Δ, Module.finrank ℂ (W t) ≤ ∑ _t : Fin Δ, σ :=
          Finset.sum_le_sum fun t _ => hW_dim t
      _ = Δ * σ := by simp
  nlinarith

/-- Edge-case companion to `finrank_minSpaceSet_le_of_projMap` when `V = ⊥` (`Δ = 0`):
`projMap` simply embeds variables via `Fin.castSucc`, so `dim(Lin(𝒬)) ≤ dim(Lin(T_{α, ⊥}(𝒬)))`. -/
theorem finrank_minSpaceSet_le_of_projMap_zero {n : ℕ}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) (hΔ0 : Module.finrank ℂ V = 0)
    {𝒬 : Set (MvPolynomial (Fin n) ℂ)} (h𝒬 : ∀ Q ∈ 𝒬, Q.IsHomogeneous 2)
    (α : Fin (Module.finrank ℂ V) → ℂ) :
    Module.finrank ℂ (minSpaceSet 𝒬) ≤ Module.finrank ℂ (minSpaceSet (projMap V hV b α '' 𝒬)) := by
  have := finiteDimensional_linearForms (n + 1)
  have hVbot : V = ⊥ := by
    have := finiteDimensional_of_le_linearForms hV
    exact Submodule.finrank_eq_zero.mp hΔ0
  let πu : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0)
  have hle : minSpaceSet 𝒬 ≤ (minSpaceSet (projMap V hV b α '' 𝒬)).map πu.toLinearMap := by
    refine iSup₂_le fun Q hQ => minSpace_le_iff.mpr fun i => ?_
    refine ⟨pderiv i.castSucc (projMap V hV b α Q),
      Submodule.mem_iSup_of_mem (projMap V hV b α Q)
        (Submodule.mem_iSup_of_mem ⟨Q, hQ, rfl⟩ (Submodule.subset_span ⟨i.castSucc, rfl⟩)), ?_⟩
    have hren : projMap V hV b α = rename Fin.castSucc := by
      apply MvPolynomial.algHom_ext
      intro k
      have hk_perp : X k ∈ perpSpace V := by
        have hperp : perpSpace V = LinearForms n := by
          have h := sup_perpSpace_eq_linearForms V hV
          rw [hVbot] at h ⊢
          simpa using h
        exact hperp ▸ isHomogeneous_X ℂ k
      rw [projMap_apply_mem_perp hV b α hk_perp, rename_X]
    rw [hren]
    have hpd : ∀ p : MvPolynomial (Fin n) ℂ,
        πu (pderiv i.castSucc (rename Fin.castSucc p)) = pderiv i p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        have hcomp : πu (rename Fin.castSucc p) = p := by
          have : πu.comp (rename Fin.castSucc) = AlgHom.id ℂ _ := by
            apply MvPolynomial.algHom_ext; intro j; simp [πu]
          exact AlgHom.congr_fun this p
        rw [map_mul, rename_X, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, hcomp]
        by_cases hki : k = i
        · subst hki; simp [πu, pderiv_X]
        · have hne : i.castSucc ≠ k.castSucc := fun h => hki (Fin.castSucc_injective _ h).symm
          simp [πu, pderiv_X, hki, hne.symm]
    exact hpd Q
  have himg2 : ∀ P ∈ projMap V hV b α '' 𝒬, P.IsHomogeneous 2 := by
    rintro _ ⟨Q, hQ, rfl⟩; exact projMap_isHomogeneous hV b α (h𝒬 Q hQ)
  have := finiteDimensional_of_le_linearForms (minSpaceSet_le_linearForms himg2)
  have : FiniteDimensional ℂ ((minSpaceSet (projMap V hV b α '' 𝒬)).map πu.toLinearMap) :=
    Module.Finite.map _ _
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

end Papers.arxiv_2202_04932

end
