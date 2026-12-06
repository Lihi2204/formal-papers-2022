module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05777.CotangentCohomologyIso

/-!
# Altmann–Christophersen Isomorphism and Section 3 Eq. (3.1)

Proves the Altmann–Christophersen isomorphism (`[AC00, Lemma 2, Proposition 11, Theorem 9]`)
identifying `T^1_{a - b}(Δ)` with `H⁰(⟨N_B(link_Δ A)⟩, ⟨Ñ_B(link_Δ A)⟩; K)` for `#B > 1` and
`H̃⁰(⟨N_B(link_Δ A)⟩; K)` for `#B = 1` (`gradedFirstCotangentEquivCohomology`), together with:

- `gradedFirstCotangentLinkEquiv`: `[AC00, Proposition 11]` / Eq. (2.1),
  `T^1_{a - b}(Δ) ≃ₗ[K] T^1_{-b}(link_Δ A)`.
- `firstCotangentNegEquivCohomology`: `[AC00, Theorem 9]` for purely negative degrees `T^1_{-b}(Δ)`.
- `subsingleton_gradedFirstCotangent_of_not_support_cond`: `[AC00, Lemma 2]` support conditions.
- `finrank_gradedFirstCotangent_eq_card_components`: Section 3 Eq. (3.1) expressing
  `dim_K T^1_{a - b}(Δ)` via connected components of `subsetGraph (nDel B (complexLink Δ A))`.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

section MainIsomorphismAndCorollaries

universe u

variable {ι : Type u} (K : Type u) [Field K] (Δ : LowerSet (Finset ι))

/-- When `#supp(b) > 1` and `Disjoint supp(a) supp(b)`, there are no nonzero derivations of
multidegree `a - b`. -/
theorem gradedDerivationSubmodule_eq_bot_of_one_lt_card
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support) (hB : 1 < b.support.card) :
    gradedDerivationSubmodule K (degVec a b) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro D hD
  apply derivation_ext
  intro v
  rw [zero_apply]
  ext n
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hn
  have hv_mon : X v = monomial (Finsupp.single v 1) (1 : K) := rfl
  rw [hv_mon] at hn
  have hdeg := hD (Finsupp.single v 1) n hn
  obtain ⟨w, hwB, hwv⟩ := Finset.exists_mem_ne hB v
  have hbw : 1 ≤ b w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hwB)
  have haw : a w = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hwB)
  have hw_eq := congrFun hdeg w
  rw [degVec_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hwv), haw] at hw_eq
  omega

/-- When `b = e_{v₀}` with `v₀ ∉ supp(a)`, the image of `Der_K(S, S)_{a - e_{v₀}}` in
`Hom_S(I_Δ, K[Δ])_{a - e_{v₀}}` corresponds under `idealHomToLocallyConstant` to the subspace
of constant functions on `N_{v₀}(link_Δ A)`. -/
theorem map_range_gradedDerToIdealHom_eq_const_of_card_one [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) (hB : ¬ (1 < b.support.card)) :
    (LinearMap.range (gradedDerToIdealHom K Δ (degVec a b))).map
      (idealHomToLocallyConstant K Δ hdisj) =
    LinearMap.range
      (subsetLocallyConstantConstMap K (nDel b.support (complexLink Δ a.support))) := by
  have hBcard1 : b.support.card = 1 :=
    le_antisymm (not_lt.mp hB)
      (Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hb_ne))
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hBcard1
  have hb_single : b = Finsupp.single v₀ 1 := by
    rw [eq_indicatorFinsupp_support_of_le_one hb01, hv₀]
    ext i; simp [indicatorFinsupp_apply, Finsupp.single_apply, eq_comm]
  have hav₀ : a v₀ = 0 :=
    Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp hdisj (hv₀ ▸ Finset.mem_singleton_self v₀))
  let D₀ : Derivation K (MvPolynomial ι K) (MvPolynomial ι K) :=
    MvPolynomial.mkDerivation K fun v ↦ if v = v₀ then monomial a (1 : K) else 0
  have hD₀_mem : D₀ ∈ gradedDerivationSubmodule K (degVec a b) := by
    intro m n hn
    dsimp only [D₀] at hn
    rw [mkDerivation_monomial, Finsupp.sum, one_smul, MvPolynomial.coeff_sum] at hn
    simp only [smul_eq_mul] at hn
    obtain ⟨i, hi_supp, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_cases hiv : i = v₀
    · subst hiv
      rw [ite_eq_left rfl, monomial_mul_monomial, mul_one, coeff_monomial] at hi_ne
      split_ifs at hi_ne with heq
      · subst heq
        ext j
        have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi_supp)
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, degVec_apply, hb_single,
          Finsupp.single_apply]
        by_cases hji : i = j
        · subst hji; simp [hav₀]; omega
        · simp [hji]
      · exact absurd rfl hi_ne
    · rw [ite_eq_right hiv, mul_zero, AddMonoidAlgebra.coeff_zero] at hi_ne
      exact absurd rfl hi_ne
  ext f
  rw [Submodule.mem_map, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨D, hD⟩, rfl⟩, rfl⟩
    let r : K := (D (X v₀)).coeff a
    refine ⟨r, Subtype.ext (funext fun F ↦ ?_)⟩
    rw [subsetLocallyConstantConstMap_apply_coe]
    let mF := indicatorFinsupp (F.1 ∪ b.support ∪ a.support)
    have hF_mem_supp : (indicatorFinsupp (F.1 ∪ a.support) + a).support ∈ Δ := by
      have hsupp_eq : (indicatorFinsupp (F.1 ∪ a.support) + a).support = F.1 ∪ a.support := by
        ext x; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply,
          Finset.mem_union]
        by_cases hxA : x ∈ a.support <;> simp at hxA <;> simp [hxA]
      rw [hsupp_eq]
      exact (mem_complexLink_iff.mp F.2.1).2
    have hD_X : ∀ v : ι, D (X v) = if v = v₀ then monomial a r else 0 := by
      intro v
      ext n
      by_cases hvv : v = v₀
      · subst hvv
        rw [ite_eq_left rfl, coeff_monomial]
        split_ifs with hna
        · subst hna; rfl
        · by_contra hn0
          have hv_mon : X v = monomial (Finsupp.single v 1) (1 : K) := rfl
          rw [hv_mon] at hn0
          have hdeg := hD (Finsupp.single v 1) n hn0
          apply hna
          ext j
          have hj := congrFun hdeg j
          simp only [degVec_apply, hb_single, Finsupp.single_apply] at hj
          by_cases hvj : v = j
          · subst hvj; simp at hj ⊢; omega
          · simp [hvj] at hj ⊢; omega
      · rw [ite_eq_right hvv, AddMonoidAlgebra.coeff_zero]
        by_contra hn0
        have hv_mon : X v = monomial (Finsupp.single v 1) (1 : K) := rfl
        rw [hv_mon] at hn0
        have hdeg := hD (Finsupp.single v 1) n hn0
        have hv₀_eq := congrFun hdeg v₀
        simp only [degVec_apply, hb_single, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hvv), hav₀] at hv₀_eq
        omega
    have hD_eq : D = r • D₀ := by
      apply derivation_ext
      intro v
      change D (X v) = r • D₀ (X v)
      rw [hD_X v]
      dsimp only [D₀]
      rw [mkDerivation_X]
      by_cases hvv : v = v₀
      · subst hvv; simp [smul_monomial]
      · simp [hvv]
    symm
    change (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
      (stanleyReisnerMk K Δ.toSetLowerSet (D (monomial mF 1))) : MvPolynomial ι K).coeff
      (indicatorFinsupp (F.1 ∪ a.support) + a) = r
    rw [coeff_stanleyReisnerLinearEquiv_mk_of_mem K _ hF_mem_supp, hD_eq]
    change (r • D₀ (monomial mF 1)).coeff (indicatorFinsupp (F.1 ∪ a.support) + a) = r
    rw [coeff_smul, smul_eq_mul]
    have hD₀_eval : (D₀ (monomial mF 1)).coeff (indicatorFinsupp (F.1 ∪ a.support) + a) = 1 := by
      dsimp only [D₀]
      rw [mkDerivation_monomial, Finsupp.sum, one_smul, MvPolynomial.coeff_sum]
      simp only [smul_eq_mul]
      have hv₀_mF : v₀ ∈ mF.support := by
        rw [support_indicatorFinsupp]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (hv₀ ▸ Finset.mem_singleton_self v₀))
      rw [Finset.sum_eq_single v₀]
      · have hmFv₀ : mF v₀ = 1 := by
          simp [mF, indicatorFinsupp_apply, hv₀]
        have hsub_eq : mF - Finsupp.single v₀ 1 + a = indicatorFinsupp (F.1 ∪ a.support) + a := by
          have hb_eq : Finsupp.single v₀ 1 = indicatorFinsupp b.support := by
            rw [← hb_single]; exact eq_indicatorFinsupp_support_of_le_one hb01
          have hmF_eq := indicatorFinsupp_union_add_eq hdisj F.2
          ext j
          have hj := DFunLike.congr_fun hmF_eq j
          simp only [mF, hb_eq, Finsupp.tsub_apply, Finsupp.add_apply] at hj ⊢
          omega
        rw [ite_eq_left rfl, hmFv₀, Nat.cast_one, monomial_mul_monomial, one_mul, hsub_eq,
          coeff_monomial, ite_eq_left rfl]
      · intro i _ hiv
        rw [ite_eq_right hiv, mul_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply]
      · intro hnot; exact absurd hv₀_mF hnot
    rw [hD₀_eval, mul_one]
  · rintro ⟨r, rfl⟩
    refine ⟨gradedDerToIdealHom K Δ (degVec a b) ⟨r • D₀,
      Submodule.smul_mem _ r hD₀_mem⟩, ⟨⟨r • D₀, Submodule.smul_mem _ r hD₀_mem⟩, rfl⟩, ?_⟩
    ext F
    rw [subsetLocallyConstantConstMap_apply_coe]
    let mF := indicatorFinsupp (F.1 ∪ b.support ∪ a.support)
    have hF_mem_supp : (indicatorFinsupp (F.1 ∪ a.support) + a).support ∈ Δ := by
      have hsupp_eq : (indicatorFinsupp (F.1 ∪ a.support) + a).support = F.1 ∪ a.support := by
        ext x; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply,
          Finset.mem_union]
        by_cases hxA : x ∈ a.support <;> simp at hxA <;> simp [hxA]
      rw [hsupp_eq]
      exact (mem_complexLink_iff.mp F.2.1).2
    change (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
      (stanleyReisnerMk K Δ.toSetLowerSet ((r • D₀) (monomial mF 1))) : MvPolynomial ι K).coeff
      (indicatorFinsupp (F.1 ∪ a.support) + a) = r
    rw [coeff_stanleyReisnerLinearEquiv_mk_of_mem K _ hF_mem_supp]
    change (r • D₀ (monomial mF 1)).coeff (indicatorFinsupp (F.1 ∪ a.support) + a) = r
    rw [coeff_smul, smul_eq_mul]
    have hD₀_eval : (D₀ (monomial mF 1)).coeff (indicatorFinsupp (F.1 ∪ a.support) + a) = 1 := by
      dsimp only [D₀]
      rw [mkDerivation_monomial, Finsupp.sum, one_smul, MvPolynomial.coeff_sum]
      simp only [smul_eq_mul]
      have hv₀_mF : v₀ ∈ mF.support := by
        rw [support_indicatorFinsupp]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (hv₀ ▸ Finset.mem_singleton_self v₀))
      rw [Finset.sum_eq_single v₀]
      · have hmFv₀ : mF v₀ = 1 := by simp [mF, indicatorFinsupp_apply, hv₀]
        have hsub_eq : mF - Finsupp.single v₀ 1 + a = indicatorFinsupp (F.1 ∪ a.support) + a := by
          have hb_eq : Finsupp.single v₀ 1 = indicatorFinsupp b.support := by
            rw [← hb_single]; exact eq_indicatorFinsupp_support_of_le_one hb01
          have hmF_eq := indicatorFinsupp_union_add_eq hdisj F.2
          ext j
          have hj := DFunLike.congr_fun hmF_eq j
          simp only [mF, hb_eq, Finsupp.tsub_apply, Finsupp.add_apply] at hj ⊢
          omega
        rw [ite_eq_left rfl, hmFv₀, Nat.cast_one, monomial_mul_monomial, one_mul, hsub_eq,
          coeff_monomial, ite_eq_left rfl]
      · intro i _ hiv
        rw [ite_eq_right hiv, mul_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply]
      · intro hnot; exact absurd hv₀_mF hnot
    rw [hD₀_eval, mul_one]

/-- Linear equivalence `T^1_{a - b}(Δ) ≃ₗ[K] gradedCotangentCocycleObj K Δ A B` for
`B = supp(b) ≠ ∅`, `b ∈ {0, 1}^ι`, and `Disjoint supp(a) supp(b)`. -/
@[nolint defsWithUnderscore]
noncomputable def gradedFirstCotangentEquivCocycle [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) :
    gradedFirstCotangent K Δ (degVec a b) ≃ₗ[K]
      gradedCotangentCocycleObj K Δ a.support b.support := by
  let eHom := idealHomEquivCocycleKernel K Δ hdisj hb_ne hb01
  by_cases hB : 1 < b.support.card
  · have hder_bot : LinearMap.range (gradedDerToIdealHom K Δ (degVec a b)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨D, rfl⟩
      have hD0 : (D : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) = 0 := by
        rw [← Submodule.mem_bot (R := K),
          ← gradedDerivationSubmodule_eq_bot_of_one_lt_card K hdisj hB]
        exact D.2
      have hDsub : D = 0 := Subtype.ext hD0
      simp [hDsub]
    let eSub : cocycleKernelSubmodule K Δ a.support b.support ≃ₗ[K]
        relativeSubsetLocallyConstantSubmodule K
          (nDel b.support (complexLink Δ a.support))
          (nDelRed b.support (complexLink Δ a.support)) :=
      { toFun := fun f ↦
          ⟨f.1.1, mem_relativeSubsetLocallyConstantSubmodule_iff.mpr
            ⟨mem_subsetLocallyConstantSubmodule_iff.mp f.1.2,
              fun F hF ↦ f.2 hB F.1 hF⟩⟩
        invFun := fun g ↦
          have hg := mem_relativeSubsetLocallyConstantSubmodule_iff.mp g.2
          ⟨⟨g.1, mem_subsetLocallyConstantSubmodule_iff.mpr hg.1⟩,
            fun _ F hF ↦ hg.2 ⟨F, nDelRed_subset_nDel _ _ hF⟩ hF⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (Submodule.quotEquivOfEqBot _ hder_bot).trans
      ((eHom.trans eSub).trans
        (moduleCatEqToLinearEquiv K (X := ModuleCat.of K _) (by
          rw [gradedCotangentCocycleObj_def]; exact (ite_eq_left hB).symm)))
  · let eFull : cocycleKernelSubmodule K Δ a.support b.support ≃ₗ[K]
        subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support)) :=
      { toFun := fun f ↦ f.1
        invFun := fun g ↦ ⟨g, fun hgt ↦ absurd hgt hB⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eAll : gradedIdealHomSubmodule K Δ (degVec a b) ≃ₗ[K]
        subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support)) :=
      eHom.trans eFull
    have hmap_eq : (LinearMap.range (gradedDerToIdealHom K Δ (degVec a b))).map eAll.toLinearMap =
        LinearMap.range (subsetLocallyConstantConstMap K
          (nDel b.support (complexLink Δ a.support))) := by
      have heAll_eq : eAll.toLinearMap = idealHomToLocallyConstant K Δ hdisj := by
        ext φ F; rfl
      rw [heAll_eq]
      exact map_range_gradedDerToIdealHom_eq_const_of_card_one K Δ hdisj hb_ne hb01 hB
    exact (Submodule.Quotient.equiv _ _ eAll hmap_eq).trans
      (moduleCatEqToLinearEquiv K (X := ModuleCat.of K _) (by
        rw [gradedCotangentCocycleObj_def]; exact (ite_eq_right hB).symm))

/-- **Altmann–Christophersen Isomorphism (`[AC00, Theorem 9 & Proposition 11]`)**:
For `B = supp(b) ≠ ∅`, `b ∈ {0, 1}^ι`, and `Disjoint supp(a) supp(b)`:
- `T^1_{a - b}(Δ) ≃ₗ[K] H⁰(⟨N_B(link_Δ A)⟩, ⟨Ñ_B(link_Δ A)⟩; K)` when `#B > 1`;
- `T^1_{a - b}(Δ) ≃ₗ[K] H̃⁰(⟨N_B(link_Δ A)⟩; K)` when `#B = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def gradedFirstCotangentEquivCohomology [Fintype ι] [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) :
    gradedFirstCotangent K Δ (degVec a b) ≃ₗ[K]
      gradedCotangentCohomologyObj K Δ a.support b.support :=
  (gradedFirstCotangentEquivCocycle K Δ hdisj hb_ne hb01).trans
    (gradedCotangentCohomologyEquivCocycle K Δ a.support b.support).symm

/-- **`[AC00, Proposition 11]` / Eq. (2.1)**: `T^1_{a - b}(Δ) ≃ₗ[K] T^1_{-b}(link_Δ supp(a))`
for `B = supp(b) ≠ ∅`, `b ∈ {0, 1}^ι`, and `Disjoint supp(a) supp(b)`. -/
@[nolint defsWithUnderscore]
noncomputable def gradedFirstCotangentLinkEquiv [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) :
    gradedFirstCotangent K Δ (degVec a b) ≃ₗ[K]
      gradedFirstCotangent K (complexLink Δ a.support) (degVec 0 b) := by
  have hdisj0 : Disjoint (0 : ι →₀ ℕ).support b.support := by simp
  have hlink0 : complexLink (complexLink Δ a.support) (0 : ι →₀ ℕ).support =
      complexLink Δ a.support := by
    rw [Finsupp.support_zero, complexLink_empty]
  exact (gradedFirstCotangentEquivCocycle K Δ hdisj hb_ne hb01).trans
    ((moduleCatEqToLinearEquiv K (by
        rw [gradedCotangentCocycleObj_def, gradedCotangentCocycleObj_def, hlink0])).trans
      (gradedFirstCotangentEquivCocycle K (complexLink Δ a.support) hdisj0 hb_ne hb01).symm)

/-- **`[AC00, Theorem 9]`**: for a nonempty subset `B : Finset ι`, `T^1_{-1_B}(Δ)` is
`K`-linearly isomorphic to `H⁰(⟨N_B(Δ)⟩, ⟨Ñ_B(Δ)⟩; K)` when `#B > 1`, and to
`H̃⁰(⟨N_B(Δ)⟩; K)` when `#B = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def firstCotangentNegEquivCohomology [Fintype ι] [DecidableEq ι]
    {B : Finset ι} (hB : B.Nonempty) :
    gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B)) ≃ₗ[K]
      gradedCotangentCohomologyObj K Δ ∅ B := by
  have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (indicatorFinsupp B).support := by simp
  have hb_ne : indicatorFinsupp B ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff, support_indicatorFinsupp]; exact hB
  have hb01 : ∀ i, indicatorFinsupp B i ≤ 1 := fun i ↦ by
    rw [indicatorFinsupp_apply]; split_ifs <;> omega
  have hsupp0 : (0 : ι →₀ ℕ).support = ∅ := Finsupp.support_zero
  have hsuppB : (indicatorFinsupp B).support = B := support_indicatorFinsupp B
  exact (gradedFirstCotangentEquivCohomology K Δ hdisj0 hb_ne hb01).trans
    (moduleCatEqToLinearEquiv K (by rw [hsupp0, hsuppB]))

/-- **`[AC00, Lemma 2]`**: `T^1_{a - b}(Δ) = 0` unless `b ≠ 0`, `b ∈ {0, 1}^ι`, `supp(a) ∈ Δ`,
and every vertex of `supp(b)` is a vertex of `link_Δ supp(a)`. -/
theorem subsingleton_gradedFirstCotangent_of_not_support_cond [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hcond : ¬ (b ≠ 0 ∧ (∀ i, b i ≤ 1) ∧ a.support ∈ Δ ∧
      ∀ v ∈ b.support, {v} ∈ complexLink Δ a.support)) :
    Subsingleton (gradedFirstCotangent K Δ (degVec a b)) := by
  by_cases hb0 : b = 0
  · have hbot := gradedIdealHomSubmodule_eq_bot_of_degenerate K Δ hdisj (Or.inl hb0)
    have : Subsingleton (gradedIdealHomSubmodule K Δ (degVec a b)) := by
      rw [hbot]; infer_instance
    rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
    intro x; exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _
  by_cases hb01 : ∀ i, b i ≤ 1
  · by_cases hA : a.support ∈ Δ
    · push Not at hcond
      obtain ⟨v, hvB, hvnot⟩ := hcond hb0 hb01 hA
      have e := gradedFirstCotangentEquivCocycle K Δ hdisj hb0 hb01
      have hsub_cocycle : Subsingleton (gradedCotangentCocycleObj K Δ a.support b.support) := by
        rw [gradedCotangentCocycleObj_def]
        by_cases hB : 1 < b.support.card
        · rw [ite_eq_left hB]
          refine ⟨fun f g ↦ Subtype.ext (funext fun F ↦ ?_)⟩
          have hf := mem_relativeSubsetLocallyConstantSubmodule_iff.mp f.2
          have hg := mem_relativeSubsetLocallyConstantSubmodule_iff.mp g.2
          have hFred : F.1 ∈ nDelRed b.support (complexLink Δ a.support) := by
            refine ⟨F.2, {v}, ?_, ?_⟩
            · rw [Finset.ssubset_iff_subset_ne]
              exact ⟨Finset.singleton_subset_iff.mpr hvB, fun heq ↦ by
                rw [← heq, Finset.card_singleton] at hB; omega⟩
            · intro hmem
              exact hvnot ((complexLink Δ a.support).lower Finset.subset_union_right hmem)
          exact (hf.2 F hFred).trans (hg.2 F hFred).symm
        · rw [ite_eq_right hB]
          have hBcard1 : b.support.card = 1 :=
            le_antisymm (not_lt.mp hB) (Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hb0))
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hBcard1
          rw [hw, Finset.mem_singleton] at hvB
          subst hvB
          have hemp_in : (∅ : Finset ι) ∈ complexLink Δ a.support := by
            rw [mem_complexLink_iff]; simpa using hA
          have hemp_nDel : (∅ : Finset ι) ∈ nDel b.support (complexLink Δ a.support) := by
            rw [hw]; exact ⟨hemp_in, Finset.disjoint_empty_left _, by simpa using hvnot⟩
          rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
          intro f
          rw [LinearMap.mem_range]
          have hf := mem_subsetLocallyConstantSubmodule_iff.mp f.2
          refine ⟨f.1 ⟨∅, hemp_nDel⟩, Subtype.ext (funext fun F ↦ ?_)⟩
          rw [subsetLocallyConstantConstMap_apply_coe]
          exact hf ⟨∅, hemp_nDel⟩ F (Finset.empty_subset F.1)
      exact Equiv.subsingleton e.toEquiv
    · have hbot := gradedIdealHomSubmodule_eq_bot_of_degenerate K Δ hdisj (Or.inr (Or.inr hA))
      have : Subsingleton (gradedIdealHomSubmodule K Δ (degVec a b)) := by
        rw [hbot]; infer_instance
      rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
      intro x; exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _
  · push Not at hb01
    obtain ⟨i, hbi⟩ := hb01
    have hbot := gradedIdealHomSubmodule_eq_bot_of_degenerate K Δ hdisj
      (Or.inr (Or.inl ⟨i, Nat.succ_le_of_lt hbi⟩))
    have : Subsingleton (gradedIdealHomSubmodule K Δ (degVec a b)) := by
      rw [hbot]; infer_instance
    rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
    intro x; exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _

/-- **Section 3 Eq. (3.1)**: `dim_K T^1_{a - b}(Δ)` equals the number of connected components of
`subsetGraph (nDel B (complexLink Δ A))` disjoint from `nDelRed B (complexLink Δ A)` when `#B > 1`,
and `Nat.card (subsetGraph (nDel B (complexLink Δ A))).ConnectedComponent - 1` when `#B = 1`. -/
theorem finrank_gradedFirstCotangent_eq_card_components [Finite ι] [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) :
    Module.finrank K (gradedFirstCotangent K Δ (degVec a b)) =
      if 1 < b.support.card then
        Nat.card {c : (subsetGraph (nDel b.support (complexLink Δ a.support))).ConnectedComponent //
          ∀ F ∈ c.supp, F.1 ∉ nDelRed b.support (complexLink Δ a.support)}
      else
        Nat.card
          (subsetGraph (nDel b.support (complexLink Δ a.support))).ConnectedComponent - 1 := by
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hB : 1 < b.support.card
  · have eObj : gradedCotangentCohomologyObj K Δ a.support b.support ≃ₗ[K]
        (openSimplexTopPair
          (nDelRed_subset_nDel b.support (complexLink Δ a.support))).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) 0 :=
      moduleCatEqToLinearEquiv K (by
        rw [gradedCotangentCohomologyObj_def]; exact ite_eq_left hB)
    rw [((gradedFirstCotangentEquivCohomology K Δ hdisj hb_ne hb01).trans eObj).finrank_eq,
      ite_eq_left hB]
    exact finrank_singularCohomology_zero_openSimplexPair K
      (nDelRed_subset_nDel b.support (complexLink Δ a.support))
  · have eObj : gradedCotangentCohomologyObj K Δ a.support b.support ≃ₗ[K]
        TopCat.reducedSingularCohomology
          (TopCat.of ↥(openSimplexRealization (nDel b.support (complexLink Δ a.support))))
          (ModuleCat.of K K) K (ModuleCat.of K K) 0 :=
      moduleCatEqToLinearEquiv K (by
        rw [gradedCotangentCohomologyObj_def]; exact ite_eq_right hB)
    rw [((gradedFirstCotangentEquivCohomology K Δ hdisj hb_ne hb01).trans eObj).finrank_eq,
      ite_eq_right hB]
    exact finrank_reducedSingularCohomology_zero_openSimplex K
      (nDel b.support (complexLink Δ a.support))

end MainIsomorphismAndCorollaries

end Papers.arxiv_2204_05777
