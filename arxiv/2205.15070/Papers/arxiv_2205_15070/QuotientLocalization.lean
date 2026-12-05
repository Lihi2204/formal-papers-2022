module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Krasner (m,n)-hyperring of
   fractions", arXiv:2205.15070, https://arxiv.org/abs/2205.15070. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.NAry.Quotient
public import Papers.arxiv_2205_15070.Hyperideals
public import Papers.arxiv_2205_15070.UniversalProperty

import Mathlib.Data.Set.Disjoint

/-!
# Quotient Krasner $(m, n)$-Hyperrings of Fractions

This module formalizes Section 5 of M. Anbarloei, *"Krasner $(m,n)$-hyperring of fractions"*
(`arXiv:2205.15070`, dated 2022-05-30 in `SOURCE_LICENSE.txt`), under standard Lean axioms:

- **Image multiplicative subset in the quotient** (`quotientMultSubset`,
  `mem_quotientMultSubset_iff`, `zero_not_mem_quotientMultSubset_of_disjoint`,
  `nontrivial_quotient_of_disjoint`, `nontrivial_localized_quotient_of_disjoint`): the image
  `\bar{S} = {s + I | s ∈ S}` is an `n`-ary multiplicative subset of `R / I`; when `S` is
  disjoint from `I`, `0 ∉ \bar{S}` and both `R / I` and `S⁻¹R / S⁻¹I` are nontrivial.
- **Commutativity of localization and quotient** (`quotientToLocalizedQuotientHom`,
  `quotientLocalizationEquiv`, `quotientLocalizationEquiv_mkFrac`, `theorem_1363`): verifying the
  three isomorphism criteria for `k : R / I → S⁻¹R / S⁻¹I` (`r + I ↦ (r / 1) + S⁻¹I`) yields
  `\bar{S}⁻¹(R / I) ≅ S⁻¹R / S⁻¹I`, mapping `(r + I) / (s + I)` to `(r / s) + S⁻¹I`.
- **Residue hyperfield of a prime hyperideal** (`example_prime_quotient_multSubset_eq`,
  `example_prime_residue_hyperfield`): for prime `P` and `S = R \ P`, `\bar{S} = (R / P) \ {0}`,
  `\bar{S}⁻¹(R / P)` is an `n`-ary hyperintegral domain in which every nonzero element is
  invertible, and `\bar{S}⁻¹(R / P) ≅ R_P / P R_P`.
- **Nested prime localization** (`example_nested_prime_multSubset_eq`,
  `example_nested_prime_equiv`, `example_nested_prime_equiv_mkFrac`): for `Q ≤ P` with `P` prime,
  `\bar{S} = (R / Q) \ (P / Q)` and `(R / Q)_{P / Q} ≅ R_P / Q R_P`.
-/

public section

namespace Papers.arxiv_2205_15070

open NAryHyperstructure

section QuotientLocalization
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-! ### Multiplicative Subset Induced in a Quotient Hyperring -/

/-- The image `\bar{S} = {mk I s | s ∈ S}` of an `n`-ary multiplicative subset `S` in the
quotient hyperring `R / I`. -/
def quotientMultSubset (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    NAryMultSubset (QuotientHyperring R m n I) m n :=
  S.map (QuotientHyperring.mkHom I) (QuotientHyperring.mkHom_one I)

/-- Definitional unfolding of `quotientMultSubset`. -/
theorem quotientMultSubset_def (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    quotientMultSubset S I =
      S.map (QuotientHyperring.mkHom I) (QuotientHyperring.mkHom_one I) := by
  rfl

/-- An element of `R / I` belongs to `quotientMultSubset S I` if and only if it is the coset of
some `s ∈ S`. -/
@[simp] theorem mem_quotientMultSubset_iff {S : NAryMultSubset R m n} {I : Hyperideal R m n}
    {x : QuotientHyperring R m n I} :
    x ∈ quotientMultSubset S I ↔ ∃ s ∈ S, QuotientHyperring.mk I s = x := by
  rw [quotientMultSubset_def, NAryMultSubset.mem_map_iff]
  simp only [QuotientHyperring.mkHom_apply]

/-- Every element `s ∈ S` maps to an element of `quotientMultSubset S I`. -/
theorem mk_mem_quotientMultSubset {S : NAryMultSubset R m n} {I : Hyperideal R m n}
    {s : R} (hs : s ∈ S) : QuotientHyperring.mk I s ∈ quotientMultSubset S I :=
  mem_quotientMultSubset_iff.mpr ⟨s, hs, rfl⟩

/-- When `S` is disjoint from `I`, the zero coset does not lie in `quotientMultSubset S I`. -/
theorem zero_not_mem_quotientMultSubset_of_disjoint (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (hdisj : Disjoint (S : Set R) (I : Set R)) :
    (0 : QuotientHyperring R m n I) ∉ quotientMultSubset S I := by
  intro hmem
  obtain ⟨s, hsS, hs0⟩ := mem_quotientMultSubset_iff.mp hmem
  exact Set.disjoint_left.mp hdisj hsS (QuotientHyperring.mk_eq_zero_iff.mp hs0)

/-- When `S` is disjoint from `I`, the quotient `R / I` is nontrivial. -/
theorem nontrivial_quotient_of_disjoint (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (hdisj : Disjoint (S : Set R) (I : Set R)) :
    Nontrivial (QuotientHyperring R m n I) :=
  QuotientHyperring.nontrivial_iff.mpr
    (Hyperideal.ne_top_iff_one_not_mem.mpr (Set.disjoint_left.mp hdisj S.one_mem))

/-- When `S` is disjoint from `I`, the quotient `S⁻¹R / S⁻¹I` is nontrivial. -/
theorem nontrivial_localized_quotient_of_disjoint (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (hdisj : Disjoint (S : Set R) (I : Set R)) :
    Nontrivial (QuotientHyperring (HyperringFrac R m n S) m n (localizeHyperideal S I)) :=
  QuotientHyperring.nontrivial_iff.mpr
    ((localizeHyperideal_ne_top_iff S I).mpr hdisj.symm)

/-! ### Localization of a Quotient Hyperring: `\bar{S}⁻¹(R / I) ≅ S⁻¹R / S⁻¹I` -/

/-- The canonical homomorphism `k : R / I → S⁻¹R / S⁻¹I` sending `r + I` to `(r / 1) + S⁻¹I`. -/
def quotientToLocalizedQuotientHom (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    NAryHyperringHom (QuotientHyperring R m n I)
      (QuotientHyperring (HyperringFrac R m n S) m n (localizeHyperideal S I)) m n :=
  QuotientHyperring.liftHom I
    ((QuotientHyperring.mkHom (localizeHyperideal S I)).comp (naturalMapHom S))
    (by
      rw [NAryHyperringHom.comp_apply, naturalMapHom_zero, QuotientHyperring.mkHom_zero])
    (fun a ha ↦ by
      rw [NAryHyperringHom.comp_apply, naturalMapHom_apply, QuotientHyperring.mkHom_apply,
        QuotientHyperring.mk_eq_zero_iff]
      exact mkFrac_mem_localizeHyperideal ha ⟨1, S.one_mem⟩)

/-- Evaluation of `quotientToLocalizedQuotientHom S I` on a quotient class `mk I r`. -/
@[simp] theorem quotientToLocalizedQuotientHom_mk (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (r : R) :
    quotientToLocalizedQuotientHom S I (QuotientHyperring.mk I r) =
      QuotientHyperring.mk (localizeHyperideal S I) (mkFrac S r ⟨1, S.one_mem⟩) := by
  rw [quotientToLocalizedQuotientHom, QuotientHyperring.liftHom_mk,
    NAryHyperringHom.comp_apply, naturalMapHom_apply, QuotientHyperring.mkHom_apply]

/-- `quotientToLocalizedQuotientHom S I` preserves `0`. -/
@[simp] theorem quotientToLocalizedQuotientHom_zero (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) :
    quotientToLocalizedQuotientHom S I 0 = 0 := by
  rw [QuotientHyperring.zero_eq_mk, quotientToLocalizedQuotientHom_mk,
    ← zero_eq_mkFrac S, ← QuotientHyperring.zero_eq_mk]

/-- `quotientToLocalizedQuotientHom S I` preserves `1`. -/
@[simp] theorem quotientToLocalizedQuotientHom_one (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) :
    quotientToLocalizedQuotientHom S I 1 = 1 := by
  rw [QuotientHyperring.one_eq_mk, quotientToLocalizedQuotientHom_mk,
    ← one_eq_mkFrac S, ← QuotientHyperring.one_eq_mk]

private lemma quotientToLocalizedQuotientHom_mul2_inv (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (s : S) :
    mul2 (m := m) (n := n)
      (quotientToLocalizedQuotientHom S I (QuotientHyperring.mk I s.1))
      (QuotientHyperring.mk (localizeHyperideal S I) (mkFrac S 1 s)) = 1 := by
  rw [quotientToLocalizedQuotientHom_mk, QuotientHyperring.mul2_mk, ← naturalMapHom_apply,
    ← naturalMapHom_inv_eq S s, (theorem_13_part1 S s).mul2_inv, ← QuotientHyperring.one_eq_mk]

/-- Every element of `\bar{S}` maps under `quotientToLocalizedQuotientHom S I` to an invertible
element of `S⁻¹R / S⁻¹I`. -/
theorem quotientToLocalizedQuotientHom_isInvertible (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (s : quotientMultSubset S I) :
    IsInvertible (m := m) (n := n) (quotientToLocalizedQuotientHom S I s.1) := by
  obtain ⟨t, htS, hts⟩ := mem_quotientMultSubset_iff.mp s.2
  rw [← hts, isInvertible_iff_mul2]
  exact ⟨QuotientHyperring.mk (localizeHyperideal S I) (mkFrac S 1 ⟨t, htS⟩),
    quotientToLocalizedQuotientHom_mul2_inv S I ⟨t, htS⟩⟩

/-- The multiplicative inverse of `k (mk I s)` in `S⁻¹R / S⁻¹I` is `mk (S⁻¹I) (1 / s)`. -/
theorem quotientToLocalizedQuotientHom_inv_eq (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (s : S) :
    (quotientToLocalizedQuotientHom_isInvertible S I
      ⟨QuotientHyperring.mk I s.1, mk_mem_quotientMultSubset s.2⟩).inv =
      QuotientHyperring.mk (localizeHyperideal S I) (mkFrac S 1 s) :=
  ((quotientToLocalizedQuotientHom_isInvertible S I
    ⟨QuotientHyperring.mk I s.1, mk_mem_quotientMultSubset s.2⟩).eq_inv_of_mul2_eq_one
    (quotientToLocalizedQuotientHom_mul2_inv S I s)).symm

/-- Kernel annihilation criterion for `quotientToLocalizedQuotientHom S I`: if `k q = 0`, then
some `t̄ ∈ \bar{S}` satisfies `mulN (t̄, q, 1, …, 1) = 0`. -/
theorem quotientToLocalizedQuotientHom_ker (S : NAryMultSubset R m n) (I : Hyperideal R m n)
    (q : QuotientHyperring R m n I) (hq : quotientToLocalizedQuotientHom S I q = 0) :
    ∃ t ∈ quotientMultSubset S I,
      HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := QuotientHyperring R m n I) (m := m) (n := n))
        t q 1) = 0 := by
  induction q using QuotientHyperring.ind with
  | h r =>
    rw [quotientToLocalizedQuotientHom_mk, QuotientHyperring.mk_eq_zero_iff,
      mkFrac_mem_localizeHyperideal_iff] at hq
    obtain ⟨t, htS, htr⟩ := hq
    refine ⟨QuotientHyperring.mk I t, mk_mem_quotientMultSubset htS, ?_⟩
    rw [← mul2_def (m := m) (n := n), QuotientHyperring.mul2_mk, QuotientHyperring.mk_eq_zero_iff]
    exact htr

/-- Fraction surjectivity criterion for `quotientToLocalizedQuotientHom S I`: every element of
`S⁻¹R / S⁻¹I` equals `mulN (k q, (k s̄)⁻¹, 1, …, 1)` for some `q ∈ R / I` and `s̄ ∈ \bar{S}`. -/
theorem quotientToLocalizedQuotientHom_surj (S : NAryMultSubset R m n) (I : Hyperideal R m n)
    (y : QuotientHyperring (HyperringFrac R m n S) m n (localizeHyperideal S I)) :
    ∃ (q : QuotientHyperring R m n I) (s : quotientMultSubset S I),
      y = HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul
          (R := QuotientHyperring (HyperringFrac R m n S) m n (localizeHyperideal S I))
          (m := m) (n := n))
        (quotientToLocalizedQuotientHom S I q)
        (quotientToLocalizedQuotientHom_isInvertible S I s).inv 1) := by
  induction y using QuotientHyperring.ind with
  | h x =>
    obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
    refine ⟨QuotientHyperring.mk I r,
      ⟨QuotientHyperring.mk I s.1, mk_mem_quotientMultSubset s.2⟩, ?_⟩
    rw [← mul2_def (m := m) (n := n), quotientToLocalizedQuotientHom_mk,
      quotientToLocalizedQuotientHom_inv_eq, QuotientHyperring.mul2_mk, ← naturalMapHom_apply,
      ← naturalMapHom_inv_eq S s, mul2_def, ← theorem_13_part3 S r s]

/-- Canonical isomorphism `\bar{S}⁻¹(R / I) ≅ S⁻¹R / S⁻¹I` induced by
`quotientToLocalizedQuotientHom S I` via the three localization isomorphism criteria. This
isomorphism holds unconditionally; when `Disjoint (S : Set R) (I : Set R)`, `0 ∉ \bar{S}` and
both sides are nontrivial (by `zero_not_mem_quotientMultSubset_of_disjoint`,
`nontrivial_quotient_of_disjoint`, and `nontrivial_localized_quotient_of_disjoint`). -/
noncomputable def quotientLocalizationEquiv (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    NAryHyperringEquiv
      (HyperringFrac (QuotientHyperring R m n I) m n (quotientMultSubset S I))
      (QuotientHyperring (HyperringFrac R m n S) m n (localizeHyperideal S I)) m n :=
  equivOfCriteria (quotientMultSubset S I) (quotientToLocalizedQuotientHom S I)
    (quotientToLocalizedQuotientHom_isInvertible S I)
    (quotientToLocalizedQuotientHom_ker S I)
    (quotientToLocalizedQuotientHom_surj S I)

/-- Compatibility of `quotientLocalizationEquiv S I` with the natural localization homomorphism:
`h ∘ φ = k`. -/
theorem quotientLocalizationEquiv_comp_naturalMapHom (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) :
    (quotientLocalizationEquiv S I).toHom.comp (naturalMapHom (quotientMultSubset S I)) =
      quotientToLocalizedQuotientHom S I := by
  ext q
  rw [NAryHyperringHom.comp_apply, NAryHyperringEquiv.toHom_apply, quotientLocalizationEquiv,
    equivOfCriteria_apply, ← NAryHyperringHom.comp_apply, liftOfInvertible_comp]

/-- Explicit action of `quotientLocalizationEquiv S I` on fractions: it sends
`(mk I r) / (mk I s)` to `mk (S⁻¹I) (r / s)`. -/
@[simp] theorem quotientLocalizationEquiv_mkFrac (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) (r : R) (s : S) :
    quotientLocalizationEquiv S I
      (mkFrac (quotientMultSubset S I) (QuotientHyperring.mk I r)
        ⟨QuotientHyperring.mk I s.1, mk_mem_quotientMultSubset s.2⟩) =
      QuotientHyperring.mk (localizeHyperideal S I) (mkFrac S r s) := by
  rw [quotientLocalizationEquiv, equivOfCriteria_apply, liftOfInvertible_mkFrac,
    quotientToLocalizedQuotientHom_mk, quotientToLocalizedQuotientHom_inv_eq,
    quotientToLocalizedQuotientHom_one, mul2_one, QuotientHyperring.mul2_mk,
    ← naturalMapHom_apply, ← naturalMapHom_inv_eq S s, mul2_def, ← theorem_13_part3 S r s]

/-- Existence of an isomorphism `\bar{S}⁻¹(R / I) ≅ S⁻¹R / S⁻¹I`. The isomorphism holds for every
`n`-ary multiplicative subset `S` and hyperideal `I`; when `Disjoint (S : Set R) (I : Set R)`,
`0 ∉ \bar{S}` and both hyperrings are nontrivial. -/
theorem theorem_1363 (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    Nonempty (NAryHyperringEquiv
      (HyperringFrac (QuotientHyperring R m n I) m n (quotientMultSubset S I))
      (QuotientHyperring (HyperringFrac R m n S) m n (localizeHyperideal S I)) m n) :=
  ⟨quotientLocalizationEquiv S I⟩

/-! ### Residue Hyperfield at a Prime Hyperideal -/

/-- For a prime hyperideal `P` and `S = R \ P`, the induced multiplicative subset `\bar{S}` in
`R / P` consists precisely of the nonzero elements of `R / P`. -/
theorem example_prime_quotient_multSubset_eq (P : Hyperideal R m n) (hP : P.IsPrime) :
    (quotientMultSubset hP.complMultSubset P : Set (QuotientHyperring R m n P)) =
      {x : QuotientHyperring R m n P | x ≠ 0} := by
  ext q
  induction q using QuotientHyperring.ind with
  | h r =>
    simp only [SetLike.mem_coe, mem_quotientMultSubset_iff,
      Hyperideal.IsPrime.mem_complMultSubset_iff, Set.mem_ofPred_eq, ne_eq,
      QuotientHyperring.mk_eq_zero_iff]
    constructor
    · rintro ⟨s, hsP, hsr⟩ hrP
      exact hsP (QuotientHyperring.mk_eq_zero_iff.mp
        (hsr.trans (QuotientHyperring.mk_eq_zero_iff.mpr hrP)))
    · intro hrP
      exact ⟨r, hrP, rfl⟩

/-- For any prime hyperideal `P` of `R` with `S = R \ P`, the localization `\bar{S}⁻¹(R / P)` is
an `n`-ary hyperintegral domain in which every nonzero element is invertible, and is isomorphic to
the residue hyperring `R_P / P R_P`. -/
theorem example_prime_residue_hyperfield (P : Hyperideal R m n) (hP : P.IsPrime) :
    IsHyperIntegralDomain
        (HyperringFrac (QuotientHyperring R m n P) m n
          (quotientMultSubset hP.complMultSubset P)) m n ∧
      (∀ x : HyperringFrac (QuotientHyperring R m n P) m n
          (quotientMultSubset hP.complMultSubset P),
        x ≠ 0 → IsInvertible (m := m) (n := n) x) ∧
      Nonempty (NAryHyperringEquiv
        (HyperringFrac (QuotientHyperring R m n P) m n
          (quotientMultSubset hP.complMultSubset P))
        (QuotientHyperring (HyperringFrac R m n hP.complMultSubset) m n
          (localizeHyperideal hP.complMultSubset P)) m n) := by
  obtain ⟨hPne, hdom⟩ := (Hyperideal.isPrime_iff_quotient_domain P).mp hP
  let _ : Nontrivial (QuotientHyperring R m n P) := QuotientHyperring.nontrivial_iff.mpr hPne
  have hS_eq : quotientMultSubset hP.complMultSubset P = hdom.nonZeroMultSubset := by
    ext x
    have hset := Set.ext_iff.mp (example_prime_quotient_multSubset_eq P hP) x
    simpa only [SetLike.mem_coe, Set.mem_ofPred_eq,
      IsHyperIntegralDomain.mem_nonZeroMultSubset_iff] using hset
  refine ⟨theorem_1362 (quotientMultSubset hP.complMultSubset P) hdom, ?_,
    theorem_1363 hP.complMultSubset P⟩
  rw [hS_eq]
  exact theorem_15 hdom

/-! ### Localization of a Quotient at a Nested Prime Hyperideal -/

/-- For any hyperideal `Q ≤ P` with `P` prime and `S = R \ P`, the induced multiplicative subset
`\bar{S}` in `R / Q` coincides with `(R / Q) \ (P / Q)`. -/
theorem example_nested_prime_multSubset_eq {P Q : Hyperideal R m n}
    (hQP : Q ≤ P) (hP : P.IsPrime) :
    quotientMultSubset hP.complMultSubset Q = (hP.mapQuotient hQP).complMultSubset := by
  ext q
  induction q using QuotientHyperring.ind with
  | h r =>
    simp only [mem_quotientMultSubset_iff, Hyperideal.IsPrime.mem_complMultSubset_iff,
      Hyperideal.mem_mapQuotient_mk]
    constructor
    · rintro ⟨s, hsP, hsr⟩ hrP
      have hs_mem : QuotientHyperring.mk Q s ∈ P.mapQuotient hQP :=
        hsr.symm ▸ (Hyperideal.mem_mapQuotient_mk P hQP).mpr hrP
      exact hsP ((Hyperideal.mem_mapQuotient_mk P hQP).mp hs_mem)
    · intro hrP
      exact ⟨r, hrP, rfl⟩

private lemma transport_equiv_mkFrac {R₁ R₂ : Type*}
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
    {S₁ S₂ : NAryMultSubset R₁ m n} (h : S₁ = S₂)
    (e : NAryHyperringEquiv (HyperringFrac R₁ m n S₁) R₂ m n) (r : R₁) (s : S₂) :
    (h ▸ e : NAryHyperringEquiv (HyperringFrac R₁ m n S₂) R₂ m n) (mkFrac S₂ r s) =
      e (mkFrac S₁ r ⟨s.1, h.symm ▸ s.2⟩) := by
  subst h
  rfl

/-- Canonical isomorphism `(R / Q)_{P / Q} ≅ R_P / Q R_P` for any hyperideal `Q ≤ P` with `P`
prime (in particular, whenever `Q ≤ P` are nested prime hyperideals). -/
noncomputable def example_nested_prime_equiv {P Q : Hyperideal R m n}
    (hQP : Q ≤ P) (hP : P.IsPrime) :
    NAryHyperringEquiv
      (HyperringFrac (QuotientHyperring R m n Q) m n (hP.mapQuotient hQP).complMultSubset)
      (QuotientHyperring (HyperringFrac R m n hP.complMultSubset) m n
        (localizeHyperideal hP.complMultSubset Q)) m n :=
  example_nested_prime_multSubset_eq hQP hP ▸ quotientLocalizationEquiv hP.complMultSubset Q

/-- Explicit action of `example_nested_prime_equiv hQP hP` on fractions: it sends
`(mk Q r) / (mk Q s)` to `mk (Q R_P) (r / s)`. -/
theorem example_nested_prime_equiv_mkFrac {P Q : Hyperideal R m n}
    (hQP : Q ≤ P) (hP : P.IsPrime) (r : R) (s : hP.complMultSubset) :
    example_nested_prime_equiv hQP hP
      (mkFrac (hP.mapQuotient hQP).complMultSubset (QuotientHyperring.mk Q r)
        ⟨QuotientHyperring.mk Q s.1,
          (hP.mapQuotient hQP).mem_complMultSubset_iff.mpr
            (mt (Hyperideal.mem_mapQuotient_mk P hQP).mp
              (hP.mem_complMultSubset_iff.mp s.2))⟩) =
      QuotientHyperring.mk (localizeHyperideal hP.complMultSubset Q)
        (mkFrac hP.complMultSubset r s) := by
  rw [example_nested_prime_equiv,
    transport_equiv_mkFrac (example_nested_prime_multSubset_eq hQP hP)]
  exact quotientLocalizationEquiv_mkFrac hP.complMultSubset Q r s

end QuotientLocalization

end Papers.arxiv_2205_15070

end
