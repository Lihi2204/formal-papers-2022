module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Krasner (m,n)-hyperring of
   fractions", arXiv:2205.15070, https://arxiv.org/abs/2205.15070. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.NAry.Hyperideal
public import Papers.arxiv_2205_15070.Localization

import Mathlib.Data.Set.Disjoint

/-!
# Hyperideals in Krasner $(m, n)$-Hyperrings of Fractions

This module formalizes Section 4 of M. Anbarloei, *"Krasner $(m,n)$-hyperring of fractions"*
(`arXiv:2205.15070`, dated 2022-05-30 in `SOURCE_LICENSE.txt`), developing the ideal theory of
`HyperringFrac R m n S` (`S⁻¹R`) for all `m, n ≥ 2` under standard Lean axioms:

- **Localized hyperideals** (`localizeHyperideal`, `mem_localizeHyperideal_iff`,
  `mkFrac_mem_localizeHyperideal_iff`, `localizeHyperideal_mono`, lattice identities).
- **Properness criterion and extended hyperideals** (`theorem_21`, `localizeHyperideal_ne_top_iff`,
  `localizeHyperideal_comap_naturalMapHom`, `every_hyperideal_extended`).
- **Maximal hyperideals and localization at prime hyperideals** (`le_of_ne_top_of_compl_invertible`,
  `lemma_maximal_of_compl_invertible` repaired with the required properness hypothesis `M ≠ ⊤`, and
  `theorem_unique_maximal_localization`).
- **Prime, radical, primary, and $2$-absorbing hyperideals under localization**
  (`theorem_prime_localization`, `lemma_22`, `theorem_primary_localization`,
  `theorem_twoAbsorbing_localization`).
-/

public section

namespace Papers.arxiv_2205_15070

open NAryHyperstructure

section HyperidealTheory
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-! ### Localized Hyperideals `S⁻¹I` -/

/-- The localized hyperideal `S⁻¹I = {a / s | a ∈ I, s ∈ S}` in `HyperringFrac R m n S`. -/
def localizeHyperideal (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    Hyperideal (HyperringFrac R m n S) m n :=
  Hyperideal.ofBinary {x : HyperringFrac R m n S | ∃ a ∈ I, ∃ s : S, x = mkFrac S a s}
    ⟨0, I.zero_mem, ⟨1, S.one_mem⟩, zero_eq_mkFrac S⟩
    (by
      rintro _ _ ⟨a₁, ha₁, s₁, rfl⟩ ⟨a₂, ha₂, s₂, rfl⟩ z hz
      rw [add2_mkFrac] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, I.add2_mem (I.mul2_mem_right s₂.1 ha₁) (I.mul2_mem_right s₁.1 ha₂) hw,
        ⟨mul2 (m := m) (n := n) s₁.1 s₂.1, S.mul2_mem s₁.2 s₂.2⟩, rfl⟩)
    (by
      rintro _ ⟨a, ha, s, rfl⟩
      exact ⟨-a, I.neg_mem ha, s, neg_mkFrac S a s⟩)
    (by
      rintro r _ ⟨a, ha, s, rfl⟩
      obtain ⟨b, t, rfl⟩ := mkFrac_surjective S r
      exact ⟨mul2 (m := m) (n := n) b a, I.mul2_mem_left b ha,
        ⟨mul2 (m := m) (n := n) t.1 s.1, S.mul2_mem t.2 s.2⟩, mul2_mkFrac S b a t s⟩)

/-- Membership in `localizeHyperideal S I` holds iff `x = a / s` for some `a ∈ I` and `s ∈ S`. -/
@[simp] theorem mem_localizeHyperideal_iff {S : NAryMultSubset R m n} {I : Hyperideal R m n}
    {x : HyperringFrac R m n S} :
    x ∈ localizeHyperideal S I ↔ ∃ a ∈ I, ∃ s : S, x = mkFrac S a s :=
  Hyperideal.mem_ofBinary

/-- Any fraction whose numerator lies in `I` belongs to `localizeHyperideal S I`. -/
theorem mkFrac_mem_localizeHyperideal {S : NAryMultSubset R m n} {I : Hyperideal R m n}
    {a : R} (ha : a ∈ I) (s : S) : mkFrac S a s ∈ localizeHyperideal S I :=
  mem_localizeHyperideal_iff.mpr ⟨a, ha, s, rfl⟩

/-- Characterization of fraction membership in `S⁻¹I`: `r / s ∈ S⁻¹I` iff `t ⊙ r ∈ I` for some
`t ∈ S`. In particular, membership `r / s ∈ S⁻¹I` does not force `r ∈ I`. -/
theorem mkFrac_mem_localizeHyperideal_iff {S : NAryMultSubset R m n} {I : Hyperideal R m n}
    {r : R} {s : S} :
    mkFrac S r s ∈ localizeHyperideal S I ↔ ∃ t ∈ S, mul2 (m := m) (n := n) t r ∈ I := by
  constructor
  · intro h
    obtain ⟨a, haI, s', heq⟩ := mem_localizeHyperideal_iff.mp h
    obtain ⟨u, huS, hmul⟩ := mkFrac_eq_iff_mul2.mp heq
    refine ⟨mul2 (m := m) (n := n) u s'.1, S.mul2_mem huS s'.2, ?_⟩
    have hrearr :
        mul2 (m := m) (n := n) (mul2 (m := m) (n := n) u s'.1) r =
          mul2 (m := m) (n := n) u (mul2 (m := m) (n := n) r s'.1) := by
      rw [mul2_assoc, mul2_comm s'.1 r]
    rw [hrearr, hmul]
    exact I.mul2_mem_left u (I.mul2_mem_right s.1 haI)
  · rintro ⟨t, htS, htr⟩
    exact mem_localizeHyperideal_iff.mpr
      ⟨mul2 (m := m) (n := n) t r, htr, ⟨mul2 (m := m) (n := n) t s.1, S.mul2_mem htS s.2⟩,
        (mkFrac_mul_cancel htS).symm⟩

/-- Monotonicity of hyperideal localization `I ↦ S⁻¹I`. -/
theorem localizeHyperideal_mono (S : NAryMultSubset R m n) {I J : Hyperideal R m n} (h : I ≤ J) :
    localizeHyperideal S I ≤ localizeHyperideal S J := by
  intro x hx
  obtain ⟨a, ha, s, rfl⟩ := mem_localizeHyperideal_iff.mp hx
  exact mkFrac_mem_localizeHyperideal (h ha) s

/-- Localizing the zero hyperideal yields the zero hyperideal of `S⁻¹R`. -/
@[simp] theorem localizeHyperideal_bot (S : NAryMultSubset R m n) :
    localizeHyperideal S (⊥ : Hyperideal R m n) = ⊥ := by
  ext x
  simp only [mem_localizeHyperideal_iff, Hyperideal.mem_bot]
  constructor
  · rintro ⟨a, rfl, s, rfl⟩
    exact (lemma_11_part1 S s).2
  · rintro rfl
    exact ⟨0, rfl, ⟨1, S.one_mem⟩, zero_eq_mkFrac S⟩

/-- Localizing the improper hyperideal `⊤` yields `⊤`. -/
@[simp] theorem localizeHyperideal_top (S : NAryMultSubset R m n) :
    localizeHyperideal S (⊤ : Hyperideal R m n) = ⊤ := by
  ext x
  simp only [mem_localizeHyperideal_iff, Hyperideal.mem_top, true_and, iff_true]
  obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
  exact ⟨r, s, rfl⟩

/-- Localization preserves binary intersections of hyperideals. -/
theorem localizeHyperideal_inf (S : NAryMultSubset R m n) (I J : Hyperideal R m n) :
    localizeHyperideal S (I ⊓ J) = localizeHyperideal S I ⊓ localizeHyperideal S J := by
  refine le_antisymm
    (le_inf (localizeHyperideal_mono S inf_le_left) (localizeHyperideal_mono S inf_le_right)) ?_
  intro x hx
  obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
  obtain ⟨t₁, ht₁, hI⟩ := mkFrac_mem_localizeHyperideal_iff.mp (Hyperideal.mem_inf.mp hx).1
  obtain ⟨t₂, ht₂, hJ⟩ := mkFrac_mem_localizeHyperideal_iff.mp (Hyperideal.mem_inf.mp hx).2
  refine mkFrac_mem_localizeHyperideal_iff.mpr
    ⟨mul2 (m := m) (n := n) t₁ t₂, S.mul2_mem ht₁ ht₂, Hyperideal.mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [mul2_comm t₁ t₂, mul2_assoc]
    exact I.mul2_mem_left t₂ hI
  · rw [mul2_assoc]
    exact J.mul2_mem_left t₁ hJ

/-- Localization preserves binary suprema of hyperideals. -/
theorem localizeHyperideal_sup (S : NAryMultSubset R m n) (I J : Hyperideal R m n) :
    localizeHyperideal S (I ⊔ J) = localizeHyperideal S I ⊔ localizeHyperideal S J := by
  refine le_antisymm ?_
    (sup_le (localizeHyperideal_mono S le_sup_left) (localizeHyperideal_mono S le_sup_right))
  intro x hx
  obtain ⟨a, ha, s, rfl⟩ := mem_localizeHyperideal_iff.mp hx
  obtain ⟨u, hu, v, hv, hauv⟩ := Hyperideal.mem_sup_iff.mp ha
  refine Hyperideal.mem_sup_iff.mpr
    ⟨mkFrac S u s, mkFrac_mem_localizeHyperideal hu s,
      mkFrac S v s, mkFrac_mem_localizeHyperideal hv s, ?_⟩
  rw [add2_mkFrac]
  refine ⟨mul2 (m := m) (n := n) a s.1, ?_, mkFrac_mul_cancel_right s.2⟩
  rw [← add2_mul2 (m := m) (n := n)]
  exact ⟨a, hauv, rfl⟩

/-! ### Properness Criterion and Extended Hyperideals -/

/-- A localized hyperideal `S⁻¹I` equals the whole hyperring of fractions `S⁻¹R` if and only if
`I` meets `S`. -/
theorem theorem_21 (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    ((I : Set R) ∩ (S : Set R)).Nonempty ↔ localizeHyperideal S I = ⊤ := by
  constructor
  · rintro ⟨a, haI, haS⟩
    refine Hyperideal.eq_top_iff_one_mem.mpr ?_
    let s : S := ⟨a, haS⟩
    have h1 : (1 : HyperringFrac R m n S) = mkFrac S a s :=
      ((lemma_11_part3 S s).1.trans (lemma_11_part3 S s).2).symm
    exact h1 ▸ mkFrac_mem_localizeHyperideal haI s
  · intro htop
    have h1 : mkFrac S 1 ⟨1, S.one_mem⟩ ∈ localizeHyperideal S I := by
      rw [← one_eq_mkFrac S, htop]
      exact Hyperideal.mem_top
    obtain ⟨t, htS, htI⟩ := mkFrac_mem_localizeHyperideal_iff.mp h1
    rw [mul2_one] at htI
    exact ⟨t, htI, htS⟩

/-- A localized hyperideal `S⁻¹I` is proper if and only if `I` is disjoint from `S`. -/
theorem localizeHyperideal_ne_top_iff (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    localizeHyperideal S I ≠ ⊤ ↔ Disjoint (I : Set R) (S : Set R) := by
  rw [ne_eq, ← theorem_21 S I, Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

private lemma mkFrac_eq_mul2_one_denom (S : NAryMultSubset R m n) (r : R) (s : S) :
    mkFrac S r s =
      mul2 (m := m) (n := n) (mkFrac S 1 s) (mkFrac S r ⟨1, S.one_mem⟩) := by
  rw [mul2_mkFrac]
  exact congrArg₂ (mkFrac S) (one_mul2 r).symm (Subtype.ext (mul2_one s.1).symm)

private lemma mkFrac_one_eq_mul2_denom (S : NAryMultSubset R m n) (r : R) (s : S) :
    mkFrac S r ⟨1, S.one_mem⟩ =
      mul2 (m := m) (n := n) (mkFrac S s.1 ⟨1, S.one_mem⟩) (mkFrac S r s) := by
  rw [mul2_mkFrac]
  have hdenom :
      (⟨mul2 (m := m) (n := n) 1 s.1, S.mul2_mem S.one_mem s.2⟩ : S) =
        ⟨mul2 (m := m) (n := n) s.1 1, S.mul2_mem s.2 S.one_mem⟩ :=
    Subtype.ext (mul2_comm 1 s.1)
  rw [hdenom]
  exact (mkFrac_mul_cancel (S := S) (r := r) (s := ⟨1, S.one_mem⟩) s.2).symm

/-- An element `r : R` lies in the contraction of a hyperideal `J` of `S⁻¹R` along the natural
localization map if and only if `r / s ∈ J` for some `s ∈ S`. -/
theorem mem_comap_naturalMapHom_iff {S : NAryMultSubset R m n}
    {J : Hyperideal (HyperringFrac R m n S) m n} {r : R} :
    r ∈ J.comap (naturalMapHom S) (naturalMapHom_zero S) ↔ ∃ s : S, mkFrac S r s ∈ J := by
  constructor
  · intro hr
    rw [Hyperideal.mem_comap, naturalMapHom_apply] at hr
    exact ⟨⟨1, S.one_mem⟩, hr⟩
  · rintro ⟨s, hs⟩
    rw [Hyperideal.mem_comap, naturalMapHom_apply, mkFrac_one_eq_mul2_denom S r s]
    exact J.mul2_mem_left (mkFrac S s.1 ⟨1, S.one_mem⟩) hs

/-- Every hyperideal `J` of `S⁻¹R` equals the localization of its contraction along the natural
homomorphism `φ : R → S⁻¹R`. -/
theorem localizeHyperideal_comap_naturalMapHom (S : NAryMultSubset R m n)
    (J : Hyperideal (HyperringFrac R m n S) m n) :
    localizeHyperideal S (J.comap (naturalMapHom S) (naturalMapHom_zero S)) = J := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a, ha, s, rfl⟩ := mem_localizeHyperideal_iff.mp hx
    rw [Hyperideal.mem_comap, naturalMapHom_apply] at ha
    rw [mkFrac_eq_mul2_one_denom S a s]
    exact J.mul2_mem_left (mkFrac S 1 s) ha
  · intro x hx
    obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
    exact mkFrac_mem_localizeHyperideal (mem_comap_naturalMapHom_iff.mpr ⟨s, hx⟩) s

/-- Every hyperideal of `S⁻¹R` is an extended hyperideal `S⁻¹B` for some hyperideal `B` of `R`. -/
theorem every_hyperideal_extended (S : NAryMultSubset R m n)
    (J : Hyperideal (HyperringFrac R m n S) m n) :
    ∃ B : Hyperideal R m n, localizeHyperideal S B = J :=
  ⟨J.comap (naturalMapHom S) (naturalMapHom_zero S),
    localizeHyperideal_comap_naturalMapHom S J⟩

/-- Any hyperideal `I` of `R` is contained in the contraction of its localization `S⁻¹I`. -/
theorem le_comap_naturalMapHom_localizeHyperideal (S : NAryMultSubset R m n)
    (I : Hyperideal R m n) :
    I ≤ (localizeHyperideal S I).comap (naturalMapHom S) (naturalMapHom_zero S) := by
  intro a ha
  rw [Hyperideal.mem_comap, naturalMapHom_apply]
  exact mkFrac_mem_localizeHyperideal ha ⟨1, S.one_mem⟩

/-! ### Maximal Hyperideals and Localization at a Prime Hyperideal -/

/-- If every element outside a hyperideal `M` is invertible, then every proper hyperideal `I` is
contained in `M`. -/
theorem le_of_ne_top_of_compl_invertible (M : Hyperideal R m n)
    (hinv : ∀ x : R, x ∉ M → IsInvertible (m := m) (n := n) x)
    {I : Hyperideal R m n} (hI : I ≠ ⊤) : I ≤ M := by
  intro x hxI
  by_contra hxM
  obtain ⟨y, hy⟩ := isInvertible_iff_mul2.mp (hinv x hxM)
  exact hI (Hyperideal.eq_top_iff_one_mem.mpr (hy ▸ I.mul2_mem_right y hxI))

/-- If `M` is a proper hyperideal (`M ≠ ⊤`) whose complement consists entirely of invertible
elements, then `M` is a maximal hyperideal. The properness hypothesis `M ≠ ⊤` is essential because
`M = ⊤` vacuously satisfies the complement invertibility condition while not being maximal. -/
theorem lemma_maximal_of_compl_invertible (M : Hyperideal R m n) (hM : M ≠ ⊤)
    (hinv : ∀ x : R, x ∉ M → IsInvertible (m := m) (n := n) x) : M.IsMaximal := by
  refine Hyperideal.isMaximal_iff.mpr ⟨hM, fun I hMI ↦ ?_⟩
  by_cases hI : I = ⊤
  · exact Or.inr hI
  · exact Or.inl (le_antisymm (le_of_ne_top_of_compl_invertible M hinv hI) hMI)

/-- For any prime hyperideal `P` of `R`, the localized hyperideal `(R \ P)⁻¹P` is the unique
maximal hyperideal of the local Krasner `(m, n)`-hyperring `R_P = (R \ P)⁻¹R`. -/
theorem theorem_unique_maximal_localization (P : Hyperideal R m n) (hP : P.IsPrime) :
    (localizeHyperideal hP.complMultSubset P).IsMaximal ∧
      ∀ M : Hyperideal (HyperringFrac R m n hP.complMultSubset) m n,
        M.IsMaximal → M = localizeHyperideal hP.complMultSubset P := by
  let S := hP.complMultSubset
  let L := localizeHyperideal S P
  have hdisj : Disjoint (P : Set R) (S : Set R) :=
    Set.disjoint_left.mpr fun _ hxP hxS ↦ hP.mem_complMultSubset_iff.mp hxS hxP
  have hLne : L ≠ ⊤ := (localizeHyperideal_ne_top_iff S P).mpr hdisj
  have hinv : ∀ x : HyperringFrac R m n S, x ∉ L → IsInvertible (m := m) (n := n) x := by
    intro x hxL
    obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
    have hrS : r ∈ S := hP.mem_complMultSubset_iff.mpr fun hrP ↦
      hxL (mkFrac_mem_localizeHyperideal hrP s)
    refine isInvertible_iff_mul2.mpr ⟨mkFrac S s.1 ⟨r, hrS⟩, ?_⟩
    rw [mul2_mkFrac]
    let u : S := ⟨mul2 (m := m) (n := n) r s.1, S.mul2_mem hrS s.2⟩
    have hcomm : (⟨mul2 (m := m) (n := n) s.1 r, S.mul2_mem s.2 hrS⟩ : S) = u :=
      Subtype.ext (mul2_comm s.1 r)
    rw [hcomm]
    exact (lemma_11_part3 S u).1.trans (lemma_11_part3 S u).2
  refine ⟨lemma_maximal_of_compl_invertible L hLne hinv, fun M hM ↦ ?_⟩
  have hML : M ≤ L := le_of_ne_top_of_compl_invertible L hinv (Hyperideal.isMaximal_iff.mp hM).1
  exact ((Hyperideal.isMaximal_iff.mp hM).2 L hML).resolve_right hLne |>.symm

/-! ### Prime Hyperideals and Prime Radical under Localization -/

/-- If `P` is an `n`-ary prime hyperideal disjoint from `S`, then `S⁻¹P` is an `n`-ary prime
hyperideal of `S⁻¹R`. -/
theorem theorem_prime_localization (S : NAryMultSubset R m n) (P : Hyperideal R m n)
    (hP : P.IsPrime) (hdisj : Disjoint (P : Set R) (S : Set R)) :
    (localizeHyperideal S P).IsPrime := by
  rw [Hyperideal.isPrime_iff_elem]
  refine ⟨(localizeHyperideal_ne_top_iff S P).mpr hdisj, fun x hx ↦ ?_⟩
  choose a s has using fun i ↦ mkFrac_surjective S (x i)
  have hx_eq : x = fun i ↦ mkFrac S (a i) (s i) := funext fun i ↦ (has i).symm
  rw [hx_eq, mulN_mkFrac, mkFrac_mem_localizeHyperideal_iff] at hx
  obtain ⟨t, htS, htP⟩ := hx
  have ha_mul : HasNAryMul.mulN a ∈ P :=
    ((Hyperideal.isPrime_iff_mul2.mp hP).2 t (HasNAryMul.mulN a) htP).resolve_left
      fun ht_mem ↦ Set.disjoint_left.mp hdisj ht_mem htS
  obtain ⟨i, hi⟩ := (Hyperideal.isPrime_iff_elem.mp hP).2 a ha_mul
  exact ⟨i, has i ▸ mkFrac_mem_localizeHyperideal hi (s i)⟩

/-- For any prime hyperideal `P` disjoint from `S`, contracting `S⁻¹P` along the natural
localization map recovers `P`. -/
theorem comap_naturalMapHom_localizeHyperideal_of_isPrime (S : NAryMultSubset R m n)
    (P : Hyperideal R m n) (hP : P.IsPrime) (hdisj : Disjoint (P : Set R) (S : Set R)) :
    (localizeHyperideal S P).comap (naturalMapHom S) (naturalMapHom_zero S) = P := by
  ext r
  simp only [Hyperideal.mem_comap, naturalMapHom_apply, mkFrac_mem_localizeHyperideal_iff]
  constructor
  · rintro ⟨t, htS, htr⟩
    exact ((Hyperideal.isPrime_iff_mul2.mp hP).2 t r htr).resolve_left
      fun htP ↦ Set.disjoint_left.mp hdisj htP htS
  · intro hr
    exact ⟨1, S.one_mem, by simpa only [one_mul2] using hr⟩

/-- Contraction of any prime hyperideal of `S⁻¹R` along `φ : R → S⁻¹R` is a prime hyperideal of `R`
disjoint from `S`. -/
theorem comap_naturalMapHom_isPrime (S : NAryMultSubset R m n)
    {Q : Hyperideal (HyperringFrac R m n S) m n} (hQ : Q.IsPrime) :
    (Q.comap (naturalMapHom S) (naturalMapHom_zero S)).IsPrime ∧
      Disjoint ((Q.comap (naturalMapHom S) (naturalMapHom_zero S) : Hyperideal R m n) : Set R)
        (S : Set R) := by
  have hdisj : Disjoint
      ((Q.comap (naturalMapHom S) (naturalMapHom_zero S) : Hyperideal R m n) : Set R)
      (S : Set R) := by
    refine Set.disjoint_left.mpr fun s hsQ hsS ↦ ?_
    rw [SetLike.mem_coe, Hyperideal.mem_comap, naturalMapHom_apply] at hsQ
    have h1_mem : (1 : HyperringFrac R m n S) ∈ Q := by
      have heq : (1 : HyperringFrac R m n S) =
          mul2 (m := m) (n := n) (mkFrac S 1 ⟨s, hsS⟩) (mkFrac S s ⟨1, S.one_mem⟩) := by
        rw [← mkFrac_eq_mul2_one_denom S s ⟨s, hsS⟩]
        exact ((lemma_11_part3 S ⟨s, hsS⟩).1.trans (lemma_11_part3 S ⟨s, hsS⟩).2).symm
      exact heq ▸ Q.mul2_mem_left _ hsQ
    exact Hyperideal.ne_top_iff_one_not_mem.mp (Hyperideal.isPrime_iff.mp hQ).1 h1_mem
  refine ⟨Hyperideal.isPrime_iff_elem.mpr ⟨Hyperideal.ne_top_iff_one_not_mem.mpr fun h1 ↦
    Set.disjoint_left.mp hdisj h1 S.one_mem, fun x hx ↦ ?_⟩, hdisj⟩
  have hmul : HasNAryMul.mulN (naturalMapHom S ∘ x) ∈ Q := by
    rw [← (naturalMapHom S).map_mulN]
    exact (Hyperideal.mem_comap (naturalMapHom S) (naturalMapHom_zero S) Q).mp hx
  obtain ⟨i, hi⟩ := (Hyperideal.isPrime_iff_elem.mp hQ).2 (naturalMapHom S ∘ x) hmul
  exact ⟨i, (Hyperideal.mem_comap (naturalMapHom S) (naturalMapHom_zero S) Q).mpr hi⟩

/-- The prime radical commutes with localization: `√(S⁻¹I) = S⁻¹(√I)`. -/
theorem lemma_22 (S : NAryMultSubset R m n) (I : Hyperideal R m n) :
    (localizeHyperideal S I).primeRadical = localizeHyperideal S I.primeRadical := by
  ext x
  obtain ⟨a, s, rfl⟩ := mkFrac_surjective S x
  constructor
  · intro hx
    obtain ⟨k, hk1, hpow⟩ := Hyperideal.mem_primeRadical_iff_exists_pow_mem.mp hx
    rw [pow_mkFrac, mkFrac_mem_localizeHyperideal_iff] at hpow
    obtain ⟨t, htS, hta⟩ := hpow
    refine mkFrac_mem_localizeHyperideal_iff.mpr
      ⟨t, htS, Hyperideal.mem_primeRadical_iff_exists_pow_mem.mpr ⟨k, hk1, ?_⟩⟩
    let b : R → BinarySlice R m n := BinarySlice.mk
    have hpow_eq :
        ((b (mul2 (m := m) (n := n) t a)) ^ k).val =
          mul2 (m := m) (n := n) ((b t) ^ (k - 1)).val
            (mul2 (m := m) (n := n) t ((b a) ^ k).val) := by
      have h1 : b (mul2 (m := m) (n := n) t a) = b t * b a := rfl
      have h2 : (b t) ^ k = (b t) ^ (k - 1) * b t := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have h3 : (b (mul2 (m := m) (n := n) t a)) ^ k =
          (b t) ^ (k - 1) * (b t * (b a) ^ k) := by
        rw [h1, mul_pow, h2, mul_assoc]
      exact congrArg BinarySlice.val h3
    rw [hpow_eq]
    exact I.mul2_mem_left ((b t) ^ (k - 1)).val hta
  · intro hx
    obtain ⟨t, htS, hta⟩ := mkFrac_mem_localizeHyperideal_iff.mp hx
    obtain ⟨k, hk1, hpow⟩ := Hyperideal.mem_primeRadical_iff_exists_pow_mem.mp hta
    refine Hyperideal.mem_primeRadical_iff_exists_pow_mem.mpr ⟨k, hk1, ?_⟩
    rw [pow_mkFrac, mkFrac_mem_localizeHyperideal_iff]
    let b : R → BinarySlice R m n := BinarySlice.mk
    refine ⟨((b t) ^ k).val, S.pow_mem htS k, ?_⟩
    have hpow_eq :
        mul2 (m := m) (n := n) ((b t) ^ k).val ((b a) ^ k).val =
          ((b (mul2 (m := m) (n := n) t a)) ^ k).val :=
      congrArg BinarySlice.val (mul_pow (b t) (b a) k).symm
    exact hpow_eq.symm ▸ hpow

/-! ### Primary and `2`-Absorbing Hyperideals under Localization -/

/-- If `P` is an `n`-ary primary hyperideal disjoint from `S`, then `S⁻¹P` is an `n`-ary primary
hyperideal of `S⁻¹R`. -/
theorem theorem_primary_localization (S : NAryMultSubset R m n) (P : Hyperideal R m n)
    (hP : P.IsPrimary) (hdisj : Disjoint (P : Set R) (S : Set R)) :
    (localizeHyperideal S P).IsPrimary := by
  rw [Hyperideal.isPrimary_iff_mul2]
  refine ⟨(localizeHyperideal_ne_top_iff S P).mpr hdisj, fun x y hxy hx ↦ ?_⟩
  obtain ⟨a, s₁, rfl⟩ := mkFrac_surjective S x
  obtain ⟨b, s₂, rfl⟩ := mkFrac_surjective S y
  rw [mul2_mkFrac, mkFrac_mem_localizeHyperideal_iff] at hxy
  obtain ⟨t, htS, htab⟩ := hxy
  have haP : a ∉ P := fun ha ↦ hx (mkFrac_mem_localizeHyperideal ha s₁)
  have hatb : mul2 (m := m) (n := n) a (mul2 (m := m) (n := n) t b) ∈ P := by
    rw [← mul2_assoc, mul2_comm a t, mul2_assoc]
    exact htab
  have htb_rad : mul2 (m := m) (n := n) t b ∈ P.primeRadical :=
    (Hyperideal.isPrimary_iff_mul2.mp hP).2 a (mul2 (m := m) (n := n) t b) hatb haP
  rw [lemma_22 S P]
  exact mkFrac_mem_localizeHyperideal_iff.mpr ⟨t, htS, htb_rad⟩

/-- If `P` is an `n`-ary `2`-absorbing hyperideal disjoint from `S`, then `S⁻¹P` is an `n`-ary
`2`-absorbing hyperideal of `S⁻¹R`. -/
theorem theorem_twoAbsorbing_localization (S : NAryMultSubset R m n) (P : Hyperideal R m n)
    (hP : P.IsTwoAbsorbing) (hdisj : Disjoint (P : Set R) (S : Set R)) :
    (localizeHyperideal S P).IsTwoAbsorbing := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [Hyperideal.isTwoAbsorbing_iff_elem_mul2]
  refine ⟨(localizeHyperideal_ne_top_iff S P).mpr hdisj, fun x hx ↦ ?_⟩
  choose a s has using fun k ↦ mkFrac_surjective S (x k)
  have hx_eq : x = fun k ↦ mkFrac S (a k) (s k) := funext fun k ↦ (has k).symm
  rw [hx_eq, mulN_mkFrac, mkFrac_mem_localizeHyperideal_iff] at hx
  obtain ⟨t, htS, htP⟩ := hx
  let i0 : Fin n := ⟨0, by omega⟩
  let b : Fin n → R := Function.update a i0 (mul2 (m := m) (n := n) t (a i0))
  have hmulN_b : HasNAryMul.mulN b = mul2 (m := m) (n := n) t (HasNAryMul.mulN a) := by
    classical
    rw [mulN_eq_finset_prod (m := m) (n := n) b, mulN_eq_finset_prod (m := m) (n := n) a,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest :
        (∏ k ∈ Finset.univ.erase i0, BinarySlice.mk (m := m) (n := n) (b k)) =
          ∏ k ∈ Finset.univ.erase i0, BinarySlice.mk (m := m) (n := n) (a k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [show b k = a k from Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _]
    rw [hrest, show b i0 = mul2 (m := m) (n := n) t (a i0) from Function.update_self i0 _ a]
    exact congrArg BinarySlice.val (mul_assoc (BinarySlice.mk (m := m) (n := n) t)
      (BinarySlice.mk (m := m) (n := n) (a i0)) _)
  obtain ⟨i, j, hij, hbij⟩ := (Hyperideal.isTwoAbsorbing_iff_elem_mul2.mp hP).2 b (hmulN_b ▸ htP)
  have hjne : j ≠ i0 := fun h ↦ by
    subst h
    exact Nat.not_lt_zero i.1 hij
  have hbj : b j = a j := Function.update_of_ne hjne _ _
  refine ⟨i, j, hij, ?_⟩
  rw [← has i, ← has j, mul2_mkFrac]
  by_cases hi : i = i0
  · have hbi : b i = mul2 (m := m) (n := n) t (a i) := by
      subst hi; exact Function.update_self i0 _ a
    rw [hbi, hbj, mul2_assoc] at hbij
    exact mkFrac_mem_localizeHyperideal_iff.mpr ⟨t, htS, hbij⟩
  · have hbi : b i = a i := Function.update_of_ne hi _ _
    rw [hbi, hbj] at hbij
    exact mkFrac_mem_localizeHyperideal hbij _

end HyperidealTheory
end Papers.arxiv_2205_15070
end
