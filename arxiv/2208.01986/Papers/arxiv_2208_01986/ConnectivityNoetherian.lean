module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aqalmoun, "The $S$-flat topology",
   arXiv:2208.01986 (v1), https://arxiv.org/abs/2208.01986. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2208_01986.Irreducibility

/-!
# Connectivity, $S$-Flat Noetherianness, and Concrete Benchmarks

This file completes the formalization of `arXiv:2208.01986v1` by establishing:

* the homeomorphism between $\mathrm{Spec}_S R$ ($S$-Zariski) and $\mathrm{Spec} R$ (Zariski) when
  $S \subseteq u(R)$;
* Section 5 (Connectivity): the three-way equivalence characterizing disjoint closed decompositions
  $\mathrm{Spec}_S R = C_1 \cup C_2$ in the $S$-Zariski and $S$-flat topologies via pairs
  $f_1, f_2 \in R$ with $f_1 + f_2 \in S$ and $f_1 f_2 \in \sqrt[S]{0}$, together with the
  equivalence of connectedness between the $S$-flat and $S$-Zariski topologies;
* Section 6 (Noetherianness): stability of $D_S(I)$ under $S$-flat point closures and the
  four-way equivalence characterizing Noetherianness of $\mathrm{Spec}_S R$
  with respect to the $S$-flat topology;
* concrete non-vacuity benchmarks on $(\mathbb{Z}, \{2^n\})$, $(\mathbb{Z}/12\mathbb{Z}, \{2^n\})$,
  and $(\mathbb{Z}/30\mathbb{Z}, \{2^n\})$ witnessing non-prime $S$-prime ideals, non-uniqueness of
  $S$-flat generic points, failure of $T_0$, $S$-flat Noetherianness, and nontrivial clopen
  decompositions.

## Main declarations

* `Papers.arxiv_2208_01986.sPrimeSpectrumHomeomorphPrimeSpectrum`: homeomorphism between
  $\mathrm{Spec}_S R$ ($S$-Zariski) and $\mathrm{Spec} R$ (Zariski) when $S \subseteq u(R)$.
* `Papers.arxiv_2208_01986.sZariski_sFlat_closed_partition_tfae`: equivalence of $S$-Zariski
  closed partitions, algebraic idempotent-like pairs $(f_1, f_2)$, and $S$-flat closed partitions.
* `Papers.arxiv_2208_01986.connectedSpace_withSFlatTopology_iff` and
  `Papers.arxiv_2208_01986.preconnectedSpace_withSFlatTopology_iff`: equivalence of connectedness
  with respect to the $S$-flat and $S$-Zariski topologies.
* `Papers.arxiv_2208_01986.sFlatClosure_subset_sBasicOpenIdeal`: $P \in D_S(I)$ implies
  $\Lambda(P) \subseteq D_S(I)$.
* `Papers.arxiv_2208_01986.sFlat_noetherianSpace_tfae`: four-way equivalence characterizing
  $S$-flat Noetherianness of $\mathrm{Spec}_S R$.

## Source correspondence

* `main.tex`, Section 1 (line 74): equality of $S$-Zariski and
  Zariski topologies when $S \subseteq u(R)$.
* `main.tex`, Section 5 (lines 243–262): closed-decomposition
  equivalence theorem (lines 244–251) and connectivity corollary (lines 257–259).
* `main.tex`, Section 6 (lines 274–295):
  (lines 275–277) and $S$-flat Noetherianness equivalence theorem (lines 281–289).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01986

open Set TopologicalSpace
open scoped Topology

section ConnectivityAndNoetherian

variable {R : Type*} [CommRing R]

/-! ### Unit-submonoid equivalence for the $S$-Zariski topology -/

/-- When `S ⊆ u(R)` consists of units of `R`, `Spec_S R` equipped with the `S`-Zariski topology is
homeomorphic to `Spec R` equipped with the classical Zariski topology. -/
def sPrimeSpectrumHomeomorphPrimeSpectrum {S : Submonoid R} (hS : ∀ s ∈ S, IsUnit s) :
    SPrimeSpectrum R S ≃ₜ PrimeSpectrum R where
  toFun := SPrimeSpectrum.toPrimeSpectrum
  invFun p := ⟨p.asIdeal, (isSPrime_iff_isPrime_of_isUnit hS p.asIdeal).mpr p.isPrime⟩
  left_inv P := by
    ext1
    exact SPrimeSpectrum.toPrimeSpectrum_asIdeal_of_isPrime
      ((isSPrime_iff_isPrime_of_isUnit hS P.asIdeal).mp P.isSPrime)
  right_inv p := by
    ext1
    exact SPrimeSpectrum.toPrimeSpectrum_asIdeal_of_isPrime p.isPrime
  continuous_toFun := continuous_toPrimeSpectrum_sZariski S
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    obtain ⟨E, rfl⟩ := isClosed_iff_exists_sZeroLocus.mp hC
    let g : PrimeSpectrum R → SPrimeSpectrum R S := fun p ↦
      ⟨p.asIdeal, (isSPrime_iff_isPrime_of_isUnit hS p.asIdeal).mpr p.isPrime⟩
    have hgpre : g ⁻¹' sZeroLocus S E = PrimeSpectrum.zeroLocus E := by
      ext p
      rw [Set.mem_preimage, mem_sZeroLocus_iff_subset_toPrimeSpectrum]
      have hgp : (g p).toPrimeSpectrum = p := by
        ext1
        exact SPrimeSpectrum.toPrimeSpectrum_asIdeal_of_isPrime p.isPrime
      rw [hgp]
      rfl
    change IsClosed (g ⁻¹' sZeroLocus S E)
    rw [hgpre]
    exact PrimeSpectrum.isClosed_zeroLocus E

@[simp]
theorem sPrimeSpectrumHomeomorphPrimeSpectrum_apply {S : Submonoid R} (hS : ∀ s ∈ S, IsUnit s)
    (P : SPrimeSpectrum R S) :
    sPrimeSpectrumHomeomorphPrimeSpectrum hS P = P.toPrimeSpectrum := by
  rfl

@[simp]
theorem sPrimeSpectrumHomeomorphPrimeSpectrum_symm_asIdeal {S : Submonoid R}
    (hS : ∀ s ∈ S, IsUnit s) (p : PrimeSpectrum R) :
    ((sPrimeSpectrumHomeomorphPrimeSpectrum hS).symm p).asIdeal = p.asIdeal := by
  rfl

/-! ### Section 5: Connectivity -/

private theorem eq_compl_of_union_eq_univ_of_inter_eq_empty {α : Type*} {A B : Set α}
    (hunion : A ∪ B = Set.univ) (hinter : A ∩ B = ∅) : A = Bᶜ := by
  ext x
  simp only [Set.mem_compl_iff]
  constructor
  · intro hxA hxB
    exact Set.eq_empty_iff_forall_notMem.mp hinter x ⟨hxA, hxB⟩
  · intro hxB
    exact (Set.eq_univ_iff_forall.mp hunion x).resolve_right hxB

/-- Assume `Spec_S R = C₁ ∪ C₂` with `C₁ ∩ C₂ = ∅`. Then the following are equivalent:
(1) `C₁` and `C₂` are closed with respect to the `S`-Zariski topology;
(2) `C₁ = V_S(f₁)` and `C₂ = V_S(f₂)` for some `f₁, f₂ : R` such that `f₁ + f₂ ∈ S` and
`f₁ * f₂ ∈ √_S(0)`;
(3) `C₁` and `C₂` are closed with respect to the `S`-flat topology. -/
theorem sZariski_sFlat_closed_partition_tfae {S : Submonoid R}
    {C₁ C₂ : Set (SPrimeSpectrum R S)}
    (hunion : C₁ ∪ C₂ = Set.univ) (hinter : C₁ ∩ C₂ = ∅) :
    List.TFAE
      [IsClosed C₁ ∧ IsClosed C₂,
       ∃ f₁ f₂ : R,
         C₁ = sZeroLocus S {f₁} ∧ C₂ = sZeroLocus S {f₂} ∧
           f₁ + f₂ ∈ S ∧ f₁ * f₂ ∈ sRadical S ⊥,
       IsClosed[sFlatTopology R S] C₁ ∧ IsClosed[sFlatTopology R S] C₂] := by
  have hC₁_compl : C₁ = C₂ᶜ := eq_compl_of_union_eq_univ_of_inter_eq_empty hunion hinter
  have hC₂_compl : C₂ = C₁ᶜ :=
    eq_compl_of_union_eq_univ_of_inter_eq_empty (Set.union_comm C₁ C₂ ▸ hunion)
      (Set.inter_comm C₁ C₂ ▸ hinter)
  tfae_have 1 → 2 := by
    rintro ⟨hC₁, hC₂⟩
    obtain ⟨I, hI⟩ := isClosed_iff_exists_sZeroLocus_ideal.mp hC₁
    obtain ⟨J, hJ⟩ := isClosed_iff_exists_sZeroLocus_ideal.mp hC₂
    have hmul_univ : sZeroLocus S ((I * J : Ideal R) : Set R) = Set.univ := by
      rw [sZeroLocus_mul, ← hI, ← hJ, hunion]
    have hrad_mul : sRadical S (I * J) = sRadical S ⊥ :=
      sZeroLocus_eq_univ_iff.mp hmul_univ
    have hsup_empty : sZeroLocus S ((I ⊔ J : Ideal R) : Set R) = ∅ := by
      rw [sZeroLocus_sup, ← hI, ← hJ, hinter]
    obtain ⟨s, hsIJ, hsS⟩ := sZeroLocus_eq_empty_iff_inter_nonempty.mp hsup_empty
    obtain ⟨f₁, hf₁I, f₂, hf₂J, hf₁₂⟩ := Submodule.mem_sup.mp hsIJ
    have hsumS : f₁ + f₂ ∈ S := hf₁₂ ▸ hsS
    have hprod_rad : f₁ * f₂ ∈ sRadical S ⊥ := by
      rw [← hrad_mul]
      exact le_sRadical S (I * J) (Ideal.mul_mem_mul hf₁I hf₂J)
    have hsub₁ : C₁ ⊆ sZeroLocus S {f₁} := by
      rw [hI]
      exact sZeroLocus_anti_mono (Set.singleton_subset_iff.mpr hf₁I)
    have hsub₂ : C₂ ⊆ sZeroLocus S {f₂} := by
      rw [hJ]
      exact sZeroLocus_anti_mono (Set.singleton_subset_iff.mpr hf₂J)
    have hinter_f : sZeroLocus S ({f₁} : Set R) ∩ sZeroLocus S ({f₂} : Set R) = ∅ := by
      rw [← sZeroLocus_span S {f₁}, ← sZeroLocus_span S {f₂}, ← sZeroLocus_sup]
      refine sZeroLocus_eq_empty_iff_inter_nonempty.mpr ⟨f₁ + f₂, ?_, hsumS⟩
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
    have heq₁ : C₁ = sZeroLocus S {f₁} := by
      refine Subset.antisymm hsub₁ fun P hPf₁ ↦ ?_
      rcases Set.eq_univ_iff_forall.mp hunion P with hPC₁ | hPC₂
      · exact hPC₁
      · exfalso
        exact Set.eq_empty_iff_forall_notMem.mp hinter_f P ⟨hPf₁, hsub₂ hPC₂⟩
    have heq₂ : C₂ = sZeroLocus S {f₂} := by
      refine Subset.antisymm hsub₂ fun P hPf₂ ↦ ?_
      rcases Set.eq_univ_iff_forall.mp hunion P with hPC₁ | hPC₂
      · exfalso
        exact Set.eq_empty_iff_forall_notMem.mp hinter_f P ⟨hsub₁ hPC₁, hPf₂⟩
      · exact hPC₂
    exact ⟨f₁, f₂, heq₁, heq₂, hsumS, hprod_rad⟩
  tfae_have 2 → 3 := by
    rintro ⟨f₁, f₂, hC₁, hC₂, -, -⟩
    refine ⟨?_, ?_⟩
    · rw [hC₁_compl, hC₂, ← sBasicOpen_eq_compl]
      exact sFlatTopology_isClosed_sBasicOpen S f₂
    · rw [hC₂_compl, hC₁, ← sBasicOpen_eq_compl]
      exact sFlatTopology_isClosed_sBasicOpen S f₁
  tfae_have 3 → 1 := by
    rintro ⟨hC₁, hC₂⟩
    have hC₁_open : IsOpen (toSFlatSet C₁) := by
      rw [hC₁_compl, toSFlatSet_compl, isOpen_compl_iff]
      exact isClosed_toSFlatSet_iff.mpr hC₂
    have hC₂_open : IsOpen (toSFlatSet C₂) := by
      rw [hC₂_compl, toSFlatSet_compl, isOpen_compl_iff]
      exact isClosed_toSFlatSet_iff.mpr hC₁
    have hC₁_comp : IsCompact (toSFlatSet C₁) :=
      (isClosed_toSFlatSet_iff.mpr hC₁).isCompact
    have hC₂_comp : IsCompact (toSFlatSet C₂) :=
      (isClosed_toSFlatSet_iff.mpr hC₂).isCompact
    obtain ⟨I₁, -, heq₁⟩ := isCompact_and_isOpen_withSFlatTopology_iff.mp ⟨hC₁_comp, hC₁_open⟩
    obtain ⟨I₂, -, heq₂⟩ := isCompact_and_isOpen_withSFlatTopology_iff.mp ⟨hC₂_comp, hC₂_open⟩
    rw [toSFlatSet_injective S heq₁, toSFlatSet_injective S heq₂]
    exact ⟨isClosed_sZeroLocus S (I₁ : Set R), isClosed_sZeroLocus S (I₂ : Set R)⟩
  tfae_finish

private theorem preconnectedSpace_iff_closed_partition (X : Type*) [TopologicalSpace X] :
    PreconnectedSpace X ↔
      ∀ C₁ C₂ : Set X, C₁ ∪ C₂ = Set.univ → C₁ ∩ C₂ = ∅ →
        IsClosed C₁ → IsClosed C₂ → C₁ = ∅ ∨ C₂ = ∅ := by
  constructor
  · intro hpre C₁ C₂ hunion hinter hC₁ hC₂
    by_contra! hne
    obtain ⟨hC₁_ne, hC₂_ne⟩ := hne
    have h₁_compl : C₁ = C₂ᶜ := eq_compl_of_union_eq_univ_of_inter_eq_empty hunion hinter
    have h₂_compl : C₂ = C₁ᶜ :=
      eq_compl_of_union_eq_univ_of_inter_eq_empty (Set.union_comm C₁ C₂ ▸ hunion)
        (Set.inter_comm C₁ C₂ ▸ hinter)
    have hC₁_open : IsOpen C₁ := h₁_compl ▸ hC₂.isOpen_compl
    have hC₂_open : IsOpen C₂ := h₂_compl ▸ hC₁.isOpen_compl
    have hinter_ne := hpre.isPreconnected_univ C₁ C₂ hC₁_open hC₂_open
      (hunion ▸ Subset.rfl)
      (by simpa using hC₁_ne)
      (by simpa using hC₂_ne)
    rw [Set.univ_inter] at hinter_ne
    exact hinter_ne.ne_empty hinter
  · intro hpart
    refine ⟨fun U₁ U₂ hU₁ hU₂ huniv hne₁ hne₂ ↦ ?_⟩
    rw [Set.univ_inter] at hne₁ hne₂ ⊢
    by_contra hinter
    rw [Set.not_nonempty_iff_eq_empty] at hinter
    have hunion : U₁ ∪ U₂ = Set.univ := Set.univ_subset_iff.mp huniv
    have h₁_compl : U₁ = U₂ᶜ := eq_compl_of_union_eq_univ_of_inter_eq_empty hunion hinter
    have h₂_compl : U₂ = U₁ᶜ :=
      eq_compl_of_union_eq_univ_of_inter_eq_empty (Set.union_comm U₁ U₂ ▸ hunion)
        (Set.inter_comm U₁ U₂ ▸ hinter)
    have hU₁_cl : IsClosed U₁ := h₁_compl ▸ isClosed_compl_iff.mpr hU₂
    have hU₂_cl : IsClosed U₂ := h₂_compl ▸ isClosed_compl_iff.mpr hU₁
    rcases hpart U₁ U₂ hunion hinter hU₁_cl hU₂_cl with rfl | rfl
    · exact hne₁.ne_empty rfl
    · exact hne₂.ne_empty rfl

/-- `Spec_S R` is preconnected with respect to the `S`-flat topology if and only if it is
preconnected with respect to the `S`-Zariski topology. -/
theorem preconnectedSpace_withSFlatTopology_iff (S : Submonoid R) :
    PreconnectedSpace (WithSFlatTopology R S) ↔ PreconnectedSpace (SPrimeSpectrum R S) := by
  rw [preconnectedSpace_iff_closed_partition, preconnectedSpace_iff_closed_partition]
  constructor
  · intro h C₁ C₂ hunion hinter hC₁ hC₂
    have hunion' : toSFlatSet C₁ ∪ toSFlatSet C₂ = Set.univ := by
      rw [← toSFlatSet_union, hunion, toSFlatSet_univ]
    have hinter' : toSFlatSet C₁ ∩ toSFlatSet C₂ = ∅ := by
      rw [← toSFlatSet_inter, hinter, toSFlatSet_empty]
    have htfae := (sZariski_sFlat_closed_partition_tfae hunion hinter).out 1 3
    have hsFlat : IsClosed[sFlatTopology R S] C₁ ∧ IsClosed[sFlatTopology R S] C₂ :=
      htfae.mp ⟨hC₁, hC₂⟩
    rcases h (toSFlatSet C₁) (toSFlatSet C₂) hunion' hinter'
        (isClosed_toSFlatSet_iff.mpr hsFlat.1) (isClosed_toSFlatSet_iff.mpr hsFlat.2) with h₁ | h₂
    · left
      exact toSFlatSet_injective S (h₁.trans (toSFlatSet_empty S).symm)
    · right
      exact toSFlatSet_injective S (h₂.trans (toSFlatSet_empty S).symm)
  · intro h W₁ W₂ hunion hinter hW₁ hW₂
    let C₁ : Set (SPrimeSpectrum R S) := WithTopology.toTopology (sFlatTopology R S) ⁻¹' W₁
    let C₂ : Set (SPrimeSpectrum R S) := WithTopology.toTopology (sFlatTopology R S) ⁻¹' W₂
    have hW₁_eq : W₁ = toSFlatSet C₁ := by
      ext x
      rw [mem_toSFlatSet]
      change x ∈ W₁ ↔ WithTopology.toTopology (sFlatTopology R S) x.ofTopology ∈ W₁
      rw [WithTopology.toTopology_ofTopology]
    have hW₂_eq : W₂ = toSFlatSet C₂ := by
      ext x
      rw [mem_toSFlatSet]
      change x ∈ W₂ ↔ WithTopology.toTopology (sFlatTopology R S) x.ofTopology ∈ W₂
      rw [WithTopology.toTopology_ofTopology]
    have hunion' : C₁ ∪ C₂ = Set.univ :=
      toSFlatSet_injective S
        (by rw [toSFlatSet_union, ← hW₁_eq, ← hW₂_eq, hunion, toSFlatSet_univ])
    have hinter' : C₁ ∩ C₂ = ∅ :=
      toSFlatSet_injective S
        (by rw [toSFlatSet_inter, ← hW₁_eq, ← hW₂_eq, hinter, toSFlatSet_empty])
    have hsFlat : IsClosed[sFlatTopology R S] C₁ ∧ IsClosed[sFlatTopology R S] C₂ :=
      ⟨isClosed_toSFlatSet_iff.mp (hW₁_eq ▸ hW₁), isClosed_toSFlatSet_iff.mp (hW₂_eq ▸ hW₂)⟩
    have hsZar : IsClosed C₁ ∧ IsClosed C₂ :=
      ((sZariski_sFlat_closed_partition_tfae hunion' hinter').out 3 1).mp hsFlat
    rcases h C₁ C₂ hunion' hinter' hsZar.1 hsZar.2 with h₁ | h₂
    · left
      rw [hW₁_eq, h₁, toSFlatSet_empty]
    · right
      rw [hW₂_eq, h₂, toSFlatSet_empty]

/-- `Spec_S R` is connected with respect to the `S`-flat topology if and only if it is connected
with respect to the `S`-Zariski topology. -/
theorem connectedSpace_withSFlatTopology_iff (S : Submonoid R) :
    ConnectedSpace (WithSFlatTopology R S) ↔ ConnectedSpace (SPrimeSpectrum R S) := by
  have hne : Nonempty (WithSFlatTopology R S) ↔ Nonempty (SPrimeSpectrum R S) :=
    (WithTopology.equiv (SPrimeSpectrum R S) (sFlatTopology R S)).nonempty_congr
  constructor
  · intro h
    have hpre : PreconnectedSpace (SPrimeSpectrum R S) :=
      (preconnectedSpace_withSFlatTopology_iff S).mp h.toPreconnectedSpace
    have hnonempty : Nonempty (SPrimeSpectrum R S) := hne.mp h.toNonempty
    exact { toPreconnectedSpace := hpre, toNonempty := hnonempty }
  · intro h
    have hpre : PreconnectedSpace (WithSFlatTopology R S) :=
      (preconnectedSpace_withSFlatTopology_iff S).mpr h.toPreconnectedSpace
    have hnonempty : Nonempty (WithSFlatTopology R S) := hne.mpr h.toNonempty
    exact { toPreconnectedSpace := hpre, toNonempty := hnonempty }

/-! ### Section 6: Noetherianness -/

/-- If `I` is an ideal of `R` and `P ∈ D_S(I)`, then the `S`-flat closure `Λ(P)` is contained in
`D_S(I)`. -/
theorem sFlatClosure_subset_sBasicOpenIdeal {S : Submonoid R} {I : Ideal R}
    {P : SPrimeSpectrum R S} (hP : P ∈ sBasicOpenIdeal S I) :
    sFlatClosure P ⊆ sBasicOpenIdeal S I := by
  intro Q hQ
  obtain ⟨s, hs, hsQ⟩ := mem_sFlatClosure_iff.mp hQ
  rw [sBasicOpenIdeal_eq_compl, Set.mem_compl_iff] at hP ⊢
  intro hQI
  obtain ⟨t, ht, htI⟩ := mem_sZeroLocus.mp hQI
  refine hP (mem_sZeroLocus.mpr ⟨s * t, S.mul_mem hs ht, fun x hxI ↦ ?_⟩)
  simpa [mul_assoc] using hsQ (t * x) (htI x hxI)

private theorem isIrreducible_inter_biInter_open_nonempty {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsIrreducible A) {α : Type*} (F : Finset α) (U : α → Set X)
    (hUo : ∀ a ∈ F, IsOpen (U a)) (hne : ∀ a ∈ F, (A ∩ U a).Nonempty) :
    (A ∩ ⋂ a ∈ F, U a).Nonempty := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using hA.nonempty
  | insert b s _ ih =>
    have hUo_b : IsOpen (U b) := hUo b (Finset.mem_insert_self b s)
    have hUo_s : IsOpen (⋂ a ∈ s, U a) :=
      isOpen_biInter_finset fun a ha ↦ hUo a (Finset.mem_insert_of_mem ha)
    have hne_b : (A ∩ U b).Nonempty := hne b (Finset.mem_insert_self b s)
    have hne_s : (A ∩ ⋂ a ∈ s, U a).Nonempty :=
      ih (fun a ha ↦ hUo a (Finset.mem_insert_of_mem ha))
         (fun a ha ↦ hne a (Finset.mem_insert_of_mem ha))
    have hpre := hA.isPreirreducible (U b) (⋂ a ∈ s, U a) hUo_b hUo_s hne_b hne_s
    simpa [Finset.set_biInter_insert, Set.inter_assoc] using hpre

/-- Four-way characterization of Noetherianness of `Spec_S R` with respect to the `S`-flat
topology:
(1) `Spec_S R` is a Noetherian space with respect to the `S`-flat topology;
(2) the open subsets of `Spec_S R` with respect to the `S`-flat topology are precisely `V_S(I)`
where `I` runs through finitely generated ideals of `R`;
(3) for every prime ideal `P` of `R` disjoint from `S`, `Λ(P) = D_S(f)` for some `f ∈ R`;
(4) every arbitrary intersection of `S`-Zariski open subsets of `Spec_S R` is `S`-Zariski open. -/
theorem sFlat_noetherianSpace_tfae (S : Submonoid R) :
    List.TFAE
      [NoetherianSpace (WithSFlatTopology R S),
       ∀ U : Set (SPrimeSpectrum R S),
         IsOpen[sFlatTopology R S] U ↔
           ∃ I : Ideal R, I.FG ∧ U = sZeroLocus S (I : Set R),
       ∀ (P : Ideal R) (hP : P.IsPrime) (hd : Disjoint (P : Set R) (S : Set R)),
         ∃ f : R, sFlatClosure (SPrimeSpectrum.ofPrimeDisjoint P hP hd) = sBasicOpen S f,
       ∀ 𝒰 : Set (Set (SPrimeSpectrum R S)), (∀ U ∈ 𝒰, IsOpen U) → IsOpen (⋂₀ 𝒰)] := by
  tfae_have 1 → 2 := by
    intro hnoeth U
    constructor
    · intro hU
      have hUo : IsOpen (toSFlatSet U) := isOpen_toSFlatSet_iff.mpr hU
      have hUc : IsCompact (toSFlatSet U) :=
        (TopologicalSpace.noetherianSpace_iff_opens (WithSFlatTopology R S)).mp hnoeth
          ⟨toSFlatSet U, hUo⟩
      obtain ⟨I, hIfg, heq⟩ := isCompact_and_isOpen_withSFlatTopology_iff.mp ⟨hUc, hUo⟩
      exact ⟨I, hIfg, toSFlatSet_injective S heq⟩
    · rintro ⟨I, hIfg, rfl⟩
      exact sFlatTopology_isOpen_sZeroLocus_of_fg hIfg
  tfae_have 2 → 3 := by
    intro h2 P hP hd
    let P₀ : SPrimeSpectrum R S := SPrimeSpectrum.ofPrimeDisjoint P hP hd
    have hopen_compl : IsOpen[sFlatTopology R S] (sFlatClosure P₀)ᶜ := by
      rw [@isOpen_compl_iff _ _ (sFlatTopology R S)]
      exact isClosed_sFlatClosure P₀
    obtain ⟨I, hIfg, hcompl⟩ := (h2 (sFlatClosure P₀)ᶜ).mp hopen_compl
    obtain ⟨F, hF⟩ := hIfg
    have hcl_eq : sFlatClosure P₀ = ⋃ f ∈ F, sBasicOpen S f := by
      have hcl_basic : sFlatClosure P₀ = sBasicOpenIdeal S I := by
        simpa [sBasicOpenIdeal_eq_compl] using congrArg compl hcompl
      rw [hcl_basic, sBasicOpenIdeal_eq_compl, ← hF, sZeroLocus_span]
      ext Q
      simp only [Set.mem_compl_iff, mem_sZeroLocus_iff_subset_toPrimeSpectrum,
        Set.mem_iUnion, exists_prop, mem_sBasicOpen_iff_notMem_toPrimeSpectrum]
      constructor
      · intro hnot
        by_contra! hall
        exact hnot fun x hx ↦ hall x hx
      · rintro ⟨f, hfF, hfQ⟩ hsub
        exact hfQ (hsub hfF)
    have hex_sub : ∃ f ∈ F, sFlatClosure P₀ ⊆ sBasicOpen S f := by
      by_contra! hnot
      have hne_each : ∀ f ∈ F,
          (toSFlatSet (sFlatClosure P₀) ∩
            toSFlatSet (sZeroLocus S ({f} : Set R))).Nonempty := by
        intro f hfF
        obtain ⟨Q, hQcl, hQnot⟩ := Set.not_subset.mp (hnot f hfF)
        have hQz : Q ∈ sZeroLocus S ({f} : Set R) := by
          rwa [sBasicOpen_eq_compl, Set.notMem_compl_iff] at hQnot
        exact ⟨WithTopology.toTopology (sFlatTopology R S) Q,
          mem_toSFlatSet.mpr hQcl, mem_toSFlatSet.mpr hQz⟩
      obtain ⟨x, hxcl, hxint⟩ :=
        isIrreducible_inter_biInter_open_nonempty
          (isIrreducible_toSFlatSet_sFlatClosure P₀) F
          (fun f ↦ toSFlatSet (sZeroLocus S ({f} : Set R)))
          (fun f _ ↦ isOpen_toSFlatSet_sZeroLocus_singleton S f)
          hne_each
      have hx_union : x.ofTopology ∈ ⋃ f ∈ F, sBasicOpen S f := by
        rw [← hcl_eq]
        exact mem_toSFlatSet.mp hxcl
      obtain ⟨f, hfF, hxf⟩ := Set.mem_iUnion₂.mp hx_union
      have hxf' : x.ofTopology ∈ sZeroLocus S ({f} : Set R) :=
        mem_toSFlatSet.mp ((Set.mem_iInter₂.mp hxint) f hfF)
      exact ((sBasicOpen_eq_compl S f) ▸ hxf) hxf'
    obtain ⟨f, hfF, hsub⟩ := hex_sub
    refine ⟨f, Subset.antisymm hsub ?_⟩
    rw [hcl_eq]
    exact Set.subset_biUnion_of_mem hfF
  tfae_have 3 → 4 := by
    intro h3 𝒰 h𝒰
    have heq : ⋂₀ 𝒰 = ⋃ Q ∈ ⋂₀ 𝒰, sFlatClosure Q := by
      refine Subset.antisymm (fun Q hQ ↦ Set.mem_biUnion hQ (mem_sFlatClosure_self Q)) ?_
      refine Set.iUnion₂_subset fun Q hQ P hPQ ↦ Set.mem_sInter.mpr fun U hU ↦ ?_
      obtain ⟨I, rfl⟩ := isOpen_iff_exists_sBasicOpenIdeal.mp (h𝒰 U hU)
      exact sFlatClosure_subset_sBasicOpenIdeal (Set.mem_sInter.mp hQ _ hU) hPQ
    rw [heq]
    refine isOpen_biUnion fun Q _ ↦ ?_
    rw [← sFlatClosure_ofPrimeDisjoint_toPrimeSpectrum Q]
    obtain ⟨f, hf⟩ := h3 (Q.toPrimeSpectrum).asIdeal (Q.toPrimeSpectrum).isPrime
      Q.disjoint_toPrimeSpectrum_asIdeal
    rw [hf]
    exact isOpen_sBasicOpen S f
  tfae_have 4 → 1 := by
    intro h4
    rw [TopologicalSpace.noetherianSpace_iff_opens]
    rintro ⟨W, hWo⟩
    let U : Set (SPrimeSpectrum R S) := WithTopology.toTopology (sFlatTopology R S) ⁻¹' W
    have hW_eq : W = toSFlatSet U := by
      ext x
      rw [mem_toSFlatSet]
      change x ∈ W ↔ WithTopology.toTopology (sFlatTopology R S) x.ofTopology ∈ W
      rw [WithTopology.toTopology_ofTopology]
    have hUo : IsOpen[sFlatTopology R S] U := (WithTopology.isOpen_iff (sFlatTopology R S)).mp hWo
    obtain ⟨K, -, hUeq⟩ := isOpen_sFlat_iff_exists_iUnion_fg.mp hUo
    let 𝒰 : Set (Set (SPrimeSpectrum R S)) := {V | ∃ J ∈ K, V = sBasicOpenIdeal S J}
    have hUc_eq : Uᶜ = ⋂₀ 𝒰 := by
      ext P
      simp only [hUeq, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and,
        Set.mem_sInter, 𝒰]
      constructor
      · rintro hall V ⟨J, hJK, rfl⟩
        rw [sBasicOpenIdeal_eq_compl]
        exact hall J hJK
      · intro hall J hJK hPJ
        exact (sBasicOpenIdeal_eq_compl S J ▸ hall (sBasicOpenIdeal S J) ⟨J, hJK, rfl⟩) hPJ
    have hUc_open : IsOpen Uᶜ := by
      rw [hUc_eq]
      refine h4 𝒰 ?_
      rintro V ⟨J, -, rfl⟩
      exact isOpen_sBasicOpenIdeal S J
    have hU_closed : IsClosed U := isOpen_compl_iff.mp hUc_open
    change IsCompact W
    rw [hW_eq]
    exact isCompact_sFlat_of_isClosed_sZariski hU_closed
  tfae_finish

/-- Under `S`-flat Noetherianness of `Spec_S R`, arbitrary indexed intersections (over any index
universe `Sort*`) of `S`-Zariski open subsets are `S`-Zariski open. -/
theorem isOpen_iInter_of_sFlat_noetherianSpace {ι : Sort*} {S : Submonoid R}
    (h : NoetherianSpace (WithSFlatTopology R S))
    (U : ι → Set (SPrimeSpectrum R S)) (hU : ∀ i, IsOpen (U i)) :
    IsOpen (⋂ i, U i) := by
  have h4 := ((sFlat_noetherianSpace_tfae S).out 1 4).mp h
  rw [← Set.sInter_range U]
  refine h4 (Set.range U) ?_
  rintro _ ⟨i, rfl⟩
  exact hU i

/-- Indexed arbitrary-intersection characterization of `S`-flat Noetherianness of `Spec_S R`. -/
theorem sFlat_noetherianSpace_iff_forall_iInter_isOpen {S : Submonoid R} :
    NoetherianSpace (WithSFlatTopology R S) ↔
      ∀ (U : Set (SPrimeSpectrum R S) → Set (SPrimeSpectrum R S)),
        (∀ V, IsOpen (U V)) → IsOpen (⋂ V, U V) := by
  have htfae := (sFlat_noetherianSpace_tfae S).out 1 4
  rw [htfae]
  constructor
  · exact fun h4 U hU ↦ isOpen_iInter_of_sFlat_noetherianSpace (htfae.mpr h4) U hU
  · intro hall 𝒰 h𝒰
    classical
    have heq : ⋂₀ 𝒰 = ⋂ V : Set (SPrimeSpectrum R S), (if V ∈ 𝒰 then V else Set.univ) := by
      ext P
      simp only [Set.mem_sInter, Set.mem_iInter]
      constructor
      · intro h V
        split_ifs with hV
        · exact h V hV
        · exact Set.mem_univ P
      · intro h V hV
        simpa [hV] using h V
    rw [heq]
    refine hall _ fun V ↦ ?_
    split_ifs with hV
    · exact h𝒰 V hV
    · exact isOpen_univ

end ConnectivityAndNoetherian

/-! ### Concrete Intended-Domain Benchmarks -/

section Benchmarks

/-- `0 ∉ {2^n | n ∈ ℕ}` in `ℤ`. -/
theorem zero_notMem_powers_two_int : (0 : ℤ) ∉ Submonoid.powers (2 : ℤ) := by
  rintro ⟨n, hn⟩
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hn

private theorem not_three_dvd_two_pow_int : ∀ n : ℕ, ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ n)
  | 0 => by omega
  | n + 1 => by
    rintro ⟨c, hc⟩
    apply not_three_dvd_two_pow_int n
    have hrem : (2 : ℤ) ^ n = 3 * ((2 : ℤ) ^ n / 3) + (2 : ℤ) ^ n % 3 := by omega
    have hmod_cases : (2 : ℤ) ^ n % 3 = 0 ∨ (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
      omega
    rcases hmod_cases with h0 | h1 | h2
    · exact ⟨(2 : ℤ) ^ n / 3, by omega⟩
    · exfalso
      rw [pow_succ, hrem, h1] at hc
      omega
    · exfalso
      rw [pow_succ, hrem, h2] at hc
      omega

/-- In `R = ℤ` with `S = {2^n | n ∈ ℕ}`, the ideal `(6)` is an `S`-prime ideal that is not prime,
demonstrating that `Spec_S R` strictly enlarges `{P ∈ Spec R | P ∩ S = ∅}`. -/
theorem isSPrime_and_not_isPrime_span_six_int :
    IsSPrime (Submonoid.powers (2 : ℤ)) (Ideal.span {(6 : ℤ)}) ∧
      ¬ (Ideal.span {(6 : ℤ)}).IsPrime := by
  rw [isSPrime_def]
  refine ⟨⟨?_, 2, ⟨1, pow_one 2⟩, fun a b hab ↦ ?_⟩, fun hprime ↦ ?_⟩
  · refine Set.disjoint_left.mpr fun x hx6 hx2 ↦ ?_
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx6
    obtain ⟨n, hn⟩ := hx2
    exact not_three_dvd_two_pow_int n ⟨2 * k, by linarith⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hab
    have ha_div : a = 3 * (a / 3) + a % 3 := by omega
    have hb_div : b = 3 * (b / 3) + b % 3 := by omega
    have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha_cases with ha0 | ha1 | ha2
    · left
      exact Ideal.mem_span_singleton.mpr ⟨a / 3, by omega⟩
    · rcases hb_cases with hb0 | hb1 | hb2
      · right
        exact Ideal.mem_span_singleton.mpr ⟨b / 3, by omega⟩
      · exfalso
        have hmul : a * b = 3 * (3 * (a / 3) * (b / 3) + a / 3 + b / 3) + 1 := by
          conv_lhs => rw [ha_div, hb_div, ha1, hb1]
          ring
        omega
      · exfalso
        have hmul : a * b = 3 * (3 * (a / 3) * (b / 3) + 2 * (a / 3) + b / 3) + 2 := by
          conv_lhs => rw [ha_div, hb_div, ha1, hb2]
          ring
        omega
    · rcases hb_cases with hb0 | hb1 | hb2
      · right
        exact Ideal.mem_span_singleton.mpr ⟨b / 3, by omega⟩
      · exfalso
        have hmul : a * b = 3 * (3 * (a / 3) * (b / 3) + a / 3 + 2 * (b / 3)) + 2 := by
          conv_lhs => rw [ha_div, hb_div, ha2, hb1]
          ring
        omega
      · exfalso
        have hmul : a * b = 3 * (3 * (a / 3) * (b / 3) + 2 * (a / 3) + 2 * (b / 3) + 1) + 1 := by
          conv_lhs => rw [ha_div, hb_div, ha2, hb2]
          ring
        omega
  · have hmem : (2 : ℤ) * 3 ∈ Ideal.span {(6 : ℤ)} :=
      Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
    rcases hprime.mem_or_mem hmem with h2 | h3
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2
      omega
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3
      omega

/-- Concrete failure of `T_0` separation and non-uniqueness of `S`-flat generic points on
`Spec_S ℤ` for `S = {2^n | n ∈ ℕ}`: `(6) ≠ (3)` in `Spec_S ℤ` yet `Λ((6)) = Λ((3))`. -/
theorem not_t0Space_and_nonunique_genericPoint_int_powers_two :
    ¬ T0Space (WithSFlatTopology ℤ (Submonoid.powers (2 : ℤ))) ∧
      ∃ P Q : SPrimeSpectrum ℤ (Submonoid.powers (2 : ℤ)),
        P ≠ Q ∧ sFlatClosure P = sFlatClosure Q := by
  refine ⟨fun ht0 ↦ isSPrime_and_not_isPrime_span_six_int.2
    ((t0Space_withSFlatTopology_iff _).mp ht0 _ isSPrime_and_not_isPrime_span_six_int.1), ?_⟩
  let P₆ : SPrimeSpectrum ℤ (Submonoid.powers (2 : ℤ)) :=
    ⟨Ideal.span {(6 : ℤ)}, isSPrime_and_not_isPrime_span_six_int.1⟩
  let P₃ : SPrimeSpectrum ℤ (Submonoid.powers (2 : ℤ)) :=
    SPrimeSpectrum.ofPrimeDisjoint (P₆.toPrimeSpectrum).asIdeal
      (P₆.toPrimeSpectrum).isPrime P₆.disjoint_toPrimeSpectrum_asIdeal
  refine ⟨P₃, P₆, fun heq ↦ ?_, sFlatClosure_ofPrimeDisjoint_toPrimeSpectrum P₆⟩
  have hprime₆ : (Ideal.span {(6 : ℤ)}).IsPrime := by
    have has : (Ideal.span {(6 : ℤ)}) = P₃.asIdeal :=
      (congrArg SPrimeSpectrum.asIdeal heq).symm
    rw [has, SPrimeSpectrum.ofPrimeDisjoint_asIdeal]
    exact (P₆.toPrimeSpectrum).isPrime
  exact isSPrime_and_not_isPrime_span_six_int.2 hprime₆

/-- `Spec_S ℤ` with `S = {2^n | n ∈ ℕ}` is Noetherian in the `S`-Zariski topology. -/
theorem noetherianSpace_sZariski_int_powers_two :
    NoetherianSpace (SPrimeSpectrum ℤ (Submonoid.powers (2 : ℤ))) :=
  ((sZariski_noetherianSpace_tfae (Submonoid.powers (2 : ℤ))).out 2 1).mp fun I ↦
    IsSRadicallyFinite.of_fg (IsNoetherian.noetherian I)

/-- In `R = ZMod 12` with `S = {2^n | n ∈ ℕ}`, `0 ∉ S`, `(6)` is a non-prime `S`-prime ideal, and
`Spec_S(ZMod 12)` is a nonempty Noetherian space in the `S`-flat topology (jointly inhabiting all
conditions of `sFlat_noetherianSpace_tfae`). -/
theorem zmod12_sFlat_noetherian_and_nonprime_benchmark :
    (0 : ZMod 12) ∉ Submonoid.powers (2 : ZMod 12) ∧
      Nonempty (WithSFlatTopology (ZMod 12) (Submonoid.powers (2 : ZMod 12))) ∧
      (IsSPrime (Submonoid.powers (2 : ZMod 12)) (Ideal.span {(6 : ZMod 12)}) ∧
        ¬ (Ideal.span {(6 : ZMod 12)}).IsPrime) ∧
      NoetherianSpace (WithSFlatTopology (ZMod 12) (Submonoid.powers (2 : ZMod 12))) := by
  let S : Submonoid (ZMod 12) := Submonoid.powers (2 : ZMod 12)
  let ψ : ZMod 12 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)
  have : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have hdom₃ : ∀ u v : ZMod 3, u * v = 0 → u = 0 ∨ v = 0 := by decide
  have hu2 : IsUnit (ψ 2) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  have h0S : (0 : ZMod 12) ∉ S := by
    rintro ⟨n, hn⟩
    have hu0 : IsUnit (0 : ZMod 3) := by
      have hmap : ψ ((2 : ZMod 12) ^ n) = ψ 0 := congrArg ψ hn
      rw [map_pow, map_zero] at hmap
      exact hmap ▸ hu2.pow n
    exact not_isUnit_zero hu0
  have hne : Nonempty (WithSFlatTopology (ZMod 12) S) :=
    (WithTopology.equiv (SPrimeSpectrum (ZMod 12) S)
      (sFlatTopology (ZMod 12) S)).nonempty_congr.mpr (SPrimeSpectrum.nonempty_of_zero_notMem h0S)
  have h6_sprime : IsSPrime S (Ideal.span {(6 : ZMod 12)}) := by
    rw [isSPrime_def]
    refine ⟨Set.disjoint_left.mpr fun x hx6 hxS ↦ ?_, 2, ⟨1, pow_one 2⟩, fun a b hab ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx6
      obtain ⟨n, hn⟩ := hxS
      have hmap : ψ ((2 : ZMod 12) ^ n) = ψ (6 * k) := congrArg ψ hn
      have hψ6 : ψ 6 = 0 := by decide
      rw [map_pow, map_mul, hψ6, zero_mul] at hmap
      exact not_isUnit_zero (hmap ▸ hu2.pow n)
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hab
      have hmul0 : ψ a * ψ b = 0 := by
        have hmap := congrArg ψ hk
        have hψ6 : ψ 6 = 0 := by decide
        simpa [map_mul, hψ6] using hmap
      have hcases : ∀ x : ZMod 12,
          ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3) x = 0 →
            ∃ c : ZMod 12, (2 : ZMod 12) * x = 6 * c := by
        decide
      rcases hdom₃ (ψ a) (ψ b) hmul0 with ha0 | hb0
      · exact Or.inl (Ideal.mem_span_singleton.mpr (hcases a ha0))
      · exact Or.inr (Ideal.mem_span_singleton.mpr (hcases b hb0))
  have h6_not_prime : ¬ (Ideal.span {(6 : ZMod 12)}).IsPrime := by
    intro hp
    have hmem : (2 : ZMod 12) * 3 ∈ Ideal.span {(6 : ZMod 12)} :=
      Ideal.mem_span_singleton.mpr ⟨1, by decide⟩
    have hn2 : ¬ ∃ k : ZMod 12, (2 : ZMod 12) = 6 * k := by decide
    have hn3 : ¬ ∃ k : ZMod 12, (3 : ZMod 12) = 6 * k := by decide
    rcases hp.mem_or_mem hmem with h2 | h3
    · exact hn2 (Ideal.mem_span_singleton.mp h2)
    · exact hn3 (Ideal.mem_span_singleton.mp h3)
  have : Finite (Ideal (ZMod 12)) :=
    Finite.of_injective (fun I : Ideal (ZMod 12) ↦ (I : Set (ZMod 12))) SetLike.coe_injective
  have : Finite (SPrimeSpectrum (ZMod 12) S) :=
    Finite.of_injective SPrimeSpectrum.asIdeal fun _ _ ↦ SPrimeSpectrum.ext
  have : Finite (WithSFlatTopology (ZMod 12) S) :=
    Finite.of_equiv (SPrimeSpectrum (ZMod 12) S)
      (WithTopology.equiv (SPrimeSpectrum (ZMod 12) S) (sFlatTopology (ZMod 12) S)).symm
  have hnoeth : NoetherianSpace (WithSFlatTopology (ZMod 12) S) := by
    rw [TopologicalSpace.noetherianSpace_iff_opens]
    intro U
    exact (Set.toFinite (U : Set (WithSFlatTopology (ZMod 12) S))).isCompact
  exact ⟨h0S, hne, ⟨h6_sprime, h6_not_prime⟩, hnoeth⟩

/-- In `R = ZMod 30` with `S = {2^n | n ∈ ℕ}`, `f₁ = 3` and `f₂ = 5` yield a nontrivial disjoint
clopen decomposition `Spec_S R = V_S(3) ∪ V_S(5)` (`3 + 5 = 2^3 ∈ S`, `2 * (3 * 5) = 0`),
witnessing all conditions of `sZariski_sFlat_closed_partition_tfae` and disconnectedness of
`Spec_S(ZMod 30)` in both topologies. -/
theorem zmod30_disconnected_clopen_partition_benchmark :
    let S : Submonoid (ZMod 30) := Submonoid.powers (2 : ZMod 30)
    let C₁ : Set (SPrimeSpectrum (ZMod 30) S) := sZeroLocus S {(3 : ZMod 30)}
    let C₂ : Set (SPrimeSpectrum (ZMod 30) S) := sZeroLocus S {(5 : ZMod 30)}
    C₁.Nonempty ∧ C₂.Nonempty ∧
      C₁ ∪ C₂ = Set.univ ∧ C₁ ∩ C₂ = ∅ ∧
      (3 : ZMod 30) + 5 ∈ S ∧ (3 : ZMod 30) * 5 ∈ sRadical S ⊥ ∧
      IsClosed[sFlatTopology (ZMod 30) S] C₁ ∧ IsClosed[sFlatTopology (ZMod 30) S] C₂ ∧
      ¬ ConnectedSpace (WithSFlatTopology (ZMod 30) S) ∧
      ¬ ConnectedSpace (SPrimeSpectrum (ZMod 30) S) := by
  intro S C₁ C₂
  let ψ₃ : ZMod 30 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 30) (ZMod 3)
  let ψ₅ : ZMod 30 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 30) (ZMod 5)
  have : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have hdom₃ : ∀ u v : ZMod 3, u * v = 0 → u = 0 ∨ v = 0 := by decide
  have hdom₅ : ∀ u v : ZMod 5, u * v = 0 → u = 0 ∨ v = 0 := by decide
  have hu₃ : IsUnit (ψ₃ 2) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  have hu₅ : IsUnit (ψ₅ 2) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have hp₃ : (RingHom.ker ψ₃).IsPrime := by
    refine ⟨?_, fun {a b} hab ↦ ?_⟩
    · intro htop
      have h1 : ψ₃ 1 = 0 := RingHom.mem_ker.mp (htop ▸ Submodule.mem_top)
      revert h1
      decide
    · have h0 : ψ₃ a * ψ₃ b = 0 := by simpa [RingHom.mem_ker, map_mul] using hab
      exact hdom₃ (ψ₃ a) (ψ₃ b) h0
  have hp₅ : (RingHom.ker ψ₅).IsPrime := by
    refine ⟨?_, fun {a b} hab ↦ ?_⟩
    · intro htop
      have h1 : ψ₅ 1 = 0 := RingHom.mem_ker.mp (htop ▸ Submodule.mem_top)
      revert h1
      decide
    · have h0 : ψ₅ a * ψ₅ b = 0 := by simpa [RingHom.mem_ker, map_mul] using hab
      exact hdom₅ (ψ₅ a) (ψ₅ b) h0
  have hd₃ :
      Disjoint ((RingHom.ker ψ₃ : Ideal (ZMod 30)) : Set (ZMod 30)) (S : Set (ZMod 30)) := by
    refine Set.disjoint_left.mpr fun x hxK ⟨n, hn⟩ ↦ ?_
    have hmap : ψ₃ ((2 : ZMod 30) ^ n) = ψ₃ x := congrArg ψ₃ hn
    rw [map_pow, RingHom.mem_ker.mp hxK] at hmap
    exact not_isUnit_zero (hmap ▸ hu₃.pow n)
  have hd₅ :
      Disjoint ((RingHom.ker ψ₅ : Ideal (ZMod 30)) : Set (ZMod 30)) (S : Set (ZMod 30)) := by
    refine Set.disjoint_left.mpr fun x hxK ⟨n, hn⟩ ↦ ?_
    have hmap : ψ₅ ((2 : ZMod 30) ^ n) = ψ₅ x := congrArg ψ₅ hn
    rw [map_pow, RingHom.mem_ker.mp hxK] at hmap
    exact not_isUnit_zero (hmap ▸ hu₅.pow n)
  let P₃ : SPrimeSpectrum (ZMod 30) S := SPrimeSpectrum.ofPrimeDisjoint _ hp₃ hd₃
  let P₅ : SPrimeSpectrum (ZMod 30) S := SPrimeSpectrum.ofPrimeDisjoint _ hp₅ hd₅
  have hC₁_ne : C₁.Nonempty := ⟨P₃, mem_sZeroLocus_singleton.mpr
    ⟨1, S.one_mem, by
      rw [one_mul, SPrimeSpectrum.ofPrimeDisjoint_asIdeal, RingHom.mem_ker]
      decide⟩⟩
  have hC₂_ne : C₂.Nonempty := ⟨P₅, mem_sZeroLocus_singleton.mpr
    ⟨1, S.one_mem, by
      rw [one_mul, SPrimeSpectrum.ofPrimeDisjoint_asIdeal, RingHom.mem_ker]
      decide⟩⟩
  have hsumS : (3 : ZMod 30) + 5 ∈ S := ⟨3, by decide⟩
  have hprod_rad : (3 : ZMod 30) * 5 ∈ sRadical S ⊥ :=
    mem_sRadical.mpr ⟨2, ⟨1, pow_one 2⟩, 1, by simp only [pow_one, Submodule.mem_bot]; decide⟩
  have hunion : C₁ ∪ C₂ = Set.univ := by
    change sZeroLocus S {(3 : ZMod 30)} ∪ sZeroLocus S {(5 : ZMod 30)} = Set.univ
    rw [← sZeroLocus_span S {(3 : ZMod 30)}, ← sZeroLocus_span S {(5 : ZMod 30)},
      ← sZeroLocus_mul, Ideal.span_singleton_mul_span_singleton]
    refine sZeroLocus_eq_univ_iff.mpr (le_antisymm ?_ (sRadical_mono bot_le))
    rw [sRadical_le_iff, Ideal.span_singleton_le_iff_mem]
    exact hprod_rad
  have hinter : C₁ ∩ C₂ = ∅ := by
    change sZeroLocus S {(3 : ZMod 30)} ∩ sZeroLocus S {(5 : ZMod 30)} = ∅
    rw [← sZeroLocus_span S {(3 : ZMod 30)}, ← sZeroLocus_span S {(5 : ZMod 30)},
      ← sZeroLocus_sup]
    refine sZeroLocus_eq_empty_iff_inter_nonempty.mpr ⟨(3 : ZMod 30) + 5, ?_, hsumS⟩
    exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  have htfae := (sZariski_sFlat_closed_partition_tfae hunion hinter).out 2 3
  have hsFlat : IsClosed[sFlatTopology (ZMod 30) S] C₁ ∧
      IsClosed[sFlatTopology (ZMod 30) S] C₂ :=
    htfae.mp ⟨3, 5, rfl, rfl, hsumS, hprod_rad⟩
  have hnot_conn_zar : ¬ ConnectedSpace (SPrimeSpectrum (ZMod 30) S) := by
    intro hconn
    have hpre := (preconnectedSpace_iff_closed_partition (SPrimeSpectrum (ZMod 30) S)).mp
      hconn.toPreconnectedSpace
    rcases hpre C₁ C₂ hunion hinter (isClosed_sZeroLocus S _) (isClosed_sZeroLocus S _) with
      h1 | h2
    · exact hC₁_ne.ne_empty h1
    · exact hC₂_ne.ne_empty h2
  have hnot_conn_flat : ¬ ConnectedSpace (WithSFlatTopology (ZMod 30) S) :=
    fun h ↦ hnot_conn_zar ((connectedSpace_withSFlatTopology_iff S).mp h)
  exact ⟨hC₁_ne, hC₂_ne, hunion, hinter, hsumS, hprod_rad, hsFlat.1, hsFlat.2,
    hnot_conn_flat, hnot_conn_zar⟩

end Benchmarks

end Papers.arxiv_2208_01986
