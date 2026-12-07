module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aqalmoun, "The $S$-flat topology",
   arXiv:2208.01986 (v1), https://arxiv.org/abs/2208.01986. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01986.SFlatCompactness

/-!
# Closures, Irreducibility, Generic Points, and $T_0$ Separation in the $S$-Flat Topology

This file formalizes the second half of Section 4 of `arXiv:2208.01986v2`:

* explicit algebraic description of the $S$-flat closure $\Lambda(P)$ of a point
  $P \in \mathrm{Spec}_S R$;
* existence of a generic point for every $S$-flat irreducible closed subset (`QuasiSober`);
* non-uniqueness of generic points via $sP \in \mathrm{Spec}_S R$ ($s \in S$) and uniqueness among
  prime ideals in $\mathrm{Spec}_S R$;
* order-preserving bijection between $\mathrm{Spec}(S^{-1}R)$ and the $S$-flat irreducible closed
  subsets of $\mathrm{Spec}_S R$, restricting to a bijection between the maximal ideals of
  $S^{-1}R$ and the $S$-flat irreducible components of $\mathrm{Spec}_S R$;
* characterization of the $T_0$ separation axiom on $\mathrm{Spec}_S R$ ($S$-flat) as every
  $S$-prime ideal being prime.

## Main declarations

* `Papers.arxiv_2208_01986.sFlatClosure`: the $S$-flat closure $\Lambda(P)$ of
  $P \in \mathrm{Spec}_S R$.
* `Papers.arxiv_2208_01986.sFlatClosure_eq`:
  $\Lambda(P) = \{Q \in \mathrm{Spec}_S R \mid \exists s \in S,\, s Q \subseteq P\}$.
* `Papers.arxiv_2208_01986.instQuasiSoberWithSFlatTopology` and
  `Papers.arxiv_2208_01986.exists_isGenericPoint_withSFlatTopology`: every $S$-flat irreducible
  closed subset has a generic point.
* `Papers.arxiv_2208_01986.smulSPrime` and `Papers.arxiv_2208_01986.sFlatClosure_smulSPrime`:
  $sP \in \mathrm{Spec}_S R$ and $\Lambda(sP) = \Lambda(P)$.
* `Papers.arxiv_2208_01986.sFlatClosure_eq_iff_of_isPrime`: uniqueness of prime generic points.
* `Papers.arxiv_2208_01986.localizationSpecOrderIsoIrreducibleCloseds` and
  `Papers.arxiv_2208_01986.maximalIdealsLocalizationEquivIrreducibleComponents`: bijections for
  $\mathrm{Spec}(S^{-1}R)$ and maximal ideals of $S^{-1}R$.
* `Papers.arxiv_2208_01986.t0Space_withSFlatTopology_iff`: $T_0$ characterization.

## Source correspondence

* `main.tex`, Section 4 (lines 204–242): closure proposition
  (lines 205–207),  (lines 212–214), scalar-multiple remark (lines 218–219),
   (lines 220–222), localization bijection proposition (lines 226–228), and $T_0$
  corollary (lines 232–238).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01986

open Set TopologicalSpace
open scoped Topology

section Irreducibility

variable {R : Type*} [CommRing R]

/-- The closure `Λ(P)` of `{P}` in `Spec_S R` with respect to the `S`-flat topology. -/
def sFlatClosure {S : Submonoid R} (P : SPrimeSpectrum R S) : Set (SPrimeSpectrum R S) :=
  WithTopology.toTopology (sFlatTopology R S) ⁻¹'
    closure ({WithTopology.toTopology (sFlatTopology R S) P} : Set (WithSFlatTopology R S))

@[simp]
theorem toSFlatSet_sFlatClosure {S : Submonoid R} (P : SPrimeSpectrum R S) :
    toSFlatSet (sFlatClosure P) =
      closure ({WithTopology.toTopology (sFlatTopology R S) P} : Set (WithSFlatTopology R S)) := by
  ext x
  rw [mem_toSFlatSet, sFlatClosure, Set.mem_preimage, WithTopology.toTopology_ofTopology]

theorem mem_sFlatClosure_iff_mem_closure {S : Submonoid R} {P Q : SPrimeSpectrum R S} :
    Q ∈ sFlatClosure P ↔
      WithTopology.toTopology (sFlatTopology R S) Q ∈
        closure ({WithTopology.toTopology (sFlatTopology R S) P} :
          Set (WithSFlatTopology R S)) := by
  rfl

theorem mem_sFlatClosure_self {S : Submonoid R} (P : SPrimeSpectrum R S) :
    P ∈ sFlatClosure P :=
  subset_closure rfl

theorem isClosed_sFlatClosure {S : Submonoid R} (P : SPrimeSpectrum R S) :
    IsClosed[sFlatTopology R S] (sFlatClosure P) := by
  rw [← isClosed_toSFlatSet_iff, toSFlatSet_sFlatClosure]
  exact isClosed_closure

theorem isClosed_toSFlatSet_sFlatClosure {S : Submonoid R} (P : SPrimeSpectrum R S) :
    IsClosed (toSFlatSet (sFlatClosure P)) :=
  (isClosed_toSFlatSet_iff).mpr (isClosed_sFlatClosure P)

theorem isIrreducible_toSFlatSet_sFlatClosure {S : Submonoid R} (P : SPrimeSpectrum R S) :
    IsIrreducible (toSFlatSet (sFlatClosure P)) := by
  rw [toSFlatSet_sFlatClosure]
  exact isIrreducible_singleton.closure

/-- Algebraic characterization of the `S`-flat point closure `Λ(P)`:
`Λ(P) = {Q ∈ Spec_S R | ∃ s ∈ S, s • Q ⊆ P}`. -/
theorem sFlatClosure_eq {S : Submonoid R} (P : SPrimeSpectrum R S) :
    sFlatClosure P =
      {Q : SPrimeSpectrum R S | ∃ s ∈ S, ∀ x ∈ Q.asIdeal, s * x ∈ P.asIdeal} := by
  ext Q
  change WithTopology.toTopology (sFlatTopology R S) Q ∈
      closure ({WithTopology.toTopology (sFlatTopology R S) P} : Set (WithSFlatTopology R S)) ↔
    ∃ s ∈ S, ∀ x ∈ Q.asIdeal, s * x ∈ P.asIdeal
  rw [mem_closure_iff]
  constructor
  · intro hQ
    have hsub : (Q.asIdeal : Set R) ⊆ (P.toPrimeSpectrum).asIdeal := by
      intro f hfQ
      have hQf : WithTopology.toTopology (sFlatTopology R S) Q ∈
          toSFlatSet (sZeroLocus S ({f} : Set R)) :=
        mem_toSFlatSet.mpr (mem_sZeroLocus_singleton.mpr ⟨1, S.one_mem, by simpa using hfQ⟩)
      have hne := hQ (toSFlatSet (sZeroLocus S ({f} : Set R)))
        (isOpen_toSFlatSet_sZeroLocus_singleton S f) hQf
      obtain ⟨y, hyU, hyP⟩ := hne
      have hy_eq : y = WithTopology.toTopology (sFlatTopology R S) P :=
        Set.mem_singleton_iff.mp hyP
      have hPf : P ∈ sZeroLocus S ({f} : Set R) := mem_toSFlatSet.mp (hy_eq ▸ hyU)
      exact (mem_sZeroLocus_iff_subset_toPrimeSpectrum.mp hPf) (Set.mem_singleton f)
    exact mem_sZeroLocus.mp (mem_sZeroLocus_iff_subset_toPrimeSpectrum.mpr hsub)
  · rintro ⟨s, hs, hsQ⟩ U hUo hQU
    obtain ⟨V, ⟨I, _, rfl⟩, hQV, hVU⟩ :=
      (isTopologicalBasis_withSFlatTopology S).isOpen_iff.mp hUo
        (WithTopology.toTopology (sFlatTopology R S) Q) hQU
    obtain ⟨t, ht, htI⟩ := mem_sZeroLocus.mp (mem_toSFlatSet.mp hQV)
    have hPV : WithTopology.toTopology (sFlatTopology R S) P ∈
        toSFlatSet (sZeroLocus S (I : Set R)) := by
      refine mem_toSFlatSet.mpr (mem_sZeroLocus.mpr ⟨s * t, S.mul_mem hs ht, fun y hyI ↦ ?_⟩)
      simpa [mul_assoc] using hsQ (t * y) (htI y hyI)
    exact ⟨WithTopology.toTopology (sFlatTopology R S) P, hVU hPV, rfl⟩

theorem mem_sFlatClosure_iff {S : Submonoid R} {P Q : SPrimeSpectrum R S} :
    Q ∈ sFlatClosure P ↔ ∃ s ∈ S, ∀ x ∈ Q.asIdeal, s * x ∈ P.asIdeal := by
  rw [sFlatClosure_eq]
  rfl

theorem mem_sFlatClosure_iff_toPrimeSpectrum_le {S : Submonoid R} {P Q : SPrimeSpectrum R S} :
    Q ∈ sFlatClosure P ↔ Q.toPrimeSpectrum ≤ P.toPrimeSpectrum := by
  rw [mem_sFlatClosure_iff]
  constructor
  · rintro ⟨s, hs, hsQ⟩ x hx
    obtain ⟨t, ht, htx⟩ := SPrimeSpectrum.mem_toPrimeSpectrum_asIdeal.mp hx
    exact SPrimeSpectrum.mem_toPrimeSpectrum_asIdeal.mpr
      ⟨s * t, S.mul_mem hs ht, by simpa [mul_assoc] using hsQ (t * x) htx⟩
  · intro hle
    have hsub : (Q.asIdeal : Set R) ⊆ (P.toPrimeSpectrum).asIdeal :=
      Q.le_toPrimeSpectrum_asIdeal.trans hle
    exact mem_sZeroLocus.mp (mem_sZeroLocus_iff_subset_toPrimeSpectrum.mpr hsub)

private theorem isIrreducible_inter_biInter_nonempty {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsIrreducible F) {α : Type*} (Y₀ : Finset α) (U : α → Set X)
    (hUo : ∀ a ∈ Y₀, IsOpen (U a)) (hne : ∀ a ∈ Y₀, (F ∩ U a).Nonempty) :
    (F ∩ ⋂ a ∈ Y₀, U a).Nonempty := by
  classical
  induction Y₀ using Finset.induction_on with
  | empty =>
    simpa using hF.nonempty
  | insert b s _ ih =>
    have hUo_b : IsOpen (U b) := hUo b (Finset.mem_insert_self b s)
    have hUo_s : IsOpen (⋂ a ∈ s, U a) :=
      isOpen_biInter_finset fun a ha ↦ hUo a (Finset.mem_insert_of_mem ha)
    have hne_b : (F ∩ U b).Nonempty := hne b (Finset.mem_insert_self b s)
    have hne_s : (F ∩ ⋂ a ∈ s, U a).Nonempty :=
      ih (fun a ha ↦ hUo a (Finset.mem_insert_of_mem ha))
         (fun a ha ↦ hne a (Finset.mem_insert_of_mem ha))
    have hpre := hF.isPreirreducible (U b) (⋂ a ∈ s, U a) hUo_b hUo_s hne_b hne_s
    simpa [Finset.set_biInter_insert, Set.inter_assoc] using hpre

/-- Every irreducible closed subset of `Spec_S R` with respect to the `S`-flat topology has a
generic point. -/
theorem exists_isGenericPoint_withSFlatTopology {S : Submonoid R}
    {F : Set (WithSFlatTopology R S)} (hF_irr : IsIrreducible F) (hF_cl : IsClosed F) :
    ∃ x : WithSFlatTopology R S, IsGenericPoint x F := by
  classical
  let Y : Set R := {f : R | (F ∩ toSFlatSet (sZeroLocus S ({f} : Set R))).Nonempty}
  let I : Ideal R := Ideal.span Y
  have hVI_eq : sZeroLocus S (I : Set R) = ⋂ f ∈ Y, sZeroLocus S ({f} : Set R) := by
    ext P
    simp only [I, sZeroLocus_span, mem_sZeroLocus_iff_subset_toPrimeSpectrum,
      Set.mem_iInter, Set.singleton_subset_iff]
    rfl
  have hF_inter_nonempty : (F ∩ toSFlatSet (sZeroLocus S (I : Set R))).Nonempty := by
    by_contra hF_empty
    rw [Set.not_nonempty_iff_eq_empty] at hF_empty
    have hsub_compl : toSFlatSet (sZeroLocus S (I : Set R)) ⊆ Fᶜ := fun x hxI hxF ↦
      Set.eq_empty_iff_forall_notMem.mp hF_empty x ⟨hxF, hxI⟩
    obtain ⟨J₁, hJ₁fg, hJ₁sub, hIJ₁⟩ :
        ∃ J₁ : Ideal R, J₁.FG ∧ toSFlatSet (sZeroLocus S (J₁ : Set R)) ⊆ Fᶜ ∧
          sZeroLocus S (I : Set R) ⊆ sZeroLocus S (J₁ : Set R) := by
      have hFc_open : IsOpen[sFlatTopology R S]
          (WithTopology.toTopology (sFlatTopology R S) ⁻¹' Fᶜ) :=
        (WithTopology.isOpen_iff (sFlatTopology R S)).mp hF_cl.isOpen_compl
      obtain ⟨K, hKfg, hKeq⟩ := isOpen_sFlat_iff_exists_iUnion_fg.mp hFc_open
      have hcov : toSFlatSet (sZeroLocus S (I : Set R)) ⊆
          ⋃ J : K, toSFlatSet (sZeroLocus S (J.1 : Set R)) := by
        intro x hx
        have hxFc : x.ofTopology ∈ ⋃ J ∈ K, sZeroLocus S (J : Set R) := by
          rw [← hKeq]
          exact hsub_compl hx
        obtain ⟨J, hJK, hxJ⟩ := Set.mem_iUnion₂.mp hxFc
        exact Set.mem_iUnion.mpr ⟨⟨J, hJK⟩, mem_toSFlatSet.mpr hxJ⟩
      obtain ⟨K₀, hK₀⟩ := (isCompact_sFlat_sZeroLocus S I).elim_finite_subcover
        (fun J : K ↦ toSFlatSet (sZeroLocus S (J.1 : Set R)))
        (fun J ↦ isOpen_toSFlatSet_sZeroLocus_of_fg (hKfg J.1 J.2)) hcov
      let L : List (Ideal R) := K₀.toList.map Subtype.val
      have hLfg : L.prod.FG := by
        refine List.recOn (motive := fun l ↦ (∀ J ∈ l, J.FG) → l.prod.FG) L
          (fun _ ↦ ⟨{1}, by simp⟩) (fun J l ih hl ↦ ?_) fun J hJL ↦ ?_
        · rw [List.prod_cons]
          exact Submodule.FG.mul (hl J List.mem_cons_self)
            (ih fun M hM ↦ hl M (List.mem_cons_of_mem J hM))
        · obtain ⟨J', -, rfl⟩ := List.mem_map.mp hJL
          exact hKfg J'.1 J'.2
      have hLprod_zero : ∀ l : List (Ideal R),
          sZeroLocus S ((l.prod : Ideal R) : Set R) = ⋃ J ∈ l, sZeroLocus S (J : Set R) := by
        intro l
        induction l with
        | nil => simp
        | cons J l ih =>
          rw [List.prod_cons, sZeroLocus_mul, ih]
          ext P
          simp
      refine ⟨L.prod, hLfg, ?_, ?_⟩
      · intro x hx
        rw [mem_toSFlatSet, hLprod_zero L] at hx
        obtain ⟨J, hJL, hxJ⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨J', -, rfl⟩ := List.mem_map.mp hJL
        have hxFc : x.ofTopology ∈ ⋃ M ∈ K, sZeroLocus S (M : Set R) :=
          Set.mem_biUnion J'.2 hxJ
        rw [← hKeq] at hxFc
        exact hxFc
      · intro P hPI
        have hPK₀ := hK₀ (mem_toSFlatSet.mpr (by simpa using hPI :
          (WithTopology.toTopology (sFlatTopology R S) P).ofTopology ∈ sZeroLocus S (I : Set R)))
        obtain ⟨J, hJK₀, hPJ⟩ := Set.mem_iUnion₂.mp hPK₀
        rw [hLprod_zero L]
        exact Set.mem_iUnion₂.mpr
          ⟨J.1, List.mem_map.mpr ⟨J, Finset.mem_toList.mpr hJK₀, rfl⟩,
            by simpa using mem_toSFlatSet.mp hPJ⟩
    have hDJ₁_sub : sBasicOpenIdeal S J₁ ⊆ ⋃ f : Y, sBasicOpen S f.1 := by
      intro P hPJ₁
      have hPI : P ∉ sZeroLocus S (I : Set R) := fun hPI ↦
        (sBasicOpenIdeal_eq_compl S J₁ ▸ hPJ₁) (hIJ₁ hPI)
      rw [hVI_eq, Set.mem_iInter₂] at hPI
      push Not at hPI
      obtain ⟨f, hfY, hPf⟩ := hPI
      exact Set.mem_iUnion.mpr ⟨⟨f, hfY⟩, (sBasicOpen_eq_compl S f).symm ▸ hPf⟩
    have hDJ₁_comp : IsCompact (sBasicOpenIdeal S J₁) :=
      isCompact_sBasicOpenIdeal_iff.mpr (.of_fg hJ₁fg)
    obtain ⟨Y₀, hY₀⟩ := hDJ₁_comp.elim_finite_subcover
      (fun f : Y ↦ sBasicOpen S f.1) (fun f ↦ isOpen_sBasicOpen S f.1) hDJ₁_sub
    have hF_sub_DJ₁ : F ⊆ toSFlatSet (sBasicOpenIdeal S J₁) := by
      intro x hxF
      rw [sBasicOpenIdeal_eq_compl, toSFlatSet_compl, Set.mem_compl_iff]
      exact fun hxJ₁ ↦ hJ₁sub hxJ₁ hxF
    have hF_inter_Y₀_empty :
        F ∩ ⋂ f ∈ Y₀, toSFlatSet (sZeroLocus S ({f.1} : Set R)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxF, hxInt⟩
      have hxY₀ := hY₀ (mem_toSFlatSet.mp (hF_sub_DJ₁ hxF))
      obtain ⟨f, hfY₀, hxf⟩ := Set.mem_iUnion₂.mp hxY₀
      have hxf' : x.ofTopology ∈ sZeroLocus S ({f.1} : Set R) :=
        mem_toSFlatSet.mp ((Set.mem_iInter₂.mp hxInt) f hfY₀)
      exact ((sBasicOpen_eq_compl S f.1) ▸ hxf) hxf'
    have hF_inter_Y₀_ne :
        (F ∩ ⋂ f ∈ Y₀, toSFlatSet (sZeroLocus S ({f.1} : Set R))).Nonempty :=
      isIrreducible_inter_biInter_nonempty hF_irr Y₀
        (fun f ↦ toSFlatSet (sZeroLocus S ({f.1} : Set R)))
        (fun f _ ↦ isOpen_toSFlatSet_sZeroLocus_singleton S f.1)
        (fun f _ ↦ f.2)
    exact hF_inter_Y₀_ne.ne_empty hF_inter_Y₀_empty
  obtain ⟨x₀, hx₀F, hx₀I⟩ := hF_inter_nonempty
  refine ⟨x₀, ?_⟩
  rw [isGenericPoint_def]
  refine Subset.antisymm (hF_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx₀F)) ?_
  intro y hyF
  have hy_mem : y.ofTopology ∈ sFlatClosure x₀.ofTopology := by
    have hsub : (y.ofTopology.asIdeal : Set R) ⊆ (x₀.ofTopology.toPrimeSpectrum).asIdeal := by
      intro f hfy
      have hyVf : y ∈ toSFlatSet (sZeroLocus S ({f} : Set R)) :=
        mem_toSFlatSet.mpr (mem_sZeroLocus_singleton.mpr ⟨1, S.one_mem, by simpa using hfy⟩)
      have hfY : f ∈ Y := ⟨y, hyF, hyVf⟩
      have hx₀Vf : x₀.ofTopology ∈ sZeroLocus S ({f} : Set R) := by
        have hx₀VI : x₀.ofTopology ∈ sZeroLocus S (I : Set R) := mem_toSFlatSet.mp hx₀I
        rw [hVI_eq] at hx₀VI
        exact (Set.mem_iInter₂.mp hx₀VI) f hfY
      exact (mem_sZeroLocus_iff_subset_toPrimeSpectrum.mp hx₀Vf) (Set.mem_singleton f)
    exact mem_sFlatClosure_iff.mpr
      (mem_sZeroLocus.mp (mem_sZeroLocus_iff_subset_toPrimeSpectrum.mpr hsub))
  have hx₀_eq : WithTopology.toTopology (sFlatTopology R S) x₀.ofTopology = x₀ :=
    WithTopology.toTopology_ofTopology (sFlatTopology R S) x₀
  rw [← hx₀_eq, ← toSFlatSet_sFlatClosure]
  exact mem_toSFlatSet.mpr hy_mem

/-- `Spec_S R` equipped with the `S`-flat topology is quasi-sober: every irreducible closed subset
admits a generic point. -/
instance instQuasiSoberWithSFlatTopology (S : Submonoid R) :
    QuasiSober (WithSFlatTopology R S) where
  sober hF_irr hF_cl := exists_isGenericPoint_withSFlatTopology hF_irr hF_cl

/-- For any `P ∈ Spec_S R` and `s ∈ S`, the scalar multiple ideal `sP = (s) * P` is again an
`S`-prime ideal of `R`. -/
def smulSPrime {S : Submonoid R} (P : SPrimeSpectrum R S) {s : R} (hs : s ∈ S) :
    SPrimeSpectrum R S where
  asIdeal := Ideal.span {s} * P.asIdeal
  isSPrime := by
    rw [isSPrime_def]
    have hle : Ideal.span {s} * P.asIdeal ≤ P.asIdeal :=
      Submodule.mul_le.mpr fun _ _ _ hy ↦ P.asIdeal.mul_mem_left _ hy
    refine ⟨Set.disjoint_of_subset_left hle P.isSPrime.disjoint, ?_⟩
    obtain ⟨t, ht, hmul⟩ := P.isSPrime.exists_mem
    refine ⟨s * t, S.mul_mem hs ht, fun a b hab ↦ ?_⟩
    rcases hmul (hle hab) with hta | htb
    · left
      have hmem : s * (t * a) ∈ Ideal.span {s} * P.asIdeal :=
        Ideal.mul_mem_mul (Ideal.subset_span rfl) hta
      simpa [mul_assoc] using hmem
    · right
      have hmem : s * (t * b) ∈ Ideal.span {s} * P.asIdeal :=
        Ideal.mul_mem_mul (Ideal.subset_span rfl) htb
      simpa [mul_assoc] using hmem

@[simp]
theorem smulSPrime_asIdeal {S : Submonoid R} (P : SPrimeSpectrum R S) {s : R} (hs : s ∈ S) :
    (smulSPrime P hs).asIdeal = Ideal.span {s} * P.asIdeal := by
  rfl

/-- Multiplying an `S`-prime ideal `P` by `s ∈ S` preserves its `S`-flat closure:
`Λ(sP) = Λ(P)`. -/
theorem sFlatClosure_smulSPrime {S : Submonoid R} (P : SPrimeSpectrum R S) {s : R} (hs : s ∈ S) :
    sFlatClosure (smulSPrime P hs) = sFlatClosure P := by
  have hle : Ideal.span {s} * P.asIdeal ≤ P.asIdeal :=
    Submodule.mul_le.mpr fun _ _ _ hy ↦ P.asIdeal.mul_mem_left _ hy
  have h1 : smulSPrime P hs ∈ sFlatClosure P :=
    mem_sFlatClosure_iff.mpr ⟨1, S.one_mem, fun x hx ↦ by simpa using hle hx⟩
  have h2 : P ∈ sFlatClosure (smulSPrime P hs) :=
    mem_sFlatClosure_iff.mpr ⟨s, hs, fun x hx ↦ Ideal.mul_mem_mul (Ideal.subset_span rfl) hx⟩
  apply toSFlatSet_injective S
  rw [toSFlatSet_sFlatClosure, toSFlatSet_sFlatClosure]
  exact Subset.antisymm
    (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr
      (by rwa [← mem_sFlatClosure_iff_mem_closure])))
    (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr
      (by rwa [← mem_sFlatClosure_iff_mem_closure])))

/-- For any `P ∈ Spec_S R`, `Λ(P)` equals `Λ((P : s_P))` where `(P : s_P)` is the canonical prime
colon ideal of `P`. -/
theorem sFlatClosure_ofPrimeDisjoint_toPrimeSpectrum {S : Submonoid R}
    (P : SPrimeSpectrum R S) :
    sFlatClosure (SPrimeSpectrum.ofPrimeDisjoint (P.toPrimeSpectrum).asIdeal
      (P.toPrimeSpectrum).isPrime P.disjoint_toPrimeSpectrum_asIdeal) = sFlatClosure P := by
  let P₀ : SPrimeSpectrum R S := SPrimeSpectrum.ofPrimeDisjoint (P.toPrimeSpectrum).asIdeal
    (P.toPrimeSpectrum).isPrime P.disjoint_toPrimeSpectrum_asIdeal
  have h1 : P₀ ∈ sFlatClosure P := by
    rw [mem_sFlatClosure_iff]
    simpa [P₀] using P.exists_mem_mul_toPrimeSpectrum_subset
  have h2 : P ∈ sFlatClosure P₀ := by
    rw [mem_sFlatClosure_iff]
    refine ⟨1, S.one_mem, fun x hx ↦ ?_⟩
    simpa [P₀] using P.le_toPrimeSpectrum_asIdeal hx
  apply toSFlatSet_injective S
  rw [toSFlatSet_sFlatClosure, toSFlatSet_sFlatClosure]
  exact Subset.antisymm
    (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr
      (by rwa [← mem_sFlatClosure_iff_mem_closure])))
    (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr
      (by rwa [← mem_sFlatClosure_iff_mem_closure])))

/-- Inclusion characterization of `Λ` on prime ideals in `Spec_S R`: `Λ(p) ⊆ Λ(q) ↔ p ≤ q`. -/
theorem sFlatClosure_subset_iff_of_isPrime {S : Submonoid R} {p q : SPrimeSpectrum R S}
    (hq : q.asIdeal.IsPrime) :
    sFlatClosure p ⊆ sFlatClosure q ↔ p ≤ q := by
  constructor
  · intro hsub
    obtain ⟨s, hs, hsq⟩ := mem_sFlatClosure_iff.mp (hsub (mem_sFlatClosure_self p))
    intro x hxp
    exact (hq.mem_or_mem (hsq x hxp)).resolve_left (q.isSPrime.notMem_of_mem hs)
  · intro hle
    have hpq : p ∈ sFlatClosure q :=
      mem_sFlatClosure_iff.mpr ⟨1, S.one_mem, fun x hx ↦ by simpa using hle hx⟩
    intro r hr
    rw [mem_sFlatClosure_iff_mem_closure] at hr ⊢
    exact (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hpq)) hr

/-- Uniqueness of prime generic points in `Spec_S R`: if `p, q ∈ Spec_S R` are prime ideals, then
`Λ(p) = Λ(q)` if and only if `p = q`. -/
theorem sFlatClosure_eq_iff_of_isPrime {S : Submonoid R} {p q : SPrimeSpectrum R S}
    (hp : p.asIdeal.IsPrime) (hq : q.asIdeal.IsPrime) :
    sFlatClosure p = sFlatClosure q ↔ p = q := by
  rw [Set.Subset.antisymm_iff, sFlatClosure_subset_iff_of_isPrime hq,
    sFlatClosure_subset_iff_of_isPrime hp, le_antisymm_iff]

/-- Embedding of `Spec(S⁻¹R)` into `Spec_S R` via pullback along `R → S⁻¹R`. -/
def ofLocalizationPrime (S : Submonoid R) (P : PrimeSpectrum (Localization S)) :
    SPrimeSpectrum R S :=
  let p := IsLocalization.primeSpectrumOrderIso S (Localization S) P
  SPrimeSpectrum.ofPrimeDisjoint p.1.asIdeal p.1.isPrime p.2.symm

@[simp]
theorem ofLocalizationPrime_asIdeal (S : Submonoid R) (P : PrimeSpectrum (Localization S)) :
    (ofLocalizationPrime S P).asIdeal = P.asIdeal.comap (algebraMap R (Localization S)) := by
  simp [ofLocalizationPrime, SPrimeSpectrum.ofPrimeDisjoint_asIdeal,
    IsLocalization.primeSpectrumOrderIso]

theorem isPrime_ofLocalizationPrime (S : Submonoid R) (P : PrimeSpectrum (Localization S)) :
    (ofLocalizationPrime S P).asIdeal.IsPrime := by
  rw [ofLocalizationPrime_asIdeal]
  exact P.isPrime.comap (algebraMap R (Localization S))

/-- Map `P ↦ Λ(P ∩ R)` from `Spec(S⁻¹R)` into `IrreducibleCloseds (WithSFlatTopology R S)`. -/
def localizationSpecToIrreducibleCloseds (S : Submonoid R) (P : PrimeSpectrum (Localization S)) :
    TopologicalSpace.IrreducibleCloseds (WithSFlatTopology R S) where
  carrier := toSFlatSet (sFlatClosure (ofLocalizationPrime S P))
  isIrreducible' := isIrreducible_toSFlatSet_sFlatClosure _
  isClosed' := isClosed_toSFlatSet_sFlatClosure _

@[simp]
theorem coe_localizationSpecToIrreducibleCloseds (S : Submonoid R)
    (P : PrimeSpectrum (Localization S)) :
    (localizationSpecToIrreducibleCloseds S P : Set (WithSFlatTopology R S)) =
      toSFlatSet (sFlatClosure (ofLocalizationPrime S P)) := by
  rfl

theorem localizationSpecToIrreducibleCloseds_le_iff (S : Submonoid R)
    {P Q : PrimeSpectrum (Localization S)} :
    localizationSpecToIrreducibleCloseds S P ≤ localizationSpecToIrreducibleCloseds S Q ↔
      P ≤ Q := by
  change toSFlatSet (sFlatClosure (ofLocalizationPrime S P)) ⊆
      toSFlatSet (sFlatClosure (ofLocalizationPrime S Q)) ↔ P ≤ Q
  rw [toSFlatSet_subset_iff,
    sFlatClosure_subset_iff_of_isPrime (isPrime_ofLocalizationPrime S Q),
    ← SPrimeSpectrum.asIdeal_le_asIdeal, ofLocalizationPrime_asIdeal, ofLocalizationPrime_asIdeal]
  exact (IsLocalization.primeSpectrumOrderIso S (Localization S)).map_rel_iff

theorem localizationSpecToIrreducibleCloseds_bijective (S : Submonoid R) :
    Function.Bijective (localizationSpecToIrreducibleCloseds (R := R) S) := by
  refine ⟨fun P Q h ↦ ?_, fun F ↦ ?_⟩
  · exact le_antisymm
      ((localizationSpecToIrreducibleCloseds_le_iff S).mp h.le)
      ((localizationSpecToIrreducibleCloseds_le_iff S).mp h.ge)
  · obtain ⟨x, hx⟩ := exists_isGenericPoint_withSFlatTopology F.isIrreducible F.isClosed
    let P₀ : SPrimeSpectrum R S := x.ofTopology
    have hx_eq : WithTopology.toTopology (sFlatTopology R S) P₀ = x :=
      WithTopology.toTopology_ofTopology (sFlatTopology R S) x
    have hF_eq : (F : Set (WithSFlatTopology R S)) = toSFlatSet (sFlatClosure P₀) := by
      rw [toSFlatSet_sFlatClosure, hx_eq, hx.def]
    let q : {p : PrimeSpectrum R // Disjoint (S : Set R) p.asIdeal} :=
      ⟨P₀.toPrimeSpectrum, P₀.disjoint_toPrimeSpectrum_asIdeal.symm⟩
    let P : PrimeSpectrum (Localization S) :=
      (IsLocalization.primeSpectrumOrderIso S (Localization S)).symm q
    have hP_as : ofLocalizationPrime S P =
        SPrimeSpectrum.ofPrimeDisjoint (P₀.toPrimeSpectrum).asIdeal
          (P₀.toPrimeSpectrum).isPrime P₀.disjoint_toPrimeSpectrum_asIdeal := by
      ext1
      rw [ofLocalizationPrime_asIdeal, SPrimeSpectrum.ofPrimeDisjoint_asIdeal]
      have hsymm : IsLocalization.primeSpectrumOrderIso S (Localization S) P = q :=
        (IsLocalization.primeSpectrumOrderIso S (Localization S)).apply_symm_apply q
      exact congrArg (fun z ↦ z.1.asIdeal) hsymm
    refine ⟨P, TopologicalSpace.IrreducibleCloseds.ext ?_⟩
    rw [coe_localizationSpecToIrreducibleCloseds, hP_as,
      sFlatClosure_ofPrimeDisjoint_toPrimeSpectrum, hF_eq]

/-- Order isomorphism (and hence bijection) `P ↦ Λ(P ∩ R)` between `Spec(S⁻¹R)` and the
`S`-flat irreducible closed subsets of `Spec_S R`. -/
noncomputable def localizationSpecOrderIsoIrreducibleCloseds (S : Submonoid R) :
    PrimeSpectrum (Localization S) ≃o
      TopologicalSpace.IrreducibleCloseds (WithSFlatTopology R S) where
  toEquiv := Equiv.ofBijective (localizationSpecToIrreducibleCloseds S)
    (localizationSpecToIrreducibleCloseds_bijective S)
  map_rel_iff' := localizationSpecToIrreducibleCloseds_le_iff S

@[simp]
theorem localizationSpecOrderIsoIrreducibleCloseds_apply (S : Submonoid R)
    (P : PrimeSpectrum (Localization S)) :
    localizationSpecOrderIsoIrreducibleCloseds S P =
      localizationSpecToIrreducibleCloseds S P :=
  Equiv.ofBijective_apply (localizationSpecToIrreducibleCloseds S)
    (localizationSpecToIrreducibleCloseds_bijective S) P

private theorem orderIso_isMax_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {x : α} : IsMax (e x) ↔ IsMax x := by
  constructor
  · intro h y hxy
    exact e.map_rel_iff.mp (h (e.map_rel_iff.mpr hxy))
  · intro h b hxb
    have hle : x ≤ e.symm b := e.le_symm_apply.mpr hxb
    exact e.symm_apply_le.mp (h hle)

private theorem isMax_primeSpectrum_iff_isMaximal {A : Type*} [CommRing A]
    (P : PrimeSpectrum A) : IsMax P ↔ P.asIdeal.IsMaximal := by
  constructor
  · intro hmax
    obtain ⟨M, hMmax, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    have hMP : (⟨M, hMmax.isPrime⟩ : PrimeSpectrum A) ≤ P := hmax hPM
    have heq : P.asIdeal = M := le_antisymm hPM hMP
    exact heq ▸ hMmax
  · intro hmax Q hPQ
    exact (hmax.eq_of_le Q.isPrime.ne_top hPQ).ge

private theorem mem_irreducibleComponents_iff_isMax_irreducibleCloseds
    {X : Type*} [TopologicalSpace X] (F : TopologicalSpace.IrreducibleCloseds X) :
    (F : Set X) ∈ irreducibleComponents X ↔ IsMax F := by
  rw [irreducibleComponents_eq_maximals_closed]
  constructor
  · rintro ⟨_, hmax⟩ G hFG
    exact hmax ⟨G.isClosed, G.isIrreducible⟩ hFG
  · intro hmax
    refine ⟨⟨F.isClosed, F.isIrreducible⟩, fun s ⟨hs_cl, hs_irr⟩ hFs ↦ ?_⟩
    exact hmax (b := ⟨s, hs_irr, hs_cl⟩) hFs

/-- Under the correspondence `M ↦ Λ(M ∩ R)`, the maximal ideals of `S⁻¹R` are in bijection with
the `S`-flat irreducible components of `Spec_S R`. -/
noncomputable def maximalIdealsLocalizationEquivIrreducibleComponents (S : Submonoid R) :
    {M : Ideal (Localization S) // M.IsMaximal} ≃
      irreducibleComponents (WithSFlatTopology R S) := by
  let e₁ : {M : Ideal (Localization S) // M.IsMaximal} ≃
      {P : PrimeSpectrum (Localization S) // IsMax P} :=
    { toFun := fun M ↦ ⟨⟨M.1, M.2.isPrime⟩,
        (isMax_primeSpectrum_iff_isMaximal ⟨M.1, M.2.isPrime⟩).mpr M.2⟩
      invFun := fun P ↦ ⟨P.1.asIdeal, (isMax_primeSpectrum_iff_isMaximal P.1).mp P.2⟩
      left_inv := fun M ↦ by ext1; rfl
      right_inv := fun P ↦ by ext1; ext1; rfl }
  let e₂ : {P : PrimeSpectrum (Localization S) // IsMax P} ≃
      {F : TopologicalSpace.IrreducibleCloseds (WithSFlatTopology R S) // IsMax F} :=
    { toFun := fun P ↦ ⟨localizationSpecOrderIsoIrreducibleCloseds S P.1,
        (orderIso_isMax_iff (localizationSpecOrderIsoIrreducibleCloseds S)).mpr P.2⟩
      invFun := fun F ↦ ⟨(localizationSpecOrderIsoIrreducibleCloseds S).symm F.1,
        (orderIso_isMax_iff (localizationSpecOrderIsoIrreducibleCloseds S).symm).mpr F.2⟩
      left_inv := fun P ↦ Subtype.ext
        ((localizationSpecOrderIsoIrreducibleCloseds S).symm_apply_apply P.1)
      right_inv := fun F ↦ Subtype.ext
        ((localizationSpecOrderIsoIrreducibleCloseds S).apply_symm_apply F.1) }
  let e₃ : {F : TopologicalSpace.IrreducibleCloseds (WithSFlatTopology R S) // IsMax F} ≃
      irreducibleComponents (WithSFlatTopology R S) :=
    { toFun := fun F ↦ ⟨(F.1 : Set (WithSFlatTopology R S)),
        (mem_irreducibleComponents_iff_isMax_irreducibleCloseds F.1).mpr F.2⟩
      invFun := fun C ↦
        have hC_cl : IsClosed C.1 := isClosed_of_mem_irreducibleComponents C.1 C.2
        have hC_irr : IsIrreducible C.1 := C.2.1
        ⟨⟨C.1, hC_irr, hC_cl⟩,
          (mem_irreducibleComponents_iff_isMax_irreducibleCloseds ⟨C.1, hC_irr, hC_cl⟩).mp C.2⟩
      left_inv := fun F ↦ by ext1; ext1; rfl
      right_inv := fun C ↦ by ext1; rfl }
  exact (e₁.trans e₂).trans e₃

@[simp]
theorem maximalIdealsLocalizationEquivIrreducibleComponents_coe (S : Submonoid R)
    (M : {M : Ideal (Localization S) // M.IsMaximal}) :
    ((maximalIdealsLocalizationEquivIrreducibleComponents S M :
        irreducibleComponents (WithSFlatTopology R S)) : Set (WithSFlatTopology R S)) =
      toSFlatSet (sFlatClosure (ofLocalizationPrime S ⟨M.1, M.2.isPrime⟩)) := by
  simp [maximalIdealsLocalizationEquivIrreducibleComponents]

/-- `Spec_S R` equipped with the `S`-flat topology is a `T_0` space if and only if every `S`-prime
ideal of `R` is a prime ideal. -/
theorem t0Space_withSFlatTopology_iff (S : Submonoid R) :
    T0Space (WithSFlatTopology R S) ↔ ∀ P : Ideal R, IsSPrime S P → P.IsPrime := by
  rw [t0Space_iff_inseparable]
  constructor
  · intro ht0 I hI
    let P : SPrimeSpectrum R S := ⟨I, hI⟩
    let Q : SPrimeSpectrum R S := SPrimeSpectrum.ofPrimeDisjoint (P.toPrimeSpectrum).asIdeal
      (P.toPrimeSpectrum).isPrime P.disjoint_toPrimeSpectrum_asIdeal
    have hcl : closure ({WithTopology.toTopology (sFlatTopology R S) Q} :
          Set (WithSFlatTopology R S)) =
        closure ({WithTopology.toTopology (sFlatTopology R S) P} :
          Set (WithSFlatTopology R S)) := by
      rw [← toSFlatSet_sFlatClosure, ← toSFlatSet_sFlatClosure,
        sFlatClosure_ofPrimeDisjoint_toPrimeSpectrum]
    have hinsep : Inseparable (WithTopology.toTopology (sFlatTopology R S) Q)
        (WithTopology.toTopology (sFlatTopology R S) P) :=
      inseparable_iff_closure_eq.mpr hcl
    have hQP : Q = P :=
      WithTopology.toTopology_injective (sFlatTopology R S) (ht0 _ _ hinsep)
    have hIeq : I = (P.toPrimeSpectrum).asIdeal :=
      (congrArg SPrimeSpectrum.asIdeal hQP).symm.trans
        (SPrimeSpectrum.ofPrimeDisjoint_asIdeal _ _ _)
    exact hIeq ▸ (P.toPrimeSpectrum).isPrime
  · intro hall x y hxy
    have hcl : sFlatClosure x.ofTopology = sFlatClosure y.ofTopology := by
      apply toSFlatSet_injective S
      rw [toSFlatSet_sFlatClosure, toSFlatSet_sFlatClosure]
      have hx : WithTopology.toTopology (sFlatTopology R S) x.ofTopology = x :=
        WithTopology.toTopology_ofTopology (sFlatTopology R S) x
      have hy : WithTopology.toTopology (sFlatTopology R S) y.ofTopology = y :=
        WithTopology.toTopology_ofTopology (sFlatTopology R S) y
      rw [hx, hy]
      exact inseparable_iff_closure_eq.mp hxy
    have hxy_of : x.ofTopology = y.ofTopology :=
      (sFlatClosure_eq_iff_of_isPrime (hall _ x.ofTopology.isSPrime)
        (hall _ y.ofTopology.isSPrime)).mp hcl
    exact WithTopology.ofTopology_injective (sFlatTopology R S) hxy_of

end Irreducibility

end Papers.arxiv_2208_01986
