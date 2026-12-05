module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Veliz-Cuba, Vanessa Newsome-Slade,
   Elena S. Dimitrova, "A unified approach to reverse engineering and data selection for unique
   network identification", arXiv:2212.05348 (v1), https://arxiv.org/abs/2212.05348, DOI:
   https://doi.org/10.1137/22m1540570. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.SupClosed
public import Papers.arxiv_2212_05348.MinSets

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Stanley–Reisner Data Ideals, Pseudomonomials, and Unified Min-Set Decomposition

Formalization of the prime squarefree monomial ideal equivalence, the unsigned Stanley–Reisner ideal
of non-disposable sets, Veliz-Cuba's signed pseudomonomial ideal, the doubled-variable extended
squarefree monomial ideal $I^{\mathrm{ext}}$, substitution intersection identities, unified min-set
encoding, and benchmark ideal decompositions from Sections 2.2, 3.1, and 3.2 of `arXiv:2212.05348v1`
(`main.tex`).

## Main declarations

- **Prime squarefree monomial ideal equivalences**: `isPrime_squarefreeMonomialIdeal_tfae`,
  `isPrime_iff_exists_univariate_dvd_of_span_monomial`,
  `isPrime_squarefreeMonomialIdeal_ne_top_tfae`,
  `not_prime_top_despite_vacuous_univariate_divisors`.
- **Unsigned data ideal and Stanley–Reisner primary decomposition**: `unsignedDisposableComplex`,
  `unsignedMonomial`, `unsignedDataIdeal`, `stanleyReisnerIdeal_unsignedDisposableComplex`,
  `isMinimalPrimaryDecomposition_stanleyReisnerIdeal`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal`, `example31Ideal`,
  `isMinimalPrimaryDecomposition_example31Ideal`.
- **Extended ideal, signed pseudomonomial ideal, and unified min-set encoding**: `extendedDiffSet`,
  `extendedDataIdeal`, `signedPseudomonomial`, `signedDataIdeal`, `signedCoordIdeal`,
  `dropSignsAlgHom`, `signedEvalAlgHom`, `extMinSets`,
  `isMinimalPrimaryDecomposition_extendedDataIdeal`, `unsignedDataIdeal_eq_inf_map_dropSignsAlgHom`,
  `signedDataIdeal_eq_inf_map_signedEvalAlgHom`, `signedMinSets_eq_sep_extMinSets`,
  `unsignedMinSets_eq_minimal_dropSigns_extMinSets`,
  `isMinimalPrimaryDecomposition_signedDataIdeal`,
  `ncard_minSets_le_card_of_isMinimalPrimaryDecomposition_extendedDataIdeal`.
- **Non-Boolean Table 1 ideal benchmarks**: `table1Data`, `unsignedDataIdeal_table1Data`,
  `extMinSets_table1Data`, `signedMinSets_table1Data`, `signedDataIdeal_table1Data`.

## Source correspondence

- Unsigned ideal of non-disposable sets and Table 1 unsigned min-set (,
  , `main.tex:243–266`): `unsignedMonomial`, `unsignedDataIdeal`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal`, `table1Data`, `unsignedDataIdeal_table1Data`,
  `unsignedMinSets_table1Data`.
- Signed pseudomonomial ideal and Table 1 signed min-sets (,
  `main.tex:270–293`): `signedPseudomonomial`, `signedDataIdeal`, `signedCoordIdeal`,
  `isMinimalPrimaryDecomposition_signedDataIdeal`, `signedMinSets_table1Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_table1Data`, `signedDataIdeal_table1Data`.
- Prime squarefree monomial ideal equivalence (, `main.tex:297–307`):
  `isPrime_squarefreeMonomialIdeal_tfae`, `isPrime_squarefreeMonomialIdeal_ne_top_tfae`,
  `isPrime_iff_exists_univariate_dvd_of_span_monomial`,
  `isPrime_iff_exists_card_one_dvd_of_span_squarefreeMonomial`,
  `not_prime_top_despite_vacuous_univariate_divisors`.
- Disposable simplicial complex and Stanley–Reisner primary decomposition (`main.tex:318–335`):
  `IsUnsignedDisposable.inter`, `unsignedDisposableComplex`, `infClosed_unsignedDisposableComplex`,
  `stanleyReisnerIdeal_unsignedDisposableComplex`, `stanleyReisnerComplex_unsignedDataIdeal`,
  `isMinimalPrimaryDecomposition_stanleyReisnerIdeal`, `example31Ideal`,
  `faces_stanleyReisnerComplex_example31Ideal`, `facets_stanleyReisnerComplex_example31Ideal`,
  `isMinimalPrimaryDecomposition_example31Ideal`.
- Extended ideal $I^{\mathrm{ext}}$, primary intersection lemma, unified min-set theorem, and
  component bound (, `main.tex:340–366, 429`): `extendedDiffSet`,
  `extendedMonomial`, `extendedDataIdeal`, `dropSignsAlgHom`, `signedEvalAlgHom`, `extMinSets`,
  `isMinimalPrimaryDecomposition_extendedDataIdeal`, `unsignedDataIdeal_eq_inf_map_dropSignsAlgHom`,
  `signedDataIdeal_eq_inf_map_signedEvalAlgHom`, `signedMinSets_eq_sep_extMinSets`,
  `unsignedMinSets_eq_minimal_dropSigns_extMinSets`, `ncard_unsignedMinSets_le_ncard_extMinSets`,
  `ncard_signedMinSets_le_ncard_extMinSets`,
  `ncard_minSets_le_card_of_isMinimalPrimaryDecomposition_extendedDataIdeal`.

## Formalization Notes

In  (`main.tex:297–307`, `arXiv:2212.05348v1`), conditions (a)–(d) are equivalent for
all squarefree monomial ideals (`isPrime_squarefreeMonomialIdeal_tfae`), while equivalence with (e)
requires $I \neq \top$: at $I = \top = \langle 1 \rangle$ with $M = \{1\}$, (e) holds vacuously yet
$\top$ is not prime (`not_prime_top_despite_vacuous_univariate_divisors`). Formalized with explicit
$I \neq \top$ in `isPrime_squarefreeMonomialIdeal_ne_top_tfae`.
-/

@[expose] public section

namespace Papers.arxiv_2212_05348
open MvPolynomial

section PrimeSquarefreeTFAE
private lemma stanleyReisnerIdeal_Iic (R : Type*) [CommSemiring R] {ι : Type*} (S₀ : Set ι) :
    stanleyReisnerIdeal R (LowerSet.Iic S₀) = coordVarIdeal R S₀ᶜ := by
  ext f; simp only [mem_stanleyReisnerIdeal_iff, LowerSet.mem_Iic_iff, mem_coordVarIdeal_iff]
  refine forall₂_congr fun m _ ↦ ?_; rw [Set.not_subset]
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff]
  exact ⟨fun ⟨a, hm, ha⟩ ↦ ⟨a, ha, hm⟩, fun ⟨i, hi, hm⟩ ↦ ⟨i, hm, hi⟩⟩
private lemma X_mem_coordVarIdeal_iff (R : Type*) [CommSemiring R] [Nontrivial R] {ι : Type*}
    {S : Set ι} {i : ι} : (X i : MvPolynomial ι R) ∈ coordVarIdeal R S ↔ i ∈ S := by
  refine ⟨fun h ↦ ?_, fun hi ↦ by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hi, rfl⟩⟩
  rw [mem_coordVarIdeal_iff, support_X] at h
  obtain ⟨j, hjS, hne⟩ := h (Finsupp.single i 1) (Finset.mem_singleton_self _)
  exact (Finsupp.single_apply_ne_zero.mp hne).1.symm ▸ hjS
private lemma coordVarIdeal_le_iff (R : Type*) [CommSemiring R] [Nontrivial R] {ι : Type*}
    {S T : Set ι} : coordVarIdeal R S ≤ coordVarIdeal R T ↔ S ⊆ T :=
  ⟨fun h _ hi ↦ (X_mem_coordVarIdeal_iff R).mp (h ((X_mem_coordVarIdeal_iff R).mpr hi)),
    fun h ↦ coordVarIdeal_mono R h⟩
/-- Over a nontrivial commutative semiring $R$, `coordVarIdeal R` is injective on `Set ι`. -/
theorem coordVarIdeal_injective (R : Type*) [CommSemiring R] [Nontrivial R] {ι : Type*} :
    Function.Injective (coordVarIdeal R : Set ι → Ideal (MvPolynomial ι R)) :=
  fun _ _ h ↦ Set.Subset.antisymm ((coordVarIdeal_le_iff R).mp h.le)
    ((coordVarIdeal_le_iff R).mp h.ge)
private lemma stanleyReisnerComplex_stanleyReisnerIdeal_eq (R : Type*) [CommSemiring R]
    [Nontrivial R] {ι : Type*} [Finite ι] (F : LowerSet (Set ι)) :
    stanleyReisnerComplex (stanleyReisnerIdeal R F) = F := by
  rw [← toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex,
    ofSetLowerSet_stanleyReisnerComplex_stanleyReisnerIdeal, LowerSet.toSetLowerSet_ofSetLowerSet]
private lemma isFacet_Iic_iff {ι : Type*} {S₀ S : Set ι} :
    (LowerSet.Iic S₀).IsFacet S ↔ S = S₀ := by
  rw [LowerSet.isFacet_iff_eq, LowerSet.mem_Iic_iff]
  exact ⟨fun ⟨hSS₀, hmax⟩ ↦ (hmax Set.Subset.rfl hSS₀).symm,
    fun h ↦ h ▸ ⟨Set.Subset.rfl, fun _ hT hS₀T ↦ Set.Subset.antisymm hT hS₀T⟩⟩
private lemma monomial_one_dvd_iff {R : Type*} [CommSemiring R] [Nontrivial R] {ι : Type*}
    {β α : ι →₀ ℕ} : monomial β (1 : R) ∣ monomial α (1 : R) ↔ β ≤ α := by
  classical
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨s, hs, hsle⟩ := mem_ideal_span_monomial_image.mp
      (show monomial α (1 : R) ∈ Ideal.span ((fun γ ↦ monomial γ (1 : R)) '' {β}) by
        simpa only [Set.image_singleton, Ideal.mem_span_singleton] using hdvd)
      α (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
    exact (Set.mem_singleton_iff.mp hs) ▸ hsle
  · obtain ⟨γ, rfl⟩ := le_iff_exists_add.mp hle
    exact ⟨monomial γ 1, by rw [monomial_mul_monomial, one_mul]⟩
/-- Equivalence of unique facet of $\Delta_I$, card-$1$ minimal non-faces, `coordVarIdeal`, and
primality for squarefree monomial ideals over a domain and finite $\iota$. -/
theorem isPrime_squarefreeMonomialIdeal_tfae {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I) :
    List.TFAE [∃! F : Set ι, (stanleyReisnerComplex I).IsFacet F,
      ∀ σ : Finset ι, (stanleyReisnerComplex I).IsMinimalNonFace σ → σ.card = 1,
      ∃ S : Set ι, I = coordVarIdeal R S, I.IsPrime] := by
  tfae_have 1 → 3 := fun ⟨F₀, hF₀, huniq⟩ ↦ by
    have hcomp : stanleyReisnerComplex I = LowerSet.Iic F₀ := SetLike.ext fun T ↦
      ⟨fun hT ↦ let ⟨M, hTM, hM⟩ := LowerSet.exists_subset_isFacet hT
        LowerSet.mem_Iic_iff.mpr (huniq M hM ▸ hTM),
       fun hT ↦ (stanleyReisnerComplex I).lower (LowerSet.mem_Iic_iff.mp hT)
        (LowerSet.isFacet_iff.mp hF₀).1⟩
    exact ⟨F₀ᶜ, by rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI, hcomp,
      stanleyReisnerIdeal_Iic]⟩
  tfae_have 3 → 4 := fun ⟨S, hS⟩ ↦ hS ▸ isPrime_coordVarIdeal R S
  tfae_have 4 → 2 := fun hprime σ hmin ↦ by
    classical
    obtain ⟨hnot, hprop⟩ := LowerSet.isMinimalNonFace_iff.mp hmin
    have hmem : squarefreeMonomial R σ ∈ I := by
      rwa [coe_mem_stanleyReisnerComplex_iff, not_not] at hnot
    obtain ⟨a, ha⟩ : σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hprime.ne_top ((Ideal.eq_top_iff_one I).mpr (by subst h0; simpa using hmem))
    rw [← Finset.insert_erase ha, squarefreeMonomial_insert R (Finset.notMem_erase a σ)] at hmem
    rcases hprime.mem_or_mem hmem with hXa | herase
    · have hsing_not : (({a} : Finset ι) : Set ι) ∉ stanleyReisnerComplex I := by
        rw [coe_mem_stanleyReisnerComplex_iff, squarefreeMonomial_singleton]; exact not_not.mpr hXa
      rw [← show {a} = σ from Classical.byContradiction fun hne_sing ↦
        hsing_not (hprop (ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr ha) hne_sing)),
        Finset.card_singleton]
    · exact absurd herase (coe_mem_stanleyReisnerComplex_iff.mp (hprop (Finset.erase_ssubset ha)))
  tfae_have 2 → 1 := fun hcard ↦ by
    let F₀ : Set ι := {i : ι | (({i} : Finset ι) : Set ι) ∈ stanleyReisnerComplex I}
    have hcomp : stanleyReisnerComplex I = LowerSet.Iic F₀ := SetLike.ext fun T ↦
      ⟨fun hT i hiT ↦ (stanleyReisnerComplex I).lower (by simpa using hiT) hT, fun hTF₀ ↦ by
        by_contra hTnot; let σ : Finset ι := T.toFinite.toFinset
        obtain ⟨τ, hτσ, hτmin⟩ := LowerSet.exists_subset_isMinimalNonFace (S := σ)
          (by simpa [σ] using hTnot)
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hcard τ hτmin)
        exact (LowerSet.isMinimalNonFace_iff.mp hτmin).1
          (hTF₀ (by simpa [σ] using hτσ (Finset.mem_singleton_self i)))⟩
    rw [hcomp]; exact ⟨F₀, isFacet_Iic_iff.mpr rfl, fun _ hF ↦ isFacet_Iic_iff.mp hF⟩
  tfae_finish
/-- Over a domain and finite $\iota$, squarefree $I$ is prime iff $\Delta_I$ has a unique facet. -/
theorem existsUnique_isFacet_iff_isPrime {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I) :
    (∃! F : Set ι, (stanleyReisnerComplex I).IsFacet F) ↔ I.IsPrime :=
  (isPrime_squarefreeMonomialIdeal_tfae hI) _ (by simp) _ (by simp)
/-- Squarefree $I$ over a domain and finite $\iota$ is prime iff minimal non-faces have card $1$. -/
theorem card_eq_one_of_isMinimalNonFace_iff_isPrime {R ι : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I) :
    (∀ σ : Finset ι, (stanleyReisnerComplex I).IsMinimalNonFace σ → σ.card = 1) ↔ I.IsPrime :=
  (isPrime_squarefreeMonomialIdeal_tfae hI) _ (by simp) _ (by simp)
/-- Over a domain and finite $\iota$, squarefree $I$ is prime iff $I$ is a `coordVarIdeal`. -/
theorem exists_eq_coordVarIdeal_iff_isPrime {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I) :
    (∃ S : Set ι, I = coordVarIdeal R S) ↔ I.IsPrime :=
  (isPrime_squarefreeMonomialIdeal_tfae hI) _ (by simp) _ (by simp)
/-- Primality of squarefree $I \neq \top$ spanned by monic monomials $M$ via univariate divisors. -/
theorem isPrime_iff_exists_univariate_dvd_of_span_monomial {R ι : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I) (hne : I ≠ ⊤)
    {M : Set (ι →₀ ℕ)} (hM : I = Ideal.span ((fun α ↦ monomial α (1 : R)) '' M)) :
    I.IsPrime ↔ ∀ α ∈ M, 2 ≤ α.support.card →
      ∃ u ∈ M, u.support.card = 1 ∧ monomial u (1 : R) ∣ monomial α (1 : R) := by
  classical
  have h0not : (0 : ι →₀ ℕ) ∉ M := fun h0 ↦ hne <| (Ideal.eq_top_iff_one I).mpr <| by
    rw [hM]; exact Ideal.subset_span ⟨0, h0, by simp⟩
  refine ⟨fun hprime α hα _ ↦ ?_, fun hdiv ↦ ?_⟩
  · obtain ⟨S, hIS⟩ := (exists_eq_coordVarIdeal_iff_isPrime hI).mpr hprime
    obtain ⟨i, hiS, hαi⟩ := (mem_coordVarIdeal_iff R).mp
      (show monomial α (1 : R) ∈ coordVarIdeal R S from hIS ▸ hM ▸ Ideal.subset_span ⟨α, hα, rfl⟩)
      α (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
    obtain ⟨u, huM, hule⟩ := mem_ideal_span_monomial_image.mp
      (show monomial (Finsupp.single i 1) (1 : R) ∈ _ by
        rw [← hM, hIS]; exact (X_mem_coordVarIdeal_iff R).mpr hiS)
      (Finsupp.single i 1) (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
    have hu_eq : u = Finsupp.single i 1 := le_antisymm hule <| Finsupp.single_le_iff.mpr <|
      Nat.one_le_iff_ne_zero.mpr fun hui ↦ h0not <| (show u = 0 by
        ext j; by_cases hji : j = i
        · simp [hji, hui]
        · exact Nat.eq_zero_of_le_zero (by simpa [Finsupp.single_eq_of_ne hji] using hule j)) ▸ huM
    exact ⟨u, huM, by rw [hu_eq, Finsupp.support_single i one_ne_zero, Finset.card_singleton],
      monomial_one_dvd_iff.mpr (by rw [hu_eq, Finsupp.single_le_iff]; exact Nat.pos_of_ne_zero hαi)⟩
  · let S : Set ι := {i : ι | ∃ u ∈ M, u.support = {i}}
    suffices hIS : I = coordVarIdeal R S from hIS ▸ isPrime_coordVarIdeal R S
    refine le_antisymm ?_ ?_
    · rw [hM, Ideal.span_le]; rintro _ ⟨α, hαM, rfl⟩
      have hpos : 1 ≤ α.support.card := Nat.succ_le_of_lt
        (Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr fun h0 ↦ h0not (h0 ▸ hαM)))
      have hmem_of {u} (huM : u ∈ M) (hucard : u.support.card = 1) (hule : u ≤ α) :
          monomial α (1 : R) ∈ coordVarIdeal R S := by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hucard
        have hui : u i ≠ 0 := Finsupp.mem_support_iff.mp (hi ▸ Finset.mem_singleton_self i)
        rw [mem_coordVarIdeal_iff]; intro m hm
        rw [support_monomial, ite_eq_right one_ne_zero] at hm
        obtain rfl := Finset.mem_singleton.mp hm
        exact ⟨i, ⟨u, huM, hi⟩, ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hui) (hule i))⟩
      rcases (by omega : α.support.card = 1 ∨ 2 ≤ α.support.card) with hcard1 | hcard2
      · exact hmem_of hαM hcard1 le_rfl
      · obtain ⟨u, huM, hucard, hudvd⟩ := hdiv α hαM hcard2
        exact hmem_of huM hucard (monomial_one_dvd_iff.mp hudvd)
    · rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨i, ⟨u, huM, husupp⟩, rfl⟩
      have hu_eq : u = Finsupp.single i (u i) := by
        ext j; by_cases hji : j = i
        · simp [hji]
        · simp [Finsupp.notMem_support_iff.mp (show j ∉ u.support by rw [husupp]; simp [hji]),
            Finsupp.single_eq_of_ne hji]
      exact hI.isRadical ⟨u i, by
        rw [X_pow_eq_monomial, ← hu_eq, hM]; exact Ideal.subset_span ⟨u, huM, rfl⟩⟩
/-- Quantified monic-monomial generating-set characterization of primality for $I \neq \top$. -/
theorem isPrime_iff_forall_span_monomial_exists_univariate_dvd {R ι : Type*} [CommRing R]
    [IsDomain R] [Finite ι] {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I)
    (hne : I ≠ ⊤) :
    I.IsPrime ↔ ∀ M : Set (ι →₀ ℕ), I = Ideal.span ((fun α ↦ monomial α (1 : R)) '' M) →
      ∀ α ∈ M, 2 ≤ α.support.card →
        ∃ u ∈ M, u.support.card = 1 ∧ monomial u (1 : R) ∣ monomial α (1 : R) :=
  ⟨fun hp M hM ↦ (isPrime_iff_exists_univariate_dvd_of_span_monomial (M := M) hI hne hM).mp hp,
    fun hall ↦ let ⟨M, hM⟩ := isMonomialIdeal_iff_exists_span.mp hI.isMonomialIdeal
      (isPrime_iff_exists_univariate_dvd_of_span_monomial hI hne hM).mpr (hall M hM)⟩
/-- Primality of $I \neq \top$ spanned by `squarefreeMonomial R '' M` via singleton divisors. -/
theorem isPrime_iff_exists_card_one_dvd_of_span_squarefreeMonomial {R ι : Type*} [CommRing R]
    [IsDomain R] [Finite ι] {I : Ideal (MvPolynomial ι R)} (hne : I ≠ ⊤) {M : Set (Finset ι)}
    (hM : I = Ideal.span (squarefreeMonomial R '' M)) :
    I.IsPrime ↔ ∀ m ∈ M, 2 ≤ m.card →
      ∃ u ∈ M, u.card = 1 ∧ squarefreeMonomial R u ∣ squarefreeMonomial R m := by
  let φ : Finset ι → (ι →₀ ℕ) := fun s ↦ s.sum fun i ↦ Finsupp.single i 1
  have hI : IsSquarefreeMonomialIdeal I := isSquarefreeMonomialIdeal_iff.mpr ⟨M, hM⟩
  have hM' : I = Ideal.span ((fun α ↦ monomial α (1 : R)) '' (φ '' M)) := by
    rw [hM, Set.image_image]; congr 1; ext p; simp [φ, squarefreeMonomial_eq_monomial]
  rw [isPrime_iff_exists_univariate_dvd_of_span_monomial hI hne hM']
  refine ⟨fun h m hm hcard ↦ ?_, fun h α hα hcard ↦ ?_⟩
  · obtain ⟨_, ⟨u, huM, rfl⟩, hucard, hudvd⟩ := h (φ m) ⟨m, hm, rfl⟩
      (by simpa [φ, support_finset_sum_single_one] using hcard)
    exact ⟨u, huM, by simpa [φ, support_finset_sum_single_one] using hucard,
      by simpa only [φ, squarefreeMonomial_eq_monomial] using hudvd⟩
  · obtain ⟨m, hmM, rfl⟩ := hα
    obtain ⟨u, huM, hucard, hudvd⟩ := h m hmM
      (by simpa [φ, support_finset_sum_single_one] using hcard)
    exact ⟨φ u, ⟨u, huM, rfl⟩, by simpa [φ, support_finset_sum_single_one] using hucard,
      by simpa only [φ, squarefreeMonomial_eq_monomial] using hudvd⟩
/-- Quantified squarefree-generator primality criterion for proper squarefree $I \neq \top$. -/
theorem isPrime_iff_forall_span_squarefreeMonomial_exists_card_one_dvd {R ι : Type*} [CommRing R]
    [IsDomain R] [Finite ι] {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I)
    (hne : I ≠ ⊤) :
    I.IsPrime ↔ ∀ M : Set (Finset ι), I = Ideal.span (squarefreeMonomial R '' M) →
      ∀ m ∈ M, 2 ≤ m.card →
        ∃ u ∈ M, u.card = 1 ∧ squarefreeMonomial R u ∣ squarefreeMonomial R m :=
  ⟨fun hp M hM ↦ (isPrime_iff_exists_card_one_dvd_of_span_squarefreeMonomial (M := M) hne hM).mp hp,
    fun hall ↦ let ⟨M, hM⟩ := isSquarefreeMonomialIdeal_iff.mp hI
      (isPrime_iff_exists_card_one_dvd_of_span_squarefreeMonomial hne hM).mpr (hall M hM)⟩
/-- Five-way equivalence for proper squarefree monomial ideals $I \neq \top$. -/
theorem isPrime_squarefreeMonomialIdeal_ne_top_tfae {R ι : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {I : Ideal (MvPolynomial ι R)} (hI : IsSquarefreeMonomialIdeal I) (hne : I ≠ ⊤) :
    List.TFAE [∃! F : Set ι, (stanleyReisnerComplex I).IsFacet F,
      ∀ σ : Finset ι, (stanleyReisnerComplex I).IsMinimalNonFace σ → σ.card = 1,
      ∃ S : Set ι, I = coordVarIdeal R S, I.IsPrime,
      ∀ M : Set (Finset ι), I = Ideal.span (squarefreeMonomial R '' M) →
        ∀ m ∈ M, 2 ≤ m.card →
          ∃ u ∈ M, u.card = 1 ∧ squarefreeMonomial R u ∣ squarefreeMonomial R m] := by
  tfae_have 1 ↔ 4 := existsUnique_isFacet_iff_isPrime hI
  tfae_have 2 ↔ 4 := card_eq_one_of_isMinimalNonFace_iff_isPrime hI
  tfae_have 3 ↔ 4 := exists_eq_coordVarIdeal_iff_isPrime hI
  tfae_have 4 ↔ 5 := isPrime_iff_forall_span_squarefreeMonomial_exists_card_one_dvd hI hne
  tfae_finish
/-- Counterexample at $I = \top$ in $K[x_0]$: $M = \{\emptyset\}$ vacuously satisfies the univariate
divisor condition on multivariate generators, yet $\top$ is not prime. -/
theorem not_prime_top_despite_vacuous_univariate_divisors (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 1) K) := ⊤; let M : Set (Finset (Fin 1)) := {∅}
    IsSquarefreeMonomialIdeal I ∧ I = Ideal.span (squarefreeMonomial K '' M) ∧
      (∀ m ∈ M, 2 ≤ m.card →
        ∃ u ∈ M, u.card = 1 ∧ squarefreeMonomial K u ∣ squarefreeMonomial K m) ∧ ¬ I.IsPrime := by
  refine ⟨isSquarefreeMonomialIdeal_top, by simp [Ideal.span_singleton_one], ?_,
    fun hp ↦ hp.ne_top rfl⟩
  intro m hm hcard; rw [Set.mem_singleton_iff] at hm; subst hm; simp at hcard
end PrimeSquarefreeTFAE

section UnsignedDataIdealAndPrimaryDecomp
/-- Unsigned disposability is closed under binary intersection. -/
theorem IsUnsignedDisposable.inter {ι α β : Type*} {D : Set ((ι → α) × β)} {Y₁ : Set ι}
    (h₁ : IsUnsignedDisposable D Y₁) (Y₂ : Set ι) : IsUnsignedDisposable D (Y₁ ∩ Y₂) :=
  h₁.anti Set.inter_subset_left
/-- Abstract simplicial complex $\Delta_{\mathcal{D}}$ of unsigned-disposable variable sets. -/
def unsignedDisposableComplex {ι α β : Type*} (D : Set ((ι → α) × β)) : LowerSet (Set ι) :=
  ⟨{Z : Set ι | IsUnsignedDisposable D Z}, fun _ _ hsub hZ ↦ hZ.anti hsub⟩
lemma unsignedDisposableComplex_def {ι α β : Type*} (D : Set ((ι → α) × β)) :
    unsignedDisposableComplex D =
      ⟨{Z : Set ι | IsUnsignedDisposable D Z}, fun _ _ hsub hZ ↦ hZ.anti hsub⟩ := rfl
@[simp, grind =] lemma mem_unsignedDisposableComplex_iff {ι α β : Type*} {D : Set ((ι → α) × β)}
    {Z : Set ι} : Z ∈ unsignedDisposableComplex D ↔ IsUnsignedDisposable D Z := Iff.rfl
/-- The family of unsigned-disposable sets of $\mathcal{D}$ is closed under binary intersections. -/
theorem infClosed_unsignedDisposableComplex {ι α β : Type*} (D : Set ((ι → α) × β)) :
    InfClosed (unsignedDisposableComplex D : Set (Set ι)) := fun _ h₁ _ _ ↦ h₁.inter _
/-- Squarefree difference monomial $m(s_1, s_2) = \prod_{s_{1,i} \neq s_{2,i}} x_i$. -/
noncomputable def unsignedMonomial (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (s₁ s₂ : ι → α) : MvPolynomial ι R :=
  squarefreeMonomial R {i : ι | s₁ i ≠ s₂ i}.toFinite.toFinset
lemma unsignedMonomial_def (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] (s₁ s₂ : ι → α) :
    unsignedMonomial R s₁ s₂ = squarefreeMonomial R {i : ι | s₁ i ≠ s₂ i}.toFinite.toFinset := rfl
private lemma unsignedMonomial_comm (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (s₁ s₂ : ι → α) : unsignedMonomial R s₁ s₂ = unsignedMonomial R s₂ s₁ := by
  simp only [unsignedMonomial_def]; congr 1; ext i; simp [ne_comm]
/-- Unsigned Stanley–Reisner ideal $I = \langle m(s, s') \mid t \neq t' \rangle$. -/
noncomputable def unsignedDataIdeal (R : Type*) [CommSemiring R] {ι α β : Type*} [Finite ι]
    (D : Set ((ι → α) × β)) : Ideal (MvPolynomial ι R) :=
  Ideal.span {m | ∃ p ∈ D, ∃ q ∈ D, p.2 ≠ q.2 ∧ m = unsignedMonomial R p.1 q.1}
lemma unsignedDataIdeal_def (R : Type*) [CommSemiring R] {ι α β : Type*} [Finite ι]
    (D : Set ((ι → α) × β)) : unsignedDataIdeal R D =
      Ideal.span {m | ∃ p ∈ D, ∃ q ∈ D, p.2 ≠ q.2 ∧ m = unsignedMonomial R p.1 q.1} := rfl
/-- `unsignedDataIdeal R D` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_unsignedDataIdeal (R : Type*) [CommSemiring R] {ι α β : Type*}
    [Finite ι] (D : Set ((ι → α) × β)) : IsSquarefreeMonomialIdeal (unsignedDataIdeal R D) := by
  refine isSquarefreeMonomialIdeal_iff.mpr ⟨{σ : Finset ι | ∃ p ∈ D, ∃ q ∈ D, p.2 ≠ q.2 ∧
    σ = {i : ι | p.1 i ≠ q.1 i}.toFinite.toFinset}, ?_⟩
  rw [unsignedDataIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_image, unsignedMonomial_def]
  exact ⟨fun ⟨p, hp, q, hq, hne, hm⟩ ↦ ⟨_, ⟨p, hp, q, hq, hne, rfl⟩, hm.symm⟩,
    fun ⟨_, ⟨p, hp, q, hq, hne, rfl⟩, hm⟩ ↦ ⟨p, hp, q, hq, hne, hm.symm⟩⟩
/-- For nonempty $\beta$, `stanleyReisnerIdeal R (unsignedDisposableComplex D)` is $I$. -/
theorem stanleyReisnerIdeal_unsignedDisposableComplex (R : Type*) [CommSemiring R] {ι α β : Type*}
    [Finite ι] [Nonempty β] (D : Set ((ι → α) × β)) :
    stanleyReisnerIdeal R (unsignedDisposableComplex D) = unsignedDataIdeal R D := by
  have hnot_mem (Z : Set ι) : Z ∉ unsignedDisposableComplex D ↔
      ∃ p ∈ D, ∃ q ∈ D, p.2 ≠ q.2 ∧ {i : ι | p.1 i ≠ q.1 i} ⊆ Z := by
    rw [mem_unsignedDisposableComplex_iff]; nth_rw 1 [← compl_compl Z]
    rw [← isUnsignedFeasible_iff_isUnsignedDisposable_compl, isUnsignedFeasible_iff_hitting]
    push Not; exact exists_congr fun p ↦ and_congr_right fun _ ↦ exists_congr fun q ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h i hi ↦ Classical.byContradiction fun hiZ ↦ hi (h i hiZ),
        fun hsub i hiZ ↦ Classical.byContradiction fun hi ↦ hiZ (hsub hi)⟩
  refine le_antisymm ?_ ?_
  · rw [stanleyReisnerIdeal_def, Ideal.span_le]; rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨p, hp, q, hq, hne, hsub⟩ := (hnot_mem (σ : Set ι)).mp hσ
    obtain ⟨g, hg⟩ := squarefreeMonomial_dvd_of_subset R
      (T := {i : ι | p.1 i ≠ q.1 i}.toFinite.toFinset) fun i hi ↦ hsub (by simpa using hi)
    exact hg ▸ Ideal.mul_mem_right g _ (Ideal.subset_span ⟨p, hp, q, hq, hne, rfl⟩)
  · rw [unsignedDataIdeal_def, Ideal.span_le]; rintro _ ⟨p, hp, q, hq, hne, rfl⟩
    exact squarefreeMonomial_mem_stanleyReisnerIdeal R
      ((hnot_mem _).mpr ⟨p, hp, q, hq, hne, fun i hi ↦ by simpa using hi⟩)
/-- If `Nonempty β`, `stanleyReisnerComplex (unsignedDataIdeal R D)` is $\Delta_{\mathcal{D}}$. -/
theorem stanleyReisnerComplex_unsignedDataIdeal (R : Type*) [CommSemiring R] [Nontrivial R]
    {ι α β : Type*} [Finite ι] [Nonempty β] (D : Set ((ι → α) × β)) :
    stanleyReisnerComplex (unsignedDataIdeal R D) = unsignedDisposableComplex D := by
  rw [← stanleyReisnerIdeal_unsignedDisposableComplex R D,
    stanleyReisnerComplex_stanleyReisnerIdeal_eq]
private lemma exists_mem_of_finset_inf_le_isPrime {A κ : Type*} [CommSemiring A] {s : Finset κ}
    {g : κ → Ideal A} {P : Ideal A} (hP : P.IsPrime) (hle : s.inf g ≤ P) : ∃ a ∈ s, g a ≤ P := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd (top_le_iff.mp (by simpa using hle)) hP.ne_top
  | insert a s' _ ih =>
    rw [Finset.inf_insert] at hle; by_cases ha : g a ≤ P
    · exact ⟨a, Finset.mem_insert_self a s', ha⟩
    · obtain ⟨b, hb, hble⟩ := ih fun y hy ↦
        let ⟨x, hxga, hxP⟩ := Set.not_subset.mp ha
        (hP.mem_or_mem (hle ⟨Ideal.mul_mem_right y _ hxga,
          Ideal.mul_mem_left _ x hy⟩)).resolve_left hxP
      exact ⟨b, Finset.mem_insert_of_mem hb, hble⟩
/-- Minimal primary decomposition of `stanleyReisnerIdeal R F` over facets $S$ of $F$. -/
theorem isMinimalPrimaryDecomposition_stanleyReisnerIdeal (R : Type*) [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (F : LowerSet (Set ι)) :
    (stanleyReisnerIdeal R F).IsMinimalPrimaryDecomposition
      (F.facets.toFinite.toFinset.image fun S ↦ coordVarIdeal R Sᶜ) := by
  classical
  let s : Finset (Set ι) := F.facets.toFinite.toFinset
  have hinj : Function.Injective (fun S : Set ι ↦ coordVarIdeal R Sᶜ) :=
    fun _ _ h ↦ compl_injective (coordVarIdeal_injective R h)
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.inf_image, stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl,
      Finset.inf_eq_iInf]
    exact iInf_congr fun S ↦ iInf_congr_Prop (by simp) fun _ ↦ rfl
  · intro Q hQ; obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hQ
    exact (isPrime_coordVarIdeal R Sᶜ).isPrimary
  · intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
    obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨S₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    rw [(isPrime_coordVarIdeal R S₁ᶜ).radical, (isPrime_coordVarIdeal R S₂ᶜ).radical] at hrad
    exact hne hrad
  · intro Q hQ hle; obtain ⟨S₀, hS₀s, rfl⟩ := Finset.mem_image.mp hQ
    rw [← Finset.image_erase hinj, Finset.inf_image] at hle
    obtain ⟨S₁, hS₁e, hS₁le⟩ :=
      exists_mem_of_finset_inf_le_isPrime (isPrime_coordVarIdeal R S₀ᶜ) hle
    obtain ⟨hS₁ne, hS₁s⟩ := Finset.mem_erase.mp hS₁e
    exact hS₁ne ((LowerSet.isFacet_iff_eq.mp (by simpa [s] using hS₀s)).2
      (LowerSet.isFacet_iff.mp (by simpa [s] using hS₁s)).1
      (Set.compl_subset_compl.mp ((coordVarIdeal_le_iff R).mp hS₁le)))
/-- Uniqueness of the minimal primary decomposition of `stanleyReisnerIdeal R F`. -/
theorem eq_of_isMinimalPrimaryDecomposition_stanleyReisnerIdeal {R ι : Type*} [CommRing R]
    [IsDomain R] [Finite ι] {F : LowerSet (Set ι)} {t : Finset (Ideal (MvPolynomial ι R))}
    (ht : (stanleyReisnerIdeal R F).IsMinimalPrimaryDecomposition t) :
    t = F.facets.toFinite.toFinset.image fun S ↦ coordVarIdeal R Sᶜ := by
  classical
  let t₀ := F.facets.toFinite.toFinset.image fun S ↦ coordVarIdeal R Sᶜ
  have ht₀ := isMinimalPrimaryDecomposition_stanleyReisnerIdeal R F
  have ht₀_prime : ∀ P ∈ t₀, P.IsPrime := fun P hP ↦ by
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hP; exact isPrime_coordVarIdeal R Sᶜ
  have ht₀_min : ∀ P ∈ t₀, P ∈ (stanleyReisnerIdeal R F).minimalPrimes := fun P hPt₀ ↦ by
    refine ⟨⟨ht₀_prime P hPt₀, ht₀.inf_eq.symm.trans_le (Finset.inf_le hPt₀)⟩,
      fun q ⟨hqprime, hqle⟩ hqP ↦ ?_⟩
    rw [← ht₀.inf_eq] at hqle
    obtain ⟨P', hP't₀, hP'q⟩ := exists_mem_of_finset_inf_le_isPrime hqprime hqle
    obtain ⟨S, hSs, rfl⟩ := Finset.mem_image.mp hPt₀
    obtain ⟨S', hS's, rfl⟩ := Finset.mem_image.mp hP't₀
    have hSf : F.IsFacet S := by simpa using hSs
    have hS'f : F.IsFacet S' := by simpa using hS's
    exact ((LowerSet.isFacet_iff_eq.mp hSf).2 (LowerSet.isFacet_iff.mp hS'f).1
      (Set.compl_subset_compl.mp ((coordVarIdeal_le_iff R).mp (hP'q.trans hqP)))) ▸ hP'q
  have hrad_eq : Ideal.radical '' (t : Set (Ideal (MvPolynomial ι R))) =
      (t₀ : Set (Ideal (MvPolynomial ι R))) := by
    rw [Ideal.image_radical_eq_associatedPrimes_ideal ht,
      ← Ideal.image_radical_eq_associatedPrimes_ideal ht₀]
    ext P; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨Q, hQ, hrad⟩ ↦ hrad ▸ (ht₀_prime Q hQ).radical.symm ▸ hQ,
      fun hP ↦ ⟨P, hP, (ht₀_prime P hP).radical⟩⟩
  ext Q; refine ⟨fun hQt ↦ ?_, fun hQt₀ ↦ ?_⟩
  · have hrad_t₀ : Q.radical ∈ t₀ := by
      change Q.radical ∈ (t₀ : Set _); rw [← hrad_eq]; exact ⟨Q, hQt, rfl⟩
    exact (Ideal.eq_of_mem_isMinimalPrimaryDecomposition_of_mem_minimalPrimes ht ht₀
      (ht₀_min Q.radical hrad_t₀) hQt hrad_t₀ rfl (ht₀_prime Q.radical hrad_t₀).radical) ▸ hrad_t₀
  · obtain ⟨Q', hQ't, hQ'rad⟩ : Q ∈ Ideal.radical '' (t : Set _) := hrad_eq.symm ▸ hQt₀
    exact (Ideal.eq_of_mem_isMinimalPrimaryDecomposition_of_mem_minimalPrimes ht ht₀
      (ht₀_min Q hQt₀) hQ't hQt₀ hQ'rad (ht₀_prime Q hQt₀).radical) ▸ hQ't
private lemma isFacet_unsignedDisposableComplex_iff {ι α β : Type*} {D : Set ((ι → α) × β)}
    {S : Set ι} : (unsignedDisposableComplex D).IsFacet S ↔ IsUnsignedMinSet D Sᶜ := by
  rw [LowerSet.isFacet_def, isUnsignedMinSet_iff_maximal_isUnsignedDisposable_compl, compl_compl]
  exact Eq.to_iff
    (congrArg (Maximal · S) (funext fun _ ↦ propext mem_unsignedDisposableComplex_iff))
/-- Minimal primary decomposition of `unsignedDataIdeal R D` over `U ∈ unsignedMinSets D`. -/
theorem isMinimalPrimaryDecomposition_unsignedDataIdeal (R : Type*) [CommRing R] [IsDomain R]
    {ι α β : Type*} [Finite ι] [Nonempty β] (D : Set ((ι → α) × β)) :
    (unsignedDataIdeal R D).IsMinimalPrimaryDecomposition
      ((unsignedMinSets D).toFinite.toFinset.image (coordVarIdeal R)) := by
  classical
  rw [← stanleyReisnerIdeal_unsignedDisposableComplex R D]
  convert isMinimalPrimaryDecomposition_stanleyReisnerIdeal R (unsignedDisposableComplex D) using 1
  ext Q; simp only [Finset.mem_image, Set.Finite.mem_toFinset, LowerSet.mem_facets_iff,
    isFacet_unsignedDisposableComplex_iff, mem_unsignedMinSets_iff]
  exact ⟨fun ⟨U, hU, hQ⟩ ↦ ⟨Uᶜ, by rwa [compl_compl], by rwa [compl_compl]⟩,
    fun ⟨S, hS, hQ⟩ ↦ ⟨Sᶜ, hS, hQ⟩⟩
/-- Squarefree quadratic monomial ideal $\langle x_0 x_1, x_1 x_2 \rangle$ in $R[x_0, x_1, x_2]$. -/
noncomputable def example31Ideal (R : Type*) [CommSemiring R] : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span {X 0 * X 1, X 1 * X 2}
lemma example31Ideal_def (R : Type*) [CommSemiring R] :
    example31Ideal R = Ideal.span {X 0 * X 1, X 1 * X 2} := rfl
private lemma example31Ideal_eq_stanleyReisnerIdeal (R : Type*) [CommSemiring R] :
    example31Ideal R = stanleyReisnerIdeal R
      (LowerSet.Iic ({1} : Set (Fin 3)) ⊔ LowerSet.Iic ({0, 2} : Set (Fin 3))) := by
  classical
  have h1c : ({1} : Set (Fin 3))ᶜ = {0, 2} := by ext x; fin_cases x <;> simp
  have h02c : ({0, 2} : Set (Fin 3))ᶜ = {1} := by ext x; fin_cases x <;> simp
  rw [stanleyReisnerIdeal_sup, stanleyReisnerIdeal_Iic, stanleyReisnerIdeal_Iic, h1c, h02c]
  have hX (i : Fin 3) (S : Set (Fin 3)) (hi : i ∈ S) : X i ∈ coordVarIdeal R S := by
    rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hi, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [example31Ideal_def, Ideal.span_le]; rintro p (rfl | rfl)
    · exact ⟨Ideal.mul_mem_right _ _ (hX 0 _ (by simp)), Ideal.mul_mem_left _ _ (hX 1 _ (by simp))⟩
    · exact ⟨Ideal.mul_mem_left _ _ (hX 2 _ (by simp)), Ideal.mul_mem_right _ _ (hX 1 _ (by simp))⟩
  · intro f hf
    rw [((isMonomialIdeal_coordVarIdeal R ({0, 2} : Set (Fin 3))).inf
      (isMonomialIdeal_coordVarIdeal R ({1} : Set (Fin 3)))).mem_iff] at hf
    rw [f.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hsupp : m ∈ (monomial m (1 : R)).support := by
      rw [support_monomial, ite_eq_right fun h0 ↦
        mem_support_iff.mp hm (by rw [← mul_one (f.coeff m), h0, mul_zero])]; simp
    obtain ⟨h02, h1⟩ := hf m hm; obtain ⟨i, hi02, hmi⟩ := (mem_coordVarIdeal_iff R).mp h02 m hsupp
    obtain ⟨j, hj1, hmj⟩ := (mem_coordVarIdeal_iff R).mp h1 m hsupp
    rw [Set.mem_singleton_iff] at hj1; subst hj1
    rw [show monomial m (f.coeff m) = C (f.coeff m) * monomial m (1 : R) by
      rw [C_mul_monomial, mul_one]]; refine Ideal.mul_mem_left _ _ ?_
    have hdvd (a b : Fin 3) (hab : a ≠ b) (hma : m a ≠ 0) (hmb : m b ≠ 0)
        (hgen : X a * X b ∈ example31Ideal R) : monomial m (1 : R) ∈ example31Ideal R := by
      obtain ⟨d, rfl⟩ := le_iff_exists_add.mp (show Finsupp.single a 1 + Finsupp.single b 1 ≤ m from
        fun k ↦ by by_cases hka : k = a <;> by_cases hkb : k = b <;>
          simp [hka, hkb, hab, Nat.one_le_iff_ne_zero, hma, hmb])
      exact (show monomial (Finsupp.single a 1 + Finsupp.single b 1 + d) (1 : R) =
        monomial d 1 * (X a * X b) by
          rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
            add_comm _ d]) ▸ Ideal.mul_mem_left _ _ hgen
    rcases hi02 with rfl | rfl
    · exact hdvd 0 1 (by decide) hmi hmj (Ideal.subset_span (by simp))
    · exact hdvd 1 2 (by decide) hmj hmi (Ideal.subset_span (by simp))
/-- Faces of `stanleyReisnerComplex (example31Ideal R)` over `[Nontrivial R]`. -/
theorem faces_stanleyReisnerComplex_example31Ideal (R : Type*) [CommSemiring R] [Nontrivial R] :
    (stanleyReisnerComplex (example31Ideal R) : Set (Set (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 2}} := by
  rw [example31Ideal_eq_stanleyReisnerIdeal, stanleyReisnerComplex_stanleyReisnerIdeal_eq]; ext S
  change (S ⊆ {1} ∨ S ⊆ {0, 2}) ↔ S ∈ ({∅, {0}, {1}, {2}, {0, 2}} : Set (Set (Fin 3)))
  have hno {a : Fin 3} (ha : a ∈ S) (hna : a ∉ ({1} : Set (Fin 3))) (h1 : (1 : Fin 3) ∈ S) :
      (S ⊆ {1} ∨ S ⊆ {0, 2}) ↔ S ∈ ({∅, {0}, {1}, {2}, {0, 2}} : Set (Set (Fin 3))) :=
    ⟨fun h ↦ False.elim (h.elim (fun h' ↦ hna (h' ha)) fun h' ↦ absurd (h' h1) (by decide)),
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> [simp at h1; simp at h1;
        exact False.elim (hna ha); simp at h1; simp at h1]⟩
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
  exacts [hno h0 (by decide) h1, hno h0 (by decide) h1,
    by rw [show S = {0, 2} by ext x; fin_cases x <;> simp [h0, h1, h2]]; simp,
    by rw [show S = {0} by ext x; fin_cases x <;> simp [h0, h1, h2]]; simp,
    hno h2 (by decide) h1,
    by rw [show S = {1} by ext x; fin_cases x <;> simp [h0, h1, h2]]; simp,
    by rw [show S = {2} by ext x; fin_cases x <;> simp [h0, h1, h2]]; simp,
    by rw [show S = ∅ by ext x; fin_cases x <;> simp [h0, h1, h2]]; simp]
/-- Facets of `stanleyReisnerComplex (example31Ideal R)` over `[Nontrivial R]`. -/
theorem facets_stanleyReisnerComplex_example31Ideal (R : Type*) [CommSemiring R] [Nontrivial R] :
    (stanleyReisnerComplex (example31Ideal R)).facets = {{1}, {0, 2}} := by
  rw [example31Ideal_eq_stanleyReisnerIdeal, stanleyReisnerComplex_stanleyReisnerIdeal_eq]
  ext S; rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff_eq]
  change ((S ⊆ {1} ∨ S ⊆ {0, 2}) ∧
    ∀ ⦃T : Set (Fin 3)⦄, T ⊆ {1} ∨ T ⊆ {0, 2} → S ⊆ T → T = S) ↔ S = {1} ∨ S = {0, 2}
  refine ⟨fun ⟨hS, hmax⟩ ↦ hS.imp (fun h1 ↦ (hmax (T := {1}) (.inl Set.Subset.rfl) h1).symm)
    (fun h02 ↦ (hmax (T := {0, 2}) (.inr Set.Subset.rfl) h02).symm), ?_⟩; rintro (rfl | rfl)
  · refine ⟨.inl Set.Subset.rfl, fun T hT hsub ↦ hT.elim (fun hT1 ↦ Set.Subset.antisymm hT1 hsub)
      fun hT02 ↦ by have := hT02 (hsub (Set.mem_singleton (1 : Fin 3))); simp at this⟩
  · refine ⟨.inr Set.Subset.rfl, fun T hT hsub ↦ hT.elim (fun hT1 ↦ by
      have := hT1 (hsub (by simp : (0 : Fin 3) ∈ ({0, 2} : Set _))); simp at this)
      fun hT02 ↦ Set.Subset.antisymm hT02 hsub⟩
/-- Minimal primary decomposition of `example31Ideal R` over an integral domain $R$. -/
theorem isMinimalPrimaryDecomposition_example31Ideal (R : Type*) [CommRing R] [IsDomain R] :
    (example31Ideal R).IsMinimalPrimaryDecomposition
      {coordVarIdeal R {0, 2}, coordVarIdeal R {1}} := by
  classical
  let F := LowerSet.Iic ({1} : Set (Fin 3)) ⊔ LowerSet.Iic ({0, 2} : Set (Fin 3))
  have hdecomp := isMinimalPrimaryDecomposition_stanleyReisnerIdeal R F
  have hfac : F.facets = {{1}, {0, 2}} := by
    rw [← stanleyReisnerComplex_stanleyReisnerIdeal_eq R F,
      ← example31Ideal_eq_stanleyReisnerIdeal R, facets_stanleyReisnerComplex_example31Ideal]
  rw [← example31Ideal_eq_stanleyReisnerIdeal R] at hdecomp; convert hdecomp using 1
  have h1c : ({1} : Set (Fin 3))ᶜ = {0, 2} := by ext x; fin_cases x <;> simp
  have h02c : ({0, 2} : Set (Fin 3))ᶜ = {1} := by ext x; fin_cases x <;> simp
  ext Q; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Set.Finite.mem_toFinset, hfac, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun hQ ↦ ⟨{1}, .inl rfl, h1c.symm ▸ hQ.symm⟩)
      (fun hQ ↦ ⟨{0, 2}, .inr rfl, h02c.symm ▸ hQ.symm⟩),
    fun ⟨S, hS, hQ⟩ ↦ hS.elim (fun h1 ↦ .inl (hQ.symm.trans (by rw [h1, h1c])))
      (fun h2 ↦ .inr (hQ.symm.trans (by rw [h2, h02c])))⟩
end UnsignedDataIdealAndPrimaryDecomp

section ExtendedAndSignedDataIdeals
/-- Signed difference literals `(Sum.inl '' {s₁ < s₂}) ∪ (Sum.inr '' {s₂ < s₁})`. -/
def extendedDiffSet {ι α : Type*} [Preorder α] (s₁ s₂ : ι → α) : Set (ι ⊕ ι) :=
  (Sum.inl '' {k : ι | s₁ k < s₂ k}) ∪ (Sum.inr '' {k : ι | s₂ k < s₁ k})
lemma extendedDiffSet_def {ι α : Type*} [Preorder α] (s₁ s₂ : ι → α) : extendedDiffSet s₁ s₂ =
    (Sum.inl '' {k : ι | s₁ k < s₂ k}) ∪ (Sum.inr '' {k : ι | s₂ k < s₁ k}) := rfl
@[simp, grind =] lemma inl_mem_extendedDiffSet_iff {ι α : Type*} [Preorder α] {s₁ s₂ : ι → α}
    {k : ι} : Sum.inl k ∈ extendedDiffSet s₁ s₂ ↔ s₁ k < s₂ k := by simp [extendedDiffSet_def]
@[simp, grind =] lemma inr_mem_extendedDiffSet_iff {ι α : Type*} [Preorder α] {s₁ s₂ : ι → α}
    {k : ι} : Sum.inr k ∈ extendedDiffSet s₁ s₂ ↔ s₂ k < s₁ k := by simp [extendedDiffSet_def]
/-- `extendedDiffSet s₁ s₂` is always sign-conflict-free. -/
theorem isSignConflictFree_extendedDiffSet {ι α : Type*} [Preorder α] (s₁ s₂ : ι → α) :
    IsSignConflictFree (extendedDiffSet s₁ s₂) :=
  fun _ ⟨hl, hr⟩ ↦ lt_asymm (inl_mem_extendedDiffSet_iff.mp hl) (inr_mem_extendedDiffSet_iff.mp hr)
/-- Over `[LinearOrder α]`, `dropSigns (extendedDiffSet s₁ s₂) = {k | s₁ k ≠ s₂ k}`. -/
theorem dropSigns_extendedDiffSet {ι α : Type*} [LinearOrder α] (s₁ s₂ : ι → α) :
    dropSigns (extendedDiffSet s₁ s₂) = {k : ι | s₁ k ≠ s₂ k} := by ext k; simp [lt_or_lt_iff_ne]
/-- Extended squarefree monomial $m^{\mathrm{ext}}(s_1, s_2)$ in $R[\iota \oplus \iota]$. -/
noncomputable def extendedMonomial (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    [Preorder α] (s₁ s₂ : ι → α) : MvPolynomial (ι ⊕ ι) R :=
  squarefreeMonomial R (extendedDiffSet s₁ s₂).toFinite.toFinset
lemma extendedMonomial_def (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] [Preorder α]
    (s₁ s₂ : ι → α) : extendedMonomial R s₁ s₂ =
      squarefreeMonomial R (extendedDiffSet s₁ s₂).toFinite.toFinset := rfl
/-- Extended squarefree monomial ideal $I^{\mathrm{ext}}$ in $R[\iota \oplus \iota]$. -/
noncomputable def extendedDataIdeal (R : Type*) [CommSemiring R] {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) : Ideal (MvPolynomial (ι ⊕ ι) R) :=
  Ideal.span {m | ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧ m = extendedMonomial R p.1 q.1}
lemma extendedDataIdeal_def (R : Type*) [CommSemiring R] {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) : extendedDataIdeal R D =
      Ideal.span {m | ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧ m = extendedMonomial R p.1 q.1} := rfl
/-- `extendedDataIdeal R D` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_extendedDataIdeal (R : Type*) [CommSemiring R] {ι α β : Type*}
    [Finite ι] [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    IsSquarefreeMonomialIdeal (extendedDataIdeal R D) := by
  refine isSquarefreeMonomialIdeal_iff.mpr ⟨{σ : Finset (ι ⊕ ι) | ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧
    σ = (extendedDiffSet p.1 q.1).toFinite.toFinset}, ?_⟩
  rw [extendedDataIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_image, extendedMonomial_def]
  exact ⟨fun ⟨p, hp, q, hq, hlt, hm⟩ ↦ ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩, hm.symm⟩,
    fun ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩, hm⟩ ↦ ⟨p, hp, q, hq, hlt, hm.symm⟩⟩
/-- Veliz-Cuba's signed pseudomonomial $\prod_{s_1 < s_2}(x_k - 1)\prod_{s_2 < s_1}(x_k + 1)$. -/
noncomputable def signedPseudomonomial (R : Type*) [CommRing R] {ι α : Type*} [Finite ι]
    [Preorder α] (s₁ s₂ : ι → α) : MvPolynomial ι R :=
  (∏ k ∈ {k : ι | s₁ k < s₂ k}.toFinite.toFinset, (X k - 1)) *
    (∏ k ∈ {k : ι | s₂ k < s₁ k}.toFinite.toFinset, (X k + 1))
lemma signedPseudomonomial_def (R : Type*) [CommRing R] {ι α : Type*} [Finite ι] [Preorder α]
    (s₁ s₂ : ι → α) : signedPseudomonomial R s₁ s₂ =
      (∏ k ∈ {k : ι | s₁ k < s₂ k}.toFinite.toFinset, (X k - 1)) *
        (∏ k ∈ {k : ι | s₂ k < s₁ k}.toFinite.toFinset, (X k + 1)) := rfl
/-- Over `[LinearOrder α]`, `signedPseudomonomial R s₁ s₂` as a product over `{k | s₁ k ≠ s₂ k}`. -/
theorem signedPseudomonomial_eq_prod_ne (R : Type*) [CommRing R] {ι α : Type*} [Finite ι]
    [LinearOrder α] (s₁ s₂ : ι → α) : signedPseudomonomial R s₁ s₂ =
      ∏ k ∈ {k : ι | s₁ k ≠ s₂ k}.toFinite.toFinset,
        (if s₁ k < s₂ k then X k - 1 else X k + 1) := by
  classical
  let A := {k : ι | s₁ k < s₂ k}.toFinite.toFinset; let B := {k : ι | s₂ k < s₁ k}.toFinite.toFinset
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦
    lt_asymm (by simpa [A] using hkA) (by simpa [B] using hkB)
  rw [← show A ∪ B = {k : ι | s₁ k ≠ s₂ k}.toFinite.toFinset by ext k; simp [A, B, lt_or_lt_iff_ne],
    Finset.prod_union hdisj, signedPseudomonomial_def]; congr 1
  · exact Finset.prod_congr rfl fun k hk ↦ (ite_eq_left (by simpa [A] using hk)).symm
  · exact Finset.prod_congr rfl fun k hk ↦ (ite_eq_right (lt_asymm (by simpa [B] using hk))).symm
/-- Signed pseudomonomial ideal $I^{\mathrm{sgn}}$ in $R[\iota]$ for pairs with $t_i < t_j$. -/
noncomputable def signedDataIdeal (R : Type*) [CommRing R] {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) : Ideal (MvPolynomial ι R) :=
  Ideal.span {m | ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧ m = signedPseudomonomial R p.1 q.1}
lemma signedDataIdeal_def (R : Type*) [CommRing R] {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) : signedDataIdeal R D =
      Ideal.span {m | ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧ m = signedPseudomonomial R p.1 q.1} := rfl
/-- Shifted linear ideal generated by $x_k - 1$ (`inl k ∈ W`) and $x_k + 1$ (`inr k ∈ W`). -/
noncomputable def signedCoordIdeal (R : Type*) [CommRing R] {ι : Type*} (W : Set (ι ⊕ ι)) :
    Ideal (MvPolynomial ι R) :=
  Ideal.span (((fun k : ι ↦ (X k : MvPolynomial ι R) - 1) '' {k | Sum.inl k ∈ W}) ∪
    ((fun k : ι ↦ (X k : MvPolynomial ι R) + 1) '' {k | Sum.inr k ∈ W}))
lemma signedCoordIdeal_def (R : Type*) [CommRing R] {ι : Type*} (W : Set (ι ⊕ ι)) :
    signedCoordIdeal R W =
      Ideal.span (((fun k : ι ↦ (X k : MvPolynomial ι R) - 1) '' {k | Sum.inl k ∈ W}) ∪
        ((fun k : ι ↦ (X k : MvPolynomial ι R) + 1) '' {k | Sum.inr k ∈ W})) := rfl
private lemma signedCoordIdeal_mono (R : Type*) [CommRing R] {ι : Type*} :
    Monotone (signedCoordIdeal R : Set (ι ⊕ ι) → Ideal (MvPolynomial ι R)) :=
  fun _ _ h ↦ Ideal.span_mono (Set.union_subset_union
    (Set.image_mono fun _ hk ↦ h hk) (Set.image_mono fun _ hk ↦ h hk))
/-- Sign-forgetting $R$-algebra homomorphism mapping both $x_k$ and $\overline{x_k}$ to $x_k$. -/
noncomputable def dropSignsAlgHom (R : Type*) [CommSemiring R] {ι : Type*} :
    MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial ι R := aeval (Sum.elim X X)
lemma dropSignsAlgHom_def (R : Type*) [CommSemiring R] {ι : Type*} :
    (dropSignsAlgHom R : MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial ι R) =
      aeval (Sum.elim X X) := rfl
@[simp, grind =] lemma dropSignsAlgHom_X_inl (R : Type*) [CommSemiring R] {ι : Type*} (k : ι) :
    dropSignsAlgHom R (X (Sum.inl k)) = X k := by simp [dropSignsAlgHom_def]
@[simp, grind =] lemma dropSignsAlgHom_X_inr (R : Type*) [CommSemiring R] {ι : Type*} (k : ι) :
    dropSignsAlgHom R (X (Sum.inr k)) = X k := by simp [dropSignsAlgHom_def]
/-- Signed substitution $R$-algebra hom $x_k \mapsto x_k - 1$, $\overline{x_k} \mapsto x_k + 1$. -/
noncomputable def signedEvalAlgHom (R : Type*) [CommRing R] {ι : Type*} :
    MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial ι R :=
  aeval (Sum.elim (fun k ↦ X k - 1) (fun k ↦ X k + 1))
lemma signedEvalAlgHom_def (R : Type*) [CommRing R] {ι : Type*} :
    (signedEvalAlgHom R : MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial ι R) =
      aeval (Sum.elim (fun k ↦ X k - 1) (fun k ↦ X k + 1)) := rfl
@[simp, grind =] lemma signedEvalAlgHom_X_inl (R : Type*) [CommRing R] {ι : Type*} (k : ι) :
    signedEvalAlgHom R (X (Sum.inl k)) = X k - 1 := by simp [signedEvalAlgHom_def]
@[simp, grind =] lemma signedEvalAlgHom_X_inr (R : Type*) [CommRing R] {ι : Type*} (k : ι) :
    signedEvalAlgHom R (X (Sum.inr k)) = X k + 1 := by simp [signedEvalAlgHom_def]
private lemma aeval_extendedMonomial {R A ι α : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [Finite ι] [Preorder α] (f g : ι → A) (s₁ s₂ : ι → α) :
    aeval (Sum.elim f g) (extendedMonomial R s₁ s₂) =
      (∏ k ∈ {k : ι | s₁ k < s₂ k}.toFinite.toFinset, f k) *
        (∏ k ∈ {k : ι | s₂ k < s₁ k}.toFinite.toFinset, g k) := by
  classical
  have hfin : (extendedDiffSet s₁ s₂).toFinite.toFinset =
      ({k : ι | s₁ k < s₂ k}.toFinite.toFinset.image Sum.inl) ∪
        ({k : ι | s₂ k < s₁ k}.toFinite.toFinset.image Sum.inr) := by ext w; cases w <;> simp
  have hdisj : Disjoint ({k : ι | s₁ k < s₂ k}.toFinite.toFinset.image Sum.inl)
      ({k : ι | s₂ k < s₁ k}.toFinite.toFinset.image Sum.inr) := Finset.disjoint_left.mpr
    fun _ hw1 hw2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw1; obtain ⟨_, _, hk⟩ := Finset.mem_image.mp hw2
      exact Sum.inl_ne_inr hk.symm
  rw [extendedMonomial_def, aeval_squarefreeMonomial, hfin, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]; simp
/-- Over `[LinearOrder α]`, `dropSignsAlgHom R` maps `extendedMonomial` to `unsignedMonomial`. -/
@[simp] theorem dropSignsAlgHom_extendedMonomial (R : Type*) [CommSemiring R] {ι α : Type*}
    [Finite ι] [LinearOrder α] (s₁ s₂ : ι → α) :
    dropSignsAlgHom R (extendedMonomial R s₁ s₂) = unsignedMonomial R s₁ s₂ := by
  classical
  rw [dropSignsAlgHom_def, aeval_extendedMonomial, ← Finset.prod_union (Finset.disjoint_left.mpr
    fun _ hk1 hk2 ↦ lt_asymm (by simpa using hk1) (by simpa using hk2)),
    unsignedMonomial_def, squarefreeMonomial_def]; congr 1; ext k; simp [lt_or_lt_iff_ne]
/-- `signedEvalAlgHom R` maps `extendedMonomial R s₁ s₂` to `signedPseudomonomial R s₁ s₂`. -/
@[simp] theorem signedEvalAlgHom_extendedMonomial (R : Type*) [CommRing R] {ι α : Type*} [Finite ι]
    [Preorder α] (s₁ s₂ : ι → α) :
    signedEvalAlgHom R (extendedMonomial R s₁ s₂) = signedPseudomonomial R s₁ s₂ := by
  rw [signedEvalAlgHom_def, aeval_extendedMonomial, signedPseudomonomial_def]
/-- Extending `extendedDataIdeal R D` along `dropSignsAlgHom R` yields `unsignedDataIdeal R D`. -/
theorem map_dropSignsAlgHom_extendedDataIdeal (R : Type*) [CommSemiring R] {ι α β : Type*}
    [Finite ι] [LinearOrder α] [LinearOrder β] (D : Set ((ι → α) × β)) :
    Ideal.map (dropSignsAlgHom R) (extendedDataIdeal R D) = unsignedDataIdeal R D := by
  rw [extendedDataIdeal_def, Ideal.map_span, unsignedDataIdeal_def]
  congr 1; ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩, rfl⟩
    rw [dropSignsAlgHom_extendedMonomial]; exact ⟨p, hp, q, hq, ne_of_lt hlt, rfl⟩
  · rintro ⟨p, hp, q, hq, hne, rfl⟩; rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
    · exact ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩, dropSignsAlgHom_extendedMonomial R p.1 q.1⟩
    · refine ⟨_, ⟨q, hq, p, hp, hgt, rfl⟩, ?_⟩
      rw [dropSignsAlgHom_extendedMonomial, unsignedMonomial_comm]
/-- Extending `extendedDataIdeal R D` along `signedEvalAlgHom R` yields `signedDataIdeal R D`. -/
theorem map_signedEvalAlgHom_extendedDataIdeal (R : Type*) [CommRing R] {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    Ideal.map (signedEvalAlgHom R) (extendedDataIdeal R D) = signedDataIdeal R D := by
  rw [extendedDataIdeal_def, Ideal.map_span, signedDataIdeal_def]
  congr 1; ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩, hm⟩ ↦
      ⟨p, hp, q, hq, hlt, hm.symm.trans (signedEvalAlgHom_extendedMonomial R p.1 q.1)⟩,
    fun ⟨p, hp, q, hq, hlt, hm⟩ ↦ ⟨extendedMonomial R p.1 q.1, ⟨p, hp, q, hq, hlt, rfl⟩,
      (signedEvalAlgHom_extendedMonomial R p.1 q.1).trans hm.symm⟩⟩
/-- Mapping `coordVarIdeal R W` along `dropSignsAlgHom R` yields `coordVarIdeal R (dropSigns W)`. -/
@[simp] theorem map_dropSignsAlgHom_coordVarIdeal (R : Type*) [CommSemiring R] {ι : Type*}
    (W : Set (ι ⊕ ι)) :
    Ideal.map (dropSignsAlgHom R) (coordVarIdeal R W) = coordVarIdeal R (dropSigns W) := by
  rw [coordVarIdeal_def, Ideal.map_span, Set.image_image, coordVarIdeal_def, dropSigns_def,
    Set.image_image]; congr 1; ext p
  simp only [Set.mem_image, Sum.exists, dropSignsAlgHom_X_inl, dropSignsAlgHom_X_inr, Sum.elim_inl,
    Sum.elim_inr, id_eq]
/-- Extending `coordVarIdeal R W` along `signedEvalAlgHom R` yields `signedCoordIdeal R W`. -/
@[simp] theorem map_signedEvalAlgHom_coordVarIdeal (R : Type*) [CommRing R] {ι : Type*}
    (W : Set (ι ⊕ ι)) :
    Ideal.map (signedEvalAlgHom R) (coordVarIdeal R W) = signedCoordIdeal R W := by
  rw [coordVarIdeal_def, Ideal.map_span, Set.image_image, signedCoordIdeal_def]; congr 1; ext p
  simp only [Set.mem_image, Sum.exists, signedEvalAlgHom_X_inl, signedEvalAlgHom_X_inr,
    Set.mem_union, Set.mem_ofPred_eq]
/-- Over an integral domain $R$, `signedCoordIdeal R W` is prime when `IsSignConflictFree W`. -/
theorem isPrime_signedCoordIdeal (R : Type*) [CommRing R] [IsDomain R] {ι : Type*}
    {W : Set (ι ⊕ ι)} (hW : IsSignConflictFree W) : (signedCoordIdeal R W).IsPrime := by
  classical
  let fwd : ι → MvPolynomial ι R := fun k ↦
    if Sum.inl k ∈ W then X k - 1 else if Sum.inr k ∈ W then X k + 1 else X k
  let bwd : ι → MvPolynomial ι R := fun k ↦
    if Sum.inl k ∈ W then X k + 1 else if Sum.inr k ∈ W then X k - 1 else X k
  let e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R := AlgEquiv.ofAlgHom (aeval fwd) (aeval bwd)
    (algHom_ext fun k ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, aeval_X]
      by_cases hl : Sum.inl k ∈ W <;> by_cases hr : Sum.inr k ∈ W <;> simp [bwd, fwd, hl, hr])
    (algHom_ext fun k ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, aeval_X]
      by_cases hl : Sum.inl k ∈ W <;> by_cases hr : Sum.inr k ∈ W <;> simp [fwd, bwd, hl, hr])
  have he_X (k : ι) : e.toRingEquiv (X k) = fwd k := aeval_X fwd k
  have hcomap : (coordVarIdeal R (dropSigns W)).comap e.toRingEquiv.symm =
      signedCoordIdeal R W := by
    rw [Ideal.comap_symm e.toRingEquiv, coordVarIdeal_def, Ideal.map_span, Set.image_image,
      signedCoordIdeal_def]; congr 1; ext p
    simp only [Set.mem_image, mem_dropSigns_iff, Set.mem_union, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨k, hl | hr, rfl⟩
      · exact .inl ⟨k, hl, by simp [he_X, fwd, hl]⟩
      · exact .inr ⟨k, hr, by simp [he_X, fwd, show Sum.inl k ∉ W from fun hl ↦ hW k ⟨hl, hr⟩, hr]⟩
    · rintro (⟨k, hl, rfl⟩ | ⟨k, hr, rfl⟩)
      · exact ⟨k, .inl hl, by simp [he_X, fwd, hl]⟩
      · exact ⟨k, .inr hr, by simp [he_X, fwd, show Sum.inl k ∉ W from fun hl ↦ hW k ⟨hl, hr⟩, hr]⟩
  rw [← hcomap]; exact (isPrime_coordVarIdeal R (dropSigns W)).comap e.toRingEquiv.symm
private lemma X_signed_mem_signedCoordIdeal_iff (R : Type*) [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) {ι : Type*} {W : Set (ι ⊕ ι)} (hW : IsSignConflictFree W) {k : ι} :
    ((X k - 1 : MvPolynomial ι R) ∈ signedCoordIdeal R W ↔ Sum.inl k ∈ W) ∧
      ((X k + 1 : MvPolynomial ι R) ∈ signedCoordIdeal R W ↔ Sum.inr k ∈ W) := by
  classical
  let v : ι → R := fun j ↦ if Sum.inl j ∈ W then 1 else if Sum.inr j ∈ W then -1 else 0
  have hker : signedCoordIdeal R W ≤ RingHom.ker (aeval v).toRingHom := by
    rw [signedCoordIdeal_def, Ideal.span_le]; rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact show aeval v (X j - 1) = 0 by simp [v, show Sum.inl j ∈ W from hj]
    · exact show aeval v (X j + 1) = 0 by
        simp [v, show Sum.inl j ∉ W from fun hl ↦ hW j ⟨hl, hj⟩, show Sum.inr j ∈ W from hj]
  refine ⟨⟨fun hmem ↦ ?_, fun hk ↦ Ideal.subset_span (.inl ⟨k, hk, rfl⟩)⟩,
      ⟨fun hmem ↦ ?_, fun hk ↦ Ideal.subset_span (.inr ⟨k, hk, rfl⟩)⟩⟩
  · have hev : v k - 1 = 0 := by simpa using hker hmem
    by_contra hnl; by_cases hnr : Sum.inr k ∈ W
    · simp only [v, hnl, hnr, ↓reduceIte] at hev
      exact h2.ne_zero (by rw [show (2 : R) = -((-1 : R) - 1) by ring, hev, neg_zero])
    · simp only [v, hnl, hnr, ↓reduceIte, zero_sub, neg_eq_zero] at hev; exact one_ne_zero hev
  · have hev : v k + 1 = 0 := by simpa using hker hmem
    by_contra hnr; by_cases hnl : Sum.inl k ∈ W
    · simp only [v, hnl, ↓reduceIte] at hev
      exact h2.ne_zero (by simpa [one_add_one_eq_two] using hev)
    · simp only [v, hnl, hnr, ↓reduceIte, zero_add] at hev; exact one_ne_zero hev
/-- Over `[Nontrivial R]` with $2 \in R^\times$ and sign-conflict-free $W_2$,
`signedCoordIdeal R W₁ ≤ signedCoordIdeal R W₂ ↔ W₁ ⊆ W₂`. -/
theorem signedCoordIdeal_le_iff_of_isSignConflictFree (R : Type*) [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) {ι : Type*} {W₁ W₂ : Set (ι ⊕ ι)} (hW₂ : IsSignConflictFree W₂) :
    signedCoordIdeal R W₁ ≤ signedCoordIdeal R W₂ ↔ W₁ ⊆ W₂ := by
  refine ⟨fun hle w hw ↦ ?_, fun hsub ↦ signedCoordIdeal_mono R hsub⟩; rcases w with k | k
  · exact (X_signed_mem_signedCoordIdeal_iff R h2 hW₂).1.mp
      (hle (Ideal.subset_span (.inl ⟨k, hw, rfl⟩)))
  · exact (X_signed_mem_signedCoordIdeal_iff R h2 hW₂).2.mp
      (hle (Ideal.subset_span (.inr ⟨k, hw, rfl⟩)))
/-- Over `[Nontrivial R]` with $2 \in R^\times$, `signedCoordIdeal R` is injective on
`{W | IsSignConflictFree W}`. -/
theorem injOn_signedCoordIdeal_isSignConflictFree (R : Type*) [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) {ι : Type*} :
    Set.InjOn (signedCoordIdeal R) {W : Set (ι ⊕ ι) | IsSignConflictFree W} :=
  fun _ hW₁ _ hW₂ heq ↦ Set.Subset.antisymm
    ((signedCoordIdeal_le_iff_of_isSignConflictFree R h2 hW₂).mp heq.le)
    ((signedCoordIdeal_le_iff_of_isSignConflictFree R h2 hW₁).mp heq.ge)
/-- When $2 \in R^\times$ and $W$ is not sign-conflict-free, `signedCoordIdeal R W = ⊤`. -/
theorem signedCoordIdeal_eq_top_of_not_isSignConflictFree (R : Type*) [CommRing R]
    (h2 : IsUnit (2 : R)) {ι : Type*} {W : Set (ι ⊕ ι)} (hW : ¬ IsSignConflictFree W) :
    signedCoordIdeal R W = ⊤ := by
  rw [isSignConflictFree_iff] at hW; push Not at hW; obtain ⟨k, hl, hr⟩ := hW
  have hsub := (signedCoordIdeal R W).sub_mem (Ideal.subset_span (.inr ⟨k, hr, rfl⟩))
    (Ideal.subset_span (.inl ⟨k, hl, rfl⟩))
  exact Ideal.eq_top_of_isUnit_mem _ ((show (X k + 1 : MvPolynomial ι R) - (X k - 1) = C 2 by
    rw [map_ofNat]; ring) ▸ hsub) (h2.map C)
/-- Inclusion-minimal hitting sets of `extendedDiffSet p.1 q.1` for $p_2 < q_2$ in $\mathcal{D}$. -/
def extMinSets {ι α β : Type*} [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    Set (Set (ι ⊕ ι)) :=
  {W | Minimal (fun Y ↦ ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) W}
lemma extMinSets_def {ι α β : Type*} [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    extMinSets D = {W | Minimal (fun Y ↦ ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 →
      ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) W} := rfl
@[simp, grind =] lemma mem_extMinSets_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {W : Set (ι ⊕ ι)} : W ∈ extMinSets D ↔ Minimal (fun Y ↦
      ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) W := Iff.rfl
private def extDisposableComplex {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) : LowerSet (Set (ι ⊕ ι)) :=
  ⟨{Z : Set (ι ⊕ ι) | ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ w ∈ Zᶜ, w ∈ extendedDiffSet p.1 q.1},
    fun _ _ hsub hZ p hp q hq hlt ↦
      let ⟨w, hwZc, hdiff⟩ := hZ p hp q hq hlt; ⟨w, fun hw ↦ hwZc (hsub hw), hdiff⟩⟩
private lemma stanleyReisnerIdeal_extDisposableComplex (R : Type*) [CommSemiring R] {ι α β : Type*}
    [Finite ι] [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    stanleyReisnerIdeal R (extDisposableComplex D) = extendedDataIdeal R D := by
  have hnot_mem (Z : Set (ι ⊕ ι)) : Z ∉ extDisposableComplex D ↔
      ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧ extendedDiffSet p.1 q.1 ⊆ Z := by
    change ¬ (∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ w ∈ Zᶜ, w ∈ extendedDiffSet p.1 q.1) ↔ _; push Not
    exact exists_congr fun p ↦ and_congr_right fun _ ↦ exists_congr fun q ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h w hw ↦ Classical.byContradiction fun hwZ ↦ h w hwZ hw,
        fun hsub w hwZc hw ↦ hwZc (hsub hw)⟩
  refine le_antisymm ?_ ?_
  · rw [stanleyReisnerIdeal_def, Ideal.span_le]; rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨p, hp, q, hq, hlt, hsub⟩ := (hnot_mem (σ : Set (ι ⊕ ι))).mp hσ
    obtain ⟨g, hg⟩ := squarefreeMonomial_dvd_of_subset R
      (T := (extendedDiffSet p.1 q.1).toFinite.toFinset) fun w hw ↦ hsub (by simpa using hw)
    exact hg ▸ Ideal.mul_mem_right g _ (Ideal.subset_span ⟨p, hp, q, hq, hlt, rfl⟩)
  · rw [extendedDataIdeal_def, Ideal.span_le]; rintro _ ⟨p, hp, q, hq, hlt, rfl⟩
    exact squarefreeMonomial_mem_stanleyReisnerIdeal R
      ((hnot_mem _).mpr ⟨p, hp, q, hq, hlt, fun w hw ↦ by simpa using hw⟩)
private lemma isFacet_extDisposableComplex_compl_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {W : Set (ι ⊕ ι)} :
    (extDisposableComplex D).IsFacet Wᶜ ↔ W ∈ extMinSets D := by
  rw [LowerSet.isFacet_iff, mem_extMinSets_iff]
  refine ⟨fun ⟨hWc, hmax⟩ ↦ ⟨by simpa [extDisposableComplex] using hWc, fun Y hY hYW w hwW ↦
      Classical.byContradiction fun hwY ↦ hmax (T := Yᶜ) (by simpa [extDisposableComplex] using hY)
        (fun z hzW hzY ↦ hzW (hYW hzY)) hwY hwW⟩,
    fun ⟨hW, hmin⟩ ↦ ⟨by simpa [extDisposableComplex] using hW, fun T hT hWcT w hwT hwW ↦
      hmin (show ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ z ∈ Tᶜ, z ∈ extendedDiffSet p.1 q.1 by
          simpa [extDisposableComplex] using hT)
        (fun z hzTc ↦ Classical.byContradiction fun hzW ↦ hzTc (hWcT hzW)) hwW hwT⟩⟩
/-- Minimal primary decomposition of `extendedDataIdeal R D` over `W ∈ extMinSets D`. -/
theorem isMinimalPrimaryDecomposition_extendedDataIdeal (R : Type*) [CommRing R] [IsDomain R]
    {ι α β : Type*} [Finite ι] [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    (extendedDataIdeal R D).IsMinimalPrimaryDecomposition
      ((extMinSets D).toFinite.toFinset.image (coordVarIdeal R)) := by
  classical
  rw [← stanleyReisnerIdeal_extDisposableComplex R D]
  convert isMinimalPrimaryDecomposition_stanleyReisnerIdeal R (extDisposableComplex D) using 1
  ext Q; simp only [Finset.mem_image, Set.Finite.mem_toFinset, LowerSet.mem_facets_iff]
  exact ⟨fun ⟨W, hW, hQ⟩ ↦ ⟨Wᶜ, isFacet_extDisposableComplex_compl_iff.mpr hW,
      by rwa [compl_compl]⟩, fun ⟨S, hS, hQ⟩ ↦
      ⟨Sᶜ, isFacet_extDisposableComplex_compl_iff.mp (by rwa [compl_compl]), hQ⟩⟩
/-- Uniqueness of the minimal primary decomposition of `extendedDataIdeal R D`. -/
theorem eq_of_isMinimalPrimaryDecomposition_extendedDataIdeal {R ι α β : Type*} [CommRing R]
    [IsDomain R] [Finite ι] [Preorder α] [Preorder β] {D : Set ((ι → α) × β)}
    {t : Finset (Ideal (MvPolynomial (ι ⊕ ι) R))}
    (ht : (extendedDataIdeal R D).IsMinimalPrimaryDecomposition t) :
    t = (extMinSets D).toFinite.toFinset.image (coordVarIdeal R) := by
  classical
  rw [← stanleyReisnerIdeal_extDisposableComplex R D] at ht
  rw [eq_of_isMinimalPrimaryDecomposition_stanleyReisnerIdeal ht]
  ext Q; simp only [Finset.mem_image, Set.Finite.mem_toFinset, LowerSet.mem_facets_iff]
  exact ⟨fun ⟨S, hS, hQ⟩ ↦ ⟨Sᶜ, isFacet_extDisposableComplex_compl_iff.mp (by rwa [compl_compl]),
      hQ⟩, fun ⟨W, hW, hQ⟩ ↦ ⟨Wᶜ, isFacet_extDisposableComplex_compl_iff.mpr hW,
      by rwa [compl_compl]⟩⟩
private lemma exists_extMinSets_subset {ι α β : Type*} [Finite ι] [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)}
    (hY : ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) :
    ∃ W ⊆ Y, W ∈ extMinSets D := by
  obtain ⟨M, hYcM, hMf⟩ := LowerSet.exists_subset_isFacet
    (show Yᶜ ∈ extDisposableComplex D by simpa [extDisposableComplex] using hY)
  exact ⟨Mᶜ, Set.compl_subset_comm.mp hYcM,
    isFacet_extDisposableComplex_compl_iff.mp (by rwa [compl_compl])⟩
/-- `unsignedDataIdeal R D` as the infimum of `map (dropSignsAlgHom R) (coordVarIdeal R W)`. -/
theorem unsignedDataIdeal_eq_inf_map_dropSignsAlgHom (R : Type*) [CommRing R] [IsDomain R]
    {ι α β : Type*} [Finite ι] [LinearOrder α] [LinearOrder β] (D : Set ((ι → α) × β)) :
    unsignedDataIdeal R D = ((extMinSets D).toFinite.toFinset).inf
      (fun W ↦ Ideal.map (dropSignsAlgHom R) (coordVarIdeal R W)) := by
  classical
  have hdecomp := isMinimalPrimaryDecomposition_extendedDataIdeal R D
  refine le_antisymm (Finset.le_inf fun W hW ↦ ?_) ?_
  · rw [← map_dropSignsAlgHom_extendedDataIdeal R D]; refine Ideal.map_mono ?_
    rw [← hdecomp.inf_eq, Finset.inf_image]; exact Finset.inf_le hW
  · have hmon_rhs : IsMonomialIdeal (((extMinSets D).toFinite.toFinset).inf
        (fun W ↦ Ideal.map (dropSignsAlgHom R) (coordVarIdeal R W))) := by
      rw [Finset.inf_eq_iInf]; refine isMonomialIdeal_iInf fun W ↦ isMonomialIdeal_iInf fun _ ↦ ?_
      rw [map_dropSignsAlgHom_coordVarIdeal]; exact isMonomialIdeal_coordVarIdeal R (dropSigns W)
    intro f hf; rw [hmon_rhs.mem_iff] at hf
    rw [(isSquarefreeMonomialIdeal_unsignedDataIdeal R D).isMonomialIdeal.mem_iff]
    intro m hm; have hm_rhs := hf m hm; by_contra hm_not; let U : Set ι := (m.support : Set ι)
    obtain ⟨W, hWsub, hWmin⟩ := exists_extMinSets_subset (D := D)
      (Y := (Sum.elim id id ⁻¹' Uᶜ : Set (ι ⊕ ι))) fun p hp q hq hlt ↦ by
        have hnsub : ¬ ({k : ι | p.1 k ≠ q.1 k} ⊆ U) := fun hsub ↦ hm_not <| by
          have hle : ({k : ι | p.1 k ≠ q.1 k}.toFinite.toFinset.sum fun i ↦ Finsupp.single i 1) ≤
              m := finset_sum_single_one_le_iff.mpr fun k hk ↦ hsub (by simpa using hk)
          obtain ⟨d, hd⟩ := (monomial_one_dvd_iff (R := R)).mpr hle
          rw [hd, ← squarefreeMonomial_eq_monomial]
          exact Ideal.mul_mem_right d _ (Ideal.subset_span ⟨p, hp, q, hq, ne_of_lt hlt, rfl⟩)
        obtain ⟨k, hkne, hkU⟩ := Set.not_subset.mp hnsub
        exact (ne_iff_lt_or_gt.mp hkne).elim
          (fun hklt ↦ ⟨Sum.inl k, hkU, inl_mem_extendedDiffSet_iff.mpr hklt⟩)
          (fun hkgt ↦ ⟨Sum.inr k, hkU, inr_mem_extendedDiffSet_iff.mpr hkgt⟩)
    have hmW : monomial m (1 : R) ∈ Ideal.map (dropSignsAlgHom R) (coordVarIdeal R W) :=
      (Submodule.mem_finsetInf.mp hm_rhs) W ((Set.Finite.mem_toFinset _).mpr hWmin)
    rw [map_dropSignsAlgHom_coordVarIdeal, mem_coordVarIdeal_iff] at hmW
    obtain ⟨_, ⟨w, hwW, rfl⟩, hmi⟩ :=
      hmW m (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
    exact hWsub hwW (Finsupp.mem_support_iff.mpr hmi)
private noncomputable def evalAt {R ι : Type*} [CommRing R] [DecidableEq ι] (k : ι) (a : R) :
    MvPolynomial ι R →ₐ[R] MvPolynomial ι R := aeval (Function.update X k (C a))
private lemma evalAt_C {R ι : Type*} [CommRing R] [DecidableEq ι] (k : ι) (a c : R) :
    evalAt k a (C c) = C c := by simp [evalAt]
private lemma evalAt_X_self {R ι : Type*} [CommRing R] [DecidableEq ι] (k : ι) (a : R) :
    evalAt k a (X k) = C a := by simp [evalAt]
private lemma evalAt_X_of_ne {R ι : Type*} [CommRing R] [DecidableEq ι] {k j : ι} (h : j ≠ k)
    (a : R) : evalAt k a (X j) = X j := by simp [evalAt, h]
private lemma evalAt_evalAt {R ι : Type*} [CommRing R] [DecidableEq ι] (k : ι) (a b : R)
    (g : MvPolynomial ι R) : evalAt k a (evalAt k b g) = evalAt k b g :=
  AlgHom.congr_fun (show (evalAt k a).comp (evalAt k b) = evalAt k b from
    algHom_ext fun j ↦ by by_cases hj : j = k <;> simp [evalAt, hj]) g
private lemma exists_sub_evalAt_eq_mul {R ι : Type*} [CommRing R] [DecidableEq ι] (k : ι) (a : R)
    (g : MvPolynomial ι R) : ∃ q : MvPolynomial ι R, g - evalAt k a g = (X k - C a) * q := by
  let J : Ideal (MvPolynomial ι R) := Ideal.span {X k - C a}
  let π : MvPolynomial ι R →ₐ[R] MvPolynomial ι R ⧸ J := Ideal.Quotient.mkₐ R J
  have hcomp : π.comp (evalAt k a) = π := algHom_ext fun j ↦ by
    simp only [AlgHom.coe_comp, Function.comp_apply]; by_cases hj : j = k
    · subst hj; rw [evalAt_X_self]; symm; rw [← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    · rw [evalAt_X_of_ne hj]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (Ideal.Quotient.mkₐ_eq_mk R J ▸ by
      rw [map_sub, ← AlgHom.comp_apply π (evalAt k a) g, hcomp, sub_self]))
private lemma decomp_at_coord {R ι : Type*} [CommRing R] [DecidableEq ι] (h2 : IsUnit (2 : R))
    (k : ι) (f : MvPolynomial ι R) :
    ∃ q : MvPolynomial ι R, f = C (↑h2.unit⁻¹ : R) * (X k + 1) * evalAt k 1 f -
      C (↑h2.unit⁻¹ : R) * (X k - 1) * evalAt k (-1) f + (X k - 1) * (X k + 1) * q := by
  let u : R := ↑h2.unit⁻¹
  have hCu2 : C u * (2 : MvPolynomial ι R) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, h2.val_inv_mul, map_one]
  let fPos := evalAt k 1 f; let fNeg := evalAt k (-1) f
  let L := C u * (X k + 1) * fPos - C u * (X k - 1) * fNeg
  have hL1 : evalAt k 1 L = fPos := by
    simp only [L, fPos, fNeg, map_sub, map_mul, map_add, map_one, evalAt_C, evalAt_X_self,
      evalAt_evalAt, sub_self, mul_zero, zero_mul, sub_zero]
    rw [one_add_one_eq_two, hCu2, one_mul]
  have hLm1 : evalAt k (-1) L = fNeg := by
    simp only [L, fPos, fNeg, map_sub, map_mul, map_add, map_one, map_neg, evalAt_C, evalAt_X_self,
      evalAt_evalAt]
    rw [neg_add_cancel (1 : MvPolynomial ι R), mul_zero, zero_mul, zero_sub,
      show (-1 : MvPolynomial ι R) - 1 = -2 by ring, mul_neg, neg_mul, neg_neg, hCu2, one_mul]
  obtain ⟨q₁, hq₁⟩ := exists_sub_evalAt_eq_mul k 1 (f - L)
  rw [show evalAt k 1 (f - L) = 0 by rw [map_sub, hL1, sub_self], sub_zero, map_one] at hq₁
  have hq₁_m1 : evalAt k (-1) q₁ = 0 := by
    have hev := congrArg (evalAt k (-1)) hq₁
    rw [map_sub, hLm1, sub_self, map_mul, map_sub, map_one, evalAt_X_self, map_neg, map_one,
      show (-1 : MvPolynomial ι R) - 1 = -2 by ring] at hev
    calc evalAt k (-1) q₁ = ((-C u) * (-2)) * evalAt k (-1) q₁ := by
          rw [show (-C u) * (-2 : MvPolynomial ι R) = C u * 2 by ring, hCu2, one_mul]
      _ = (-C u) * ((-2) * evalAt k (-1) q₁) := mul_assoc _ _ _
      _ = 0 := by rw [← hev, mul_zero]
  obtain ⟨q₂, hq₂⟩ := exists_sub_evalAt_eq_mul k (-1) q₁
  rw [hq₁_m1, sub_zero, map_neg, map_one, sub_neg_eq_add] at hq₂
  exact ⟨q₂, by
    change f = L + (X k - 1) * (X k + 1) * q₂
    nth_rw 1 [← add_sub_cancel L f]; rw [hq₁, hq₂, mul_assoc]⟩
private lemma evalAt_mem_signedCoordIdeal {R ι : Type*} [CommRing R] [DecidableEq ι]
    {W W' : Set (ι ⊕ ι)} {k : ι} {a : R} (hinl : Sum.inl k ∈ W → a = 1)
    (hinr : Sum.inr k ∈ W → a = -1)
    (hother : ∀ j, j ≠ k → (Sum.inl j ∈ W → Sum.inl j ∈ W') ∧ (Sum.inr j ∈ W → Sum.inr j ∈ W'))
    {g : MvPolynomial ι R} (hg : g ∈ signedCoordIdeal R W) :
    evalAt k a g ∈ signedCoordIdeal R W' := by
  refine (show Ideal.map (evalAt k a).toRingHom (signedCoordIdeal R W) ≤ signedCoordIdeal R W' by
    rw [signedCoordIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, rfl⟩ <;> by_cases hjk : j = k
    · subst hjk; change evalAt j a (X j - 1) ∈ _
      rw [map_sub, evalAt_X_self, hinl hj, map_one, map_one, sub_self]; exact Ideal.zero_mem _
    · change evalAt k a (X j - 1) ∈ _; rw [map_sub, evalAt_X_of_ne hjk, map_one]
      exact Ideal.subset_span (.inl ⟨j, (hother j hjk).1 hj, rfl⟩)
    · subst hjk; change evalAt j a (X j + 1) ∈ _
      rw [map_add, evalAt_X_self, hinr hj, map_neg, map_one, map_one, neg_add_cancel]
      exact Ideal.zero_mem _
    · change evalAt k a (X j + 1) ∈ _; rw [map_add, evalAt_X_of_ne hjk, map_one]
      exact Ideal.subset_span (.inr ⟨j, (hother j hjk).2 hj, rfl⟩)) (Ideal.mem_map_of_mem _ hg)
private lemma mul_mem_of_mem_span {A : Type*} [CommSemiring A] {S : Set A} {J : Ideal A} {p : A}
    (hS : ∀ s ∈ S, p * s ∈ J) {g : A} (hg : g ∈ Ideal.span S) : p * g ∈ J := by
  induction hg using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact J.add_mem hx hy
  | smul r _ _ hx => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left r hx
private noncomputable def clausePoly (R : Type*) [CommRing R] {ι : Type*} (c : Finset (ι ⊕ ι)) :
    MvPolynomial ι R := signedEvalAlgHom R (squarefreeMonomial R c)
private noncomputable def clauseIdeal (R : Type*) [CommRing R] {ι : Type*}
    (G : Finset (Finset (ι ⊕ ι))) : Ideal (MvPolynomial ι R) :=
  Ideal.span (clausePoly R '' (G : Set (Finset (ι ⊕ ι))))
private lemma clausePoly_erase_inl (R : Type*) [CommRing R] {ι : Type*} [DecidableEq (ι ⊕ ι)]
    {c : Finset (ι ⊕ ι)} {k : ι} (hk : Sum.inl k ∈ c) :
    (X k - 1) * clausePoly R (c.erase (Sum.inl k)) = clausePoly R c := by
  unfold clausePoly; rw [← signedEvalAlgHom_X_inl R k, ← map_mul,
    ← squarefreeMonomial_insert R (Finset.notMem_erase _ _), Finset.insert_erase hk]
private lemma clausePoly_erase_inr (R : Type*) [CommRing R] {ι : Type*} [DecidableEq (ι ⊕ ι)]
    {c : Finset (ι ⊕ ι)} {k : ι} (hk : Sum.inr k ∈ c) :
    (X k + 1) * clausePoly R (c.erase (Sum.inr k)) = clausePoly R c := by
  unfold clausePoly; rw [← signedEvalAlgHom_X_inr R k, ← map_mul,
    ← squarefreeMonomial_insert R (Finset.notMem_erase _ _), Finset.insert_erase hk]
private lemma clauseIdeal_mul_erase {R ι : Type*} [CommRing R] [DecidableEq (ι ⊕ ι)]
    (G : Finset (Finset (ι ⊕ ι))) (k : ι) :
    (∀ {g}, g ∈ clauseIdeal R ((G.filter fun c ↦ Sum.inl k ∉ c).image fun c ↦ c.erase (Sum.inr k)) →
      (X k + 1) * g ∈ clauseIdeal R G) ∧
    (∀ {g}, g ∈ clauseIdeal R ((G.filter fun c ↦ Sum.inr k ∉ c).image fun c ↦ c.erase (Sum.inl k)) →
      (X k - 1) * g ∈ clauseIdeal R G) ∧
    (∀ {g}, g ∈ clauseIdeal R (G.image fun c ↦ (c.erase (Sum.inl k)).erase (Sum.inr k)) →
      (X k - 1) * (X k + 1) * g ∈ clauseIdeal R G) := by
  refine ⟨fun hg ↦ mul_mem_of_mem_span (by
      rintro _ ⟨d, hd, rfl⟩; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have hcM : clausePoly R c ∈ clauseIdeal R G :=
        Ideal.subset_span ⟨c, (Finset.mem_filter.mp hc).1, rfl⟩
      by_cases hnr : Sum.inr k ∈ c
      · rwa [clausePoly_erase_inr R hnr]
      · rw [Finset.erase_eq_of_notMem hnr]; exact Ideal.mul_mem_left _ _ hcM) hg,
    fun hg ↦ mul_mem_of_mem_span (by
      rintro _ ⟨d, hd, rfl⟩; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have hcM : clausePoly R c ∈ clauseIdeal R G :=
        Ideal.subset_span ⟨c, (Finset.mem_filter.mp hc).1, rfl⟩
      by_cases hnl : Sum.inl k ∈ c
      · rwa [clausePoly_erase_inl R hnl]
      · rw [Finset.erase_eq_of_notMem hnl]; exact Ideal.mul_mem_left _ _ hcM) hg,
    fun hg ↦ mul_mem_of_mem_span (by
      rintro _ ⟨d, hd, rfl⟩; obtain ⟨c, hcG, rfl⟩ := Finset.mem_image.mp hd
      have hcM : clausePoly R c ∈ clauseIdeal R G := Ideal.subset_span ⟨c, hcG, rfl⟩
      rw [mul_assoc]; by_cases hnr : Sum.inr k ∈ c
      · rw [clausePoly_erase_inr R (Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hnr⟩)]
        by_cases hnl : Sum.inl k ∈ c
        · rwa [clausePoly_erase_inl R hnl]
        · rw [Finset.erase_eq_of_notMem hnl]; exact Ideal.mul_mem_left _ _ hcM
      · rw [Finset.erase_eq_of_notMem fun h ↦ hnr (Finset.mem_of_mem_erase h)]
        by_cases hnl : Sum.inl k ∈ c
        · rw [← mul_assoc, mul_comm (X k - 1) (X k + 1), mul_assoc, clausePoly_erase_inl R hnl]
          exact Ideal.mul_mem_left _ _ hcM
        · rw [Finset.erase_eq_of_notMem hnl, ← mul_assoc]; exact Ideal.mul_mem_left _ _ hcM) hg⟩
private lemma mem_clauseIdeal_of_forall_hitting {R ι : Type*} [CommRing R] [IsDomain R]
    (h2 : IsUnit (2 : R)) : ∀ (S : Finset ι) (G : Finset (Finset (ι ⊕ ι))),
      (∀ c ∈ G, ∀ w ∈ c, Sum.elim id id w ∈ S) → ∀ f : MvPolynomial ι R,
        (∀ W : Set (ι ⊕ ι), (∀ c ∈ G, ∃ w ∈ c, w ∈ W) → f ∈ signedCoordIdeal R W) →
        f ∈ clauseIdeal R G := by
  classical
  intro S; induction S using Finset.induction with
  | empty =>
    intro G hGS f hf; by_cases hG : G.Nonempty
    · obtain ⟨c, hcG⟩ := hG
      have hc0 : c = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        Finset.notMem_empty _ (hGS c hcG w hw)
      have hmem : clausePoly R c ∈ clauseIdeal R G := Ideal.subset_span ⟨c, hcG, rfl⟩
      exact (Ideal.eq_top_iff_one _).mpr (by simpa [hc0, clausePoly] using hmem) ▸ Submodule.mem_top
    · rw [Finset.not_nonempty_iff_eq_empty] at hG; subst hG
      have hf0 : f ∈ signedCoordIdeal R (∅ : Set (ι ⊕ ι)) := hf ∅ (by simp)
      rw [signedCoordIdeal_def] at hf0
      simp only [Set.mem_empty_iff_false, Set.ofPred_false, Set.image_empty, Set.union_self,
        Ideal.span_empty, Ideal.mem_bot] at hf0; exact hf0 ▸ Ideal.zero_mem _
  | insert k S' _ ih =>
    intro G hGS f hf
    have hvar_sub {c : Finset (ι ⊕ ι)} {w : ι ⊕ ι} (hcG : c ∈ G) (hwc : w ∈ c)
        (hnl : w ≠ Sum.inl k) (hnr : w ≠ Sum.inr k) : Sum.elim id id w ∈ S' := by
      rcases Finset.mem_insert.mp (hGS c hcG w hwc) with heq | hs'
      · cases w <;> [exact absurd (congrArg Sum.inl heq) hnl;
          exact absurd (congrArg Sum.inr heq) hnr]
      · exact hs'
    let GPos := (G.filter fun c ↦ Sum.inl k ∉ c).image fun c ↦ c.erase (Sum.inr k)
    let GNeg := (G.filter fun c ↦ Sum.inr k ∉ c).image fun c ↦ c.erase (Sum.inl k)
    let G₀ := G.image fun c ↦ (c.erase (Sum.inl k)).erase (Sum.inr k)
    obtain ⟨hmulPos, hmulNeg, hmul₀⟩ := clauseIdeal_mul_erase (R := R) G k
    have hfPos : evalAt k 1 f ∈ clauseIdeal R GPos :=
      ih GPos (fun d hd w hw ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hcG, hnl⟩ := Finset.mem_filter.mp hc; obtain ⟨hnr, hwc⟩ := Finset.mem_erase.mp hw
        exact hvar_sub hcG hwc (fun h ↦ hnl (h ▸ hwc)) hnr) (evalAt k 1 f) fun W' hW' ↦ by
        let W'' : Set (ι ⊕ ι) := W' \ {Sum.inl k, Sum.inr k}
        have hhit : ∀ c ∈ G, ∃ w ∈ c, w ∈ insert (Sum.inl k) W'' := fun c hcG ↦
          if hnl : Sum.inl k ∈ c then ⟨Sum.inl k, hnl, Set.mem_insert _ _⟩ else by
            obtain ⟨w, hwd, hwW'⟩ := hW' _
              (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcG, hnl⟩, rfl⟩)
            obtain ⟨hne_r, hwc⟩ := Finset.mem_erase.mp hwd
            exact ⟨w, hwc, .inr ⟨hwW', by simp [show w ≠ Sum.inl k from fun h ↦ hnl (h ▸ hwc),
              hne_r]⟩⟩
        exact signedCoordIdeal_mono R (Set.sdiff_subset : W'' ⊆ W')
          (evalAt_mem_signedCoordIdeal (W := insert (Sum.inl k) W'') (fun _ ↦ rfl)
            (fun h ↦ h.elim (fun h1 ↦ absurd h1 Sum.inr_ne_inl)
              fun ⟨_, h2'⟩ ↦ absurd (.inr rfl) h2')
            (fun j hj ↦ ⟨fun h ↦ h.resolve_left fun heq ↦ hj (Sum.inl_injective heq),
              fun h ↦ h.resolve_left fun heq ↦ absurd heq Sum.inr_ne_inl⟩) (hf _ hhit))
    have hfNeg : evalAt k (-1) f ∈ clauseIdeal R GNeg :=
      ih GNeg (fun d hd w hw ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hcG, hnr⟩ := Finset.mem_filter.mp hc; obtain ⟨hnl, hwc⟩ := Finset.mem_erase.mp hw
        exact hvar_sub hcG hwc hnl (fun h ↦ hnr (h ▸ hwc))) (evalAt k (-1) f) fun W' hW' ↦ by
        let W'' : Set (ι ⊕ ι) := W' \ {Sum.inl k, Sum.inr k}
        have hhit : ∀ c ∈ G, ∃ w ∈ c, w ∈ insert (Sum.inr k) W'' := fun c hcG ↦
          if hnr : Sum.inr k ∈ c then ⟨Sum.inr k, hnr, Set.mem_insert _ _⟩ else by
            obtain ⟨w, hwd, hwW'⟩ := hW' _
              (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcG, hnr⟩, rfl⟩)
            obtain ⟨hne_l, hwc⟩ := Finset.mem_erase.mp hwd
            exact ⟨w, hwc, .inr ⟨hwW', by simp [hne_l,
              show w ≠ Sum.inr k from fun h ↦ hnr (h ▸ hwc)]⟩⟩
        exact signedCoordIdeal_mono R (Set.sdiff_subset : W'' ⊆ W')
          (evalAt_mem_signedCoordIdeal (W := insert (Sum.inr k) W'')
            (fun h ↦ h.elim (fun h1 ↦ absurd h1 Sum.inl_ne_inr)
              fun ⟨_, h2'⟩ ↦ absurd (.inl rfl) h2') (fun _ ↦ rfl)
            (fun j hj ↦ ⟨fun h ↦ h.resolve_left fun heq ↦ absurd heq Sum.inl_ne_inr,
              fun h ↦ h.resolve_left fun heq ↦ hj (Sum.inr_injective heq)⟩) (hf _ hhit))
    let u : R := ↑h2.unit⁻¹; obtain ⟨q, hfq⟩ := decomp_at_coord h2 k f
    have hL_mem : C u * (X k + 1) * evalAt k 1 f -
        C u * (X k - 1) * evalAt k (-1) f ∈ clauseIdeal R G :=
      (clauseIdeal R G).sub_mem (by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hmulPos hfPos))
        (by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hmulNeg hfNeg))
    have hq_mem : q ∈ clauseIdeal R G₀ :=
      ih G₀ (fun d hd w hw ↦ by
        obtain ⟨c, hcG, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hnr, hw1⟩ := Finset.mem_erase.mp hw; obtain ⟨hnl, hwc⟩ := Finset.mem_erase.mp hw1
        exact hvar_sub hcG hwc hnl hnr) q fun W' hW' ↦ by
        let W'' : Set (ι ⊕ ι) := W' \ {Sum.inl k, Sum.inr k}
        by_cases hcf : IsSignConflictFree W''
        · have hnl_W'' : Sum.inl k ∉ W'' := fun h ↦ h.2 (.inl rfl)
          have hnr_W'' : Sum.inr k ∉ W'' := fun h ↦ h.2 (.inr rfl)
          have hfW'' : f ∈ signedCoordIdeal R W'' := hf W'' fun c hcG ↦ by
            obtain ⟨w, hwd, hwW'⟩ := hW' _ (Finset.mem_image.mpr ⟨c, hcG, rfl⟩)
            obtain ⟨hnr, hw1⟩ := Finset.mem_erase.mp hwd
            obtain ⟨hnl, hwc⟩ := Finset.mem_erase.mp hw1
            exact ⟨w, hwc, ⟨hwW', by simp [hnl, hnr]⟩⟩
          have hev (a : R) : evalAt k a f ∈ signedCoordIdeal R W'' :=
            evalAt_mem_signedCoordIdeal (fun h ↦ absurd h hnl_W'') (fun h ↦ absurd h hnr_W'')
              (fun _ _ ↦ ⟨id, id⟩) hfW''
          have hL : C u * (X k + 1) * evalAt k 1 f - C u * (X k - 1) * evalAt k (-1) f ∈
              signedCoordIdeal R W'' := (signedCoordIdeal R W'').sub_mem
            ((signedCoordIdeal R W'').mul_mem_left (C u * (X k + 1)) (hev 1))
            ((signedCoordIdeal R W'').mul_mem_left (C u * (X k - 1)) (hev (-1)))
          have hprod_mem : (X k - 1) * ((X k + 1) * q) ∈ signedCoordIdeal R W'' := by
            have hsub := (signedCoordIdeal R W'').sub_mem hfW'' hL
            rwa [show f - (C u * (X k + 1) * evalAt k 1 f - C u * (X k - 1) * evalAt k (-1) f) =
              (X k - 1) * ((X k + 1) * q) by dsimp only [u]; nth_rw 1 [hfq]; ring] at hsub
          have hpW'' := isPrime_signedCoordIdeal R hcf
          have hqp : (X k + 1) * q ∈ signedCoordIdeal R W'' :=
            (hpW''.mem_or_mem hprod_mem).resolve_left
              fun h ↦ hnl_W'' ((X_signed_mem_signedCoordIdeal_iff R h2 hcf).1.mp h)
          exact signedCoordIdeal_mono R Set.sdiff_subset ((hpW''.mem_or_mem hqp).resolve_left
            fun h ↦ hnr_W'' ((X_signed_mem_signedCoordIdeal_iff R h2 hcf).2.mp h))
        · exact signedCoordIdeal_mono R Set.sdiff_subset
            (signedCoordIdeal_eq_top_of_not_isSignConflictFree R h2 hcf ▸ Submodule.mem_top)
    rw [hfq]; exact (clauseIdeal R G).add_mem hL_mem (hmul₀ hq_mem)
/-- `signedDataIdeal R D` as the infimum of `map (signedEvalAlgHom R) (coordVarIdeal R W)`. -/
theorem signedDataIdeal_eq_inf_map_signedEvalAlgHom (R : Type*) [CommRing R] [IsDomain R]
    (h2 : IsUnit (2 : R)) {ι α β : Type*} [Finite ι] [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) : signedDataIdeal R D = ((extMinSets D).toFinite.toFinset).inf
      (fun W ↦ Ideal.map (signedEvalAlgHom R) (coordVarIdeal R W)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hdecomp := isMinimalPrimaryDecomposition_extendedDataIdeal R D
  refine le_antisymm (Finset.le_inf fun W hW ↦ ?_) ?_
  · rw [← map_signedEvalAlgHom_extendedDataIdeal R D]; refine Ideal.map_mono ?_
    rw [← hdecomp.inf_eq, Finset.inf_image]; exact Finset.inf_le hW
  · let G : Finset (Finset (ι ⊕ ι)) := {c | ∃ p ∈ D, ∃ q ∈ D, p.2 < q.2 ∧
      c = (extendedDiffSet p.1 q.1).toFinite.toFinset}.toFinite.toFinset
    have hG_ideal : clauseIdeal R G = signedDataIdeal R D := by
      unfold clauseIdeal clausePoly; rw [signedDataIdeal_def]; congr 1; ext m
      simp only [Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset, G, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩, hm⟩ ↦
          ⟨p, hp, q, hq, hlt, hm.symm.trans (signedEvalAlgHom_extendedMonomial R p.1 q.1)⟩,
        fun ⟨p, hp, q, hq, hlt, hm⟩ ↦ ⟨_, ⟨p, hp, q, hq, hlt, rfl⟩,
          (signedEvalAlgHom_extendedMonomial R p.1 q.1).trans hm.symm⟩⟩
    intro f hf; rw [← hG_ideal]
    refine mem_clauseIdeal_of_forall_hitting h2 Finset.univ G (fun _ _ _ _ ↦ Finset.mem_univ _) f
      fun W hW ↦ ?_
    obtain ⟨W₀, hW₀W, hW₀min⟩ := exists_extMinSets_subset
      (D := D) fun p hp q hq hlt ↦ by
        obtain ⟨w, hwc, hwW⟩ := hW _ ((Set.Finite.mem_toFinset _).mpr ⟨p, hp, q, hq, hlt, rfl⟩)
        exact ⟨w, hwW, by simpa using hwc⟩
    have hfW₀ : f ∈ Ideal.map (signedEvalAlgHom R) (coordVarIdeal R W₀) :=
      (Submodule.mem_finsetInf.mp hf) W₀ ((Set.Finite.mem_toFinset _).mpr hW₀min)
    rw [map_signedEvalAlgHom_coordVarIdeal] at hfW₀; exact signedCoordIdeal_mono R hW₀W hfW₀
/-- Any minimal primary decomposition of $I^{\mathrm{ext}}$ maps via `dropSignsAlgHom` to $I$. -/
theorem unsignedDataIdeal_eq_inf_of_isMinimalPrimaryDecomposition_extendedDataIdeal
    {R ι α β : Type*} [CommRing R] [IsDomain R] [Finite ι] [LinearOrder α] [LinearOrder β]
    {D : Set ((ι → α) × β)} {t : Finset (Ideal (MvPolynomial (ι ⊕ ι) R))}
    (ht : (extendedDataIdeal R D).IsMinimalPrimaryDecomposition t) :
    unsignedDataIdeal R D = t.inf (Ideal.map (dropSignsAlgHom R)) ∧
      ∀ P ∈ t, (Ideal.map (dropSignsAlgHom R) P).IsPrime := by
  classical
  rw [eq_of_isMinimalPrimaryDecomposition_extendedDataIdeal ht, Finset.inf_image]
  refine ⟨unsignedDataIdeal_eq_inf_map_dropSignsAlgHom R D, fun P hP ↦ ?_⟩
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hP
  rw [map_dropSignsAlgHom_coordVarIdeal]; exact isPrime_coordVarIdeal R (dropSigns W)
/-- Extending any minimal primary decomposition $t$ of `extendedDataIdeal R D` along
`signedEvalAlgHom R` intersects to `signedDataIdeal R D` with prime or $\top$ factors. -/
theorem signedDataIdeal_eq_inf_of_isMinimalPrimaryDecomposition_extendedDataIdeal
    {R ι α β : Type*} [CommRing R] [IsDomain R] (h2 : IsUnit (2 : R)) [Finite ι] [Preorder α]
    [Preorder β] {D : Set ((ι → α) × β)} {t : Finset (Ideal (MvPolynomial (ι ⊕ ι) R))}
    (ht : (extendedDataIdeal R D).IsMinimalPrimaryDecomposition t) :
    signedDataIdeal R D = t.inf (Ideal.map (signedEvalAlgHom R)) ∧
      ∀ P ∈ t, (Ideal.map (signedEvalAlgHom R) P).IsPrime ∨
        Ideal.map (signedEvalAlgHom R) P = ⊤ := by
  classical
  rw [eq_of_isMinimalPrimaryDecomposition_extendedDataIdeal ht, Finset.inf_image]
  refine ⟨signedDataIdeal_eq_inf_map_signedEvalAlgHom R h2 D, fun P hP ↦ ?_⟩
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hP; rw [map_signedEvalAlgHom_coordVarIdeal]
  exact if hcf : IsSignConflictFree W then .inl (isPrime_signedCoordIdeal R hcf)
    else .inr (signedCoordIdeal_eq_top_of_not_isSignConflictFree R h2 hcf)
/-- `signedMinSets D` equals the sign-conflict-free subset of `extMinSets D`. -/
theorem signedMinSets_eq_sep_extMinSets {ι α : Type*} [Finite ι] [LinearOrder α] [Finite α]
    [Nonempty α] (D : Set ((ι → α) × α)) :
    signedMinSets D = {W ∈ extMinSets D | IsSignConflictFree W} := by
  have hhit_iff (Y : Set (ι ⊕ ι)) :
      (∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 →
        ∃ i : ι, (Sum.inl i ∈ Y ∧ p.1 i < q.1 i) ∨ (Sum.inr i ∈ Y ∧ q.1 i < p.1 i)) ↔
      (∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 → ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) :=
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by
      simp [Sum.exists, exists_or]
  ext W; change IsSignedMinSet D W ↔ W ∈ extMinSets D ∧ IsSignConflictFree W
  rw [isSignedMinSet_iff, mem_extMinSets_iff]; refine ⟨fun hW ↦ ?_, fun ⟨hWext, hcf⟩ ↦ ?_⟩
  · have hcf : IsSignConflictFree W := IsSignedMinSet.isSignConflictFree hW
    exact ⟨⟨(hhit_iff W).mp (hcf.isSignedFeasible_iff_hitting.mp hW.prop), fun Y hY hYW ↦
      hW.2 ((hcf.mono hYW).isSignedFeasible_iff_hitting.mpr ((hhit_iff Y).mpr hY)) hYW⟩, hcf⟩
  · refine ⟨hcf.isSignedFeasible_iff_hitting.mpr ((hhit_iff W).mpr hWext.prop), fun Y hY hYW ↦ ?_⟩
    obtain ⟨W', hW'Y, _, hW'hit⟩ := isSignedFeasible_iff_exists_conflictFree_hitting.mp hY
    exact (hWext.2 ((hhit_iff W').mp hW'hit) (hW'Y.trans hYW)).trans hW'Y
/-- `unsignedMinSets D` consists of the inclusion-minimal `dropSigns W` for `W ∈ extMinSets D`. -/
theorem unsignedMinSets_eq_minimal_dropSigns_extMinSets {ι α β : Type*} [Finite ι] [LinearOrder α]
    [LinearOrder β] [Nonempty β] (D : Set ((ι → α) × β)) :
    unsignedMinSets D = {U : Set ι | Minimal (fun Y ↦ ∃ W ∈ extMinSets D, dropSigns W = Y) U} := by
  let P : Set ι → Prop := fun Y ↦ ∃ W ∈ extMinSets D, dropSigns W = Y
  have hP_imp : ∀ Y, P Y → IsUnsignedFeasible D Y := by
    rintro _ ⟨W, hW, rfl⟩
    have hstep {s₁ s₂ : ι → α} (h : ∃ w ∈ W, w ∈ extendedDiffSet s₁ s₂) :
        ∃ k ∈ dropSigns W, s₁ k ≠ s₂ k := by
      obtain ⟨k | k, hwW, hdiff⟩ := h
      · exact ⟨k, mem_dropSigns_iff.mpr (.inl hwW), ne_of_lt (inl_mem_extendedDiffSet_iff.mp hdiff)⟩
      · exact ⟨k, mem_dropSigns_iff.mpr (.inr hwW), ne_of_gt (inr_mem_extendedDiffSet_iff.mp hdiff)⟩
    rw [mem_extMinSets_iff] at hW; rw [isUnsignedFeasible_iff_hitting]; intro p hp q hq hne
    exact (ne_iff_lt_or_gt.mp hne).elim (fun hlt ↦ hstep (hW.prop p hp q hq hlt)) fun hgt ↦
      let ⟨k, hk, hne'⟩ := hstep (hW.prop q hq p hp hgt); ⟨k, hk, hne'.symm⟩
  have hex_P : ∀ Y, IsUnsignedFeasible D Y → ∃ Y' ⊆ Y, P Y' := fun Y hY ↦ by
    rw [isUnsignedFeasible_iff_hitting] at hY
    obtain ⟨W, hWsub, hWmin⟩ := exists_extMinSets_subset
      (Y := (Sum.elim id id ⁻¹' Y : Set (ι ⊕ ι))) fun p hp q hq hlt ↦
        let ⟨k, hkY, hkne⟩ := hY p hp q hq (ne_of_lt hlt)
        (ne_iff_lt_or_gt.mp hkne).elim
          (fun hklt ↦ ⟨Sum.inl k, hkY, inl_mem_extendedDiffSet_iff.mpr hklt⟩)
          (fun hkgt ↦ ⟨Sum.inr k, hkY, inr_mem_extendedDiffSet_iff.mpr hkgt⟩)
    exact ⟨dropSigns W, by rintro _ ⟨w, hwW, rfl⟩; exact hWsub hwW, W, hWmin, rfl⟩
  ext U; simp only [mem_unsignedMinSets_iff, isUnsignedMinSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hU ↦ ?_, fun hU ↦ ⟨hP_imp U hU.prop, fun V hV hVU ↦
    let ⟨V', hV'V, hPV'⟩ := hex_P V hV; (hU.2 hPV' (hV'V.trans hVU)).trans hV'V⟩⟩
  obtain ⟨Y', hY'U, hPY'⟩ := hex_P U hU.prop
  exact ⟨Set.Subset.antisymm hY'U (hU.2 (hP_imp Y' hPY') hY'U) ▸ hPY',
    fun V hPV hVU ↦ hU.2 (hP_imp V hPV) hVU⟩
/-- Minimal primary decomposition of `signedDataIdeal R D` over `W ∈ signedMinSets D`. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal (R : Type*) [CommRing R] [IsDomain R]
    (h2 : IsUnit (2 : R)) {ι α : Type*} [Finite ι] [LinearOrder α] [Finite α] [Nonempty α]
    (D : Set ((ι → α) × α)) : (signedDataIdeal R D).IsMinimalPrimaryDecomposition
      ((signedMinSets D).toFinite.toFinset.image (signedCoordIdeal R)) := by
  classical
  set s : Finset (Set (ι ⊕ ι)) := (signedMinSets D).toFinite.toFinset
  have hcf_of {W} (hW : W ∈ s) : IsSignConflictFree W :=
    IsSignedMinSet.isSignConflictFree (by simpa [s] using hW)
  have hinj : Set.InjOn (signedCoordIdeal R) (s : Set (Set (ι ⊕ ι))) := fun _ hW₁ _ hW₂ heq ↦
    injOn_signedCoordIdeal_isSignConflictFree R h2 (hcf_of hW₁) (hcf_of hW₂) heq
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.inf_image, signedDataIdeal_eq_inf_map_signedEvalAlgHom R h2 D,
      show s = (extMinSets D).toFinite.toFinset.filter IsSignConflictFree by
        ext W; simp [s, signedMinSets_eq_sep_extMinSets D]]
    refine le_antisymm (Finset.le_inf fun W hW ↦ ?_) (Finset.le_inf fun W hW ↦ ?_)
    · rw [map_signedEvalAlgHom_coordVarIdeal]; by_cases hcf : IsSignConflictFree W
      · exact Finset.inf_le (Finset.mem_filter.mpr ⟨hW, hcf⟩)
      · rw [signedCoordIdeal_eq_top_of_not_isSignConflictFree R h2 hcf]; exact le_top
    · refine (Finset.inf_le (Finset.mem_filter.mp hW).1).trans ?_
      rw [map_signedEvalAlgHom_coordVarIdeal]; exact le_rfl
  · intro Q hQ; obtain ⟨W, hWs, rfl⟩ := Finset.mem_image.mp hQ
    exact (isPrime_signedCoordIdeal R (hcf_of hWs)).isPrimary
  · intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
    obtain ⟨W₁, hW₁s, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨W₂, hW₂s, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    rw [(isPrime_signedCoordIdeal R (hcf_of hW₁s)).radical,
      (isPrime_signedCoordIdeal R (hcf_of hW₂s)).radical] at hrad; exact hne hrad
  · intro Q hQ hle; obtain ⟨W₀, hW₀s, rfl⟩ := Finset.mem_image.mp hQ
    have hW₀min : IsSignedMinSet D W₀ := by simpa [s] using hW₀s
    have herase : (s.image (signedCoordIdeal R)).erase (signedCoordIdeal R W₀) =
        (s.erase W₀).image (signedCoordIdeal R) := by
      ext P; simp only [Finset.mem_erase, Finset.mem_image]
      exact ⟨fun ⟨hne, W, hWs, hPW⟩ ↦ ⟨W, ⟨fun hWW₀ ↦ hne (hPW.symm ▸ hWW₀ ▸ rfl), hWs⟩, hPW⟩,
        fun ⟨W, ⟨hWW₀, hWs⟩, hPW⟩ ↦ ⟨fun hP ↦ hWW₀ (hinj (Finset.mem_coe.mpr hWs)
          (Finset.mem_coe.mpr hW₀s) (hPW.trans hP)), W, hWs, hPW⟩⟩
    rw [herase, Finset.inf_image] at hle
    obtain ⟨W₁, hW₁e, hW₁le⟩ :=
      exists_mem_of_finset_inf_le_isPrime (isPrime_signedCoordIdeal R (hcf_of hW₀s)) hle
    obtain ⟨hW₁ne, hW₁s⟩ := Finset.mem_erase.mp hW₁e
    have hW₁min : IsSignedMinSet D W₁ := by simpa [s] using hW₁s
    have hsub : W₁ ⊆ W₀ := (signedCoordIdeal_le_iff_of_isSignConflictFree R h2 (hcf_of hW₀s)).mp
      hW₁le
    exact hW₁ne (Set.Subset.antisymm hsub (hW₀min.2 hW₁min.prop hsub))
/-- Field specialization of `isMinimalPrimaryDecomposition_signedDataIdeal` when `(2 : K) ≠ 0`. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal_field (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) {ι α : Type*} [Finite ι] [LinearOrder α] [Finite α] [Nonempty α]
    (D : Set ((ι → α) × α)) :
    (signedDataIdeal K D).IsMinimalPrimaryDecomposition
      ((signedMinSets D).toFinite.toFinset.image (signedCoordIdeal K)) :=
  isMinimalPrimaryDecomposition_signedDataIdeal K h2.isUnit D
/-- The number of unsigned min-sets of $\mathcal{D}$ is at most `(extMinSets D).ncard`. -/
theorem ncard_unsignedMinSets_le_ncard_extMinSets {ι α β : Type*} [Finite ι] [LinearOrder α]
    [LinearOrder β] [Nonempty β] (D : Set ((ι → α) × β)) :
    (unsignedMinSets D).ncard ≤ (extMinSets D).ncard := by
  have hsub : unsignedMinSets D ⊆ dropSigns '' extMinSets D := by
    rw [unsignedMinSets_eq_minimal_dropSigns_extMinSets D]; exact fun _ hU ↦ hU.prop
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
/-- The number of signed min-sets of $\mathcal{D}$ is at most `(extMinSets D).ncard`. -/
theorem ncard_signedMinSets_le_ncard_extMinSets {ι α : Type*} [Finite ι] [LinearOrder α]
    [Finite α] [Nonempty α] (D : Set ((ι → α) × α)) :
    (signedMinSets D).ncard ≤ (extMinSets D).ncard := by
  rw [signedMinSets_eq_sep_extMinSets D]
  exact Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)
/-- A minimal primary decomposition $t$ of $I^{\mathrm{ext}}$ bounds min-set counts by `t.card`. -/
theorem ncard_minSets_le_card_of_isMinimalPrimaryDecomposition_extendedDataIdeal {R ι α : Type*}
    [CommRing R] [IsDomain R] [Finite ι] [LinearOrder α] [Finite α] [Nonempty α]
    {D : Set ((ι → α) × α)} {t : Finset (Ideal (MvPolynomial (ι ⊕ ι) R))}
    (ht : (extendedDataIdeal R D).IsMinimalPrimaryDecomposition t) :
    (unsignedMinSets D).ncard ≤ t.card ∧ (signedMinSets D).ncard ≤ t.card := by
  classical
  rw [eq_of_isMinimalPrimaryDecomposition_extendedDataIdeal ht,
    Finset.card_image_of_injective _ (coordVarIdeal_injective R),
    show (extMinSets D).toFinite.toFinset.card = (extMinSets D).ncard by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
  exact ⟨ncard_unsignedMinSets_le_ncard_extMinSets D, ncard_signedMinSets_le_ncard_extMinSets D⟩
end ExtendedAndSignedDataIdeals

section Table1Benchmarks
/-- Four-point dataset over $\mathrm{Fin}(4)$: $(0, 2, 1) \mapsto 0$, $(1, 0, 3) \mapsto 0$,
$(3, 0, 3) \mapsto 2$, and $(2, 3, 0) \mapsto 3$. -/
def table1Data : Set ((Fin 3 → Fin 4) × Fin 4) :=
  {(![0, 2, 1], 0), (![1, 0, 3], 0), (![3, 0, 3], 2), (![2, 3, 0], 3)}
lemma table1Data_def :
    table1Data = {(![0, 2, 1], 0), (![1, 0, 3], 0), (![3, 0, 3], 2), (![2, 3, 0], 3)} := rfl
@[simp, grind =] lemma mem_table1Data_iff {p : (Fin 3 → Fin 4) × Fin 4} : p ∈ table1Data ↔
    p = (![0, 2, 1], 0) ∨ p = (![1, 0, 3], 0) ∨ p = (![3, 0, 3], 2) ∨ p = (![2, 3, 0], 3) := by
  simp [table1Data_def]
private lemma table1_hitting_ext_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    (∀ p ∈ table1Data, ∀ q ∈ table1Data, p.2 < q.2 → ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) ↔
      Sum.inl 0 ∈ Y ∧ (Sum.inr 0 ∈ Y ∨ Sum.inl 1 ∈ Y ∨ Sum.inr 2 ∈ Y) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hl0, h34⟩ p hp q hq hlt ↦ ?_⟩
  · obtain ⟨k | k, hwY, hdiff⟩ :=
      h (![1, 0, 3], 0) (by simp) (![3, 0, 3], 2) (by simp) (by decide) <;> fin_cases k
    exacts [hwY, by simp at hdiff, by simp at hdiff, by simp at hdiff, by simp at hdiff,
      by simp at hdiff]
  · obtain ⟨k | k, hwY, hdiff⟩ :=
      h (![3, 0, 3], 2) (by simp) (![2, 3, 0], 3) (by simp) (by decide) <;> fin_cases k
    exacts [by simp at hdiff, .inr (.inl hwY), by simp at hdiff, .inl hwY, by simp at hdiff,
      .inr (.inr hwY)]
  · rw [mem_table1Data_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    exacts [⟨Sum.inl 0, hl0, by simp⟩, ⟨Sum.inl 0, hl0, by simp⟩, ⟨Sum.inl 0, hl0, by simp⟩,
      ⟨Sum.inl 0, hl0, by simp⟩, h34.elim (fun hr0 ↦ ⟨Sum.inr 0, hr0, by simp⟩) fun h ↦
        h.elim (fun hl1 ↦ ⟨Sum.inl 1, hl1, by simp⟩) fun hr2 ↦ ⟨Sum.inr 2, hr2, by simp⟩]
/-- `extMinSets table1Data = {{inl 0, inr 0}, {inl 0, inl 1}, {inl 0, inr 2}}`. -/
theorem extMinSets_table1Data : extMinSets table1Data =
    {{Sum.inl 0, Sum.inr 0}, {Sum.inl 0, Sum.inl 1}, {Sum.inl 0, Sum.inr 2}} := by
  ext W; rw [mem_extMinSets_iff, minimal_iff]
  simp only [table1_hitting_ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hl0, h34⟩, hmin⟩ ↦ ?_, ?_⟩
  · rcases h34 with hr0 | hl1 | hr2
    · exact .inl (hmin ⟨by simp, .inl (by simp)⟩ (by rintro w (rfl | rfl); exacts [hl0, hr0]))
    · exact .inr (.inl (hmin ⟨by simp, .inr (.inl (by simp))⟩
        (by rintro w (rfl | rfl); exacts [hl0, hl1])))
    · exact .inr (.inr (hmin ⟨by simp, .inr (.inr (by simp))⟩
        (by rintro w (rfl | rfl); exacts [hl0, hr2])))
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨by simp, .inl (by simp)⟩, fun Y ⟨hl0, h34⟩ hYW ↦ Set.Subset.antisymm ?_ hYW⟩
      rintro w (rfl | rfl); exacts [hl0, h34.elim id fun h ↦
        h.elim (fun hl1 ↦ absurd (hYW hl1) (by simp)) fun hr2 ↦ absurd (hYW hr2) (by simp)]
    · refine ⟨⟨by simp, .inr (.inl (by simp))⟩, fun Y ⟨hl0, h34⟩ hYW ↦ Set.Subset.antisymm ?_ hYW⟩
      rintro w (rfl | rfl); exacts [hl0, h34.elim (fun hr0 ↦ absurd (hYW hr0) (by simp)) fun h ↦
        h.elim id fun hr2 ↦ absurd (hYW hr2) (by simp)]
    · refine ⟨⟨by simp, .inr (.inr (by simp))⟩, fun Y ⟨hl0, h34⟩ hYW ↦ Set.Subset.antisymm ?_ hYW⟩
      rintro w (rfl | rfl); exacts [hl0, h34.elim (fun hr0 ↦ absurd (hYW hr0) (by simp)) fun h ↦
        h.elim (fun hl1 ↦ absurd (hYW hl1) (by decide)) id]
/-- `table1Data` has the unique unsigned min-set $\{0\}$. -/
theorem unsignedMinSets_table1Data : unsignedMinSets table1Data = {{0}} := by
  have hd0 : dropSigns ({Sum.inl 0, Sum.inr 0} : Set (Fin 3 ⊕ Fin 3)) = {0} := by ext k; simp
  have hd1 : dropSigns ({Sum.inl 0, Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) = {0, 1} := by ext k; simp
  have hd2 : dropSigns ({Sum.inl 0, Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) = {0, 2} := by ext k; simp
  rw [unsignedMinSets_eq_minimal_dropSigns_extMinSets table1Data]
  ext U; rw [Set.mem_ofPred_eq, minimal_iff, Set.mem_singleton_iff]
  simp only [extMinSets_table1Data, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨W, hW, hWU⟩, hmin⟩ ↦ ?_, fun hU ↦ ?_⟩
  · subst hWU; refine hmin ⟨{Sum.inl 0, Sum.inr 0}, .inl rfl, hd0⟩ ?_
    rcases hW with rfl | rfl | rfl <;> simp [hd0, hd1, hd2]
  · subst hU; refine ⟨⟨{Sum.inl 0, Sum.inr 0}, .inl rfl, hd0⟩, ?_⟩
    rintro V ⟨W, rfl | rfl | rfl, rfl⟩ hsub
    exacts [hd0.symm,
      absurd (hsub (by rw [hd1]; simp : (1 : Fin 3) ∈ dropSigns {Sum.inl 0, Sum.inl 1}))
        (by decide),
      absurd (hsub (by rw [hd2]; simp : (2 : Fin 3) ∈ dropSigns {Sum.inl 0, Sum.inr 2}))
        (by decide)]
/-- Over an integral domain $R$, `unsignedDataIdeal R table1Data = coordVarIdeal R {0}`. -/
theorem unsignedDataIdeal_table1Data (R : Type*) [CommRing R] [IsDomain R] :
    unsignedDataIdeal R table1Data = coordVarIdeal R {0} := by
  have hdecomp := isMinimalPrimaryDecomposition_unsignedDataIdeal R table1Data
  have himg : (unsignedMinSets table1Data).toFinite.toFinset.image (coordVarIdeal R) =
      {coordVarIdeal R {0}} := by ext Q; simp [unsignedMinSets_table1Data]
  rw [himg] at hdecomp; simpa using hdecomp.inf_eq.symm
/-- Signed min-sets of `table1Data`: $\{x_0, \overline{x_2}\}$ and $\{x_0, x_1\}$. -/
theorem signedMinSets_table1Data :
    signedMinSets table1Data = {{Sum.inl 0, Sum.inr 2}, {Sum.inl 0, Sum.inl 1}} := by
  rw [signedMinSets_eq_sep_extMinSets table1Data, extMinSets_table1Data]
  have hncf0 : ¬ IsSignConflictFree ({Sum.inl 0, Sum.inr 0} : Set (Fin 3 ⊕ Fin 3)) :=
    fun h ↦ h 0 ⟨by simp, by simp⟩
  have hcf1 : IsSignConflictFree ({Sum.inl 0, Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) := by
    intro k ⟨hl, hr⟩; fin_cases k <;> simp at hl hr
  have hcf2 : IsSignConflictFree ({Sum.inl 0, Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) := by
    intro k ⟨hl, hr⟩; fin_cases k <;> simp at hl hr
  ext W; change (W ∈ ({{Sum.inl 0, Sum.inr 0}, {Sum.inl 0, Sum.inl 1},
    {Sum.inl 0, Sum.inr 2}} : Set _) ∧ IsSignConflictFree W) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hW, hcf⟩ ↦ hW.elim (fun h0 ↦ absurd (h0 ▸ hcf) hncf0)
      (fun h12 ↦ h12.elim (fun h1 ↦ .inr h1) (fun h2 ↦ .inl h2)),
    fun h ↦ h.elim (fun h2 ↦ ⟨.inr (.inr h2), h2 ▸ hcf2⟩) (fun h1 ↦ ⟨.inr (.inl h1), h1 ▸ hcf1⟩)⟩
/-- Minimal primary decomposition of `signedDataIdeal K table1Data` when `(2 : K) ≠ 0`. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal_table1Data (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) : (signedDataIdeal K table1Data).IsMinimalPrimaryDecomposition
      {signedCoordIdeal K {Sum.inl 0, Sum.inr 2}, signedCoordIdeal K {Sum.inl 0, Sum.inl 1}} := by
  classical
  convert isMinimalPrimaryDecomposition_signedDataIdeal_field K h2 table1Data using 1
  ext Q; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Set.Finite.mem_toFinset, signedMinSets_table1Data, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨{Sum.inl 0, Sum.inr 2}, .inl rfl, h1.symm⟩)
      (fun h2' ↦ ⟨{Sum.inl 0, Sum.inl 1}, .inr rfl, h2'.symm⟩),
    fun ⟨W, hW, hQ⟩ ↦ hW.elim (fun h1 ↦ .inl (hQ.symm.trans (h1 ▸ rfl)))
      (fun h2' ↦ .inr (hQ.symm.trans (h2' ▸ rfl)))⟩
/-- When `(2 : K) ≠ 0`, `signedDataIdeal K table1Data` equals the infimum of its two primes. -/
theorem signedDataIdeal_table1Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    signedDataIdeal K table1Data =
      signedCoordIdeal K {Sum.inl 0, Sum.inr 2} ⊓ signedCoordIdeal K {Sum.inl 0, Sum.inl 1} := by
  classical
  simpa [Finset.inf_insert, Finset.inf_singleton] using
    (isMinimalPrimaryDecomposition_signedDataIdeal_table1Data K h2).inf_eq.symm
end Table1Benchmarks

end Papers.arxiv_2212_05348
