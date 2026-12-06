module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themba Dube, Amartya Goswami, "Ideal
   spaces: An extension of structure spaces of rings", arXiv:2203.09586v2,
   https://arxiv.org/abs/2203.09586, DOI: https://doi.org/10.1142/s0219498823502456. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09586.HullKernel

import Mathlib.Data.Nat.Prime.Int

/-!
# Canonical Continuous Maps and Homeomorphisms Between Ideal Spaces

Formalizes (inside `namespace Papers.arxiv_2203_09586`, under standard Lean axioms)
Subsection 3.1 of *Ideal spaces: An extension of structure spaces of rings* by
Themba Dube and Amartya Goswami (`arXiv:2203.09586v2`, `hull-kernel.tex`),
covering the contraction-ideal property, induced contraction maps on ideal spaces, continuity,
surjective ring homomorphisms and quotient rings, density of the image of the contraction map, and
localization at a multiplicative submonoid, together with sharp repairs and counterexamples for
three statement discrepancies in the source.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2203_09586` under `IdealSpace`:

- **Contraction-ideal property & induced map**: `IdealSpace.HasContractionProperty`,
  `IdealSpace.IsContractionSpectrum`, `IdealSpace.hasContractionProperty_primeIdeals`,
  `IdealSpace.hasContractionProperty_primaryIdeals`,
  `IdealSpace.hasContractionProperty_properIdeals`,
  `IdealSpace.hasContractionProperty_radicalIdeals`,
  `IdealSpace.hasContractionProperty_maximalIdeals_of_surjective`,
  `IdealSpace.not_hasContractionProperty_maximalIdeals_int_rat`,
  `IdealSpace.comap`, `IdealSpace.preimage_comap_hull`, `IdealSpace.continuous_comap`,
  `IdealSpace.comapPrimeSpectrum_eq`.
- **Surjective ring homomorphisms & quotients**: `IdealSpace.range_comap_subset_hull_ker`,
  `IdealSpace.comap_injective_of_surjective`,
  `IdealSpace.range_comap_eq_hull_ker_of_surjective`,
  `IdealSpace.image_comap_hull_of_surjective`,
  `IdealSpace.isClosedMap_comap_of_surjective`,
  `IdealSpace.isClosedEmbedding_comap_of_surjective`,
  `IdealSpace.homeomorphHullKerOfSurjective`,
  `IdealSpace.homeomorphHullQuotient`,
  `IdealSpace.homeomorphHullQuotientPrimeIdeals`,
  `IdealSpace.homeomorphHullQuotientProperIdeals`,
  `IdealSpace.homeomorphHullQuotientRadicalIdeals`,
  `IdealSpace.homeomorphHullQuotientMaximalIdeals`,
  `IdealSpace.homeomorphHullQuotientPrimaryIdeals`,
  `IdealSpace.homeomorphPrimeSpectrumQuotientNilradical`,
  `IdealSpace.squareZeroContainingIdeals`,
  `IdealSpace.isContractionSpectrum_squareZeroContainingIdeals`,
  `IdealSpace.not_surjective_comap_hull_ker_squareZeroContainingIdeals_zmod4`,
  `IdealSpace.not_nonempty_homeomorph_hull_ker_squareZeroContainingIdeals_zmod4`.
- **Density of the image of `comap`**: `IdealSpace.ker_le_kernel_univ_of_denseRange`,
  `IdealSpace.closure_range_comap_subset_hull_ker`,
  `IdealSpace.denseRange_comap_iff_of_closure_range_eq_hull_ker`,
  `IdealSpace.denseRange_comap_primeIdeals_iff`,
  `IdealSpace.denseRange_comap_primeIdeals_iff_ker_le_nilradical`,
  `IdealSpace.denseRange_comap_properIdeals_iff`,
  `IdealSpace.twoContainingPrimeIdeals`,
  `IdealSpace.isContractionSpectrum_twoContainingPrimeIdeals`,
  `IdealSpace.not_denseRange_comap_of_ker_le_kernel_univ`.
- **Localization of ideal spaces**: `IdealSpace.disjointSubmonoid`,
  `IdealSpace.comap_localization_mem_disjointSubmonoid`,
  `IdealSpace.comap_localization_injective`,
  `IdealSpace.comapLocalization`, `IdealSpace.continuous_comapLocalization`,
  `IdealSpace.comapLocalization_injective`,
  `IdealSpace.IsLocalizationCompatible`,
  `IdealSpace.isClosedMap_comapLocalization_of_compatible`,
  `IdealSpace.isClosedEmbedding_comapLocalization_of_compatible`,
  `IdealSpace.isLocalizationCompatible_primeIdeals`,
  `IdealSpace.isLocalizationCompatible_primaryIdeals`,
  `IdealSpace.homeomorphLocalizationOfCompatible`,
  `IdealSpace.homeomorphLocalizationPrimeIdeals`,
  `IdealSpace.homeomorphLocalizationPrimaryIdeals`,
  `IdealSpace.not_surjective_comap_localization_properIdeals_int`,
  `IdealSpace.not_surjective_comap_localization_radicalIdeals_int`,
  `IdealSpace.not_isClosedMap_comapLocalization_properIdeals_int`,
  `IdealSpace.not_isClosedMap_comapLocalization_radicalIdeals_int`,
  `IdealSpace.not_exists_isClosedMap_continuous_injective_localization_radicalIdeals_int`,
  `IdealSpace.not_nonempty_homeomorph_localization_properIdeals_zmod6`.

## Source correspondence

- Subsection 3.1 introductory remark:
  `not_hasContractionProperty_maximalIdeals_int_rat`.
- Definition 3.6: `HasContractionProperty`, `IsContractionSpectrum`,
  `hasContractionProperty_primeIdeals`, `hasContractionProperty_primaryIdeals`,
  `hasContractionProperty_properIdeals`, `hasContractionProperty_radicalIdeals`, `comap`.
- Proposition 3.7:
  - `(i)`: `preimage_comap_hull`, `continuous_comap`.
  - `(ii)`: `range_comap_subset_hull_ker`, `comap_injective_of_surjective`,
    `range_comap_eq_hull_ker_of_surjective`, `image_comap_hull_of_surjective`,
    `isClosedMap_comap_of_surjective`, `isClosedEmbedding_comap_of_surjective`,
    `homeomorphHullKerOfSurjective`, `squareZeroContainingIdeals`,
    `isContractionSpectrum_squareZeroContainingIdeals`,
    `not_surjective_comap_hull_ker_squareZeroContainingIdeals_zmod4`,
    `not_nonempty_homeomorph_hull_ker_squareZeroContainingIdeals_zmod4`.
  - `(iii)`: `ker_le_kernel_univ_of_denseRange`, `closure_range_comap_subset_hull_ker`,
    `denseRange_comap_iff_of_closure_range_eq_hull_ker`,
    `denseRange_comap_primeIdeals_iff`, `denseRange_comap_properIdeals_iff`,
    `twoContainingPrimeIdeals`, `isContractionSpectrum_twoContainingPrimeIdeals`,
    `not_denseRange_comap_of_ker_le_kernel_univ`.
  - `(iv)`: `disjointSubmonoid`, `comap_localization_mem_disjointSubmonoid`,
    `comap_localization_injective`, `comapLocalization`, `continuous_comapLocalization`,
    `comapLocalization_injective`, `IsLocalizationCompatible`,
    `isClosedMap_comapLocalization_of_compatible`,
    `isClosedEmbedding_comapLocalization_of_compatible`,
    `homeomorphLocalizationOfCompatible`, `homeomorphLocalizationPrimeIdeals`,
    `homeomorphLocalizationPrimaryIdeals`,
    `not_surjective_comap_localization_properIdeals_int`,
    `not_surjective_comap_localization_radicalIdeals_int`,
    `not_isClosedMap_comapLocalization_properIdeals_int`,
    `not_isClosedMap_comapLocalization_radicalIdeals_int`,
    `not_exists_isClosedMap_continuous_injective_localization_radicalIdeals_int`,
    `not_nonempty_homeomorph_localization_properIdeals_zmod6`.
- Corollary 3.8: `homeomorphHullQuotient`,
  `homeomorphHullQuotientPrimeIdeals`, `homeomorphHullQuotientProperIdeals`,
  `homeomorphHullQuotientRadicalIdeals`, `homeomorphHullQuotientMaximalIdeals`,
  `homeomorphHullQuotientPrimaryIdeals`.
- Subsection 3.1 concluding remarks:
  `homeomorphPrimeSpectrumQuotientNilradical`,
  `denseRange_comap_primeIdeals_iff_ker_le_nilradical`.

## Formalization notes

Three statement discrepancies occur in Proposition 3.7 and Corollary 3.8 of `hull-kernel.tex`:

1. **Part (ii) and Corollary 3.8**: For a surjective ring homomorphism
   $f \colon R \to R'$, contraction alone guarantees $\mathrm{im}(f^*) \subseteq
   \mathtt{h}(\ker f)$ (`range_comap_subset_hull_ker`) and injectivity of $f^*$
   (`comap_injective_of_surjective`), whereas the proof infers $\mathrm{im}(f^*) =
   \mathtt{h}(\ker f)$ without assuming that `a.map f` lies in $\mathtt{X}(R')$ whenever
   $\mathfrak{a} \in \mathtt{X}(R)$ and $\ker f \subseteq \mathfrak{a}$. Adding
   `∀ a ∈ X, RingHom.ker f ≤ a → a.map f ∈ X'` yields the homeomorphism
   (`homeomorphHullKerOfSurjective`, `homeomorphHullQuotient`), which holds unconditionally for
   $\mathtt{Spc}$, $\mathtt{Prp}$, $\mathtt{Rad}$, $\mathtt{Max}$, and $\mathtt{Prm}$. Without
   extension, the uniform contraction spectrum
   `squareZeroContainingIdeals R = {I : Ideal R | I ≠ ⊤ ∧ ∀ x : R, x ^ 2 = 0 → x ∈ I}` along the
   surjective quotient `Int.castRingHom (ZMod 4)` has a 1-point domain and a 2-point target
   `hull (X ℤ) (RingHom.ker f)`, refuting both surjectivity and existence of any homeomorphism
   (`not_surjective_comap_hull_ker_squareZeroContainingIdeals_zmod4`,
   `not_nonempty_homeomorph_hull_ker_squareZeroContainingIdeals_zmod4`).
2. **Part (iii)**: Necessity ($\overline{\mathrm{im}(f^*)} = \mathtt{X}(R)
   \implies \ker f \subseteq \bigcap_{\mathfrak{s} \in \mathtt{X}(R)} \mathfrak{s}$) holds for
   every ideal space (`ker_le_kernel_univ_of_denseRange`), and the biconditional holds whenever
   `closure (Set.range (comap f hf)) = hull X (RingHom.ker f)`
   (`denseRange_comap_iff_of_closure_range_eq_hull_ker`), including $\mathtt{Spc}(R)$
   (`denseRange_comap_primeIdeals_iff`) and $\mathtt{Prp}(R)$
   (`denseRange_comap_properIdeals_iff`). In general, for the uniform contraction spectrum
   `twoContainingPrimeIdeals R = {I : Ideal R | I.IsPrime ∧ (2 : R) ∈ I}` and
   `f = Int.castRingHom ℚ : ℤ →+* ℚ`, one has `RingHom.ker f = ⊥ ≤ kernel Set.univ` while
   `IdealSpace (twoContainingPrimeIdeals ℤ)` is nonempty and
   `IdealSpace (twoContainingPrimeIdeals ℚ)` is empty, so `comap f hf` does not have dense range
   (`not_denseRange_comap_of_ker_le_kernel_univ`).
3. **Part (iv)**: Contraction along `algebraMap R (Localization S)` always yields an injective
   continuous map `comapLocalization` into `disjointSubmonoid X S`
   (`comapLocalization_injective`, `continuous_comapLocalization`), whereas the proof's closed-map
   argument via $f^*(\mathtt{h}(\mathfrak{a})) = \mathtt{h}(f^{-1}(\mathfrak{a}))$ relies on
   extension and $S$-saturation of ideals in `X` disjoint from `S`. Under
   `IsLocalizationCompatible`, `comapLocalization` is a closed embedding
   (`isClosedMap_comapLocalization_of_compatible`,
   `isClosedEmbedding_comapLocalization_of_compatible`) and `homeomorphLocalizationOfCompatible`
   yields a homeomorphism $\mathtt{X}(R_S) \simeq \mathtt{X}(R)_S$, which holds unconditionally
   for $\mathtt{Spc}$ (`homeomorphLocalizationPrimeIdeals`) and $\mathtt{Prm}$
   (`homeomorphLocalizationPrimaryIdeals`). Without $S$-saturation, even on the standard spectra
   $\mathtt{Prp}$ and $\mathtt{Rad}$, $6\mathbb{Z}$ is disjoint from $S = \{2^n \mid n \in
   \mathbb{N}\}$ yet is not in the image of `comap` from $\mathbb{Z}[1/2]$
   (`not_surjective_comap_localization_properIdeals_int`,
   `not_surjective_comap_localization_radicalIdeals_int`), and `comapLocalization` fails to be a
   closed map on both `properIdeals ℤ` (`not_isClosedMap_comapLocalization_properIdeals_int`) and
   `radicalIdeals ℤ` (`not_isClosedMap_comapLocalization_radicalIdeals_int`); in fact, on
   `radicalIdeals ℤ` at $S = \{2^n \mid n \in \mathbb{N}\}$ there exists *no* closed, continuous,
   injective map $\mathtt{Rad}(R_S) \to \mathtt{Rad}(R) \setminus S$ at all
   (`not_exists_isClosedMap_continuous_injective_localization_radicalIdeals_int`), and over
   $R = \mathbb{Z}/6\mathbb{Z}$ at $S = \{2^n \mid n \in \mathbb{N}\}$ no homeomorphism exists
   between $\mathtt{Prp}(R_S)$ (1 point) and $\mathtt{Prp}(R) \setminus S$ (2 points)
   (`not_nonempty_homeomorph_localization_properIdeals_zmod6`).
-/

public section

namespace Papers.arxiv_2203_09586

open Set TopologicalSpace Topology

universe u

namespace IdealSpace

private lemma prime_two_int : Prime (2 : ℤ) :=
  ⟨by omega, fun ⟨u, hu⟩ ↦ by rcases Int.isUnit_iff.mp u.isUnit with h | h <;> omega,
    fun a b ⟨k, hk⟩ ↦ by
      by_contra! h
      have ha := (Int.emod_two_eq_zero_or_one a).resolve_left fun h0 ↦
        h.1 (Int.dvd_of_emod_eq_zero h0)
      have hb := (Int.emod_two_eq_zero_or_one b).resolve_left fun h0 ↦
        h.2 (Int.dvd_of_emod_eq_zero h0)
      have hab1 : (a * b) % 2 = 1 := by rw [Int.mul_emod, ha, hb]; rfl
      have hab0 : (a * b) % 2 = 0 := by rw [hk, Int.mul_emod_right]
      omega⟩

private lemma prime_three_int : Prime (3 : ℤ) :=
  ⟨by omega, fun ⟨u, hu⟩ ↦ by rcases Int.isUnit_iff.mp u.isUnit with h | h <;> omega,
    fun a b ⟨k, hk⟩ ↦ by
      by_contra! h
      have ha : a % 3 = 1 ∨ a % 3 = 2 := by
        have h0 : a % 3 ≠ 0 := fun h0 ↦ h.1 (Int.dvd_of_emod_eq_zero h0)
        have hlt : a % 3 < 3 := Int.emod_lt_of_pos a (by omega)
        have hge : 0 ≤ a % 3 := Int.emod_nonneg a (by omega)
        omega
      have hb : b % 3 = 1 ∨ b % 3 = 2 := by
        have h0 : b % 3 ≠ 0 := fun h0 ↦ h.2 (Int.dvd_of_emod_eq_zero h0)
        have hlt : b % 3 < 3 := Int.emod_lt_of_pos b (by omega)
        have hge : 0 ≤ b % 3 := Int.emod_nonneg b (by omega)
        omega
      have hab0 : (a * b) % 3 = 0 := by rw [hk, Int.mul_emod_right]
      rw [Int.mul_emod] at hab0
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab0 <;> omega⟩

/-! ### Contraction-Ideal Property and Induced Map -/

section Contraction

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']

/-- Relative contraction-ideal property for a ring homomorphism `f : R →+* R'` with respect to
spectra `X` on `R` and `X'` on `R'`: the contraction `b.comap f` belongs to `X` for every ideal
`b ∈ X'`. -/
@[expose]
def HasContractionProperty (X : Set (Ideal R)) (X' : Set (Ideal R')) (f : R →+* R') : Prop :=
  ∀ b ∈ X', b.comap f ∈ X

lemma hasContractionProperty_def (X : Set (Ideal R)) (X' : Set (Ideal R')) (f : R →+* R') :
    HasContractionProperty X X' f = ∀ b ∈ X', b.comap f ∈ X := by rfl

@[grind =] theorem hasContractionProperty_iff {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} : HasContractionProperty X X' f ↔ ∀ b ∈ X', b.comap f ∈ X := Iff.rfl

/-- Universal contraction-ideal property for a uniform family `ℱ` of ideal spectra across all
commutative rings in `Type u` and all ring homomorphisms between them. -/
def IsContractionSpectrum (ℱ : ∀ (A : Type u) [CommRing A], Set (Ideal A)) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B),
    HasContractionProperty (ℱ A) (ℱ B) f

lemma isContractionSpectrum_def (ℱ : ∀ (A : Type u) [CommRing A], Set (Ideal A)) :
    IsContractionSpectrum ℱ =
      ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B),
        HasContractionProperty (ℱ A) (ℱ B) f := by rfl

@[grind =] theorem isContractionSpectrum_iff
    {ℱ : ∀ (A : Type u) [CommRing A], Set (Ideal A)} :
    IsContractionSpectrum ℱ ↔
      ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B),
        HasContractionProperty (ℱ A) (ℱ B) f := Iff.rfl

/-- The identity ring homomorphism satisfies `HasContractionProperty X X (RingHom.id R)`. -/
theorem hasContractionProperty_id (X : Set (Ideal R)) :
    HasContractionProperty X X (RingHom.id R) := fun _ hb ↦ by simpa using hb

/-- `HasContractionProperty` is closed under composition of ring homomorphisms. -/
theorem HasContractionProperty.comp {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {X'' : Set (Ideal R'')} {f : R →+* R'} {g : R' →+* R''}
    (hf : HasContractionProperty X X' f) (hg : HasContractionProperty X' X'' g) :
    HasContractionProperty X X'' (g.comp f) := fun b hb ↦ by
  rw [← Ideal.comap_comap]; exact hf _ (hg b hb)

/-- Prime ideals satisfy the contraction-ideal property for every ring homomorphism. -/
theorem hasContractionProperty_primeIdeals (f : R →+* R') :
    HasContractionProperty (primeIdeals R) (primeIdeals R') f := fun b hb ↦ by
  rw [mem_primeIdeals] at hb ⊢; exact Ideal.comap_isPrime f b

/-- Primary ideals satisfy the contraction-ideal property for every ring homomorphism. -/
theorem hasContractionProperty_primaryIdeals (f : R →+* R') :
    HasContractionProperty (primaryIdeals R) (primaryIdeals R') f := fun b hb ↦ by
  rw [mem_primaryIdeals] at hb ⊢; exact hb.comap f

/-- Proper ideals satisfy the contraction-ideal property for every ring homomorphism. -/
theorem hasContractionProperty_properIdeals (f : R →+* R') :
    HasContractionProperty (properIdeals R) (properIdeals R') f := fun b hb ↦ by
  rw [mem_properIdeals] at hb ⊢; exact Ideal.comap_ne_top f hb

/-- Proper radical ideals satisfy the contraction-ideal property for every ring homomorphism. -/
theorem hasContractionProperty_radicalIdeals (f : R →+* R') :
    HasContractionProperty (radicalIdeals R) (radicalIdeals R') f := fun b hb ↦ by
  rw [mem_radicalIdeals] at hb ⊢; exact ⟨Ideal.comap_ne_top f hb.1, hb.2.comap f⟩

/-- The family `primeIdeals` forms a contraction spectrum on `Type u`. -/
theorem isContractionSpectrum_primeIdeals :
    IsContractionSpectrum (fun (A : Type u) [CommRing A] ↦ primeIdeals A) :=
  fun _ _ _ _ f ↦ hasContractionProperty_primeIdeals f

/-- The family `primaryIdeals` forms a contraction spectrum on `Type u`. -/
theorem isContractionSpectrum_primaryIdeals :
    IsContractionSpectrum (fun (A : Type u) [CommRing A] ↦ primaryIdeals A) :=
  fun _ _ _ _ f ↦ hasContractionProperty_primaryIdeals f

/-- The family `properIdeals` forms a contraction spectrum on `Type u`. -/
theorem isContractionSpectrum_properIdeals :
    IsContractionSpectrum (fun (A : Type u) [CommRing A] ↦ properIdeals A) :=
  fun _ _ _ _ f ↦ hasContractionProperty_properIdeals f

/-- The family `radicalIdeals` forms a contraction spectrum on `Type u`. -/
theorem isContractionSpectrum_radicalIdeals :
    IsContractionSpectrum (fun (A : Type u) [CommRing A] ↦ radicalIdeals A) :=
  fun _ _ _ _ f ↦ hasContractionProperty_radicalIdeals f

/-- Maximal ideals satisfy the contraction-ideal property along any surjective ring
homomorphism. -/
theorem hasContractionProperty_maximalIdeals_of_surjective {f : R →+* R'}
    (hsurj : Function.Surjective f) :
    HasContractionProperty (maximalIdeals R) (maximalIdeals R') f := fun b hb ↦ by
  rw [mem_maximalIdeals] at hb ⊢; exact Ideal.comap_isMaximal_of_surjective f hsurj

/-- Maximal ideals do not satisfy the contraction-ideal property in general: along the canonical
inclusion `Int.castRingHom ℚ : ℤ →+* ℚ`, the maximal ideal `⊥` of `ℚ` contracts to `⊥`, which is
not maximal in `ℤ`. -/
theorem not_hasContractionProperty_maximalIdeals_int_rat :
    ¬ HasContractionProperty (maximalIdeals ℤ) (maximalIdeals ℚ) (Int.castRingHom ℚ) := by
  intro h
  have hcomap := h ⊥ (mem_maximalIdeals.mpr Ideal.bot_isMaximal)
  rw [mem_maximalIdeals,
    Ideal.comap_bot_of_injective (Int.castRingHom ℚ) Int.cast_injective] at hcomap
  have h2lt : (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)} := lt_of_le_of_ne bot_le fun hEq ↦ by
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hEq ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at h2; omega
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := (hcomap.1.2 _ h2lt) ▸ trivial
  rw [Ideal.mem_span_singleton] at h1; omega

/-- The canonical contraction map $f^* \colon \mathtt{X}(R') \to \mathtt{X}(R)$ induced by a ring
homomorphism `f : R →+* R'` satisfying `HasContractionProperty X X' f`. -/
def comap {X : Set (Ideal R)} {X' : Set (Ideal R')} (f : R →+* R')
    (hf : HasContractionProperty X X' f) : IdealSpace X' → IdealSpace X :=
  fun b ↦ ⟨b.asIdeal.comap f, hf b.asIdeal b.mem⟩

lemma comap_def {X : Set (Ideal R)} {X' : Set (Ideal R')} (f : R →+* R')
    (hf : HasContractionProperty X X' f) :
    comap f hf = fun b ↦ ⟨b.asIdeal.comap f, hf b.asIdeal b.mem⟩ := by rfl

@[simp, grind =] theorem comap_asIdeal {X : Set (Ideal R)} {X' : Set (Ideal R')} (f : R →+* R')
    (hf : HasContractionProperty X X' f) (b : IdealSpace X') :
    (comap f hf b).asIdeal = b.asIdeal.comap f := by rfl

@[grind =] theorem mem_comap_asIdeal {X : Set (Ideal R)} {X' : Set (Ideal R')}
    (f : R →+* R') (hf : HasContractionProperty X X' f) (b : IdealSpace X') (r : R) :
    r ∈ (comap f hf b).asIdeal ↔ f r ∈ b.asIdeal := Iff.rfl

/-- `comap` is order-preserving with respect to ideal inclusion. -/
theorem monotone_comap {X : Set (Ideal R)} {X' : Set (Ideal R')} (f : R →+* R')
    (hf : HasContractionProperty X X' f) : Monotone (comap f hf) :=
  fun _ _ hab ↦ Ideal.comap_mono hab

@[simp] theorem comap_id {X : Set (Ideal R)}
    (hf : HasContractionProperty X X (RingHom.id R) := hasContractionProperty_id X) :
    comap (RingHom.id R) hf = id := by
  ext b : 1; apply IdealSpace.ext; simp

/-- Functoriality of `comap` under composition of ring homomorphisms. -/
theorem comap_comp {X : Set (Ideal R)} {X' : Set (Ideal R')} {X'' : Set (Ideal R'')}
    (f : R →+* R') (g : R' →+* R'')
    (hf : HasContractionProperty X X' f) (hg : HasContractionProperty X' X'' g)
    (hgf : HasContractionProperty X X'' (g.comp f) := hf.comp hg) :
    comap (g.comp f) hgf = comap f hf ∘ comap g hg := by
  ext b : 1; apply IdealSpace.ext; simp [← Ideal.comap_comap]

/-- The preimage of a subbasic hull `hull X a` under `comap f hf` is the subbasic hull
`hull X' (a.map f)`. -/
@[simp, grind =] theorem preimage_comap_hull {X : Set (Ideal R)} {X' : Set (Ideal R')}
    (f : R →+* R') (hf : HasContractionProperty X X' f) (a : Ideal R) :
    comap f hf ⁻¹' hull X a = hull X' (a.map f) := by
  ext b; simp [Ideal.map_le_iff_le_comap]

/-- Continuity of the induced contraction map $f^* \colon \mathtt{X}(R') \to \mathtt{X}(R)$. -/
@[fun_prop] theorem continuous_comap {X : Set (Ideal R)} {X' : Set (Ideal R')}
    (f : R →+* R') (hf : HasContractionProperty X X' f) :
    Continuous (comap f hf) := by
  rw [continuous_iff_isClosed_preimage_hull]
  intro a; rw [preimage_comap_hull]; exact isClosed_hull X' (a.map f)

/-- Compatibility of `IdealSpace.comap` on `primeIdeals` with `PrimeSpectrum.comap` via
`homeomorphPrimeSpectrum`. -/
theorem comapPrimeSpectrum_eq (f : R →+* R') (b : IdealSpace (primeIdeals R')) :
    homeomorphPrimeSpectrum R (comap f (hasContractionProperty_primeIdeals f) b) =
      PrimeSpectrum.comap f (homeomorphPrimeSpectrum R' b) :=
  PrimeSpectrum.ext <| by
    calc
      (homeomorphPrimeSpectrum R (comap f (hasContractionProperty_primeIdeals f) b)).asIdeal =
          (comap f (hasContractionProperty_primeIdeals f) b).asIdeal :=
        homeomorphPrimeSpectrum_apply_asIdeal _
      _ = b.asIdeal.comap f := comap_asIdeal f _ b
      _ = (PrimeSpectrum.comap f (homeomorphPrimeSpectrum R' b)).asIdeal := rfl

end Contraction

/-! ### Surjective Ring Homomorphisms, Quotients, and Statement Discrepancy 1 -/

section SurjectiveAndQuotients

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Every ideal in the image of `comap f hf` contains `RingHom.ker f`, so the range of
`comap f hf` is contained in `hull X (RingHom.ker f)`. -/
theorem range_comap_subset_hull_ker {X : Set (Ideal R)} {X' : Set (Ideal R')}
    (f : R →+* R') (hf : HasContractionProperty X X' f) :
    Set.range (comap f hf) ⊆ hull X (RingHom.ker f) := by
  rintro _ ⟨b, rfl⟩
  rw [mem_hull, comap_asIdeal, RingHom.ker_eq_comap_bot]
  exact Ideal.comap_mono bot_le

/-- When `f : R →+* R'` is surjective, the induced map `comap f hf` is injective. -/
theorem comap_injective_of_surjective {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f) :
    Function.Injective (comap f hf) := fun _ _ h ↦
  IdealSpace.ext (Ideal.comap_injective_of_surjective f hsurj (congrArg asIdeal h))

/-- Under surjectivity of `f` and the extension condition that `a.map f ∈ X'` for all `a ∈ X`
containing `RingHom.ker f`, the range of `comap f hf` equals `hull X (RingHom.ker f)`. -/
theorem range_comap_eq_hull_ker_of_surjective {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ a ∈ X, RingHom.ker f ≤ a → a.map f ∈ X') :
    Set.range (comap f hf) = hull X (RingHom.ker f) := by
  refine Set.Subset.antisymm (range_comap_subset_hull_ker f hf) fun s hs ↦ ?_
  rw [mem_hull] at hs
  refine ⟨⟨s.asIdeal.map f, hmap s.asIdeal s.mem hs⟩, IdealSpace.ext ?_⟩
  simp [Ideal.comap_map_of_surjective' f hsurj, sup_eq_left.mpr hs]

/-- Under surjectivity of `f` and the extension condition `hmap`, the image of every hull
`hull X' a` under `comap f hf` is `hull X (a.comap f)`. -/
theorem image_comap_hull_of_surjective {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ c ∈ X, RingHom.ker f ≤ c → c.map f ∈ X') (a : Ideal R') :
    comap f hf '' hull X' a = hull X (a.comap f) := by
  ext s
  simp only [Set.mem_image, mem_hull]
  refine ⟨fun ⟨_, hab, h⟩ ↦ h ▸ Ideal.comap_mono hab, fun has ↦ ?_⟩
  have hker : RingHom.ker f ≤ s.asIdeal := by
    rw [RingHom.ker_eq_comap_bot]; exact (Ideal.comap_mono bot_le).trans has
  refine ⟨⟨s.asIdeal.map f, hmap s.asIdeal s.mem hker⟩, ?_, IdealSpace.ext ?_⟩
  · rw [← Ideal.map_comap_of_surjective f hsurj a]; exact Ideal.map_mono has
  · simp [Ideal.comap_map_of_surjective' f hsurj, sup_eq_left.mpr hker]

/-- Under surjectivity of `f` and the extension condition `hmap`, `comap f hf` is a closed map. -/
theorem isClosedMap_comap_of_surjective {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ c ∈ X, RingHom.ker f ≤ c → c.map f ∈ X') :
    IsClosedMap (comap f hf) := by
  intro C hC
  obtain ⟨𝒞, h𝒞, rfl⟩ := isClosed_iff_eq_sInter_basicCloseds.mp hC
  by_cases hne : 𝒞.Nonempty
  · rw [Set.sInter_eq_biInter, (comap_injective_of_surjective hf hsurj).injOn.image_biInter_eq hne]
    refine isClosed_biInter fun B hB ↦ ?_
    obtain ⟨t, rfl⟩ := (mem_basicCloseds_iff _).mp (h𝒞 hB)
    rw [Set.image_iUnion₂]
    exact t.finite_toSet.isClosed_biUnion fun a _ ↦ by
      rw [image_comap_hull_of_surjective hf hsurj hmap a]; exact isClosed_hull X (a.comap f)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sInter_empty, Set.image_univ,
      range_comap_eq_hull_ker_of_surjective hf hsurj hmap]
    exact isClosed_hull X (RingHom.ker f)

/-- Under surjectivity of `f` and the extension condition `hmap`, `comap f hf` is a closed
topological embedding. -/
theorem isClosedEmbedding_comap_of_surjective {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ c ∈ X, RingHom.ker f ≤ c → c.map f ∈ X') :
    Topology.IsClosedEmbedding (comap f hf) :=
  .of_continuous_injective_isClosedMap (continuous_comap f hf)
    (comap_injective_of_surjective hf hsurj) (isClosedMap_comap_of_surjective hf hsurj hmap)

/-- For a surjective ring homomorphism `f : R →+* R'` satisfying contraction `hf` and the
extension condition `hmap`, `comap f hf` induces a canonical homeomorphism between
`IdealSpace X'` and the closed subspace `hull X (RingHom.ker f)` of `IdealSpace X`. -/
def homeomorphHullKerOfSurjective {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ c ∈ X, RingHom.ker f ≤ c → c.map f ∈ X') :
    IdealSpace X' ≃ₜ hull X (RingHom.ker f) where
  toFun b := ⟨comap f hf b, range_comap_subset_hull_ker f hf ⟨b, rfl⟩⟩
  invFun s := ⟨s.1.asIdeal.map f, hmap s.1.asIdeal s.1.mem s.2⟩
  left_inv b := IdealSpace.ext (Ideal.map_comap_of_surjective f hsurj b.asIdeal)
  right_inv s := Subtype.ext <| IdealSpace.ext <| by
    have hs : RingHom.ker f ≤ s.1.asIdeal := s.2
    simp [Ideal.comap_map_of_surjective' f hsurj, sup_eq_left.mpr hs]
  continuous_toFun := (continuous_comap f hf).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    let e : IdealSpace X' ≃ hull X (RingHom.ker f) :=
      { toFun := fun b ↦ ⟨comap f hf b, range_comap_subset_hull_ker f hf ⟨b, rfl⟩⟩
        invFun := fun s ↦ ⟨s.1.asIdeal.map f, hmap s.1.asIdeal s.1.mem s.2⟩
        left_inv := fun b ↦ IdealSpace.ext (Ideal.map_comap_of_surjective f hsurj b.asIdeal)
        right_inv := fun s ↦ Subtype.ext <| IdealSpace.ext <| by
          have hs : RingHom.ker f ≤ s.1.asIdeal := s.2
          simp [Ideal.comap_map_of_surjective' f hsurj, sup_eq_left.mpr hs] }
    have hpre : e.symm ⁻¹' C = Subtype.val ⁻¹' (comap f hf '' C) := by
      ext s
      exact ⟨fun hs ↦ ⟨e.symm s, hs, congrArg Subtype.val (e.apply_symm_apply s)⟩,
        fun ⟨b, hb, hval⟩ ↦ by simpa [← (Subtype.ext hval : e b = s)] using hb⟩
    change IsClosed (e.symm ⁻¹' C)
    rw [hpre]
    exact (isClosedMap_comap_of_surjective hf hsurj hmap C hC).preimage continuous_subtype_val

@[simp, grind =] theorem homeomorphHullKerOfSurjective_apply_coe
    {X : Set (Ideal R)} {X' : Set (Ideal R')} {f : R →+* R'}
    (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ c ∈ X, RingHom.ker f ≤ c → c.map f ∈ X') (b : IdealSpace X') :
    ((homeomorphHullKerOfSurjective hf hsurj hmap b : hull X (RingHom.ker f)) : IdealSpace X) =
      comap f hf b := by rfl

@[simp, grind =] theorem homeomorphHullKerOfSurjective_symm_apply_asIdeal
    {X : Set (Ideal R)} {X' : Set (Ideal R')} {f : R →+* R'}
    (hf : HasContractionProperty X X' f) (hsurj : Function.Surjective f)
    (hmap : ∀ c ∈ X, RingHom.ker f ≤ c → c.map f ∈ X') (s : hull X (RingHom.ker f)) :
    ((homeomorphHullKerOfSurjective hf hsurj hmap).symm s).asIdeal = s.1.asIdeal.map f := by rfl

/-- Canonical homeomorphism between `IdealSpace X'` on the quotient ring `R ⧸ a` and the closed
subspace `hull X a` of `IdealSpace X`, under contraction and extension for `Ideal.Quotient.mk a`. -/
def homeomorphHullQuotient {X : Set (Ideal R)} (a : Ideal R) {X' : Set (Ideal (R ⧸ a))}
    (hf : HasContractionProperty X X' (Ideal.Quotient.mk a))
    (hmap : ∀ c ∈ X, a ≤ c → c.map (Ideal.Quotient.mk a) ∈ X') :
    IdealSpace X' ≃ₜ hull X a :=
  (homeomorphHullKerOfSurjective hf Ideal.Quotient.mk_surjective
    (by simpa [Ideal.mk_ker] using hmap)).trans (Homeomorph.setCongr (by rw [Ideal.mk_ker]))

@[simp, grind =] theorem homeomorphHullQuotient_apply_coe {X : Set (Ideal R)} (a : Ideal R)
    {X' : Set (Ideal (R ⧸ a))} (hf : HasContractionProperty X X' (Ideal.Quotient.mk a))
    (hmap : ∀ c ∈ X, a ≤ c → c.map (Ideal.Quotient.mk a) ∈ X') (b : IdealSpace X') :
    ((homeomorphHullQuotient a hf hmap b : hull X a) : IdealSpace X) =
      comap (Ideal.Quotient.mk a) hf b := by rfl

@[simp, grind =] theorem homeomorphHullQuotient_symm_apply_asIdeal {X : Set (Ideal R)} (a : Ideal R)
    {X' : Set (Ideal (R ⧸ a))} (hf : HasContractionProperty X X' (Ideal.Quotient.mk a))
    (hmap : ∀ c ∈ X, a ≤ c → c.map (Ideal.Quotient.mk a) ∈ X') (s : hull X a) :
    ((homeomorphHullQuotient a hf hmap).symm s).asIdeal =
      s.1.asIdeal.map (Ideal.Quotient.mk a) := by rfl

/-- Unconditional quotient homeomorphism for prime ideals $\mathtt{Spc}(R/\mathfrak{a}) \simeq
\mathtt{h}(\mathfrak{a})$. -/
def homeomorphHullQuotientPrimeIdeals (a : Ideal R) :
    IdealSpace (primeIdeals (R ⧸ a)) ≃ₜ hull (primeIdeals R) a :=
  homeomorphHullQuotient a (hasContractionProperty_primeIdeals _) fun _ hc hac ↦ by
    rw [mem_primeIdeals] at hc ⊢
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

/-- Unconditional quotient homeomorphism for proper ideals $\mathtt{Prp}(R/\mathfrak{a}) \simeq
\mathtt{h}(\mathfrak{a})$. -/
def homeomorphHullQuotientProperIdeals (a : Ideal R) :
    IdealSpace (properIdeals (R ⧸ a)) ≃ₜ hull (properIdeals R) a :=
  homeomorphHullQuotient a (hasContractionProperty_properIdeals _) fun c hc hac ↦ by
    rw [mem_properIdeals] at hc ⊢
    intro htop
    apply hc
    have hcongr := congrArg (Ideal.comap (Ideal.Quotient.mk a)) htop
    simpa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hac] using hcongr

/-- Unconditional quotient homeomorphism for proper radical ideals $\mathtt{Rad}(R/\mathfrak{a})
\simeq \mathtt{h}(\mathfrak{a})$. -/
def homeomorphHullQuotientRadicalIdeals (a : Ideal R) :
    IdealSpace (radicalIdeals (R ⧸ a)) ≃ₜ hull (radicalIdeals R) a :=
  homeomorphHullQuotient a (hasContractionProperty_radicalIdeals _) fun c hc hac ↦ by
    rw [mem_radicalIdeals] at hc ⊢
    refine ⟨(homeomorphHullQuotientProperIdeals a).symm ⟨⟨c, hc.1⟩, hac⟩ |>.mem, fun x hx ↦ ?_⟩
    have hxrad : x ∈ (c.map (Ideal.Quotient.mk a)).radical := hx
    rwa [← Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]),
      hc.2.radical] at hxrad

/-- Unconditional quotient homeomorphism for maximal ideals $\mathtt{Max}(R/\mathfrak{a}) \simeq
\mathtt{h}(\mathfrak{a})$. -/
def homeomorphHullQuotientMaximalIdeals (a : Ideal R) :
    IdealSpace (maximalIdeals (R ⧸ a)) ≃ₜ hull (maximalIdeals R) a :=
  homeomorphHullQuotient a
    (hasContractionProperty_maximalIdeals_of_surjective Ideal.Quotient.mk_surjective)
    fun _ hc hac ↦ by
      rw [mem_maximalIdeals] at hc ⊢
      exact hc.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

/-- Unconditional quotient homeomorphism for primary ideals $\mathtt{Prm}(R/\mathfrak{a}) \simeq
\mathtt{h}(\mathfrak{a})$. -/
def homeomorphHullQuotientPrimaryIdeals (a : Ideal R) :
    IdealSpace (primaryIdeals (R ⧸ a)) ≃ₜ hull (primaryIdeals R) a :=
  homeomorphHullQuotient a (hasContractionProperty_primaryIdeals _) fun c hc hac ↦ by
    rw [mem_primaryIdeals, Ideal.isPrimary_iff] at hc ⊢
    refine ⟨(homeomorphHullQuotientProperIdeals a).symm ⟨⟨c, hc.1⟩, hac⟩ |>.mem, fun {x y} hxy ↦ ?_⟩
    obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hrxy : rx * ry ∈ c := by
      have hmem : rx * ry ∈ (c.map (Ideal.Quotient.mk a)).comap (Ideal.Quotient.mk a) := by
        rw [Ideal.mem_comap, map_mul]; exact hxy
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hac] at hmem
    rcases hc.2 hrxy with hrx | hry
    · exact Or.inl (Ideal.mem_map_of_mem _ hrx)
    · right
      rw [← Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])]
      exact Ideal.mem_map_of_mem _ hry

variable (R) in
/-- Canonical homeomorphism between $\mathtt{Spc}(R)$ and $\mathtt{Spc}(R/\sqrt{\mathfrak{o}})$
induced by the quotient map modulo `nilradical R`. -/
def homeomorphPrimeSpectrumQuotientNilradical :
    IdealSpace (primeIdeals R) ≃ₜ IdealSpace (primeIdeals (R ⧸ nilradical R)) :=
  (Homeomorph.Set.univ (IdealSpace (primeIdeals R))).symm.trans <|
    (Homeomorph.setCongr <| by
      ext s; simp only [mem_hull, Set.mem_univ, iff_true]
      exact s.mem.radical_le_iff.mpr bot_le).symm.trans
      (homeomorphHullQuotientPrimeIdeals (nilradical R)).symm

@[simp, grind =] theorem homeomorphPrimeSpectrumQuotientNilradical_symm_apply
    (b : IdealSpace (primeIdeals (R ⧸ nilradical R))) :
    (homeomorphPrimeSpectrumQuotientNilradical R).symm b =
      comap (Ideal.Quotient.mk (nilradical R)) (hasContractionProperty_primeIdeals _) b := by rfl

@[simp, grind =] theorem homeomorphPrimeSpectrumQuotientNilradical_apply_asIdeal
    (s : IdealSpace (primeIdeals R)) :
    (homeomorphPrimeSpectrumQuotientNilradical R s).asIdeal =
      s.asIdeal.map (Ideal.Quotient.mk (nilradical R)) := by rfl

/-! #### Counterexamples for Statement Discrepancy 1 (Surjective Homomorphisms Without Extension) -/

variable (R) in
/-- The spectrum of proper ideals of `R` containing all square-zero elements `x` (`x ^ 2 = 0`). -/
def squareZeroContainingIdeals : Set (Ideal R) :=
  {I : Ideal R | I ≠ ⊤ ∧ ∀ x : R, x ^ 2 = 0 → x ∈ I}

variable (R) in
lemma squareZeroContainingIdeals_def :
    squareZeroContainingIdeals R = {I : Ideal R | I ≠ ⊤ ∧ ∀ x : R, x ^ 2 = 0 → x ∈ I} := by rfl

@[grind =] theorem mem_squareZeroContainingIdeals {I : Ideal R} :
    I ∈ squareZeroContainingIdeals R ↔ I ≠ ⊤ ∧ ∀ x : R, x ^ 2 = 0 → x ∈ I := Iff.rfl

variable (R) in
/-- The improper ideal `⊤` does not belong to `squareZeroContainingIdeals R`. -/
theorem top_notMem_squareZeroContainingIdeals :
    (⊤ : Ideal R) ∉ squareZeroContainingIdeals R := fun h ↦ h.1 rfl

/-- `squareZeroContainingIdeals` satisfies the contraction-ideal property for every ring
homomorphism. -/
theorem hasContractionProperty_squareZeroContainingIdeals (f : R →+* R') :
    HasContractionProperty (squareZeroContainingIdeals R) (squareZeroContainingIdeals R') f := by
  rintro b ⟨hbtop, hb⟩
  exact ⟨Ideal.comap_ne_top f hbtop, fun x hx ↦ hb (f x) (by rw [← map_pow, hx, map_zero])⟩

/-- `squareZeroContainingIdeals` is a uniform contraction spectrum on `Type u`. -/
theorem isContractionSpectrum_squareZeroContainingIdeals :
    IsContractionSpectrum (fun (A : Type u) [CommRing A] ↦ squareZeroContainingIdeals A) :=
  fun _ _ _ _ f ↦ hasContractionProperty_squareZeroContainingIdeals f

private lemma span_ne_top_int {n : ℤ} (hn : 2 ≤ n) : Ideal.span {n} ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℤ) ∈ Ideal.span {n} := htop ▸ trivial
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  have : k ≤ 0 ∨ 1 ≤ k := by omega
  rcases this with hk0 | hk1
  · have : n * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
    omega
  · have : 2 ≤ n * k := by nlinarith
    omega

private lemma ker_castRingHom_zmod4 :
    RingHom.ker (Int.castRingHom (ZMod 4)) = Ideal.span {(4 : ℤ)} := by
  ext n; simp [RingHom.mem_ker, Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Counterexample to `Set.range (comap f hf) = hull X (RingHom.ker f)` for surjective `f` under
contraction alone: for the uniform contraction spectrum `squareZeroContainingIdeals` and the
surjective quotient `Int.castRingHom (ZMod 4) : ℤ →+* ZMod 4`, the ideal `4ℤ` belongs to
`hull (squareZeroContainingIdeals ℤ) (RingHom.ker f)` but not to `Set.range (comap f hf)`. -/
theorem not_surjective_comap_hull_ker_squareZeroContainingIdeals_zmod4 :
    Set.range (comap (Int.castRingHom (ZMod 4))
      (hasContractionProperty_squareZeroContainingIdeals (Int.castRingHom (ZMod 4)))) ≠
      hull (squareZeroContainingIdeals ℤ) (RingHom.ker (Int.castRingHom (ZMod 4))) := by
  intro hEq
  have h4_mem : Ideal.span {(4 : ℤ)} ∈ squareZeroContainingIdeals ℤ :=
    ⟨span_ne_top_int (by omega), fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]⟩
  have hs4_hull : (⟨Ideal.span {(4 : ℤ)}, h4_mem⟩ : IdealSpace (squareZeroContainingIdeals ℤ)) ∈
      hull (squareZeroContainingIdeals ℤ) (RingHom.ker (Int.castRingHom (ZMod 4))) := by
    rw [mem_hull, ker_castRingHom_zmod4]
  rw [← hEq] at hs4_hull
  obtain ⟨b, hb⟩ := hs4_hull
  have h2_int : (2 : ℤ) ∈ (comap (Int.castRingHom (ZMod 4))
      (hasContractionProperty_squareZeroContainingIdeals (Int.castRingHom (ZMod 4))) b).asIdeal :=
    b.mem.2 2 (by decide)
  rw [hb] at h2_int
  change (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} at h2_int
  rw [Ideal.mem_span_singleton] at h2_int; omega

/-- Stronger topological counterexample for surjective ring homomorphisms without the ideal
extension condition: for the uniform contraction spectrum `squareZeroContainingIdeals` and the
surjective ring homomorphism `Int.castRingHom (ZMod 4) : ℤ →+* ZMod 4`, there is *no* homeomorphism
(nor even a bijection) between `IdealSpace (squareZeroContainingIdeals (ZMod 4))` and
`hull (squareZeroContainingIdeals ℤ) (RingHom.ker (Int.castRingHom (ZMod 4)))`. -/
theorem not_nonempty_homeomorph_hull_ker_squareZeroContainingIdeals_zmod4 :
    ¬ Nonempty (IdealSpace (squareZeroContainingIdeals (ZMod 4)) ≃ₜ
      hull (squareZeroContainingIdeals ℤ) (RingHom.ker (Int.castRingHom (ZMod 4)))) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (IdealSpace (squareZeroContainingIdeals (ZMod 4))) := by
    refine ⟨fun b₁ b₂ ↦ IdealSpace.ext ?_⟩
    have honly : ∀ b : IdealSpace (squareZeroContainingIdeals (ZMod 4)),
        b.asIdeal = Ideal.span {(2 : ZMod 4)} := fun b ↦
      le_antisymm
        (fun x hx ↦ by
          fin_cases x
          · exact zero_mem _
          · exact (b.mem.1 (b.asIdeal.eq_top_iff_one.mpr hx)).elim
          · exact Ideal.subset_span rfl
          · have h1 : (1 : ZMod 4) = 3 * 3 := by decide
            exact (b.mem.1 (b.asIdeal.eq_top_iff_one.mpr (h1 ▸ b.asIdeal.mul_mem_left 3 hx))).elim)
        (by rw [Ideal.span_singleton_le_iff_mem]; exact b.mem.2 2 (by decide))
    rw [honly b₁, honly b₂]
  have h4_mem : Ideal.span {(4 : ℤ)} ∈ squareZeroContainingIdeals ℤ :=
    ⟨span_ne_top_int (by omega), fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]⟩
  have h2_mem : Ideal.span {(2 : ℤ)} ∈ squareZeroContainingIdeals ℤ :=
    ⟨span_ne_top_int (by omega), fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]⟩
  let x4 : hull (squareZeroContainingIdeals ℤ) (RingHom.ker (Int.castRingHom (ZMod 4))) :=
    ⟨⟨Ideal.span {(4 : ℤ)}, h4_mem⟩, by rw [mem_hull, ker_castRingHom_zmod4]⟩
  let x2 : hull (squareZeroContainingIdeals ℤ) (RingHom.ker (Int.castRingHom (ZMod 4))) :=
    ⟨⟨Ideal.span {(2 : ℤ)}, h2_mem⟩, by
      rw [mem_hull, ker_castRingHom_zmod4, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_span_singleton]
      exact ⟨2, by ring⟩⟩
  have hxeq : x4 = x2 := e.symm.injective (Subsingleton.elim (e.symm x4) (e.symm x2))
  have hspan_eq : Ideal.span {(4 : ℤ)} = Ideal.span {(2 : ℤ)} :=
    congrArg (fun x ↦ x.1.asIdeal) hxeq
  have h2_in_4 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} := hspan_eq ▸ Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at h2_in_4; omega

end SurjectiveAndQuotients

/-! ### Density of the Image of `comap` and Statement Discrepancy 2 -/

section Density

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The topological closure of `Set.range (comap f hf)` is always contained in
`hull X (RingHom.ker f)`. -/
theorem closure_range_comap_subset_hull_ker {X : Set (Ideal R)} {X' : Set (Ideal R')}
    (f : R →+* R') (hf : HasContractionProperty X X' f) :
    closure (Set.range (comap f hf)) ⊆ hull X (RingHom.ker f) :=
  closure_minimal (range_comap_subset_hull_ker f hf) (isClosed_hull X (RingHom.ker f))

/-- Unconditional necessity for dense range of `comap`: if `comap f hf` has dense range in
`IdealSpace X`, then `RingHom.ker f ≤ kernel Set.univ`. -/
theorem ker_le_kernel_univ_of_denseRange {X : Set (Ideal R)} {X' : Set (Ideal R')}
    {f : R →+* R'} {hf : HasContractionProperty X X' f}
    (hdense : DenseRange (comap f hf)) :
    RingHom.ker f ≤ kernel (Set.univ : Set (IdealSpace X)) :=
  le_kernel_iff.mpr fun s _ ↦ mem_hull.mp <|
    closure_range_comap_subset_hull_ker f hf (by rw [hdense.closure_range]; trivial)

/-- Sharp characterization of dense range whenever `closure (Set.range (comap f hf)) =
hull X (RingHom.ker f)`: `comap f hf` has dense range if and only if
`RingHom.ker f ≤ kernel Set.univ`. -/
theorem denseRange_comap_iff_of_closure_range_eq_hull_ker {X : Set (Ideal R)}
    {X' : Set (Ideal R')} {f : R →+* R'} {hf : HasContractionProperty X X' f}
    (hcl : closure (Set.range (comap f hf)) = hull X (RingHom.ker f)) :
    DenseRange (comap f hf) ↔ RingHom.ker f ≤ kernel (Set.univ : Set (IdealSpace X)) := by
  rw [denseRange_iff_closure_range, hcl, ← subset_hull_iff_le_kernel, Set.univ_subset_iff]

/-- For prime ideals $\mathtt{Spc}$, the closure of the range of `comap f` equals
`hull (primeIdeals R) (RingHom.ker f)`. -/
theorem closure_range_comap_primeIdeals (f : R →+* R') :
    closure (Set.range (comap f (hasContractionProperty_primeIdeals f))) =
      hull (primeIdeals R) (RingHom.ker f) := by
  refine Set.Subset.antisymm (closure_range_comap_subset_hull_ker f _) fun s hs ↦ ?_
  have hcomp : homeomorphPrimeSpectrum R ''
      Set.range (comap f (hasContractionProperty_primeIdeals f)) =
      Set.range (PrimeSpectrum.comap f) := by
    ext p
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨homeomorphPrimeSpectrum R' b, (comapPrimeSpectrum_eq f b).symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨comap f (hasContractionProperty_primeIdeals f)
        ((homeomorphPrimeSpectrum R').symm q), ⟨_, rfl⟩, ?_⟩
      rw [comapPrimeSpectrum_eq, Homeomorph.apply_symm_apply]
  have hp : homeomorphPrimeSpectrum R s ∈ closure (Set.range (PrimeSpectrum.comap f)) := by
    rw [PrimeSpectrum.closure_range_comap, PrimeSpectrum.mem_zeroLocus]; exact mem_hull.mp hs
  rw [← hcomp, ← (homeomorphPrimeSpectrum R).image_closure] at hp
  obtain ⟨t, ht, hts⟩ := hp
  exact (homeomorphPrimeSpectrum R).injective hts ▸ ht

/-- Unconditional density criterion for prime ideals $\mathtt{Spc}$: `comap f` has dense range in
`IdealSpace (primeIdeals R)` if and only if `RingHom.ker f ≤ kernel Set.univ`. -/
theorem denseRange_comap_primeIdeals_iff (f : R →+* R') :
    DenseRange (comap f (hasContractionProperty_primeIdeals f)) ↔
      RingHom.ker f ≤ kernel (Set.univ : Set (IdealSpace (primeIdeals R))) :=
  denseRange_comap_iff_of_closure_range_eq_hull_ker (closure_range_comap_primeIdeals f)

/-- Equivalence of dense range on $\mathtt{Spc}$ with `RingHom.ker f ≤ nilradical R`. -/
theorem denseRange_comap_primeIdeals_iff_ker_le_nilradical (f : R →+* R') :
    DenseRange (comap f (hasContractionProperty_primeIdeals f)) ↔
      RingHom.ker f ≤ nilradical R := by
  rw [denseRange_comap_primeIdeals_iff]
  have hker_eq : kernel (Set.univ : Set (IdealSpace (primeIdeals R))) = nilradical R := by
    rw [← hull_bot (primeIdeals R), ← xRadical_def, nilradical]
    exact le_antisymm (xRadical_le_radical_of_primeIdeals_subset Set.Subset.rfl ⊥)
      (by rw [Ideal.radical_eq_sInf, xRadical_def, le_kernel_iff]
          exact fun s _ ↦ sInf_le ⟨bot_le, s.mem⟩)
  rw [hker_eq]

/-- Unconditional density criterion for proper ideals $\mathtt{Prp}$: `comap f` has dense range in
`IdealSpace (properIdeals R)` if and only if `RingHom.ker f ≤ kernel Set.univ`. -/
theorem denseRange_comap_properIdeals_iff (f : R →+* R') :
    DenseRange (comap f (hasContractionProperty_properIdeals f)) ↔
      RingHom.ker f ≤ kernel (Set.univ : Set (IdealSpace (properIdeals R))) := by
  refine denseRange_comap_iff_of_closure_range_eq_hull_ker ?_
  refine Set.Subset.antisymm (closure_range_comap_subset_hull_ker f _) fun s hs ↦ ?_
  by_cases hnt : Nontrivial R'
  · let b₀ : IdealSpace (properIdeals R') := ⟨⊥, bot_ne_top⟩
    have hb₀_mem : comap f (hasContractionProperty_properIdeals f) b₀ ∈
        closure (Set.range (comap f (hasContractionProperty_properIdeals f))) :=
      subset_closure ⟨b₀, rfl⟩
    obtain ⟨𝒞, h𝒞, hcl⟩ := isClosed_iff_eq_sInter_basicCloseds.mp
      (isClosed_closure (s := Set.range (comap f (hasContractionProperty_properIdeals f))))
    rw [hcl] at hb₀_mem ⊢
    intro B hB
    obtain ⟨t, rfl⟩ := (mem_basicCloseds_iff _).mp (h𝒞 hB)
    have hb₀B := hb₀_mem _ hB
    simp only [Set.mem_iUnion, mem_hull, comap_asIdeal] at hb₀B ⊢
    obtain ⟨a, hat, ha⟩ := hb₀B
    exact ⟨a, hat, ha.trans (RingHom.ker_eq_comap_bot f ▸ mem_hull.mp hs)⟩
  · have hsub : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hnt
    have hker : RingHom.ker f = ⊤ := by
      ext x; simp [RingHom.mem_ker, Subsingleton.elim (f x) 0]
    have hs_top : s.asIdeal = ⊤ := top_le_iff.mp (hker ▸ mem_hull.mp hs)
    exact (mem_properIdeals.mp s.mem hs_top).elim

/-! #### Counterexample for Statement Discrepancy 2 (Density Fails Under Contraction Alone) -/

variable (R) in
/-- The spectrum of prime ideals of `R` containing `(2 : R)`. -/
def twoContainingPrimeIdeals : Set (Ideal R) :=
  {I : Ideal R | I.IsPrime ∧ (2 : R) ∈ I}

variable (R) in
lemma twoContainingPrimeIdeals_def :
    twoContainingPrimeIdeals R = {I : Ideal R | I.IsPrime ∧ (2 : R) ∈ I} := by rfl

@[grind =] theorem mem_twoContainingPrimeIdeals {I : Ideal R} :
    I ∈ twoContainingPrimeIdeals R ↔ I.IsPrime ∧ (2 : R) ∈ I := Iff.rfl

variable (R) in
/-- The improper ideal `⊤` does not belong to `twoContainingPrimeIdeals R`. -/
theorem top_notMem_twoContainingPrimeIdeals :
    (⊤ : Ideal R) ∉ twoContainingPrimeIdeals R := fun h ↦ h.1.ne_top rfl

/-- `twoContainingPrimeIdeals` satisfies the contraction-ideal property for every ring
homomorphism. -/
theorem hasContractionProperty_twoContainingPrimeIdeals (f : R →+* R') :
    HasContractionProperty (twoContainingPrimeIdeals R) (twoContainingPrimeIdeals R') f :=
  fun b ⟨_, hb2⟩ ↦ ⟨Ideal.comap_isPrime f b, by simpa only [Ideal.mem_comap, map_ofNat] using hb2⟩

/-- `twoContainingPrimeIdeals` is a uniform contraction spectrum on `Type u`. -/
theorem isContractionSpectrum_twoContainingPrimeIdeals :
    IsContractionSpectrum (fun (A : Type u) [CommRing A] ↦ twoContainingPrimeIdeals A) :=
  fun _ _ _ _ f ↦ hasContractionProperty_twoContainingPrimeIdeals f

/-- Counterexample showing that `RingHom.ker f ≤ kernel Set.univ` does not suffice for `comap` to
have dense range under contraction alone: for the uniform contraction spectrum
`twoContainingPrimeIdeals` and the injective ring homomorphism `Int.castRingHom ℚ : ℤ →+* ℚ`, one
has `RingHom.ker (Int.castRingHom ℚ) ≤ kernel Set.univ`, yet `comap` does not have dense range
because `IdealSpace (twoContainingPrimeIdeals ℤ)` is nonempty while
`IdealSpace (twoContainingPrimeIdeals ℚ)` is empty. -/
theorem not_denseRange_comap_of_ker_le_kernel_univ :
    RingHom.ker (Int.castRingHom ℚ) ≤
        kernel (Set.univ : Set (IdealSpace (twoContainingPrimeIdeals ℤ))) ∧
      ¬ DenseRange (comap (Int.castRingHom ℚ)
          (hasContractionProperty_twoContainingPrimeIdeals (Int.castRingHom ℚ))) := by
  refine ⟨?_, fun hdense ↦ ?_⟩
  · have hker : RingHom.ker (Int.castRingHom ℚ) = ⊥ := by ext n; simp [RingHom.mem_ker]
    rw [hker]; exact bot_le
  · have hempty : IsEmpty (IdealSpace (twoContainingPrimeIdeals ℚ)) :=
      ⟨fun b ↦ b.mem.1.ne_top <|
        Ideal.eq_top_of_isUnit_mem b.asIdeal b.mem.2 (IsUnit.mk0 (2 : ℚ) (by norm_num))⟩
    have hrange : Set.range (comap (Int.castRingHom ℚ)
        (hasContractionProperty_twoContainingPrimeIdeals (Int.castRingHom ℚ))) = ∅ :=
      Set.range_eq_empty _
    have h2prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by omega : (2 : ℤ) ≠ 0)).mpr prime_two_int
    let s2 : IdealSpace (twoContainingPrimeIdeals ℤ) :=
      ⟨Ideal.span {(2 : ℤ)}, h2prime, Ideal.subset_span rfl⟩
    have hs2 : s2 ∈ closure (Set.range (comap (Int.castRingHom ℚ)
        (hasContractionProperty_twoContainingPrimeIdeals (Int.castRingHom ℚ)))) := by
      rw [hdense.closure_range]; trivial
    rw [hrange, closure_empty] at hs2
    exact hs2

end Density

/-! ### Localization of Ideal Spaces and Statement Discrepancy 3 -/

section Localization

variable {R : Type*} [CommRing R]

/-- The subset $\mathtt{X}(R) \setminus S$ of `IdealSpace X` consisting of ideals in `X` disjoint
from a multiplicative submonoid `S` of `R`. -/
def disjointSubmonoid (X : Set (Ideal R)) (S : Submonoid R) : Set (IdealSpace X) :=
  {s | Disjoint (s.asIdeal : Set R) (S : Set R)}

lemma disjointSubmonoid_def (X : Set (Ideal R)) (S : Submonoid R) :
    disjointSubmonoid X S = {s | Disjoint (s.asIdeal : Set R) (S : Set R)} := by rfl

@[simp, grind =] theorem mem_disjointSubmonoid {X : Set (Ideal R)} {S : Submonoid R}
    {s : IdealSpace X} :
    s ∈ disjointSubmonoid X S ↔ Disjoint (s.asIdeal : Set R) (S : Set R) := Iff.rfl

/-- Whenever `⊤ ∉ X'`, contracting an ideal in `IdealSpace X'` from `Localization S` to `R` yields
an ideal disjoint from `S`. -/
theorem comap_localization_mem_disjointSubmonoid {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S)))
    (hX' : (⊤ : Ideal (Localization S)) ∉ X') (b : IdealSpace X') :
    comap (algebraMap R (Localization S)) hf b ∈ disjointSubmonoid X S := by
  rw [mem_disjointSubmonoid, comap_asIdeal, disjoint_comm]
  exact (IsLocalization.disjoint_under_iff S (Localization S) b.asIdeal).mpr
    (fun htop ↦ hX' (htop ▸ b.mem))

/-- The contraction map `comap (algebraMap R (Localization S)) hf` on `IdealSpace X'` is always
injective. -/
theorem comap_localization_injective {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S))) :
    Function.Injective (comap (algebraMap R (Localization S)) hf) := by
  intro b₁ b₂ h
  apply IdealSpace.ext
  have hcongr : b₁.asIdeal.under R = b₂.asIdeal.under R := congrArg asIdeal h
  rw [← IsLocalization.map_under S (Localization S) b₁.asIdeal,
    ← IsLocalization.map_under S (Localization S) b₂.asIdeal, hcongr]

/-- The canonical contraction map $\mathtt{X}(R_S) \to \mathtt{X}(R) \setminus S$ induced by
`algebraMap R (Localization S)` under `HasContractionProperty` and `⊤ ∉ X'`. -/
def comapLocalization {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S)))
    (hX' : (⊤ : Ideal (Localization S)) ∉ X') :
    IdealSpace X' → disjointSubmonoid X S :=
  fun b ↦ ⟨comap (algebraMap R (Localization S)) hf b,
    comap_localization_mem_disjointSubmonoid hf hX' b⟩

lemma comapLocalization_def {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S)))
    (hX' : (⊤ : Ideal (Localization S)) ∉ X') :
    comapLocalization hf hX' =
      fun b ↦ ⟨comap (algebraMap R (Localization S)) hf b,
        comap_localization_mem_disjointSubmonoid hf hX' b⟩ := by rfl

@[simp, grind =] theorem comapLocalization_coe {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S)))
    (hX' : (⊤ : Ideal (Localization S)) ∉ X') (b : IdealSpace X') :
    ((comapLocalization hf hX' b : disjointSubmonoid X S) : IdealSpace X) =
      comap (algebraMap R (Localization S)) hf b := by rfl

/-- The canonical localization map `comapLocalization hf hX'` is always continuous. -/
@[fun_prop] theorem continuous_comapLocalization {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S)))
    (hX' : (⊤ : Ideal (Localization S)) ∉ X') :
    Continuous (comapLocalization hf hX') :=
  (continuous_comap (algebraMap R (Localization S)) hf).subtype_mk _

/-- The canonical localization map `comapLocalization hf hX'` is always injective. -/
theorem comapLocalization_injective {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))}
    (hf : HasContractionProperty X X' (algebraMap R (Localization S)))
    (hX' : (⊤ : Ideal (Localization S)) ∉ X') :
    Function.Injective (comapLocalization hf hX') :=
  fun _ _ h ↦ comap_localization_injective hf (congrArg Subtype.val h)

/-- Compatibility condition between spectra `X` on `R` and `X'` on `Localization S` needed for the
canonical localization homeomorphism $\mathtt{X}(R_S) \simeq \mathtt{X}(R) \setminus S$:
(1) `X` and `X'` satisfy the contraction-ideal property along `algebraMap R (Localization S)`,
(2) `⊤ ∉ X'`, and
(3) every ideal `a ∈ X` disjoint from `S` extends to an ideal in `X'` and is `S`-saturated. -/
structure IsLocalizationCompatible (X : Set (Ideal R)) (S : Submonoid R)
    (X' : Set (Ideal (Localization S))) : Prop where
  /-- Contraction of ideals in `X'` along `algebraMap R (Localization S)` lands in `X`. -/
  hasContraction : HasContractionProperty X X' (algebraMap R (Localization S))
  /-- The improper ideal `⊤` does not belong to `X'`. -/
  top_notMem : (⊤ : Ideal (Localization S)) ∉ X'
  /-- Extension and `S`-saturation for ideals in `X` disjoint from `S`. -/
  map_mem_and_saturated :
    ∀ a ∈ X, Disjoint (a : Set R) (S : Set R) →
      a.map (algebraMap R (Localization S)) ∈ X' ∧
        (a.map (algebraMap R (Localization S))).comap (algebraMap R (Localization S)) = a

/-- Canonical homeomorphism between `IdealSpace X'` over `Localization S` and the subspace
`disjointSubmonoid X S` of `IdealSpace X`, under `IsLocalizationCompatible X S X'`. -/
def homeomorphLocalizationOfCompatible {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))} (hcompat : IsLocalizationCompatible X S X') :
    IdealSpace X' ≃ₜ disjointSubmonoid X S where
  toFun := comapLocalization hcompat.hasContraction hcompat.top_notMem
  invFun s := ⟨s.1.asIdeal.map (algebraMap R (Localization S)),
    (hcompat.map_mem_and_saturated s.1.asIdeal s.1.mem s.2).1⟩
  left_inv b := IdealSpace.ext (IsLocalization.map_under S (Localization S) b.asIdeal)
  right_inv s := Subtype.ext <| IdealSpace.ext <|
    (hcompat.map_mem_and_saturated s.1.asIdeal s.1.mem s.2).2
  continuous_toFun := continuous_comapLocalization hcompat.hasContraction hcompat.top_notMem
  continuous_invFun := by
    let e : IdealSpace X' ≃ disjointSubmonoid X S :=
      { toFun := comapLocalization hcompat.hasContraction hcompat.top_notMem
        invFun := fun s ↦ ⟨s.1.asIdeal.map (algebraMap R (Localization S)),
          (hcompat.map_mem_and_saturated s.1.asIdeal s.1.mem s.2).1⟩
        left_inv := fun b ↦ IdealSpace.ext (IsLocalization.map_under S (Localization S) b.asIdeal)
        right_inv := fun s ↦ Subtype.ext <| IdealSpace.ext <|
          (hcompat.map_mem_and_saturated s.1.asIdeal s.1.mem s.2).2 }
    have himg_hull : ∀ a : Ideal (Localization S),
        e '' hull X' a = Subtype.val ⁻¹' hull X (a.comap (algebraMap R (Localization S))) := by
      intro a; ext s; simp only [Set.mem_image, Set.mem_preimage, mem_hull]
      refine ⟨fun ⟨_, hab, h⟩ ↦ h ▸ Ideal.comap_mono hab,
        fun has ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩⟩
      change a ≤ s.1.asIdeal.map (algebraMap R (Localization S))
      rw [← IsLocalization.map_under S (Localization S) a]
      exact Ideal.map_mono has
    rw [continuous_iff_isClosed]
    intro C hC
    change IsClosed (e.symm ⁻¹' C)
    rw [← e.image_eq_preimage_symm]
    obtain ⟨𝒞, h𝒞, rfl⟩ := isClosed_iff_eq_sInter_basicCloseds.mp hC
    by_cases hne : 𝒞.Nonempty
    · rw [Set.sInter_eq_biInter, e.injective.injOn.image_biInter_eq hne]
      refine isClosed_biInter fun B hB ↦ ?_
      obtain ⟨t, rfl⟩ := (mem_basicCloseds_iff _).mp (h𝒞 hB)
      rw [Set.image_iUnion₂]
      exact t.finite_toSet.isClosed_biUnion fun a _ ↦ by
        rw [himg_hull a]; exact (isClosed_hull X _).preimage continuous_subtype_val
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sInter_empty, Set.image_univ,
        Equiv.range_eq_univ]
      exact isClosed_univ

@[simp, grind =] theorem homeomorphLocalizationOfCompatible_apply_coe
    {X : Set (Ideal R)} {S : Submonoid R} {X' : Set (Ideal (Localization S))}
    (hcompat : IsLocalizationCompatible X S X') (b : IdealSpace X') :
    ((homeomorphLocalizationOfCompatible hcompat b : disjointSubmonoid X S) : IdealSpace X) =
      comap (algebraMap R (Localization S)) hcompat.hasContraction b := by rfl

@[simp, grind =] theorem homeomorphLocalizationOfCompatible_symm_apply_asIdeal
    {X : Set (Ideal R)} {S : Submonoid R} {X' : Set (Ideal (Localization S))}
    (hcompat : IsLocalizationCompatible X S X') (s : disjointSubmonoid X S) :
    ((homeomorphLocalizationOfCompatible hcompat).symm s).asIdeal =
      s.1.asIdeal.map (algebraMap R (Localization S)) := by rfl

/-- Under `IsLocalizationCompatible X S X'`, the canonical localization map `comapLocalization`
is a closed map. -/
theorem isClosedMap_comapLocalization_of_compatible {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))} (hcompat : IsLocalizationCompatible X S X') :
    IsClosedMap (comapLocalization hcompat.hasContraction hcompat.top_notMem) :=
  (homeomorphLocalizationOfCompatible hcompat).isClosedMap

/-- Under `IsLocalizationCompatible X S X'`, the canonical localization map `comapLocalization`
is a closed topological embedding. -/
theorem isClosedEmbedding_comapLocalization_of_compatible {X : Set (Ideal R)} {S : Submonoid R}
    {X' : Set (Ideal (Localization S))} (hcompat : IsLocalizationCompatible X S X') :
    Topology.IsClosedEmbedding (comapLocalization hcompat.hasContraction hcompat.top_notMem) :=
  (homeomorphLocalizationOfCompatible hcompat).isClosedEmbedding

/-- Prime ideals satisfy `IsLocalizationCompatible` for every multiplicative submonoid `S`. -/
theorem isLocalizationCompatible_primeIdeals (S : Submonoid R) :
    IsLocalizationCompatible (primeIdeals R) S (primeIdeals (Localization S)) where
  hasContraction := hasContractionProperty_primeIdeals _
  top_notMem := top_notMem_primeIdeals _
  map_mem_and_saturated a ha hdisj := by
    rw [mem_primeIdeals] at ha ⊢
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint S (Localization S) a ha hdisj.symm,
      IsLocalization.under_map_of_isPrime_disjoint S (Localization S) ha hdisj.symm⟩

/-- Primary ideals satisfy `IsLocalizationCompatible` for every multiplicative submonoid `S`. -/
theorem isLocalizationCompatible_primaryIdeals (S : Submonoid R) :
    IsLocalizationCompatible (primaryIdeals R) S (primaryIdeals (Localization S)) where
  hasContraction := hasContractionProperty_primaryIdeals _
  top_notMem := top_notMem_primaryIdeals _
  map_mem_and_saturated a ha hdisj := by
    rw [mem_primaryIdeals] at ha ⊢
    have hsat := IsLocalization.under_map_of_isPrimary_disjoint S (Localization S) ha hdisj.symm
    refine ⟨?_, hsat⟩
    rw [Ideal.isPrimary_iff]
    refine ⟨(IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) a).mpr
      hdisj.symm, fun {x y} hxy ↦ ?_⟩
    obtain ⟨rx, sx, rfl⟩ := IsLocalization.exists_mk'_eq S x
    obtain ⟨ry, sy, rfl⟩ := IsLocalization.exists_mk'_eq S y
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_iff] at hxy
    have hrxy : rx * ry ∈ a := hsat ▸ (hxy : rx * ry ∈
      (a.map (algebraMap R (Localization S))).under R)
    rcases (Ideal.isPrimary_iff.mp ha).2 hrxy with hrx | hry
    · exact Or.inl (IsLocalization.mk'_mem_iff.mpr (Ideal.mem_map_of_mem _ hrx))
    · right
      rw [← IsLocalization.map_radical S (Localization S) a, IsLocalization.mk'_mem_iff]
      exact Ideal.mem_map_of_mem _ hry

/-- Unconditional localization homeomorphism $\mathtt{Spc}(R_S) \simeq \mathtt{Spc}(R) \setminus S$
for prime ideals. -/
def homeomorphLocalizationPrimeIdeals (S : Submonoid R) :
    IdealSpace (primeIdeals (Localization S)) ≃ₜ disjointSubmonoid (primeIdeals R) S :=
  homeomorphLocalizationOfCompatible (isLocalizationCompatible_primeIdeals S)

/-- Unconditional localization homeomorphism $\mathtt{Prm}(R_S) \simeq \mathtt{Prm}(R) \setminus S$
for primary ideals. -/
def homeomorphLocalizationPrimaryIdeals (S : Submonoid R) :
    IdealSpace (primaryIdeals (Localization S)) ≃ₜ disjointSubmonoid (primaryIdeals R) S :=
  homeomorphLocalizationOfCompatible (isLocalizationCompatible_primaryIdeals S)

/-! #### Counterexamples for Statement Discrepancy 3 (Localization Fails Without Saturation) -/

private lemma span_six_disjoint_powers_two :
    Disjoint ((Ideal.span {(6 : ℤ)} : Ideal ℤ) : Set ℤ) ((Submonoid.powers (2 : ℤ)) : Set ℤ) := by
  rw [Set.disjoint_left]; rintro x hx ⟨n, rfl⟩
  have h6 : (6 : ℤ) ∣ _ := Ideal.mem_span_singleton.mp hx
  have h32 : (3 : ℤ) ∣ 2 := prime_three_int.dvd_of_dvd_pow (dvd_trans ⟨2, by ring⟩ h6); omega

private lemma span_six_not_eq_comap_localization_powers_two
    (b : Ideal (Localization (Submonoid.powers (2 : ℤ)))) :
    b.comap (algebraMap ℤ (Localization (Submonoid.powers (2 : ℤ)))) ≠ Ideal.span {(6 : ℤ)} := by
  intro hEq
  have h6 : (6 : ℤ) ∈ b.comap (algebraMap ℤ (Localization (Submonoid.powers (2 : ℤ)))) :=
    hEq.symm ▸ Ideal.subset_span rfl
  have h2unit : IsUnit (algebraMap ℤ (Localization (Submonoid.powers (2 : ℤ))) 2) :=
    IsLocalization.map_units _ ⟨2, Submonoid.mem_powers 2⟩
  have h3b : algebraMap ℤ (Localization (Submonoid.powers (2 : ℤ))) 3 ∈ b := by
    rw [← Ideal.unit_mul_mem_iff_mem b h2unit, ← map_mul]; exact h6
  have h3 := Ideal.mem_span_singleton.mp (hEq ▸ h3b : (3 : ℤ) ∈ Ideal.span {(6 : ℤ)})
  omega

/-- Counterexample showing that localization contraction need not be surjective onto
`disjointSubmonoid` on the standard contraction spectrum `properIdeals`: for `R = ℤ` and
`S = Submonoid.powers 2`, the proper ideal `6ℤ` is disjoint from `S` yet does not lie in the range
of `comap (algebraMap ℤ (Localization S))`. -/
theorem not_surjective_comap_localization_properIdeals_int :
    ¬ disjointSubmonoid (properIdeals ℤ) (Submonoid.powers (2 : ℤ)) ⊆
      Set.range (comap (algebraMap ℤ (Localization (Submonoid.powers (2 : ℤ))))
        (hasContractionProperty_properIdeals _)) := fun hsub ↦
  let s6 : IdealSpace (properIdeals ℤ) := ⟨Ideal.span {(6 : ℤ)}, span_ne_top_int (by omega)⟩
  let ⟨b, hb⟩ := hsub (a := s6) span_six_disjoint_powers_two
  span_six_not_eq_comap_localization_powers_two b.asIdeal (congrArg asIdeal hb)

private lemma span_six_mem_radicalIdeals_int : Ideal.span {(6 : ℤ)} ∈ radicalIdeals ℤ := by
  have h2p : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by omega : (2 : ℤ) ≠ 0)).mpr prime_two_int
  have h3p : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by omega : (3 : ℤ) ≠ 0)).mpr prime_three_int
  have h6eq : Ideal.span {(6 : ℤ)} = Ideal.span {(2 : ℤ)} ⊓ Ideal.span {(3 : ℤ)} := by
    ext x; simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨3 * k, by omega⟩, ⟨2 * k, by omega⟩⟩,
      fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ↦ ⟨a - b, by omega⟩⟩
  exact ⟨span_ne_top_int (by omega), h6eq ▸ h2p.isRadical.inf h3p.isRadical⟩

/-- Counterexample showing that localization contraction need not be surjective onto
`disjointSubmonoid` on the standard contraction spectrum `radicalIdeals`: for `R = ℤ` and
`S = Submonoid.powers 2`, the radical ideal `6ℤ = 2ℤ ⊓ 3ℤ` is disjoint from `S` yet does not lie
in the range of `comap (algebraMap ℤ (Localization S))`. -/
theorem not_surjective_comap_localization_radicalIdeals_int :
    ¬ disjointSubmonoid (radicalIdeals ℤ) (Submonoid.powers (2 : ℤ)) ⊆
      Set.range (comap (algebraMap ℤ (Localization (Submonoid.powers (2 : ℤ))))
        (hasContractionProperty_radicalIdeals _)) := fun hsub ↦
  let s6 : IdealSpace (radicalIdeals ℤ) := ⟨Ideal.span {(6 : ℤ)}, span_six_mem_radicalIdeals_int⟩
  let ⟨b, hb⟩ := hsub (a := s6) span_six_disjoint_powers_two
  span_six_not_eq_comap_localization_powers_two b.asIdeal (congrArg asIdeal hb)

/-- Stronger topological counterexample for localization on the standard contraction spectrum
`properIdeals`: for `R = ZMod 6` and `S = Submonoid.powers (2 : ZMod 6)`, there is *no*
homeomorphism (nor even a bijection) between `IdealSpace (properIdeals (Localization S))` (1 point)
and `disjointSubmonoid (properIdeals (ZMod 6)) S` (2 points: `⊥` and `Ideal.span {3}`). -/
theorem not_nonempty_homeomorph_localization_properIdeals_zmod6 :
    ¬ Nonempty (IdealSpace (properIdeals (Localization (Submonoid.powers (2 : ZMod 6)))) ≃ₜ
      disjointSubmonoid (properIdeals (ZMod 6)) (Submonoid.powers (2 : ZMod 6))) := by
  rintro ⟨e⟩
  let S : Submonoid (ZMod 6) := Submonoid.powers (2 : ZMod 6)
  have hpow : ∀ n : ℕ, (2 : ZMod 6) ^ n = 1 ∨ (2 : ZMod 6) ^ n = 2 ∨ (2 : ZMod 6) ^ n = 4 := by
    intro n; induction n with
    | zero => decide
    | succ k ih => rw [pow_succ]; rcases ih with h | h | h <;> rw [h] <;> decide
  have hpow_ne : ∀ n : ℕ, (2 : ZMod 6) ^ n ≠ 0 ∧ (2 : ZMod 6) ^ n ≠ 3 := fun n ↦ by
    rcases hpow n with h | h | h <;> rw [h] <;> decide
  have hsub : Subsingleton (IdealSpace (properIdeals (Localization S))) := by
    refine ⟨fun b₁ b₂ ↦ comap_localization_injective (hasContractionProperty_properIdeals _) ?_⟩
    apply IdealSpace.ext
    have honly : ∀ b : IdealSpace (properIdeals (Localization S)),
        b.asIdeal.comap (algebraMap (ZMod 6) (Localization S)) = Ideal.span {(3 : ZMod 6)} := by
      intro b
      have hdisj := Set.disjoint_left.mp (comap_localization_mem_disjointSubmonoid
        (hasContractionProperty_properIdeals _) (top_notMem_properIdeals _) b)
      apply le_antisymm
      · intro x hx
        have hnotS : x ∉ (S : Set (ZMod 6)) := hdisj hx
        fin_cases x
        · exact zero_mem _
        · exact (hnotS ⟨0, rfl⟩).elim
        · exact (hnotS ⟨1, pow_one _⟩).elim
        · exact Ideal.subset_span rfl
        · exact (hnotS ⟨2, rfl⟩).elim
        · have h2x := (b.asIdeal.comap (algebraMap (ZMod 6) (Localization S))).mul_mem_left 2 hx
          change (2 : ZMod 6) * 5 ∈ b.asIdeal.comap (algebraMap (ZMod 6) (Localization S)) at h2x
          have h4 : (2 : ZMod 6) * 5 = 4 := by decide
          rw [h4] at h2x; exact (hdisj h2x ⟨2, rfl⟩).elim
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        have h2unit : IsUnit (algebraMap (ZMod 6) (Localization S) 2) :=
          IsLocalization.map_units _ ⟨2, Submonoid.mem_powers 2⟩
        rw [← Ideal.unit_mul_mem_iff_mem b.asIdeal h2unit, ← map_mul]
        have h23 : (2 : ZMod 6) * 3 = 0 := by decide
        rw [h23, map_zero]; exact zero_mem _
    exact (honly b₁).trans (honly b₂).symm
  have hbot_proper : (⊥ : Ideal (ZMod 6)) ∈ properIdeals (ZMod 6) := fun h ↦
    (by decide : (1 : ZMod 6) ≠ 0) (Ideal.mem_bot.mp (h ▸ Submodule.mem_top))
  have h3_proper : Ideal.span {(3 : ZMod 6)} ∈ properIdeals (ZMod 6) := fun htop ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 6) ∈ _)
    revert hr; fin_cases r <;> decide
  let y0 : disjointSubmonoid (properIdeals (ZMod 6)) S :=
    ⟨⟨⊥, hbot_proper⟩, Set.disjoint_left.mpr fun x hx ⟨n, (hn : (2 : ZMod 6) ^ n = x)⟩ ↦
      (hpow_ne n).1 (hn ▸ Ideal.mem_bot.mp hx)⟩
  let y3 : disjointSubmonoid (properIdeals (ZMod 6)) S :=
    ⟨⟨Ideal.span {(3 : ZMod 6)}, h3_proper⟩,
      Set.disjoint_left.mpr fun x hx ⟨n, (hn : (2 : ZMod 6) ^ n = x)⟩ ↦ by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
        have h03 : (2 : ZMod 6) ^ n = 0 ∨ (2 : ZMod 6) ^ n = 3 := by
          rw [hn, hr]; fin_cases r <;> decide
        exact h03.elim (hpow_ne n).1 (hpow_ne n).2⟩
  have hspan_eq : (⊥ : Ideal (ZMod 6)) = Ideal.span {(3 : ZMod 6)} :=
    congrArg (fun y ↦ y.1.asIdeal) (e.symm.injective (Subsingleton.elim (e.symm y0) (e.symm y3)))
  exact (by decide : (3 : ZMod 6) ≠ 0) (Ideal.mem_bot.mp (hspan_eq ▸ Ideal.subset_span rfl))

private lemma nat_eq_of_span_eq_int {a b : ℕ}
    (h : (Ideal.span {(a : ℤ)} : Ideal ℤ) = Ideal.span {(b : ℤ)}) : a = b := by
  simpa using Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp h)

private lemma finite_hull_int_of_ne_bot {X : Set (Ideal ℤ)} {a : Ideal ℤ} (ha : a ≠ ⊥) :
    (hull X a).Finite := by
  have hle : {I : Ideal ℤ | a ≤ I}.Finite := by
    obtain ⟨n, rfl⟩ := Submodule.IsPrincipal.principal a
    have hn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h0 ↦ ha (by simp [h0])
    have hsub : {I : Ideal ℤ | Ideal.span {n} ≤ I} ⊆
        (fun d : ℕ ↦ Ideal.span {(d : ℤ)}) '' (n.natAbs.divisors : Set ℕ) := fun I hI ↦ by
      obtain ⟨m, rfl⟩ := Submodule.IsPrincipal.principal I
      exact ⟨m.natAbs, Finset.mem_coe.mpr (Nat.mem_divisors.mpr
        ⟨Int.natAbs_dvd_natAbs.mpr (Ideal.span_singleton_le_span_singleton.mp hI), hn0⟩),
        Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs m).symm⟩
    exact ((n.natAbs.divisors.finite_toSet).image _).subset hsub
  exact hle.preimage asIdeal_injective.injOn

private lemma finite_of_isClosed_ne_univ_disjointSubmonoid_int {X : Set (Ideal ℤ)}
    {S : Submonoid ℤ} {C : Set (disjointSubmonoid X S)} (hC : IsClosed C) (hne : C ≠ Set.univ) :
    C.Finite := by
  obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.mp hC
  obtain ⟨𝒞, h𝒞, rfl⟩ := isClosed_iff_eq_sInter_basicCloseds.mp hK
  have hnot : ∃ B ∈ 𝒞, ¬ (Subtype.val '' (Set.univ : Set (disjointSubmonoid X S)) ⊆ B) := by
    by_contra hall; push Not at hall
    exact hne <| by
      ext y; simp only [Set.mem_preimage, Set.mem_sInter, Set.mem_univ, iff_true]
      exact fun B hB ↦ hall B hB ⟨y, Set.mem_univ y, rfl⟩
  obtain ⟨B, hB𝒞, hnotB⟩ := hnot
  obtain ⟨t, rfl⟩ := (mem_basicCloseds_iff X).mp (h𝒞 hB𝒞)
  have hbot : (⊥ : Ideal ℤ) ∉ t := fun hmem ↦ hnotB fun x _ ↦ Set.mem_biUnion hmem (by simp)
  have hBfin : (⋃ a ∈ t, hull X a).Finite :=
    t.finite_toSet.biUnion fun a ha ↦ finite_hull_int_of_ne_bot fun h0 ↦ hbot (h0 ▸ ha)
  exact (hBfin.preimage Subtype.val_injective.injOn).subset
    (Set.preimage_mono (Set.sInter_subset_of_mem hB𝒞))

private lemma odd_prime_span_isPrime_and_disjoint {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (Ideal.span {(p : ℤ)}).IsPrime ∧
      Disjoint (Submonoid.powers (2 : ℤ) : Set ℤ) (Ideal.span {(p : ℤ)} : Set ℤ) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨(Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr hp_int, ?_⟩
  rw [Set.disjoint_left]; rintro x ⟨n, rfl⟩ hx
  rcases (Nat.dvd_prime Nat.prime_two).mp
      (Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hx))) with h1 | h2
  · exact hp.ne_one h1
  · exact hp2 h2

private lemma infinite_idealSpace_localization_powers_two
    {X' : Set (Ideal (Localization (Submonoid.powers (2 : ℤ))))}
    (hprime : primeIdeals (Localization (Submonoid.powers (2 : ℤ))) ⊆ X') :
    Infinite (IdealSpace X') := by
  let S : Submonoid ℤ := Submonoid.powers (2 : ℤ)
  have hinf_odd : {p : ℕ | Nat.Prime p ∧ p ≠ 2}.Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  let f : {p : ℕ // Nat.Prime p ∧ p ≠ 2} → IdealSpace X' := fun p ↦
    ⟨(Ideal.span {(p.1 : ℤ)}).map (algebraMap ℤ (Localization S)), hprime <|
      let h := odd_prime_span_isPrime_and_disjoint p.2.1 p.2.2
      IsLocalization.isPrime_of_isPrime_disjoint S (Localization S) _ h.1 h.2⟩
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    have hcomap := congrArg
      (fun s : IdealSpace X' ↦ s.asIdeal.comap (algebraMap ℤ (Localization S))) hpq
    have hsat : ∀ r : {p : ℕ // Nat.Prime p ∧ p ≠ 2},
        (f r).asIdeal.comap (algebraMap ℤ (Localization S)) = Ideal.span {(r.1 : ℤ)} := fun r ↦
      let h := odd_prime_span_isPrime_and_disjoint r.2.1 r.2.2
      IsLocalization.under_map_of_isPrime_disjoint S (Localization S) h.1 h.2
    rw [hsat p, hsat q] at hcomap; exact Subtype.ext (nat_eq_of_span_eq_int hcomap)
  exact @Infinite.of_injective _ _ hinf_odd.to_subtype f hf_inj

private lemma surjective_of_isClosedMap_injective_localization_int {X : Set (Ideal ℤ)}
    {X' : Set (Ideal (Localization (Submonoid.powers (2 : ℤ))))}
    (hprime : primeIdeals (Localization (Submonoid.powers (2 : ℤ))) ⊆ X')
    {g : IdealSpace X' → disjointSubmonoid X (Submonoid.powers (2 : ℤ))}
    (hclosed : IsClosedMap g) (hinj : Function.Injective g) : Function.Surjective g := by
  have hinf := infinite_idealSpace_localization_powers_two hprime
  rw [← Set.range_eq_univ]; by_contra hne
  exact (@Set.infinite_range_of_injective _ _ hinf g hinj) <|
    finite_of_isClosed_ne_univ_disjointSubmonoid_int
      (Set.image_univ (f := g) ▸ hclosed _ isClosed_univ) hne

/-- Direct counterexample showing that the canonical localization map `comapLocalization` fails to
be a closed map on `properIdeals ℤ` at `S = Submonoid.powers 2`. -/
theorem not_isClosedMap_comapLocalization_properIdeals_int :
    ¬ IsClosedMap (comapLocalization (X := properIdeals ℤ) (S := Submonoid.powers (2 : ℤ))
      (X' := properIdeals _) (hasContractionProperty_properIdeals _)
      (top_notMem_properIdeals _)) := fun hclosed ↦ by
  have hsurj := surjective_of_isClosedMap_injective_localization_int
    (fun _ h ↦ h.ne_top) hclosed (comapLocalization_injective _ _)
  exact not_surjective_comap_localization_properIdeals_int fun s hs ↦
    let ⟨b, hb⟩ := hsurj ⟨s, hs⟩; ⟨b, congrArg Subtype.val hb⟩

/-- Direct counterexample showing that the canonical localization map `comapLocalization` fails to
be a closed map on `radicalIdeals ℤ` at `S = Submonoid.powers 2`. -/
theorem not_isClosedMap_comapLocalization_radicalIdeals_int :
    ¬ IsClosedMap (comapLocalization (X := radicalIdeals ℤ) (S := Submonoid.powers (2 : ℤ))
      (X' := radicalIdeals _) (hasContractionProperty_radicalIdeals _)
      (top_notMem_radicalIdeals _)) := fun hclosed ↦ by
  have hsurj := surjective_of_isClosedMap_injective_localization_int
    (primeIdeals_subset_radicalIdeals _) hclosed (comapLocalization_injective _ _)
  exact not_surjective_comap_localization_radicalIdeals_int fun s hs ↦
    let ⟨b, hb⟩ := hsurj ⟨s, hs⟩; ⟨b, congrArg Subtype.val hb⟩

private lemma exists_nat_span_eq_int (I : Ideal ℤ) : ∃ m : ℕ, I = Ideal.span {(m : ℤ)} := by
  obtain ⟨n, rfl⟩ := Submodule.IsPrincipal.principal I
  exact ⟨n.natAbs, Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs n)⟩

private lemma closure_singleton_eq_hull_local {X : Set (Ideal R)} (s : IdealSpace X) :
    closure ({s} : Set (IdealSpace X)) = hull X s.asIdeal := by
  refine Subset.antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr (mem_hull.mpr le_rfl)) (isClosed_hull X _)) ?_
  intro t ht
  rw [(isClosedBasis_basicCloseds X).closure_eq_sInter, Set.mem_sInter]
  rintro _ ⟨⟨u, rfl⟩, hs⟩
  obtain ⟨a, hau, hsa⟩ := Set.mem_iUnion₂.mp (hs rfl)
  exact Set.mem_iUnion₂.mpr ⟨a, hau, mem_hull.mpr (le_trans hsa ht)⟩

private lemma exists_two_distinct_prime_factors_of_isRadical {m : ℕ} (hm2 : 2 ≤ m)
    (hm_np : ¬ Nat.Prime m) (hrad : (Ideal.span {(m : ℤ)}).IsRadical) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ∣ m ∧ q ∣ m ∧ p ≠ m ∧ q ≠ m ∧ p ≠ q := by
  let p := m.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hp_ne_m : p ≠ m := fun h ↦ hm_np (h ▸ hp_prime)
  let k := m / p
  have hmk : p * k = m := Nat.mul_div_cancel' hp_dvd
  have hk2 : 2 ≤ k := by
    by_contra hklt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with hk0 | hk1
    · rw [hk0, mul_zero] at hmk; omega
    · rw [hk1, mul_one] at hmk; exact hp_ne_m hmk
  let q := k.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
  refine ⟨p, q, hp_prime, hq_prime, hp_dvd, dvd_trans hq_dvd_k ⟨p, by rw [mul_comm, hmk]⟩,
    hp_ne_m, fun h ↦ hm_np (h ▸ hq_prime), fun hpq ↦ ?_⟩
  obtain ⟨r, hr⟩ := hpq ▸ hq_dvd_k
  have hm_eq : m = p * (p * r) := by rw [← hmk, hr]
  have hpr_sq : ((p : ℤ) * (r : ℤ)) ^ 2 ∈ Ideal.span {(m : ℤ)} :=
    Ideal.mem_span_singleton.mpr ⟨r, by push_cast [hm_eq]; ring⟩
  have hm_le_pr : m ≤ p * r := Nat.le_of_dvd (by omega)
    (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp (hrad ⟨2, hpr_sq⟩)))
  have hp2 : 2 ≤ p := hp_prime.two_le
  nlinarith

/-- Counterexample refuting the literal existential statement of Proposition 3.7(iv) on the
standard contraction spectrum `radicalIdeals`: for `R = ℤ` and `S = Submonoid.powers 2`, there
exists *no* closed, continuous, injective map from `IdealSpace (radicalIdeals (Localization S))`
to `disjointSubmonoid (radicalIdeals ℤ) S` (any such map would be a homeomorphism, yet `6ℤ` has a
two-point closure `{6ℤ, 3ℤ}` in the target while no point in the domain does). -/
theorem not_exists_isClosedMap_continuous_injective_localization_radicalIdeals_int :
    ¬ ∃ g : IdealSpace (radicalIdeals (Localization (Submonoid.powers (2 : ℤ)))) →
        disjointSubmonoid (radicalIdeals ℤ) (Submonoid.powers (2 : ℤ)),
      IsClosedMap g ∧ Continuous g ∧ Function.Injective g := by
  rintro ⟨g, hg_closed, hg_cont, hg_inj⟩
  let S : Submonoid ℤ := Submonoid.powers (2 : ℤ)
  let R_S := Localization S
  have hg_surj := surjective_of_isClosedMap_injective_localization_int
    (primeIdeals_subset_radicalIdeals _) hg_closed hg_inj
  let e : IdealSpace (radicalIdeals R_S) ≃ₜ disjointSubmonoid (radicalIdeals ℤ) S :=
    (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).toHomeomorphOfIsInducing
      (Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
        ⟨hg_cont, hg_inj, hg_closed⟩).isInducing
  have h3_spec := odd_prime_span_isPrime_and_disjoint (by decide : Nat.Prime 3) (by decide)
  let s6 : disjointSubmonoid (radicalIdeals ℤ) S :=
    ⟨⟨Ideal.span {(6 : ℤ)}, span_six_mem_radicalIdeals_int⟩, span_six_disjoint_powers_two⟩
  let s3 : disjointSubmonoid (radicalIdeals ℤ) S :=
    ⟨⟨Ideal.span {(3 : ℤ)}, primeIdeals_subset_radicalIdeals ℤ h3_spec.1⟩, h3_spec.2.symm⟩
  have hs3_ne_s6 : s3 ≠ s6 := fun h ↦ (by decide : (3 : ℕ) ≠ 6)
    (nat_eq_of_span_eq_int (congrArg (fun y ↦ y.1.asIdeal) h))
  have hs3_cl : s3 ∈ closure ({s6} : Set (disjointSubmonoid (radicalIdeals ℤ) S)) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
      Set.image_singleton, closure_singleton_eq_hull_local, mem_hull,
      Ideal.span_singleton_le_span_singleton]
    norm_num
  have hcl_sub : ∀ y ∈ closure ({s6} : Set (disjointSubmonoid (radicalIdeals ℤ) S)),
      y = s3 ∨ y = s6 := fun y hy ↦ by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
      Set.image_singleton, closure_singleton_eq_hull_local, mem_hull] at hy
    obtain ⟨d, hd⟩ := exists_nat_span_eq_int y.1.asIdeal
    have hd_dvd : d ∣ 6 := by
      rw [hd, Ideal.span_singleton_le_span_singleton] at hy; exact Int.ofNat_dvd.mp hy
    have hd_le : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd
    interval_cases d
    · norm_num at hd_dvd
    · exfalso; apply y.1.mem.1; rw [hd]; simp
    · exfalso; exact Set.disjoint_left.mp y.2 (hd ▸ Ideal.subset_span rfl) ⟨1, pow_one _⟩
    · exact Or.inl (Subtype.ext (IdealSpace.ext hd))
    · norm_num at hd_dvd
    · norm_num at hd_dvd
    · exact Or.inr (Subtype.ext (IdealSpace.ext hd))
  let b := e.symm s6
  have himg_cl : closure ({b} : Set (IdealSpace (radicalIdeals R_S))) =
      e.symm '' closure ({s6} : Set (disjointSubmonoid (radicalIdeals ℤ) S)) := by
    simpa [b] using (e.symm.image_closure {s6}).symm
  have hb_cl : ∀ c ∈ closure ({b} : Set (IdealSpace (radicalIdeals R_S))),
      c = e.symm s3 ∨ c = b := fun c hc ↦ by
    rw [himg_cl] at hc; obtain ⟨y, hy, rfl⟩ := hc
    rcases hcl_sub y hy with rfl | rfl <;> simp [b]
  have hc3_cl : e.symm s3 ∈ closure ({b} : Set (IdealSpace (radicalIdeals R_S))) :=
    himg_cl ▸ ⟨s3, hs3_cl, rfl⟩
  have hc3_ne_b : e.symm s3 ≠ b := fun h ↦ hs3_ne_s6 (e.symm.injective h)
  let a : Ideal ℤ := b.asIdeal.comap (algebraMap ℤ R_S)
  have ha_map : a.map (algebraMap ℤ R_S) = b.asIdeal := IsLocalization.map_under S R_S b.asIdeal
  by_cases ha_bot : a = ⊥
  · have hb_bot : b.asIdeal = ⊥ := by rw [← ha_map, ha_bot, Ideal.map_bot]
    have hinf := infinite_idealSpace_localization_powers_two (primeIdeals_subset_radicalIdeals _)
    have hcl_univ : closure ({b} : Set (IdealSpace (radicalIdeals R_S))) = Set.univ := by
      rw [closure_singleton_eq_hull_local, hb_bot, hull_bot]
    exact (@Set.infinite_univ _ hinf) <| ({e.symm s3, b} : Set _).toFinite.subset
      fun c _ ↦ hb_cl c (hcl_univ ▸ Set.mem_univ c)
  · obtain ⟨m, hm⟩ := exists_nat_span_eq_int a
    have hm0 : m ≠ 0 := fun h0 ↦ ha_bot (by rw [hm, h0]; simp)
    have hm1 : m ≠ 1 := fun h1 ↦
      Ideal.comap_ne_top (algebraMap ℤ R_S) b.mem.1 (by change a = ⊤; rw [hm, h1]; simp)
    have hm2 : 2 ≤ m := by omega
    by_cases hm_prime : Nat.Prime m
    · have hle : a ≤ (e.symm s3).asIdeal.comap (algebraMap ℤ R_S) := by
        rw [closure_singleton_eq_hull_local, mem_hull] at hc3_cl; exact Ideal.comap_mono hc3_cl
      obtain ⟨d, hd⟩ := exists_nat_span_eq_int ((e.symm s3).asIdeal.comap (algebraMap ℤ R_S))
      have hd_dvd : d ∣ m := by
        rw [hm, hd, Ideal.span_singleton_le_span_singleton] at hle; exact Int.ofNat_dvd.mp hle
      rcases (Nat.dvd_prime hm_prime).mp hd_dvd with hd1 | hdm
      · apply Ideal.comap_ne_top (algebraMap ℤ R_S) (e.symm s3).mem.1; rw [hd, hd1]; simp
      · apply hc3_ne_b; apply comap_localization_injective (hasContractionProperty_radicalIdeals _)
        apply IdealSpace.ext; rw [comap_asIdeal, comap_asIdeal, hd, hdm, ← hm]
    · have h_not_two_dvd : ∀ r : ℕ, Nat.Prime r → r ∣ m → r ≠ 2 := fun r _ ⟨k, hk⟩ hr2 ↦ by
        subst hr2
        have h2unit : IsUnit (algebraMap ℤ R_S 2) :=
          IsLocalization.map_units R_S ⟨2, Submonoid.mem_powers 2⟩
        have hk_mem : (k : ℤ) ∈ a := by
          change algebraMap ℤ R_S (k : ℤ) ∈ b.asIdeal
          rw [← Ideal.unit_mul_mem_iff_mem b.asIdeal h2unit, ← map_mul]
          change (2 : ℤ) * (k : ℤ) ∈ a
          rw [hm, Ideal.mem_span_singleton]; exact ⟨1, by push_cast [hk]; ring⟩
        have hm_le_k : m ≤ k := Nat.le_of_dvd (by omega)
          (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp (hm ▸ hk_mem)))
        omega
      obtain ⟨p, q, hp_prime, hq_prime, hp_dvd, hq_dvd, hp_ne_m, hq_ne_m, hp_ne_q⟩ :=
        exists_two_distinct_prime_factors_of_isRadical hm2 hm_prime (hm ▸ b.mem.2.comap _)
      have hpt : ∀ r : ℕ, Nat.Prime r → r ∣ m → r ≠ m →
          ∃ c ∈ closure ({b} : Set (IdealSpace (radicalIdeals R_S))), c ≠ b ∧
            c.asIdeal.comap (algebraMap ℤ R_S) = Ideal.span {(r : ℤ)} := by
        intro r hr hrdvd hr_ne
        have hr_disj := odd_prime_span_isPrime_and_disjoint hr (h_not_two_dvd r hr hrdvd)
        let cr : IdealSpace (radicalIdeals R_S) :=
          ⟨(Ideal.span {(r : ℤ)}).map (algebraMap ℤ R_S), primeIdeals_subset_radicalIdeals _
            (IsLocalization.isPrime_of_isPrime_disjoint S R_S _ hr_disj.1 hr_disj.2)⟩
        have hsat := IsLocalization.under_map_of_isPrime_disjoint S R_S hr_disj.1 hr_disj.2
        refine ⟨cr, ?_, fun h ↦ hr_ne (nat_eq_of_span_eq_int (hsat ▸ hm ▸
          congrArg (fun s ↦ s.asIdeal.comap (algebraMap ℤ R_S)) h)), hsat⟩
        rw [closure_singleton_eq_hull_local, mem_hull, ← ha_map]
        exact Ideal.map_mono (hm ▸ Ideal.span_singleton_le_span_singleton.mpr
          (Int.ofNat_dvd.mpr hrdvd))
      obtain ⟨cp, hcp_cl, hcp_ne_b, hcp_sat⟩ := hpt p hp_prime hp_dvd hp_ne_m
      obtain ⟨cq, hcq_cl, hcq_ne_b, hcq_sat⟩ := hpt q hq_prime hq_dvd hq_ne_m
      have hcp_ne_cq : cp ≠ cq := fun h ↦ hp_ne_q (nat_eq_of_span_eq_int (hcp_sat ▸ hcq_sat ▸
        congrArg (fun s ↦ s.asIdeal.comap (algebraMap ℤ R_S)) h))
      rcases hb_cl cp hcp_cl with hcp3 | hcpb
      · rcases hb_cl cq hcq_cl with hcq3 | hcqb
        · exact hcp_ne_cq (hcp3.trans hcq3.symm)
        · exact hcq_ne_b hcqb
      · exact hcp_ne_b hcpb

end Localization

end IdealSpace

end Papers.arxiv_2203_09586
