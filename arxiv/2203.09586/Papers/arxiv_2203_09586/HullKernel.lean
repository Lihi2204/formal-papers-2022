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

public import PaperLib.Topology.Separation.PSpace
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.Topology.Order.HullKernel

/-!
# Hull-Kernel Maps, Named Spectra, and Ideal Spaces

Foundational module (inside `namespace Papers.arxiv_2203_09586`, proved under standard Lean
axioms) for *Ideal spaces: An extension of structure spaces of rings* by Themba Dube and Amartya
Goswami (`arXiv:2203.09586v2`, `hull-kernel.tex`), covering the fifteen named
spectra of the Introduction, the carrier `IdealSpace X`, the hull-kernel maps and `X`-radical of
Section 1, the closed-basis API and ideal-space topology
$\omega_{\mathtt{X}(R)}$ of Definition 3.4 and Notation 3.5, and canonical
homeomorphisms with `PrimeSpectrum R` and `MaximalSpectrum R`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2203_09586` under `IdealSpace`:

- **Named spectra**: `IdealSpace.primeIdeals`, `IdealSpace.maximalIdeals`,
  `IdealSpace.properIdeals`, `IdealSpace.radicalIdeals`, `IdealSpace.minimalIdeals`,
  `IdealSpace.minimalPrimeIdeals`, `IdealSpace.primaryIdeals`, `IdealSpace.nilIdeals`,
  `IdealSpace.nilpotentIdeals`, `IdealSpace.irreducibleIdeals`,
  `IdealSpace.completelyIrreducibleIdeals`, `IdealSpace.principalIdeals`,
  `IdealSpace.regularIdeals`, `IdealSpace.fgIdeals`, `IdealSpace.stronglyIrreducibleIdeals`,
  `IdealSpace.isPrime_iff_infPrime_and_isRadical`.
- **Carrier & hull-kernel API**: `IdealSpace`, `IdealSpace.equivSubtype`, `IdealSpace.hull`,
  `IdealSpace.kernel`, `IdealSpace.hullKernel`, `IdealSpace.xRadical`,
  `IdealSpace.subbasicCloseds`, `IdealSpace.hullKernelCloseds`, `IdealSpace.basicCloseds`,
  `IdealSpace.hull_eq_preimage_primitiveSpectrum_hull`,
  `IdealSpace.kernel_eq_primitiveSpectrum_kernel`.
- **Closed bases & topology**: `IdealSpace.IsClosedBasis`, `IdealSpace.instTopologicalSpace`,
  `IdealSpace.isClosedBasis_basicCloseds`, `IdealSpace.instTopologicalSpace_eq_induced_lower`,
  `IdealSpace.continuous_iff_isClosed_preimage_hull`, `IdealSpace.homeomorphPrimeSpectrum`,
  `IdealSpace.homeomorphMaximalSpectrum`.
- **Section 1 theorems & witnesses**: `IdealSpace.gc`, `IdealSpace.hullKernelClosureOp`,
  `IdealSpace.antitone_hull`, `IdealSpace.antitone_kernel`, `IdealSpace.hull_top`,
  `IdealSpace.hull_bot`, `IdealSpace.kernel_empty`, `IdealSpace.hull_union_subset_hull_inf`,
  `IdealSpace.hull_inf_subset_hull_mul`, `IdealSpace.hull_iSup`, `IdealSpace.hull_sSup`,
  `IdealSpace.hull_sup`, `IdealSpace.kernel_iUnion`, `IdealSpace.kernel_sUnion`,
  `IdealSpace.kernel_union`, `IdealSpace.hull_radical_subset`,
  `IdealSpace.hull_inf_stronglyIrreducibleIdeals`, `IdealSpace.hull_mul_primeIdeals`,
  `IdealSpace.hull_radical_primeIdeals`, `IdealSpace.hull_radical_eq_tfae`,
  `IdealSpace.le_xRadical`, `IdealSpace.xRadical_le_radical_of_primeIdeals_subset`,
  `IdealSpace.forall_xRadical_le_radical_iff`,
  `IdealSpace.not_xRadical_le_radical_int_minimalPrimes`, `IdealSpace.xRadical_eq_self_of_mem`,
  `IdealSpace.hull_xRadical`, `IdealSpace.hull_subset_hull_iff`,
  `IdealSpace.hull_subset_hull_iff_le_of_isVonNeumannRegular`,
  `IdealSpace.isVonNeumannRegular_zmod2Prod`,
  `IdealSpace.not_hull_subset_hull_iff_le_vonNeumannRegular_zmod2Prod`,
  `IdealSpace.subbasicCloseds_eq_hullKernelCloseds`.

## Source correspondence

- Introduction: the 15 named spectra `primeIdeals` ($\mathtt{Spc}$),
  `maximalIdeals` ($\mathtt{Max}$), `properIdeals` ($\mathtt{Prp}$),
  `radicalIdeals` ($\mathtt{Rad}$), `minimalIdeals` ($\mathtt{Min}$),
  `minimalPrimeIdeals` ($\mathtt{Spn}$), `primaryIdeals` ($\mathtt{Prm}$),
  `nilIdeals` ($\mathtt{Nil}$), `nilpotentIdeals` ($\mathtt{Nip}$),
  `irreducibleIdeals` ($\mathtt{Irr}$), `completelyIrreducibleIdeals` ($\mathtt{Irc}$),
  `principalIdeals` ($\mathtt{Prn}$), `regularIdeals` ($\mathtt{Reg}$),
  `fgIdeals` ($\mathtt{Fgn}$), `stronglyIrreducibleIdeals` ($\mathtt{Irs}$).
- Section 2 Azizi remark (after Proposition 2.3): `isPrime_iff_infPrime_and_isRadical`.
- Definition 1.1: `hull`, `kernel`, `hullKernel`.
- Proposition 1.2: `(i)` `gc`, `subset_hull_iff_le_kernel`,
  `hullKernelClosureOp`, `hullKernelClosureOp_apply`; `(ii)` `antitone_hull`,
  `antitone_kernel`, `hull_top`, `hull_bot`, `kernel_empty`; `(iii)`
  `hull_union_subset_hull_inf`, `hull_inf_subset_hull_mul`; `(iv)` `hull_iSup`,
  `hull_sSup`, `hull_sup`; `(v)` `kernel_iUnion`, `kernel_sUnion`,
  `kernel_union`; `(vi)` `hull_radical_subset`.
- Section 1 equality remark (after Proposition 1.2): `hull_inf_stronglyIrreducibleIdeals`,
  `hull_mul_primeIdeals`, `hull_radical_primeIdeals`.
- Proposition 1.3: `hull_radical_eq_tfae`.
- Definition 1.4: `xRadical`.
- Proposition 1.5: `(i)` `le_xRadical` (plus supplementary
  `xRadical_le_radical_of_primeIdeals_subset`, `forall_xRadical_le_radical_iff`,
  `not_xRadical_le_radical_int_minimalPrimes`); `(ii)` `xRadical_eq_self_of_mem`;
  `(iii)` `hull_xRadical`; `(iv)` `hull_subset_hull_iff`;
  `(v)` `hull_subset_hull_iff_le_of_isVonNeumannRegular`,
  `isVonNeumannRegular_zmod2Prod`, `not_hull_subset_hull_iff_le_vonNeumannRegular_zmod2Prod`;
  `(vi)` `subbasicCloseds_eq_hullKernelCloseds`.
- Definition 3.4 and Notation 3.5: `IsClosedBasis`, `instTopologicalSpace`,
  `subbasicCloseds`, `hullKernelCloseds`, `basicCloseds`, `isClosedBasis_basicCloseds`,
  `instTopologicalSpace_eq_induced_lower`, `homeomorphPrimeSpectrum`,
  `homeomorphMaximalSpectrum`.

## Formalization notes

In Proposition 1.5(v) of `hull-kernel.tex`, over a commutative von Neumann regular ring $R$
("regular ring" following McCoy), the equivalence
$\mathtt{h}(\mathfrak{a}) \subseteq \mathtt{h}(\mathfrak{b}) \iff \mathfrak{b} \subseteq
\mathfrak{a}$ uses $\sqrt[X]{\mathfrak{a}} = \mathfrak{a}$ in the proof, which requires
$\mathtt{Max}(R) \subseteq \mathtt{X}(R)$ (`hull_subset_hull_iff_le_of_isVonNeumannRegular`).
Without it, the equivalence fails on the commutative von Neumann regular ring
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
(`isVonNeumannRegular_zmod2Prod`) with $\mathtt{X}(R) = \mathtt{Min}(R)$
(`not_hull_subset_hull_iff_le_vonNeumannRegular_zmod2Prod`).
-/

public section

namespace Papers.arxiv_2203_09586

open Set TopologicalSpace Topology

/-- An element of the ideal space associated to a collection `X` of ideals of a commutative ring
`R`, bundled as an ideal `asIdeal` together with a proof `mem` of membership in `X`. -/
@[ext]
structure IdealSpace {R : Type*} [CommRing R] (X : Set (Ideal R)) where
  /-- The underlying ideal of `R`. -/
  asIdeal : Ideal R
  /-- Membership of `asIdeal` in the spectrum `X`. -/
  mem : asIdeal ∈ X

namespace IdealSpace

/-! ### Named Spectra of a Commutative Ring -/

section NamedSpectra

variable (R : Type*) [CommRing R]

/-- The spectrum $\mathtt{Spc}(R)$ of all prime ideals of `R`. -/
@[expose] def primeIdeals : Set (Ideal R) := {I : Ideal R | I.IsPrime}
/-- The spectrum $\mathtt{Max}(R)$ of all maximal ideals of `R`. -/
@[expose] def maximalIdeals : Set (Ideal R) := {I : Ideal R | I.IsMaximal}
/-- The spectrum $\mathtt{Prp}(R)$ of all proper ideals of `R`. -/
@[expose] def properIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤}
/-- The spectrum $\mathtt{Rad}(R)$ of all proper radical ideals of `R`. -/
@[expose] def radicalIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤ ∧ I.IsRadical}
/-- The spectrum $\mathtt{Min}(R)$ of all proper minimal (nonzero) ideals of `R`. -/
@[expose] def minimalIdeals : Set (Ideal R) := {I : Ideal R | IsAtom I ∧ I ≠ ⊤}
/-- The spectrum $\mathtt{Spn}(R)$ of all minimal prime ideals of `R`. -/
@[expose] def minimalPrimeIdeals : Set (Ideal R) := minimalPrimes R
/-- The spectrum $\mathtt{Prm}(R)$ of all primary ideals of `R`. -/
@[expose] def primaryIdeals : Set (Ideal R) := {I : Ideal R | I.IsPrimary}
/-- The spectrum $\mathtt{Nil}(R)$ of all proper nil ideals of `R`. -/
@[expose] def nilIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤ ∧ ∀ x ∈ I, IsNilpotent x}
/-- The spectrum $\mathtt{Nip}(R)$ of all proper nilpotent ideals of `R`. -/
@[expose] def nilpotentIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤ ∧ IsNilpotent I}
/-- The spectrum $\mathtt{Irr}(R)$ of all irreducible (inf-irreducible) ideals of `R`. -/
@[expose] def irreducibleIdeals : Set (Ideal R) := {I : Ideal R | InfIrred I}
/-- The spectrum $\mathtt{Irc}(R)$ of all completely irreducible ideals of `R`. -/
@[expose] def completelyIrreducibleIdeals : Set (Ideal R) :=
  {I : Ideal R | I ≠ ⊤ ∧ ∀ S : Set (Ideal R), sInf S = I → I ∈ S}
/-- The spectrum $\mathtt{Prn}(R)$ of all proper principal ideals of `R`. -/
@[expose] def principalIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤ ∧ I.IsPrincipal}
/-- The spectrum $\mathtt{Reg}(R)$ of all proper regular ideals of `R`. -/
@[expose] def regularIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤ ∧ ∃ x ∈ I, IsRegular x}
/-- The spectrum $\mathtt{Fgn}(R)$ of all proper finitely generated ideals of `R`. -/
@[expose] def fgIdeals : Set (Ideal R) := {I : Ideal R | I ≠ ⊤ ∧ I.FG}
/-- The spectrum $\mathtt{Irs}(R)$ of all strongly irreducible (inf-prime) ideals of `R`. -/
@[expose] def stronglyIrreducibleIdeals : Set (Ideal R) := {I : Ideal R | InfPrime I}

lemma primeIdeals_def : primeIdeals R = {I : Ideal R | I.IsPrime} := by rfl
lemma maximalIdeals_def : maximalIdeals R = {I : Ideal R | I.IsMaximal} := by rfl
lemma properIdeals_def : properIdeals R = {I : Ideal R | I ≠ ⊤} := by rfl
lemma radicalIdeals_def : radicalIdeals R = {I : Ideal R | I ≠ ⊤ ∧ I.IsRadical} := by rfl
lemma minimalIdeals_def : minimalIdeals R = {I : Ideal R | IsAtom I ∧ I ≠ ⊤} := by rfl
lemma minimalPrimeIdeals_def : minimalPrimeIdeals R = minimalPrimes R := by rfl
lemma primaryIdeals_def : primaryIdeals R = {I : Ideal R | I.IsPrimary} := by rfl
lemma nilIdeals_def : nilIdeals R = {I : Ideal R | I ≠ ⊤ ∧ ∀ x ∈ I, IsNilpotent x} := by rfl
lemma nilpotentIdeals_def : nilpotentIdeals R = {I : Ideal R | I ≠ ⊤ ∧ IsNilpotent I} := by rfl
lemma irreducibleIdeals_def : irreducibleIdeals R = {I : Ideal R | InfIrred I} := by rfl
lemma completelyIrreducibleIdeals_def :
    completelyIrreducibleIdeals R =
      {I : Ideal R | I ≠ ⊤ ∧ ∀ S : Set (Ideal R), sInf S = I → I ∈ S} := by rfl
lemma principalIdeals_def : principalIdeals R = {I : Ideal R | I ≠ ⊤ ∧ I.IsPrincipal} := by rfl
lemma regularIdeals_def :
    regularIdeals R = {I : Ideal R | I ≠ ⊤ ∧ ∃ x ∈ I, IsRegular x} := by rfl
lemma fgIdeals_def : fgIdeals R = {I : Ideal R | I ≠ ⊤ ∧ I.FG} := by rfl
lemma stronglyIrreducibleIdeals_def :
    stronglyIrreducibleIdeals R = {I : Ideal R | InfPrime I} := by rfl

variable {R}

@[simp, grind =] theorem mem_primeIdeals {I : Ideal R} : I ∈ primeIdeals R ↔ I.IsPrime := Iff.rfl
@[simp, grind =] theorem mem_maximalIdeals {I : Ideal R} :
    I ∈ maximalIdeals R ↔ I.IsMaximal := Iff.rfl
@[simp, grind =] theorem mem_properIdeals {I : Ideal R} : I ∈ properIdeals R ↔ I ≠ ⊤ := Iff.rfl
@[grind =] theorem mem_radicalIdeals {I : Ideal R} :
    I ∈ radicalIdeals R ↔ I ≠ ⊤ ∧ I.IsRadical := Iff.rfl
@[grind =] theorem mem_minimalIdeals {I : Ideal R} :
    I ∈ minimalIdeals R ↔ IsAtom I ∧ I ≠ ⊤ := Iff.rfl
@[simp, grind =] theorem mem_minimalPrimeIdeals {I : Ideal R} :
    I ∈ minimalPrimeIdeals R ↔ IsMinimalPrime I := Iff.rfl
@[simp, grind =] theorem mem_primaryIdeals {I : Ideal R} :
    I ∈ primaryIdeals R ↔ I.IsPrimary := Iff.rfl
@[grind =] theorem mem_nilIdeals {I : Ideal R} :
    I ∈ nilIdeals R ↔ I ≠ ⊤ ∧ ∀ x ∈ I, IsNilpotent x := Iff.rfl
@[grind =] theorem mem_nilpotentIdeals {I : Ideal R} :
    I ∈ nilpotentIdeals R ↔ I ≠ ⊤ ∧ IsNilpotent I := Iff.rfl
@[simp, grind =] theorem mem_irreducibleIdeals {I : Ideal R} :
    I ∈ irreducibleIdeals R ↔ InfIrred I := Iff.rfl
@[grind =] theorem mem_completelyIrreducibleIdeals {I : Ideal R} :
    I ∈ completelyIrreducibleIdeals R ↔
      I ≠ ⊤ ∧ ∀ S : Set (Ideal R), sInf S = I → I ∈ S := Iff.rfl
@[grind =] theorem mem_principalIdeals {I : Ideal R} :
    I ∈ principalIdeals R ↔ I ≠ ⊤ ∧ I.IsPrincipal := Iff.rfl
@[grind =] theorem mem_regularIdeals {I : Ideal R} :
    I ∈ regularIdeals R ↔ I ≠ ⊤ ∧ ∃ x ∈ I, IsRegular x := Iff.rfl
@[grind =] theorem mem_fgIdeals {I : Ideal R} : I ∈ fgIdeals R ↔ I ≠ ⊤ ∧ I.FG := Iff.rfl
@[simp, grind =] theorem mem_stronglyIrreducibleIdeals {I : Ideal R} :
    I ∈ stronglyIrreducibleIdeals R ↔ InfPrime I := Iff.rfl

variable (R)

/-- The improper ideal `⊤` is not a prime ideal. -/
theorem top_notMem_primeIdeals : (⊤ : Ideal R) ∉ primeIdeals R := fun h ↦ h.ne_top rfl
/-- The improper ideal `⊤` is not a maximal ideal. -/
theorem top_notMem_maximalIdeals : (⊤ : Ideal R) ∉ maximalIdeals R := fun h ↦ h.ne_top rfl
/-- The improper ideal `⊤` is not a proper ideal. -/
theorem top_notMem_properIdeals : (⊤ : Ideal R) ∉ properIdeals R := fun h ↦ h rfl
/-- The improper ideal `⊤` is not in the spectrum of proper radical ideals. -/
theorem top_notMem_radicalIdeals : (⊤ : Ideal R) ∉ radicalIdeals R := fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not in the spectrum of proper minimal ideals. -/
theorem top_notMem_minimalIdeals : (⊤ : Ideal R) ∉ minimalIdeals R := fun h ↦ h.2 rfl
/-- The improper ideal `⊤` is not a minimal prime ideal. -/
theorem top_notMem_minimalPrimeIdeals : (⊤ : Ideal R) ∉ minimalPrimeIdeals R :=
  fun h ↦ h.isPrime.ne_top rfl
/-- The improper ideal `⊤` is not a primary ideal. -/
theorem top_notMem_primaryIdeals : (⊤ : Ideal R) ∉ primaryIdeals R :=
  fun h ↦ (Ideal.isPrimary_iff.mp h).1 rfl
/-- The improper ideal `⊤` is not in the spectrum of proper nil ideals. -/
theorem top_notMem_nilIdeals : (⊤ : Ideal R) ∉ nilIdeals R := fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not in the spectrum of proper nilpotent ideals. -/
theorem top_notMem_nilpotentIdeals : (⊤ : Ideal R) ∉ nilpotentIdeals R := fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not an irreducible ideal. -/
theorem top_notMem_irreducibleIdeals : (⊤ : Ideal R) ∉ irreducibleIdeals R := not_infIrred_top
/-- The improper ideal `⊤` is not a completely irreducible ideal. -/
theorem top_notMem_completelyIrreducibleIdeals : (⊤ : Ideal R) ∉ completelyIrreducibleIdeals R :=
  fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not in the spectrum of proper principal ideals. -/
theorem top_notMem_principalIdeals : (⊤ : Ideal R) ∉ principalIdeals R := fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not in the spectrum of proper regular ideals. -/
theorem top_notMem_regularIdeals : (⊤ : Ideal R) ∉ regularIdeals R := fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not in the spectrum of proper finitely generated ideals. -/
theorem top_notMem_fgIdeals : (⊤ : Ideal R) ∉ fgIdeals R := fun h ↦ h.1 rfl
/-- The improper ideal `⊤` is not a strongly irreducible ideal. -/
theorem top_notMem_stronglyIrreducibleIdeals : (⊤ : Ideal R) ∉ stronglyIrreducibleIdeals R :=
  not_infPrime_top

/-- Every maximal ideal is prime. -/
theorem maximalIdeals_subset_primeIdeals : maximalIdeals R ⊆ primeIdeals R :=
  fun _ h ↦ h.isPrime

/-- Every minimal prime ideal is prime. -/
theorem minimalPrimeIdeals_subset_primeIdeals : minimalPrimeIdeals R ⊆ primeIdeals R :=
  fun _ h ↦ h.isPrime

/-- Every prime ideal is strongly irreducible (`InfPrime`). -/
theorem primeIdeals_subset_stronglyIrreducibleIdeals :
    primeIdeals R ⊆ stronglyIrreducibleIdeals R := fun I hI ↦
  ⟨by rw [isMax_iff_eq_top]; exact hI.ne_top,
    fun a b hab ↦ hI.mul_le.mp (Ideal.mul_le_inf.trans hab)⟩

/-- Every strongly irreducible ideal is irreducible. -/
theorem stronglyIrreducibleIdeals_subset_irreducibleIdeals :
    stronglyIrreducibleIdeals R ⊆ irreducibleIdeals R :=
  fun _ h ↦ h.infIrred

/-- Every completely irreducible ideal is irreducible. -/
theorem completelyIrreducibleIdeals_subset_irreducibleIdeals :
    completelyIrreducibleIdeals R ⊆ irreducibleIdeals R := fun I ⟨hne, h⟩ ↦
  ⟨by rwa [isMax_iff_eq_top], fun a b hab ↦ by
    have hmem : I ∈ ({a, b} : Set (Ideal R)) := h {a, b} (by simpa [sInf_pair] using hab)
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Every prime ideal is a proper radical ideal. -/
theorem primeIdeals_subset_radicalIdeals : primeIdeals R ⊆ radicalIdeals R :=
  fun _ h ↦ ⟨h.ne_top, h.isRadical⟩

/-- Every prime ideal is primary. -/
theorem primeIdeals_subset_primaryIdeals : primeIdeals R ⊆ primaryIdeals R :=
  fun _ h ↦ h.isPrimary

/-- Every proper nilpotent ideal is a proper nil ideal. -/
theorem nilpotentIdeals_subset_nilIdeals : nilpotentIdeals R ⊆ nilIdeals R :=
  fun I ⟨hne, n, hn⟩ ↦ ⟨hne, fun x hx ↦ ⟨n, by
    have hxn : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hx n
    rwa [hn, Submodule.zero_eq_bot, Ideal.mem_bot] at hxn⟩⟩

/-- Every proper principal ideal is a proper finitely generated ideal. -/
theorem principalIdeals_subset_fgIdeals : principalIdeals R ⊆ fgIdeals R := by
  rintro I ⟨hne, hI⟩
  obtain ⟨x, rfl⟩ := hI.principal
  exact ⟨hne, ⟨{x}, by simp⟩⟩

variable {R}

/-- Azizi's characterization: an ideal of a commutative ring is prime if and only if it is both
strongly irreducible (`InfPrime`) and radical (`Ideal.IsRadical`). -/
theorem isPrime_iff_infPrime_and_isRadical {I : Ideal R} :
    I.IsPrime ↔ InfPrime I ∧ I.IsRadical := by
  refine ⟨fun hI ↦ ⟨primeIdeals_subset_stronglyIrreducibleIdeals R hI, hI.isRadical⟩,
    fun ⟨hinf, hrad⟩ ↦ ⟨hinf.ne_top, fun {x y} hxy ↦ ?_⟩⟩
  have hle : Ideal.span ({x} : Set R) ⊓ Ideal.span ({y} : Set R) ≤ I := by
    intro z hz
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz.1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hz.2
    refine hrad ⟨2, ?_⟩
    have hz2 : z ^ 2 = (r * s) * (x * y) := by
      calc z ^ 2 = z * z := sq z
        _ = (x * r) * (y * s) := congrArg₂ (· * ·) hr hs
        _ = (r * s) * (x * y) := by ring
    rw [hz2]
    exact I.mul_mem_left (r * s) hxy
  rcases hinf.2 hle with hx | hy
  · exact Or.inl (hx (Ideal.subset_span rfl))
  · exact Or.inr (hy (Ideal.subset_span rfl))

end NamedSpectra

/-! ### Order Structure, Subtype Equivalence, and Hull-Kernel Maps -/

section CarrierAndHullKernel

variable {R : Type*} [CommRing R] {X : Set (Ideal R)}

/-- Inclusion order on `IdealSpace X` lifted from `Ideal R` via `asIdeal`. -/
instance instPartialOrder : PartialOrder (IdealSpace X) :=
  PartialOrder.lift asIdeal fun _ _ h ↦ IdealSpace.ext h
/-- The underlying ideal projection `IdealSpace.asIdeal` is injective. -/
theorem asIdeal_injective : Function.Injective (asIdeal (X := X)) :=
  fun _ _ h ↦ IdealSpace.ext h
@[simp, grind =] theorem le_iff {s t : IdealSpace X} : s ≤ t ↔ s.asIdeal ≤ t.asIdeal := Iff.rfl
@[simp, grind =] theorem lt_iff {s t : IdealSpace X} : s < t ↔ s.asIdeal < t.asIdeal := Iff.rfl

/-- Canonical bijection between `IdealSpace X` and the subtype `{I : Ideal R // I ∈ X}`. -/
def equivSubtype : IdealSpace X ≃ X where
  toFun s := ⟨s.asIdeal, s.mem⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (s : IdealSpace X) :
    (equivSubtype s : Ideal R) = s.asIdeal := by rfl
@[simp, grind =] theorem equivSubtype_symm_apply (s : X) :
    (equivSubtype.symm s).asIdeal = s.1 := by rfl

variable (X) in
/-- The hull map $\mathtt{h}(\mathfrak{a}) = \{\mathfrak{s} \in \mathtt{X}(R) \mid
\mathfrak{a} \subseteq \mathfrak{s}\}$. -/
@[expose] def hull (a : Ideal R) : Set (IdealSpace X) := {s | a ≤ s.asIdeal}
variable (X) in
lemma hull_def (a : Ideal R) : hull X a = {s | a ≤ s.asIdeal} := by rfl
@[simp, grind =] theorem mem_hull {a : Ideal R} {s : IdealSpace X} :
    s ∈ hull X a ↔ a ≤ s.asIdeal := Iff.rfl

/-- The kernel map $\mathtt{k}(S) = \bigcap_{\mathfrak{s} \in S} \mathfrak{s}$ for a subset
`S` of `IdealSpace X`. -/
@[expose] def kernel (S : Set (IdealSpace X)) : Ideal R := sInf (asIdeal '' S)
lemma kernel_def (S : Set (IdealSpace X)) : kernel S = sInf (asIdeal '' S) := by rfl
@[simp, grind =] theorem mem_kernel {S : Set (IdealSpace X)} {r : R} :
    r ∈ kernel S ↔ ∀ s ∈ S, r ∈ s.asIdeal := by rw [kernel_def, Ideal.mem_sInf]; simp
@[simp, grind =] theorem le_kernel_iff {S : Set (IdealSpace X)} {a : Ideal R} :
    a ≤ kernel S ↔ ∀ s ∈ S, a ≤ s.asIdeal := by rw [kernel_def, le_sInf_iff]; simp
/-- The kernel of `S` is contained in the underlying ideal of every element of `S`. -/
theorem kernel_le_asIdeal {S : Set (IdealSpace X)} {s : IdealSpace X} (hs : s ∈ S) :
    kernel S ≤ s.asIdeal := sInf_le ⟨s, hs, rfl⟩
@[simp, grind =] theorem kernel_singleton (s : IdealSpace X) :
    kernel ({s} : Set (IdealSpace X)) = s.asIdeal := by simp [kernel_def]

variable (X)

/-- The composite hull-kernel operator $\mathtt{hk}(S) = \mathtt{h}(\mathtt{k}(S))$. -/
@[expose] def hullKernel (S : Set (IdealSpace X)) : Set (IdealSpace X) := hull X (kernel S)
lemma hullKernel_def (S : Set (IdealSpace X)) : hullKernel X S = hull X (kernel S) := by rfl
@[simp, grind =] theorem mem_hullKernel {S : Set (IdealSpace X)} {s : IdealSpace X} :
    s ∈ hullKernel X S ↔ kernel S ≤ s.asIdeal := Iff.rfl

/-- The `X`-radical $\sqrt[X]{\mathfrak{a}} = \mathtt{k}(\mathtt{h}(\mathfrak{a}))$ of an ideal
`a` relative to a spectrum `X`. -/
def xRadical (a : Ideal R) : Ideal R := kernel (hull X a)
lemma xRadical_def (a : Ideal R) : xRadical X a = kernel (hull X a) := by rfl
@[simp, grind =] theorem mem_xRadical {a : Ideal R} {r : R} :
    r ∈ xRadical X a ↔ ∀ s : IdealSpace X, a ≤ s.asIdeal → r ∈ s.asIdeal := by simp [xRadical_def]

/-- The collection $\mathcal{C}_{\mathtt{h}} = \mathcal{S}_{\mathtt{h}} =
\{\mathtt{h}(\mathfrak{a}) \mid \mathfrak{a} \in \mathtt{Idl}(R)\}$ of subbasic closed hulls. -/
@[expose] def subbasicCloseds : Set (Set (IdealSpace X)) := Set.range (hull X)
lemma subbasicCloseds_def : subbasicCloseds X = Set.range (hull X) := by rfl
@[grind =] theorem mem_subbasicCloseds_iff {A : Set (IdealSpace X)} :
    A ∈ subbasicCloseds X ↔ ∃ a : Ideal R, hull X a = A := Iff.rfl
/-- Every hull `hull X a` belongs to `subbasicCloseds X`. -/
theorem hull_mem_subbasicCloseds (a : Ideal R) : hull X a ∈ subbasicCloseds X := ⟨a, rfl⟩

/-- The collection $\mathcal{C}_{\mathtt{hk}} = \{\mathtt{hk}(S) \mid S \subseteq
\mathtt{X}(R)\}$ of all hull-kernel closures in `IdealSpace X`. -/
@[expose] def hullKernelCloseds : Set (Set (IdealSpace X)) := Set.range (hullKernel X)
lemma hullKernelCloseds_def : hullKernelCloseds X = Set.range (hullKernel X) := by rfl
@[grind =] theorem mem_hullKernelCloseds_iff {A : Set (IdealSpace X)} :
    A ∈ hullKernelCloseds X ↔ ∃ S : Set (IdealSpace X), hullKernel X S = A := Iff.rfl
/-- Every hull-kernel closure `hullKernel X S` belongs to `hullKernelCloseds X`. -/
theorem hullKernel_mem_hullKernelCloseds (S : Set (IdealSpace X)) :
    hullKernel X S ∈ hullKernelCloseds X := ⟨S, rfl⟩

/-- The collection $\mathcal{B}_{\mathtt{h}}$ of finite unions of subbasic closed hulls in
`IdealSpace X`. -/
@[expose] def basicCloseds : Set (Set (IdealSpace X)) :=
  {A | ∃ s : Finset (Ideal R), A = ⋃ a ∈ s, hull X a}
lemma basicCloseds_def :
    basicCloseds X = {A | ∃ s : Finset (Ideal R), A = ⋃ a ∈ s, hull X a} := by rfl
@[grind =] theorem mem_basicCloseds_iff {A : Set (IdealSpace X)} :
    A ∈ basicCloseds X ↔ ∃ s : Finset (Ideal R), A = ⋃ a ∈ s, hull X a := Iff.rfl
/-- Every subbasic closed hull belongs to `basicCloseds X`. -/
theorem subbasicCloseds_subset_basicCloseds : subbasicCloseds X ⊆ basicCloseds X := by
  rintro A ⟨a, rfl⟩; exact ⟨{a}, by simp⟩
/-- Every hull `hull X a` belongs to `basicCloseds X`. -/
theorem hull_mem_basicCloseds (a : Ideal R) : hull X a ∈ basicCloseds X :=
  subbasicCloseds_subset_basicCloseds X (hull_mem_subbasicCloseds X a)
/-- The empty set belongs to `basicCloseds X`. -/
theorem empty_mem_basicCloseds : (∅ : Set (IdealSpace X)) ∈ basicCloseds X := ⟨∅, by simp⟩
/-- The whole space `Set.univ` belongs to `basicCloseds X`. -/
theorem univ_mem_basicCloseds : (Set.univ : Set (IdealSpace X)) ∈ basicCloseds X :=
  ⟨{⊥}, by ext s; simp⟩
/-- `basicCloseds X` is closed under binary unions. -/
theorem union_mem_basicCloseds {A B : Set (IdealSpace X)} (hA : A ∈ basicCloseds X)
    (hB : B ∈ basicCloseds X) : A ∪ B ∈ basicCloseds X := by
  classical
  rcases hA with ⟨s, rfl⟩; rcases hB with ⟨t, rfl⟩
  exact ⟨s ∪ t, by ext x; simp [or_and_right, exists_or]⟩

/-! #### Bridges to `PrimitiveSpectrum` -/

/-- `IdealSpace.hull` is the preimage of `PrimitiveSpectrum.hull` along `equivSubtype`. -/
theorem hull_eq_preimage_primitiveSpectrum_hull (a : Ideal R) :
    hull X a = equivSubtype ⁻¹' PrimitiveSpectrum.hull X a := by
  ext s; simp [PrimitiveSpectrum.hull]
/-- The image of `IdealSpace.hull X a` under `equivSubtype` is `PrimitiveSpectrum.hull X a`. -/
theorem image_equivSubtype_hull (a : Ideal R) :
    equivSubtype '' hull X a = PrimitiveSpectrum.hull X a := by
  rw [hull_eq_preimage_primitiveSpectrum_hull, Set.image_preimage_eq _ equivSubtype.surjective]
/-- `IdealSpace.kernel` agrees with `PrimitiveSpectrum.kernel` after mapping via `equivSubtype`. -/
theorem kernel_eq_primitiveSpectrum_kernel (S : Set (IdealSpace X)) :
    kernel S = PrimitiveSpectrum.kernel (equivSubtype '' S) := by
  simp [kernel_def, PrimitiveSpectrum.kernel, Set.image_image]
/-- `PrimitiveSpectrum.kernel` on a subset `T` of the subtype `X` agrees with `IdealSpace.kernel`
on `equivSubtype.symm '' T`. -/
theorem primitiveSpectrum_kernel_eq_kernel (T : Set X) :
    PrimitiveSpectrum.kernel T = kernel (equivSubtype.symm '' T) := by
  rw [kernel_eq_primitiveSpectrum_kernel, Set.image_image]; simp

end CarrierAndHullKernel

/-! ### Closed Bases and the Ideal-Space Topology -/

section ClosedBasis

variable {Y : Type*} [TopologicalSpace Y]

/-- A collection `ℬ` of subsets of a topological space `Y` is a *closed basis* if the family of
complements `compl '' ℬ` is a topological basis for `Y`. -/
def IsClosedBasis (ℬ : Set (Set Y)) : Prop :=
  TopologicalSpace.IsTopologicalBasis (compl '' ℬ)
lemma isClosedBasis_def (ℬ : Set (Set Y)) :
    IsClosedBasis ℬ = TopologicalSpace.IsTopologicalBasis (compl '' ℬ) := by rfl

@[grind =] theorem isClosedBasis_iff {ℬ : Set (Set Y)} :
    IsClosedBasis ℬ ↔ TopologicalSpace.IsTopologicalBasis (compl '' ℬ) := Iff.rfl

/-- Every member of a closed basis is closed. -/
theorem IsClosedBasis.isClosed {ℬ : Set (Set Y)} (hℬ : IsClosedBasis ℬ) {F : Set Y}
    (hF : F ∈ ℬ) : IsClosed F :=
  isOpen_compl_iff.mp (hℬ.isOpen ⟨F, hF, rfl⟩)

/-- The intersection of all members of a closed basis is empty. -/
theorem IsClosedBasis.sInter_eq_empty {ℬ : Set (Set Y)} (hℬ : IsClosedBasis ℬ) : ⋂₀ ℬ = ∅ := by
  rw [← compl_inj_iff, compl_sInter, compl_empty]
  exact hℬ.sUnion_eq

/-- A subset of `Y` is closed if and only if it is an intersection of members of a closed basis. -/
theorem IsClosedBasis.isClosed_iff_eq_sInter {ℬ : Set (Set Y)} (hℬ : IsClosedBasis ℬ)
    {C : Set Y} : IsClosed C ↔ ∃ 𝒞 ⊆ ℬ, C = ⋂₀ 𝒞 := by
  refine ⟨fun hC ↦ ?_, fun ⟨𝒞, h𝒞, hC⟩ ↦ hC ▸ isClosed_sInter fun F hF ↦ hℬ.isClosed (h𝒞 hF)⟩
  obtain ⟨𝒮, h𝒮, hopen⟩ := hℬ.open_eq_sUnion hC.isOpen_compl
  refine ⟨compl '' 𝒮, ?_, ?_⟩
  · rintro F ⟨U, hU, rfl⟩
    obtain ⟨G, hG, hGU⟩ := h𝒮 hU
    simpa [← hGU] using hG
  · rw [← compl_inj_iff, compl_sInter, Set.image_image]
    simpa [compl_compl] using hopen

/-- Intrinsic closed-set characterization of `IsClosedBasis`: every member is closed and every
closed set is an intersection of members of `ℬ`. -/
theorem isClosedBasis_iff_forall_isClosed {ℬ : Set (Set Y)} :
    IsClosedBasis ℬ ↔ (∀ F ∈ ℬ, IsClosed F) ∧ ∀ C : Set Y, IsClosed C → ∃ 𝒞 ⊆ ℬ, C = ⋂₀ 𝒞 := by
  refine ⟨fun hℬ ↦ ⟨fun _ hF ↦ hℬ.isClosed hF, fun _ hC ↦ hℬ.isClosed_iff_eq_sInter.mp hC⟩,
    fun ⟨hcl, hsInter⟩ ↦ ?_⟩
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨F, hF, rfl⟩; exact (hcl F hF).isOpen_compl
  · intro x U hxU hU
    obtain ⟨𝒞, h𝒞, hUc⟩ := hsInter Uᶜ hU.isClosed_compl
    have hxnot : x ∉ ⋂₀ 𝒞 := by simpa [← hUc] using hxU
    simp only [Set.mem_sInter, not_forall] at hxnot
    obtain ⟨F, hF𝒞, hxF⟩ := hxnot
    refine ⟨Fᶜ, ⟨F, h𝒞 hF𝒞, rfl⟩, hxF, fun y hyF ↦ ?_⟩
    by_contra hyU
    have hyc : y ∈ ⋂₀ 𝒞 := hUc ▸ hyU
    exact hyF (hyc F hF𝒞)

/-- The topological closure of any subset `S` is the intersection of all members of a closed basis
containing `S`. -/
theorem IsClosedBasis.closure_eq_sInter {ℬ : Set (Set Y)} (hℬ : IsClosedBasis ℬ) (S : Set Y) :
    closure S = ⋂₀ {F ∈ ℬ | S ⊆ F} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.subset_sInter fun F ⟨hFℬ, hSF⟩ ↦ closure_minimal hSF (hℬ.isClosed hFℬ)
  · obtain ⟨𝒞, h𝒞, hcl⟩ := hℬ.isClosed_iff_eq_sInter.mp isClosed_closure
    rw [hcl]
    exact Set.sInter_subset_sInter fun F hF𝒞 ↦
      ⟨h𝒞 hF𝒞, subset_closure.trans (hcl ▸ Set.sInter_subset_of_mem hF𝒞)⟩

end ClosedBasis

section Topology

variable {R : Type*} [CommRing R]

/-- The ideal-space (coarse lower) topology $\omega_{\mathtt{X}(R)}$ on `IdealSpace X`, generated
by taking the subbasic hulls `hull X a` as closed sets. -/
instance instTopologicalSpace {X : Set (Ideal R)} : TopologicalSpace (IdealSpace X) :=
  TopologicalSpace.generateFrom {U | ∃ a : Ideal R, U = (hull X a)ᶜ}

lemma instTopologicalSpace_def (X : Set (Ideal R)) :
    (instTopologicalSpace : TopologicalSpace (IdealSpace X)) =
      TopologicalSpace.generateFrom {U | ∃ a : Ideal R, U = (hull X a)ᶜ} := by rfl

/-- The complement of every hull `hull X a` is open in `IdealSpace X`. -/
theorem isOpen_compl_hull (X : Set (Ideal R)) (a : Ideal R) : IsOpen (hull X a)ᶜ :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- Every hull `hull X a` is closed in `IdealSpace X`. -/
theorem isClosed_hull (X : Set (Ideal R)) (a : Ideal R) : IsClosed (hull X a) :=
  isOpen_compl_iff.mp (isOpen_compl_hull X a)

/-- Every member of `subbasicCloseds X` is closed in `IdealSpace X`. -/
theorem isClosed_subbasicCloseds {X : Set (Ideal R)} {A : Set (IdealSpace X)}
    (hA : A ∈ subbasicCloseds X) : IsClosed A := by
  rcases hA with ⟨a, rfl⟩; exact isClosed_hull X a

/-- Every member of `basicCloseds X` is closed in `IdealSpace X`. -/
theorem isClosed_basicCloseds {X : Set (Ideal R)} {A : Set (IdealSpace X)}
    (hA : A ∈ basicCloseds X) : IsClosed A := by
  rcases hA with ⟨s, rfl⟩
  exact s.finite_toSet.isClosed_biUnion fun a _ ↦ isClosed_hull X a

/-- Continuity criterion for maps into an ideal space: a map `f : Y → IdealSpace X` is continuous
if and only if the preimage of every hull `hull X a` is closed in `Y`. -/
theorem continuous_iff_isClosed_preimage_hull {Y : Type*} [TopologicalSpace Y] {X : Set (Ideal R)}
    {f : Y → IdealSpace X} : Continuous f ↔ ∀ a : Ideal R, IsClosed (f ⁻¹' hull X a) := by
  rw [instTopologicalSpace_def, continuous_generateFrom_iff]
  refine ⟨fun h a ↦ isOpen_compl_iff.mp (h (hull X a)ᶜ ⟨a, rfl⟩), ?_⟩
  rintro h _ ⟨a, rfl⟩; exact (h a).isOpen_compl

/-- The finite unions of subbasic closed hulls form a closed basis for `IdealSpace X`. -/
theorem isClosedBasis_basicCloseds (X : Set (Ideal R)) : IsClosedBasis (basicCloseds X) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ x hx
    refine ⟨(A ∪ B)ᶜ, ⟨A ∪ B, union_mem_basicCloseds X hA hB, rfl⟩, ?_, ?_⟩
    · simpa [Set.compl_union] using hx
    · simp
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr ?_
    exact ⟨(∅ : Set (IdealSpace X))ᶜ, ⟨∅, empty_mem_basicCloseds X, rfl⟩, by simp⟩
  · refine le_antisymm ?_ ?_
    · refine le_generateFrom fun U hU ↦ ?_
      rcases hU with ⟨A, hA, rfl⟩; exact (isClosed_basicCloseds hA).isOpen_compl
    · refine le_generateFrom fun U hU ↦ ?_
      rcases hU with ⟨a, rfl⟩
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨hull X a, hull_mem_basicCloseds X a, rfl⟩

/-- The ideal-space topology on `IdealSpace X` equals the subspace topology induced along
`asIdeal` from the lower topology `Topology.lower (Ideal R)`. -/
theorem instTopologicalSpace_eq_induced_lower (X : Set (Ideal R)) :
    (instTopologicalSpace : TopologicalSpace (IdealSpace X)) =
      TopologicalSpace.induced asIdeal (Topology.lower (Ideal R)) := by
  rw [instTopologicalSpace_def, Topology.lower, induced_generateFrom_eq]
  congr 1; ext U
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨(Set.Ici a)ᶜ, ⟨a, rfl⟩, by ext s; simp⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, by ext s; simp⟩

/-- A subset of `IdealSpace X` is closed if and only if it is an intersection of members of
`basicCloseds X`. -/
theorem isClosed_iff_eq_sInter_basicCloseds {X : Set (Ideal R)} {C : Set (IdealSpace X)} :
    IsClosed C ↔ ∃ 𝒞 ⊆ basicCloseds X, C = ⋂₀ 𝒞 :=
  (isClosedBasis_basicCloseds X).isClosed_iff_eq_sInter

variable (R) in
/-- Canonical homeomorphism between `IdealSpace (primeIdeals R)` and Mathlib's
`PrimeSpectrum R`. -/
@[expose] def homeomorphPrimeSpectrum : IdealSpace (primeIdeals R) ≃ₜ PrimeSpectrum R where
  toFun s := ⟨s.asIdeal, s.mem⟩
  invFun p := ⟨p.asIdeal, p.isPrime⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    have hpre : (fun s : IdealSpace (primeIdeals R) ↦
        (⟨s.asIdeal, s.mem⟩ : PrimeSpectrum R)) ⁻¹' PrimeSpectrum.zeroLocus (I : Set R) =
        hull (primeIdeals R) I := by
      ext s; simp [PrimeSpectrum.mem_zeroLocus]
    rw [hpre]; exact isClosed_hull (primeIdeals R) I
  continuous_invFun := by
    rw [continuous_iff_isClosed_preimage_hull]
    intro a
    have hpre : (fun p : PrimeSpectrum R ↦
        (⟨p.asIdeal, p.isPrime⟩ : IdealSpace (primeIdeals R))) ⁻¹' hull (primeIdeals R) a =
        PrimeSpectrum.zeroLocus (a : Set R) := by
      ext p; simp [PrimeSpectrum.mem_zeroLocus]
    rw [hpre]; exact PrimeSpectrum.isClosed_zeroLocus (a : Set R)

@[simp, grind =] theorem homeomorphPrimeSpectrum_apply_asIdeal (s : IdealSpace (primeIdeals R)) :
    (homeomorphPrimeSpectrum R s).asIdeal = s.asIdeal := by rfl
@[simp, grind =] theorem homeomorphPrimeSpectrum_symm_apply_asIdeal (p : PrimeSpectrum R) :
    ((homeomorphPrimeSpectrum R).symm p).asIdeal = p.asIdeal := by rfl

variable (R) in
/-- Canonical homeomorphism between `IdealSpace (maximalIdeals R)` and Mathlib's
`MaximalSpectrum R`. -/
def homeomorphMaximalSpectrum : IdealSpace (maximalIdeals R) ≃ₜ MaximalSpectrum R where
  toFun s := ⟨s.asIdeal, s.mem⟩
  invFun m := ⟨m.asIdeal, m.isMaximal⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    have hpre : (MaximalSpectrum.toPrimeSpectrum ∘
        fun s : IdealSpace (maximalIdeals R) ↦ (⟨s.asIdeal, s.mem⟩ : MaximalSpectrum R)) ⁻¹'
        PrimeSpectrum.zeroLocus (I : Set R) = hull (maximalIdeals R) I := by
      ext s; simp [MaximalSpectrum.toPrimeSpectrum, PrimeSpectrum.mem_zeroLocus]
    rw [hpre]; exact isClosed_hull (maximalIdeals R) I
  continuous_invFun := by
    rw [continuous_iff_isClosed_preimage_hull]
    intro a
    have hpre : (fun m : MaximalSpectrum R ↦
        (⟨m.asIdeal, m.isMaximal⟩ : IdealSpace (maximalIdeals R))) ⁻¹' hull (maximalIdeals R) a =
        MaximalSpectrum.toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus (a : Set R) := by
      ext m; simp [MaximalSpectrum.toPrimeSpectrum, PrimeSpectrum.mem_zeroLocus]
    rw [hpre]
    exact (PrimeSpectrum.isClosed_zeroLocus (a : Set R)).preimage
      MaximalSpectrum.toPrimeSpectrum_continuous

@[simp, grind =] theorem homeomorphMaximalSpectrum_apply_asIdeal
    (s : IdealSpace (maximalIdeals R)) :
    (homeomorphMaximalSpectrum R s).asIdeal = s.asIdeal := by rfl
@[simp, grind =] theorem homeomorphMaximalSpectrum_symm_apply_asIdeal (m : MaximalSpectrum R) :
    ((homeomorphMaximalSpectrum R).symm m).asIdeal = m.asIdeal := by rfl

end Topology

/-! ### Section 1: Properties of Hull, Kernel, and `X`-Radical -/

section HullKernelProperties

variable {R : Type*} [CommRing R]

/-- The pair `(kernel, hull)` forms an antitone Galois connection between `Set (IdealSpace X)` and
`Ideal R`, expressed as a monotone Galois connection into `(Ideal R)ᵒᵈ`. -/
theorem gc (X : Set (Ideal R)) :
    GaloisConnection (α := Set (IdealSpace X)) (β := (Ideal R)ᵒᵈ)
      (OrderDual.toDual ∘ kernel) (hull X ∘ OrderDual.ofDual) := fun S a ↦ by
  simp only [Function.comp_apply, OrderDual.toDual_le, le_kernel_iff, Set.subset_def, mem_hull]

/-- Adjointness of `hull` and `kernel`: `S ⊆ hull X a` if and only if `a ≤ kernel S`. -/
theorem subset_hull_iff_le_kernel {X : Set (Ideal R)} {S : Set (IdealSpace X)} {a : Ideal R} :
    S ⊆ hull X a ↔ a ≤ kernel S :=
  (gc X S (OrderDual.toDual a)).symm

/-- The Galois closure operator on `Set (IdealSpace X)` induced by `gc X`. -/
def hullKernelClosureOp (X : Set (Ideal R)) : ClosureOperator (Set (IdealSpace X)) :=
  (gc X).closureOperator
@[simp, grind =] theorem hullKernelClosureOp_apply (X : Set (Ideal R)) (S : Set (IdealSpace X)) :
    hullKernelClosureOp X S = hullKernel X S := by rfl
/-- Every subset `S` is contained in its hull-kernel closure `hullKernel X S`. -/
theorem subset_hullKernel (X : Set (Ideal R)) (S : Set (IdealSpace X)) : S ⊆ hullKernel X S :=
  (hullKernelClosureOp X).le_closure S
/-- The hull-kernel closure operator `hullKernel X` is monotone. -/
theorem monotone_hullKernel (X : Set (Ideal R)) : Monotone (hullKernel X) :=
  (hullKernelClosureOp X).monotone
@[simp, grind =] theorem hullKernel_hullKernel (X : Set (Ideal R)) (S : Set (IdealSpace X)) :
    hullKernel X (hullKernel X S) = hullKernel X S := (hullKernelClosureOp X).idempotent S
@[simp, grind =] theorem kernel_hullKernel {X : Set (Ideal R)} (S : Set (IdealSpace X)) :
    kernel (hullKernel X S) = kernel S := OrderDual.ofDual.injective ((gc X).l_u_l_eq_l S)

/-- The hull map `hull X` is order-reversing. -/
theorem antitone_hull (X : Set (Ideal R)) : Antitone (hull X) := fun _ _ hab _ hs ↦ hab.trans hs
/-- The kernel map `kernel` is order-reversing. -/
theorem antitone_kernel {X : Set (Ideal R)} : Antitone (kernel (X := X)) :=
  fun _ _ hST ↦ le_kernel_iff.mpr fun _ hs ↦ kernel_le_asIdeal (hST hs)
/-- Whenever `⊤ ∉ X`, the hull of the improper ideal `⊤` is empty. -/
theorem hull_top {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X) : hull X ⊤ = ∅ := by
  ext s; simp only [mem_hull, top_le_iff, Set.mem_empty_iff_false, iff_false]
  intro h; exact hX (h ▸ s.mem)
@[simp, grind =] theorem hull_bot (X : Set (Ideal R)) : hull X ⊥ = Set.univ := by ext s; simp
@[simp, grind =] theorem kernel_empty (X : Set (Ideal R)) :
    kernel (∅ : Set (IdealSpace X)) = ⊤ := by simp [kernel_def]
/-- Whenever `⊤ ∉ X`, the hull-kernel closure of the empty set is empty. -/
theorem hullKernel_empty {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X) : hullKernel X ∅ = ∅ := by
  rw [hullKernel_def, kernel_empty, hull_top hX]
@[simp, grind =] theorem hullKernel_univ (X : Set (Ideal R)) :
    hullKernel X Set.univ = Set.univ := Set.eq_univ_of_subset (subset_hullKernel X Set.univ) rfl

/-- The union of two hulls is contained in the hull of their intersection. -/
theorem hull_union_subset_hull_inf (X : Set (Ideal R)) (a b : Ideal R) :
    hull X a ∪ hull X b ⊆ hull X (a ⊓ b) :=
  Set.union_subset (antitone_hull X inf_le_left) (antitone_hull X inf_le_right)
/-- The hull of an intersection of two ideals is contained in the hull of their product. -/
theorem hull_inf_subset_hull_mul (X : Set (Ideal R)) (a b : Ideal R) :
    hull X (a ⊓ b) ⊆ hull X (a * b) := antitone_hull X Ideal.mul_le_inf
/-- The hull of an indexed supremum of ideals is the intersection of their hulls. -/
theorem hull_iSup {ι : Sort*} (X : Set (Ideal R)) (f : ι → Ideal R) :
    hull X (⨆ i, f i) = ⋂ i, hull X (f i) := by ext s; simp [iSup_le_iff]
/-- The hull of a supremum of a set of ideals is the intersection of their hulls. -/
theorem hull_sSup (X : Set (Ideal R)) (S : Set (Ideal R)) :
    hull X (sSup S) = ⋂ a ∈ S, hull X a := by ext s; simp [sSup_le_iff]
@[simp, grind =] theorem hull_sup (X : Set (Ideal R)) (a b : Ideal R) :
    hull X (a ⊔ b) = hull X a ∩ hull X b := by ext s; simp [sup_le_iff]

/-- The kernel of an indexed union of subsets of `IdealSpace X` is the infimum of their kernels. -/
theorem kernel_iUnion {ι : Sort*} {X : Set (Ideal R)} (S : ι → Set (IdealSpace X)) :
    kernel (⋃ i, S i) = ⨅ i, kernel (S i) := by
  apply le_antisymm
  · exact le_iInf fun i ↦ antitone_kernel (Set.subset_iUnion S i)
  · rw [le_kernel_iff]
    intro s hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    exact (iInf_le _ i).trans (kernel_le_asIdeal hi)

/-- The kernel of a union of a family of subsets of `IdealSpace X` is the infimum of their
kernels. -/
theorem kernel_sUnion {X : Set (Ideal R)} (𝒮 : Set (Set (IdealSpace X))) :
    kernel (⋃₀ 𝒮) = ⨅ S ∈ 𝒮, kernel S := by
  rw [Set.sUnion_eq_biUnion, kernel_iUnion]
  exact iInf_congr fun _ ↦ kernel_iUnion _

@[simp, grind =] theorem kernel_union {X : Set (Ideal R)} (S T : Set (IdealSpace X)) :
    kernel (S ∪ T) = kernel S ⊓ kernel T := by
  apply le_antisymm
  · exact le_inf (antitone_kernel Set.subset_union_left) (antitone_kernel Set.subset_union_right)
  · rw [le_kernel_iff]
    rintro s (hs | hs)
    · exact inf_le_left.trans (kernel_le_asIdeal hs)
    · exact inf_le_right.trans (kernel_le_asIdeal hs)

/-- The hull of the radical of an ideal is contained in the hull of the ideal. -/
theorem hull_radical_subset (X : Set (Ideal R)) (a : Ideal R) :
    hull X a.radical ⊆ hull X a :=
  antitone_hull X Ideal.le_radical

/-- Three-way characterization of when the hull map is invariant under taking ideal radicals:
(1) `hull X a = hull X a.radical` for every ideal `a`,
(2) `hull X a = hull X a.radical` for every `a ∈ X`,
(3) every ideal in `X` is a radical ideal. -/
theorem hull_radical_eq_tfae (X : Set (Ideal R)) :
    List.TFAE
      [∀ a : Ideal R, hull X a = hull X a.radical,
       ∀ a ∈ X, hull X a = hull X a.radical,
       ∀ a ∈ X, a.IsRadical] := by
  tfae_have 1 → 2 := fun h a _ ↦ h a
  tfae_have 2 → 3 := fun h a ha ↦ by
    have hmem : (⟨a, ha⟩ : IdealSpace X) ∈ hull X a.radical := by
      rw [← h a ha]; exact mem_hull.mpr le_rfl
    exact fun x hx ↦ hmem hx
  tfae_have 3 → 1 := fun h a ↦ by
    refine Set.Subset.antisymm (fun s hs ↦ ?_) (hull_radical_subset X a)
    have hrad : s.asIdeal.radical = s.asIdeal := (h s.asIdeal s.mem).radical
    rw [mem_hull, ← hrad]
    exact Ideal.radical_mono hs
  tfae_finish

/-- On the spectrum of strongly irreducible ideals, the hull of an intersection of two ideals
equals the union of their hulls. -/
theorem hull_inf_stronglyIrreducibleIdeals (a b : Ideal R) :
    hull (stronglyIrreducibleIdeals R) (a ⊓ b) =
      hull (stronglyIrreducibleIdeals R) a ∪ hull (stronglyIrreducibleIdeals R) b :=
  Set.Subset.antisymm (fun s hs ↦ s.mem.2 (mem_hull.mp hs))
    (hull_union_subset_hull_inf (stronglyIrreducibleIdeals R) a b)

/-- On the prime spectrum, the hull of a product of two ideals equals the union of their hulls. -/
theorem hull_mul_primeIdeals (a b : Ideal R) :
    hull (primeIdeals R) (a * b) = hull (primeIdeals R) a ∪ hull (primeIdeals R) b :=
  Set.Subset.antisymm (fun s hs ↦ s.mem.mul_le.mp (mem_hull.mp hs))
    ((hull_union_subset_hull_inf (primeIdeals R) a b).trans
      (hull_inf_subset_hull_mul (primeIdeals R) a b))

/-- On the prime spectrum, the hull of an ideal coincides with the hull of its radical. -/
theorem hull_radical_primeIdeals (a : Ideal R) :
    hull (primeIdeals R) a = hull (primeIdeals R) a.radical := by
  have h : ∀ I : Ideal R, hull (primeIdeals R) I = hull (primeIdeals R) I.radical :=
    ((hull_radical_eq_tfae (primeIdeals R)).out 3 1).mp fun _ hp ↦ Ideal.IsPrime.isRadical hp
  exact h a

/-- Every ideal `a` is contained in its `X`-radical `xRadical X a`. -/
theorem le_xRadical (X : Set (Ideal R)) (a : Ideal R) : a ≤ xRadical X a :=
  subset_hull_iff_le_kernel.mp Set.Subset.rfl

/-- The `X`-radical map `xRadical X` is monotone. -/
theorem monotone_xRadical (X : Set (Ideal R)) : Monotone (xRadical X) :=
  fun _ _ hab ↦ antitone_kernel (antitone_hull X hab)

/-- If `a ∈ X`, then `xRadical X a = a`. -/
theorem xRadical_eq_self_of_mem {X : Set (Ideal R)} {a : Ideal R} (ha : a ∈ X) :
    xRadical X a = a :=
  le_antisymm (kernel_le_asIdeal (s := ⟨a, ha⟩) (mem_hull.mpr le_rfl)) (le_xRadical X a)

@[simp, grind =] theorem hull_xRadical (X : Set (Ideal R)) (a : Ideal R) :
    hull X (xRadical X a) = hull X a :=
  Set.Subset.antisymm (antitone_hull X (le_xRadical X a)) (subset_hull_iff_le_kernel.mpr le_rfl)

@[simp, grind =] theorem xRadical_xRadical (X : Set (Ideal R)) (a : Ideal R) :
    xRadical X (xRadical X a) = xRadical X a := by
  rw [xRadical_def, hull_xRadical, ← xRadical_def]

/-- Inclusion of hulls is equivalent to the reverse inclusion of `X`-radicals. -/
theorem hull_subset_hull_iff (X : Set (Ideal R)) (a b : Ideal R) :
    hull X a ⊆ hull X b ↔ xRadical X b ≤ xRadical X a := by
  refine ⟨fun h ↦ antitone_kernel h, fun h ↦ ?_⟩
  rw [← hull_xRadical X a, ← hull_xRadical X b]
  exact antitone_hull X h

/-- Whenever `X` contains all prime ideals of `R`, the `X`-radical of every ideal `a` is
contained in the ordinary radical `a.radical`. -/
theorem xRadical_le_radical_of_primeIdeals_subset {X : Set (Ideal R)}
    (hX : primeIdeals R ⊆ X) (a : Ideal R) : xRadical X a ≤ a.radical := by
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro p ⟨hap, hp⟩
  exact kernel_le_asIdeal (s := ⟨p, hX hp⟩) hap

/-- The `X`-radical is bounded above by the ordinary radical for all ideals `a` if and only if
every prime ideal of `R` is fixed by `xRadical X`. -/
theorem forall_xRadical_le_radical_iff (X : Set (Ideal R)) :
    (∀ a : Ideal R, xRadical X a ≤ a.radical) ↔ ∀ p ∈ primeIdeals R, xRadical X p = p := by
  refine ⟨fun h p hp ↦ le_antisymm ((h p).trans hp.isRadical.radical.le) (le_xRadical X p),
    fun h a ↦ ?_⟩
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro p ⟨hap, hp⟩
  exact (monotone_xRadical X hap).trans (h p hp).le

/-- Counterexample showing that `xRadical X a ≤ a.radical` fails without a hypothesis on `X`:
for `R = ℤ`, `X = minimalPrimeIdeals ℤ` (which satisfies `⊤ ∉ X`), and `a = Ideal.span {(2 : ℤ)}`,
one has `xRadical X a = ⊤` while `a.radical ≠ ⊤`. -/
theorem not_xRadical_le_radical_int_minimalPrimes :
    ¬ xRadical (minimalPrimeIdeals ℤ) (Ideal.span {(2 : ℤ)}) ≤
      (Ideal.span {(2 : ℤ)}).radical := by
  have hhull : hull (minimalPrimeIdeals ℤ) (Ideal.span {(2 : ℤ)}) = ∅ := by
    ext s
    simp only [mem_hull, Set.mem_empty_iff_false, iff_false]
    intro hle
    have hbot : s.asIdeal = ⊥ :=
      le_antisymm (s.mem.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ hle (Ideal.subset_span rfl)
    rw [Ideal.mem_bot] at h2; omega
  intro hle
  have h1 : (1 : ℤ) ∈ (Ideal.span {(2 : ℤ)}).radical := by
    apply hle; rw [xRadical_def, hhull, kernel_empty]; trivial
  obtain ⟨n, hn⟩ := h1
  rw [one_pow, Ideal.mem_span_singleton] at hn; omega

/-- Over a commutative von Neumann regular ring `R`, if `X` contains all maximal ideals of `R`,
then `hull X a ⊆ hull X b` holds if and only if `b ≤ a`. -/
theorem hull_subset_hull_iff_le_of_isVonNeumannRegular [Ring.IsVonNeumannRegular R]
    {X : Set (Ideal R)} (hX : maximalIdeals R ⊆ X) (a b : Ideal R) :
    hull X a ⊆ hull X b ↔ b ≤ a := by
  have hrad : ∀ I : Ideal R, I.IsRadical :=
    ((Ring.isVonNeumannRegular_comm_tfae R).out 1 2).mp ‹_›
  have hred_dim : IsReduced R ∧ Ring.KrullDimLE 0 R :=
    ((Ring.isVonNeumannRegular_comm_tfae R).out 1 3).mp ‹_›
  have : Ring.KrullDimLE 0 R := hred_dim.2
  have hprime : primeIdeals R ⊆ X := fun p hp ↦ hX hp.isMaximal'
  have hxrad : ∀ I : Ideal R, xRadical X I = I := fun I ↦
    le_antisymm ((xRadical_le_radical_of_primeIdeals_subset hprime I).trans (hrad I).radical.le)
      (le_xRadical X I)
  rw [hull_subset_hull_iff, hxrad a, hxrad b]

/-- The product ring `ZMod 2 × ZMod 2 × ZMod 2` is von Neumann regular. -/
theorem isVonNeumannRegular_zmod2Prod :
    Ring.IsVonNeumannRegular (ZMod 2 × ZMod 2 × ZMod 2) := by
  refine ⟨fun a ↦ ⟨a, ?_⟩⟩
  have hz : ∀ y : ZMod 2, y * y * y = y := by decide
  ext
  · exact hz a.1
  · exact hz a.2.1
  · exact hz a.2.2

/-- Counterexample showing that over a commutative von Neumann regular ring, the equivalence
`hull X a ⊆ hull X b ↔ b ≤ a` fails without assuming `maximalIdeals R ⊆ X`: on the von Neumann
regular ring `ZMod 2 × ZMod 2 × ZMod 2` with `X = minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)`
(which satisfies `⊤ ∉ X`), there exist proper ideals `a` and `b` with `hull X a = ∅ ⊆ hull X b`
yet `¬ b ≤ a`. -/
theorem not_hull_subset_hull_iff_le_vonNeumannRegular_zmod2Prod :
    ¬ ∀ a b : Ideal (ZMod 2 × ZMod 2 × ZMod 2),
      hull (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)) a ⊆
        hull (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)) b ↔ b ≤ a := by
  intro hall
  let a : Ideal (ZMod 2 × ZMod 2 × ZMod 2) := Ideal.span {((1, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)}
  let b : Ideal (ZMod 2 × ZMod 2 × ZMod 2) := Ideal.span {((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2)}
  let J : Ideal (ZMod 2 × ZMod 2 × ZMod 2) := Ideal.span {((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)}
  have hJa : J ≤ a := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmul : ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) = (1, 0, 0) * (1, 1, 0) := by decide
    rw [hmul]
    exact a.mul_mem_left (1, 0, 0) (Ideal.subset_span rfl)
  have hJne_a : J ≠ a := by
    intro hEq
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hEq ▸ Ideal.subset_span rfl :
      ((1, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2) ∈ J)
    have := congrArg (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.2.1) hr
    simp at this
  have hJne_bot : J ≠ ⊥ := by
    intro hbot
    have hmem : ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem
    have := congrArg Prod.fst hmem
    simp at this
  have hhull_a : hull (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)) a = ∅ := by
    ext s
    simp only [mem_hull, Set.mem_empty_iff_false, iff_false]
    intro has
    exact hJne_bot (s.mem.1.2 J (lt_of_lt_of_le (lt_of_le_of_ne hJa hJne_a) has))
  have hba : b ≤ a := (hall a b).mp (by rw [hhull_a]; exact Set.empty_subset _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hba (Ideal.subset_span rfl))
  have := congrArg (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.2.2) hr
  simp at this

/-- The collection `subbasicCloseds X` of all hulls equals the collection `hullKernelCloseds X`
of all hull-kernel closures. -/
theorem subbasicCloseds_eq_hullKernelCloseds (X : Set (Ideal R)) :
    subbasicCloseds X = hullKernelCloseds X := by
  ext A
  simp only [mem_subbasicCloseds_iff, mem_hullKernelCloseds_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨hull X a, by rw [hullKernel_def, ← xRadical_def, hull_xRadical, ha]⟩,
    fun ⟨S, hS⟩ ↦ ⟨kernel S, hS⟩⟩

end HullKernelProperties

end IdealSpace

end Papers.arxiv_2203_09586
