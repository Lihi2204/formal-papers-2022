module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmelo A. Finocchiaro, Amartya Goswami,
   Dario Spirito, "Distinguished classes of ideal spaces and their topological properties",
   arXiv:2209.12960, https://arxiv.org/abs/2209.12960, DOI:
   https://doi.org/10.1080/00927872.2022.2141767. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Spectral.Basic
public import TauCeti.Topology.Spectral.ProConstructible
public import Papers.arxiv_2209_12960.TopologicalPrelims

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span

/-!
# Ideal Spaces Endowed with the Coarse Lower Topology

This module develops the foundational definitions and sobriety/spectrality results for ideal
spaces `X ⊆ WithLower (Ideal R)` of a commutative ring `R` endowed with the coarse lower topology,
covering Section 3 (spectrality of `Idl(R)` and `Prp(R)`, Theorem 3.1) and Section 4.1
of `ideal_spectral_spaces.tex`:

- The 15 distinguished ideal subspaces (`Papers.arxiv_2209_12960.specSet`,
  `Papers.arxiv_2209_12960.maxSet`, `Papers.arxiv_2209_12960.prpSet`,
  `Papers.arxiv_2209_12960.radSet`, `Papers.arxiv_2209_12960.minSet`,
  `Papers.arxiv_2209_12960.spnSet`, `Papers.arxiv_2209_12960.prmSet`,
  `Papers.arxiv_2209_12960.nilSet`, `Papers.arxiv_2209_12960.nipSet`,
  `Papers.arxiv_2209_12960.irrSet`, `Papers.arxiv_2209_12960.ircSet`,
  `Papers.arxiv_2209_12960.prnSet`, `Papers.arxiv_2209_12960.regSet`,
  `Papers.arxiv_2209_12960.fgnSet`, `Papers.arxiv_2209_12960.irsSet`) and the `X`-radical
  `Papers.arxiv_2209_12960.specRadical`.
- Spectrality of `WithLower (Ideal R)`
  (`Papers.arxiv_2209_12960.instSpectralSpaceWithLowerIdeal`), pro-constructibility and
  spectrality of `Papers.arxiv_2209_12960.prpSet R`
  (`Papers.arxiv_2209_12960.isProConstructible_prpSet`,
  `Papers.arxiv_2209_12960.spectralSpace_prpSet`), and identification of
  `Papers.arxiv_2209_12960.specSet R` with `PrimeSpectrum R`
  (`Papers.arxiv_2209_12960.specSetHomeomorphPrimeSpectrum`,
  `Papers.arxiv_2209_12960.spectralSpace_specSet`).
- The radical-like sobriety criterion (`Papers.arxiv_2209_12960.quasiSober_iff_specRadical_mem`)
  and sobriety of `Papers.arxiv_2209_12960.irsSet R`
  (`Papers.arxiv_2209_12960.quasiSober_irsSet`).

## Main declarations

- `Papers.arxiv_2209_12960.specSet`, `Papers.arxiv_2209_12960.maxSet`,
  `Papers.arxiv_2209_12960.prpSet`, `Papers.arxiv_2209_12960.radSet`,
  `Papers.arxiv_2209_12960.minSet`, `Papers.arxiv_2209_12960.spnSet`,
  `Papers.arxiv_2209_12960.prmSet`, `Papers.arxiv_2209_12960.nilSet`,
  `Papers.arxiv_2209_12960.nipSet`, `Papers.arxiv_2209_12960.irrSet`,
  `Papers.arxiv_2209_12960.ircSet`, `Papers.arxiv_2209_12960.prnSet`,
  `Papers.arxiv_2209_12960.regSet`, `Papers.arxiv_2209_12960.fgnSet`,
  `Papers.arxiv_2209_12960.irsSet`
- `Papers.arxiv_2209_12960.specRadical`
- `Papers.arxiv_2209_12960.instSpectralSpaceWithLowerIdeal`,
  `Papers.arxiv_2209_12960.isProConstructible_prpSet`,
  `Papers.arxiv_2209_12960.spectralSpace_prpSet`,
  `Papers.arxiv_2209_12960.specSetHomeomorphPrimeSpectrum`,
  `Papers.arxiv_2209_12960.spectralSpace_specSet`
- `Papers.arxiv_2209_12960.quasiSober_iff_specRadical_mem`
- `Papers.arxiv_2209_12960.quasiSober_irsSet`, `Papers.arxiv_2209_12960.quasiSober_specSet`,
  `Papers.arxiv_2209_12960.quasiSober_prpSet`

## Source correspondence

- `ideal_spectral_spaces.tex` (`arXiv:2209.12960v1`, Section 3 and
  Section 4.1):
  - Distinguished ideal spaces and spectrality of `Idl(R)` and `Prp(R)`:
    `Papers.arxiv_2209_12960.specSet`–`Papers.arxiv_2209_12960.irsSet`,
    `Papers.arxiv_2209_12960.instSpectralSpaceWithLowerIdeal`,
    `Papers.arxiv_2209_12960.isProConstructible_prpSet`,
    `Papers.arxiv_2209_12960.spectralSpace_prpSet`
  - Theorem 3.1: `Papers.arxiv_2209_12960.quasiSober_iff_specRadical_mem`
  - Section 4.1: `Papers.arxiv_2209_12960.quasiSober_irsSet`,
    `Papers.arxiv_2209_12960.quasiSober_specSet`, `Papers.arxiv_2209_12960.quasiSober_prpSet`
-/

@[expose] public section

namespace Papers.arxiv_2209_12960

open Set TopologicalSpace Topology Ideal

section DistinguishedSpaces

variable (R : Type*) [CommRing R]

/-- The space `Spec(R)` of prime ideals inside `WithLower (Ideal R)`. -/
def specSet : Set (WithLower (Ideal R)) :=
  {I | (WithLower.ofLower I).IsPrime}

/-- The space `Max(R)` of maximal ideals inside `WithLower (Ideal R)`. -/
def maxSet : Set (WithLower (Ideal R)) :=
  {I | (WithLower.ofLower I).IsMaximal}

/-- The space `Prp(R)` of proper ideals inside `WithLower (Ideal R)`. -/
def prpSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ≠ ⊤}

/-- The space `Rad(R)` of radical ideals inside `WithLower (Ideal R)`. -/
def radSet : Set (WithLower (Ideal R)) :=
  {I | (WithLower.ofLower I).IsRadical}

/-- The space `Min(R)` of minimal nonzero ideals inside `WithLower (Ideal R)`. -/
def minSet : Set (WithLower (Ideal R)) :=
  {I | Minimal (fun J : Ideal R ↦ J ≠ ⊥) (WithLower.ofLower I)}

/-- The space `Spn(R)` of minimal prime ideals inside `WithLower (Ideal R)`. -/
def spnSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ∈ minimalPrimes R}

/-- The space `Prm(R)` of primary ideals inside `WithLower (Ideal R)`. -/
def prmSet : Set (WithLower (Ideal R)) :=
  {I | (WithLower.ofLower I).IsPrimary}

/-- The space `Nil(R)` of nil ideals inside `WithLower (Ideal R)`. -/
def nilSet : Set (WithLower (Ideal R)) :=
  {I | ∀ x ∈ WithLower.ofLower I, IsNilpotent x}

/-- The space `Nip(R)` of nilpotent ideals inside `WithLower (Ideal R)`. -/
def nipSet : Set (WithLower (Ideal R)) :=
  {I | IsNilpotent (WithLower.ofLower I)}

/-- The space `Irr(R)` of proper meet-irreducible ideals inside `WithLower (Ideal R)`. -/
def irrSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ≠ ⊤ ∧
    ∀ A B : Ideal R, A ⊓ B = WithLower.ofLower I →
      A = WithLower.ofLower I ∨ B = WithLower.ofLower I}

/-- The space `Irc(R)` of completely irreducible ideals inside `WithLower (Ideal R)`. -/
def ircSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ≠ ⊤ ∧
    ∀ S : Set (Ideal R), sInf S = WithLower.ofLower I → WithLower.ofLower I ∈ S}

/-- The space `Prn(R)` of principal ideals inside `WithLower (Ideal R)`. -/
def prnSet : Set (WithLower (Ideal R)) :=
  {I | (WithLower.ofLower I).IsPrincipal}

/-- The space `Reg(R)` of proper regular ideals inside `WithLower (Ideal R)`. -/
def regSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ≠ ⊤ ∧ ∃ r ∈ WithLower.ofLower I, r ∈ nonZeroDivisors R}

/-- The space `Fgn(R)` of proper finitely generated ideals inside `WithLower (Ideal R)`. -/
def fgnSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ≠ ⊤ ∧ (WithLower.ofLower I).FG}

/-- The space `Irs(R)` of proper strongly irreducible ideals inside `WithLower (Ideal R)`. -/
def irsSet : Set (WithLower (Ideal R)) :=
  {I | WithLower.ofLower I ≠ ⊤ ∧
    ∀ A B : Ideal R, A ⊓ B ≤ WithLower.ofLower I →
      A ≤ WithLower.ofLower I ∨ B ≤ WithLower.ofLower I}

variable {R}

@[simp, grind =] theorem mem_specSet_iff {I : WithLower (Ideal R)} :
    I ∈ specSet R ↔ (WithLower.ofLower I).IsPrime := Iff.rfl

@[simp, grind =] theorem mem_maxSet_iff {I : WithLower (Ideal R)} :
    I ∈ maxSet R ↔ (WithLower.ofLower I).IsMaximal := Iff.rfl

@[simp, grind =] theorem mem_prpSet_iff {I : WithLower (Ideal R)} :
    I ∈ prpSet R ↔ WithLower.ofLower I ≠ ⊤ := Iff.rfl

@[simp, grind =] theorem mem_radSet_iff {I : WithLower (Ideal R)} :
    I ∈ radSet R ↔ (WithLower.ofLower I).IsRadical := Iff.rfl

@[simp, grind =] theorem mem_minSet_iff {I : WithLower (Ideal R)} :
    I ∈ minSet R ↔ Minimal (fun J : Ideal R ↦ J ≠ ⊥) (WithLower.ofLower I) := Iff.rfl

@[simp, grind =] theorem mem_spnSet_iff {I : WithLower (Ideal R)} :
    I ∈ spnSet R ↔ WithLower.ofLower I ∈ minimalPrimes R := Iff.rfl

@[simp, grind =] theorem mem_prmSet_iff {I : WithLower (Ideal R)} :
    I ∈ prmSet R ↔ (WithLower.ofLower I).IsPrimary := Iff.rfl

@[simp, grind =] theorem mem_nilSet_iff {I : WithLower (Ideal R)} :
    I ∈ nilSet R ↔ ∀ x ∈ WithLower.ofLower I, IsNilpotent x := Iff.rfl

@[simp, grind =] theorem mem_nipSet_iff {I : WithLower (Ideal R)} :
    I ∈ nipSet R ↔ IsNilpotent (WithLower.ofLower I) := Iff.rfl

@[simp, grind =] theorem mem_irrSet_iff {I : WithLower (Ideal R)} :
    I ∈ irrSet R ↔ WithLower.ofLower I ≠ ⊤ ∧
      ∀ A B : Ideal R, A ⊓ B = WithLower.ofLower I →
        A = WithLower.ofLower I ∨ B = WithLower.ofLower I := Iff.rfl

@[simp, grind =] theorem mem_ircSet_iff {I : WithLower (Ideal R)} :
    I ∈ ircSet R ↔ WithLower.ofLower I ≠ ⊤ ∧
      ∀ S : Set (Ideal R), sInf S = WithLower.ofLower I → WithLower.ofLower I ∈ S := Iff.rfl

@[simp, grind =] theorem mem_prnSet_iff {I : WithLower (Ideal R)} :
    I ∈ prnSet R ↔ (WithLower.ofLower I).IsPrincipal := Iff.rfl

@[simp, grind =] theorem mem_regSet_iff {I : WithLower (Ideal R)} :
    I ∈ regSet R ↔ WithLower.ofLower I ≠ ⊤ ∧
      ∃ r ∈ WithLower.ofLower I, r ∈ nonZeroDivisors R := Iff.rfl

@[simp, grind =] theorem mem_fgnSet_iff {I : WithLower (Ideal R)} :
    I ∈ fgnSet R ↔ WithLower.ofLower I ≠ ⊤ ∧ (WithLower.ofLower I).FG := Iff.rfl

@[simp, grind =] theorem mem_irsSet_iff {I : WithLower (Ideal R)} :
    I ∈ irsSet R ↔ WithLower.ofLower I ≠ ⊤ ∧
      ∀ A B : Ideal R, A ⊓ B ≤ WithLower.ofLower I →
        A ≤ WithLower.ofLower I ∨ B ≤ WithLower.ofLower I := Iff.rfl

theorem maxSet_subset_specSet : maxSet R ⊆ specSet R := fun _ h ↦ h.isPrime
theorem maxSet_subset_prpSet : maxSet R ⊆ prpSet R := fun _ h ↦ h.ne_top
theorem specSet_subset_prmSet : specSet R ⊆ prmSet R := fun _ h ↦ h.isPrimary
theorem specSet_subset_radSet : specSet R ⊆ radSet R := fun _ h ↦ h.isRadical
theorem specSet_subset_irsSet : specSet R ⊆ irsSet R := fun _ h ↦
  ⟨h.ne_top, fun _ _ hAB ↦ h.mul_le.mp (le_trans Ideal.mul_le_inf hAB)⟩
theorem maxSet_subset_irsSet : maxSet R ⊆ irsSet R :=
  maxSet_subset_specSet.trans specSet_subset_irsSet
theorem maxSet_subset_prmSet : maxSet R ⊆ prmSet R :=
  maxSet_subset_specSet.trans specSet_subset_prmSet
theorem maxSet_subset_radSet : maxSet R ⊆ radSet R :=
  maxSet_subset_specSet.trans specSet_subset_radSet
theorem irsSet_subset_irrSet : irsSet R ⊆ irrSet R := fun _ ⟨hne, h⟩ ↦
  ⟨hne, fun A B hAB ↦ (h A B hAB.le).imp
    (fun hA ↦ le_antisymm hA (hAB ▸ inf_le_left))
    (fun hB ↦ le_antisymm hB (hAB ▸ inf_le_right))⟩
theorem maxSet_subset_irrSet : maxSet R ⊆ irrSet R :=
  maxSet_subset_irsSet.trans irsSet_subset_irrSet

theorem maxSet_subset_ircSet : maxSet R ⊆ ircSet R := by
  intro I hI
  refine ⟨hI.ne_top, fun S hS ↦ ?_⟩
  by_contra hnot
  have hle : ∀ J ∈ S, WithLower.ofLower I < J := fun J hJS ↦
    lt_of_le_of_ne (hS ▸ sInf_le hJS) fun heq ↦ hnot (heq ▸ hJS)
  have htop : ∀ J ∈ S, J = ⊤ := fun J hJS ↦ hI.1.2 J (hle J hJS)
  have hs : sInf S = ⊤ := le_antisymm le_top (le_sInf fun J hJS ↦ (htop J hJS).ge)
  exact hI.ne_top (hS.symm.trans hs)

end DistinguishedSpaces

section CoarseLowerBasics

variable {R : Type*} [CommRing R]

/-- Specialization in `WithLower (Ideal R)` coincides with ideal inclusion. -/
theorem withLower_specializes_iff {I J : WithLower (Ideal R)} :
    I ⤳ J ↔ WithLower.ofLower I ≤ WithLower.ofLower J := by
  rw [specializes_iff_mem_closure, IsLower.closure_singleton, mem_Ici]
  rfl

attribute [scoped simp] withLower_specializes_iff

/-- In `WithLower (Ideal R)`, the principal upper cone `{I | a ≤ I}` is closed. -/
theorem isClosed_Ici_withLower (a : Ideal R) :
    IsClosed (Ici (WithLower.toLower a)) :=
  isClosed_Ici

/-- In `WithLower (Ideal R)`, the non-containment set `{I | x ∉ I}` is open. -/
theorem isOpen_notMem_withLower (x : R) :
    IsOpen {I : WithLower (Ideal R) | x ∉ WithLower.ofLower I} := by
  have heq : {I : WithLower (Ideal R) | x ∉ WithLower.ofLower I} =
      (Ici (WithLower.toLower (span ({x} : Set R))))ᶜ := by
    ext I
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Ici]
    exact (Ideal.span_singleton_le_iff_mem _).not.symm
  rw [heq]
  exact (isClosed_Ici_withLower _).isOpen_compl

/-- In `WithLower (Ideal R)`, the subbasic open `(Ici a)ᶜ` is the union of `{I | x ∉ I}` for
`x ∈ a`. -/
theorem compl_Ici_eq_biUnion_notMem (a : Ideal R) :
    (Ici (WithLower.toLower a))ᶜ =
      ⋃ x ∈ (a : Set R), {I : WithLower (Ideal R) | x ∉ WithLower.ofLower I} := by
  ext I
  simp only [mem_compl_iff, mem_Ici, mem_iUnion, SetLike.mem_coe, mem_ofPred_eq]
  change ¬ (a ≤ WithLower.ofLower I) ↔ _
  rw [IsConcreteLE.le_iff]
  push Not
  exact ⟨fun ⟨x, hx, hnx⟩ ↦ ⟨x, hx, hnx⟩, fun ⟨x, hx, hnx⟩ ↦ ⟨x, hx, hnx⟩⟩

/-- Basic open sets in `WithLower (Ideal R)` determined by a finite set of elements not in the
ideal. -/
def basicOpen (F : Finset R) : Set (WithLower (Ideal R)) :=
  ⋂ x ∈ F, {I : WithLower (Ideal R) | x ∉ WithLower.ofLower I}

/-- Definitional expansion of `basicOpen`. -/
theorem basicOpen_def (F : Finset R) :
    basicOpen F = ⋂ x ∈ F, {I : WithLower (Ideal R) | x ∉ WithLower.ofLower I} :=
  rfl

/-- Membership in `basicOpen F`. -/
@[simp, grind =]
theorem mem_basicOpen_iff {F : Finset R} {I : WithLower (Ideal R)} :
    I ∈ basicOpen F ↔ ∀ x ∈ F, x ∉ WithLower.ofLower I := by
  simp [basicOpen]

@[simp]
theorem basicOpen_empty : basicOpen (∅ : Finset R) = Set.univ := by
  ext I
  simp

@[simp]
theorem basicOpen_union [DecidableEq R] (F G : Finset R) :
    basicOpen (F ∪ G) = basicOpen F ∩ basicOpen G := by
  ext I
  simp only [mem_basicOpen_iff, Finset.mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨hF, hG⟩ x hx ↦ hx.elim (hF x) (hG x)⟩

theorem isOpen_basicOpen (F : Finset R) : IsOpen (basicOpen F) :=
  F.finite_toSet.isOpen_biInter fun x _ ↦ isOpen_notMem_withLower x

private noncomputable def idealIndicator (I : WithLower (Ideal R)) : R → Bool := by
  classical
  exact fun r ↦ decide (r ∈ WithLower.ofLower I)

private lemma idealIndicator_eq_true {I : WithLower (Ideal R)} {r : R} :
    idealIndicator I r = true ↔ r ∈ WithLower.ofLower I := by
  classical
  simp [idealIndicator]

private lemma idealIndicator_eq_false {I : WithLower (Ideal R)} {r : R} :
    idealIndicator I r = false ↔ r ∉ WithLower.ofLower I := by
  classical
  simp [idealIndicator]

private lemma idealIndicator_injective : Function.Injective (idealIndicator (R := R)) := by
  intro I J h
  apply WithLower.ofLower.injective
  ext r
  rw [← idealIndicator_eq_true, ← idealIndicator_eq_true, h]

private lemma isClosed_range_idealIndicator :
    IsClosed (Set.range (idealIndicator (R := R))) := by
  let S : Set (R → Bool) :=
    {f | f 0 = true} ∩
      (⋂ p : R × R, {f | f p.1 = true → f p.2 = true → f (p.1 + p.2) = true}) ∩
      (⋂ p : R × R, {f | f p.2 = true → f (p.1 * p.2) = true})
  have hS_eq : Set.range (idealIndicator (R := R)) = S := by
    ext f
    constructor
    · rintro ⟨I, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact idealIndicator_eq_true.mpr (WithLower.ofLower I).zero_mem
      · refine mem_iInter.mpr fun ⟨a, b⟩ ha hb ↦ ?_
        exact idealIndicator_eq_true.mpr
          ((WithLower.ofLower I).add_mem (idealIndicator_eq_true.mp ha)
            (idealIndicator_eq_true.mp hb))
      · refine mem_iInter.mpr fun ⟨r, a⟩ ha ↦ ?_
        exact idealIndicator_eq_true.mpr
          ((WithLower.ofLower I).mul_mem_left r (idealIndicator_eq_true.mp ha))
    · rintro ⟨⟨h0, hadd⟩, hmul⟩
      let I : Ideal R :=
        { carrier := {r | f r = true}
          zero_mem' := h0
          add_mem' := fun {a b} ha hb ↦ mem_iInter.mp hadd (a, b) ha hb
          smul_mem' := fun r {a} ha ↦ mem_iInter.mp hmul (r, a) ha }
      refine ⟨WithLower.toLower I, ?_⟩
      ext r
      by_cases hr : f r = true
      · rw [hr, idealIndicator_eq_true]
        exact hr
      · have hrf : f r = false := Bool.eq_false_iff.mpr hr
        have hrnot : r ∉ I := hr
        rw [hrf, idealIndicator_eq_false]
        exact hrnot
  rw [hS_eq]
  have h0 : IsClosed {f : R → Bool | f 0 = true} :=
    isClosed_singleton.preimage (continuous_apply 0)
  have h1 : ∀ p : R × R,
      IsClosed {f : R → Bool | f p.1 = true → f p.2 = true → f (p.1 + p.2) = true} := by
    intro ⟨a, b⟩
    have heq : {f : R → Bool | f a = true → f b = true → f (a + b) = true} =
        {f | f a = false} ∪ {f | f b = false} ∪ {f | f (a + b) = true} := by
      ext f
      simp only [mem_ofPred_eq, mem_union]
      cases ha : f a <;> cases hb : f b <;> cases hab : f (a + b) <;> simp
    rw [heq]
    exact ((isClosed_singleton.preimage (continuous_apply a)).union
      (isClosed_singleton.preimage (continuous_apply b))).union
      (isClosed_singleton.preimage (continuous_apply (a + b)))
  have h2 : ∀ p : R × R,
      IsClosed {f : R → Bool | f p.2 = true → f (p.1 * p.2) = true} := by
    intro ⟨r, a⟩
    have heq : {f : R → Bool | f a = true → f (r * a) = true} =
        {f | f a = false} ∪ {f | f (r * a) = true} := by
      ext f
      simp only [mem_ofPred_eq, mem_union]
      cases ha : f a <;> cases hra : f (r * a) <;> simp
    rw [heq]
    exact (isClosed_singleton.preimage (continuous_apply a)).union
      (isClosed_singleton.preimage (continuous_apply (r * a)))
  exact (h0.inter (isClosed_iInter h1)).inter (isClosed_iInter h2)

private noncomputable def idealFromIndicator :
    Set.range (idealIndicator (R := R)) → WithLower (Ideal R) :=
  fun f ↦ f.2.choose

private lemma idealIndicator_idealFromIndicator (f : Set.range (idealIndicator (R := R))) :
    idealIndicator (idealFromIndicator f) = f.1 :=
  f.2.choose_spec

private lemma idealFromIndicator_idealIndicator (I : WithLower (Ideal R)) :
    idealFromIndicator ⟨idealIndicator I, I, rfl⟩ = I :=
  idealIndicator_injective (idealIndicator_idealFromIndicator ⟨idealIndicator I, I, rfl⟩)

private lemma continuous_idealFromIndicator :
    Continuous (idealFromIndicator (R := R)) := by
  rw [Topology.IsLower.topology_eq (WithLower (Ideal R)), Topology.lower,
    continuous_generateFrom_iff]
  rintro _ ⟨a, rfl⟩
  have hpre : idealFromIndicator (R := R) ⁻¹' (Ici a)ᶜ =
      ⋃ x ∈ (WithLower.ofLower a : Ideal R),
        {f : Set.range (idealIndicator (R := R)) | f.1 x = false} := by
    ext f
    simp only [mem_preimage, mem_compl_iff, mem_Ici, mem_iUnion, mem_ofPred_eq]
    have hmem : ∀ x, x ∈ WithLower.ofLower (idealFromIndicator f) ↔ f.1 x = true := fun x ↦ by
      rw [← idealIndicator_eq_true, idealIndicator_idealFromIndicator]
    constructor
    · intro hnot
      change ¬ (WithLower.ofLower a ≤ WithLower.ofLower (idealFromIndicator f)) at hnot
      rw [IsConcreteLE.le_iff] at hnot
      push Not at hnot
      obtain ⟨x, hxa, hxnot⟩ := hnot
      exact ⟨x, hxa, Bool.eq_false_iff.mpr fun ht ↦ hxnot ((hmem x).mpr ht)⟩
    · rintro ⟨x, hxa, hxf⟩ hle
      have hx : x ∈ WithLower.ofLower (idealFromIndicator f) := hle hxa
      rw [hmem x, hxf] at hx
      cases hx
  rw [hpre]
  exact isOpen_biUnion fun x _ ↦
    ((isOpen_discrete ({false} : Set Bool)).preimage
      ((continuous_apply x).comp continuous_subtype_val) :
      IsOpen ((fun f : Set.range (idealIndicator (R := R)) ↦ f.1 x) ⁻¹' {false}))

/-- Every basic open `basicOpen F` in `WithLower (Ideal R)` is quasi-compact. -/
theorem isCompact_basicOpen (F : Finset R) : IsCompact (basicOpen F) := by
  let K : Set (Set.range (idealIndicator (R := R))) :=
    ⋂ x ∈ F, {f | f.1 x = false}
  have hK_cl : IsClosed K :=
    isClosed_biInter fun x _ ↦
      ((isClosed_singleton (x := false)).preimage
        ((continuous_apply x).comp continuous_subtype_val) :
        IsClosed ((fun f : Set.range (idealIndicator (R := R)) ↦ f.1 x) ⁻¹' {false}))
  have hcomp_range : CompactSpace (Set.range (idealIndicator (R := R))) :=
    isCompact_iff_compactSpace.mp (isClosed_range_idealIndicator (R := R)).isCompact
  have hK_comp : IsCompact K := hK_cl.isCompact
  have himg : idealFromIndicator (R := R) '' K = basicOpen F := by
    ext I
    simp only [mem_image, mem_iInter, mem_ofPred_eq, mem_basicOpen_iff, K]
    constructor
    · rintro ⟨f, hf, rfl⟩ x hxF
      rw [← idealIndicator_eq_false, idealIndicator_idealFromIndicator]
      exact hf x hxF
    · intro hI
      refine ⟨⟨idealIndicator I, I, rfl⟩, fun x hxF ↦ ?_, idealFromIndicator_idealIndicator I⟩
      exact idealIndicator_eq_false.mpr (hI x hxF)
  rw [← himg]
  exact hK_comp.image continuous_idealFromIndicator

/-- The family of `basicOpen F` for finite `F : Finset R` forms a topological basis of
`WithLower (Ideal R)`. -/
theorem isTopologicalBasis_basicOpen :
    IsTopologicalBasis (Set.range (basicOpen : Finset R → Set (WithLower (Ideal R)))) := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨F, rfl⟩
    exact isOpen_basicOpen F
  · intro I U hIU hUo
    have hbasis := IsLower.isTopologicalBasis (α := WithLower (Ideal R))
    obtain ⟨B, ⟨t, htfin, rfl⟩, hIB, hBU⟩ := hbasis.exists_subset_of_mem_open hIU hUo
    simp only [coe_upperClosure, mem_compl_iff, mem_iUnion, mem_Ici, not_exists] at hIB
    have hchoose : ∀ a ∈ t, ∃ x ∈ WithLower.ofLower a, x ∉ WithLower.ofLower I := by
      intro a ha
      have hnot : ¬ (WithLower.ofLower a ≤ WithLower.ofLower I) := hIB a ha
      rw [IsConcreteLE.le_iff] at hnot
      push Not at hnot
      exact hnot
    choose! g hg_mem hg_notMem using hchoose
    have := htfin.to_subtype
    let F : Finset R := htfin.toFinset.image g
    refine ⟨basicOpen F, ⟨F, rfl⟩, ?_, ?_⟩
    · simp only [mem_basicOpen_iff, F]
      rintro _ hxF
      rw [Finset.mem_image] at hxF
      obtain ⟨a, hat, rfl⟩ := hxF
      exact hg_notMem a (htfin.mem_toFinset.mp hat)
    · refine Subset.trans (fun J hJ ↦ ?_) hBU
      simp only [coe_upperClosure, mem_compl_iff, mem_iUnion, mem_Ici, not_exists]
      intro a hat hle
      have hga : g a ∈ F := Finset.mem_image_of_mem g (htfin.mem_toFinset.mpr hat)
      exact (mem_basicOpen_iff.mp hJ (g a) hga) (hle (hg_mem a hat))

/-- The space of all ideals `WithLower (Ideal R)` endowed with the coarse lower topology is a
spectral space. -/
scoped instance instSpectralSpaceWithLowerIdeal : SpectralSpace (WithLower (Ideal R)) where
  isCompact_univ := by simpa using isCompact_basicOpen (∅ : Finset R)
  sober := by
    intro S hSirr hScl
    let a : WithLower (Ideal R) := WithLower.toLower (sInf (WithLower.ofLower '' S))
    have hS_sub : S ⊆ Ici a := by
      intro b hb
      change WithLower.ofLower a ≤ WithLower.ofLower b
      exact sInf_le (mem_image_of_mem _ hb)
    have hcl_eq : closure ({a} : Set (WithLower (Ideal R))) = S := by
      rw [IsLower.closure_singleton]
      refine Subset.antisymm (fun b hb ↦ ?_) hS_sub
      by_contra hbS
      have hb_not : b ∈ Sᶜ := hbS
      have hU_open : IsOpen Sᶜ := hScl.isOpen_compl
      obtain ⟨B, ⟨F, rfl⟩, hFb, hFS⟩ :=
        isTopologicalBasis_basicOpen.exists_subset_of_mem_open hb_not hU_open
      have hsub_union : S ⊆ ⋃ x ∈ F, Ici (WithLower.toLower (span ({x} : Set R))) := by
        intro s hsS
        by_contra hnot
        have hsF : s ∈ basicOpen F := by
          rw [mem_basicOpen_iff]
          intro x hxF hxs
          apply hnot
          exact mem_biUnion hxF ((Ideal.span_singleton_le_iff_mem _).mpr hxs)
        exact hFS hsF hsS
      have hex : ∃ x ∈ F, S ⊆ Ici (WithLower.toLower (span ({x} : Set R))) := by
        by_contra! hnot
        have hopen_cover :
            (S ∩ ⋂ x ∈ F, (Ici (WithLower.toLower (span ({x} : Set R))))ᶜ).Nonempty := by
          classical
          have hind : ∀ K : Finset R,
              (∀ r ∈ K, ¬ S ⊆ Ici (WithLower.toLower (span ({r} : Set R)))) →
              (S ∩ ⋂ r ∈ K, (Ici (WithLower.toLower (span ({r} : Set R))))ᶜ).Nonempty := by
            intro K hKnot
            induction K using Finset.induction with
            | empty => simpa using hSirr.nonempty
            | @insert x G hxG ih =>
              have hS_not_x :
                  (S ∩ (Ici (WithLower.toLower (span ({x} : Set R))))ᶜ).Nonempty := by
                by_contra hempty
                rw [Set.not_nonempty_iff_eq_empty] at hempty
                apply hKnot x (Finset.mem_insert_self x G)
                intro s hs
                by_contra hns
                exact Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hs, hns⟩
              have hF_nonempty :
                  (S ∩ ⋂ y ∈ G, (Ici (WithLower.toLower (span ({y} : Set R))))ᶜ).Nonempty :=
                ih fun y hyG ↦ hKnot y (Finset.mem_insert_of_mem hyG)
              have hUo : IsOpen (Ici (WithLower.toLower (span ({x} : Set R))))ᶜ :=
                (isClosed_Ici_withLower _).isOpen_compl
              have hVo : IsOpen (⋂ y ∈ G, (Ici (WithLower.toLower (span ({y} : Set R))))ᶜ) :=
                G.finite_toSet.isOpen_biInter fun y _ ↦ (isClosed_Ici_withLower _).isOpen_compl
              obtain ⟨z, hzS, hzx, hzG⟩ :=
                hSirr.isPreirreducible _ _ hUo hVo hS_not_x hF_nonempty
              refine ⟨z, hzS, ?_⟩
              simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff]
              exact ⟨hzx, hzG⟩
          exact hind F hnot
        obtain ⟨s, hsS, hsnot⟩ := hopen_cover
        obtain ⟨x, hxF, hxs⟩ := mem_iUnion₂.mp (hsub_union hsS)
        exact (mem_iInter₂.mp hsnot x hxF) hxs
      obtain ⟨x, hxF, hxS⟩ := hex
      have hx_le_a : span ({x} : Set R) ≤ WithLower.ofLower a :=
        le_sInf fun J ⟨s, hsS, hsJ⟩ ↦ hsJ ▸ hxS hsS
      have hxb : x ∈ WithLower.ofLower b := (hx_le_a.trans hb) (mem_span_singleton_self x)
      exact mem_basicOpen_iff.mp hFb x hxF hxb
    exact ⟨a, isGenericPoint_def.mpr hcl_eq⟩
  toQuasiSeparatedSpace := by
    classical
    refine QuasiSeparatedSpace.of_isTopologicalBasis isTopologicalBasis_basicOpen ?_
    intro F G
    rw [← basicOpen_union]
    exact isCompact_basicOpen (F ∪ G)
  toPrespectralSpace :=
    PrespectralSpace.of_isTopologicalBasis isTopologicalBasis_basicOpen <| by
      rintro _ ⟨F, rfl⟩
      exact isCompact_basicOpen F

/-- Explicit theorem form of `instSpectralSpaceWithLowerIdeal`: `WithLower (Ideal R)` is a
spectral space. -/
theorem spectralSpace_withLower_ideal :
    SpectralSpace (WithLower (Ideal R)) :=
  instSpectralSpaceWithLowerIdeal

/-- The subset `prpSet R` of proper ideals is pro-constructible in `WithLower (Ideal R)`
(in fact, a quasi-compact open subset). -/
theorem isProConstructible_prpSet : TauCeti.IsProConstructible (prpSet R) := by
  have heq : prpSet R = basicOpen ({(1 : R)} : Finset R) := by
    ext I
    simp [Ideal.eq_top_iff_one]
  rw [heq]
  exact (isCompact_basicOpen _).isProConstructible (isOpen_basicOpen _)

/-- The subspace `prpSet R` of proper ideals is a spectral space. -/
theorem spectralSpace_prpSet : SpectralSpace (prpSet R) :=
  (isProConstructible_prpSet (R := R)).spectralSpace

/-- The subspace `prpSet R` of proper ideals is quasi-sober. -/
theorem quasiSober_prpSet : QuasiSober (prpSet R) :=
  (spectralSpace_prpSet (R := R)).toQuasiSober

/-- Canonical homeomorphism between `specSet R` (endowed with the subspace coarse lower
topology) and `PrimeSpectrum R` (endowed with the Zariski topology). -/
def specSetHomeomorphPrimeSpectrum : specSet R ≃ₜ PrimeSpectrum R where
  toFun p := ⟨WithLower.ofLower p.1, p.2⟩
  invFun p := ⟨WithLower.toLower p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hC
    obtain ⟨I, rfl⟩ := hC
    have hpre : (fun p : specSet R ↦ (⟨WithLower.ofLower p.1, p.2⟩ : PrimeSpectrum R)) ⁻¹'
        PrimeSpectrum.zeroLocus (I : Set R) =
        ((↑) : specSet R → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower I) := by
      ext p
      simp [PrimeSpectrum.mem_zeroLocus]
      rfl
    rw [hpre]
    exact (isClosed_Ici_withLower I).preimage continuous_subtype_val
  continuous_invFun := by
    rw [IsInducing.subtypeVal.continuous_iff]
    rw [Topology.IsLower.topology_eq (WithLower (Ideal R)), Topology.lower,
      continuous_generateFrom_iff]
    rintro _ ⟨I, rfl⟩
    have hpre : (Subtype.val ∘ fun p : PrimeSpectrum R ↦
          (⟨WithLower.toLower p.1, p.2⟩ : specSet R)) ⁻¹' (Ici I)ᶜ =
        (PrimeSpectrum.zeroLocus ((WithLower.ofLower I : Ideal R) : Set R))ᶜ := by
      ext p
      simp only [Function.comp_apply, mem_preimage, mem_compl_iff, mem_Ici,
        PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      rfl
    rw [hpre]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The subspace `specSet R` of prime ideals is a spectral space. -/
theorem spectralSpace_specSet : SpectralSpace (specSet R) := by
  let e := specSetHomeomorphPrimeSpectrum (R := R)
  have : CompactSpace (specSet R) := e.symm.compactSpace
  have : QuasiSober (specSet R) :=
    e.isClosedEmbedding.quasiSober
  have : T0Space (specSet R) := e.isEmbedding.t0Space
  have hbasis : IsTopologicalBasis
      (Set.range fun U : {U : Set (PrimeSpectrum R) // IsOpen U ∧ IsCompact U} ↦
        (e ⁻¹' U.1 : Set (specSet R))) := by
    have h1 := e.isInducing.isTopologicalBasis
      (PrespectralSpace.isTopologicalBasis (X := PrimeSpectrum R))
    have himg : ((fun U ↦ (e ⁻¹' U : Set (specSet R))) ''
        {U : Set (PrimeSpectrum R) | IsOpen U ∧ IsCompact U}) =
        Set.range fun U : {U : Set (PrimeSpectrum R) // IsOpen U ∧ IsCompact U} ↦
          (e ⁻¹' U.1 : Set (specSet R)) := by
      ext V
      constructor
      · rintro ⟨U, hU, hV⟩
        exact ⟨⟨U, hU⟩, hV⟩
      · rintro ⟨U, hV⟩
        exact ⟨U.1, U.2, hV⟩
    rw [← himg]
    exact h1
  have : QuasiSeparatedSpace (specSet R) :=
    QuasiSeparatedSpace.of_isTopologicalBasis hbasis <| by
      rintro U V
      rw [← Set.preimage_inter]
      exact e.symm.isCompact_preimage.mp
        (QuasiSeparatedSpace.inter_isCompact U.1 V.1 U.2.1 U.2.2 V.2.1 V.2.2)
  have : PrespectralSpace (specSet R) :=
    PrespectralSpace.of_isInducing e e.isInducing
      ⟨e.continuous, fun U _ hUc ↦ e.symm.isCompact_preimage.mp hUc⟩
  exact ⟨⟩

/-- The subspace `specSet R` of prime ideals is quasi-sober. -/
theorem quasiSober_specSet : QuasiSober (specSet R) :=
  (spectralSpace_specSet (R := R)).toQuasiSober

end CoarseLowerBasics

section SoberCriterion

variable {R : Type*} [CommRing R]

/-- For a subspace `X ⊆ WithLower (Ideal R)` and an ideal `a : Ideal R`, `specRadical X a`
is the intersection of all ideals in `X ∩ {a}^↑`. -/
def specRadical (X : Set (WithLower (Ideal R))) (a : Ideal R) : Ideal R :=
  sInf (WithLower.ofLower '' (X ∩ Ici (WithLower.toLower a)))

/-- Definitional expansion of `specRadical`. -/
theorem specRadical_def (X : Set (WithLower (Ideal R))) (a : Ideal R) :
    specRadical X a = sInf (WithLower.ofLower '' (X ∩ Ici (WithLower.toLower a))) :=
  rfl

theorem le_specRadical {X : Set (WithLower (Ideal R))} (a : Ideal R) :
    a ≤ specRadical X a := by
  refine le_sInf ?_
  rintro _ ⟨b, ⟨_, hba⟩, rfl⟩
  exact hba

theorem specRadical_eq_self {X : Set (WithLower (Ideal R))} {a : Ideal R}
    (ha : WithLower.toLower a ∈ X) : specRadical X a = a :=
  le_antisymm (sInf_le ⟨WithLower.toLower a, ⟨ha, (le_rfl : a ≤ a)⟩, rfl⟩) (le_specRadical a)

theorem mem_specRadical_iff {X : Set (WithLower (Ideal R))} {a : Ideal R} {x : R} :
    x ∈ specRadical X a ↔ ∀ b ∈ X, WithLower.toLower a ≤ b → x ∈ WithLower.ofLower b := by
  rw [specRadical_def, mem_sInf]
  constructor
  · intro h b hb hba
    exact h ⟨b, ⟨hb, hba⟩, rfl⟩
  · rintro h _ ⟨b, ⟨hb, hba⟩, rfl⟩
    exact h b hb hba

/-- A subspace `X` of `WithLower (Ideal R)` is sober if and only if for every ideal `a` of `R`
such that `X ∩ {a}^↑` is irreducible, `specRadical X a` belongs to `X`. -/
theorem quasiSober_iff_specRadical_mem {X : Set (WithLower (Ideal R))} :
    QuasiSober X ↔
      ∀ a : Ideal R, IsIrreducible (((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower a)) →
        WithLower.toLower (specRadical X a) ∈ X := by
  constructor
  · intro _ a hirr
    have hcl : IsClosed (((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower a)) :=
      (isClosed_Ici_withLower a).preimage continuous_subtype_val
    obtain ⟨b, hb⟩ := QuasiSober.sober hirr hcl
    have hle : ∀ c : X, c ∈ ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower a) →
        b.1 ≤ c.1 := by
      intro c hc
      have hcb : c ∈ closure ({b} : Set X) := hb.def ▸ hc
      exact withLower_specializes_iff.mp
        ((subtype_specializes_iff b c).mp (specializes_iff_mem_closure.mpr hcb))
    have hba : WithLower.toLower a ≤ b.1 := hb.mem
    have hb_eq : WithLower.ofLower b.1 = specRadical X a := by
      refine le_antisymm (le_sInf ?_) (sInf_le ⟨b.1, ⟨b.2, hba⟩, rfl⟩)
      rintro _ ⟨c, ⟨hcX, hca⟩, rfl⟩
      exact hle ⟨c, hcX⟩ hca
    have hbeq : b.1 = WithLower.toLower (specRadical X a) := by
      apply WithLower.ofLower.injective
      exact hb_eq
    exact hbeq ▸ b.2
  · intro hrad
    refine ⟨fun {C} hCirr hCcl ↦ ?_⟩
    have hCimg_cl :
        ∃ V : Set (WithLower (Ideal R)), IsClosed V ∧
          ((↑) : X → WithLower (Ideal R)) ⁻¹' V = C :=
      isClosed_induced_iff.mp hCcl
    obtain ⟨V, hVcl, rfl⟩ := hCimg_cl
    let A : Set (Ideal R) :=
      {a : Ideal R | ((↑) : X → WithLower (Ideal R)) ⁻¹' V ⊆
        ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower a)}
    let aStar : Ideal R := sSup A
    have hCa : ((↑) : X → WithLower (Ideal R)) ⁻¹' V ⊆
        ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower aStar) := by
      intro x hx
      change aStar ≤ WithLower.ofLower x.1
      exact sSup_le fun a haA ↦ haA hx
    have haC : ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower aStar) ⊆
        ((↑) : X → WithLower (Ideal R)) ⁻¹' V := by
      intro x hx
      by_contra hxV
      have hVcomp : IsOpen Vᶜ := hVcl.isOpen_compl
      obtain ⟨B, ⟨F, rfl⟩, hFx, hFV⟩ :=
        isTopologicalBasis_basicOpen.exists_subset_of_mem_open hxV hVcomp
      have hsub_union : ((↑) : X → WithLower (Ideal R)) ⁻¹' V ⊆
          ⋃ r ∈ F, ((↑) : X → WithLower (Ideal R)) ⁻¹'
            Ici (WithLower.toLower (span ({r} : Set R))) := by
        intro y hy
        by_contra hnot
        apply hFV _ hy
        rw [mem_basicOpen_iff]
        intro r hrF hry
        exact hnot (mem_biUnion hrF ((Ideal.span_singleton_le_iff_mem _).mpr hry))
      have hex : ∃ r ∈ F,
          ((↑) : X → WithLower (Ideal R)) ⁻¹' V ⊆
            ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower (span ({r} : Set R))) := by
        by_contra! hnot
        have hopen_cover :
            ((((↑) : X → WithLower (Ideal R)) ⁻¹' V) ∩
              ⋂ r ∈ F, ((↑) : X → WithLower (Ideal R)) ⁻¹'
                (Ici (WithLower.toLower (span ({r} : Set R))))ᶜ).Nonempty := by
          classical
          have hind : ∀ K : Finset R,
              (∀ r ∈ K, ¬ ((↑) : X → WithLower (Ideal R)) ⁻¹' V ⊆
                ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower (span ({r} : Set R)))) →
              ((((↑) : X → WithLower (Ideal R)) ⁻¹' V) ∩
                ⋂ r ∈ K, ((↑) : X → WithLower (Ideal R)) ⁻¹'
                  (Ici (WithLower.toLower (span ({r} : Set R))))ᶜ).Nonempty := by
            intro K hKnot
            induction K using Finset.induction with
            | empty => simpa using hCirr.nonempty
            | @insert r G hrG ih =>
              have h1 : ((((↑) : X → WithLower (Ideal R)) ⁻¹' V) ∩
                  ((↑) : X → WithLower (Ideal R)) ⁻¹'
                    (Ici (WithLower.toLower (span ({r} : Set R))))ᶜ).Nonempty := by
                by_contra hempty
                rw [Set.not_nonempty_iff_eq_empty] at hempty
                apply hKnot r (Finset.mem_insert_self r G)
                intro y hy
                by_contra hny
                exact Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, hny⟩
              have h2 : ((((↑) : X → WithLower (Ideal R)) ⁻¹' V) ∩
                  ⋂ t ∈ G, ((↑) : X → WithLower (Ideal R)) ⁻¹'
                    (Ici (WithLower.toLower (span ({t} : Set R))))ᶜ).Nonempty :=
                ih fun t htG ↦ hKnot t (Finset.mem_insert_of_mem htG)
              have hUo : IsOpen (((↑) : X → WithLower (Ideal R)) ⁻¹'
                  (Ici (WithLower.toLower (span ({r} : Set R))))ᶜ) :=
                (isClosed_Ici_withLower _).isOpen_compl.preimage continuous_subtype_val
              have hVo : IsOpen (⋂ t ∈ G, ((↑) : X → WithLower (Ideal R)) ⁻¹'
                  (Ici (WithLower.toLower (span ({t} : Set R))))ᶜ) :=
                G.finite_toSet.isOpen_biInter fun t _ ↦
                  (isClosed_Ici_withLower _).isOpen_compl.preimage continuous_subtype_val
              obtain ⟨z, hzC, hzr, hzG⟩ :=
                hCirr.isPreirreducible _ _ hUo hVo h1 h2
              refine ⟨z, hzC, ?_⟩
              simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff]
              exact ⟨hzr, hzG⟩
          exact hind F hnot
        obtain ⟨y, hyV, hynot⟩ := hopen_cover
        obtain ⟨r, hrF, hyr⟩ := mem_iUnion₂.mp (hsub_union hyV)
        exact (mem_iInter₂.mp hynot r hrF) hyr
      obtain ⟨r, hrF, hrA⟩ := hex
      have hr_le : span ({r} : Set R) ≤ aStar := le_sSup hrA
      have hrx : r ∈ WithLower.ofLower x.1 :=
        (hr_le.trans hx) (mem_span_singleton_self r)
      exact mem_basicOpen_iff.mp hFx r hrF hrx
    have hCeq : ((↑) : X → WithLower (Ideal R)) ⁻¹' V =
        ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower aStar) :=
      Subset.antisymm hCa haC
    have hirr_a : IsIrreducible
        (((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower aStar)) :=
      hCeq ▸ hCirr
    have hmem : WithLower.toLower (specRadical X aStar) ∈ X := hrad aStar hirr_a
    let g : X := ⟨WithLower.toLower (specRadical X aStar), hmem⟩
    refine ⟨g, ?_⟩
    have hg_cl : closure ({g} : Set X) =
        ((↑) : X → WithLower (Ideal R)) ⁻¹' Ici (WithLower.toLower (specRadical X aStar)) := by
      rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image,
        image_singleton, IsLower.closure_singleton]
    rw [isGenericPoint_def, hCeq, hg_cl]
    refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · exact le_trans (le_specRadical aStar) hy
    · exact sInf_le (s := WithLower.ofLower '' (X ∩ Ici (WithLower.toLower aStar)))
        ⟨y.1, ⟨y.2, hy⟩, rfl⟩

/-- The space `irsSet R` of strongly irreducible ideals is sober. -/
theorem quasiSober_irsSet : QuasiSober (irsSet R) := by
  rw [quasiSober_iff_specRadical_mem]
  intro a hirr
  let s := specRadical (irsSet R) a
  have hne : s ≠ ⊤ := by
    obtain ⟨b, hb⟩ := hirr.nonempty
    have hsb : s ≤ WithLower.ofLower b.1 := sInf_le ⟨b.1, ⟨b.2, hb⟩, rfl⟩
    intro htop
    exact b.2.1 (top_unique (htop ▸ hsb))
  refine ⟨hne, fun A B hAB ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hA, hB⟩
  rw [IsConcreteLE.not_le_iff_exists] at hA hB
  obtain ⟨x, hxA, hxs⟩ := hA
  obtain ⟨y, hyB, hys⟩ := hB
  have hAx : ∃ b ∈ irsSet R, WithLower.toLower a ≤ b ∧ x ∉ WithLower.ofLower b := by
    by_contra! h
    exact hxs (mem_specRadical_iff.mpr h)
  have hBy : ∃ b ∈ irsSet R, WithLower.toLower a ≤ b ∧ y ∉ WithLower.ofLower b := by
    by_contra! h
    exact hys (mem_specRadical_iff.mpr h)
  obtain ⟨b₁, hb₁, ha₁, hxb₁⟩ := hAx
  obtain ⟨b₂, hb₂, ha₂, hyb₂⟩ := hBy
  let U₁ : Set (irsSet R) :=
    ((↑) : irsSet R → WithLower (Ideal R)) ⁻¹' {I | x ∉ WithLower.ofLower I}
  let U₂ : Set (irsSet R) :=
    ((↑) : irsSet R → WithLower (Ideal R)) ⁻¹' {I | y ∉ WithLower.ofLower I}
  have hU₁ : IsOpen U₁ := (isOpen_notMem_withLower x).preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := (isOpen_notMem_withLower y).preimage continuous_subtype_val
  obtain ⟨c, hc, hcx, hcy⟩ := hirr.isPreirreducible U₁ U₂ hU₁ hU₂
    ⟨⟨b₁, hb₁⟩, ha₁, hxb₁⟩ ⟨⟨b₂, hb₂⟩, ha₂, hyb₂⟩
  have hAc : ¬ A ≤ WithLower.ofLower c.1 := fun hle ↦ hcx (hle hxA)
  have hBc : ¬ B ≤ WithLower.ofLower c.1 := fun hle ↦ hcy (hle hyB)
  have hABc : A ⊓ B ≤ WithLower.ofLower c.1 := hAB.trans (sInf_le ⟨c.1, ⟨c.2, hc⟩, rfl⟩)
  exact (c.2.2 A B hABc).elim hAc hBc

end SoberCriterion

end Papers.arxiv_2209_12960
