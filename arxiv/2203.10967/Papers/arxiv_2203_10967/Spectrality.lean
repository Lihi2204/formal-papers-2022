module

/- Source paper attribution (adapted work):
   Author: Amartya Goswami.
   Title: "Proper spaces are spectral", arXiv:2203.10967v4,
   https://arxiv.org/abs/2203.10967 (Applied General Topology 24(1) (2023), 95-99).
   Copyright © 2022 Amartya Goswami. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5, Disclaimer of Warranties).
   Adaptation: this Lean 4 module is an AI-generated formalization adapted and modified from
   the source paper; no endorsement by the original author is implied. -/
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2203_10967.Defs

import PaperLib.Topology.Order.LowerSpectral
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Ideal.Operations

/-!
# Sobriety, Openness, and Spectrality of Proper Spaces

For a commutative semiring `A`, this module completes the spectrality theory of the proper space
`Ideal.ProperIdealSpace A` of proper ideals endowed with the subspace topology induced from the
coarse lower topology on `Ideal.IdealSpace A`. Specifically, it proves that every nonempty subbasic
closed cone `Ideal.ProperIdealSpace.subbasicClosed I` equals the closure of its generating proper
ideal and is irreducible, establishes the converse that every nonempty irreducible closed subset of
`Ideal.ProperIdealSpace A` is a subbasic closed cone `subbasicClosed P.toIdeal` (identified
canonically with `subbasicClosed (sInfIdeal C)`), deduces sobriety (`QuasiSober` together with
unique generic points via $T_0$ separation), proves that `Ideal.IdealSpace.properSet A` is open in
`Ideal.IdealSpace A`, and assembles quasi-compactness, sobriety, and openness inside the spectral
space `Ideal.IdealSpace A` to establish `SpectralSpace (Ideal.ProperIdealSpace A)`. It concludes
with irreducibility of `Ideal.ProperIdealSpace A` for nontrivial `A` and concrete structural
witnesses on `ℤ`, fields (`ℚ`), and subsingleton semirings (`PUnit`).

## Main declarations

- `Ideal.ProperIdealSpace.closure_singleton`,
  `Ideal.ProperIdealSpace.isGenericPoint_subbasicClosed`,
  `Ideal.ProperIdealSpace.subbasicClosed_eq_closure_singleton`,
  `Ideal.ProperIdealSpace.isIrreducible_subbasicClosed`,
  `Ideal.ProperIdealSpace.isIrreducible_of_mem_closedSubbasis`: singleton closures, generic points,
  and irreducibility of nonempty subbasic closed subsets in `Ideal.ProperIdealSpace A`.
- `Ideal.ProperIdealSpace.exists_eq_subbasicClosed_of_isIrreducible_isClosed`,
  `Ideal.ProperIdealSpace.sInfIdeal`,
  `Ideal.ProperIdealSpace.sInfIdeal_ne_top_of_nonempty`,
  `Ideal.ProperIdealSpace.eq_subbasicClosed_sInfIdeal_of_isIrreducible_isClosed`: representation of
  nonempty irreducible closed subsets of `Ideal.ProperIdealSpace A` as subbasic closed cones.
- `Ideal.ProperIdealSpace.instQuasiSober`, `Ideal.ProperIdealSpace.quasiSober`,
  `Ideal.ProperIdealSpace.existsUnique_isGenericPoint_of_isIrreducible_isClosed`: quasi-sobriety and
  sobriety (existence and uniqueness of generic points) of `Ideal.ProperIdealSpace A`.
- `Ideal.IdealSpace.isOpen_properSet`, `Ideal.ProperIdealSpace.isOpenEmbedding_toIdealSpace`:
  openness of `Ideal.IdealSpace.properSet A` in `Ideal.IdealSpace A` and open embedding of
  `Ideal.ProperIdealSpace A` into `Ideal.IdealSpace A`.
- `Ideal.ProperIdealSpace.instSpectralSpace`, `Ideal.ProperIdealSpace.spectralSpace`: every proper
  space `Ideal.ProperIdealSpace A` over a commutative semiring `A` is a spectral space.
- `Ideal.ProperIdealSpace.botPoint`, `Ideal.ProperIdealSpace.isGenericPoint_botPoint_univ`,
  `Ideal.ProperIdealSpace.instIrreducibleSpace`: generic point `⊥` and irreducibility of
  `Ideal.ProperIdealSpace A` for nontrivial `A`.
- `Ideal.ProperIdealSpace.spanSingletonInt`, `Ideal.ProperIdealSpace.primeSpanInt`,
  `Ideal.ProperIdealSpace.instInfiniteInt`, `Ideal.ProperIdealSpace.infinite_int`,
  `Ideal.ProperIdealSpace.instNontrivialInt`, `Ideal.ProperIdealSpace.nontrivial_int`,
  `Ideal.ProperIdealSpace.not_t1Space_int`,
  `Ideal.ProperIdealSpace.not_exists_upperBound_span_two_three_int`,
  `Ideal.ProperIdealSpace.irreducible_closed_span_six_int`,
  `Ideal.ProperIdealSpace.instUniqueOfField`, `Ideal.ProperIdealSpace.uniqueOfField`,
  `Ideal.ProperIdealSpace.uniqueRat`, `Ideal.ProperIdealSpace.instIsEmptyOfSubsingleton`,
  `Ideal.ProperIdealSpace.isEmpty_of_subsingleton`, `Ideal.ProperIdealSpace.isEmpty_punit`:
  concrete examples on `ℤ`, fields (`ℚ`), and subsingleton semirings (`PUnit`).

All declarations live inside `namespace Papers.arxiv_2203_10967`.

## Source correspondence

- `Proper_spaces.tex`:
  - Section 2(II), Lemma 2.5:
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.closure_singleton`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.isGenericPoint_subbasicClosed`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.subbasicClosed_eq_closure_singleton`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.isIrreducible_subbasicClosed`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.isIrreducible_of_mem_closedSubbasis`
  - Section 2(II), Lemma 2.6:
    `Ideal.ProperIdealSpace.exists_eq_subbasicClosed_of_isIrreducible_isClosed`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.sInfIdeal`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.sInfIdeal_ne_top_of_nonempty`,
    `Ideal.ProperIdealSpace.eq_subbasicClosed_sInfIdeal_of_isIrreducible_isClosed`
  - Section 2(II), Proposition 2.7:
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.instQuasiSober`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.quasiSober`,
    `Ideal.ProperIdealSpace.existsUnique_isGenericPoint_of_isIrreducible_isClosed`
  - Section 2(III), Proposition 2.8:
    `Papers.arxiv_2203_10967.Ideal.IdealSpace.isOpen_properSet`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.isOpenEmbedding_toIdealSpace`
  - Section 2(III), Theorem 2.9 (`Every proper space is spectral`):
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.instSpectralSpace`,
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.spectralSpace`
  - Section 2, failure of lattice structure on $\mathtt{Prp}(A)$:
    `Papers.arxiv_2203_10967.Ideal.ProperIdealSpace.not_exists_upperBound_span_two_three_int`
-/

public section

noncomputable section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2203_10967

namespace Ideal

namespace ProperIdealSpace

/-! ### Singleton Closures and Irreducibility of Subbasic Closed Sets -/

section IrreducibleSubbasis
variable {A : Type*} [CommSemiring A]

/-- In `Ideal.ProperIdealSpace A`, the closure of a singleton `{P}` coincides with the subbasic
closed cone `subbasicClosed P.toIdeal`. -/
@[simp]
theorem closure_singleton (P : ProperIdealSpace A) :
    closure ({P} : Set (ProperIdealSpace A)) = subbasicClosed P.toIdeal := by
  rw [isEmbedding_toIdealSpace.closure_eq_preimage_closure_image, image_singleton,
    IdealSpace.closure_singleton, toIdeal_toIdealSpace, preimage_toIdealSpace_subbasicClosed]

/-- Every point `P : Ideal.ProperIdealSpace A` is a generic point of `subbasicClosed P.toIdeal`. -/
theorem isGenericPoint_subbasicClosed (P : ProperIdealSpace A) :
    IsGenericPoint P (subbasicClosed P.toIdeal) := by
  rw [isGenericPoint_def, closure_singleton]

/-- For every proper ideal `I : Ideal A` (`hI : I ≠ ⊤`), the subbasic closed set
`subbasicClosed I` equals the closure of `{mk I hI}` in `Ideal.ProperIdealSpace A`. -/
theorem subbasicClosed_eq_closure_singleton {I : Ideal A} (hI : I ≠ ⊤) :
    subbasicClosed I = closure ({mk I hI} : Set (ProperIdealSpace A)) := by
  rw [closure_singleton, toIdeal_mk]

/-- Every nonempty subbasic closed subset `subbasicClosed I` of `Ideal.ProperIdealSpace A` is
irreducible. -/
theorem isIrreducible_subbasicClosed {I : Ideal A} (hne : (subbasicClosed I).Nonempty) :
    IsIrreducible (subbasicClosed I) := by
  have hI : I ≠ ⊤ := subbasicClosed_nonempty_iff.mp hne
  simpa only [toIdeal_mk] using (isGenericPoint_subbasicClosed (mk I hI)).isIrreducible

/-- Every nonempty member of `Ideal.ProperIdealSpace.closedSubbasis A` is irreducible. -/
theorem isIrreducible_of_mem_closedSubbasis {S : Set (ProperIdealSpace A)}
    (hS : S ∈ closedSubbasis A) (hne : S.Nonempty) : IsIrreducible S := by
  obtain ⟨I, rfl⟩ := mem_closedSubbasis_iff.mp hS
  exact isIrreducible_subbasicClosed hne

end IrreducibleSubbasis

/-! ### Irreducible Closed Subsets and Sobriety of `Ideal.ProperIdealSpace A` -/

section IrreducibleClosed
variable {A : Type*} [CommSemiring A]

/-- Every nonempty irreducible closed subset `C` of `Ideal.ProperIdealSpace A` is of the form
`subbasicClosed P.toIdeal` for some proper ideal `P : Ideal.ProperIdealSpace A`. -/
theorem exists_eq_subbasicClosed_of_isIrreducible_isClosed {C : Set (ProperIdealSpace A)}
    (hC_irr : IsIrreducible C) (hC_closed : IsClosed C) :
    ∃ P : ProperIdealSpace A, C = subbasicClosed P.toIdeal := by
  have hsInter : C = ⋂₀ {S ∈ closedSubbasis A | C ⊆ S} :=
    hC_irr.eq_sInter_of_closedSubbasis (topology_eq_generateFrom_closedSubbasis A) hC_closed
  let J : Ideal A := sSup {I : Ideal A | C ⊆ subbasicClosed I}
  have hC_eq : C = subbasicClosed J := by
    rw [hsInter, subbasicClosed_sSup]
    ext Q
    simp only [mem_sInter, Set.mem_ofPred_eq, and_imp, mem_closedSubbasis_iff, mem_iInter,
      forall_exists_index]
    exact ⟨fun h I hCI ↦ h (subbasicClosed I) I rfl hCI,
      fun h _ I hIS hCI ↦ hIS ▸ h I (hIS.symm ▸ hCI)⟩
  have hJ : J ≠ ⊤ := subbasicClosed_nonempty_iff.mp (hC_eq ▸ hC_irr.nonempty)
  exact ⟨mk J hJ, by simpa only [toIdeal_mk] using hC_eq⟩

/-- For a subset `C` of `Ideal.ProperIdealSpace A`, the infimum ideal
`sInf (Ideal.ProperIdealSpace.toIdeal '' C)` of all proper ideals belonging to `C`. -/
def sInfIdeal (C : Set (ProperIdealSpace A)) : Ideal A :=
  sInf (toIdeal '' C)

/-- Unfolding equation for `Ideal.ProperIdealSpace.sInfIdeal`. -/
theorem sInfIdeal_def (C : Set (ProperIdealSpace A)) :
    sInfIdeal C = sInf (toIdeal '' C) := by
  rfl

/-- An ideal `I` is contained in `sInfIdeal C` if and only if `I ≤ P.toIdeal` for all `P ∈ C`. -/
@[simp, grind =]
theorem le_sInfIdeal_iff {C : Set (ProperIdealSpace A)} {I : Ideal A} :
    I ≤ sInfIdeal C ↔ ∀ P ∈ C, I ≤ P.toIdeal := by
  rw [sInfIdeal_def, le_sInf_iff, forall_mem_image]

/-- Every point `P ∈ C` has underlying ideal containing `sInfIdeal C`. -/
theorem sInfIdeal_le_of_mem {C : Set (ProperIdealSpace A)} {P : ProperIdealSpace A} (hP : P ∈ C) :
    sInfIdeal C ≤ P.toIdeal := by
  rw [sInfIdeal_def]
  exact sInf_le (mem_image_of_mem toIdeal hP)

/-- The infimum ideal of `subbasicClosed P.toIdeal` recovers `P.toIdeal`. -/
@[simp]
theorem sInfIdeal_subbasicClosed (P : ProperIdealSpace A) :
    sInfIdeal (subbasicClosed P.toIdeal) = P.toIdeal := by
  refine le_antisymm (sInfIdeal_le_of_mem (mem_subbasicClosed_iff.mpr le_rfl)) ?_
  rw [le_sInfIdeal_iff]
  intro Q hQ
  exact mem_subbasicClosed_iff.mp hQ

/-- If `C : Set (Ideal.ProperIdealSpace A)` is nonempty, then `sInfIdeal C` is a proper ideal
(`sInfIdeal C ≠ ⊤`). -/
theorem sInfIdeal_ne_top_of_nonempty {C : Set (ProperIdealSpace A)} (hne : C.Nonempty) :
    sInfIdeal C ≠ ⊤ := by
  obtain ⟨P, hP⟩ := hne
  intro htop
  exact P.toIdeal_ne_top (top_unique (htop ▸ sInfIdeal_le_of_mem hP))

/-- Every nonempty irreducible closed subset `C` of `Ideal.ProperIdealSpace A` coincides with
`subbasicClosed (sInfIdeal C)`. -/
theorem eq_subbasicClosed_sInfIdeal_of_isIrreducible_isClosed {C : Set (ProperIdealSpace A)}
    (hC_irr : IsIrreducible C) (hC_closed : IsClosed C) :
    C = subbasicClosed (sInfIdeal C) := by
  obtain ⟨P, rfl⟩ := exists_eq_subbasicClosed_of_isIrreducible_isClosed hC_irr hC_closed
  rw [sInfIdeal_subbasicClosed]

end IrreducibleClosed

/-- Every proper space `Ideal.ProperIdealSpace A` over a commutative semiring `A` is quasi-sober:
every nonempty irreducible closed subset equals `subbasicClosed P.toIdeal` for some proper ideal
`P`, which is its generic point. -/
instance instQuasiSober (A : Type*) [CommSemiring A] : QuasiSober (ProperIdealSpace A) where
  sober hC_irr hC_closed := by
    obtain ⟨P, rfl⟩ := exists_eq_subbasicClosed_of_isIrreducible_isClosed hC_irr hC_closed
    exact ⟨P, isGenericPoint_subbasicClosed P⟩

/-- Every proper space `Ideal.ProperIdealSpace A` over a commutative semiring `A` is quasi-sober. -/
theorem quasiSober (A : Type*) [CommSemiring A] : QuasiSober (ProperIdealSpace A) :=
  inferInstance

/-- Every proper space `Ideal.ProperIdealSpace A` over a commutative semiring `A` is sober: every
nonempty irreducible closed subset `C` admits a unique generic point `P`. -/
theorem existsUnique_isGenericPoint_of_isIrreducible_isClosed {A : Type*} [CommSemiring A]
    {C : Set (ProperIdealSpace A)} (hC_irr : IsIrreducible C) (hC_closed : IsClosed C) :
    ∃! P : ProperIdealSpace A, IsGenericPoint P C := by
  obtain ⟨P, hP⟩ := (instQuasiSober A).sober hC_irr hC_closed
  exact ⟨P, hP, fun _ hQ ↦ hQ.eq hP⟩

end ProperIdealSpace

/-! ### Openness of `Ideal.IdealSpace.properSet A` and Spectrality of Proper Spaces -/

namespace IdealSpace

/-- The subset `Ideal.IdealSpace.properSet A` of proper ideals is open in `Ideal.IdealSpace A`,
as the complement of the closed subbasic cone `subbasicClosed (⊤ : Ideal A)`. -/
theorem isOpen_properSet (A : Type*) [CommSemiring A] : IsOpen (properSet A) := by
  rw [properSet_eq_compl_subbasicClosed_top]
  exact (isClosed_subbasicClosed ⊤).isOpen_compl

end IdealSpace

namespace ProperIdealSpace

/-- The canonical inclusion `Ideal.ProperIdealSpace.toIdealSpace` into `Ideal.IdealSpace A` is an
open topological embedding. -/
theorem isOpenEmbedding_toIdealSpace (A : Type*) [CommSemiring A] :
    IsOpenEmbedding (@toIdealSpace A _) :=
  ⟨isEmbedding_toIdealSpace (A := A),
    (range_toIdealSpace (A := A)).symm ▸ IdealSpace.isOpen_properSet A⟩

/-- Every proper space `Ideal.ProperIdealSpace A` over a commutative semiring `A` is a spectral
space, obtained by transferring quasi-compactness, quasi-sobriety, and $T_0$ separation to the open
subspace `Ideal.IdealSpace.properSet A` of the spectral space `Ideal.IdealSpace A`. -/
instance instSpectralSpace (A : Type*) [CommSemiring A] : SpectralSpace (ProperIdealSpace A) := by
  have hComp : CompactSpace (IdealSpace.properSet A) :=
    (homeomorphProperSet A).compactSpace
  have hSober : QuasiSober (IdealSpace.properSet A) :=
    (homeomorphProperSet A).symm.isOpenEmbedding.quasiSober
  have hT0 : T0Space (IdealSpace.properSet A) :=
    (homeomorphProperSet A).t0Space
  have hSpec : SpectralSpace (IdealSpace.properSet A) :=
    SpectralSpace.of_isOpen_subtype (IdealSpace.isOpen_properSet A)
  exact (homeomorphProperSet A).isOpenEmbedding.spectralSpace

/-- Every proper space `Ideal.ProperIdealSpace A` over a commutative semiring `A` is spectral. -/
theorem spectralSpace (A : Type*) [CommSemiring A] : SpectralSpace (ProperIdealSpace A) :=
  inferInstance

/-! ### Generic Bottom Point and Irreducibility for Nontrivial Semirings -/

/-- For a nontrivial commutative semiring `A`, the zero ideal `⊥` viewed as a point of
`Ideal.ProperIdealSpace A`. -/
def botPoint (A : Type*) [CommSemiring A] [Nontrivial A] : ProperIdealSpace A :=
  mk ⊥ bot_ne_top

/-- Unfolding equation for `Ideal.ProperIdealSpace.botPoint`. -/
theorem botPoint_def (A : Type*) [CommSemiring A] [Nontrivial A] :
    botPoint A = mk ⊥ bot_ne_top := by
  rfl

section NontrivialAPI
variable {A : Type*} [CommSemiring A] [Nontrivial A]

/-- The underlying ideal of `Ideal.ProperIdealSpace.botPoint A` is `⊥`. -/
@[simp]
theorem toIdeal_botPoint : (botPoint A).toIdeal = ⊥ :=
  toIdeal_mk ⊥ bot_ne_top

/-- `Ideal.ProperIdealSpace.botPoint A` is the least element of `Ideal.ProperIdealSpace A`. -/
@[simp high]
theorem bot_le_point (P : ProperIdealSpace A) : botPoint A ≤ P := by
  rw [le_iff_toIdeal_le, toIdeal_botPoint]
  exact bot_le

/-- For a nontrivial commutative semiring `A`, `botPoint A` is a generic point of `Set.univ` in
`Ideal.ProperIdealSpace A`. -/
theorem isGenericPoint_botPoint_univ :
    IsGenericPoint (botPoint A) (univ : Set (ProperIdealSpace A)) := by
  rw [isGenericPoint_def, closure_singleton, toIdeal_botPoint, subbasicClosed_bot]

end NontrivialAPI

/-- For every nontrivial commutative semiring `A`, the proper space `Ideal.ProperIdealSpace A` is an
irreducible topological space with generic point `botPoint A`. -/
instance instIrreducibleSpace (A : Type*) [CommSemiring A] [Nontrivial A] :
    IrreducibleSpace (ProperIdealSpace A) where
  isPreirreducible_univ := (isGenericPoint_botPoint_univ (A := A)).isIrreducible.isPreirreducible
  toNonempty := ⟨botPoint A⟩

/-! ### Concrete Examples on `ℤ`, Fields, and Subsingleton Semirings -/

private lemma span_singleton_int_ne_top {n : ℤ} (hn : n.natAbs ≠ 1) : Ideal.span {n} ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℤ) ∈ Ideal.span {n} := (Ideal.eq_top_iff_one _).mp htop
  have hdvd : n.natAbs ∣ 1 := by
    simpa using Int.natAbs_dvd_natAbs.mpr (Ideal.mem_span_singleton.mp h1)
  exact hn (Nat.dvd_one.mp hdvd)

/-- Principal proper ideal `(n)` in `Ideal.ProperIdealSpace ℤ` for any integer `n` with
`n.natAbs ≠ 1`. -/
def spanSingletonInt (n : ℤ) (hn : n.natAbs ≠ 1) : ProperIdealSpace ℤ :=
  mk (Ideal.span {n}) (span_singleton_int_ne_top hn)

/-- The underlying ideal of `spanSingletonInt n hn` is `Ideal.span {n}`. -/
@[simp]
theorem toIdeal_spanSingletonInt (n : ℤ) (hn : n.natAbs ≠ 1) :
    (spanSingletonInt n hn).toIdeal = Ideal.span {n} :=
  toIdeal_mk _ _

/-- Explicit identification of `spanSingletonInt n hn` with `mk (Ideal.span {n}) hI`. -/
theorem spanSingletonInt_eq_mk (n : ℤ) (hn : n.natAbs ≠ 1) (hI : Ideal.span {n} ≠ ⊤) :
    spanSingletonInt n hn = mk (Ideal.span {n}) hI :=
  ext ((toIdeal_spanSingletonInt n hn).trans (toIdeal_mk _ hI).symm)

/-- Prime principal proper ideal `(p)` in `Ideal.ProperIdealSpace ℤ` associated to `p : Nat.Primes`.
-/
def primeSpanInt (p : Nat.Primes) : ProperIdealSpace ℤ :=
  spanSingletonInt (p : ℤ) (by simpa using p.prop.ne_one)

/-- Unfolding equation for `Ideal.ProperIdealSpace.primeSpanInt`. -/
theorem primeSpanInt_def (p : Nat.Primes) :
    primeSpanInt p = spanSingletonInt (p : ℤ) (by simpa using p.prop.ne_one) := by
  rfl

/-- The underlying ideal of `primeSpanInt p` is `Ideal.span {(p : ℤ)}`. -/
@[simp]
theorem toIdeal_primeSpanInt (p : Nat.Primes) :
    (primeSpanInt p).toIdeal = Ideal.span {(p : ℤ)} :=
  toIdeal_spanSingletonInt _ _

/-- Distinct rational primes generate distinct points in `Ideal.ProperIdealSpace ℤ`. -/
theorem primeSpanInt_injective : Function.Injective primeSpanInt := by
  intro p q hpq
  have hspan : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
    rw [← toIdeal_primeSpanInt p, ← toIdeal_primeSpanInt q, hpq]
  have hpq_dvd : (q : ℤ) ∣ (p : ℤ) :=
    Ideal.span_singleton_le_span_singleton.mp hspan.le
  have hqp_dvd : (p : ℤ) ∣ (q : ℤ) :=
    Ideal.span_singleton_le_span_singleton.mp hspan.ge
  exact Subtype.ext (Nat.dvd_antisymm (Int.ofNat_dvd.mp hqp_dvd) (Int.ofNat_dvd.mp hpq_dvd))

/-- `Ideal.ProperIdealSpace ℤ` is infinite, witnessed by the prime ideals `(p)` for
`p : Nat.Primes`. -/
instance instInfiniteInt : Infinite (ProperIdealSpace ℤ) :=
  Infinite.of_injective primeSpanInt primeSpanInt_injective

/-- `Ideal.ProperIdealSpace ℤ` is infinite. -/
theorem infinite_int : Infinite (ProperIdealSpace ℤ) :=
  inferInstance

/-- `Ideal.ProperIdealSpace ℤ` has at least two distinct points. -/
instance instNontrivialInt : Nontrivial (ProperIdealSpace ℤ) :=
  inferInstance

/-- `Ideal.ProperIdealSpace ℤ` is nontrivial. -/
theorem nontrivial_int : Nontrivial (ProperIdealSpace ℤ) :=
  inferInstance

/-- `Ideal.ProperIdealSpace ℤ` is not a $T_1$ space, since `closure {botPoint ℤ} = Set.univ`
strictly contains `{botPoint ℤ}`. -/
theorem not_t1Space_int : ¬ T1Space (ProperIdealSpace ℤ) := by
  intro hT1
  have hcl : closure ({botPoint ℤ} : Set (ProperIdealSpace ℤ)) = {botPoint ℤ} :=
    isClosed_singleton.closure_eq
  rw [closure_singleton, toIdeal_botPoint, subbasicClosed_bot] at hcl
  have hmem : spanSingletonInt 2 (by decide) ∈ ({botPoint ℤ} : Set (ProperIdealSpace ℤ)) :=
    hcl ▸ mem_univ _
  have heq : Ideal.span {(2 : ℤ)} = ⊥ := by
    have hpt : spanSingletonInt 2 (by decide) = botPoint ℤ := mem_singleton_iff.mp hmem
    simpa only [toIdeal_spanSingletonInt, toIdeal_botPoint] using congrArg toIdeal hpt
  have hmem_bot : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ Ideal.mem_span_singleton_self (2 : ℤ)
  have h2_zero : (2 : ℤ) = 0 := (Submodule.mem_bot ℤ).mp hmem_bot
  omega

/-- In `Ideal.ProperIdealSpace ℤ`, the proper ideals `(2)` and `(3)` admit no common upper bound,
confirming that `Ideal.ProperIdealSpace ℤ` does not form an upper semilattice or lattice. -/
theorem not_exists_upperBound_span_two_three_int :
    ¬ ∃ U : ProperIdealSpace ℤ,
      spanSingletonInt 2 (by decide) ≤ U ∧ spanSingletonInt 3 (by decide) ≤ U := by
  rintro ⟨U, h2U, h3U⟩
  rw [le_iff_toIdeal_le, toIdeal_spanSingletonInt] at h2U h3U
  have h2 : (2 : ℤ) ∈ U.toIdeal := h2U (Ideal.mem_span_singleton_self (2 : ℤ))
  have h3 : (3 : ℤ) ∈ U.toIdeal := h3U (Ideal.mem_span_singleton_self (3 : ℤ))
  have h1 : (1 : ℤ) ∈ U.toIdeal := by
    have hsub : (3 : ℤ) - 2 ∈ U.toIdeal := U.toIdeal.sub_mem h3 h2
    norm_num at hsub
    exact hsub
  exact U.toIdeal_ne_top ((Ideal.eq_top_iff_one U.toIdeal).mpr h1)

private lemma spanSingletonInt_ne_of_not_dvd {m n : ℤ} {hm : m.natAbs ≠ 1} {hn : n.natAbs ≠ 1}
    (hndvd : ¬ m ∣ n) : spanSingletonInt m hm ≠ spanSingletonInt n hn := by
  intro heq
  have hspan : Ideal.span {m} = Ideal.span {n} := by
    rw [← toIdeal_spanSingletonInt m hm, ← toIdeal_spanSingletonInt n hn, heq]
  exact hndvd (Ideal.span_singleton_le_span_singleton.mp hspan.ge)

/-- Concrete example on `Ideal.ProperIdealSpace ℤ`: the subbasic cone
`C = subbasicClosed (Ideal.span {(6 : ℤ)})` is irreducible and closed, contains the three pairwise
distinct proper ideals `(6)`, `(2)`, and `(3)`, and has `(6)` as its unique generic point. -/
theorem irreducible_closed_span_six_int :
    let C : Set (ProperIdealSpace ℤ) := subbasicClosed (Ideal.span {(6 : ℤ)})
    let p₆ : ProperIdealSpace ℤ := spanSingletonInt 6 (by decide)
    let p₂ : ProperIdealSpace ℤ := spanSingletonInt 2 (by decide)
    let p₃ : ProperIdealSpace ℤ := spanSingletonInt 3 (by decide)
    IsIrreducible C ∧ IsClosed C ∧
      p₆ ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C ∧
      p₆ ≠ p₂ ∧ p₆ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      IsGenericPoint p₆ C := by
  intro C p₆ p₂ p₃
  have hgen : IsGenericPoint p₆ C := by
    simpa only [C, p₆, toIdeal_spanSingletonInt] using isGenericPoint_subbasicClosed p₆
  have hp₆ : p₆ ∈ C := by
    simp [C, p₆]
  have hp₂ : p₂ ∈ C := by
    change p₂ ∈ subbasicClosed (Ideal.span {(6 : ℤ)})
    rw [mem_subbasicClosed_iff, toIdeal_spanSingletonInt, Ideal.span_singleton_le_span_singleton]
    exact ⟨3, by norm_num⟩
  have hp₃ : p₃ ∈ C := by
    change p₃ ∈ subbasicClosed (Ideal.span {(6 : ℤ)})
    rw [mem_subbasicClosed_iff, toIdeal_spanSingletonInt, Ideal.span_singleton_le_span_singleton]
    exact ⟨2, by norm_num⟩
  refine ⟨hgen.isIrreducible, isClosed_subbasicClosed _, hp₆, hp₂, hp₃,
    spanSingletonInt_ne_of_not_dvd (by omega),
    spanSingletonInt_ne_of_not_dvd (by omega),
    spanSingletonInt_ne_of_not_dvd (by omega), hgen⟩

/-- Over any field `K`, every proper ideal in `Ideal.ProperIdealSpace K` equals `botPoint K`. -/
theorem eq_botPoint_of_field {K : Type*} [Field K] (P : ProperIdealSpace K) :
    P = botPoint K := by
  apply ext
  rw [toIdeal_botPoint]
  exact (Ideal.eq_bot_or_top P.toIdeal).resolve_right P.toIdeal_ne_top

/-- Over any field `K`, `Ideal.ProperIdealSpace K` has `botPoint K` as its unique element. -/
instance instUniqueOfField (K : Type*) [Field K] : Unique (ProperIdealSpace K) where
  default := botPoint K
  uniq := eq_botPoint_of_field

/-- Explicit `Unique` witness on `Ideal.ProperIdealSpace K` for a field `K`. -/
@[instance_reducible]
def uniqueOfField (K : Type*) [Field K] : Unique (ProperIdealSpace K) :=
  inferInstance

/-- Over any field `K`, `Ideal.ProperIdealSpace K` is a subsingleton. -/
theorem subsingleton_of_field (K : Type*) [Field K] : Subsingleton (ProperIdealSpace K) :=
  inferInstance

/-- Concrete example: `Ideal.ProperIdealSpace ℚ` has a unique point `(0)`. -/
@[instance_reducible]
def uniqueRat : Unique (ProperIdealSpace ℚ) :=
  inferInstance

/-- Over any subsingleton commutative semiring `A`, `Ideal.ProperIdealSpace A` is empty because
every ideal equals `⊤`. -/
instance instIsEmptyOfSubsingleton (A : Type*) [CommSemiring A] [Subsingleton A] :
    IsEmpty (ProperIdealSpace A) :=
  ⟨fun P ↦ P.toIdeal_ne_top (Subsingleton.elim P.toIdeal ⊤)⟩

/-- Over any subsingleton commutative semiring `A`, `Ideal.ProperIdealSpace A` is empty. -/
theorem isEmpty_of_subsingleton (A : Type*) [CommSemiring A] [Subsingleton A] :
    IsEmpty (ProperIdealSpace A) :=
  inferInstance

/-- Concrete example: `Ideal.ProperIdealSpace PUnit` is empty. -/
theorem isEmpty_punit : IsEmpty (ProperIdealSpace PUnit) :=
  inferInstance

end ProperIdealSpace

end Ideal

end Papers.arxiv_2203_10967

end
