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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2209_12960.IdealSpaces

import PaperLib.RingTheory.KrullDimension.Valuation
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic

/-!
# Quasi-Compactness, Noetherian Ideal Spaces, and Distinguished Examples

This module formalizes the quasi-compactness criteria, the Noetherian characterization of the
coarse lower topology on all ideals, and the compactness and sobriety results and counterexamples
for finitely generated, nilpotent, and regular ideal spaces from
`ideal_spectral_spaces.tex` (`arXiv:2209.12960v2`):

- Characterization of quasi-compact ideal subspaces `X ⊆ WithLower (Ideal R)` via existence of
  maximal elements above every point together with quasi-compactness of the maximal locus
  (`Papers.arxiv_2209_12960.isCompact_iff_maximals`,
  `Papers.arxiv_2209_12960.compactSpace_iff_maximals`).
- Sufficiency of `Papers.arxiv_2209_12960.maxSet R ⊆ X` for quasi-compactness
  (`Papers.arxiv_2209_12960.isCompact_of_maxSet_subset`,
  `Papers.arxiv_2209_12960.compactSpace_of_maxSet_subset`), and quasi-compactness of `Max(R)`,
  `Spec(R)`, `Irs(R)`, `Prm(R)`, `Irr(R)`, `Irc(R)`, `Rad(R)`, and `Prp(R)`.
- Equivalence between `IsNoetherianRing R` and `NoetherianSpace (WithLower (Ideal R))`
  (`Papers.arxiv_2209_12960.isNoetherianRing_iff_noetherianSpace_withLower`), and the resulting
  equivalence between spectrality and sobriety of ideal subspaces over Noetherian rings
  (`Papers.arxiv_2209_12960.spectralSpace_iff_quasiSober`).
- Equivalence between quasi-compactness of `Fgn(R)` and `Max(R) ⊆ Fgn(R)`
  (`Papers.arxiv_2209_12960.isCompact_fgnSet_iff`,
  `Papers.arxiv_2209_12960.compactSpace_fgnSet_iff`).
- Non-quasi-compactness of `Nip(R)` for `R = ∏_{n ≥ 0} ℤ / 2^{n + 2} ℤ`
  (`Papers.arxiv_2209_12960.nipCounterexampleRing`,
  `Papers.arxiv_2209_12960.not_isCompact_nipSet_nipCounterexampleRing`,
  `Papers.arxiv_2209_12960.not_compactSpace_nipSet_nipCounterexampleRing`,
  `Papers.arxiv_2209_12960.exists_not_compactSpace_nipSet`).
- Specialization closure of `Reg(R)` inside `Prp(R)` (`Papers.arxiv_2209_12960.mem_regSet_of_le`),
  quasi-compactness of `Reg(R)` when `R` is Noetherian, local, or has only regular maximal ideals
  (`Papers.arxiv_2209_12960.isCompact_regSet`, `Papers.arxiv_2209_12960.compactSpace_regSet`),
  the non-quasi-compactness counterexample `Papers.arxiv_2209_12960.regNonCompactRing`,
  non-sobriety of `regSet ℤ` (`Papers.arxiv_2209_12960.isIrreducible_regSet_int`,
  `Papers.arxiv_2209_12960.not_quasiSober_regSet_int`,
  `Papers.arxiv_2209_12960.exists_not_quasiSober_regSet`), and regularity of `π((X, m))` in
  `D[X] / (X m)` (`Papers.arxiv_2209_12960.mk_X_add_C_mem_nonZeroDivisors`,
  `Papers.arxiv_2209_12960.example2Ideal_mem_regSet`,
  `Papers.arxiv_2209_12960.example2Ideal_mem_regSet_int`).

## Main declarations

- `Papers.arxiv_2209_12960.isCompact_iff_maximals`,
  `Papers.arxiv_2209_12960.compactSpace_iff_maximals`
- `Papers.arxiv_2209_12960.isCompact_of_maxSet_subset`,
  `Papers.arxiv_2209_12960.compactSpace_of_maxSet_subset`
- `Papers.arxiv_2209_12960.isCompact_maxSet`, `Papers.arxiv_2209_12960.isCompact_specSet`,
  `Papers.arxiv_2209_12960.isCompact_irsSet`, `Papers.arxiv_2209_12960.isCompact_prmSet`,
  `Papers.arxiv_2209_12960.isCompact_irrSet`, `Papers.arxiv_2209_12960.isCompact_ircSet`,
  `Papers.arxiv_2209_12960.isCompact_radSet`, `Papers.arxiv_2209_12960.isCompact_prpSet`
- `Papers.arxiv_2209_12960.isNoetherianRing_iff_noetherianSpace_withLower`
- `Papers.arxiv_2209_12960.spectralSpace_iff_quasiSober`
- `Papers.arxiv_2209_12960.isCompact_fgnSet_iff`,
  `Papers.arxiv_2209_12960.compactSpace_fgnSet_iff`
- `Papers.arxiv_2209_12960.nipCounterexampleRing`,
  `Papers.arxiv_2209_12960.not_isCompact_nipSet_nipCounterexampleRing`,
  `Papers.arxiv_2209_12960.not_compactSpace_nipSet_nipCounterexampleRing`,
  `Papers.arxiv_2209_12960.exists_not_compactSpace_nipSet`
- `Papers.arxiv_2209_12960.mem_regSet_of_le`,
  `Papers.arxiv_2209_12960.isCompact_regSet_of_isNoetherianRing`,
  `Papers.arxiv_2209_12960.isCompact_regSet_of_isLocalRing`,
  `Papers.arxiv_2209_12960.isCompact_regSet_of_maxSet_subset`,
  `Papers.arxiv_2209_12960.isCompact_regSet`, `Papers.arxiv_2209_12960.compactSpace_regSet`
- `Papers.arxiv_2209_12960.regNonCompactSubring`, `Papers.arxiv_2209_12960.regNonCompactRing`,
  `Papers.arxiv_2209_12960.not_isCompact_regSet_regNonCompactRing`,
  `Papers.arxiv_2209_12960.not_compactSpace_regSet_regNonCompactRing`
- `Papers.arxiv_2209_12960.isIrreducible_regSet_int`,
  `Papers.arxiv_2209_12960.specRadical_regSet_bot`,
  `Papers.arxiv_2209_12960.not_quasiSober_regSet_int`,
  `Papers.arxiv_2209_12960.exists_not_quasiSober_regSet`
- `Papers.arxiv_2209_12960.mk_X_add_C_mem_nonZeroDivisors`,
  `Papers.arxiv_2209_12960.example2Ideal_mem_regSet`,
  `Papers.arxiv_2209_12960.example2Ideal_mem_regSet_int`

## Source correspondence

- `ideal_spectral_spaces.tex` (`arXiv:2209.12960v2`, Section 3 and
  Sections 4.2–4.4):
  - Section 3 unlabelled Proposition (maximal-element criterion for quasi-compactness):
    `Papers.arxiv_2209_12960.isCompact_iff_maximals`,
    `Papers.arxiv_2209_12960.compactSpace_iff_maximals`
  - Corollary `\label{comp}` and following unlabelled Corollary:
    `Papers.arxiv_2209_12960.isCompact_of_maxSet_subset`,
    `Papers.arxiv_2209_12960.compactSpace_of_maxSet_subset`,
    `Papers.arxiv_2209_12960.isCompact_maxSet`, `Papers.arxiv_2209_12960.isCompact_specSet`,
    `Papers.arxiv_2209_12960.isCompact_irsSet`, `Papers.arxiv_2209_12960.isCompact_prmSet`,
    `Papers.arxiv_2209_12960.isCompact_irrSet`, `Papers.arxiv_2209_12960.isCompact_ircSet`,
    `Papers.arxiv_2209_12960.isCompact_radSet`, `Papers.arxiv_2209_12960.isCompact_prpSet`
  - Proposition `\label{noetherian}`:
    `Papers.arxiv_2209_12960.isNoetherianRing_iff_noetherianSpace_withLower`
  - Corollary `\label{cor-noet}`: `Papers.arxiv_2209_12960.spectralSpace_iff_quasiSober`
  - Section 4.2 unlabelled Proposition: `Papers.arxiv_2209_12960.isCompact_fgnSet_iff`,
    `Papers.arxiv_2209_12960.compactSpace_fgnSet_iff`
  - Section 4.3 Example: `Papers.arxiv_2209_12960.nipCounterexampleRing`,
    `Papers.arxiv_2209_12960.not_isCompact_nipSet_nipCounterexampleRing`,
    `Papers.arxiv_2209_12960.not_compactSpace_nipSet_nipCounterexampleRing`,
    `Papers.arxiv_2209_12960.exists_not_compactSpace_nipSet`
  - Section 4.4 specialization remark, unlabelled Proposition, and Examples:
    `Papers.arxiv_2209_12960.mem_regSet_of_le`,
    `Papers.arxiv_2209_12960.isCompact_regSet_of_isNoetherianRing`,
    `Papers.arxiv_2209_12960.isCompact_regSet_of_isLocalRing`,
    `Papers.arxiv_2209_12960.isCompact_regSet_of_maxSet_subset`,
    `Papers.arxiv_2209_12960.isCompact_regSet`, `Papers.arxiv_2209_12960.compactSpace_regSet`,
    `Papers.arxiv_2209_12960.regNonCompactRing`,
    `Papers.arxiv_2209_12960.not_isCompact_regSet_regNonCompactRing`,
    `Papers.arxiv_2209_12960.not_compactSpace_regSet_regNonCompactRing`,
    `Papers.arxiv_2209_12960.isIrreducible_regSet_int`,
    `Papers.arxiv_2209_12960.specRadical_regSet_bot`,
    `Papers.arxiv_2209_12960.not_quasiSober_regSet_int`,
    `Papers.arxiv_2209_12960.exists_not_quasiSober_regSet`

## Formalization notes

See `Papers/arxiv_2209_12960/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2209_12960.RegularIdealExamples` for the full refutation of the alternative
regular-ideal non-compactness example `D[X] ⧸ (X m_∞)` in Section 4.4.
-/

@[expose] public section

namespace Papers.arxiv_2209_12960

open Set TopologicalSpace Topology
open scoped Papers.arxiv_2209_12960

section CompactnessCriterion

variable {R : Type*} [CommRing R]

/-- An ideal subspace `X ⊆ WithLower (Ideal R)` is quasi-compact in the coarse lower topology if
and only if every element of `X` is contained in a maximal element of `X` and the subset of maximal
elements of `X` is quasi-compact. -/
theorem isCompact_iff_maximals {X : Set (WithLower (Ideal R))} :
    IsCompact X ↔
      (∀ x ∈ X, ∃ y, Maximal (· ∈ X) y ∧ x ≤ y) ∧
        IsCompact {y ∈ X | Maximal (· ∈ X) y} := by
  constructor
  · intro hX
    have hX_comp : CompactSpace X := isCompact_iff_compactSpace.mp hX
    have hmax : ∀ x ∈ X, ∃ y, Maximal (· ∈ X) y ∧ x ≤ y := by
      intro x hx
      obtain ⟨y, hxy, hy⟩ := zorn_le_nonempty₀ X (fun c hcX hchain w hw ↦ by
        let C : Set X := ((↑) : X → WithLower (Ideal R)) ⁻¹' c
        have hCne : C.Nonempty := ⟨⟨w, hcX hw⟩, hw⟩
        have hCchain : IsChain (· ⤳ ·) C := by
          intro p hp q hq hpq
          have hpq' : (p : WithLower (Ideal R)) ≠ q := Subtype.coe_ne_coe.mpr hpq
          rcases hchain hp hq hpq' with hle | hle
          · exact Or.inl ((subtype_specializes_iff p q).mpr (withLower_specializes_iff.mpr hle))
          · exact Or.inr ((subtype_specializes_iff q p).mpr (withLower_specializes_iff.mpr hle))
        obtain ⟨z, hz⟩ := exists_specializes_upperBound_of_isChain_of_nonempty hCne hCchain
        refine ⟨z.1, z.2, fun u hu ↦ ?_⟩
        exact withLower_specializes_iff.mp
          ((subtype_specializes_iff ⟨u, hcX hu⟩ z).mp (hz ⟨u, hcX hu⟩ hu))) x hx
      exact ⟨y, hy, hxy⟩
    refine ⟨hmax, isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
    have hXcov : X ⊆ ⋃ i, U i := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hmax x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hy.prop, hy⟩)
      exact mem_iUnion.mpr ⟨i, (withLower_specializes_iff.mpr hxy).mem_open (hUo i) hi⟩
    obtain ⟨t, ht⟩ := hX.elim_finite_subcover U hUo hXcov
    exact ⟨t, Subset.trans (fun _ hy ↦ hy.1) ht⟩
  · rintro ⟨hmax, hM⟩
    refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hXcov ↦ ?_
    have hMcov : {y ∈ X | Maximal (· ∈ X) y} ⊆ ⋃ i, U i :=
      Subset.trans (fun _ hy ↦ hy.1) hXcov
    obtain ⟨t, ht⟩ := hM.elim_finite_subcover U hUo hMcov
    refine ⟨t, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hmax x hx
    obtain ⟨i, hit, hiy⟩ := mem_iUnion₂.mp (ht ⟨hy.prop, hy⟩)
    exact mem_iUnion₂.mpr ⟨i, hit, (withLower_specializes_iff.mpr hxy).mem_open (hUo i) hiy⟩

/-- Subtype `CompactSpace` version of `Ideal.isCompact_iff_maximals`: an ideal space `X` is
quasi-compact if and only if every element of `X` lies below a maximal element of `X` and the
subtype `{y ∈ X | Maximal (· ∈ X) y}` is quasi-compact. -/
theorem compactSpace_iff_maximals {X : Set (WithLower (Ideal R))} :
    CompactSpace X ↔
      (∀ x ∈ X, ∃ y, Maximal (· ∈ X) y ∧ x ≤ y) ∧
        CompactSpace {y ∈ X | Maximal (· ∈ X) y} := by
  rw [← isCompact_iff_compactSpace, ← isCompact_iff_compactSpace]
  exact isCompact_iff_maximals

private lemma maximals_specSet_eq_maxSet :
    {y ∈ specSet R | Maximal (· ∈ specSet R) y} = maxSet R := by
  ext y
  constructor
  · rintro ⟨hyspec, hymax⟩
    have hne : WithLower.ofLower y ≠ ⊤ := (mem_specSet_iff.mp hyspec).ne_top
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal (WithLower.ofLower y) hne
    have hm_spec : WithLower.toLower m ∈ specSet R :=
      maxSet_subset_specSet (mem_maxSet_iff.mpr hm_max)
    have hge : WithLower.toLower m ≤ y := hymax.2 hm_spec (WithLower.ofLower_le_ofLower.mp hle)
    have heq : WithLower.ofLower y = m := le_antisymm hle (WithLower.ofLower_le_ofLower.mpr hge)
    exact mem_maxSet_iff.mpr (heq ▸ hm_max)
  · intro hymax
    have hy_spec : y ∈ specSet R := maxSet_subset_specSet hymax
    refine ⟨hy_spec, hy_spec, fun z hz_spec hyz ↦ ?_⟩
    have hz_ne : WithLower.ofLower z ≠ ⊤ := (mem_specSet_iff.mp hz_spec).ne_top
    have heq : WithLower.ofLower y = WithLower.ofLower z :=
      (mem_maxSet_iff.mp hymax).eq_of_le hz_ne hyz
    exact heq.symm.le

end CompactnessCriterion

section SpecAndMaxCompact

variable (R : Type*) [CommRing R]

/-- The space `Ideal.specSet R` of prime ideals is quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_specSet : IsCompact (specSet R) :=
  isCompact_iff_compactSpace.mpr (spectralSpace_specSet (R := R)).toCompactSpace

/-- The space `Ideal.maxSet R` of maximal ideals is quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_maxSet : IsCompact (maxSet R) := by
  rw [← maximals_specSet_eq_maxSet (R := R)]
  exact (isCompact_iff_maximals.mp (isCompact_specSet R)).2

end SpecAndMaxCompact

section MaxSetSubset

variable {R : Type*} [CommRing R]

/-- Any ideal subspace `X ⊆ WithLower (Ideal R)` containing `Ideal.maxSet R` is quasi-compact. -/
theorem isCompact_of_maxSet_subset {X : Set (WithLower (Ideal R))} (h : maxSet R ⊆ X) :
    IsCompact X := by
  rw [isCompact_iff_maximals]
  by_cases htop : WithLower.toLower (⊤ : Ideal R) ∈ X
  · have htop_max : Maximal (· ∈ X) (WithLower.toLower (⊤ : Ideal R)) :=
      ⟨htop, fun _ _ _ ↦ WithLower.ofLower_le_ofLower.mp le_top⟩
    have heq : {y ∈ X | Maximal (· ∈ X) y} = {WithLower.toLower (⊤ : Ideal R)} := by
      ext y
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨_, hymax⟩
        exact WithLower.ofLower.injective (le_antisymm le_top
          (WithLower.ofLower_le_ofLower.mpr
            (hymax.2 htop (WithLower.ofLower_le_ofLower.mp le_top))))
      · rintro rfl
        exact ⟨htop, htop_max⟩
    refine ⟨fun x _ ↦ ⟨WithLower.toLower ⊤, htop_max, WithLower.ofLower_le_ofLower.mp le_top⟩, ?_⟩
    rw [heq]
    exact isCompact_singleton
  · have hne_top : ∀ z ∈ X, WithLower.ofLower z ≠ ⊤ := by
      intro z hz htop_eq
      apply htop
      have hzeq : z = WithLower.toLower ⊤ := WithLower.ofLower.injective htop_eq
      exact hzeq ▸ hz
    have hmax_mem : ∀ m : Ideal R, m.IsMaximal → Maximal (· ∈ X) (WithLower.toLower m) := by
      intro m hm
      have hmX : WithLower.toLower m ∈ X := h (mem_maxSet_iff.mpr hm)
      refine ⟨hmX, fun z hz hmz ↦ ?_⟩
      exact WithLower.ofLower_le_ofLower.mp
        (hm.eq_of_le (hne_top z hz) (WithLower.ofLower_le_ofLower.mpr hmz)).symm.le
    have heq : {y ∈ X | Maximal (· ∈ X) y} = maxSet R := by
      ext y
      constructor
      · rintro ⟨hyX, hymax⟩
        obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal (WithLower.ofLower y) (hne_top y hyX)
        have hmX : WithLower.toLower m ∈ X := h (mem_maxSet_iff.mpr hm_max)
        have hge : WithLower.toLower m ≤ y := hymax.2 hmX (WithLower.ofLower_le_ofLower.mp hle)
        have hy_eq : WithLower.ofLower y = m :=
          le_antisymm hle (WithLower.ofLower_le_ofLower.mpr hge)
        exact mem_maxSet_iff.mpr (hy_eq ▸ hm_max)
      · intro hymax
        exact ⟨h hymax, hmax_mem (WithLower.ofLower y) (mem_maxSet_iff.mp hymax)⟩
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal (WithLower.ofLower x) (hne_top x hx)
      exact ⟨WithLower.toLower m, hmax_mem m hm_max, WithLower.ofLower_le_ofLower.mp hle⟩
    · rw [heq]
      exact isCompact_maxSet R

/-- Subtype `CompactSpace` version of `Ideal.isCompact_of_maxSet_subset`: any ideal space `X`
containing `Ideal.maxSet R` is quasi-compact. -/
theorem compactSpace_of_maxSet_subset {X : Set (WithLower (Ideal R))} (h : maxSet R ⊆ X) :
    CompactSpace X :=
  isCompact_iff_compactSpace.mp (isCompact_of_maxSet_subset h)

end MaxSetSubset

section DistinguishedCompactSpaces

section ExplicitRing

variable (R : Type*) [CommRing R]

/-- The space `Ideal.irsSet R` of proper strongly irreducible ideals is quasi-compact in
`WithLower (Ideal R)`. -/
theorem isCompact_irsSet : IsCompact (irsSet R) :=
  isCompact_of_maxSet_subset maxSet_subset_irsSet

/-- The space `Ideal.prmSet R` of primary ideals is quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_prmSet : IsCompact (prmSet R) :=
  isCompact_of_maxSet_subset maxSet_subset_prmSet

/-- The space `Ideal.irrSet R` of proper meet-irreducible ideals is quasi-compact in
`WithLower (Ideal R)`. -/
theorem isCompact_irrSet : IsCompact (irrSet R) :=
  isCompact_of_maxSet_subset maxSet_subset_irrSet

/-- The space `Ideal.ircSet R` of completely irreducible ideals is quasi-compact in
`WithLower (Ideal R)`. -/
theorem isCompact_ircSet : IsCompact (ircSet R) :=
  isCompact_of_maxSet_subset maxSet_subset_ircSet

/-- The space `Ideal.radSet R` of radical ideals is quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_radSet : IsCompact (radSet R) :=
  isCompact_of_maxSet_subset maxSet_subset_radSet

/-- The space `Ideal.prpSet R` of proper ideals is quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_prpSet : IsCompact (prpSet R) :=
  isCompact_of_maxSet_subset maxSet_subset_prpSet

end ExplicitRing

section Instances

variable {R : Type*} [CommRing R]

/-- The subspace `Ideal.maxSet R` of maximal ideals is quasi-compact. -/
instance instCompactSpaceMaxSet : CompactSpace (maxSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_maxSet R)

/-- The subspace `Ideal.specSet R` of prime ideals is quasi-compact. -/
instance instCompactSpaceSpecSet : CompactSpace (specSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_specSet R)

/-- The subspace `Ideal.irsSet R` of proper strongly irreducible ideals is quasi-compact. -/
instance instCompactSpaceIrsSet : CompactSpace (irsSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_irsSet R)

/-- The subspace `Ideal.prmSet R` of primary ideals is quasi-compact. -/
instance instCompactSpacePrmSet : CompactSpace (prmSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_prmSet R)

/-- The subspace `Ideal.irrSet R` of proper meet-irreducible ideals is quasi-compact. -/
instance instCompactSpaceIrrSet : CompactSpace (irrSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_irrSet R)

/-- The subspace `Ideal.ircSet R` of completely irreducible ideals is quasi-compact. -/
instance instCompactSpaceIrcSet : CompactSpace (ircSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_ircSet R)

/-- The subspace `Ideal.radSet R` of radical ideals is quasi-compact. -/
instance instCompactSpaceRadSet : CompactSpace (radSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_radSet R)

/-- The subspace `Ideal.prpSet R` of proper ideals is quasi-compact. -/
instance instCompactSpacePrpSet : CompactSpace (prpSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_prpSet R)

end Instances

end DistinguishedCompactSpaces

section NoetherianSpace

private lemma span_finset_mem_fgnSet_and_le {R : Type*} [CommRing R] {a : Ideal R}
    (ha_top : a ≠ ⊤) (F : Finset a) :
    WithLower.toLower (Ideal.span (Subtype.val '' (F : Set a))) ∈ fgnSet R ∧
      Ideal.span (Subtype.val '' (F : Set a)) ≤ a ∧
      ∀ r ∈ F, WithLower.toLower (Ideal.span (Subtype.val '' (F : Set a))) ∈
        Ici (WithLower.toLower (Ideal.span ({r.1} : Set R))) := by
  have hle : Ideal.span (Subtype.val '' (F : Set a)) ≤ a := by
    rw [Ideal.span_le]
    rintro _ ⟨r, _, rfl⟩
    exact r.2
  have hne_top : Ideal.span (Subtype.val '' (F : Set a)) ≠ ⊤ :=
    ne_top_of_le_ne_top ha_top hle
  have hfg : (Ideal.span (Subtype.val '' (F : Set a))).FG :=
    Submodule.fg_def.mpr ⟨Subtype.val '' (F : Set a), F.finite_toSet.image Subtype.val, rfl⟩
  refine ⟨mem_fgnSet_iff.mpr ⟨hne_top, hfg⟩, hle, fun r hr ↦ ?_⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨r, hr, rfl⟩)

/-- A commutative ring `R` is Noetherian if and only if the space `WithLower (Ideal R)` of all
ideals endowed with the coarse lower topology is a Noetherian topological space. -/
theorem isNoetherianRing_iff_noetherianSpace_withLower (R : Type*) [CommRing R] :
    IsNoetherianRing R ↔ NoetherianSpace (WithLower (Ideal R)) := by
  constructor
  · intro hR
    rw [noetherianSpace_iff_isCompact]
    intro X
    rw [isCompact_iff_compactSpace]
    let S : Set (Set X) :=
      (fun U : Set (WithLower (Ideal R)) ↦ ((↑) : X → WithLower (Ideal R)) ⁻¹' U) ''
        {s | ∃ a : WithLower (Ideal R), (Ici a)ᶜ = s}
    have hTS : (inferInstance : TopologicalSpace X) = TopologicalSpace.generateFrom S := by
      change TopologicalSpace.induced ((↑) : X → WithLower (Ideal R)) _ = _
      rw [Topology.IsLower.topology_eq (WithLower (Ideal R)), Topology.lower,
        induced_generateFrom_eq]
    refine compactSpace_generateFrom hTS fun P hPS hPuniv ↦ ?_
    have hex : ∀ u : P, ∃ a : Ideal R,
        (u : Set X) = ((↑) : X → WithLower (Ideal R)) ⁻¹' (Ici (WithLower.toLower a))ᶜ := by
      intro u
      obtain ⟨_, ⟨a, rfl⟩, hu⟩ := hPS u.2
      exact ⟨WithLower.ofLower a, hu.symm⟩
    choose a ha using hex
    let b : Ideal R := ⨆ u : P, a u
    have hb_comp : IsCompactElement b :=
      (Submodule.fg_iff_compact b).mp (Ideal.fg_of_isNoetherianRing b)
    obtain ⟨H, hH⟩ := hb_comp.exists_finset_of_le_iSup a le_rfl
    refine ⟨Subtype.val '' (H : Set P), ?_, H.finite_toSet.image Subtype.val, ?_⟩
    · rintro _ ⟨u, _, rfl⟩
      exact u.2
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      have hxP : x ∈ ⋃₀ P := hPuniv ▸ mem_univ x
      obtain ⟨u₀, hu₀P, hxu₀⟩ := mem_sUnion.mp hxP
      have hnot_u₀ : ¬ a ⟨u₀, hu₀P⟩ ≤ WithLower.ofLower x.1 := by
        change x ∈ ((⟨u₀, hu₀P⟩ : P) : Set X) at hxu₀
        rw [ha ⟨u₀, hu₀P⟩] at hxu₀
        exact hxu₀
      have hnot_b : ¬ b ≤ WithLower.ofLower x.1 :=
        fun hbx ↦ hnot_u₀ (le_trans (le_iSup a ⟨u₀, hu₀P⟩) hbx)
      have hnot_H : ¬ (⨆ u ∈ H, a u) ≤ WithLower.ofLower x.1 :=
        fun hHx ↦ hnot_b (le_trans hH hHx)
      rw [iSup₂_le_iff] at hnot_H
      push Not at hnot_H
      obtain ⟨u, huH, hnot_u⟩ := hnot_H
      refine mem_sUnion.mpr ⟨(u : Set X), ⟨u, huH, rfl⟩, ?_⟩
      rw [ha u]
      exact hnot_u
  · intro hN
    rw [isNoetherianRing_iff_ideal_fg]
    intro a
    by_contra hna
    have ha_top : a ≠ ⊤ := by
      intro htop
      subst htop
      exact hna (Submodule.fg_def.mpr
        ⟨{(1 : R)}, Set.finite_singleton 1, Ideal.span_singleton_one⟩)
    let X : Set (WithLower (Ideal R)) := {b ∈ fgnSet R | WithLower.ofLower b ≤ a}
    have hX : IsCompact X := NoetherianSpace.isCompact X
    let C : a → Set (WithLower (Ideal R)) :=
      fun r ↦ Ici (WithLower.toLower (Ideal.span ({r.1} : Set R)))
    have hCcl : ∀ r : a, IsClosed (C r) := fun r ↦ isClosed_Ici_withLower _
    have hfip : ∀ F : Finset a, (X ∩ ⋂ r ∈ F, C r).Nonempty := by
      intro F
      obtain ⟨hfgn, hle, hmemC⟩ := span_finset_mem_fgnSet_and_le ha_top F
      exact ⟨WithLower.toLower (Ideal.span (Subtype.val '' (F : Set a))),
        ⟨hfgn, hle⟩, mem_iInter₂.mpr hmemC⟩
    obtain ⟨b, ⟨hbfgn, hble⟩, hbC⟩ := hX.inter_iInter_nonempty C hCcl hfip
    have haleb : a ≤ WithLower.ofLower b := by
      intro x hxa
      have hspan : Ideal.span ({x} : Set R) ≤ WithLower.ofLower b :=
        mem_iInter.mp hbC ⟨x, hxa⟩
      exact hspan (Ideal.mem_span_singleton_self x)
    have hbeq : WithLower.ofLower b = a := le_antisymm hble haleb
    exact hna (hbeq ▸ (mem_fgnSet_iff.mp hbfgn).2)

/-- Over a Noetherian commutative ring `R`, an ideal subspace `X ⊆ WithLower (Ideal R)` is a
spectral space if and only if it is quasi-sober. -/
theorem spectralSpace_iff_quasiSober {R : Type*} [CommRing R] [IsNoetherianRing R]
    (X : Set (WithLower (Ideal R))) :
    SpectralSpace X ↔ QuasiSober X := by
  constructor
  · exact fun h ↦ h.toQuasiSober
  · intro hQS
    have : NoetherianSpace (WithLower (Ideal R)) :=
      (isNoetherianRing_iff_noetherianSpace_withLower R).mp inferInstance
    have : QuasiSober X := hQS
    exact ⟨⟩

end NoetherianSpace

section FinitelyGeneratedIdeals

variable {R : Type*} [CommRing R]

/-- For a commutative ring `R`, the space `Ideal.fgnSet R` of proper finitely generated ideals is
quasi-compact in `WithLower (Ideal R)` if and only if every maximal ideal of `R` is finitely
generated. -/
theorem isCompact_fgnSet_iff : IsCompact (fgnSet R) ↔ maxSet R ⊆ fgnSet R := by
  refine ⟨fun hcomp m hm ↦ ?_, isCompact_of_maxSet_subset⟩
  by_contra hnot
  let M : Ideal R := WithLower.ofLower m
  have hm_max : M.IsMaximal := mem_maxSet_iff.mp hm
  have hm_ne_top : M ≠ ⊤ := hm_max.ne_top
  have hm_not_fg : ¬ M.FG := fun hfg ↦
    hnot (mem_fgnSet_iff.mpr ⟨hm_ne_top, hfg⟩)
  let C : M → Set (WithLower (Ideal R)) :=
    fun r ↦ Ici (WithLower.toLower (Ideal.span ({r.1} : Set R)))
  have hCcl : ∀ r : M, IsClosed (C r) := fun _ ↦ isClosed_Ici_withLower _
  have hfip : ∀ F : Finset M, (fgnSet R ∩ ⋂ r ∈ F, C r).Nonempty := by
    intro F
    obtain ⟨hfgn, _, hmemC⟩ := span_finset_mem_fgnSet_and_le hm_ne_top F
    exact ⟨WithLower.toLower (Ideal.span (Subtype.val '' (F : Set M))),
      hfgn, mem_iInter₂.mpr hmemC⟩
  obtain ⟨b, hbfgn, hbC⟩ := hcomp.inter_iInter_nonempty C hCcl hfip
  obtain ⟨hb_ne_top, hb_fg⟩ := mem_fgnSet_iff.mp hbfgn
  have hm_le_b : M ≤ WithLower.ofLower b := by
    intro x hxm
    have hspan : Ideal.span ({x} : Set R) ≤ WithLower.ofLower b :=
      mem_iInter.mp hbC ⟨x, hxm⟩
    exact hspan (Ideal.mem_span_singleton_self x)
  have heq : M = WithLower.ofLower b := hm_max.eq_of_le hb_ne_top hm_le_b
  exact hm_not_fg (heq ▸ hb_fg)

/-- Subtype `CompactSpace` version of `Ideal.isCompact_fgnSet_iff`: the subspace `Ideal.fgnSet R`
is quasi-compact if and only if `Ideal.maxSet R ⊆ Ideal.fgnSet R`. -/
theorem compactSpace_fgnSet_iff : CompactSpace (fgnSet R) ↔ maxSet R ⊆ fgnSet R :=
  isCompact_iff_compactSpace.symm.trans isCompact_fgnSet_iff

end FinitelyGeneratedIdeals

section NilpotentIdeals

/-- The product ring `∏_{n : ℕ} ℤ / 2^{n + 2} ℤ`, whose space of nilpotent ideals fails to be
quasi-compact in the coarse lower topology. -/
abbrev nipCounterexampleRing : Type :=
  ∀ n : ℕ, ZMod (2 ^ (n + 2))

/-- Definitional expansion of `Ideal.nipCounterexampleRing`. -/
theorem nipCounterexampleRing_def :
    nipCounterexampleRing = (∀ n : ℕ, ZMod (2 ^ (n + 2))) :=
  rfl

private def nipGen (k : ℕ) : nipCounterexampleRing :=
  fun j ↦ if j < k + 1 then (2 : ZMod (2 ^ (j + 2))) else 0

private lemma nipGen_pow_succ_succ_eq_zero (k : ℕ) :
    nipGen k ^ (k + 2) = 0 := by
  ext j
  rw [Pi.pow_apply, Pi.zero_apply]
  unfold nipGen
  split_ifs with hj
  · have hcast : ((2 : ZMod (2 ^ (j + 2))) ^ (k + 2)) =
        (((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (j + 2)))) := by
      push_cast
      rfl
    rw [hcast, ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow 2 (by omega)
  · exact zero_pow (by omega)

private lemma nipGen_pow_succ_ne_zero (k : ℕ) :
    nipGen k ^ (k + 1) ≠ 0 := by
  intro hzero
  have hk : (nipGen k ^ (k + 1)) k = 0 := congr_fun hzero k
  rw [Pi.pow_apply] at hk
  unfold nipGen at hk
  simp only [Nat.lt_succ_self, ↓reduceIte] at hk
  have hcast : ((2 : ZMod (2 ^ (k + 2))) ^ (k + 1)) =
      (((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))) := by
    push_cast
    rfl
  rw [hcast, ZMod.natCast_eq_zero_iff] at hk
  have hle : 2 ^ (k + 2) ≤ 2 ^ (k + 1) := Nat.le_of_dvd (by positivity) hk
  have hlt : 2 ^ (k + 1) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  omega

private def nipChainIdeal (k : ℕ) : WithLower (Ideal nipCounterexampleRing) :=
  WithLower.toLower (Ideal.span ({nipGen k} : Set nipCounterexampleRing))

private lemma nipChainIdeal_mem_nipSet (k : ℕ) :
    nipChainIdeal k ∈ nipSet nipCounterexampleRing := by
  rw [mem_nipSet_iff]
  refine ⟨k + 2, ?_⟩
  change Ideal.span ({nipGen k} : Set nipCounterexampleRing) ^ (k + 2) = 0
  rw [Ideal.span_singleton_pow, nipGen_pow_succ_succ_eq_zero, Submodule.zero_eq_bot,
    Ideal.span_singleton_eq_bot]

private lemma nipChainIdeal_monotone : Monotone nipChainIdeal := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  change Ideal.span ({nipGen k} : Set nipCounterexampleRing) ≤
    Ideal.span ({nipGen (k + 1)} : Set nipCounterexampleRing)
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  refine ⟨fun j ↦ if j < k + 1 then 1 else 0, ?_⟩
  ext j
  rw [Pi.mul_apply]
  unfold nipGen
  split_ifs with h1 h2
  · exact (mul_one _).symm
  · omega
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm

/-- The subspace `Ideal.nipSet Ideal.nipCounterexampleRing` of nilpotent ideals of
`∏_{n : ℕ} ℤ / 2^{n + 2} ℤ` is not quasi-compact. -/
theorem not_compactSpace_nipSet_nipCounterexampleRing :
    ¬ CompactSpace (nipSet nipCounterexampleRing) := by
  intro hcomp
  let aSub : ℕ → nipSet nipCounterexampleRing :=
    fun k ↦ ⟨nipChainIdeal k, nipChainIdeal_mem_nipSet k⟩
  have hchain : IsChain (· ⤳ ·) (Set.range aSub) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inl ((subtype_specializes_iff (aSub m) (aSub n)).mpr
        (withLower_specializes_iff.mpr (nipChainIdeal_monotone hmn)))
    · exact Or.inr ((subtype_specializes_iff (aSub n) (aSub m)).mpr
        (withLower_specializes_iff.mpr (nipChainIdeal_monotone hnm)))
  obtain ⟨z, hz⟩ :=
    exists_specializes_upperBound_of_isChain_of_nonempty (Set.range_nonempty aSub) hchain
  obtain ⟨m, hm⟩ := mem_nipSet_iff.mp z.2
  have hle : Ideal.span ({nipGen m} : Set nipCounterexampleRing) ≤ WithLower.ofLower z.1 :=
    withLower_specializes_iff.mp ((subtype_specializes_iff (aSub m) z).mp (hz (aSub m) ⟨m, rfl⟩))
  have hmem : nipGen m ∈ WithLower.ofLower z.1 := hle (Ideal.mem_span_singleton_self _)
  have hpow_mem : nipGen m ^ (m + 1) ∈ (WithLower.ofLower z.1) ^ (m + 1) :=
    Ideal.pow_mem_pow hmem (m + 1)
  have hpow_bot : (WithLower.ofLower z.1) ^ (m + 1) = ⊥ := by
    rw [pow_succ, hm, zero_mul, Submodule.zero_eq_bot]
  rw [hpow_bot, Submodule.mem_bot] at hpow_mem
  exact nipGen_pow_succ_ne_zero m hpow_mem

/-- The set `Ideal.nipSet Ideal.nipCounterexampleRing` of nilpotent ideals is not quasi-compact in
`WithLower (Ideal Ideal.nipCounterexampleRing)`. -/
theorem not_isCompact_nipSet_nipCounterexampleRing :
    ¬ IsCompact (nipSet nipCounterexampleRing) := by
  rw [isCompact_iff_compactSpace]
  exact not_compactSpace_nipSet_nipCounterexampleRing

/-- There exists a commutative ring whose space of nilpotent ideals is not quasi-compact in the
coarse lower topology. -/
theorem exists_not_compactSpace_nipSet :
    ∃ (R : Type) (_ : CommRing R), ¬ CompactSpace (nipSet R) :=
  ⟨nipCounterexampleRing, inferInstance, not_compactSpace_nipSet_nipCounterexampleRing⟩

end NilpotentIdeals

section RegularIdeals

variable {R : Type*} [CommRing R]

/-- The subset `Ideal.regSet R` of proper regular ideals is upward closed inside `Ideal.prpSet R`
(that is, closed under specialization in `Ideal.prpSet R`). -/
theorem mem_regSet_of_le {I J : WithLower (Ideal R)} (hI : I ∈ regSet R) (hJ : J ∈ prpSet R)
    (hle : I ≤ J) : J ∈ regSet R := by
  rw [mem_regSet_iff] at hI ⊢
  rw [mem_prpSet_iff] at hJ
  obtain ⟨_, r, hrI, hr_reg⟩ := hI
  exact ⟨hJ, r, (WithLower.ofLower_le_ofLower.mpr hle) hrI, hr_reg⟩

/-- Over a Noetherian commutative ring `R`, the space `Ideal.regSet R` of proper regular ideals is
quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_regSet_of_isNoetherianRing [IsNoetherianRing R] : IsCompact (regSet R) := by
  have : NoetherianSpace (WithLower (Ideal R)) :=
    (isNoetherianRing_iff_noetherianSpace_withLower R).mp inferInstance
  exact NoetherianSpace.isCompact (regSet R)

/-- Over a local commutative ring `R`, the space `Ideal.regSet R` of proper regular ideals is
quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_regSet_of_isLocalRing [IsLocalRing R] : IsCompact (regSet R) := by
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  by_cases hreg : WithLower.toLower m ∈ regSet R
  · refine isCompact_of_maxSet_subset fun I hI ↦ ?_
    have hIeq : WithLower.ofLower I = m := IsLocalRing.eq_maximalIdeal (mem_maxSet_iff.mp hI)
    have hIeq' : I = WithLower.toLower m := WithLower.ofLower.injective hIeq
    exact hIeq' ▸ hreg
  · have hempty : regSet R = ∅ := by
      ext I
      simp only [mem_empty_iff_false, iff_false]
      intro hI
      obtain ⟨hI_ne_top, r, hrI, hr_reg⟩ := mem_regSet_iff.mp hI
      have hrm : r ∉ m := fun hrm ↦
        hreg (mem_regSet_iff.mpr ⟨hm_max.ne_top, r, hrm, hr_reg⟩)
      have hrunit : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp hrm
      exact hI_ne_top ((WithLower.ofLower I).eq_top_of_isUnit_mem hrI hrunit)
    rw [hempty]
    exact isCompact_empty

/-- If every maximal ideal of `R` is regular (`Ideal.maxSet R ⊆ Ideal.regSet R`), then the space
`Ideal.regSet R` of proper regular ideals is quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_regSet_of_maxSet_subset (h : maxSet R ⊆ regSet R) : IsCompact (regSet R) :=
  isCompact_of_maxSet_subset h

/-- If `R` is Noetherian, local, or has only regular maximal ideals, then `Ideal.regSet R` is
quasi-compact in `WithLower (Ideal R)`. -/
theorem isCompact_regSet (h : IsNoetherianRing R ∨ IsLocalRing R ∨ maxSet R ⊆ regSet R) :
    IsCompact (regSet R) := by
  rcases h with hnoeth | hloc | hsub
  · exact isCompact_regSet_of_isNoetherianRing
  · exact isCompact_regSet_of_isLocalRing
  · exact isCompact_regSet_of_maxSet_subset hsub

/-- Subtype `CompactSpace` version of `isCompact_regSet`: if `R` is Noetherian, local, or has
only regular maximal ideals, then the subspace `regSet R` is quasi-compact. -/
theorem compactSpace_regSet (h : IsNoetherianRing R ∨ IsLocalRing R ∨ maxSet R ⊆ regSet R) :
    CompactSpace (regSet R) :=
  isCompact_iff_compactSpace.mp (isCompact_regSet h)

end RegularIdeals

section RegularIdealCounterexamples

/-- Subring of `D × (ℕ → (D ⧸ m))` consisting of pairs `(a, h)` where `{k | h k ≠ mk m a}` is
finite; via `(a, f) ↦ (a, k ↦ mk m a + f k)` this is isomorphic to the idealization ring
`D × (D / m)^{(ℕ)}` with multiplication `(a, f)(b, g) = (ab, al + bk + fl)`. -/
def regNonCompactSubring (D : Type*) [CommRing D] (m : Ideal D) :
    Subring (D × (ℕ → (D ⧸ m))) where
  carrier := {x | {k : ℕ | x.2 k ≠ Ideal.Quotient.mk m x.1}.Finite}
  mul_mem' {x y} hx hy := (hx.union hy).subset fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul,
      Set.mem_union] at hk ⊢
    by_contra hnot
    push Not at hnot
    exact hk (by rw [hnot.1, hnot.2])
  one_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
      Set.mem_union] at hk ⊢
    by_contra hnot
    push Not at hnot
    exact hk (by rw [hnot.1, hnot.2])
  zero_mem' := by simp
  neg_mem' {x} hx := hx.subset fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg] at hk ⊢
    exact fun heq ↦ hk (by simp [heq])

/-- Idealization ring `D × (D / m)^{(ℕ)}` realized as `regNonCompactSubring D m`. -/
abbrev regNonCompactRing (D : Type*) [CommRing D] (m : Ideal D) := regNonCompactSubring D m

private def regLiftIdeal {D : Type*} [CommRing D] {m : Ideal D} (I : Ideal D) :
    Ideal (regNonCompactRing D m) where
  carrier := {x | x.1.1 ∈ I}
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' r _ hx := I.mul_mem_left r.1.1 hx

private lemma regLiftIdeal_isMaximal {D : Type*} [CommRing D] {m n : Ideal D}
    [n.IsMaximal] :
    (regLiftIdeal (m := m) n).IsMaximal := by
  let φ : regNonCompactRing D m →+* D ⧸ n :=
    (Ideal.Quotient.mk n).comp
      ((RingHom.fst D (ℕ → (D ⧸ m))).comp (Subring.subtype (regNonCompactSubring D m)))
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨⟨(d, fun _ ↦ Ideal.Quotient.mk m d), by simp [regNonCompactSubring]⟩, rfl⟩
  have hker : RingHom.ker φ = regLiftIdeal (m := m) n := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let : Field (D ⧸ n) := Ideal.Quotient.field n
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

private lemma exists_maximal_ne_of_finset_subset {D : Type*} [CommRing D] [IsDomain D]
    (hdim : ringKrullDim D = 1) (m : Ideal D) [m.IsMaximal]
    (hm : ∀ I : Ideal D, I.FG → I.radical ≠ m)
    (F : Finset D) (hF : (F : Set D) ⊆ m) :
    ∃ n : Ideal D, n.IsMaximal ∧ n ≠ m ∧ (F : Set D) ⊆ n := by
  have hmax_of_ne_bot : ∀ p : Ideal D, p.IsPrime → p ≠ ⊥ → p.IsMaximal := by
    intro p hp hp_bot
    by_contra hnot_max
    obtain ⟨q, hq_max, hpq⟩ := Ideal.exists_le_maximal p hp.ne_top
    have hp_lt_q : p < q := lt_of_le_of_ne hpq fun heq ↦ hnot_max (heq ▸ hq_max)
    have hbot_lt_p : (⊥ : Ideal D) < p := bot_lt_iff_ne_bot.mpr hp_bot
    let z₀ : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
    let z₁ : PrimeSpectrum D := ⟨p, hp⟩
    let z₂ : PrimeSpectrum D := ⟨q, hq_max.isPrime⟩
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim D := by
      rw [ringKrullDim]
      have hmono := Order.krullDim_le_of_strictMono ![z₀, z₁, z₂] ?_
      · rw [Order.krullDim_fin 2] at hmono
        exact hmono
      · intro i j hij
        match i, j with
        | 0, 0 => exact absurd hij (by decide)
        | 0, 1 => exact hbot_lt_p
        | 0, 2 => exact hbot_lt_p.trans hp_lt_q
        | 1, 0 => exact absurd hij (by decide)
        | 1, 1 => exact absurd hij (by decide)
        | 1, 2 => exact hp_lt_q
        | 2, 0 => exact absurd hij (by decide)
        | 2, 1 => exact absurd hij (by decide)
        | 2, 2 => exact absurd hij (by decide)
    rw [hdim] at h2
    exact absurd h2 (by decide)
  have hnonzero_case : ∀ G : Finset D, (G : Set D) ⊆ m →
      Ideal.span (G : Set D) ≠ ⊥ →
      ∃ n : Ideal D, n.IsMaximal ∧ n ≠ m ∧ (G : Set D) ⊆ n := by
    intro G hGm hGbot
    let I : Ideal D := Ideal.span (G : Set D)
    have hIFG : I.FG := Submodule.fg_span G.finite_toSet
    have hIm : I ≤ m := Ideal.span_le.mpr hGm
    have hrad_lt : I.radical < m :=
      lt_of_le_of_ne ((inferInstance : m.IsMaximal).isPrime.radical_le_iff.mpr hIm) (hm I hIFG)
    obtain ⟨y, hym, hynot⟩ := IsConcreteLE.exists_of_lt hrad_lt
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hynot
    push Not at hynot
    obtain ⟨p, ⟨hIp, hp_prime⟩, hyp⟩ := hynot
    have hp_bot : p ≠ ⊥ := fun hbot ↦ hGbot (le_bot_iff.mp (hbot ▸ hIp))
    refine ⟨p, hmax_of_ne_bot p hp_prime hp_bot, fun heq ↦ hyp (heq ▸ hym), ?_⟩
    exact Ideal.span_le.mp hIp
  by_cases hFbot : Ideal.span (F : Set D) = ⊥
  · have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have hrad : (⊥ : Ideal D).radical = ⊥ := Ideal.radical_bot_of_isReduced
      exact hm ⊥ Submodule.fg_bot (hrad.trans hbot.symm)
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne_bot
    have hx_bot : Ideal.span ({x} : Set D) ≠ ⊥ := by
      intro hbot
      exact hx0 ((Submodule.mem_bot D).mp (hbot ▸ Ideal.mem_span_singleton_self x))
    obtain ⟨n, hn_max, hn_ne, _⟩ := hnonzero_case {x} (by simpa using hxm) (by simpa using hx_bot)
    refine ⟨n, hn_max, hn_ne, fun z hzF ↦ ?_⟩
    have hz_bot : z ∈ (⊥ : Ideal D) := hFbot ▸ Ideal.subset_span hzF
    rw [(Submodule.mem_bot D).mp hz_bot]
    exact n.zero_mem
  · exact hnonzero_case F hF hFbot

/-- If `D` is a one-dimensional integral domain and `m` is a maximal ideal of `D` that is not the
radical of any finitely generated ideal of `D`, then the space `regSet (regNonCompactRing D m)` of
proper regular ideals of `D × (D / m)^{(ℕ)}` is not quasi-compact. -/
theorem not_compactSpace_regSet_regNonCompactRing {D : Type*} [CommRing D] [IsDomain D]
    (hdim : ringKrullDim D = 1) (m : Ideal D) [m.IsMaximal]
    (hm : ∀ I : Ideal D, I.FG → I.radical ≠ m) :
    ¬ CompactSpace (regSet (regNonCompactRing D m)) := by
  classical
  intro hcomp
  let R := regNonCompactRing D m
  let mTilde : Ideal R := regLiftIdeal (m := m) m
  have hmTilde_max : mTilde.IsMaximal := regLiftIdeal_isMaximal
  let C : mTilde → Set (regSet R) :=
    fun f ↦ ((↑) : regSet R → WithLower (Ideal R)) ⁻¹'
      Ici (WithLower.toLower (Ideal.span {(f : R)}))
  have hC_cl : ∀ f : mTilde, IsClosed (C f) :=
    fun _ ↦ (isClosed_Ici_withLower _).preimage continuous_subtype_val
  have hfip : ∀ H : Finset mTilde, (⋂ f ∈ H, C f).Nonempty := by
    intro H
    let F : Finset D := H.image fun f ↦ f.1.1.1
    have hFm : (F : Set D) ⊆ m := by
      rintro _ hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨f, _, rfl⟩ := hx
      exact f.2
    obtain ⟨n, hn_max, hn_ne, hFn⟩ := exists_maximal_ne_of_finset_subset hdim m hm F hFm
    let nTilde : Ideal R := regLiftIdeal (m := m) n
    have hnTilde_max : nTilde.IsMaximal := @regLiftIdeal_isMaximal D _ m n hn_max
    have hnot_le : ¬ n ≤ m :=
      fun hle ↦ hn_ne (hn_max.eq_of_le (inferInstance : m.IsMaximal).ne_top hle)
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    obtain ⟨g, hgn, hgm⟩ := hnot_le
    let xg : R :=
      ⟨(g, fun _ ↦ Ideal.Quotient.mk m g), by
        change {k : ℕ | Ideal.Quotient.mk m g ≠ Ideal.Quotient.mk m g}.Finite
        simp⟩
    have hxg_nzd : xg ∈ nonZeroDivisors R := by
      have hmain : ∀ b : R, xg * b = 0 → b = 0 := by
        intro b hb
        have hb' : (xg : D × (ℕ → (D ⧸ m))) * (b : D × (ℕ → (D ⧸ m))) = 0 :=
          congrArg Subtype.val hb
        have h1 : g * b.1.1 = 0 := congrArg Prod.fst hb'
        have hg0 : g ≠ 0 := fun h0 ↦ hgm (h0 ▸ m.zero_mem)
        have hbfst : b.1.1 = 0 := (mul_eq_zero.mp h1).resolve_left hg0
        have h2 := congrArg Prod.snd hb'
        have hq0 : Ideal.Quotient.mk m g ≠ 0 :=
          fun h0 ↦ hgm (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        refine Subtype.ext (Prod.ext hbfst (funext fun k ↦ ?_))
        have hk : Ideal.Quotient.mk m g * b.1.2 k = 0 := congrFun h2 k
        exact (mul_eq_zero.mp hk).resolve_left hq0
      rw [mem_nonZeroDivisors_iff]
      exact ⟨hmain, fun b hb ↦ hmain b (by rwa [mul_comm])⟩
    have hn_reg : WithLower.toLower nTilde ∈ regSet R :=
      mem_regSet_iff.mpr ⟨hnTilde_max.ne_top, xg, hgn, hxg_nzd⟩
    refine ⟨⟨WithLower.toLower nTilde, hn_reg⟩, mem_iInter₂.mpr fun f hfH ↦ ?_⟩
    change Ideal.span {(f : R)} ≤ nTilde
    rw [Ideal.span_singleton_le_iff_mem]
    exact hFn (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hfH))
  have hinter_nonempty : (⋂ f : mTilde, C f).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : (Set.univ : Set (regSet R)) ⊆ ⋃ f : mTilde, (C f)ᶜ := by
      intro x _
      by_contra hnot
      rw [Set.mem_iUnion] at hnot
      push Not at hnot
      have hmem : x ∈ ⋂ f : mTilde, C f := mem_iInter.mpr fun f ↦ not_not.mp (hnot f)
      rw [hempty] at hmem
      exact hmem
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun f : mTilde ↦ (C f)ᶜ)
      (fun f ↦ (hC_cl f).isOpen_compl) hcov
    obtain ⟨x, hx⟩ := hfip t
    have hxU := ht (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨f, hft, hxf⟩ := hxU
    exact hxf (mem_iInter₂.mp hx f hft)
  obtain ⟨I, hI⟩ := hinter_nonempty
  have hm_le_I : mTilde ≤ WithLower.ofLower I.1 := by
    intro x hx
    have hspan : Ideal.span {x} ≤ WithLower.ofLower I.1 := mem_iInter.mp hI ⟨x, hx⟩
    exact hspan (Ideal.mem_span_singleton_self x)
  obtain ⟨hI_ne_top, r, hrI, hr_nzd⟩ := mem_regSet_iff.mp I.2
  have hrm : r ∈ mTilde := (hmTilde_max.eq_of_le hI_ne_top hm_le_I) ▸ hrI
  have hrm0 : Ideal.Quotient.mk m r.1.1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrm
  have hr_fin : {k : ℕ | r.1.2 k ≠ 0}.Finite := by
    have h : {k : ℕ | r.1.2 k ≠ Ideal.Quotient.mk m r.1.1}.Finite := r.2
    rwa [hrm0] at h
  let suppFin : Finset ℕ := hr_fin.toFinset
  let idx : ℕ := suppFin.sup id + 1
  have hidx_not : r.1.2 idx = 0 := by
    by_contra hne0
    have hmem : idx ∈ suppFin := hr_fin.mem_toFinset.mpr hne0
    have hle : idx ≤ suppFin.sup id := Finset.le_sup (f := id) hmem
    omega
  have he_fin : (0, fun k : ℕ ↦ if k = idx then (1 : D ⧸ m) else 0) ∈ regNonCompactSubring D m := by
    change {k : ℕ | (if k = idx then (1 : D ⧸ m) else 0) ≠ Ideal.Quotient.mk m 0}.Finite
    refine (Set.finite_singleton idx).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, map_zero, ne_eq, ite_eq_right_iff, not_forall] at hk
    exact hk.1
  let e : R := ⟨(0, fun k ↦ if k = idx then 1 else 0), he_fin⟩
  have he_ne : e ≠ 0 := by
    intro h0
    have hk := congrFun (congrArg Prod.snd (congrArg Subtype.val h0)) idx
    simp [e] at hk
  have hre : r * e = 0 := by
    refine Subtype.ext (Prod.ext (by simp [e]) (funext fun k ↦ ?_))
    change r.1.2 k * (if k = idx then (1 : D ⧸ m) else 0) = 0
    by_cases hk : k = idx
    · subst hk
      simp [hidx_not]
    · simp [hk]
  exact he_ne (mul_left_mem_nonZeroDivisors_eq_zero_iff hr_nzd |>.mp hre)

/-- Subtype `IsCompact` version of `not_compactSpace_regSet_regNonCompactRing`. -/
theorem not_isCompact_regSet_regNonCompactRing {D : Type*} [CommRing D] [IsDomain D]
    (hdim : ringKrullDim D = 1) (m : Ideal D) [m.IsMaximal]
    (hm : ∀ I : Ideal D, I.FG → I.radical ≠ m) :
    ¬ IsCompact (regSet (regNonCompactRing D m)) := by
  rw [isCompact_iff_compactSpace]
  exact not_compactSpace_regSet_regNonCompactRing hdim m hm

/-- Over `ℤ`, a proper ideal is regular if and only if it is nonzero
(`regSet ℤ = prpSet ℤ \ {⊥}`). -/
theorem mem_regSet_int_iff (I : WithLower (Ideal ℤ)) :
    I ∈ regSet ℤ ↔ WithLower.ofLower I ≠ ⊤ ∧ WithLower.ofLower I ≠ ⊥ := by
  rw [mem_regSet_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_nonZeroDivisors_iff_ne_zero, Submodule.ne_bot_iff]

/-- The space `regSet ℤ` of proper regular ideals of `ℤ` is irreducible in `WithLower (Ideal ℤ)`. -/
theorem isIrreducible_regSet_int : IsIrreducible (regSet ℤ) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have h2_mem : WithLower.toLower (Ideal.span {(2 : ℤ)}) ∈ regSet ℤ := by
    rw [mem_regSet_int_iff]
    change Ideal.span {(2 : ℤ)} ≠ ⊤ ∧ Ideal.span {(2 : ℤ)} ≠ ⊥
    refine ⟨?_, ?_⟩
    · rw [ne_eq, Ideal.span_singleton_eq_top]
      decide
    · rw [ne_eq, Ideal.span_singleton_eq_bot]
      decide
  refine ⟨⟨WithLower.toLower (Ideal.span {(2 : ℤ)}), h2_mem⟩, ?_⟩
  intro U V hUo hVo ⟨I₁, hI₁reg, hI₁U⟩ ⟨I₂, hI₂reg, hI₂V⟩
  obtain ⟨_, ⟨F₁, rfl⟩, hI₁F₁, hF₁U⟩ :=
    isTopologicalBasis_basicOpen.exists_subset_of_mem_open hI₁U hUo
  obtain ⟨_, ⟨F₂, rfl⟩, hI₂F₂, hF₂V⟩ :=
    isTopologicalBasis_basicOpen.exists_subset_of_mem_open hI₂V hVo
  have h0F₁ : (0 : ℤ) ∉ F₁ := fun h0 ↦
    mem_basicOpen_iff.mp hI₁F₁ 0 h0 (WithLower.ofLower I₁).zero_mem
  have h0F₂ : (0 : ℤ) ∉ F₂ := fun h0 ↦
    mem_basicOpen_iff.mp hI₂F₂ 0 h0 (WithLower.ofLower I₂).zero_mem
  let N : ℕ := (∏ x ∈ F₁, x.natAbs) * (∏ y ∈ F₂, y.natAbs)
  have hN_ne : N ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun y hy ↦ ?_)
    · exact Int.natAbs_ne_zero.mpr fun h0 ↦ h0F₁ (h0 ▸ hx)
    · exact Int.natAbs_ne_zero.mpr fun h0 ↦ h0F₂ (h0 ▸ hy)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 2)
  let P : WithLower (Ideal ℤ) := WithLower.toLower (Ideal.span {(p : ℤ)})
  have hP_reg : P ∈ regSet ℤ := by
    rw [mem_regSet_int_iff]
    change Ideal.span {(p : ℤ)} ≠ ⊤ ∧ Ideal.span {(p : ℤ)} ≠ ⊥
    refine ⟨?_, ?_⟩
    · rw [ne_eq, Ideal.span_singleton_eq_top, Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast]
      omega
    · rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact hp_prime.ne_zero
  have hp_not_dvd : ∀ z : ℤ, z ∈ F₁ ∨ z ∈ F₂ → ¬ ((p : ℤ) ∣ z) := by
    intro z hz hdvd
    have hpdvdN : p ∣ N := by
      have hpz : p ∣ z.natAbs := Int.ofNat_dvd_left.mp hdvd
      rcases hz with hz₁ | hz₂
      · exact dvd_mul_of_dvd_left (dvd_trans hpz (Finset.dvd_prod_of_mem _ hz₁)) _
      · exact dvd_mul_of_dvd_right (dvd_trans hpz (Finset.dvd_prod_of_mem _ hz₂)) _
    have hle : p ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN_ne) hpdvdN
    omega
  have hPF₁ : P ∈ basicOpen F₁ := by
    rw [mem_basicOpen_iff]
    intro x hxF₁ hxP
    change x ∈ Ideal.span {(p : ℤ)} at hxP
    rw [Ideal.mem_span_singleton] at hxP
    exact hp_not_dvd x (Or.inl hxF₁) hxP
  have hPF₂ : P ∈ basicOpen F₂ := by
    rw [mem_basicOpen_iff]
    intro y hyF₂ hyP
    change y ∈ Ideal.span {(p : ℤ)} at hyP
    rw [Ideal.mem_span_singleton] at hyP
    exact hp_not_dvd y (Or.inr hyF₂) hyP
  exact ⟨P, hP_reg, hF₁U hPF₁, hF₂V hPF₂⟩

/-- The `regSet ℤ`-radical of the zero ideal `(0)` of `ℤ` is `(0)`. -/
theorem specRadical_regSet_bot : specRadical (regSet ℤ) (⊥ : Ideal ℤ) = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  by_contra hx0
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (x.natAbs + 2)
  let P : WithLower (Ideal ℤ) := WithLower.toLower (Ideal.span {(p : ℤ)})
  have hP_reg : P ∈ regSet ℤ := by
    rw [mem_regSet_int_iff]
    change Ideal.span {(p : ℤ)} ≠ ⊤ ∧ Ideal.span {(p : ℤ)} ≠ ⊥
    refine ⟨?_, ?_⟩
    · rw [ne_eq, Ideal.span_singleton_eq_top, Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast]
      omega
    · rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact hp_prime.ne_zero
  have hxP : x ∈ Ideal.span {(p : ℤ)} :=
    mem_specRadical_iff.mp hx P hP_reg (WithLower.toLower_le_toLower.mpr bot_le)
  rw [Ideal.mem_span_singleton] at hxP
  have hle : p ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) (Int.ofNat_dvd_left.mp hxP)
  omega

/-- The space `regSet ℤ` of proper regular ideals of `ℤ` is not quasi-sober. -/
theorem not_quasiSober_regSet_int : ¬ QuasiSober (regSet ℤ) := by
  intro hsob
  have hirr : IsIrreducible
      (((↑) : regSet ℤ → WithLower (Ideal ℤ)) ⁻¹' Ici (WithLower.toLower (⊥ : Ideal ℤ))) := by
    have heq : (((↑) : regSet ℤ → WithLower (Ideal ℤ)) ⁻¹'
        Ici (WithLower.toLower (⊥ : Ideal ℤ))) = Set.univ := by
      ext I
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      exact WithLower.toLower_le_toLower.mpr bot_le
    rw [heq]
    exact @IrreducibleSpace.isIrreducible_univ (regSet ℤ) _
      (isIrreducible_iff_irreducibleSpace.mp isIrreducible_regSet_int)
  have hmem := quasiSober_iff_specRadical_mem.mp hsob (⊥ : Ideal ℤ) hirr
  rw [specRadical_regSet_bot, mem_regSet_int_iff] at hmem
  exact hmem.2 rfl

/-- There exists a commutative ring whose space `regSet` of proper regular ideals fails to be
quasi-sober in the coarse lower topology. -/
theorem exists_not_quasiSober_regSet :
    ∃ (R : Type) (_ : CommRing R), ¬ QuasiSober (regSet R) :=
  ⟨ℤ, inferInstance, not_quasiSober_regSet_int⟩

/-! ### Regularity in `D[X] / (X m)` (Section 4.4, Second Example) -/

private lemma mem_spanX_mul_mapC_iff {D : Type*} [CommRing D] (m : Ideal D)
    (P : Polynomial D) :
    P ∈ Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m ↔
      P.coeff 0 = 0 ∧ ∀ k : ℕ, P.coeff k ∈ m := by
  classical
  constructor
  · intro hP
    refine Submodule.mul_induction_on hP ?_ ?_
    · intro f hf g hg
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      have hg_coeff : ∀ k : ℕ, g.coeff k ∈ m := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨a, ham, rfl⟩ k
          rw [Polynomial.coeff_C]
          split_ifs
          · exact ham
          · exact m.zero_mem
        · intro k
          simp
        · intro u v _ _ hu hv k
          rw [Polynomial.coeff_add]
          exact m.add_mem (hu k) (hv k)
        · intro r u _ hu k
          rw [smul_eq_mul, Polynomial.coeff_mul]
          exact m.sum_mem fun ij _ ↦ m.mul_mem_left _ (hu ij.2)
      have hqg_coeff : ∀ k : ℕ, (q * g).coeff k ∈ m := by
        intro k
        rw [Polynomial.coeff_mul]
        exact m.sum_mem fun ij _ ↦ m.mul_mem_left _ (hg_coeff ij.2)
      have heq : Polynomial.X * q * g = Polynomial.X * (q * g) := mul_assoc _ _ _
      rw [heq]
      refine ⟨by simp, fun k ↦ ?_⟩
      cases k with
      | zero => simp
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        exact hqg_coeff k
    · intro u v hu hv
      exact ⟨by simp [hu.1, hv.1], fun k ↦ by
        rw [Polynomial.coeff_add]
        exact m.add_mem (hu.2 k) (hv.2 k)⟩
  · rintro ⟨h0, hk⟩
    rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    cases k with
    | zero =>
      simp [h0]
    | succ k =>
      have hmon : Polynomial.monomial (k + 1) (P.coeff (k + 1)) =
          (Polynomial.X * Polynomial.monomial k 1) * Polynomial.C (P.coeff (k + 1)) := by
        ext j
        cases j with
        | zero => simp
        | succ j =>
          simp [Polynomial.coeff_monomial]
      rw [hmon]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨Polynomial.monomial k 1, rfl⟩)
        (Ideal.mem_map_of_mem _ (hk (k + 1)))

/-- For any integral domain `D`, any ideal `m` of `D`, and any nonzero `c ∈ m`, the image of
`X + c` in `D[X] / (X m)` is a non-zero-divisor. In particular, the ideal generated by the images
of `X` and `m` in `D[X] / (X m)` is regular whenever `m ≠ ⊤`. -/
theorem mk_X_add_C_mem_nonZeroDivisors {D : Type*} [CommRing D] [IsDomain D]
    (m : Ideal D) {c : D} (hcm : c ∈ m) (hc0 : c ≠ 0) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m)
      (Polynomial.X + Polynomial.C c) ∈
    nonZeroDivisors (Polynomial D ⧸
      (Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m)) := by
  let I := Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m
  have hmain : ∀ y : Polynomial D ⧸ I,
      Ideal.Quotient.mk I (Polynomial.X + Polynomial.C c) * y = 0 → y = 0 := by
    intro y hy
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_spanX_mul_mapC_iff] at hy
    obtain ⟨hy0, hyk⟩ := hy
    have hQ0 : Q.coeff 0 = 0 := by
      have h0 : c * Q.coeff 0 = 0 := by
        simpa [add_mul, Polynomial.coeff_C_mul] using hy0
      exact (mul_eq_zero.mp h0).resolve_left hc0
    have hQk : ∀ k : ℕ, Q.coeff k ∈ m := by
      intro k
      have hk1 := hyk (k + 1)
      have hcoeff : ((Polynomial.X + Polynomial.C c) * Q).coeff (k + 1) =
          Q.coeff k + c * Q.coeff (k + 1) := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hcoeff] at hk1
      have hsub : (Q.coeff k + c * Q.coeff (k + 1)) - c * Q.coeff (k + 1) ∈ m :=
        m.sub_mem hk1 (m.mul_mem_right _ hcm)
      simpa using hsub
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_spanX_mul_mapC_iff]
    exact ⟨hQ0, hQk⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨hmain, fun y hy ↦ hmain y (by rwa [mul_comm])⟩

/-- In `R := D[X] / (X m)` (for an integral domain `D`, proper ideal `m ≠ ⊤`, and nonzero
`c ∈ m`), the ideal `π((X, m))` is a proper regular ideal (`∈ regSet R`), witnessing that
`π((X, m))` does not consist solely of zero-divisors. -/
theorem example2Ideal_mem_regSet {D : Type*} [CommRing D] [IsDomain D]
    (m : Ideal D) (hm_ne_top : m ≠ ⊤) {c : D} (hcm : c ∈ m) (hc0 : c ≠ 0) :
    let I := Ideal.span ({Polynomial.X} : Set (Polynomial D)) * Ideal.map Polynomial.C m
    WithLower.toLower
      (Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m)) ∈
      regSet (Polynomial D ⧸ I) := by
  intro I
  rw [mem_regSet_iff]
  change Ideal.map (Ideal.Quotient.mk I)
    (Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m) ≠ ⊤ ∧ _
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : Polynomial D ⧸ I) ∈ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m) := by
      rw [htop]
      exact Submodule.mem_top
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤
        Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m := by
      rw [Ideal.mk_ker]
      exact Ideal.mul_le_right.trans le_sup_right
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨f, hf, hf1⟩ := h1
    have h1_sub : 1 - f ∈ RingHom.ker (Ideal.Quotient.mk I) := by
      rw [RingHom.mem_ker, map_sub, map_one, hf1, sub_self]
    have h1_mem : (1 : Polynomial D) ∈
        Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m := by
      have := add_mem (hker h1_sub) hf
      simpa using this
    have heval : ∀ g ∈
        Ideal.span ({Polynomial.X} : Set (Polynomial D)) ⊔ Ideal.map Polynomial.C m,
        g.eval 0 ∈ m := by
      intro g hg
      rw [Submodule.mem_sup] at hg
      obtain ⟨u, hu, v, hv, rfl⟩ := hg
      rw [Polynomial.eval_add]
      refine m.add_mem ?_ ?_
      · rw [Ideal.mem_span_singleton] at hu
        obtain ⟨q, rfl⟩ := hu
        simp
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨a, ham, rfl⟩
          simpa using ham
        · simp
        · intro a b _ _ ha hb
          rw [Polynomial.eval_add]
          exact m.add_mem ha hb
        · intro r a _ ha
          rw [smul_eq_mul, Polynomial.eval_mul]
          exact m.mul_mem_left _ ha
    have h1m : (1 : D) ∈ m := by
      simpa using heval 1 h1_mem
    exact hm_ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
  · refine ⟨Ideal.Quotient.mk I (Polynomial.X + Polynomial.C c), ?_,
      mk_X_add_C_mem_nonZeroDivisors m hcm hc0⟩
    refine Ideal.mem_map_of_mem _ (Ideal.add_mem _ ?_ ?_)
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hcm)

/-- Concrete instantiation over `D = ℤ`, `m = 2ℤ`, `c = 2`: in `ℤ[X] / (2X)`, the maximal ideal
`π((X, 2))` belongs to `regSet (ℤ[X] / (2X))` because `π(X + 2)` is a non-zero-divisor. -/
theorem example2Ideal_mem_regSet_int :
    let I := Ideal.span ({Polynomial.X} : Set (Polynomial ℤ)) *
      Ideal.map Polynomial.C (Ideal.span {(2 : ℤ)})
    WithLower.toLower
      (Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span ({Polynomial.X} : Set (Polynomial ℤ)) ⊔
          Ideal.map Polynomial.C (Ideal.span {(2 : ℤ)}))) ∈
      regSet (Polynomial ℤ ⧸ I) :=
  example2Ideal_mem_regSet (Ideal.span {(2 : ℤ)})
    (by rw [ne_eq, Ideal.span_singleton_eq_top]; decide)
    (Ideal.mem_span_singleton_self 2)
    (by decide)

end RegularIdealCounterexamples

end Papers.arxiv_2209_12960
