module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themba Dube, Amartya Goswami, "Ideal
   spaces: An extension of structure spaces of rings", arXiv:2203.09586,
   https://arxiv.org/abs/2203.09586, DOI: https://doi.org/10.1142/s0219498823502456. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Antichain
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Papers.arxiv_2203_09586.HullKernel

import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum.Core

/-!
# Compactness, Separation Axioms, Noetherianity, and Sobriety of Ideal Spaces

Formalizes (inside `namespace Papers.«arxiv-2203.09586»`, under standard Lean axioms)
Subsection 3.2 of *Ideal spaces: An extension of structure spaces of rings* by
Themba Dube and Amartya Goswami (`arXiv:2203.09586v2`, `hull-kernel.tex`),
covering the partition of unity property, quasi-compactness via Alexander's subbase theorem, the
$T_0$ and $T_1$ separation axioms, Artinianity of Noetherian rings with discrete ideal spaces,
Noetherianity of ideal spaces over Noetherian rings, irreducibility of subbasic closed sets, and
sobriety of ideal spaces, together with sharp repairs and counterexamples for statement
discrepancies in the source.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2203.09586»` under `IdealSpace`:

- **Partition of unity & compactness**: `IdealSpace.HasPartitionOfUnity`,
  `IdealSpace.hasPartitionOfUnity_iff_maximalIdeals_subset`,
  `IdealSpace.compactSpace_of_hasPartitionOfUnity`,
  `IdealSpace.compactSpace_of_maximalIdeals_subset`.
- **Separation & irreducible hulls**: `IdealSpace.instT0Space`,
  `IdealSpace.closure_singleton_eq_hull`, `IdealSpace.isGenericPoint_hull`,
  `IdealSpace.isIrreducible_hull_of_mem`,
  `IdealSpace.isIrreducible_hull_properIdeals_of_nonempty`.
- **$T_1$ characterization, Artinianity & formalization note counterexamples**:
  `IdealSpace.t1Space_iff_isAntichain`, `IdealSpace.t1Space_of_subset_maximalIdeals`,
  `IdealSpace.t1Space_iff_subset_maximalIdeals_of_maximalIdeals_subset`,
  `IdealSpace.t1Space_iff_eq_maximalIdeals_of_maximalIdeals_subset`,
  `IdealSpace.t1Space_minimalPrimeIdeals_int_and_not_subset_maximalIdeals`,
  `IdealSpace.t1Space_minimalIdeals_zmod2Prod_and_not_subset_maximalIdeals`,
  `IdealSpace.isArtinianRing_of_isNoetherianRing_of_t1Space`,
  `IdealSpace.isArtinianRing_of_isNoetherianRing_of_discreteTopology`,
  `IdealSpace.discreteTopology_minimalPrimeIdeals_int_not_isArtinianRing`,
  `IdealSpace.discreteTopology_maximalIdeals_powerSeries_rat_not_isArtinianRing`.
- **Noetherian ideal spaces & irreducibility of $\mathtt{Prp}(R)$**:
  `IdealSpace.noetherianSpace_of_isNoetherianRing`,
  `IdealSpace.irreducibleSpace_properIdeals`.
- **Irreducible closed sets, sobriety & supplementary witness**:
  `IdealSpace.hull_kernel_eq_of_isIrreducible_isClosed`,
  `IdealSpace.mem_subbasicCloseds_of_isIrreducible_isClosed`,
  `IdealSpace.quasiSober_of_forall_isIrreducible_hull_mem`,
  `IdealSpace.quasiSober_iff_kernel_mem`, `IdealSpace.quasiSober_iff_xRadical_mem`,
  `IdealSpace.quasiSober_primeIdeals_int_exists_irreducible_hull_notMem`,
  `IdealSpace.instQuasiSoberStronglyIrreducibleIdeals`,
  `IdealSpace.instQuasiSoberProperIdeals`.

## Source correspondence

- Definition 3.9: `HasPartitionOfUnity`.
- Proposition 3.10: `hasPartitionOfUnity_iff_maximalIdeals_subset`.
- Theorem 3.11: `compactSpace_of_hasPartitionOfUnity`,
  `compactSpace_of_maximalIdeals_subset`.
- Theorem 3.12: `instT0Space`.
- Theorem 3.13: `closure_singleton_eq_hull`, `isGenericPoint_hull`,
  `isIrreducible_hull_of_mem`.
- Corollary 3.14: `isIrreducible_hull_properIdeals_of_nonempty`.
- Theorem 3.15: `t1Space_iff_isAntichain`, `t1Space_of_subset_maximalIdeals`,
  `t1Space_iff_subset_maximalIdeals_of_maximalIdeals_subset`,
  `t1Space_iff_eq_maximalIdeals_of_maximalIdeals_subset`,
  `t1Space_minimalPrimeIdeals_int_and_not_subset_maximalIdeals`,
  `t1Space_minimalIdeals_zmod2Prod_and_not_subset_maximalIdeals`.
- Corollary 3.16: `isArtinianRing_of_isNoetherianRing_of_t1Space`,
  `isArtinianRing_of_isNoetherianRing_of_discreteTopology`,
  `discreteTopology_minimalPrimeIdeals_int_not_isArtinianRing`,
  `discreteTopology_maximalIdeals_powerSeries_rat_not_isArtinianRing`.
- Subsection 3.2 remarks (after Corollary 3.16): `noetherianSpace_of_isNoetherianRing`,
  `irreducibleSpace_properIdeals`.
- Proposition 3.17: `hull_kernel_eq_of_isIrreducible_isClosed`,
  `mem_subbasicCloseds_of_isIrreducible_isClosed`.
- Theorem 3.18: `quasiSober_of_forall_isIrreducible_hull_mem`,
  `quasiSober_iff_kernel_mem`, `quasiSober_iff_xRadical_mem`, and supplementary witness
  `quasiSober_primeIdeals_int_exists_irreducible_hull_notMem`.
- Proposition 3.19 and Subsection 3.2 remark:
  `instQuasiSoberStronglyIrreducibleIdeals`, `instQuasiSoberProperIdeals`.

## Formalization notes

Two statement discrepancies occur in Subsection 3.2 of `hull-kernel.tex`:

1. **Theorem 3.15**: The characterization of $T_1$ ideal spaces as
   $\mathtt{X}(R) \subseteq \mathtt{Max}(R)$ omits the assumption that $\mathtt{X}(R)$ contains all
   maximal ideals (used implicitly in the necessity proof when taking
   $\mathfrak{m} \in \mathtt{h}(\mathfrak{a})$). In general, `IdealSpace X` is $T_1$ if and only if
   `X` is an antichain under inclusion (`t1Space_iff_isAntichain`). Sufficiency holds
   unconditionally (`t1Space_of_subset_maximalIdeals`), and the biconditional holds whenever
   `⊤ ∉ X` and `maximalIdeals R ⊆ X`
   (`t1Space_iff_subset_maximalIdeals_of_maximalIdeals_subset`). Without this hypothesis, necessity
   fails both on the singleton spectrum `minimalPrimeIdeals ℤ`
   (`t1Space_minimalPrimeIdeals_int_and_not_subset_maximalIdeals`) and on the 3-point spectrum
   `minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)`
   (`t1Space_minimalIdeals_zmod2Prod_and_not_subset_maximalIdeals`).
2. **Corollary 3.16**: A Noetherian ring `R` with discrete `IdealSpace X` need not be
   Artinian without assuming `primeIdeals R ⊆ X` (under which even `T1Space (IdealSpace X)` forces
   Krull dimension $\le 0$ and hence Artinianity, `isArtinianRing_of_isNoetherianRing_of_t1Space`
   and `isArtinianRing_of_isNoetherianRing_of_discreteTopology`). Without `primeIdeals R ⊆ X`, it
   fails for `R = ℤ`, `X = minimalPrimeIdeals ℤ`
   (`discreteTopology_minimalPrimeIdeals_int_not_isArtinianRing`) and even under the partition of
   unity condition `maximalIdeals R ⊆ X` for the local Noetherian ring `PowerSeries ℚ` with
   `X = maximalIdeals (PowerSeries ℚ)`
   (`discreteTopology_maximalIdeals_powerSeries_rat_not_isArtinianRing`).
-/

@[expose] public section

namespace Papers.arxiv_2203_09586

open Set TopologicalSpace Topology

namespace IdealSpace

/-! ### Partition of Unity and Quasi-Compactness -/

section Compactness

variable {R : Type*} [CommRing R]

/-- A spectrum `X` of ideals of `R` has the *partition of unity* property if the only ideal with
empty hull in `IdealSpace X` is the improper ideal `⊤`. -/
def HasPartitionOfUnity (X : Set (Ideal R)) : Prop :=
  ∀ a : Ideal R, hull X a = ∅ → a = ⊤

lemma hasPartitionOfUnity_def (X : Set (Ideal R)) :
    HasPartitionOfUnity X = ∀ a : Ideal R, hull X a = ∅ → a = ⊤ := rfl

@[simp, grind =] theorem hasPartitionOfUnity_iff {X : Set (Ideal R)} :
    HasPartitionOfUnity X ↔ ∀ a : Ideal R, hull X a = ∅ → a = ⊤ := Iff.rfl

/-- A spectrum `X` with `⊤ ∉ X` has the partition of unity property if and only if `X` contains
all maximal ideals of `R`. -/
theorem hasPartitionOfUnity_iff_maximalIdeals_subset {X : Set (Ideal R)}
    (hX : (⊤ : Ideal R) ∉ X) :
    HasPartitionOfUnity X ↔ maximalIdeals R ⊆ X := by
  rw [hasPartitionOfUnity_iff]
  refine ⟨fun h m hm ↦ ?_, fun h a ha ↦ ?_⟩
  · by_contra hmX
    have hhull : hull X m = ∅ := by
      ext s
      simp only [mem_hull, Set.mem_empty_iff_false, iff_false]
      intro hms
      rcases hm.eq_of_le (fun htop ↦ hX (htop ▸ s.mem)) hms with rfl
      exact hmX s.mem
    exact hm.ne_top (h m hhull)
  · by_contra hne
    obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal a hne
    have hmem : (⟨m, h hm⟩ : IdealSpace X) ∈ hull X a := mem_hull.mpr ham
    rw [ha] at hmem
    exact hmem

/-- Every ideal space `IdealSpace X` with `⊤ ∉ X` satisfying the partition of unity property is
quasi-compact, proved via Alexander's subbase theorem. -/
theorem compactSpace_of_hasPartitionOfUnity {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (hpu : HasPartitionOfUnity X) : CompactSpace (IdealSpace X) := by
  classical
  refine compactSpace_generateFrom (instTopologicalSpace_def X) fun P hP hPuniv ↦ ?_
  choose f hf using fun U : P ↦ hP U.2
  have hinter : ⋂ U : P, hull X (f U) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hx : x ∈ ⋃₀ P := hPuniv.symm ▸ Set.mem_univ x
    obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp hx
    refine ⟨⟨U, hUP⟩, ?_⟩
    have hx' : x ∈ (hull X (f ⟨U, hUP⟩))ᶜ := hf ⟨U, hUP⟩ ▸ hxU
    exact hx'
  rw [← hull_iSup] at hinter
  have htop : ⨆ U : P, f U = ⊤ := hasPartitionOfUnity_iff.mp hpu _ hinter
  have h1 : (1 : R) ∈ ⨆ U : P, f U := htop ▸ Submodule.mem_top
  rw [Submodule.mem_iSup_iff_exists_finset] at h1
  obtain ⟨s, hs⟩ := h1
  have htop_s : ⨆ U ∈ s, f U = ⊤ := Ideal.eq_top_of_isUnit_mem _ hs isUnit_one
  have hinter_s : ⋂ U ∈ s, hull X (f U) = ∅ := by
    have hEq : ⋂ U ∈ s, hull X (f U) = hull X (⨆ U ∈ s, f U) := by
      rw [hull_iSup]
      exact Set.iInter_congr fun U ↦ (hull_iSup X _).symm
    rw [hEq, htop_s, hull_top hX]
  refine ⟨Subtype.val '' (s : Set P), ?_, (s.finite_toSet).image Subtype.val, ?_⟩
  · rintro _ ⟨U, _, rfl⟩; exact U.2
  · rw [← compl_empty, ← hinter_s, Set.compl_iInter₂, Set.sUnion_image]
    refine Set.iUnion₂_congr fun U _ ↦ ?_
    rw [hf U]

/-- Every ideal space `IdealSpace X` with `⊤ ∉ X` containing all maximal ideals of `R` is
quasi-compact. -/
theorem compactSpace_of_maximalIdeals_subset {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (hmax : maximalIdeals R ⊆ X) : CompactSpace (IdealSpace X) :=
  compactSpace_of_hasPartitionOfUnity hX
    ((hasPartitionOfUnity_iff_maximalIdeals_subset hX).mpr hmax)

end Compactness

/-! ### Separation Axioms and Irreducible Hulls -/

section SeparationAndIrreducibility

variable {R : Type*} [CommRing R] {X : Set (Ideal R)}

/-- Every ideal space `IdealSpace X` is a $T_0$ space. -/
instance instT0Space : T0Space (IdealSpace X) := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro s t hst
  have hne : s.asIdeal ≠ t.asIdeal := fun h ↦ hst (IdealSpace.ext h)
  by_cases hle : s.asIdeal ≤ t.asIdeal
  · have hnot : ¬ t.asIdeal ≤ s.asIdeal := fun h ↦ hne (le_antisymm hle h)
    refine ⟨(hull X t.asIdeal)ᶜ, isOpen_compl_hull X t.asIdeal, Or.inl ⟨?_, ?_⟩⟩
    · simpa [mem_hull] using hnot
    · simp [mem_hull]
  · refine ⟨(hull X s.asIdeal)ᶜ, isOpen_compl_hull X s.asIdeal, Or.inr ⟨?_, ?_⟩⟩
    · simpa [mem_hull] using hle
    · simp [mem_hull]

/-- The closure of a singleton `{s}` in `IdealSpace X` is the subbasic closed hull
`hull X s.asIdeal`. -/
theorem closure_singleton_eq_hull (s : IdealSpace X) :
    closure ({s} : Set (IdealSpace X)) = hull X s.asIdeal := by
  refine Set.Subset.antisymm (closure_minimal (by simp) (isClosed_hull X s.asIdeal)) ?_
  rw [(isClosedBasis_basicCloseds X).closure_eq_sInter]
  intro t ht
  rw [Set.mem_sInter]
  rintro F ⟨⟨u, rfl⟩, hsF⟩
  have hs : s ∈ ⋃ a ∈ u, hull X a := hsF rfl
  simp only [Set.mem_iUnion, mem_hull] at hs ⊢
  obtain ⟨a, ha, has⟩ := hs
  exact ⟨a, ha, has.trans (mem_hull.mp ht)⟩

/-- Every point `s` of `IdealSpace X` is the generic point of its hull `hull X s.asIdeal`. -/
theorem isGenericPoint_hull (s : IdealSpace X) : IsGenericPoint s (hull X s.asIdeal) :=
  closure_singleton_eq_hull s

/-- Whenever `a ∈ X`, the subbasic closed hull `hull X a` is irreducible in `IdealSpace X`. -/
theorem isIrreducible_hull_of_mem {a : Ideal R} (ha : a ∈ X) :
    IsIrreducible (hull X a) :=
  (isGenericPoint_hull (⟨a, ha⟩ : IdealSpace X)).isIrreducible

/-- Every non-empty subbasic closed hull in the space `IdealSpace (properIdeals R)` of all proper
ideals is irreducible. -/
theorem isIrreducible_hull_properIdeals_of_nonempty {a : Ideal R}
    (h : (hull (properIdeals R) a).Nonempty) :
    IsIrreducible (hull (properIdeals R) a) := by
  obtain ⟨s, hs⟩ := h
  have ha : a ∈ properIdeals R := by
    rw [mem_properIdeals]
    intro htop
    have : s.asIdeal = ⊤ := top_le_iff.mp (htop ▸ mem_hull.mp hs)
    exact (mem_properIdeals.mp s.mem) this
  exact isIrreducible_hull_of_mem ha

/-- An ideal space `IdealSpace X` is $T_1$ if and only if `X` is an antichain under ideal
inclusion. -/
theorem t1Space_iff_isAntichain : T1Space (IdealSpace X) ↔ IsAntichain (· ≤ ·) X := by
  constructor
  · intro h a ha b hb hne hab
    have hcl : closure ({(⟨a, ha⟩ : IdealSpace X)} : Set (IdealSpace X)) = {⟨a, ha⟩} :=
      (h.t1 ⟨a, ha⟩).closure_eq
    rw [closure_singleton_eq_hull] at hcl
    have hmem : (⟨b, hb⟩ : IdealSpace X) ∈ hull X a := mem_hull.mpr hab
    rw [hcl, Set.mem_singleton_iff] at hmem
    exact hne (congrArg asIdeal hmem).symm
  · intro h
    refine ⟨fun s ↦ ?_⟩
    have hEq : ({s} : Set (IdealSpace X)) = hull X s.asIdeal := by
      ext t
      simp only [Set.mem_singleton_iff, mem_hull]
      refine ⟨fun hts ↦ hts ▸ le_rfl, fun hle ↦ ?_⟩
      by_contra hne
      have hne' : s.asIdeal ≠ t.asIdeal := fun heq ↦ hne (IdealSpace.ext heq.symm)
      exact h s.mem t.mem hne' hle
    rw [hEq]
    exact isClosed_hull X s.asIdeal

/-- If every ideal in `X` is maximal, then `IdealSpace X` is a $T_1$ space. -/
theorem t1Space_of_subset_maximalIdeals (hsub : X ⊆ maximalIdeals R) :
    T1Space (IdealSpace X) := by
  rw [t1Space_iff_isAntichain]
  intro a ha b hb hne hab
  exact hne ((hsub ha).eq_of_le (hsub hb).ne_top hab)

/-- When `⊤ ∉ X` and `X` contains all maximal ideals of `R`, `IdealSpace X` is $T_1$ if and only
if `X ⊆ maximalIdeals R`. -/
theorem t1Space_iff_subset_maximalIdeals_of_maximalIdeals_subset
    (hX : (⊤ : Ideal R) ∉ X) (hmax : maximalIdeals R ⊆ X) :
    T1Space (IdealSpace X) ↔ X ⊆ maximalIdeals R := by
  refine ⟨fun hT1 a ha ↦ ?_, t1Space_of_subset_maximalIdeals⟩
  have hanti : IsAntichain (· ≤ ·) X := t1Space_iff_isAntichain.mp hT1
  have hne_top : a ≠ ⊤ := fun htop ↦ hX (htop ▸ ha)
  obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal a hne_top
  have hEq : a = m := by
    by_contra hne
    exact hanti ha (hmax hm) hne ham
  rwa [hEq]

/-- When `⊤ ∉ X` and `X` contains all maximal ideals of `R`, `IdealSpace X` is $T_1$ if and only
if `X = maximalIdeals R`. -/
theorem t1Space_iff_eq_maximalIdeals_of_maximalIdeals_subset
    (hX : (⊤ : Ideal R) ∉ X) (hmax : maximalIdeals R ⊆ X) :
    T1Space (IdealSpace X) ↔ X = maximalIdeals R := by
  rw [t1Space_iff_subset_maximalIdeals_of_maximalIdeals_subset hX hmax]
  exact ⟨fun h ↦ Set.Subset.antisymm h hmax, fun h ↦ h.subset⟩

end SeparationAndIrreducibility

/-! ### Counterexamples for $T_1$ Ideal Spaces and Artinianity -/

section T1AndArtinian

private lemma minimalPrimeIdeals_int_eq_singleton_bot :
    minimalPrimeIdeals ℤ = {(⊥ : Ideal ℤ)} := by
  ext p
  simp only [mem_minimalPrimeIdeals, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ le_antisymm (hp.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le, ?_⟩
  rintro rfl
  exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun q _ _ ↦ bot_le⟩

private lemma bot_notMem_maximalIdeals_int : (⊥ : Ideal ℤ) ∉ maximalIdeals ℤ := by
  intro hmax
  have h2ne : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    omega
  have hEq : (⊥ : Ideal ℤ) = Ideal.span ({(2 : ℤ)} : Set ℤ) :=
    hmax.eq_of_le h2ne bot_le
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hEq ▸ Ideal.subset_span rfl
  rw [Ideal.mem_bot] at h2
  omega

/-- Counterexample showing that `T1Space (IdealSpace X)` does not imply `X ⊆ maximalIdeals R`:
`IdealSpace (minimalPrimeIdeals ℤ)` is discrete (hence $T_1$), yet
`minimalPrimeIdeals ℤ` is not contained in `maximalIdeals ℤ`. -/
theorem t1Space_minimalPrimeIdeals_int_and_not_subset_maximalIdeals :
    T1Space (IdealSpace (minimalPrimeIdeals ℤ)) ∧
      ¬ minimalPrimeIdeals ℤ ⊆ maximalIdeals ℤ := by
  refine ⟨?_, ?_⟩
  · rw [t1Space_iff_isAntichain, minimalPrimeIdeals_int_eq_singleton_bot]
    exact Set.subsingleton_singleton.isAntichain _
  · intro hsub
    exact bot_notMem_maximalIdeals_int (hsub (by rw [minimalPrimeIdeals_int_eq_singleton_bot]; rfl))

private lemma span_coord_mem_minimalIdeals_zmod2Prod (e : ZMod 2 × ZMod 2 × ZMod 2)
    (he : e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (0, 0, 1)) :
    Ideal.span ({e} : Set (ZMod 2 × ZMod 2 × ZMod 2)) ∈
      minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2) := by
  have he_ne_zero : e ≠ 0 := by rcases he with rfl | rfl | rfl <;> decide
  have he_ne_one : e ≠ 1 := by rcases he with rfl | rfl | rfl <;> decide
  have hmul : ∀ r : ZMod 2 × ZMod 2 × ZMod 2, r * e = 0 ∨ r * e = e := by
    rcases he with rfl | rfl | rfl <;> decide
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hbot
    have hmem : e ∈ (⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)) := hbot ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem
    exact he_ne_zero hmem
  · intro J hJlt
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    have hmem : x ∈ Ideal.span ({e} : Set (ZMod 2 × ZMod 2 × ZMod 2)) := hJlt.le hx
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨r, rfl⟩ := hmem
    rcases hmul r with h0 | heq
    · rw [mul_comm] at h0; exact hx0 h0
    · rw [mul_comm] at heq
      have hle : Ideal.span ({e} : Set (ZMod 2 × ZMod 2 × ZMod 2)) ≤ J := by
        rw [Ideal.span_singleton_le_iff_mem, ← heq]; exact hx
      exact hJlt.not_ge hle
  · intro htop
    have h1 : (1 : ZMod 2 × ZMod 2 × ZMod 2) ∈
        Ideal.span ({e} : Set (ZMod 2 × ZMod 2 × ZMod 2)) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨r, hr⟩ := h1
    rcases hmul r with h0 | heq
    · rw [mul_comm] at h0
      have : (1 : ZMod 2 × ZMod 2 × ZMod 2) = 0 := hr.trans h0
      exact (by decide : (1 : ZMod 2 × ZMod 2 × ZMod 2) ≠ 0) this
    · rw [mul_comm] at heq
      exact he_ne_one (hr.trans heq).symm

/-- Non-singleton counterexample showing that `T1Space (IdealSpace X)` does not imply
`X ⊆ maximalIdeals R`: on `ZMod 2 × ZMod 2 × ZMod 2`, `IdealSpace (minimalIdeals _)` is a
$T_1$ space with three distinct points, yet `minimalIdeals _` is not contained in
`maximalIdeals _`. -/
theorem t1Space_minimalIdeals_zmod2Prod_and_not_subset_maximalIdeals :
    T1Space (IdealSpace (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2))) ∧
      (∃ s₁ s₂ s₃ : IdealSpace (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)),
        s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃) ∧
      ¬ minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2) ⊆
          maximalIdeals (ZMod 2 × ZMod 2 × ZMod 2) := by
  let R := ZMod 2 × ZMod 2 × ZMod 2
  let e₁ : R := (1, 0, 0)
  let e₂ : R := (0, 1, 0)
  let e₃ : R := (0, 0, 1)
  let I₁ : Ideal R := Ideal.span {e₁}
  let I₂ : Ideal R := Ideal.span {e₂}
  let I₃ : Ideal R := Ideal.span {e₃}
  have hI₁ : I₁ ∈ minimalIdeals R := span_coord_mem_minimalIdeals_zmod2Prod e₁ (Or.inl rfl)
  have hI₂ : I₂ ∈ minimalIdeals R :=
    span_coord_mem_minimalIdeals_zmod2Prod e₂ (Or.inr (Or.inl rfl))
  have hI₃ : I₃ ∈ minimalIdeals R :=
    span_coord_mem_minimalIdeals_zmod2Prod e₃ (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_, ?_⟩
  · rw [t1Space_iff_isAntichain]
    intro a ha b hb hne hab
    have hlt : a < b := lt_of_le_of_ne hab hne
    exact ha.1.1 (hb.1.2 a hlt)
  · refine ⟨⟨I₁, hI₁⟩, ⟨I₂, hI₂⟩, ⟨I₃, hI₃⟩, ?_, ?_, ?_⟩
    · intro h
      have hEq : I₁ = I₂ := congrArg asIdeal h
      have hmem : e₁ ∈ I₂ := hEq ▸ Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      have h1 := congrArg Prod.fst hr
      rw [Prod.fst_mul] at h1
      simp [e₁, e₂] at h1
    · intro h
      have hEq : I₁ = I₃ := congrArg asIdeal h
      have hmem : e₁ ∈ I₃ := hEq ▸ Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      have h1 := congrArg Prod.fst hr
      rw [Prod.fst_mul] at h1
      simp [e₁, e₃] at h1
    · intro h
      have hEq : I₂ = I₃ := congrArg asIdeal h
      have hmem : e₂ ∈ I₃ := hEq ▸ Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      have h2 := congrArg (fun x : R ↦ x.2.1) hr
      have hmul : (e₃ * r).2.1 = 0 := by
        change e₃.2.1 * r.2.1 = 0
        simp [e₃]
      rw [hmul] at h2
      exact (by decide : e₂.2.1 ≠ 0) h2
  · intro hsub
    have hmax : I₁.IsMaximal := hsub hI₁
    let J : Ideal R := Ideal.span {((1, 1, 0) : R)}
    have hI₁J : I₁ ≤ J := by
      rw [Ideal.span_singleton_le_iff_mem]
      have hmul : e₁ = (1, 0, 0) * ((1, 1, 0) : R) := by decide
      rw [hmul]
      exact J.mul_mem_left (1, 0, 0) (Ideal.subset_span rfl)
    have hJne_top : J ≠ ⊤ := by
      intro htop
      obtain ⟨r, hr⟩ :=
        Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ J)
      have h3 := congrArg (fun x : R ↦ x.2.2) hr
      have hmul : (((1, 1, 0) : R) * r).2.2 = 0 := by
        change (0 : ZMod 2) * r.2.2 = 0
        simp
      rw [hmul] at h3
      exact (by decide : (1 : R).2.2 ≠ 0) h3
    have hEq : I₁ = J := hmax.eq_of_le hJne_top hI₁J
    have hmem : ((1, 1, 0) : R) ∈ I₁ := hEq ▸ Ideal.subset_span rfl
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have h2 := congrArg (fun x : R ↦ x.2.1) hr
    have hmul : (e₁ * r).2.1 = 0 := by
      change e₁.2.1 * r.2.1 = 0
      simp [e₁]
    rw [hmul] at h2
    exact (by decide : ((1, 1, 0) : R).2.1 ≠ 0) h2

variable {R : Type*} [CommRing R]

/-- Sharp repair of the Artinianity corollary: if `R` is a Noetherian ring, `primeIdeals R ⊆ X`,
and `IdealSpace X` is $T_1$, then `R` is Artinian. -/
theorem isArtinianRing_of_isNoetherianRing_of_t1Space [IsNoetherianRing R]
    {X : Set (Ideal R)} (hprime : primeIdeals R ⊆ X) [hT1 : T1Space (IdealSpace X)] :
    IsArtinianRing R := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨inferInstance, Ring.krullDimLE_zero_iff.mpr fun p hp ↦ ?_⟩
  have hanti : IsAntichain (· ≤ ·) X := t1Space_iff_isAntichain.mp hT1
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hEq : p = m := by
    by_contra hne
    exact hanti (hprime hp) (hprime hm.isPrime) hne hpm
  rwa [hEq]

/-- If `R` is a Noetherian ring, `primeIdeals R ⊆ X`, and `IdealSpace X` is discrete, then `R` is
Artinian. -/
theorem isArtinianRing_of_isNoetherianRing_of_discreteTopology [IsNoetherianRing R]
    {X : Set (Ideal R)} (hprime : primeIdeals R ⊆ X) [DiscreteTopology (IdealSpace X)] :
    IsArtinianRing R :=
  isArtinianRing_of_isNoetherianRing_of_t1Space hprime

/-- Counterexample showing that discreteness of an ideal space of a Noetherian ring does not imply
Artinianity without assuming `primeIdeals R ⊆ X`: `ℤ` is Noetherian and
`IdealSpace (minimalPrimeIdeals ℤ)` is discrete, yet `ℤ` is not Artinian. -/
theorem discreteTopology_minimalPrimeIdeals_int_not_isArtinianRing :
    IsNoetherianRing ℤ ∧
      DiscreteTopology (IdealSpace (minimalPrimeIdeals ℤ)) ∧
      ¬ IsArtinianRing ℤ := by
  have hsub : Subsingleton (IdealSpace (minimalPrimeIdeals ℤ)) := by
    refine ⟨fun s t ↦ IdealSpace.ext ?_⟩
    have hs : s.asIdeal = ⊥ := by simpa [minimalPrimeIdeals_int_eq_singleton_bot] using s.mem
    have ht : t.asIdeal = ⊥ := by simpa [minimalPrimeIdeals_int_eq_singleton_bot] using t.mem
    exact hs.trans ht.symm
  refine ⟨inferInstance, inferInstance, fun hArt ↦ ?_⟩
  have hdim : Ring.KrullDimLE 0 ℤ :=
    (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp hArt).2
  have hbot_max : (⊥ : Ideal ℤ).IsMaximal :=
    Ring.krullDimLE_zero_iff.mp hdim ⊥ Ideal.isPrime_bot
  exact bot_notMem_maximalIdeals_int hbot_max

/-- Stronger counterexample showing that even under the partition of unity hypothesis
`maximalIdeals R ⊆ X`, discreteness of `IdealSpace X` for a Noetherian ring `R` does not imply
Artinianity: `PowerSeries ℚ` is a Noetherian local ring whose maximal spectrum
`IdealSpace (maximalIdeals (PowerSeries ℚ))` is discrete, yet `PowerSeries ℚ` is not Artinian. -/
theorem discreteTopology_maximalIdeals_powerSeries_rat_not_isArtinianRing :
    IsNoetherianRing (PowerSeries ℚ) ∧
      DiscreteTopology (IdealSpace (maximalIdeals (PowerSeries ℚ))) ∧
      ¬ IsArtinianRing (PowerSeries ℚ) := by
  have hsub : Subsingleton (IdealSpace (maximalIdeals (PowerSeries ℚ))) := by
    refine ⟨fun s t ↦ IdealSpace.ext ?_⟩
    have hs : s.asIdeal = IsLocalRing.maximalIdeal (PowerSeries ℚ) :=
      IsLocalRing.eq_maximalIdeal s.mem
    have ht : t.asIdeal = IsLocalRing.maximalIdeal (PowerSeries ℚ) :=
      IsLocalRing.eq_maximalIdeal t.mem
    exact hs.trans ht.symm
  refine ⟨inferInstance, inferInstance, fun hArt ↦ ?_⟩
  have hdim : Ring.KrullDimLE 0 (PowerSeries ℚ) :=
    (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp hArt).2
  have hbot_max : (⊥ : Ideal (PowerSeries ℚ)).IsMaximal :=
    Ring.krullDimLE_zero_iff.mp hdim ⊥ Ideal.isPrime_bot
  have hX_ne_top : Ideal.span ({(PowerSeries.X : PowerSeries ℚ)} : Set (PowerSeries ℚ)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : PowerSeries ℚ) ∈ Ideal.span ({(PowerSeries.X : PowerSeries ℚ)} :
        Set (PowerSeries ℚ)) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨g, hg⟩ := h1
    have hcoeff := congrArg (PowerSeries.constantCoeff (R := ℚ)) hg
    simp at hcoeff
  have hEq : (⊥ : Ideal (PowerSeries ℚ)) =
      Ideal.span ({(PowerSeries.X : PowerSeries ℚ)} : Set (PowerSeries ℚ)) :=
    hbot_max.eq_of_le hX_ne_top bot_le
  have hX_mem : (PowerSeries.X : PowerSeries ℚ) ∈ (⊥ : Ideal (PowerSeries ℚ)) :=
    hEq ▸ Ideal.subset_span rfl
  rw [Ideal.mem_bot] at hX_mem
  exact PowerSeries.X_ne_zero hX_mem

end T1AndArtinian

/-! ### Noetherian Ideal Spaces and Irreducibility of `Prp(R)` -/

section NoetherianAndProperIrreducible

variable {R : Type*} [CommRing R]

private lemma noetherianSpace_hull_of_isNoetherianRing [IsNoetherianRing R]
    (X : Set (Ideal R)) (a : Ideal R) :
    TopologicalSpace.NoetherianSpace (hull X a) := by
  classical
  refine WellFounded.induction
    (C := fun a : Ideal R ↦ TopologicalSpace.NoetherianSpace (hull X a))
    (IsNoetherian.wellFoundedGT (R := R) (M := R)) a ?_
  intro a ih
  rw [TopologicalSpace.noetherianSpace_set_iff]
  intro T hTa
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hTcov
  by_cases hTempty : T = ∅
  · exact ⟨∅, by simp [hTempty]⟩
  obtain ⟨x, hxT⟩ := Set.nonempty_iff_ne_empty.mpr hTempty
  obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hTcov hxT)
  have hclosed : IsClosed (U i₀)ᶜ := (hUopen i₀).isClosed_compl
  obtain ⟨𝒞, h𝒞, hUeq⟩ := isClosed_iff_eq_sInter_basicCloseds.mp hclosed
  have hxnot : x ∉ ⋂₀ 𝒞 := hUeq ▸ (by simpa using hxi₀)
  simp only [Set.mem_sInter, not_forall] at hxnot
  obtain ⟨B, hB𝒞, hxB⟩ := hxnot
  obtain ⟨u, rfl⟩ := h𝒞 hB𝒞
  have hsub : T \ U i₀ ⊆ ⋃ b : u, hull X (a ⊔ b.1) := by
    intro z ⟨hzT, hznU⟩
    have hzC : z ∈ ⋂₀ 𝒞 := hUeq ▸ (Set.mem_compl hznU)
    have hzB : z ∈ ⋃ b ∈ u, hull X b := hzC _ hB𝒞
    simp only [Set.mem_iUnion] at hzB ⊢
    obtain ⟨b, hbu, hzb⟩ := hzB
    exact ⟨⟨b, hbu⟩, (hull_sup X a b).symm ▸ ⟨hTa hzT, hzb⟩⟩
  have hstrict : ∀ b : u, a < a ⊔ b.1 := by
    intro b
    refine lt_of_le_of_ne le_sup_left ?_
    intro hEq
    have hba : b.1 ≤ a := sup_eq_left.mp hEq.symm
    have hxb : x ∈ hull X b.1 := (antitone_hull X hba) (hTa hxT)
    exact hxB (Set.mem_biUnion b.2 hxb)
  have hNoeth_each : ∀ b : u, TopologicalSpace.NoetherianSpace (hull X (a ⊔ b.1)) :=
    fun b ↦ ih (a ⊔ b.1) (hstrict b)
  have hNoeth_union : TopologicalSpace.NoetherianSpace (⋃ b : u, hull X (a ⊔ b.1)) :=
    TopologicalSpace.NoetherianSpace.iUnion (fun b : u ↦ hull X (a ⊔ b.1))
  have hcomp : IsCompact (T \ U i₀) :=
    (TopologicalSpace.noetherianSpace_set_iff _).mp hNoeth_union (T \ U i₀) hsub
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUopen (Set.sdiff_subset.trans hTcov)
  refine ⟨insert i₀ t, fun z hzT ↦ ?_⟩
  by_cases hzi₀ : z ∈ U i₀
  · exact Set.mem_biUnion (Finset.mem_insert_self i₀ t) hzi₀
  · have hzt : z ∈ ⋃ i ∈ t, U i := ht ⟨hzT, hzi₀⟩
    obtain ⟨j, hjt, hzj⟩ := Set.mem_iUnion₂.mp hzt
    exact Set.mem_biUnion (Finset.mem_insert_of_mem hjt) hzj

/-- If `R` is a Noetherian ring, then every ideal space `IdealSpace X` is a Noetherian
topological space. -/
theorem noetherianSpace_of_isNoetherianRing [IsNoetherianRing R] (X : Set (Ideal R)) :
    TopologicalSpace.NoetherianSpace (IdealSpace X) := by
  have hbot : TopologicalSpace.NoetherianSpace (hull X ⊥) :=
    noetherianSpace_hull_of_isNoetherianRing X ⊥
  rw [hull_bot, TopologicalSpace.noetherian_univ_iff] at hbot
  exact hbot

/-- For any nontrivial commutative ring `R`, the ideal space `IdealSpace (properIdeals R)` of all
proper ideals is an irreducible topological space. -/
theorem irreducibleSpace_properIdeals [Nontrivial R] :
    IrreducibleSpace (IdealSpace (properIdeals R)) := by
  have hirr : IsIrreducible (Set.univ : Set (IdealSpace (properIdeals R))) := by
    rw [← hull_bot (properIdeals R)]
    exact isIrreducible_hull_of_mem (mem_properIdeals.mpr bot_ne_top)
  exact { isPreirreducible_univ := hirr.isPreirreducible
          toNonempty := ⟨⟨⊥, mem_properIdeals.mpr bot_ne_top⟩⟩ }

end NoetherianAndProperIrreducible

/-! ### Irreducible Closed Subsets and Sobriety -/

section Sobriety

variable {R : Type*} [CommRing R] {X : Set (Ideal R)}

/-- Every irreducible closed subset `C` of `IdealSpace X` coincides with the hull of its kernel:
`hull X (kernel C) = C`. -/
theorem hull_kernel_eq_of_isIrreducible_isClosed {C : Set (IdealSpace X)}
    (hirr : IsIrreducible C) (hclosed : IsClosed C) :
    hull X (kernel C) = C := by
  classical
  refine Set.Subset.antisymm ?_ (subset_hullKernel X C)
  obtain ⟨𝒞, h𝒞, rfl⟩ := isClosed_iff_eq_sInter_basicCloseds.mp hclosed
  refine Set.subset_sInter fun B hB ↦ ?_
  obtain ⟨u, rfl⟩ := h𝒞 hB
  have hsub : ⋂₀ 𝒞 ⊆ ⋃ F ∈ u.image (hull X), F := by
    simpa [Finset.mem_image] using Set.sInter_subset_of_mem hB
  have hcl : ∀ F ∈ (u.image (hull X) : Set (Set (IdealSpace X))), IsClosed F := by
    rintro F hF
    rw [Finset.mem_coe, Finset.mem_image] at hF
    obtain ⟨b, _, rfl⟩ := hF
    exact isClosed_hull X b
  obtain ⟨F, hFu, hCF⟩ :=
    isIrreducible_iff_sUnion_isClosed.mp hirr (u.image (hull X)) hcl (by
      simpa [Set.sUnion_eq_biUnion] using hsub)
  rw [Finset.mem_image] at hFu
  obtain ⟨a, hau, rfl⟩ := hFu
  have hale : a ≤ kernel (⋂₀ 𝒞) := subset_hull_iff_le_kernel.mp hCF
  exact (antitone_hull X hale).trans (Set.subset_biUnion_of_mem hau)

/-- Every irreducible closed subset of `IdealSpace X` is a subbasic closed hull. -/
theorem mem_subbasicCloseds_of_isIrreducible_isClosed {C : Set (IdealSpace X)}
    (hirr : IsIrreducible C) (hclosed : IsClosed C) :
    C ∈ subbasicCloseds X :=
  ⟨kernel C, hull_kernel_eq_of_isIrreducible_isClosed hirr hclosed⟩

/-- If every ideal `a` whose hull `hull X a` is non-empty and irreducible belongs to `X`, then
`IdealSpace X` is quasi-sober (and hence sober, since every ideal space is $T_0$). -/
theorem quasiSober_of_forall_isIrreducible_hull_mem
    (h : ∀ a : Ideal R, (hull X a).Nonempty → IsIrreducible (hull X a) → a ∈ X) :
    QuasiSober (IdealSpace X) := by
  refine ⟨fun {C} hirr hclosed ↦ ?_⟩
  have hEq : hull X (kernel C) = C := hull_kernel_eq_of_isIrreducible_isClosed hirr hclosed
  have hmem : kernel C ∈ X := h (kernel C) (hEq.symm ▸ hirr.nonempty) (hEq.symm ▸ hirr)
  refine ⟨⟨kernel C, hmem⟩, ?_⟩
  rw [isGenericPoint_def, closure_singleton_eq_hull]
  exact hEq

/-- An ideal space `IdealSpace X` is quasi-sober if and only if the kernel of every irreducible
closed subset lies in `X`. -/
theorem quasiSober_iff_kernel_mem :
    QuasiSober (IdealSpace X) ↔
      ∀ C : Set (IdealSpace X), IsIrreducible C → IsClosed C → kernel C ∈ X := by
  constructor
  · intro hSober C hirr hclosed
    obtain ⟨s, hs⟩ := hSober.sober hirr hclosed
    have hEq : hull X s.asIdeal = C := (closure_singleton_eq_hull s).symm.trans hs.def
    have hk : kernel C = s.asIdeal := by
      rw [← hEq, ← xRadical_def, xRadical_eq_self_of_mem s.mem]
    rw [hk]
    exact s.mem
  · intro h
    refine ⟨fun {C} hirr hclosed ↦ ?_⟩
    have hEq : hull X (kernel C) = C := hull_kernel_eq_of_isIrreducible_isClosed hirr hclosed
    refine ⟨⟨kernel C, h C hirr hclosed⟩, ?_⟩
    rw [isGenericPoint_def, closure_singleton_eq_hull]
    exact hEq

/-- An ideal space `IdealSpace X` is quasi-sober if and only if for every ideal `a` whose hull
`hull X a` is non-empty and irreducible, the `X`-radical `xRadical X a` lies in `X`. -/
theorem quasiSober_iff_xRadical_mem :
    QuasiSober (IdealSpace X) ↔
      ∀ a : Ideal R, (hull X a).Nonempty → IsIrreducible (hull X a) → xRadical X a ∈ X := by
  rw [quasiSober_iff_kernel_mem]
  constructor
  · intro h a _ hirr
    rw [xRadical_def]
    exact h (hull X a) hirr (isClosed_hull X a)
  · intro h C hirr hclosed
    have hEq : hull X (kernel C) = C := hull_kernel_eq_of_isIrreducible_isClosed hirr hclosed
    have hx : xRadical X (kernel C) ∈ X :=
      h (kernel C) (hEq.symm ▸ hirr.nonempty) (hEq.symm ▸ hirr)
    rwa [xRadical_def, hEq] at hx

/-- Counterexample showing that sobriety of `IdealSpace X` does not imply that every ideal `a`
with non-empty irreducible hull `hull X a` belongs to `X`: `IdealSpace (primeIdeals ℤ)` is
quasi-sober, and the hull of `Ideal.span {(4 : ℤ)}` is non-empty and irreducible, yet
`Ideal.span {(4 : ℤ)} ∉ primeIdeals ℤ`. -/
theorem quasiSober_primeIdeals_int_exists_irreducible_hull_notMem :
    QuasiSober (IdealSpace (primeIdeals ℤ)) ∧
      (hull (primeIdeals ℤ) (Ideal.span ({(4 : ℤ)} : Set ℤ))).Nonempty ∧
      IsIrreducible (hull (primeIdeals ℤ) (Ideal.span ({(4 : ℤ)} : Set ℤ))) ∧
      Ideal.span ({(4 : ℤ)} : Set ℤ) ∉ primeIdeals ℤ := by
  have h2prime : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · intro htop
      have h1 : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := htop ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1
      omega
    · simp only [Ideal.mem_span_singleton] at hxy ⊢
      obtain ⟨k, hk⟩ := hxy
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
      · rcases Int.emod_two_eq_zero_or_one y with hy | hy
        · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
        · exfalso
          have hmod : (x * y) % 2 = 1 := by
            rw [Int.mul_emod, hx, hy]
            norm_num
          rw [hk, Int.mul_emod_right] at hmod
          omega
  have hEq : hull (primeIdeals ℤ) (Ideal.span ({(4 : ℤ)} : Set ℤ)) =
      hull (primeIdeals ℤ) (Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
    ext p
    simp only [mem_hull, Ideal.span_singleton_le_iff_mem]
    refine ⟨fun h4 ↦ ?_, fun h2 ↦ ?_⟩
    · have hsq : (2 : ℤ) * 2 ∈ p.asIdeal := by simpa using h4
      exact (p.mem.mem_or_mem hsq).elim id id
    · have h4 : (4 : ℤ) = 2 * 2 := by norm_num
      rw [h4]
      exact p.asIdeal.mul_mem_left 2 h2
  have hirr : IsIrreducible (hull (primeIdeals ℤ) (Ideal.span ({(4 : ℤ)} : Set ℤ))) := by
    rw [hEq]
    exact isIrreducible_hull_of_mem h2prime
  refine ⟨?_, hirr.nonempty, hirr, ?_⟩
  · exact (homeomorphPrimeSpectrum ℤ).isClosedEmbedding.quasiSober
  · intro h4prime
    have hsq : (2 : ℤ) * 2 ∈ Ideal.span ({(4 : ℤ)} : Set ℤ) := by
      rw [show (2 : ℤ) * 2 = 4 by norm_num]
      exact Ideal.subset_span rfl
    have h2 : (2 : ℤ) ∈ Ideal.span ({(4 : ℤ)} : Set ℤ) :=
      (h4prime.mem_or_mem hsq).elim id id
    rw [Ideal.mem_span_singleton] at h2
    omega

/-- The ideal space `IdealSpace (stronglyIrreducibleIdeals R)` of all strongly irreducible ideals
of `R` is quasi-sober (and hence sober). -/
instance instQuasiSoberStronglyIrreducibleIdeals :
    QuasiSober (IdealSpace (stronglyIrreducibleIdeals R)) := by
  rw [quasiSober_iff_kernel_mem]
  intro C hirr _
  rw [mem_stronglyIrreducibleIdeals]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rw [isMax_iff_eq_top]
    intro htop
    obtain ⟨s, hs⟩ := hirr.nonempty
    have hle : (⊤ : Ideal R) ≤ s.asIdeal := htop ▸ kernel_le_asIdeal hs
    exact top_notMem_stronglyIrreducibleIdeals R ((top_le_iff.mp hle) ▸ s.mem)
  · have hcov : C ⊆
        hull (stronglyIrreducibleIdeals R) a ∪ hull (stronglyIrreducibleIdeals R) b := by
      intro s hs
      have hle : a ⊓ b ≤ s.asIdeal := hab.trans (kernel_le_asIdeal hs)
      rcases s.mem.2 hle with ha | hb
      · exact Or.inl ha
      · exact Or.inr hb
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible
        (hull (stronglyIrreducibleIdeals R) a) (hull (stronglyIrreducibleIdeals R) b)
        (isClosed_hull _ a) (isClosed_hull _ b) hcov with hCa | hCb
    · exact Or.inl (subset_hull_iff_le_kernel.mp hCa)
    · exact Or.inr (subset_hull_iff_le_kernel.mp hCb)

/-- The ideal space `IdealSpace (properIdeals R)` of all proper ideals of `R` is quasi-sober
(and hence sober). -/
instance instQuasiSoberProperIdeals :
    QuasiSober (IdealSpace (properIdeals R)) := by
  refine quasiSober_of_forall_isIrreducible_hull_mem fun a hne _ ↦ ?_
  obtain ⟨s, hs⟩ := hne
  rw [mem_properIdeals]
  intro htop
  exact s.mem (top_le_iff.mp (htop ▸ mem_hull.mp hs))

end Sobriety

end IdealSpace

end Papers.arxiv_2203_09586
