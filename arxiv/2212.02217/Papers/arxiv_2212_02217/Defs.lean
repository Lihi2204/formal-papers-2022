module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, "The
   $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups", arXiv:2212.02217,
   https://arxiv.org/abs/2212.02217, DOI: https://doi.org/10.1007/s00025-023-01927-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.Complement.Local

import PaperLib.GroupTheory.Finite.Gaschutz.ComplementConjugacy
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Foundational Series Definitions, Basic Properties, and Good Series Predicates

This module formalizes the foundational definitions, introductory complementation reductions, basic
lattice and quotient properties of the $\mathcal{X}$-series, the order-$16$ quotient counterexample,
and the Section 3 good-series predicates from Stefanos Aivazidis and Maria Loukaki, *The
$\mathcal{X}$-series of a $p$-group and complements of abelian subgroups* (`arXiv:2212.02217v1`,
*Results in Mathematics* 78, 161, 2023), under standard Lean axioms.

## Main declarations

- **Gaschütz complementation and Sylow reduction**:
  `exists_isComplement'_of_isComplement'_subgroupOf_of_coprime`,
  `exists_isComplement'_of_le_of_exists_isLocalComplement_of_coprime`,
  `map_subtype_sylow_eq_inf_sylow`, `normal_inf_sylow_of_normal_comm`,
  `exists_isComplement'_iff_exists_sylow_isLocalComplement`,
  `gaschutz_sylow_reduktionssatz`.
- **Index-power subgroup sets, the $\mathcal{X}$-series, and the iterated Frattini series**:
  `indexPowSet`, `xSeries`, `frattiniSeries`,
  `isPGroup_nonempty_indexPowSet_iff`, `isPGroup_nonempty_indexPowSet_iff_le_log`,
  `Subgroup.map_subtype_top_xSeries`, `Subgroup.subgroupOf_xSeries`, `Subgroup.map_equiv_xSeries`,
  `frattiniSeries_add`, `Subgroup.map_subtype_top_frattiniSeries`.
- **Characteristicity and basic properties of the $\mathcal{X}$-series**:
  `top_xSeries_characteristic`, `xSeries_normal`,
  `isPGroup_exists_le_le_relIndex_eq_pow`, `isPGroup_top_xSeries_one_eq_frattini`,
  `isPGroup_xSeries_one_eq_frattiniSeries_one`, `isPGroup_xSeries_eq_sInf_image_indexPowSet`,
  `isPGroup_top_xSeries_eq_sInf_image_indexPowSet`, `isPGroup_xSeries_succ_le`,
  `isPGroup_xSeries_antitone`, `isPGroup_frattiniSeries_le_of_mem_indexPowSet`,
  `isPGroup_frattiniSeries_le_xSeries`, `isPGroup_top_xSeries_quotient_eq_map_of_le`.
- **Sharpness and quotient counterexample (`QuaternionGroup 2` and $C_4 \rtimes C_4$)**:
  `top_xSeries_two_one_eq_two_two_quaternionGroup_two`,
  `top_xSeries_two_two_quaternionGroup_two_ne_bot`,
  `isPGroup_top_xSeries_one_quotient_eq_map`, `remarkSemidirectAction`,
  `remarkSemidirectC4`, `remarkCentralSubgroup`,
  `remarkQuotientMulEquivQuaternion`, `top_xSeries_two_two_remarkSemidirectC4`,
  `top_xSeries_two_two_quotient_remarkCentralSubgroup_ne_map`.
- **Good series predicates and intersection series**:
  `IsGoodBackingSeries`, `IsLiteralGoodBackingSeries`, `goodSeries`,
  `IsGoodBackingSeries.isLiteralGoodBackingSeries`, `top_goodSeries_eq`,
  `IsGoodBackingSeries.top_goodSeries_eq`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{Sec:1}`, lines 177–188): Gaschütz's theorem and Sylow Reduktionssatz.
- Section 1.1(iii) and Section 2 Definition (lines 281–313): `frattiniSeries`, `indexPowSet`,
  `xSeries`.
- `\label{Lem:BasicProperties}` (`\label{Lem:BasicPropertiesi}`–`\label{Lem:BasicPropertiesextra}`,
  lines 318–380): characteristicity and basic properties (i)–(vi) of $\mathcal{X}_i(G)$.
- `\label{Rem:FirstRemark}` (lines 382–409): $\mathcal{X}_1(Q_8) = \mathcal{X}_2(Q_8) \neq 1$,
  quotient compatibility for $\mathcal{X}_1(G / N)$, and failure for $\mathcal{X}_2(G / N)$ on
  $\mathcal{G} = C_4 \rtimes C_4$ with $N = \langle a^2 b^2 \rangle$.
- Section 3 Definition (lines 1099–1111): `IsGoodBackingSeries`, `IsLiteralGoodBackingSeries`,
  `goodSeries`.

## Formalization Notes

- In `arXiv:2212.02217v1`, Section 3, Definition 3.7 (lines 1099–1111), the prose writes "three
  conditions" before listing four conditions (i)–(iv), and (iv) literally states
  $\Omega_1(C) \le \mathcal{B}_1(C)$ for cyclic $C$. For `\label{Thm:mainw}` (lines 1123–1131) and
  $\mathcal{B}_i(G) = \mho_{i-1}(G)$ (line 1117), condition (iv) requires
  $\Omega_1(C) \le \mathcal{B}_n(C)$ when $|C| = p^n$ ($n \ge 1$). Both
  `IsLiteralGoodBackingSeries` and `IsGoodBackingSeries` are formalized here.
-/

public section

namespace Papers.arxiv_2212_02217

open Subgroup
open scoped IsMulCommutative commutatorElement

/-! ### 1. Gaschütz's Complementation Theorem and Sylow Reduktionssatz -/

section GaschutzSection1

variable {G : Type*} [Group G] {N H : Subgroup G} [N.Normal] [IsMulCommutative N]

/-- **Gaschütz's splitting theorem** (subgroup complement form): if `N` is an abelian normal
subgroup of `G`, `N ≤ H`, `N` admits a complement inside `H`, and `Nat.card N` is coprime to
`H.index`, then `N` admits a complement in `G`. -/
theorem exists_isComplement'_of_isComplement'_subgroupOf_of_coprime (hNH : N ≤ H)
    (hcomp : ∃ K : Subgroup H, (N.subgroupOf H).IsComplement' K)
    (hcop : Nat.Coprime (Nat.card N) H.index) : ∃ D : Subgroup G, N.IsComplement' D := by
  obtain ⟨K, hK⟩ := hcomp
  have hloc : N.IsLocalComplement (K.map H.subtype) H :=
    (isLocalComplement_iff_isComplement'_subgroupOf hNH (map_subtype_le K)).mpr
      (by simpa only [subgroupOf, comap_map_eq_self_of_injective H.subtype_injective] using hK)
  exact hloc.exists_isComplement'_of_coprime_index hcop.symm

/-- **Gaschütz's splitting theorem** (local-complement form): if `N` is an abelian normal subgroup
of `G`, `N ≤ H`, `N` admits a local complement in `H`, and `Nat.card N` is coprime to `H.index`,
then `N` admits a complement in `G`. -/
theorem exists_isComplement'_of_le_of_exists_isLocalComplement_of_coprime (hNH : N ≤ H)
    (hcomp : ∃ K : Subgroup G, N.IsLocalComplement K H)
    (hcop : Nat.Coprime (Nat.card N) H.index) : ∃ D : Subgroup G, N.IsComplement' D := by
  obtain ⟨K, hK⟩ := hcomp
  exact exists_isComplement'_of_isComplement'_subgroupOf_of_coprime hNH
    ⟨K.subgroupOf H, (isLocalComplement_iff_isComplement'_subgroupOf hNH hK.right_le).mp hK⟩ hcop

/-- For an abelian normal subgroup `N` of a finite group `G` and any prime `p`, `N` has a unique
Sylow `p`-subgroup, whose image in `G` equals `N ⊓ P.1` for every `P : Sylow p G`. -/
theorem map_subtype_sylow_eq_inf_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Nonempty (Unique (Sylow p N)) ∧ ∀ Q : Sylow p N, Q.1.map N.subtype = N ⊓ P.1 := by
  let u : Unique (Sylow p N) := Sylow.unique_of_normal (default : Sylow p N) inferInstance
  refine ⟨⟨u⟩, fun Q ↦ ?_⟩
  have _ : Q.Characteristic := Sylow.characteristic_of_normal Q inferInstance
  have _ : (Q.1.map N.subtype).Normal := inferInstance
  refine le_antisymm
    (le_inf (map_subtype_le Q.1) ((Q.isPGroup.map N.subtype).le_sylow_of_normal P)) ?_
  obtain ⟨Q', hQ'⟩ := (P.isPGroup.to_inf_right (H := N)).comap_subtype.exists_le_sylow
  rw [u.uniq Q', ← u.uniq Q] at hQ'
  exact (map_subgroupOf_eq_of_le inf_le_left).symm.le.trans (map_mono hQ')

/-- For an abelian normal subgroup `N` of a finite group `G` and `P : Sylow p G` (`p` prime),
`N ⊓ P.1` is normal in `G`. -/
theorem normal_inf_sylow_of_normal_comm [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (N ⊓ P.1).Normal := by
  let Q : Sylow p N := default
  have _ : Q.Characteristic := Sylow.characteristic_of_normal Q inferInstance
  rw [← (map_subtype_sylow_eq_inf_sylow (N := N) P).2 Q]
  infer_instance

/-- **Gaschütz's Sylow Reduktionssatz** (existential Sylow form). -/
theorem exists_isComplement'_iff_exists_sylow_isLocalComplement [Finite G] :
    (∃ D : Subgroup G, N.IsComplement' D) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card N →
        ∃ (P : Sylow p G) (K : Subgroup G), (N ⊓ P.1).IsLocalComplement K P.1 :=
  (PaperLib.Subgroup.exists_isComplement'_sylow_tfae N).out 1 3

/-- **Gaschütz's Sylow Reduktionssatz** (full local-to-global equivalence with uniqueness and
normality of the Sylow `p`-subgroup of `N`). -/
theorem gaschutz_sylow_reduktionssatz [Finite G] :
    ((∃ D : Subgroup G, N.IsComplement' D) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card N → ∃ P : Sylow p G,
        (∀ Q : Sylow p N, Q.1.map N.subtype = N ⊓ P.1) ∧ (N ⊓ P.1).Normal ∧
          ∃ K : Subgroup G, (N ⊓ P.1).IsLocalComplement K P.1) ∧
    ((∃ D : Subgroup G, N.IsComplement' D) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card N → ∀ P : Sylow p G,
        (∀ Q : Sylow p N, Q.1.map N.subtype = N ⊓ P.1) ∧ (N ⊓ P.1).Normal ∧
          ∃ K : Subgroup G, (N ⊓ P.1).IsLocalComplement K P.1) := by
  refine ⟨⟨fun h p hp hpN ↦ ?_, fun h ↦ ?_⟩, ⟨fun h p hp hpN P ↦ ?_, fun h ↦ ?_⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, K, hPK⟩ := exists_isComplement'_iff_exists_sylow_isLocalComplement.mp h p hp hpN
    exact ⟨P, (map_subtype_sylow_eq_inf_sylow P).2, normal_inf_sylow_of_normal_comm P, K, hPK⟩
  · exact exists_isComplement'_iff_exists_sylow_isLocalComplement.mpr fun p hp hpN ↦
      let ⟨P, _, _, K, hPK⟩ := h p hp hpN; ⟨P, K, hPK⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact ⟨(map_subtype_sylow_eq_inf_sylow P).2, normal_inf_sylow_of_normal_comm P,
      PaperLib.Subgroup.exists_isComplement'_iff_forall_sylow_isLocalComplement.mp h p hp hpN P⟩
  · exact PaperLib.Subgroup.exists_isComplement'_iff_forall_sylow_isLocalComplement.mpr
      fun p hp hpN P ↦ (h p hp hpN P).2.2

end GaschutzSection1

/-! ### 2. Index-Power Sets, the $\mathcal{X}$-Series, and the Iterated Frattini Series -/

/-- The collection `H.indexPowSet p i` ($\mathcal{P}_i(H)$) of subgroups `T ≤ H` of index `p ^ i` in
`H`. -/
def indexPowSet (p i : ℕ) {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {T : Subgroup G | T ≤ H ∧ T.relIndex H = p ^ i}

/-- The `i`-th term `H.xSeries p i` ($\mathcal{X}_i(H)$) of the $\mathcal{X}$-series of `H` with
respect to `p`: the intersection of `indexPowSet p i H` when nonempty, and `⊥` otherwise. -/
noncomputable def xSeries (p i : ℕ) {G : Type*} [Group G] (H : Subgroup G) : Subgroup G := by
  classical exact if (indexPowSet p i H).Nonempty then sInf (indexPowSet p i H) else ⊥

/-- The iterated Frattini series `H.frattiniSeries i` ($\Phi_i(H)$), defined recursively by
$\Phi_0(H) = H$ and $\Phi_{i+1}(H) = \Phi(\Phi_i(H))$. -/
def frattiniSeries : ℕ → ∀ {G : Type*} [Group G], Subgroup G → Subgroup G
  | 0, _, _, H => H
  | i + 1, _, _, H =>
      let K := frattiniSeries i H
      (frattini ↥K).map K.subtype

section SeriesAPI

variable {G G' : Type*} [Group G] [Group G']

/-- Definitional unfolding of `indexPowSet`. -/
theorem indexPowSet_def (p i : ℕ) (H : Subgroup G) :
    indexPowSet p i H = {T : Subgroup G | T ≤ H ∧ T.relIndex H = p ^ i} := by rfl

@[simp, grind =]
theorem mem_indexPowSet_iff {p i : ℕ} {H T : Subgroup G} :
    T ∈ indexPowSet p i H ↔ T ≤ H ∧ T.relIndex H = p ^ i := by rfl

/-- Membership in `(⊤ : Subgroup G).indexPowSet p i` means having absolute index `p ^ i` in `G`. -/
theorem mem_top_indexPowSet_iff {p i : ℕ} {T : Subgroup G} :
    T ∈ indexPowSet p i (⊤ : Subgroup G) ↔ T.index = p ^ i := by simp

/-- For the ambient group `⊤`, `indexPowSet p i` consists of all subgroups of index `p ^ i`. -/
theorem top_indexPowSet_eq (p i : ℕ) :
    indexPowSet p i (⊤ : Subgroup G) = {T : Subgroup G | T.index = p ^ i} := by
  ext T; exact mem_top_indexPowSet_iff

@[simp]
theorem indexPowSet_zero (p : ℕ) (H : Subgroup G) : indexPowSet p 0 H = {H} := by
  ext T
  simp only [mem_indexPowSet_iff, pow_zero, relIndex_eq_one, Set.mem_singleton_iff]
  exact ⟨fun ⟨hTH, hHT⟩ ↦ le_antisymm hTH hHT, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Mapping `(⊤ : Subgroup H).indexPowSet p i` along `H.subtype` yields `H.indexPowSet p i`. -/
theorem map_subtype_top_indexPowSet (p i : ℕ) (H : Subgroup G) :
    (Subgroup.map H.subtype) '' (indexPowSet p i (⊤ : Subgroup H)) = indexPowSet p i H := by
  ext T
  simp only [Set.mem_image, mem_indexPowSet_iff, le_top, true_and, relIndex_top_right]
  refine ⟨?_, fun ⟨hTH, hidx⟩ ↦ ⟨T.subgroupOf H, hidx, map_subgroupOf_eq_of_le hTH⟩⟩
  rintro ⟨S, hS, rfl⟩
  exact ⟨map_subtype_le S,
    by rw [relIndex, subgroupOf, comap_map_eq_self_of_injective H.subtype_injective, hS]⟩

private lemma map_equiv_indexPowSet (p i : ℕ) (H : Subgroup G) (e : G ≃* G') :
    (Subgroup.map e.toMonoidHom) '' (indexPowSet p i H) =
      indexPowSet p i (H.map e.toMonoidHom) := by
  ext T'
  simp only [Set.mem_image, mem_indexPowSet_iff]
  refine ⟨?_, fun ⟨hT'H, hidx⟩ ↦ ⟨T'.map e.symm.toMonoidHom, ⟨?_, ?_⟩, by simp [map_map]⟩⟩
  · rintro ⟨T, ⟨hTH, hidx⟩, rfl⟩
    exact ⟨map_mono hTH, (relIndex_map_map_of_injective T H e.injective).trans hidx⟩
  · exact (map_mono hT'H).trans_eq (by simp [map_map])
  · have heq : H = (H.map e.toMonoidHom).map e.symm.toMonoidHom := by simp [map_map]
    rwa [heq, relIndex_map_map_of_injective _ _ e.symm.injective]

private lemma card_mul_relIndex_of_le {S H : Subgroup G} (hSH : S ≤ H) :
    Nat.card S * S.relIndex H = Nat.card H := by
  rw [← Nat.card_congr (subgroupOfEquivOfLe hSH).toEquiv, relIndex, card_mul_index]

/-- Definitional unfolding of `xSeries`. -/
theorem xSeries_def (p i : ℕ) (H : Subgroup G) [Decidable (indexPowSet p i H).Nonempty] :
    xSeries p i H = if (indexPowSet p i H).Nonempty then sInf (indexPowSet p i H) else ⊥ := by
  unfold xSeries; split_ifs <;> rfl

/-- When `H.indexPowSet p i` is nonempty, `H.xSeries p i = sInf (H.indexPowSet p i)`. -/
theorem xSeries_eq_sInf_of_nonempty {p i : ℕ} {H : Subgroup G}
    (hne : (indexPowSet p i H).Nonempty) : xSeries p i H = sInf (indexPowSet p i H) := by
  unfold xSeries; split_ifs; rfl

/-- When `H.indexPowSet p i` is empty, `H.xSeries p i = ⊥`. -/
theorem xSeries_eq_bot_of_not_nonempty {p i : ℕ} {H : Subgroup G}
    (hemp : ¬ (indexPowSet p i H).Nonempty) : xSeries p i H = ⊥ := by
  unfold xSeries; split_ifs; rfl

@[simp]
theorem xSeries_zero (p : ℕ) (H : Subgroup G) : xSeries p 0 H = H := by
  rw [xSeries_eq_sInf_of_nonempty (by rw [indexPowSet_zero]; exact Set.singleton_nonempty H),
    indexPowSet_zero, sInf_singleton]

/-- Every term `H.xSeries p i` is a subgroup of `H`. -/
theorem xSeries_le_self {p i : ℕ} (H : Subgroup G) : xSeries p i H ≤ H := by
  by_cases hne : (indexPowSet p i H).Nonempty
  · obtain ⟨T, hT⟩ := hne
    exact (xSeries_eq_sInf_of_nonempty ⟨T, hT⟩).trans_le ((sInf_le hT).trans hT.1)
  · exact (xSeries_eq_bot_of_not_nonempty hne).trans_le bot_le

@[simp]
theorem bot_xSeries_succ (p i : ℕ) : xSeries p (i + 1) (⊥ : Subgroup G) = ⊥ :=
  le_bot_iff.mp (xSeries_le_self ⊥)

/-- If `T ∈ H.indexPowSet p i`, then `H.xSeries p i ≤ T`. -/
theorem xSeries_le_of_mem_indexPowSet {p i : ℕ} {H T : Subgroup G} (hT : T ∈ indexPowSet p i H) :
    xSeries p i H ≤ T :=
  (xSeries_eq_sInf_of_nonempty ⟨T, hT⟩).trans_le (sInf_le hT)

private lemma map_sInf_of_injective_of_nonempty {f : G →* G'} (hf : Function.Injective f)
    {S : Set (Subgroup G)} (hne : S.Nonempty) :
    (sInf S).map f = sInf ((Subgroup.map f) '' S) := by
  refine le_antisymm (le_sInf_iff.mpr fun _ ⟨A, hA, hB⟩ ↦ hB ▸ map_mono (sInf_le hA)) ?_
  obtain ⟨A₀, hA₀⟩ := hne
  intro y hy
  obtain ⟨x, -, rfl⟩ := mem_map.mp (sInf_le (Set.mem_image_of_mem (Subgroup.map f) hA₀) hy)
  exact mem_map_of_mem f (mem_sInf.mpr fun A hA ↦
    (mem_map_iff_mem hf).mp (sInf_le (Set.mem_image_of_mem (Subgroup.map f) hA) hy))

@[simp]
theorem map_subtype_top_xSeries (p i : ℕ) (H : Subgroup G) :
    (xSeries p i (⊤ : Subgroup H)).map H.subtype = xSeries p i H := by
  by_cases hne : (indexPowSet p i (⊤ : Subgroup H)).Nonempty
  · have hne' : (indexPowSet p i H).Nonempty := map_subtype_top_indexPowSet p i H ▸ hne.image _
    rw [xSeries_eq_sInf_of_nonempty hne, xSeries_eq_sInf_of_nonempty hne',
      map_sInf_of_injective_of_nonempty H.subtype_injective hne, map_subtype_top_indexPowSet]
  · have hne' : ¬ (indexPowSet p i H).Nonempty := fun h ↦
      hne (Set.Nonempty.of_image (map_subtype_top_indexPowSet p i H ▸ h))
    rw [xSeries_eq_bot_of_not_nonempty hne, xSeries_eq_bot_of_not_nonempty hne', Subgroup.map_bot]

@[simp]
theorem subgroupOf_xSeries (p i : ℕ) (H : Subgroup G) :
    (xSeries p i H).subgroupOf H = xSeries p i (⊤ : Subgroup H) := by
  rw [← map_subtype_top_xSeries p i H, subgroupOf,
    comap_map_eq_self_of_injective H.subtype_injective]

/-- Group isomorphisms commute with `xSeries`. -/
theorem map_equiv_xSeries {p i : ℕ} (H : Subgroup G) (e : G ≃* G') :
    (xSeries p i H).map e.toMonoidHom = xSeries p i (H.map e.toMonoidHom) := by
  by_cases hne : (indexPowSet p i H).Nonempty
  · have hne' : (indexPowSet p i (H.map e.toMonoidHom)).Nonempty :=
      map_equiv_indexPowSet p i H e ▸ hne.image _
    rw [xSeries_eq_sInf_of_nonempty hne, xSeries_eq_sInf_of_nonempty hne',
      map_sInf_of_injective_of_nonempty e.injective hne, map_equiv_indexPowSet]
  · have hne' : ¬ (indexPowSet p i (H.map e.toMonoidHom)).Nonempty := fun h ↦
      hne (Set.Nonempty.of_image (map_equiv_indexPowSet p i H e ▸ h))
    rw [xSeries_eq_bot_of_not_nonempty hne, xSeries_eq_bot_of_not_nonempty hne', Subgroup.map_bot]

/-- Group isomorphisms transport `(⊤ : Subgroup G).xSeries p i` onto
`(⊤ : Subgroup G').xSeries p i`. -/
theorem map_equiv_top_xSeries {p i : ℕ} (e : G ≃* G') :
    (xSeries p i (⊤ : Subgroup G)).map e.toMonoidHom = xSeries p i (⊤ : Subgroup G') := by
  rw [map_equiv_xSeries, map_top_of_surjective _ e.surjective]

/-- Definitional unfolding of `frattiniSeries` by cases on the step index. -/
theorem frattiniSeries_def (i : ℕ) (H : Subgroup G) :
    frattiniSeries i H = match i with
      | 0 => H
      | j + 1 => (frattini ↥(frattiniSeries j H)).map (frattiniSeries j H).subtype := by
  cases i <;> rfl

@[simp]
theorem frattiniSeries_zero (H : Subgroup G) : frattiniSeries 0 H = H := by rfl

/-- Successor step `H.frattiniSeries (i + 1) = (frattini ↥(H.frattiniSeries i)).map subtype`. -/
theorem frattiniSeries_succ (i : ℕ) (H : Subgroup G) :
    frattiniSeries (i + 1) H =
      (frattini ↥(frattiniSeries i H)).map (frattiniSeries i H).subtype := by rfl

/-- First step `H.frattiniSeries 1` equals `(frattini ↥H).map H.subtype`. -/
theorem frattiniSeries_one (H : Subgroup G) :
    frattiniSeries 1 H = (frattini ↥H).map H.subtype := by rfl

private lemma map_frattini_mulEquiv (e : G ≃* G') :
    (frattini G).map e.toMonoidHom = frattini G' :=
  e.mapSubgroup.map_radical

@[simp]
theorem top_frattiniSeries_one : frattiniSeries 1 (⊤ : Subgroup G) = frattini G :=
  map_frattini_mulEquiv Subgroup.topEquiv

/-- Every term `H.frattiniSeries i` is contained in `H`. -/
theorem frattiniSeries_le_self (i : ℕ) (H : Subgroup G) : frattiniSeries i H ≤ H := by
  induction i with
  | zero => exact le_rfl
  | succ _ ih => exact (map_subtype_le _).trans ih

private lemma map_subtype_frattini_congr {K₁ K₂ : Subgroup G} (h : K₁ = K₂) :
    (frattini ↥K₁).map K₁.subtype = (frattini ↥K₂).map K₂.subtype := by subst h; rfl

/-- Group isomorphisms commute with `frattiniSeries`. -/
theorem map_equiv_frattiniSeries (i : ℕ) (H : Subgroup G) (e : G ≃* G') :
    (frattiniSeries i H).map e.toMonoidHom = frattiniSeries i (H.map e.toMonoidHom) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let K : Subgroup G := frattiniSeries i H
    rw [frattiniSeries_succ, frattiniSeries_succ, ← map_subtype_frattini_congr ih, map_map]
    let eK : ↥K ≃* ↥(K.map e.toMonoidHom) := K.equivMapOfInjective e.toMonoidHom e.injective
    have hcomp : e.toMonoidHom.comp K.subtype =
        (K.map e.toMonoidHom).subtype.comp eK.toMonoidHom := by ext; rfl
    rw [hcomp, ← map_map, map_frattini_mulEquiv]

@[simp]
theorem map_subtype_top_frattiniSeries (i : ℕ) (H : Subgroup G) :
    (frattiniSeries i (⊤ : Subgroup H)).map H.subtype = frattiniSeries i H := by
  induction i with
  | zero => rw [frattiniSeries_zero, frattiniSeries_zero, ← MonoidHom.range_eq_map, H.range_subtype]
  | succ i ih =>
    let K : Subgroup H := frattiniSeries i (⊤ : Subgroup H)
    rw [frattiniSeries_succ, frattiniSeries_succ, ← map_subtype_frattini_congr ih, map_map]
    let e : ↥K ≃* ↥(K.map H.subtype) := K.equivMapOfInjective H.subtype H.subtype_injective
    have hcomp : H.subtype.comp K.subtype = (K.map H.subtype).subtype.comp e.toMonoidHom := by
      ext; rfl
    rw [hcomp, ← map_map, map_frattini_mulEquiv]

/-- Iterating `frattiniSeries` adds the step indices. -/
theorem frattiniSeries_add (i j : ℕ) (H : Subgroup G) :
    frattiniSeries (i + j) H = frattiniSeries j (frattiniSeries i H) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, frattiniSeries_succ, frattiniSeries_succ]
    exact map_subtype_frattini_congr ih

end SeriesAPI

section PGroupSeriesAPI

variable {p i : ℕ} [Fact p.Prime] {G : Type*} [Group G] {H : Subgroup G} [Finite H]

/-- For a finite `p`-group `H` (`p` prime), `H.indexPowSet p i` is nonempty iff
`p ^ i ≤ Nat.card H`. -/
theorem isPGroup_nonempty_indexPowSet_iff (hH : IsPGroup p H) :
    (indexPowSet p i H).Nonempty ↔ p ^ i ≤ Nat.card H := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨T, hTH, hidx⟩
    have : Finite T := Finite.Set.subset H hTH
    calc p ^ i = 1 * p ^ i := (one_mul _).symm
      _ ≤ Nat.card T * T.relIndex H := hidx ▸ Nat.mul_le_mul_right _ Nat.card_pos
      _ = Nat.card H := card_mul_relIndex_of_le hTH
  · obtain ⟨m, hm⟩ := hH.exists_card_eq
    have him : i ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hm ▸ hle)
    obtain ⟨T, hTcard, hTH⟩ := Sylow.exists_subgroup_card_pow_prime_le hp H
      (hm ▸ pow_dvd_pow p (Nat.sub_le m i))
    refine ⟨T, hTH, ?_⟩
    have hmul := card_mul_relIndex_of_le hTH
    have hm' : Nat.card H = p ^ (m - i) * p ^ i := by rw [hm, ← pow_add, Nat.sub_add_cancel him]
    rw [hTcard, hm'] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul

/-- For a finite `p`-group `H` (`p` prime), `H.indexPowSet p i` is nonempty iff
`i ≤ Nat.log p (Nat.card H)`. -/
theorem isPGroup_nonempty_indexPowSet_iff_le_log (hH : IsPGroup p H) :
    (indexPowSet p i H).Nonempty ↔ i ≤ Nat.log p (Nat.card H) :=
  (isPGroup_nonempty_indexPowSet_iff hH).trans
    (Nat.le_log_iff_pow_le (Fact.out : p.Prime).one_lt Nat.card_pos.ne').symm

/-- For a finite `p`-group `H` (`p` prime) and `p ^ i ≤ Nat.card H`,
`H.xSeries p i = sInf (H.indexPowSet p i)`. -/
theorem isPGroup_xSeries_eq_sInf_of_pow_le_card (hH : IsPGroup p H)
    (hi : p ^ i ≤ Nat.card H) : xSeries p i H = sInf (indexPowSet p i H) :=
  xSeries_eq_sInf_of_nonempty ((isPGroup_nonempty_indexPowSet_iff hH).mpr hi)

/-- For a finite `p`-group `H` (`p` prime) and `i ≤ Nat.log p (Nat.card H)`,
`H.xSeries p i = sInf (H.indexPowSet p i)`. -/
theorem isPGroup_xSeries_eq_sInf_of_le_log (hH : IsPGroup p H)
    (hi : i ≤ Nat.log p (Nat.card H)) : xSeries p i H = sInf (indexPowSet p i H) :=
  xSeries_eq_sInf_of_nonempty ((isPGroup_nonempty_indexPowSet_iff_le_log hH).mpr hi)

/-- For a finite `p`-group `H` (`p` prime) and `Nat.card H < p ^ i`, `H.xSeries p i = ⊥`. -/
theorem isPGroup_xSeries_eq_bot_of_card_lt_pow (hH : IsPGroup p H)
    (hi : Nat.card H < p ^ i) : xSeries p i H = ⊥ :=
  xSeries_eq_bot_of_not_nonempty (mt (isPGroup_nonempty_indexPowSet_iff hH).mp (not_le_of_gt hi))

/-- For a finite `p`-group `H` (`p` prime) and `Nat.log p (Nat.card H) < i`, `H.xSeries p i = ⊥`. -/
theorem isPGroup_xSeries_eq_bot_of_log_lt (hH : IsPGroup p H)
    (hi : Nat.log p (Nat.card H) < i) : xSeries p i H = ⊥ :=
  xSeries_eq_bot_of_not_nonempty
    (mt (isPGroup_nonempty_indexPowSet_iff_le_log hH).mp (not_le_of_gt hi))

end PGroupSeriesAPI

/-! ### 3. Characteristicity and Basic Properties of the $\mathcal{X}$-Series -/

section BasicProperties

/-- `(⊤ : Subgroup G).xSeries p i` is a characteristic subgroup of `G`. -/
instance top_xSeries_characteristic (p i : ℕ) {G : Type*} [Group G] :
    (xSeries p i (⊤ : Subgroup G)).Characteristic :=
  characteristic_iff_map_eq.mpr fun φ ↦ map_equiv_top_xSeries φ

/-- For any normal subgroup `H` of `G`, `H.xSeries p i` is normal in `G`. -/
instance xSeries_normal (p i : ℕ) {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    (xSeries p i H).Normal := by
  rw [← map_subtype_top_xSeries p i H]; infer_instance

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Intermediate subgroup chain in finite `p`-groups**: if `S ≤ H` has relative index
`p ^ (a + b)` in a finite `p`-group `H` (`p` prime), there exists `T` with `S ≤ T ≤ H`,
`T.relIndex H = p ^ a`, and `S.relIndex T = p ^ b`. -/
theorem isPGroup_exists_le_le_relIndex_eq_pow {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) {S : Subgroup G} (hSH : S ≤ H) {a b : ℕ}
    (hidx : S.relIndex H = p ^ (a + b)) :
    ∃ T : Subgroup G, S ≤ T ∧ T ≤ H ∧ T.relIndex H = p ^ a ∧ S.relIndex T = p ^ b := by
  have hp : p.Prime := Fact.out
  have : Finite S := Finite.Set.subset H hSH
  obtain ⟨s, hs⟩ := (hH.to_le hSH).exists_card_eq
  have hmul : p ^ (s + b) * p ^ a = Nat.card H := by
    calc p ^ (s + b) * p ^ a = p ^ s * p ^ (a + b) := by rw [pow_add, pow_add]; ring
      _ = Nat.card S * S.relIndex H := by rw [hs, hidx]
      _ = Nat.card H := card_mul_relIndex_of_le hSH
  obtain ⟨T, hTcard, hST, hTH⟩ := Sylow.exists_subgroup_card_pow_prime_le_le hp
    (hs ▸ pow_dvd_pow p (Nat.le_add_right s b)) ⟨p ^ a, hmul.symm⟩ hSH
  refine ⟨T, hST, hTH, ?_, ?_⟩
  · have hTH_mul := card_mul_relIndex_of_le hTH
    rw [hTcard] at hTH_mul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (hTH_mul.trans hmul.symm)
  · have hST_mul := card_mul_relIndex_of_le hST
    rw [hs, hTcard, pow_add] at hST_mul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hST_mul

/-- In a finite `p`-group `G` (`p` prime), `(⊤ : Subgroup G).xSeries p 1 = frattini G`. -/
theorem isPGroup_top_xSeries_one_eq_frattini [Finite G] (hG : IsPGroup p G) :
    xSeries p 1 (⊤ : Subgroup G) = frattini G := by
  rcases subsingleton_or_nontrivial G with _ | _
  · exact Subsingleton.elim _ _
  · obtain ⟨n, hn_pos, hcard⟩ := hG.nontrivial_iff_card.mp inferInstance
    have hpow : p ^ 1 ≤ Nat.card (⊤ : Subgroup G) :=
      (card_top (G := G)).symm ▸ hcard ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn_pos
    rw [(isPGroup_xSeries_eq_sInf_of_pow_le_card (hG.to_subgroup ⊤)) hpow, frattini, Order.radical]
    have hset : indexPowSet p 1 (⊤ : Subgroup G) = {M : Subgroup G | IsCoatom M} := by
      have : Group.IsNilpotent G := hG.isNilpotent
      ext M
      rw [mem_top_indexPowSet_iff, pow_one, Set.mem_ofPred_eq]
      exact ⟨fun hM ↦ isCoatom_of_index_prime (hM ▸ Fact.out),
        fun hM ↦ (hG.normal_and_index_eq_prime_of_isCoatom hM).2⟩
    rw [hset, sInf_eq_iInf]

/-- For a finite `p`-group `H` (`p` prime), `H.xSeries p 1 = H.frattiniSeries 1`. -/
theorem isPGroup_xSeries_one_eq_frattiniSeries_one {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) : xSeries p 1 H = frattiniSeries 1 H := by
  rw [← map_subtype_top_xSeries, (isPGroup_top_xSeries_one_eq_frattini hH), frattiniSeries_one]

private lemma xSeries_eq_sInf_image_indexPowSet_of_pos {j k : ℕ} {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : p ^ (k - j) ≤ Nat.card H) :
    xSeries p k H = sInf ((xSeries p j) '' (indexPowSet p (k - j) H)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨T₀, hT₀⟩ := (isPGroup_nonempty_indexPowSet_iff hH).mpr hk
  by_cases hpowk : p ^ k ≤ Nat.card H
  · rw [(isPGroup_xSeries_eq_sInf_of_pow_le_card hH) hpowk]
    have hcardT : ∀ {T : Subgroup G}, T ∈ indexPowSet p (k - j) H → p ^ j ≤ Nat.card T := by
      intro T hT
      have hmul := card_mul_relIndex_of_le hT.1
      rw [hT.2] at hmul
      have hle : p ^ j * p ^ (k - j) ≤ Nat.card T * p ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjk, hmul]; exact hpowk
      exact Nat.le_of_mul_le_mul_right hle (pow_pos hp.pos _)
    refine le_antisymm (le_sInf_iff.mpr ?_) (le_sInf_iff.mpr ?_)
    · rintro _ ⟨T, hT, rfl⟩
      have : Finite T := Finite.Set.subset H hT.1
      rw [(isPGroup_xSeries_eq_sInf_of_pow_le_card (hH.to_le hT.1)) (hcardT hT), le_sInf_iff]
      intro S hS
      refine sInf_le ⟨hS.1.trans hT.1, ?_⟩
      rw [← relIndex_mul_relIndex S T H hS.1 hT.1, hS.2, hT.2, ← pow_add, Nat.add_sub_of_le hjk]
    · intro S hS
      have hidx : S.relIndex H = p ^ ((k - j) + j) := (Nat.sub_add_cancel hjk).symm ▸ hS.2
      obtain ⟨T, hST, hTH, hTH_idx, hST_idx⟩ := (isPGroup_exists_le_le_relIndex_eq_pow hH) hS.1 hidx
      have hmem : xSeries p j T ∈ (xSeries p j) '' (indexPowSet p (k - j) H) :=
        ⟨T, ⟨hTH, hTH_idx⟩, rfl⟩
      exact (sInf_le hmem).trans (xSeries_le_of_mem_indexPowSet ⟨hST, hST_idx⟩)
  · push Not at hpowk
    rw [(isPGroup_xSeries_eq_bot_of_card_lt_pow hH) hpowk]
    refine (le_bot_iff.mp ?_).symm
    have hT₀_bot : xSeries p j T₀ = ⊥ := by
      rcases eq_or_ne T₀ ⊥ with rfl | hne
      · rw [← Nat.sub_add_cancel hj, bot_xSeries_succ]
      · have : Finite T₀ := Finite.Set.subset H hT₀.1
        refine (isPGroup_xSeries_eq_bot_of_card_lt_pow (hH.to_le hT₀.1)) ?_
        have hmul := card_mul_relIndex_of_le hT₀.1
        rw [hT₀.2] at hmul
        have hlt : Nat.card T₀ * p ^ (k - j) < p ^ j * p ^ (k - j) := by
          rw [hmul, ← pow_add, Nat.add_sub_of_le hjk]; exact hpowk
        exact (Nat.mul_lt_mul_right (pow_pos hp.pos _)).mp hlt
    have hbot_mem : (⊥ : Subgroup G) ∈ (xSeries p j) '' (indexPowSet p (k - j) H) :=
      ⟨T₀, hT₀, hT₀_bot⟩
    exact sInf_le hbot_mem

/-- **Transitivity of index-power intersections**: for a finite `p`-group `H` (`p` prime), `j ≤ k`,
and `p ^ (k - j) ≤ Nat.card H`, `xSeries p k H` equals
`sInf ((xSeries p j) '' H.indexPowSet p (k - j))`. -/
theorem isPGroup_xSeries_eq_sInf_image_indexPowSet {j k : ℕ} {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (hjk : j ≤ k) (hk : p ^ (k - j) ≤ Nat.card H) :
    xSeries p k H = sInf ((xSeries p j) '' (indexPowSet p (k - j) H)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.sub_zero] at hk ⊢
    rw [(isPGroup_xSeries_eq_sInf_of_pow_le_card hH) hk]
    congr 1; ext T; simp
  · exact xSeries_eq_sInf_image_indexPowSet_of_pos hH hj hjk hk

/-- Ambient-group specialization of `isPGroup_xSeries_eq_sInf_image_indexPowSet` for `1 ≤ j ≤ k`
and `k - j ≤ Nat.log p (Nat.card G)`. -/
theorem isPGroup_top_xSeries_eq_sInf_image_indexPowSet {j k : ℕ} [Finite G]
    (hG : IsPGroup p G) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k - j ≤ Nat.log p (Nat.card G)) :
    xSeries p k (⊤ : Subgroup G) =
      sInf ((xSeries p j) '' (indexPowSet p (k - j) (⊤ : Subgroup G))) := by
  have hpow : p ^ (k - j) ≤ Nat.card (⊤ : Subgroup G) :=
    (card_top (G := G)).symm ▸
      (Nat.le_log_iff_pow_le (Fact.out : p.Prime).one_lt Nat.card_pos.ne').mp hk
  exact xSeries_eq_sInf_image_indexPowSet_of_pos (hG.to_subgroup ⊤) hj hjk hpow

/-- The $\mathcal{X}$-series of a finite `p`-group `H` (`p` prime) is descending. -/
theorem isPGroup_xSeries_succ_le {H : Subgroup G} [Finite H] (hH : IsPGroup p H) (i : ℕ) :
    xSeries p (i + 1) H ≤ xSeries p i H := by
  by_cases hpow : p ^ i ≤ Nat.card H
  · have hpow' : p ^ ((i + 1) - 1) ≤ Nat.card H := by rwa [Nat.add_sub_cancel]
    rw [isPGroup_xSeries_eq_sInf_image_indexPowSet hH (Nat.le_add_left 1 i) hpow',
      Nat.add_sub_cancel,
      (isPGroup_xSeries_eq_sInf_of_pow_le_card hH) hpow]
    exact le_sInf fun T hT ↦ (sInf_le (Set.mem_image_of_mem _ hT)).trans (xSeries_le_self T)
  · push Not at hpow
    exact ((isPGroup_xSeries_eq_bot_of_card_lt_pow hH)
      (hpow.trans (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self i)))).trans_le
      bot_le

/-- The $\mathcal{X}$-series `i ↦ H.xSeries p i` of a finite `p`-group `H` (`p` prime) is antitone.
-/
theorem isPGroup_xSeries_antitone {H : Subgroup G} [Finite H] (hH : IsPGroup p H) :
    Antitone (fun i ↦ xSeries p i H) :=
  antitone_nat_of_succ_le (isPGroup_xSeries_succ_le hH)

private lemma frattiniSeries_one_eq_agemo_sup_commutator {K : Subgroup G} [Finite K]
    (hK : IsPGroup p K) : frattiniSeries 1 K = K.agemo p 1 ⊔ ⁅K, K⁆ := by
  rw [frattiniSeries_one, hK.frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup, map_agemo,
    _root_.commutator_def, map_commutator, ← MonoidHom.range_eq_map, K.range_subtype]

private lemma frattiniSeries_one_mono {L K : Subgroup G} [Finite K] (hK : IsPGroup p K)
    (hLK : L ≤ K) : frattiniSeries 1 L ≤ frattiniSeries 1 K := by
  have : Finite L := Finite.Set.subset K hLK
  rw [frattiniSeries_one_eq_agemo_sup_commutator (hK.to_le hLK),
    frattiniSeries_one_eq_agemo_sup_commutator hK]
  exact sup_le_sup (agemo_mono hLK) (commutator_mono hLK hLK)

/-- For a finite `p`-group `H` (`p` prime), `H.frattiniSeries i ≤ T` for all
`T ∈ H.indexPowSet p i`. -/
theorem isPGroup_frattiniSeries_le_of_mem_indexPowSet {i : ℕ} {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) : ∀ T ∈ indexPowSet p i H, frattiniSeries i H ≤ T := by
  induction i with
  | zero =>
    intro T hT; rw [indexPowSet_zero, Set.mem_singleton_iff] at hT; rw [frattiniSeries_zero, hT]
  | succ i ih =>
    intro T hT
    obtain ⟨K, hTK, hKH, hKH_idx, hTK_idx⟩ := (isPGroup_exists_le_le_relIndex_eq_pow hH) hT.1 hT.2
    have : Finite K := Finite.Set.subset H hKH
    have hcoatom : IsCoatom (T.subgroupOf K) :=
      isCoatom_of_index_prime (by rw [← relIndex, hTK_idx, pow_one]; exact Fact.out)
    calc frattiniSeries (i + 1) H
        = frattiniSeries 1 (frattiniSeries i H) := frattiniSeries_add i 1 H
      _ ≤ frattiniSeries 1 K := frattiniSeries_one_mono (hH.to_le hKH) (ih K ⟨hKH, hKH_idx⟩)
      _ ≤ (T.subgroupOf K).map K.subtype := map_mono (frattini_le_coatom hcoatom)
      _ = T := map_subgroupOf_eq_of_le hTK

/-- Ambient-group specialization of `isPGroup_frattiniSeries_le_of_mem_indexPowSet`. -/
theorem isPGroup_top_frattiniSeries_le_of_mem_indexPowSet {i : ℕ} [Finite G]
    (hG : IsPGroup p G) :
    ∀ T ∈ indexPowSet p i (⊤ : Subgroup G), frattiniSeries i (⊤ : Subgroup G) ≤ T :=
  (isPGroup_frattiniSeries_le_of_mem_indexPowSet (hG.to_subgroup ⊤))

/-- For a finite `p`-group `H` (`p` prime) and every `i : ℕ`, `H.frattiniSeries i ≤ H.xSeries p i`.
-/
theorem isPGroup_frattiniSeries_le_xSeries {H : Subgroup G} [Finite H] (hH : IsPGroup p H)
    (i : ℕ) : frattiniSeries i H ≤ xSeries p i H := by
  by_cases hne : (indexPowSet p i H).Nonempty
  · rw [xSeries_eq_sInf_of_nonempty hne]
    exact le_sInf fun T hT ↦ (isPGroup_frattiniSeries_le_of_mem_indexPowSet hH) T hT
  · obtain ⟨m, hm⟩ := hH.exists_card_eq
    have him : m ≤ i := le_of_not_gt fun hlt ↦
      hne ((isPGroup_nonempty_indexPowSet_iff hH).mpr
        (hm ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt.le))
    have hbot_mem : (⊥ : Subgroup G) ∈ indexPowSet p m H :=
      ⟨bot_le, by rw [relIndex, bot_subgroupOf, index_bot, hm]⟩
    have hbot : frattiniSeries m H = ⊥ :=
      le_bot_iff.mp ((isPGroup_frattiniSeries_le_of_mem_indexPowSet hH) ⊥ hbot_mem)
    rw [(Nat.add_sub_of_le him).symm, frattiniSeries_add, hbot]
    exact (frattiniSeries_le_self (i - m) ⊥).trans bot_le

/-- If `G` is a finite `p`-group (`p` prime) and `N` is a normal subgroup of `G` contained in
`(⊤ : Subgroup G).xSeries p i`, then `(⊤ : Subgroup (G ⧸ N)).xSeries p i` equals the image of
`(⊤ : Subgroup G).xSeries p i` in `G ⧸ N`. -/
theorem isPGroup_top_xSeries_quotient_eq_map_of_le [Finite G] (hG : IsPGroup p G)
    {N : Subgroup G} [N.Normal] {i : ℕ} (hN : N ≤ xSeries p i (⊤ : Subgroup G)) :
    xSeries p i (⊤ : Subgroup (G ⧸ N)) =
      (xSeries p i (⊤ : Subgroup G)).map (QuotientGroup.mk' N) := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hQ : IsPGroup p (G ⧸ N) := hG.to_quotient N
  by_cases hne : (indexPowSet p i (⊤ : Subgroup G)).Nonempty
  · have hNK : ∀ {K : Subgroup G}, K ∈ indexPowSet p i (⊤ : Subgroup G) → N ≤ K :=
      fun hK ↦ hN.trans (xSeries_le_of_mem_indexPowSet hK)
    have himg : indexPowSet p i (⊤ : Subgroup (G ⧸ N)) =
        (Subgroup.map π) '' (indexPowSet p i (⊤ : Subgroup G)) := by
      ext L
      simp only [mem_top_indexPowSet_iff, Set.mem_image]
      refine ⟨fun hL ↦ ⟨L.comap π, (L.index_comap_of_surjective hsurj).trans hL,
        map_comap_eq_self_of_surjective hsurj L⟩, ?_⟩
      rintro ⟨K, hK, rfl⟩
      have hcomap : (K.map π).comap π = K := by
        rw [comap_map_eq, QuotientGroup.ker_mk',
          sup_eq_left.mpr (hNK (mem_top_indexPowSet_iff.mpr hK))]
      rw [← (K.map π).index_comap_of_surjective hsurj, hcomap, hK]
    rw [xSeries_eq_sInf_of_nonempty hne, xSeries_eq_sInf_of_nonempty (himg ▸ hne.image _), himg]
    refine le_antisymm ?_ (le_sInf fun _ ⟨K, hK, hKL⟩ ↦ hKL ▸ map_mono (sInf_le hK))
    intro q hq
    obtain ⟨g, rfl⟩ := hsurj q
    refine mem_map_of_mem π (mem_sInf.mpr fun K hK ↦ ?_)
    have hcomap : g ∈ (K.map π).comap π := sInf_le (Set.mem_image_of_mem (Subgroup.map π) hK) hq
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hNK hK)] at hcomap
  · have hltG : Nat.card G < p ^ i := by
      simpa [card_top] using
        not_le.mp (mt (isPGroup_nonempty_indexPowSet_iff (hG.to_subgroup ⊤)).mpr hne)
    have hltQ : Nat.card (⊤ : Subgroup (G ⧸ N)) < p ^ i :=
      (card_top (G := G ⧸ N)).symm ▸ (Nat.le_of_dvd Nat.card_pos
        ⟨Nat.card N, N.card_eq_card_quotient_mul_card_subgroup⟩).trans_lt hltG
    rw [xSeries_eq_bot_of_not_nonempty hne,
      isPGroup_xSeries_eq_bot_of_card_lt_pow (hQ.to_subgroup ⊤) hltQ, Subgroup.map_bot]

end BasicProperties

/-! ### 4. Quaternion Stabilization and the Order-16 Quotient Counterexample -/

section RemarkFirstRemark

private lemma isPGroup_two_quaternionGroup_two : IsPGroup 2 (QuaternionGroup 2) :=
  IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)

private lemma eq_a_two_of_sq_eq_one_quaternionGroup_two {x : QuaternionGroup 2}
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) : x = QuaternionGroup.a 2 := by
  revert hx2 hx1; rcases x with i | i <;> fin_cases i <;> decide

/-- In $Q_8$ (`QuaternionGroup 2`), $\mathcal{X}_1(Q_8) = \mathcal{X}_2(Q_8)$. -/
theorem top_xSeries_two_one_eq_two_two_quaternionGroup_two :
    xSeries 2 1 (⊤ : Subgroup (QuaternionGroup 2)) =
      xSeries 2 2 (⊤ : Subgroup (QuaternionGroup 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ := isPGroup_two_quaternionGroup_two
  refine le_antisymm ?_ ((isPGroup_xSeries_succ_le (hQ.to_subgroup ⊤)) 1)
  rw [(isPGroup_top_xSeries_one_eq_frattini hQ),
    PaperLib.Subgroup.frattini_quaternionGroup_two_eq_center,
    PaperLib.Subgroup.center_quaternionGroup_two_eq]
  have hpow : 2 ^ 2 ≤ Nat.card (⊤ : Subgroup (QuaternionGroup 2)) := by
    rw [card_top, Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num
  rw [(isPGroup_xSeries_eq_sInf_of_pow_le_card (hQ.to_subgroup ⊤)) hpow]
  refine le_sInf fun T hT ↦ zpowers_le.mpr ?_
  have hmul := T.card_mul_index
  rw [mem_top_indexPowSet_iff.mp hT, Nat.card_eq_fintype_card (α := QuaternionGroup 2),
    QuaternionGroup.card] at hmul
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := T) 2 (by omega)
  have hg2 : (g : QuaternionGroup 2) ^ 2 = 1 := congrArg Subtype.val (hg ▸ pow_orderOf_eq_one g)
  have hg1 : (g : QuaternionGroup 2) ≠ 1 := fun h1 ↦ by
    have hg_eq : g = 1 := Subtype.ext h1; rw [hg_eq, orderOf_one] at hg; omega
  exact eq_a_two_of_sq_eq_one_quaternionGroup_two hg2 hg1 ▸ g.2

/-- In `QuaternionGroup 2`, `(⊤ : Subgroup (QuaternionGroup 2)).xSeries 2 2 ≠ ⊥`. -/
theorem top_xSeries_two_two_quaternionGroup_two_ne_bot :
    xSeries 2 2 (⊤ : Subgroup (QuaternionGroup 2)) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← top_xSeries_two_one_eq_two_two_quaternionGroup_two,
    (isPGroup_top_xSeries_one_eq_frattini isPGroup_two_quaternionGroup_two),
    PaperLib.Subgroup.frattini_quaternionGroup_two_eq_center]
  exact PaperLib.Subgroup.center_quaternionGroup_two_ne_bot

/-- For any normal subgroup `N` of a finite `p`-group `G` (`p` prime),
`(⊤ : Subgroup (G ⧸ N)).xSeries p 1 = ((⊤ : Subgroup G).xSeries p 1).map (QuotientGroup.mk' N)`. -/
theorem isPGroup_top_xSeries_one_quotient_eq_map {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) (N : Subgroup G) [N.Normal] :
    xSeries p 1 (⊤ : Subgroup (G ⧸ N)) =
      (xSeries p 1 (⊤ : Subgroup G)).map (QuotientGroup.mk' N) := by
  rw [isPGroup_top_xSeries_one_eq_frattini (hG.to_quotient N),
    isPGroup_top_xSeries_one_eq_frattini hG,
    hG.map_frattini_eq_of_surjective (QuotientGroup.mk'_surjective N)]

/-- The inversion action `C₄ →* MulAut C₄` on `Multiplicative (ZMod 4)` (`ofAdd 1` inverts). -/
@[expose] def remarkSemidirectAction :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) where
  toFun y :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((1 + 2 * y.toAdd) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((1 + 2 * y.toAdd) * x.toAdd)
      left_inv := by intro x; revert x y; decide
      right_inv := by intro x; revert x y; decide
      map_mul' := by intro x₁ x₂; revert x₁ x₂ y; decide }
  map_one' := by ext x; revert x; decide
  map_mul' := by intro y₁ y₂; ext x; revert x y₁ y₂; decide

@[simp]
theorem remarkSemidirectAction_apply (y x : Multiplicative (ZMod 4)) :
    remarkSemidirectAction y x = Multiplicative.ofAdd ((1 + 2 * y.toAdd) * x.toAdd) := by rfl

/-- The order-$16$ group $\mathcal{G} = C_4 \rtimes C_4$ ($\langle a, b \mid a^4 = b^4 = 1,\,
a^b = a^{-1} \rangle$). -/
abbrev remarkSemidirectC4 : Type :=
  SemidirectProduct (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) remarkSemidirectAction

/-- Finite-type instance on `remarkSemidirectC4` transferred from `ZMod 4 × ZMod 4`. -/
instance instFintypeRemarkSemidirectC4 : Fintype remarkSemidirectC4 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- First generator $a = (1, 0)$ of `remarkSemidirectC4`. -/
@[expose] def remarkGenA : remarkSemidirectC4 := SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- Second generator $b = (0, 1)$ of `remarkSemidirectC4`. -/
@[expose] def remarkGenB : remarkSemidirectC4 := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The central subgroup $N = \langle a^2 b^2 \rangle$ of order $2$ in `remarkSemidirectC4`. -/
def remarkCentralSubgroup : Subgroup remarkSemidirectC4 := zpowers (remarkGenA ^ 2 * remarkGenB ^ 2)

/-- `remarkSemidirectC4` has cardinality $16$. -/
theorem natCard_remarkSemidirectC4 : Nat.card remarkSemidirectC4 = 16 := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `remarkSemidirectC4` is a $2$-group. -/
theorem isPGroup_two_remarkSemidirectC4 : IsPGroup 2 remarkSemidirectC4 :=
  IsPGroup.of_card (n := 4) natCard_remarkSemidirectC4

/-- `remarkCentralSubgroup` lies in the center of `remarkSemidirectC4`. -/
theorem remarkCentralSubgroup_le_center :
    remarkCentralSubgroup ≤ center remarkSemidirectC4 :=
  zpowers_le.mpr (mem_center_iff.mpr (by decide))

/-- `remarkCentralSubgroup` is normal in `remarkSemidirectC4`. -/
instance instNormalRemarkCentralSubgroup : remarkCentralSubgroup.Normal :=
  normal_of_le_center remarkCentralSubgroup_le_center

/-- `remarkCentralSubgroup` has cardinality $2$. -/
theorem natCard_remarkCentralSubgroup : Nat.card remarkCentralSubgroup = 2 := by
  rw [remarkCentralSubgroup, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

private def remarkLeftToQuaternion : Multiplicative (ZMod 4) →* QuaternionGroup 2 where
  toFun x := QuaternionGroup.a x.toAdd
  map_one' := rfl
  map_mul' x y := by rw [toAdd_mul, QuaternionGroup.a_mul_a]

private def remarkRightToQuaternion : Multiplicative (ZMod 4) →* QuaternionGroup 2 where
  toFun y := match y.toAdd with
    | 0 => QuaternionGroup.a 0 | 1 => QuaternionGroup.xa 0
    | 2 => QuaternionGroup.a 2 | 3 => QuaternionGroup.xa 2
  map_one' := rfl
  map_mul' := by decide

private def remarkToQuaternionHom : remarkSemidirectC4 →* QuaternionGroup 2 :=
  SemidirectProduct.lift remarkLeftToQuaternion remarkRightToQuaternion
    (by intro y; ext x; revert x y; decide)

private lemma remarkToQuaternionHom_surjective : Function.Surjective remarkToQuaternionHom := by
  rintro (i | i)
  · exact ⟨SemidirectProduct.inl (Multiplicative.ofAdd i), by fin_cases i <;> decide⟩
  · exact ⟨SemidirectProduct.inl (Multiplicative.ofAdd (-i)) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1), by fin_cases i <;> decide⟩

private lemma ker_remarkToQuaternionHom : remarkToQuaternionHom.ker = remarkCentralSubgroup := by
  have hle : remarkCentralSubgroup ≤ remarkToQuaternionHom.ker := zpowers_le.mpr (by decide)
  have hrange : Nat.card remarkToQuaternionHom.range = 8 := by
    rw [MonoidHom.range_eq_top.mpr remarkToQuaternionHom_surjective, card_top,
      Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hmul := remarkToQuaternionHom.ker.card_mul_index
  rw [index_ker, hrange, natCard_remarkSemidirectC4] at hmul
  exact (eq_of_le_of_card_ge hle (by rw [natCard_remarkCentralSubgroup]; omega)).symm

/-- Explicit multiplicative isomorphism `(remarkSemidirectC4 ⧸ remarkCentralSubgroup) ≃* Q₈`. -/
noncomputable def remarkQuotientMulEquivQuaternion :
    (remarkSemidirectC4 ⧸ remarkCentralSubgroup) ≃* QuaternionGroup 2 :=
  (QuotientGroup.quotientMulEquivOfEq ker_remarkToQuaternionHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective remarkToQuaternionHom
      remarkToQuaternionHom_surjective)

/-- `(remarkSemidirectC4 ⧸ remarkCentralSubgroup)` is isomorphic to `QuaternionGroup 2`. -/
theorem nonempty_quotient_remarkCentralSubgroup_mulEquiv_quaternionGroup_two :
    Nonempty ((remarkSemidirectC4 ⧸ remarkCentralSubgroup) ≃* QuaternionGroup 2) :=
  ⟨remarkQuotientMulEquivQuaternion⟩

/-- In $\mathcal{G} = C_4 \rtimes C_4$, $\mathcal{X}_2(\mathcal{G}) = \bot$. -/
theorem top_xSeries_two_two_remarkSemidirectC4 :
    xSeries 2 2 (⊤ : Subgroup remarkSemidirectC4) = ⊥ := by
  let f₁ : Multiplicative (ZMod 4) →* remarkSemidirectC4 := SemidirectProduct.inl
  let f₂ : Multiplicative (ZMod 4) →* remarkSemidirectC4 := SemidirectProduct.inr
  let H₁ : Subgroup remarkSemidirectC4 := (⊤ : Subgroup (Multiplicative (ZMod 4))).map f₁
  let H₂ : Subgroup remarkSemidirectC4 := (⊤ : Subgroup (Multiplicative (ZMod 4))).map f₂
  have hH₁ : H₁ ∈ indexPowSet 2 2 (⊤ : Subgroup remarkSemidirectC4) := by
    have hcard : Nat.card H₁ = 4 := by
      rw [card_map_of_injective SemidirectProduct.inl_injective, card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hmul := H₁.card_mul_index; rw [hcard, natCard_remarkSemidirectC4] at hmul
    exact mem_top_indexPowSet_iff.mpr (by omega)
  have hH₂ : H₂ ∈ indexPowSet 2 2 (⊤ : Subgroup remarkSemidirectC4) := by
    have hcard : Nat.card H₂ = 4 := by
      rw [card_map_of_injective SemidirectProduct.inr_injective, card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hmul := H₂.card_mul_index; rw [hcard, natCard_remarkSemidirectC4] at hmul
    exact mem_top_indexPowSet_iff.mpr (by omega)
  have hinf : H₁ ⊓ H₂ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨a, -, rfl⟩, ⟨b, -, hb⟩⟩
    have ha1 : a = 1 := by simpa [f₁, f₂] using (congrArg SemidirectProduct.left hb).symm
    exact ha1 ▸ mem_bot.mpr (map_one _)
  exact le_bot_iff.mp
    ((le_inf (xSeries_le_of_mem_indexPowSet hH₁) (xSeries_le_of_mem_indexPowSet hH₂)).trans_eq hinf)

/-- Counterexample to unconditional quotient compatibility at $i = 2$: for
$\mathcal{G} = C_4 \rtimes C_4$ and $N = \langle a^2 b^2 \rangle$,
$\mathcal{X}_2(\mathcal{G} / N) \neq \mathcal{X}_2(\mathcal{G}) N / N$. -/
theorem top_xSeries_two_two_quotient_remarkCentralSubgroup_ne_map :
    xSeries 2 2 (⊤ : Subgroup (remarkSemidirectC4 ⧸ remarkCentralSubgroup)) ≠
      (xSeries 2 2 (⊤ : Subgroup remarkSemidirectC4)).map
        (QuotientGroup.mk' remarkCentralSubgroup) := by
  rw [top_xSeries_two_two_remarkSemidirectC4, Subgroup.map_bot]
  intro hbot
  have hQ := map_equiv_top_xSeries (p := 2) (i := 2) remarkQuotientMulEquivQuaternion
  rw [hbot, Subgroup.map_bot] at hQ
  exact top_xSeries_two_two_quaternionGroup_two_ne_bot hQ.symm

end RemarkFirstRemark

/-! ### 5. Section 3 Good Series Predicates and Intersection Series -/

section GoodSeries

/-- Degree-indexed good-backing-series predicate for a polymorphic family `B K i ≤ K`. -/
def IsGoodBackingSeries.{u} (p : ℕ) (B : ∀ (K : Type u) [Group K], ℕ → Subgroup K) : Prop :=
  (∀ (K : Type u) [Group K] [Finite K], IsPGroup p K →
    (∀ i : ℕ, 1 ≤ i → (B K i).Normal) ∧ (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → B K j ≤ B K i)) ∧
  (∀ {H K : Type u} [Group H] [Group K] [Finite H] [Finite K], IsPGroup p H → IsPGroup p K →
    ∀ (f : H →* K), Function.Injective f → ∀ i : ℕ, 1 ≤ i → (B H i).map f ≤ B K i) ∧
  (∀ (H K : Type u) [Group H] [Group K] [Finite H] [Finite K],
    IsPGroup p H → IsPGroup p K → ∀ i : ℕ, 1 ≤ i → B (H × K) i = (B H i).prod (B K i)) ∧
  (∀ (C : Type u) [Group C] [Finite C] (n : ℕ), IsPGroup p C → IsCyclic C → 1 ≤ n →
    Nat.card C = p ^ n → (⊤ : Subgroup C).ohm p 1 ≤ B C n)

/-- Definitional unfolding of `IsGoodBackingSeries`. -/
theorem isGoodBackingSeries_def.{u} (p : ℕ) (B : ∀ (K : Type u) [Group K], ℕ → Subgroup K) :
    IsGoodBackingSeries.{u} p B ↔
      (∀ (K : Type u) [Group K] [Finite K], IsPGroup p K →
        (∀ i : ℕ, 1 ≤ i → (B K i).Normal) ∧ (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → B K j ≤ B K i)) ∧
      (∀ {H K : Type u} [Group H] [Group K] [Finite H] [Finite K], IsPGroup p H → IsPGroup p K →
        ∀ (f : H →* K), Function.Injective f → ∀ i : ℕ, 1 ≤ i → (B H i).map f ≤ B K i) ∧
      (∀ (H K : Type u) [Group H] [Group K] [Finite H] [Finite K],
        IsPGroup p H → IsPGroup p K → ∀ i : ℕ, 1 ≤ i → B (H × K) i = (B H i).prod (B K i)) ∧
      (∀ (C : Type u) [Group C] [Finite C] (n : ℕ), IsPGroup p C → IsCyclic C → 1 ≤ n →
        Nat.card C = p ^ n → (⊤ : Subgroup C).ohm p 1 ≤ B C n) := by rfl

/-- Literal good-backing-series predicate matching `(⊤).ohm p 1 ≤ B C 1` on cyclic `p`-groups. -/
def IsLiteralGoodBackingSeries.{u} (p : ℕ) (B : ∀ (K : Type u) [Group K], ℕ → Subgroup K) : Prop :=
  (∀ (K : Type u) [Group K] [Finite K], IsPGroup p K →
    (∀ i : ℕ, 1 ≤ i → (B K i).Normal) ∧ (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → B K j ≤ B K i)) ∧
  (∀ {H K : Type u} [Group H] [Group K] [Finite H] [Finite K], IsPGroup p H → IsPGroup p K →
    ∀ (f : H →* K), Function.Injective f → ∀ i : ℕ, 1 ≤ i → (B H i).map f ≤ B K i) ∧
  (∀ (H K : Type u) [Group H] [Group K] [Finite H] [Finite K],
    IsPGroup p H → IsPGroup p K → ∀ i : ℕ, 1 ≤ i → B (H × K) i = (B H i).prod (B K i)) ∧
  (∀ (C : Type u) [Group C] [Finite C],
    IsPGroup p C → IsCyclic C → (⊤ : Subgroup C).ohm p 1 ≤ B C 1)

/-- Definitional unfolding of `IsLiteralGoodBackingSeries`. -/
theorem isLiteralGoodBackingSeries_def.{u} (p : ℕ) (B : ∀ (K : Type u) [Group K], ℕ → Subgroup K) :
    IsLiteralGoodBackingSeries.{u} p B ↔
      (∀ (K : Type u) [Group K] [Finite K], IsPGroup p K →
        (∀ i : ℕ, 1 ≤ i → (B K i).Normal) ∧ (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → B K j ≤ B K i)) ∧
      (∀ {H K : Type u} [Group H] [Group K] [Finite H] [Finite K], IsPGroup p H → IsPGroup p K →
        ∀ (f : H →* K), Function.Injective f → ∀ i : ℕ, 1 ≤ i → (B H i).map f ≤ B K i) ∧
      (∀ (H K : Type u) [Group H] [Group K] [Finite H] [Finite K],
        IsPGroup p H → IsPGroup p K → ∀ i : ℕ, 1 ≤ i → B (H × K) i = (B H i).prod (B K i)) ∧
      (∀ (C : Type u) [Group C] [Finite C],
        IsPGroup p C → IsCyclic C → (⊤ : Subgroup C).ohm p 1 ≤ B C 1) := by rfl

/-- Every `IsGoodBackingSeries` for prime `p` is a `IsLiteralGoodBackingSeries`.
-/
theorem IsGoodBackingSeries.isLiteralGoodBackingSeries.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B) :
    IsLiteralGoodBackingSeries.{u} p B := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, fun C _ _ hC hcyc ↦ ?_⟩
  obtain ⟨n, hcard⟩ := hC.exists_card_eq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton C := Finite.card_le_one_iff_subsingleton.mp (by simp [hcard])
    exact ohm_le_iff.mpr fun x _ _ ↦ Subsingleton.elim x 1 ▸ (B C 1).one_mem
  · exact (hB.2.2.2 C n hC hcyc hn hcard).trans ((hB.1 C hC).2 le_rfl hn)

/-- The good series `H.goodSeries p B i` ($\mathcal{W}_i(H) = \mathcal{X}_i(H) \cap
\mathcal{B}_i(H)$) associated to `B`. -/
noncomputable def goodSeries.{u} (p : ℕ) (B : ∀ (K : Type u) [Group K], ℕ → Subgroup K) (i : ℕ)
    {G : Type u} [Group G] (H : Subgroup G) : Subgroup G :=
  xSeries p i H ⊓ (B ↥H i).map H.subtype

/-- Definitional unfolding of `goodSeries`. -/
theorem goodSeries_def.{u} (p : ℕ) (B : ∀ (K : Type u) [Group K], ℕ → Subgroup K) (i : ℕ)
    {G : Type u} [Group G] (H : Subgroup G) :
    goodSeries p B i H = xSeries p i H ⊓ (B ↥H i).map H.subtype := by rfl

/-- Every term `H.goodSeries p B i` is contained in `H.xSeries p i`. -/
theorem goodSeries_le_xSeries.{u} {p : ℕ} {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} {i : ℕ}
    {G : Type u} [Group G] (H : Subgroup G) : goodSeries p B i H ≤ xSeries p i H := inf_le_left

/-- Every term `H.goodSeries p B i` is contained in `H`. -/
theorem goodSeries_le_self.{u} {p : ℕ} {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} {i : ℕ}
    {G : Type u} [Group G] (H : Subgroup G) : goodSeries p B i H ≤ H :=
  (goodSeries_le_xSeries H).trans (xSeries_le_self H)

/-- On the ambient finite `p`-group `G`, `(⊤ : Subgroup G).goodSeries p B i` equals
`(⊤ : Subgroup G).xSeries p i ⊓ B G i` whenever `B` is functorial under injective homomorphisms on
finite `p`-groups at `1 ≤ i`. -/
theorem top_goodSeries_eq.{u} {p : ℕ} {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K}
    (hmap : ∀ {H K : Type u} [Group H] [Group K] [Finite H] [Finite K], IsPGroup p H →
      IsPGroup p K → ∀ (f : H →* K), Function.Injective f → ∀ i : ℕ, 1 ≤ i → (B H i).map f ≤ B K i)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {i : ℕ} (hi : 1 ≤ i) :
    goodSeries p B i (⊤ : Subgroup G) = xSeries p i (⊤ : Subgroup G) ⊓ B G i := by
  rw [goodSeries_def]; congr 1
  let e : ↥(⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have htop : IsPGroup p ↥(⊤ : Subgroup G) := hG.to_subgroup ⊤
  refine le_antisymm (hmap htop hG e.toMonoidHom e.injective i hi) ?_
  calc B G i = ((B G i).map e.symm.toMonoidHom).map e.toMonoidHom := by simp [map_map]
    _ ≤ (B ↥(⊤ : Subgroup G) i).map (⊤ : Subgroup G).subtype :=
      map_mono (hmap hG htop e.symm.toMonoidHom e.symm.injective i hi)

/-- Specialization of `top_goodSeries_eq` to a `IsGoodBackingSeries`. -/
theorem IsGoodBackingSeries.top_goodSeries_eq.{u} {p : ℕ}
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {i : ℕ} (hi : 1 ≤ i) :
    goodSeries p B i (⊤ : Subgroup G) = xSeries p i (⊤ : Subgroup G) ⊓ B G i :=
  Papers.arxiv_2212_02217.top_goodSeries_eq hB.2.1 hG hi

end GoodSeries

end Papers.arxiv_2212_02217

end
