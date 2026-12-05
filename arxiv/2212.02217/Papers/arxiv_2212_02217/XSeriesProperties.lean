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
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import Papers.arxiv_2212_02217.Defs

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.WreathProduct.Kaloujnine
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Subgroup Monotonicity, Direct Products, Abelian Identifications, and Lower Central Bounds

This module formalizes Section 2 (together with the introductory normal-complement converse) of
Stefanos Aivazidis and Maria Loukaki, *The $\mathcal{X}$-series of a $p$-group and complements of
abelian subgroups* (`arXiv:2212.02217v1`, *Results in Mathematics* 78, 161, 2023), in Lean with
standard axioms: subgroup monotonicity, iterated subadditivity and elementary abelian successive
quotients, double inclusions and local complements for complemented normal subgroups, direct and
finite indexed product compatibility, coincidence with the iterated Frattini and agemo series on
abelian $p$-groups, cyclic complementation criteria, optimal lower-central-series bounds via
iterated cyclic wreath products, and the $2$-group Frattini commutator bound with its odd-prime
counterexample on $C_p \wr C_p$.

## Main declarations

- **Monotonicity & quotients**: `map_xSeries_of_injective`, `isPGroup_xSeries_mono`,
  `isPGroup_xSeries_le_top_xSeries`, `isPGroup_map_xSeries_le`, `isPGroup_xSeries_xSeries_le`,
  `xSeries_succ_subgroupOf_normal`, `isPGroup_isElemAbelian_quotient_xSeries`.
- **Complements & products**: `isPGroup_xSeries_sup_le_top_xSeries_and_le_sup`,
  `isPGroup_xSeries_eq_top_xSeries_inf_of_isComplement'`,
  `isPGroup_inf_top_xSeries_eq_of_exists_normal_isComplement'`,
  `isPGroup_inf_xSeries_eq_of_isLocalComplement`, `isPGroup_top_xSeries_prod`,
  `isPGroup_isLocalComplement_inf_top_xSeries_of_isComplement'`, `isPGroup_top_xSeries_pi`.
- **Abelian, cyclic, lower-central & $2$-groups**:
  `isPGroup_xSeries_eq_agemo_of_isMulCommutative`,
  `isPGroup_frattiniSeries_eq_agemo_of_isMulCommutative`,
  `isPGroup_cyclic_complement_xSeries_tfae`,
  `isPGroup_xSeries_xSeries_eq_add_of_isMulCommutative`,
  `isPGroup_lowerCentralSeries_pow_pred_le_top_xSeries`,
  `top_xSeries_iteratedCyclicWreath_eq_bot`,
  `isPGroup_commutator_top_frattini_le_top_xSeries_two`,
  `exists_isPGroup_not_commutator_top_frattini_le_top_xSeries_two`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{Thm:converse}` (lines 251–257): `isPGroup_inf_top_xSeries_eq_of_isComplement'`,
  `isPGroup_inf_top_xSeries_eq_of_exists_normal_isComplement'`,
  `isPGroup_inf_xSeries_eq_of_isLocalComplement`,
  `isPGroup_inf_xSeries_eq_of_exists_normal_isLocalComplement`.
- `\label{Prop:SubgMonotone}` (lines 439–463): `isPGroup_xSeries_mono`,
  `isPGroup_xSeries_le_top_xSeries`, `map_xSeries_of_injective`,
  `map_top_xSeries_of_injective`, `isPGroup_map_xSeries_le`,
  `isPGroup_map_top_xSeries_le_top_xSeries`.
- `\label{Lem:LikeLCS}` (lines 471–500): `isPGroup_xSeries_xSeries_le`,
  `isPGroup_top_xSeries_xSeries_le`, `xSeries_succ_subgroupOf_normal`,
  `isPGroup_isElemAbelian_quotient_xSeries`, `isPGroup_isElemAbelian_quotient_top_xSeries`.
- `\label{Thm:DoubleInclusion}` (lines 505–572) and `\label{Cor:IntersectionX}` (lines 576–599):
  `isPGroup_top_xSeries_le_sup_xSeries_of_isComplement'`,
  `isPGroup_xSeries_sup_le_top_xSeries_and_le_sup`,
  `isPGroup_xSeries_eq_top_xSeries_inf_of_isComplement'`,
  `isPGroup_isLocalComplement_inf_top_xSeries_of_isComplement'`,
  `isPGroup_isComplement'_subgroupOf_top_xSeries_of_isComplement'`.
- `\label{Thm:DirectProd}` (lines 608–645): `isPGroup_top_xSeries_prod`, `isPGroup_xSeries_prod`,
  `isPGroup_top_xSeries_pi`.
- `\label{prop:abelian}` (lines 649–689):
  `isPGroup_frattiniSeries_eq_agemo_of_isMulCommutative`,
  `isPGroup_xSeries_eq_agemo_of_isMulCommutative`,
  `isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative`,
  `isPGroup_xSeries_xSeries_eq_add_of_isMulCommutative`.
- `\label{Prop:CyclicCase}` (lines 692–749): `isPGroup_cyclic_complement_xSeries_tfae`,
  `isPGroup_exists_isComplement'_iff_inf_top_xSeries_eq_bot_of_isCyclic`,
  `isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_isCyclic`,
  `isPGroup_inf_top_xSeries_eq_bot_iff_forall_inf_top_xSeries_eq_of_isCyclic`.
- `\label{Prop:GammaInX}` (lines 756–832):
  `isPGroup_lowerCentralSeries_pow_pred_le_top_xSeries`, `isPGroup_iteratedCyclicWreath`,
  `top_xSeries_iteratedCyclicWreath_eq_bot`,
  `not_lowerCentralSeries_le_top_xSeries_iteratedCyclicWreath`,
  `exists_isPGroup_top_xSeries_eq_bot_and_lowerCentralSeries_ne_bot`.
- `\label{Cor:2groups}` and odd-prime failure (lines 834–889):
  `commutator_top_agemo_two_one_le`, `isPGroup_commutator_top_frattini_le_top_xSeries_two`,
  `not_commutator_top_frattini_le_top_xSeries_two_iteratedCyclicWreath`,
  `not_frattini_le_center_iteratedCyclicWreath_two`,
  `exists_isPGroup_not_commutator_top_frattini_le_top_xSeries_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02217

open Subgroup
open scoped IsMulCommutative Pointwise commutatorElement

/-! ### 1. Injective Functoriality and Subgroup Monotonicity -/

section SubgMonotone

private lemma card_mul_relIndex_eq_card {G : Type*} [Group G] {S H : Subgroup G} (hSH : S ≤ H) :
    Nat.card S * S.relIndex H = Nat.card H := by
  rw [← Nat.card_congr (subgroupOfEquivOfLe hSH).toEquiv, relIndex, card_mul_index]

/-- Injective group homomorphisms commute with `xSeries` on every subgroup `H`. -/
theorem map_xSeries_of_injective {p i : ℕ} {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    {f : G →* G'} (hf : Function.Injective f) :
    (xSeries p i H).map f = xSeries p i (H.map f) := by
  let e : ↥H ≃* ↥(H.map f) := H.equivMapOfInjective f hf
  have hcomp : f.comp H.subtype = (H.map f).subtype.comp e.toMonoidHom := by ext; rfl
  rw [← map_subtype_top_xSeries p i H, map_map, hcomp, ← map_map, map_equiv_top_xSeries,
    map_subtype_top_xSeries]

/-- An injective homomorphism `f : G →* G'` maps `xSeries p i (⊤ : Subgroup G)` onto
`xSeries p i f.range`. -/
theorem map_top_xSeries_of_injective {p i : ℕ} {G G' : Type*} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Injective f) :
    (xSeries p i (⊤ : Subgroup G)).map f = xSeries p i f.range := by
  rw [map_xSeries_of_injective ⊤ hf, ← MonoidHom.range_eq_map]

variable {p : ℕ} [Fact p.Prime]

/-- **Subgroup monotonicity of the $\mathcal{X}$-series**: if `M ≤ H` are subgroups of `G` and `H`
is a finite `p`-group (`p` prime), then `xSeries p i M ≤ xSeries p i H` for every `i : ℕ`. -/
theorem isPGroup_xSeries_mono {G : Type*} [Group G] {M H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (hMH : M ≤ H) (i : ℕ) : xSeries p i M ≤ xSeries p i H := by
  have hp : p.Prime := Fact.out
  have : Finite M := Finite.Set.subset H hMH
  have hM : IsPGroup p M := hH.to_le hMH
  by_cases hcard : p ^ i ≤ Nat.card M
  · rw [isPGroup_xSeries_eq_sInf_of_pow_le_card hH (hcard.trans (card_le_of_le hMH))]
    refine le_sInf fun K hK ↦ ?_
    obtain ⟨hKH, hKidx⟩ := mem_indexPowSet_iff.mp hK
    have hKM_le : K ⊓ M ≤ M := inf_le_right
    have : Finite ↥(K ⊓ M) := Finite.Set.subset M hKM_le
    obtain ⟨m, hm⟩ := hM.exists_card_eq; obtain ⟨s, hs⟩ := (hM.to_le hKM_le).exists_card_eq
    have him : i ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hm ▸ hcard)
    have hsm : s ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hs ▸ hm ▸ card_le_of_le hKM_le)
    have hmul_KM := card_mul_relIndex_eq_card hKM_le
    rw [hs, show Nat.card M = p ^ s * p ^ (m - s) by rw [hm, ← pow_add, Nat.add_sub_of_le hsm]]
      at hmul_KM
    have hidx_KM : (K ⊓ M).relIndex M = p ^ (m - s) :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul_KM
    have hms_le : m - s ≤ i := (Nat.pow_le_pow_iff_right hp.one_lt).mp <| hidx_KM ▸ by
      rw [inf_relIndex_right, ← hKidx]
      exact relIndex_le_of_le_right hMH (hKidx ▸ pow_ne_zero i hp.ne_zero)
    have hbot_idx : (⊥ : Subgroup G).relIndex (K ⊓ M) = p ^ ((i - (m - s)) + (m - i)) := by
      rw [relIndex_bot_left, hs]; congr 1; omega
    obtain ⟨T, -, hTKM, hTidx, -⟩ :=
      isPGroup_exists_le_le_relIndex_eq_pow (hM.to_le hKM_le) bot_le hbot_idx
    refine (xSeries_le_of_mem_indexPowSet
      (mem_indexPowSet_iff.mpr ⟨hTKM.trans hKM_le, ?_⟩)).trans (hTKM.trans inf_le_left)
    rw [← relIndex_mul_relIndex T (K ⊓ M) M hTKM hKM_le, hTidx, hidx_KM, ← pow_add,
      Nat.sub_add_cancel hms_le]
  · push Not at hcard; exact (isPGroup_xSeries_eq_bot_of_card_lt_pow hM hcard).trans_le bot_le

/-- In a finite `p`-group `G` (`p` prime), `xSeries p i M ≤ xSeries p i (⊤ : Subgroup G)` for
all `M ≤ G` and `i : ℕ`. -/
theorem isPGroup_xSeries_le_top_xSeries {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (M : Subgroup G) (i : ℕ) :
    xSeries p i M ≤ xSeries p i (⊤ : Subgroup G) :=
  isPGroup_xSeries_mono (hG.to_subgroup ⊤) le_top i

/-- If `f : G →* G'` is injective, `K ≤ G'` is a finite `p`-group (`p` prime), and `H.map f ≤ K`,
then `(xSeries p i H).map f ≤ xSeries p i K`. -/
theorem isPGroup_map_xSeries_le {G G' : Type*} [Group G] [Group G'] {H : Subgroup G}
    {K : Subgroup G'} [Finite K] (hK : IsPGroup p K) {f : G →* G'} (hf : Function.Injective f)
    (hHK : H.map f ≤ K) (i : ℕ) : (xSeries p i H).map f ≤ xSeries p i K :=
  (map_xSeries_of_injective H hf).trans_le (isPGroup_xSeries_mono hK hHK i)

/-- If `f : G →* G'` is an injective homomorphism into a finite `p`-group `G'` (`p` prime), then
`(xSeries p i (⊤ : Subgroup G)).map f ≤ xSeries p i (⊤ : Subgroup G')` for all `i : ℕ`. -/
theorem isPGroup_map_top_xSeries_le_top_xSeries {G G' : Type*} [Group G] [Group G']
    [Finite G'] (hG' : IsPGroup p G') {f : G →* G'} (hf : Function.Injective f) (i : ℕ) :
    (xSeries p i (⊤ : Subgroup G)).map f ≤ xSeries p i (⊤ : Subgroup G') :=
  isPGroup_map_xSeries_le (hG'.to_subgroup ⊤) hf le_top i

end SubgMonotone

/-! ### 2. Iterated $\mathcal{X}$-Series and Elementary Abelian Quotients -/

section LikeLCS

/-- Successive terms `xSeries p (i + 1) H` are normal when restricted to `xSeries p i H`. -/
instance xSeries_succ_subgroupOf_normal (p i : ℕ) {G : Type*} [Group G] (H : Subgroup G) :
    ((xSeries p (i + 1) H).subgroupOf (xSeries p i H)).Normal := by
  have _ : ((xSeries p (i + 1) H).subgroupOf H).Normal := by
    rw [subgroupOf_xSeries]; infer_instance
  change (((xSeries p (i + 1) H).subgroupOf H).comap (inclusion (xSeries_le_self H))).Normal
  infer_instance

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Subadditivity of the $\mathcal{X}$-series**: for a finite `p`-group `H` (`p` prime) and all
`i j : ℕ`, `xSeries p i (xSeries p j H) ≤ xSeries p (i + j) H`. -/
theorem isPGroup_xSeries_xSeries_le {H : Subgroup G} [Finite H] (hH : IsPGroup p H)
    (i j : ℕ) : xSeries p i (xSeries p j H) ≤ xSeries p (i + j) H := by
  by_cases hpow : p ^ j ≤ Nat.card H
  · have hpow' : p ^ ((i + j) - i) ≤ Nat.card H := by rwa [Nat.add_sub_cancel_left]
    rw [isPGroup_xSeries_eq_sInf_image_indexPowSet hH (Nat.le_add_right i j) hpow',
      Nat.add_sub_cancel_left]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    have : Finite T := Finite.Set.subset H (mem_indexPowSet_iff.mp hT).1
    exact isPGroup_xSeries_mono (hH.to_le (mem_indexPowSet_iff.mp hT).1)
      (xSeries_le_of_mem_indexPowSet hT) i
  · push Not at hpow
    exact (xSeries_le_self _).trans ((isPGroup_xSeries_eq_bot_of_card_lt_pow hH hpow).trans_le
      bot_le)

/-- Ambient-group specialization of `isPGroup_xSeries_xSeries_le` at `H = ⊤`. -/
theorem isPGroup_top_xSeries_xSeries_le [Finite G] (hG : IsPGroup p G) (i j : ℕ) :
    xSeries p i (xSeries p j (⊤ : Subgroup G)) ≤ xSeries p (i + j) (⊤ : Subgroup G) :=
  isPGroup_xSeries_xSeries_le (hG.to_subgroup ⊤) i j

/-- **Elementary abelian successive quotients**: for a finite `p`-group `H` (`p` prime) and every
`i : ℕ`, `(xSeries p i H) ⧸ (xSeries p (i + 1) H).subgroupOf (xSeries p i H)` is an elementary
abelian `p`-group. -/
theorem isPGroup_isElemAbelian_quotient_xSeries {H : Subgroup G} [Finite H]
    (hH : IsPGroup p H) (i : ℕ) :
    (⊤ : Subgroup
      ((xSeries p i H) ⧸ (xSeries p (i + 1) H).subgroupOf (xSeries p i H))).IsElemAbelian p := by
  let K := xSeries p i H; let N := (xSeries p (i + 1) H).subgroupOf K
  have : Finite K := Finite.Set.subset H (xSeries_le_self H)
  have hK : IsPGroup p K := hH.to_le (xSeries_le_self H)
  have hfrat : frattini ↥K ≤ N :=
    isPGroup_top_xSeries_one_eq_frattini hK ▸ fun x hx ↦ mem_subgroupOf.mpr
      (Nat.add_comm 1 i ▸ isPGroup_xSeries_xSeries_le hH 1 i
        (map_subtype_top_xSeries p 1 K ▸ mem_map_of_mem K.subtype hx))
  obtain ⟨_, hpow⟩ := (hK.frattini_le_iff (N := N)).mp hfrat
  exact isElemAbelian_iff.mpr ⟨inferInstance, fun q _ ↦ hpow q⟩

/-- Ambient-group specialization of `isPGroup_isElemAbelian_quotient_xSeries` at `H = ⊤`. -/
theorem isPGroup_isElemAbelian_quotient_top_xSeries [Finite G] (hG : IsPGroup p G) (i : ℕ) :
    (⊤ : Subgroup ((xSeries p i (⊤ : Subgroup G)) ⧸
      (xSeries p (i + 1) (⊤ : Subgroup G)).subgroupOf
        (xSeries p i (⊤ : Subgroup G)))).IsElemAbelian p :=
  isPGroup_isElemAbelian_quotient_xSeries (hG.to_subgroup ⊤) i

end LikeLCS

/-! ### 3. Complemented Normal Subgroups, Converse Identity, and Local Complements -/

section DoubleInclusion

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- If `N` is a normal subgroup of a finite `p`-group `G` (`p` prime) complemented by `H`, then
`xSeries p i (⊤ : Subgroup G) ≤ N ⊔ xSeries p i H` for every `i : ℕ`. -/
theorem isPGroup_top_xSeries_le_sup_xSeries_of_isComplement' [Finite G] (hG : IsPGroup p G)
    {N H : Subgroup G} [N.Normal] (hNH : N.IsComplement' H) (i : ℕ) :
    xSeries p i (⊤ : Subgroup G) ≤ N ⊔ xSeries p i H := by
  by_cases hne : (indexPowSet p i H).Nonempty
  · have hNT_inf : ∀ {T : Subgroup G}, T ≤ H → H ⊓ (N ⊔ T) = T := fun {T} hTH ↦ by
      rw [← inf_sup_assoc_of_le (normal_mul N T) hTH, disjoint_iff.mp hNH.symm.disjoint, bot_sup_eq]
    have hNT_mem : ∀ {T : Subgroup G}, T ∈ indexPowSet p i H →
        N ⊔ T ∈ indexPowSet p i (⊤ : Subgroup G) := fun {T} hT ↦ by
      obtain ⟨hTH, hTidx⟩ := mem_indexPowSet_iff.mp hT
      have hloc : N.IsLocalComplement T (N ⊔ T) :=
        ⟨disjoint_iff.mp (hNH.disjoint.mono_right hTH), rfl⟩
      have _ : (N.subgroupOf (N ⊔ T)).Normal := inferInstance
      refine mem_top_indexPowSet_iff.mpr
        (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(N ⊔ T))) ?_)
      calc Nat.card ↥(N ⊔ T) * (N ⊔ T).index = Nat.card G := (N ⊔ T).card_mul_index
        _ = Nat.card N * (Nat.card T * p ^ i) := by
            rw [← hNH.card_mul_card, ← hTidx, card_mul_relIndex_eq_card hTH]
        _ = Nat.card ↥(N ⊔ T) * p ^ i := by rw [← mul_assoc, hloc.card_mul_card]
    intro g hg
    obtain ⟨⟨n, h⟩, rfl, -⟩ := hNH.existsUnique g
    refine mul_mem (mem_sup_left n.2) (mem_sup_right ?_)
    rw [xSeries_eq_sInf_of_nonempty hne, mem_sInf]
    intro T hT
    have hnh : (n : G) * (h : G) ∈ N ⊔ T := xSeries_le_of_mem_indexPowSet (hNT_mem hT) hg
    have hh_NT : (h : G) ∈ N ⊔ T := by simpa using mul_mem (inv_mem (mem_sup_left n.2)) hnh
    exact hNT_inf (mem_indexPowSet_iff.mp hT).1 ▸ (⟨h.2, hh_NT⟩ : (h : G) ∈ H ⊓ (N ⊔ T))
  · obtain ⟨m, hm⟩ := (hG.to_subgroup H).exists_card_eq
    have him : m ≤ i := le_of_not_gt fun hlt ↦
      hne ((isPGroup_nonempty_indexPowSet_iff (hG.to_subgroup H)).mpr
        (hm ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt.le))
    exact (isPGroup_xSeries_antitone (hG.to_subgroup ⊤) him).trans
      ((xSeries_le_of_mem_indexPowSet
        (mem_top_indexPowSet_iff.mpr (hNH.symm.index_eq_card.trans hm))).trans le_sup_left)

/-- **Double inclusion for complemented normal subgroups**: if `N` is normal in a finite `p`-group
`G` (`p` prime) and complemented by `H`, then
`xSeries p i N ⊔ xSeries p i H ≤ xSeries p i (⊤ : Subgroup G)` and
`xSeries p i (⊤ : Subgroup G) ≤ N ⊔ xSeries p i H`. -/
theorem isPGroup_xSeries_sup_le_top_xSeries_and_le_sup [Finite G] (hG : IsPGroup p G)
    {N H : Subgroup G} [N.Normal] (hNH : N.IsComplement' H) (i : ℕ) :
    xSeries p i N ⊔ xSeries p i H ≤ xSeries p i (⊤ : Subgroup G) ∧
      xSeries p i (⊤ : Subgroup G) ≤ N ⊔ xSeries p i H :=
  ⟨sup_le (isPGroup_xSeries_le_top_xSeries hG N i) (isPGroup_xSeries_le_top_xSeries hG H i),
    isPGroup_top_xSeries_le_sup_xSeries_of_isComplement' hG hNH i⟩

/-- If `N` is a normal subgroup of a finite `p`-group `G` (`p` prime) complemented by `H`, then
`xSeries p i H = xSeries p i (⊤ : Subgroup G) ⊓ H` for every `i : ℕ`. -/
theorem isPGroup_xSeries_eq_top_xSeries_inf_of_isComplement' [Finite G] (hG : IsPGroup p G)
    {N H : Subgroup G} [N.Normal] (hNH : N.IsComplement' H) (i : ℕ) :
    xSeries p i H = xSeries p i (⊤ : Subgroup G) ⊓ H := by
  refine le_antisymm (le_inf (isPGroup_xSeries_le_top_xSeries hG H i) (xSeries_le_self H)) ?_
  calc xSeries p i (⊤ : Subgroup G) ⊓ H
      ≤ (N ⊔ xSeries p i H) ⊓ H :=
        inf_le_inf_right H (isPGroup_top_xSeries_le_sup_xSeries_of_isComplement' hG hNH i)
    _ = H ⊓ (N ⊔ xSeries p i H) := inf_comm _ _
    _ = (H ⊓ N) ⊔ xSeries p i H :=
        (inf_sup_assoc_of_le (normal_mul N (xSeries p i H)) (xSeries_le_self H)).symm
    _ = xSeries p i H := by rw [disjoint_iff.mp hNH.symm.disjoint, bot_sup_eq]

/-- Companion form `H ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i H` under
`N.IsComplement' H`. -/
theorem isPGroup_inf_top_xSeries_eq_of_isComplement' [Finite G] (hG : IsPGroup p G)
    {N H : Subgroup G} [N.Normal] (hNH : N.IsComplement' H) (i : ℕ) :
    H ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i H := by
  rw [inf_comm, isPGroup_xSeries_eq_top_xSeries_inf_of_isComplement' hG hNH i]

/-- **Normal-complement intersection identity**: if `H ≤ G` has a normal complement in a finite
`p`-group `G` (`p` prime), then `H ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i H`. -/
theorem isPGroup_inf_top_xSeries_eq_of_exists_normal_isComplement' [Finite G]
    (hG : IsPGroup p G) {H : Subgroup G} (hcomp : ∃ N : Subgroup G, N.Normal ∧ H.IsComplement' N)
    (i : ℕ) : H ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i H :=
  let ⟨_, _, hHN⟩ := hcomp; isPGroup_inf_top_xSeries_eq_of_isComplement' hG hHN.symm i

/-- **Subgroup-relative normal-complement intersection identity** inside a finite `p`-subgroup `K`.
-/
theorem isPGroup_inf_xSeries_eq_of_isLocalComplement {K : Subgroup G} [Finite K]
    (hK : IsPGroup p K) {N H : Subgroup G} [(N.subgroupOf K).Normal]
    (hNH : N.IsLocalComplement H K) (i : ℕ) : H ⊓ xSeries p i K = xSeries p i H := by
  have hmap := congrArg (Subgroup.map K.subtype)
    (isPGroup_inf_top_xSeries_eq_of_isComplement' hK hNH.isComplement'_subgroupOf i)
  rwa [Subgroup.map_inf _ _ K.subtype K.subtype_injective, map_subgroupOf_eq_of_le hNH.right_le,
    map_subtype_top_xSeries, map_xSeries_of_injective _ K.subtype_injective,
    map_subgroupOf_eq_of_le hNH.right_le] at hmap

/-- Existential form of `isPGroup_inf_xSeries_eq_of_isLocalComplement`. -/
theorem isPGroup_inf_xSeries_eq_of_exists_normal_isLocalComplement {K : Subgroup G}
    [Finite K] (hK : IsPGroup p K) {H : Subgroup G}
    (hcomp : ∃ N : Subgroup G, (N.subgroupOf K).Normal ∧ H.IsLocalComplement N K) (i : ℕ) :
    H ⊓ xSeries p i K = xSeries p i H :=
  let ⟨_, _, hHN⟩ := hcomp; isPGroup_inf_xSeries_eq_of_isLocalComplement hK hHN.symm i

/-- **Induced local complement inside `xSeries p i (⊤ : Subgroup G)`**: `xSeries p i H` locally
complements `N ⊓ xSeries p i (⊤ : Subgroup G)` in `xSeries p i (⊤ : Subgroup G)`. -/
theorem isPGroup_isLocalComplement_inf_top_xSeries_of_isComplement' [Finite G]
    (hG : IsPGroup p G) {N H : Subgroup G} [N.Normal] (hNH : N.IsComplement' H) (i : ℕ) :
    (N ⊓ xSeries p i (⊤ : Subgroup G)).IsLocalComplement (xSeries p i H)
      (xSeries p i (⊤ : Subgroup G)) :=
  isLocalComplement_iff.mpr ⟨le_bot_iff.mp ((inf_le_inf inf_le_left (xSeries_le_self H)).trans_eq
    (disjoint_iff.mp hNH.disjoint)), by
      rw [inf_comm N, inf_sup_assoc_of_le (normal_mul N (xSeries p i H))
        (isPGroup_xSeries_le_top_xSeries hG H i)]
      exact inf_eq_left.mpr (isPGroup_top_xSeries_le_sup_xSeries_of_isComplement' hG hNH i)⟩

/-- **Induced global complement inside `↥(xSeries p i (⊤ : Subgroup G))`**. -/
theorem isPGroup_isComplement'_subgroupOf_top_xSeries_of_isComplement' [Finite G]
    (hG : IsPGroup p G) {N H : Subgroup G} [N.Normal] (hNH : N.IsComplement' H) (i : ℕ) :
    ((N ⊓ xSeries p i (⊤ : Subgroup G)).subgroupOf
        (xSeries p i (⊤ : Subgroup G))).IsComplement'
      ((xSeries p i H).subgroupOf (xSeries p i (⊤ : Subgroup G))) :=
  (isPGroup_isLocalComplement_inf_top_xSeries_of_isComplement' hG hNH i).isComplement'_subgroupOf

end DoubleInclusion

/-! ### 4. Direct Products and Finite Indexed Products -/

section DirectProd

private lemma isPGroup_prod_of_isPGroup {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) : IsPGroup p (G × H) := fun ⟨g, h⟩ ↦
  let ⟨a, ha⟩ := hG g; let ⟨b, hb⟩ := hH h
  ⟨max a b, Prod.ext
    (by change g ^ p ^ max a b = 1
        rw [← Nat.add_sub_of_le (le_max_left a b), pow_add, pow_mul, ha, one_pow])
    (by change h ^ p ^ max a b = 1
        rw [← Nat.add_sub_of_le (le_max_right a b), pow_add, pow_mul, hb, one_pow])⟩

private lemma isPGroup_pi_of_forall {p : ℕ} {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ j, Group (G j)] (hG : ∀ j, IsPGroup p (G j)) : IsPGroup p (∀ j, G j) := fun f ↦ by
  let _ := Fintype.ofFinite ι
  let k : ℕ := Finset.univ.sup fun j ↦ Classical.choose (hG j (f j))
  refine ⟨k, funext fun j ↦ ?_⟩; change f j ^ p ^ k = 1
  have hj : Classical.choose (hG j (f j)) ≤ k :=
    Finset.le_sup (f := fun j ↦ Classical.choose (hG j (f j))) (Finset.mem_univ j)
  rw [← Nat.add_sub_of_le hj, pow_add, pow_mul, Classical.choose_spec (hG j (f j)), one_pow]

variable {p : ℕ} [Fact p.Prime]

/-- **Direct-product compatibility of the $\mathcal{X}$-series**: for finite `p`-groups `G` and `H`
(`p` prime), `xSeries p i (⊤ : Subgroup (G × H))` equals
`(xSeries p i (⊤ : Subgroup G)).prod (xSeries p i (⊤ : Subgroup H))`. -/
theorem isPGroup_top_xSeries_prod {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) (i : ℕ) :
    xSeries p i (⊤ : Subgroup (G × H)) =
      (xSeries p i (⊤ : Subgroup G)).prod (xSeries p i (⊤ : Subgroup H)) := by
  have hGH : IsPGroup p (G × H) := isPGroup_prod_of_isPGroup hG hH
  let N₁ : Subgroup (G × H) := (⊤ : Subgroup G).prod ⊥
  let N₂ : Subgroup (G × H) := (⊥ : Subgroup G).prod ⊤
  have hmap_inl (S : Subgroup G) : S.map (MonoidHom.inl G H) = S.prod ⊥ := by
    ext ⟨g, h⟩
    exact ⟨fun ⟨x, hx, hxh⟩ ↦ ⟨(congrArg Prod.fst hxh) ▸ hx, (congrArg Prod.snd hxh).symm⟩,
      fun ⟨hg, hh⟩ ↦ ⟨g, hg, Prod.ext rfl hh.symm⟩⟩
  have hmap_inr (S : Subgroup H) : S.map (MonoidHom.inr G H) = (⊥ : Subgroup G).prod S := by
    ext ⟨g, h⟩
    exact ⟨fun ⟨y, hy, hyh⟩ ↦ ⟨(congrArg Prod.fst hyh).symm, (congrArg Prod.snd hyh) ▸ hy⟩,
      fun ⟨hg, hh⟩ ↦ ⟨h, hh, Prod.ext hg.symm rfl⟩⟩
  have hN₁_x : xSeries p i N₁ = (xSeries p i (⊤ : Subgroup G)).prod ⊥ := by
    rw [show N₁ = (MonoidHom.inl G H).range from
      ((MonoidHom.range_eq_map _).trans (hmap_inl ⊤)).symm,
      ← map_top_xSeries_of_injective (fun _ _ h ↦ congrArg Prod.fst h), hmap_inl]
  have hN₂_x : xSeries p i N₂ = (⊥ : Subgroup G).prod (xSeries p i (⊤ : Subgroup H)) := by
    rw [show N₂ = (MonoidHom.inr G H).range from
      ((MonoidHom.range_eq_map _).trans (hmap_inr ⊤)).symm,
      ← map_top_xSeries_of_injective (fun _ _ h ↦ congrArg Prod.snd h), hmap_inr]
  have hcomp₁₂ : N₁.IsComplement' N₂ := (isLocalComplement_top_iff (N := N₁) (K := N₂)).mp
    ⟨by ext ⟨g, h⟩; exact ⟨fun ⟨⟨_, hh⟩, ⟨hg, _⟩⟩ ↦ Prod.ext hg hh,
        fun h1 ↦ ⟨⟨trivial, congrArg Prod.snd h1⟩, ⟨congrArg Prod.fst h1, trivial⟩⟩⟩,
     eq_top_iff.mpr fun ⟨g, h⟩ _ ↦ (show (g, h) = (g, (1 : H)) * ((1 : G), h) by simp) ▸
       mul_mem (mem_sup_left ⟨trivial, rfl⟩) (mem_sup_right ⟨rfl, trivial⟩)⟩
  refine le_antisymm ?_ ?_
  · have hb₁ := isPGroup_top_xSeries_le_sup_xSeries_of_isComplement' hGH hcomp₁₂ i
    have hb₂ := isPGroup_top_xSeries_le_sup_xSeries_of_isComplement' hGH hcomp₁₂.symm i
    rw [hN₂_x] at hb₁; rw [hN₁_x] at hb₂; intro ⟨g, h⟩ hgh
    exact ⟨(sup_le (prod_mono bot_le le_rfl) (prod_mono le_rfl bot_le) (hb₂ hgh)).1,
      (sup_le (prod_mono le_rfl bot_le) (prod_mono bot_le le_rfl) (hb₁ hgh)).2⟩
  · refine (?_ : _ ≤ xSeries p i N₁ ⊔ xSeries p i N₂).trans
      (sup_le (isPGroup_xSeries_le_top_xSeries hGH N₁ i)
        (isPGroup_xSeries_le_top_xSeries hGH N₂ i))
    rw [hN₁_x, hN₂_x]; rintro ⟨g, h⟩ ⟨hg, hh⟩
    exact (show (g, h) = (g, (1 : H)) * ((1 : G), h) by simp) ▸
      mul_mem (mem_sup_left ⟨hg, rfl⟩) (mem_sup_right ⟨rfl, hh⟩)

/-- Subgroup-level direct-product compatibility: for finite `p`-subgroups `A ≤ G` and `B ≤ H`
(`p` prime), `xSeries p i (A.prod B) = (xSeries p i A).prod (xSeries p i B)`. -/
theorem isPGroup_xSeries_prod {G H : Type*} [Group G] [Group H] {A : Subgroup G}
    {B : Subgroup H} [Finite A] [Finite B] (hA : IsPGroup p A) (hB : IsPGroup p B) (i : ℕ) :
    xSeries p i (A.prod B) = (xSeries p i A).prod (xSeries p i B) := by
  let f : ↥A × ↥B →* G × H := A.subtype.prodMap B.subtype
  have hf_range : f.range = A.prod B := by
    ext ⟨g, h⟩
    exact ⟨fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨congrArg Prod.fst hab ▸ a.2, congrArg Prod.snd hab ▸ b.2⟩,
      fun ⟨hg, hh⟩ ↦ ⟨(⟨g, hg⟩, ⟨h, hh⟩), rfl⟩⟩
  rw [← hf_range, ← map_top_xSeries_of_injective (A.subtype_injective.prodMap B.subtype_injective),
    isPGroup_top_xSeries_prod hA hB i]
  ext ⟨g, h⟩; refine ⟨?_, fun ⟨hg, hh⟩ ↦ ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    exact ⟨congrArg Prod.fst hab ▸ map_subtype_top_xSeries p i A ▸ mem_map_of_mem A.subtype ha,
      congrArg Prod.snd hab ▸ map_subtype_top_xSeries p i B ▸ mem_map_of_mem B.subtype hb⟩
  · rw [← map_subtype_top_xSeries p i A] at hg; rw [← map_subtype_top_xSeries p i B] at hh
    rcases hg with ⟨a, ha, rfl⟩; rcases hh with ⟨b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- **Finite-Pi compatibility of the $\mathcal{X}$-series**: for any finite index type `ι` and
family `G : ι → Type*` of finite `p`-groups (`p` prime), `xSeries p i (⊤ : Subgroup (∀ j, G j))`
equals `Subgroup.pi Set.univ fun j ↦ xSeries p i (⊤ : Subgroup (G j))`. -/
theorem isPGroup_top_xSeries_pi {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ j, Group (G j)] [∀ j, Finite (G j)] (hG : ∀ j, IsPGroup p (G j)) (i : ℕ) :
    xSeries p i (⊤ : Subgroup (∀ j, G j)) =
      Subgroup.pi Set.univ fun j ↦ xSeries p i (⊤ : Subgroup (G j)) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let eMul : (∀ b, G b) ≃* (∀ a, G (e a)) :=
      { Equiv.piCongrLeft' G e.symm with map_mul' := fun _ _ ↦ rfl }
    rw [← map_equiv_top_xSeries (p := p) (i := i) eMul.symm, ih (fun a ↦ hG (e a))]
    ext g; simp only [mem_map, mem_pi, Set.mem_univ, forall_const]
    refine ⟨?_, fun hg ↦ ⟨eMul g, fun a ↦ hg (e a), eMul.symm_apply_apply g⟩⟩
    rintro ⟨f, hf, rfl⟩ b; obtain ⟨a, rfl⟩ := e.surjective b
    exact (congrFun (eMul.apply_symm_apply f) a : (eMul.symm f) (e a) = f a) ▸ hf a
  | h_empty => exact Subsingleton.elim _ _
  | h_option ih =>
    let eOpt : (∀ j : Option _, G j) ≃* G none × (∀ a, G (some a)) :=
      { Equiv.piOptionEquivProd with map_mul' := fun _ _ ↦ rfl }
    rw [← map_equiv_top_xSeries (p := p) (i := i) eOpt.symm,
      isPGroup_top_xSeries_prod (hG none) (isPGroup_pi_of_forall fun a ↦ hG (some a)) i,
      ih (fun a ↦ hG (some a))]
    ext f; simp only [mem_map, mem_prod, mem_pi, Set.mem_univ, forall_const]
    refine ⟨?_, fun hf ↦ ⟨eOpt f, ⟨hf none, fun a ↦ hf (some a)⟩, eOpt.symm_apply_apply f⟩⟩
    rintro ⟨⟨x₀, f'⟩, ⟨hx₀, hf'⟩, rfl⟩ (none | a)
    · have h0 : (eOpt.symm (x₀, f')) none = x₀ := congrArg Prod.fst (eOpt.apply_symm_apply (x₀, f'))
      change (eOpt.symm (x₀, f')) none ∈ _; rwa [h0]
    · have ha : (eOpt.symm (x₀, f')) (some a) = f' a :=
        congrFun (congrArg Prod.snd (eOpt.apply_symm_apply (x₀, f'))) a
      change (eOpt.symm (x₀, f')) (some a) ∈ _; rw [ha]; exact hf' a

end DirectProd

/-! ### 5. Abelian $p$-Groups and Cyclic Subgroup Uniqueness -/

section AbelianAndCyclic

private lemma isMulCommutative_of_le {G : Type*} [Group G] {K A : Subgroup G}
    [IsMulCommutative A] (hKA : K ≤ A) : IsMulCommutative K :=
  ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : ↥A → G)
    (mul_comm' (⟨a.1, hKA a.2⟩ : ↥A) ⟨b.1, hKA b.2⟩))⟩⟩

private lemma eq_bot_of_card_le_one {G : Type*} [Group G] {K : Subgroup G} [Finite K]
    (h : Nat.card K ≤ 1) : K = ⊥ :=
  let _ : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp h
  eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 1))

private lemma eq_ker_powMonoidHom_of_isCyclic {C : Type*} [CommGroup C] [IsCyclic C] [Finite C]
    (K : Subgroup C) : K = (powMonoidHom (Nat.card K) : C →* C).ker := by
  have hle : K ≤ (powMonoidHom (Nat.card K) : C →* C).ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
  refine eq_of_le_of_card_ge hle ?_
  rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (card_subgroup_dvd_card K)]

private lemma eq_of_natCard_eq_of_isCyclic {G : Type*} [Group G] {C K₁ K₂ : Subgroup G}
    [IsCyclic C] [Finite C] (hK₁ : K₁ ≤ C) (hK₂ : K₂ ≤ C)
    (hcard : Nat.card K₁ = Nat.card K₂) : K₁ = K₂ := by
  let _ : CommGroup ↥C := IsCyclic.commGroup
  have hsub : K₁.subgroupOf C = K₂.subgroupOf C := by
    rw [eq_ker_powMonoidHom_of_isCyclic (K₁.subgroupOf C),
      eq_ker_powMonoidHom_of_isCyclic (K₂.subgroupOf C),
      Nat.card_congr (subgroupOfEquivOfLe hK₁).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hK₂).toEquiv, hcard]
  rw [← map_subgroupOf_eq_of_le hK₁, ← map_subgroupOf_eq_of_le hK₂, hsub]

private lemma index_top_agemo_of_isCyclic {p i n : ℕ} {C : Type*} [Group C] [IsCyclic C] [Finite C]
    (hC : Nat.card C = p ^ n) (hi : i ≤ n) : ((⊤ : Subgroup C).agemo p i).index = p ^ i := by
  let _ : CommGroup C := IsCyclic.commGroup
  have hpowHom : (powMonoidHom (p ^ i) : C →* C) = powEndHom p i := by
    ext x; rw [powMonoidHom_apply, powEndHom_apply]
  rw [← range_powEndHom, ← hpowHom, IsCyclic.index_powMonoidHom_range, hC,
    Nat.gcd_eq_right (pow_dvd_pow p hi)]

private lemma top_xSeries_eq_top_agemo_of_isCyclic {p : ℕ} [Fact p.Prime] {C : Type*} [Group C]
    [IsCyclic C] [Finite C] (hC : IsPGroup p C) (i : ℕ) :
    xSeries p i (⊤ : Subgroup C) = (⊤ : Subgroup C).agemo p i := by
  have hp : p.Prime := Fact.out; obtain ⟨n, hn⟩ := hC.exists_card_eq
  by_cases hi : i ≤ n
  · have hidx := index_top_agemo_of_isCyclic hn hi
    have hmem : (⊤ : Subgroup C).agemo p i ∈ indexPowSet p i (⊤ : Subgroup C) :=
      mem_top_indexPowSet_iff.mpr hidx
    have hset : indexPowSet p i (⊤ : Subgroup C) = {(⊤ : Subgroup C).agemo p i} := by
      ext T; rw [Set.mem_singleton_iff]
      refine ⟨fun hT ↦ eq_of_natCard_eq_of_isCyclic (le_top : T ≤ ⊤) le_top ?_, fun h ↦ h ▸ hmem⟩
      refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i) ?_
      calc Nat.card T * p ^ i = Nat.card C := by
            rw [← mem_top_indexPowSet_iff.mp hT, card_mul_index]
        _ = Nat.card ↥((⊤ : Subgroup C).agemo p i) * p ^ i := by rw [← hidx, card_mul_index]
    rw [xSeries_eq_sInf_of_nonempty ⟨_, hmem⟩, hset, sInf_singleton]
  · push Not at hi
    rw [isPGroup_xSeries_eq_bot_of_card_lt_pow (hC.to_subgroup ⊤)
      (by rw [card_top, hn]; exact Nat.pow_lt_pow_right hp.one_lt hi)]
    refine (le_bot_iff.mp ((agemo_antitone hi.le).trans (agemo_le_iff.mpr fun x _ ↦ ?_))).symm
    rw [mem_bot, ← hn]; exact pow_card_eq_one' (x := x)

variable {p : ℕ} [Fact p.Prime]

/-- **Iterated Frattini equals agemo** on a finite commutative `p`-subgroup `A ≤ G` (`p` prime). -/
theorem isPGroup_frattiniSeries_eq_agemo_of_isMulCommutative {G : Type*} [Group G]
    {A : Subgroup G} [Finite A] [IsMulCommutative A] (hA : IsPGroup p A) (i : ℕ) :
    frattiniSeries i A = A.agemo p i := by
  induction i with
  | zero => rw [frattiniSeries_zero, agemo_zero_right]
  | succ i ih =>
    rw [frattiniSeries_add i 1 A, ih]
    have hKA : A.agemo p i ≤ A := agemo_le_self
    have : Finite ↥(A.agemo p i) := Finite.Set.subset A hKA
    have _ : IsMulCommutative ↥(A.agemo p i) := isMulCommutative_of_le hKA
    rw [frattiniSeries_one, (hA.to_le hKA).frattini_eq_top_agemo_one, map_agemo,
      ← MonoidHom.range_eq_map, (A.agemo p i).range_subtype]
    simpa only [map_agemo, ← MonoidHom.range_eq_map, A.range_subtype] using
      congrArg (Subgroup.map A.subtype)
        (agemo_agemo_of_isMulCommutative (H := (⊤ : Subgroup ↥A)) (p := p) i 1)

/-- **$\mathcal{X}$-series equals agemo** on a finite commutative `p`-subgroup `A ≤ G` (`p` prime).
-/
theorem isPGroup_xSeries_eq_agemo_of_isMulCommutative {G : Type*} [Group G]
    {A : Subgroup G} [Finite A] [IsMulCommutative A] (hA : IsPGroup p A) (i : ℕ) :
    xSeries p i A = A.agemo p i := by
  suffices htop : xSeries p i (⊤ : Subgroup ↥A) = (⊤ : Subgroup ↥A).agemo p i by
    simpa only [map_subtype_top_xSeries, map_agemo, ← MonoidHom.range_eq_map, A.range_subtype]
      using congrArg (Subgroup.map A.subtype) htop
  let _ : CommGroup ↥A := { Subgroup.toGroup A with mul_comm := mul_comm' }
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite ↥A
  have _ : ∀ j : ι, NeZero (n j) := fun j ↦ ⟨by have := hn j; omega⟩
  let C : ι → Type := fun j ↦ Multiplicative (ZMod (n j))
  have hPi : IsPGroup p (∀ j, C j) := fun f ↦
    let ⟨k, hk⟩ := hA (e.symm f); ⟨k, e.symm.injective (by rw [map_pow, hk, map_one])⟩
  have hCj (j : ι) : IsPGroup p (C j) := fun x ↦ by
    classical exact let ⟨k, hk⟩ := hPi (Pi.mulSingle j x); ⟨k, by simpa using congrFun hk j⟩
  have hcyc (j : ι) : IsCyclic (C j) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨Multiplicative.ofAdd (1 : ZMod (n j)), eq_top_iff.mpr fun x _ ↦ ⟨(x.toAdd.val : ℤ),
      Multiplicative.toAdd.injective
        (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val])⟩⟩
  have hpi_eq : xSeries p i (⊤ : Subgroup (∀ j, C j)) = (⊤ : Subgroup (∀ j, C j)).agemo p i := by
    rw [isPGroup_top_xSeries_pi hCj i]
    ext f; simp only [mem_pi, Set.mem_univ, forall_const, mem_top_agemo_iff_exists_pow]
    have hcoord (j : ι) :
        f j ∈ xSeries p i (⊤ : Subgroup (C j)) ↔ ∃ y : C j, y ^ (p ^ i) = f j := by
      let _ := hcyc j
      rw [top_xSeries_eq_top_agemo_of_isCyclic (hCj j) i, mem_top_agemo_iff_exists_pow]
    simp_rw [hcoord]
    exact ⟨fun h ↦ ⟨fun j ↦ Classical.choose (h j), funext fun j ↦ Classical.choose_spec (h j)⟩,
      fun ⟨g, hg⟩ j ↦ ⟨g j, congrFun hg j⟩⟩
  rw [← map_equiv_top_xSeries (p := p) (i := i) e.symm, hpi_eq, map_agemo,
    map_top_of_surjective _ e.symm.surjective]

/-- **$\mathcal{X}$-series equals iterated Frattini** on a finite commutative `p`-subgroup `A`
(`p` prime). -/
theorem isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative {G : Type*} [Group G]
    {A : Subgroup G} [Finite A] [IsMulCommutative A] (hA : IsPGroup p A) (i : ℕ) :
    xSeries p i A = frattiniSeries i A :=
  (isPGroup_xSeries_eq_agemo_of_isMulCommutative hA i).trans
    (isPGroup_frattiniSeries_eq_agemo_of_isMulCommutative hA i).symm

/-- **Exact additivity of iterated $\mathcal{X}$-series** on a finite commutative `p`-subgroup `A`
(`p` prime). -/
theorem isPGroup_xSeries_xSeries_eq_add_of_isMulCommutative {G : Type*} [Group G]
    {A : Subgroup G} [Finite A] [IsMulCommutative A] (hA : IsPGroup p A) (i j : ℕ) :
    xSeries p j (xSeries p i A) = xSeries p (i + j) A := by
  have hKA : xSeries p i A ≤ A := xSeries_le_self A
  have : Finite ↥(xSeries p i A) := Finite.Set.subset A hKA
  have _ : IsMulCommutative ↥(xSeries p i A) := isMulCommutative_of_le hKA
  rw [isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative (hA.to_le hKA) j,
    isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative hA (i + j), frattiniSeries_add,
    ← isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative hA i]

/-- Ambient-group specialization of `isPGroup_frattiniSeries_eq_agemo_of_isMulCommutative`. -/
theorem isPGroup_top_frattiniSeries_eq_top_agemo_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] (hG : IsPGroup p G) (i : ℕ) :
    frattiniSeries i (⊤ : Subgroup G) = (⊤ : Subgroup G).agemo p i :=
  isPGroup_frattiniSeries_eq_agemo_of_isMulCommutative (hG.to_subgroup ⊤) i

/-- Ambient-group specialization of `isPGroup_xSeries_eq_agemo_of_isMulCommutative`. -/
theorem isPGroup_top_xSeries_eq_top_agemo_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] (hG : IsPGroup p G) (i : ℕ) :
    xSeries p i (⊤ : Subgroup G) = (⊤ : Subgroup G).agemo p i :=
  isPGroup_xSeries_eq_agemo_of_isMulCommutative (hG.to_subgroup ⊤) i

/-- Ambient-group specialization of `isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative`. -/
theorem isPGroup_top_xSeries_eq_top_frattiniSeries_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] (hG : IsPGroup p G) (i : ℕ) :
    xSeries p i (⊤ : Subgroup G) = frattiniSeries i (⊤ : Subgroup G) :=
  isPGroup_xSeries_eq_frattiniSeries_of_isMulCommutative (hG.to_subgroup ⊤) i

/-- Ambient-group specialization of `isPGroup_xSeries_xSeries_eq_add_of_isMulCommutative`. -/
theorem isPGroup_top_xSeries_xSeries_eq_add_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] (hG : IsPGroup p G) (i j : ℕ) :
    xSeries p j (xSeries p i (⊤ : Subgroup G)) = xSeries p (i + j) (⊤ : Subgroup G) :=
  isPGroup_xSeries_xSeries_eq_add_of_isMulCommutative (hG.to_subgroup ⊤) i j

/-! ### 6. Complementation of Cyclic Subgroups -/

private lemma ohm_one_le_of_ne_bot_of_isCyclic {G : Type*} [Group G] {C K : Subgroup G}
    [IsCyclic C] [Finite C] (hC : IsPGroup p C) (hKC : K ≤ C) (hK : K ≠ ⊥) : C.ohm p 1 ≤ K := by
  let _ : CommGroup ↥C := IsCyclic.commGroup
  have : Finite K := Finite.Set.subset C hKC
  obtain ⟨r, hr⟩ := (hC.to_le hKC).exists_card_eq
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦
    hK (eq_bot_of_card_le_one (by rw [h0, pow_zero] at hr; exact hr.le))
  have hsub_le : (⊤ : Subgroup ↥C).ohm p 1 ≤ K.subgroupOf C := by
    rw [eq_ker_powMonoidHom_of_isCyclic (K.subgroupOf C),
      Nat.card_congr (subgroupOfEquivOfLe hKC).toEquiv, hr]
    refine ohm_le_iff.mpr fun x _ hx ↦ ?_
    rw [pow_one] at hx
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← Nat.sub_add_cancel hr_pos, add_comm, pow_add,
      pow_one, pow_mul, hx, one_pow]
  have hmap := map_mono (f := C.subtype) hsub_le
  rwa [map_ohm_of_injective C.subtype_injective, ← MonoidHom.range_eq_map, C.range_subtype,
    map_subgroupOf_eq_of_le hKC] at hmap

/-- **Complementation characterization for cyclic subgroups**: for a cyclic subgroup `C` of order
`p ^ n` in a finite `p`-group `G` (`p` prime), `C ⊓ xSeries p n (⊤ : Subgroup G) = ⊥`, existence
of a complement of `C` in `G`, and `∀ i, C ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i C` are
equivalent. -/
theorem isPGroup_cyclic_complement_xSeries_tfae {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {C : Subgroup G} [IsCyclic C] {n : ℕ} (hC : Nat.card C = p ^ n) :
    List.TFAE [C ⊓ xSeries p n (⊤ : Subgroup G) = ⊥, ∃ T : Subgroup G, C.IsComplement' T,
      ∀ i : ℕ, C ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i C] := by
  have hp : p.Prime := Fact.out
  have hCp : IsPGroup p C := hG.to_subgroup C
  tfae_have 1 → 2 := fun h1 ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨⊤, eq_bot_of_card_le_one (by simpa using hC.le) ▸ isComplement'_bot_top⟩
    · have hpow_top : p ^ n ≤ Nat.card (⊤ : Subgroup G) := hC ▸ card_le_of_le (le_top : C ≤ ⊤)
      have hohm_ne : C.ohm p 1 ≠ ⊥ := by
        obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := C) p
          (hC ▸ dvd_pow_self p (Nat.pos_iff_ne_zero.mp hn_pos))
        intro hbot
        have hpow1 : (c : G) ^ (p ^ 1) = 1 := by
          rw [pow_one, ← SubmonoidClass.coe_pow, ← hc, pow_orderOf_eq_one, OneMemClass.coe_one]
        have hc_eq : c = 1 := Subtype.ext (mem_bot.mp (hbot ▸ mem_ohm_of_pow_eq_one c.2 hpow1))
        rw [hc_eq, orderOf_one] at hc; exact hp.ne_one hc.symm
      have hex : ∃ T ∈ indexPowSet p n (⊤ : Subgroup G), C ⊓ T = ⊥ := by
        by_contra! hall
        have hle_x : C.ohm p 1 ≤ xSeries p n (⊤ : Subgroup G) := by
          rw [isPGroup_xSeries_eq_sInf_of_pow_le_card (hG.to_subgroup ⊤) hpow_top]
          exact le_sInf fun T hT ↦
            (ohm_one_le_of_ne_bot_of_isCyclic hCp inf_le_left (hall T hT)).trans inf_le_right
        exact hohm_ne (le_bot_iff.mp (h1 ▸ le_inf ohm_le_self hle_x))
      obtain ⟨T, hT, hCT_bot⟩ := hex
      refine ⟨T, isComplement'_iff_card_mul_and_disjoint.mpr ⟨?_, disjoint_iff.mpr hCT_bot⟩⟩
      rw [hC, ← mem_top_indexPowSet_iff.mp hT, mul_comm, T.card_mul_index]
  tfae_have 2 → 3 := by
    rintro ⟨T, hCT⟩ i
    have hT_idx : T.index = p ^ n := hCT.index_eq_card.trans hC
    by_cases hi : i ≤ n
    · have hrel : T.relIndex ⊤ = p ^ (i + (n - i)) := by
        rw [relIndex_top_right, hT_idx]; congr 1; omega
      obtain ⟨K, hTK, -, hK_top, hTK_rel⟩ :=
        isPGroup_exists_le_le_relIndex_eq_pow (hG.to_subgroup ⊤) (le_top : T ≤ ⊤) hrel
      have hK_mem : K ∈ indexPowSet p i (⊤ : Subgroup G) :=
        mem_top_indexPowSet_iff.mpr (relIndex_top_right K ▸ hK_top)
      have hcompK : (T.subgroupOf K).IsComplement' ((C ⊓ K).subgroupOf K) := by
        refine isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_iff_forall.mpr ?_)
        · rw [disjoint_iff]; change (T ⊓ (C ⊓ K)).subgroupOf K = ⊥
          rw [show T ⊓ (C ⊓ K) = (T ⊓ C) ⊓ K by ac_rfl,
            disjoint_iff.mp hCT.symm.disjoint, bot_inf_eq, bot_subgroupOf]
        · intro ⟨k, hk⟩
          obtain ⟨⟨t, c⟩, htc, -⟩ := hCT.symm.existsUnique k
          have hcK : (c : G) ∈ K :=
            (show (t : G)⁻¹ * k = c by rw [← htc, inv_mul_cancel_left]) ▸
              K.mul_mem (K.inv_mem (hTK t.2)) hk
          exact Set.mem_mul.mpr ⟨⟨t, hTK t.2⟩, t.2, ⟨c, hcK⟩, ⟨c.2, hcK⟩, Subtype.ext htc⟩
      have hcard_CK : Nat.card ↥(C ⊓ K) = p ^ (n - i) := by
        have hmul1 := hcompK.card_mul_card
        rw [Nat.card_congr (subgroupOfEquivOfLe hTK).toEquiv,
          Nat.card_congr (subgroupOfEquivOfLe (inf_le_right : C ⊓ K ≤ K)).toEquiv] at hmul1
        have hmul2 := hTK_rel ▸ card_mul_relIndex_eq_card hTK
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul1.trans hmul2.symm)
      have hcard_Cx : Nat.card ↥(xSeries p i C) = p ^ (n - i) := by
        have hmul := (xSeries p i (⊤ : Subgroup ↥C)).card_mul_index
        rw [top_xSeries_eq_top_agemo_of_isCyclic hCp i, index_top_agemo_of_isCyclic hC hi,
          ← top_xSeries_eq_top_agemo_of_isCyclic hCp i,
          show Nat.card C = p ^ (n - i) * p ^ i by rw [hC, ← pow_add, Nat.sub_add_cancel hi]]
          at hmul
        rw [← map_subtype_top_xSeries p i C, card_map_of_injective C.subtype_injective]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul
      have hCK_eq : C ⊓ K = xSeries p i C :=
        eq_of_natCard_eq_of_isCyclic inf_le_left (xSeries_le_self C)
          (hcard_CK.trans hcard_Cx.symm)
      exact le_antisymm ((inf_le_inf_left C (xSeries_le_of_mem_indexPowSet hK_mem)).trans_eq hCK_eq)
        (le_inf (xSeries_le_self C) (isPGroup_xSeries_le_top_xSeries hG C i))
    · push Not at hi
      have hx_le_T : xSeries p i (⊤ : Subgroup G) ≤ T :=
        (isPGroup_xSeries_antitone (hG.to_subgroup ⊤) hi.le).trans
          (xSeries_le_of_mem_indexPowSet (mem_top_indexPowSet_iff.mpr hT_idx))
      rw [le_bot_iff.mp ((inf_le_inf_left C hx_le_T).trans_eq (disjoint_iff.mp hCT.disjoint)),
        isPGroup_xSeries_eq_bot_of_card_lt_pow hCp (hC ▸ Nat.pow_lt_pow_right hp.one_lt hi)]
  tfae_have 3 → 1 := fun h3 ↦ by
    rw [h3 n]
    exact le_bot_iff.mp (xSeries_le_of_mem_indexPowSet
      (mem_indexPowSet_iff.mpr ⟨bot_le, (relIndex_bot_left C).trans hC⟩))
  tfae_finish

/-- A cyclic subgroup `C` of order `p ^ n` has a complement in `G` iff
`C ⊓ xSeries p n (⊤ : Subgroup G) = ⊥`. -/
theorem isPGroup_exists_isComplement'_iff_inf_top_xSeries_eq_bot_of_isCyclic {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) {C : Subgroup G} [IsCyclic C] {n : ℕ}
    (hC : Nat.card C = p ^ n) :
    (∃ T : Subgroup G, C.IsComplement' T) ↔ C ⊓ xSeries p n (⊤ : Subgroup G) = ⊥ :=
  (isPGroup_cyclic_complement_xSeries_tfae hG hC).out 2 1

/-- A cyclic subgroup `C` of order `p ^ n` has a complement in `G` iff
`∀ i, C ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i C`. -/
theorem isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_isCyclic {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) {C : Subgroup G} [IsCyclic C] {n : ℕ}
    (hC : Nat.card C = p ^ n) :
    (∃ T : Subgroup G, C.IsComplement' T) ↔
      ∀ i : ℕ, C ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i C :=
  (isPGroup_cyclic_complement_xSeries_tfae hG hC).out 2 3

/-- For cyclic `C` of order `p ^ n`, `C ⊓ xSeries p n (⊤ : Subgroup G) = ⊥` iff
`∀ i, C ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i C`. -/
theorem isPGroup_inf_top_xSeries_eq_bot_iff_forall_inf_top_xSeries_eq_of_isCyclic
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {C : Subgroup G} [IsCyclic C] {n : ℕ}
    (hC : Nat.card C = p ^ n) :
    C ⊓ xSeries p n (⊤ : Subgroup G) = ⊥ ↔
      ∀ i : ℕ, C ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i C :=
  (isPGroup_cyclic_complement_xSeries_tfae hG hC).out 1 3

end AbelianAndCyclic

/-! ### 7. Optimal Lower Central Series Containment -/

section GammaInX

open TauCeti.PermutationWreathProduct PaperLib.PermutationWreathProduct

private lemma lowerCentralSeries_le_ker_of_card_pow {p : ℕ} [Fact p.Prime] {G α : Type*}
    [Group G] [Finite α] (hG : IsPGroup p G) (φ : G →* Equiv.Perm α) {r : ℕ} (hr : 1 ≤ r)
    (hcard : Nat.card α = p ^ r) :
    (⊤ : Subgroup G).lowerCentralSeries (p ^ (r - 1)) ≤ φ.ker := by
  obtain ⟨P, hP⟩ := ((hG.to_subgroup ⊤).map φ).exists_le_sylow
  have hbotP : P.1.lowerCentralSeries (p ^ (r - 1)) = ⊥ := by
    rw [← P.1.top_subtype_lowerCentralSeries, lowerCentralSeries_sylow_perm_pow_eq_bot hr hcard P,
      Subgroup.map_bot]
  exact (Subgroup.map_eq_bot_iff _).mp <| map_lowerCentralSeries ⊤ φ _ ▸
    le_bot_iff.mp ((lowerCentralSeries_mono (p ^ (r - 1)) hP).trans_eq hbotP)

/-- **Lower central series containment in the $\mathcal{X}$-series**: for any finite `p`-group `G`
(`p` prime) and `1 ≤ i`, `(⊤ : Subgroup G).lowerCentralSeries (p ^ (i - 1)) ≤ xSeries p i ⊤`.
In Mathlib's `0`-indexed `Subgroup.lowerCentralSeries` (`lowerCentralSeries 0 = ⊤`), step
`p ^ (i - 1)` corresponds to the classical `1`-indexed term $\gamma_{p^{i - 1} + 1}(G)$. -/
theorem isPGroup_lowerCentralSeries_pow_pred_le_top_xSeries {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {i : ℕ} (hi : 1 ≤ i) :
    (⊤ : Subgroup G).lowerCentralSeries (p ^ (i - 1)) ≤ xSeries p i (⊤ : Subgroup G) := by
  have hp : p.Prime := Fact.out
  by_cases hne : (indexPowSet p i (⊤ : Subgroup G)).Nonempty
  · rw [xSeries_eq_sInf_of_nonempty hne]
    refine le_sInf fun H hH ↦
      (lowerCentralSeries_le_ker_of_card_pow hG (MulAction.toPermHom G (G ⧸ H)) hi
        (H.index_eq_card.symm.trans (mem_top_indexPowSet_iff.mp hH))).trans fun g hg ↦ ?_
    have hg1 := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) ((1 : G) : G ⧸ H)
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at hg1
    rw [mul_one] at hg1; simpa using inv_mem (QuotientGroup.eq.mp hg1)
  · obtain ⟨m, hm⟩ := hG.exists_card_eq
    have hlt : m < i := lt_of_not_ge fun hle ↦
      hne ((isPGroup_nonempty_indexPowSet_iff (hG.to_subgroup ⊤)).mpr
        (by rw [card_top, hm]; exact Nat.pow_le_pow_right hp.pos hle))
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simpa using hm.le)
      exact le_of_eq (Subsingleton.elim _ _)
    · let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
      have hker : φ.ker = ⊥ := eq_bot_iff.mpr fun g hg ↦ by
        simpa [φ] using Equiv.congr_fun (MonoidHom.mem_ker.mp hg) (1 : G)
      exact ((lowerCentralSeries_antitone ⊤ (Nat.pow_le_pow_right hp.pos (by omega))).trans
        (hker ▸ lowerCentralSeries_le_ker_of_card_pow hG φ hm_pos hm)).trans bot_le

/-- Every `iteratedCyclicWreath p i` (`p` prime) is a `p`-group. -/
theorem isPGroup_iteratedCyclicWreath (p i : ℕ) [Fact p.Prime] :
    IsPGroup p (iteratedCyclicWreath p i) :=
  IsPGroup.of_card (Nat.card_eq_fintype_card.trans (card_iteratedCyclicWreath_geom_sum p i))

/-- At depth `1 ≤ i`, `xSeries p i (⊤ : Subgroup (iteratedCyclicWreath p i)) = ⊥` (`p` prime). -/
theorem top_xSeries_iteratedCyclicWreath_eq_bot {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : 1 ≤ i) :
    xSeries p i (⊤ : Subgroup (iteratedCyclicWreath p i)) = ⊥ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  clear hi
  induction k with
  | zero =>
    have hcard : Nat.card (iteratedCyclicWreath p 1) = p ^ 1 := by
      rw [Nat.card_eq_fintype_card, card_iteratedCyclicWreath_geom_sum, Finset.sum_range_one,
        pow_zero]
    exact le_bot_iff.mp (xSeries_le_of_mem_indexPowSet
      (mem_top_indexPowSet_iff.mpr (index_bot.trans hcard)))
  | succ k ih =>
    let D := iteratedCyclicWreath p (k + 1)
    let W := TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)
    have : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    have hW : IsPGroup p W := isPGroup_iteratedCyclicWreath p (k + 2)
    let B : Subgroup W := (SemidirectProduct.inl : (ZMod p → D) →* W).range
    have hB_mem : B ∈ indexPowSet p 1 (⊤ : Subgroup W) := mem_top_indexPowSet_iff.mpr <| by
      change (SemidirectProduct.inl : (ZMod p → D) →* W).range.index = p ^ 1
      rw [SemidirectProduct.range_inl_eq_ker_rightHom, index_ker,
        MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective, card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]
    have hpow1 : p ^ ((k + 2) - (k + 1)) ≤ Nat.card (⊤ : Subgroup W) :=
      (show (k + 2) - (k + 1) = 1 by omega).symm ▸
        (isPGroup_nonempty_indexPowSet_iff (hW.to_subgroup ⊤)).mp ⟨B, hB_mem⟩
    refine le_bot_iff.mp
      (((isPGroup_xSeries_eq_sInf_image_indexPowSet (hW.to_subgroup ⊤) (by omega)
        hpow1).trans_le (?_ : _ ≤ xSeries p (k + 1) B)).trans_eq ?_)
    · rw [show (k + 2) - (k + 1) = 1 by omega]; exact sInf_le (Set.mem_image_of_mem _ hB_mem)
    · change xSeries p (k + 1) (SemidirectProduct.inl : (ZMod p → D) →* W).range = ⊥
      rw [← map_top_xSeries_of_injective SemidirectProduct.inl_injective,
        isPGroup_top_xSeries_pi
          (fun _ : ZMod p ↦ isPGroup_iteratedCyclicWreath p (k + 1)) (k + 1)]
      simp_rw [ih]
      rw [show (Subgroup.pi Set.univ fun _ : ZMod p ↦ (⊥ : Subgroup D)) = ⊥ from
        le_bot_iff.mp fun f hf ↦ mem_bot.mpr (funext fun x ↦ mem_bot.mp (hf x trivial)),
        Subgroup.map_bot]

/-- **Optimality of `p ^ (i - 1)` on `iteratedCyclicWreath p i`** (`1 ≤ i`, `k < p ^ (i - 1)`). -/
theorem not_lowerCentralSeries_le_top_xSeries_iteratedCyclicWreath {p : ℕ} [Fact p.Prime] {i : ℕ}
    (hi : 1 ≤ i) {k : ℕ} (hk : k < p ^ (i - 1)) :
    ¬ ((⊤ : Subgroup (iteratedCyclicWreath p i)).lowerCentralSeries k ≤
        xSeries p i (⊤ : Subgroup (iteratedCyclicWreath p i))) := by
  rw [top_xSeries_iteratedCyclicWreath_eq_bot hi, le_bot_iff]
  exact fun hbot ↦ lowerCentralSeries_pred_iteratedCyclicWreath_ne_bot hi
    (le_bot_iff.mp ((lowerCentralSeries_antitone ⊤ (by omega : k ≤ p ^ (i - 1) - 1)).trans_eq hbot))

/-- **Sharpness witness for `isPGroup_lowerCentralSeries_pow_pred_le_top_xSeries`**
(`1 ≤ i`). -/
theorem exists_isPGroup_top_xSeries_eq_bot_and_lowerCentralSeries_ne_bot {p : ℕ} [Fact p.Prime]
    {i : ℕ} (hi : 1 ≤ i) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsPGroup p G ∧
      xSeries p i (⊤ : Subgroup G) = ⊥ ∧
      (⊤ : Subgroup G).lowerCentralSeries (p ^ (i - 1)) = ⊥ ∧
      ∀ k < p ^ (i - 1),
        ¬ ((⊤ : Subgroup G).lowerCentralSeries k ≤ xSeries p i (⊤ : Subgroup G)) :=
  ⟨iteratedCyclicWreath p i, inferInstance, inferInstance, isPGroup_iteratedCyclicWreath p i,
    top_xSeries_iteratedCyclicWreath_eq_bot hi, lowerCentralSeries_iteratedCyclicWreath_eq_bot hi,
    fun _ hk ↦ not_lowerCentralSeries_le_top_xSeries_iteratedCyclicWreath hi hk⟩

end GammaInX

/-! ### 8. Frattini Commutator Bound for $2$-Groups and Odd-Prime Counterexample -/

section TwoGroups

open TauCeti.PermutationWreathProduct PaperLib.PermutationWreathProduct

/-- For any group `G`, `⁅(⊤ : Subgroup G), (⊤ : Subgroup G).agemo 2 1⁆` is contained in
`(_root_.commutator G).agemo 2 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2`. -/
theorem commutator_top_agemo_two_one_le (G : Type*) [Group G] :
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G).agemo 2 1⁆ ≤
      (_root_.commutator G).agemo 2 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let L : Subgroup G := (_root_.commutator G).agemo 2 1 ⊔ (⊤ : Subgroup G).lowerCentralSeries 2
  let π : G →* G ⧸ L := QuotientGroup.mk' L
  have hle_center : (⊤ : Subgroup G).agemo 2 1 ≤ (center (G ⧸ L)).comap π := by
    refine agemo_le_iff.mpr fun x _ ↦ ?_
    rw [mem_comap, mem_center_iff]
    intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L q; apply Commute.eq
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk', show ⁅g, x ^ (2 ^ 1)⁆ =
        (⁅g, x⁆ * ⁅⁅g, x⁆, x⁆⁻¹ * ⁅g, x⁆⁻¹) * ⁅g, x⁆ ^ (2 ^ 1) by
          simp only [commutatorElement_def, pow_one, sq]; group]
    have hu_comm : ⁅g, x⁆ ∈ _root_.commutator G :=
      _root_.commutator_def G ▸ commutator_mem_commutator (mem_top g) (mem_top x)
    have hux_lcs2 : ⁅⁅g, x⁆, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
      commutator_mem_commutator (commutator_mem_commutator (mem_top g) (mem_top x)) (mem_top x)
    exact L.mul_mem (mem_sup_right <|
      (inferInstance : ((⊤ : Subgroup G).lowerCentralSeries 2).Normal).conj_mem _
        (inv_mem hux_lcs2) ⁅g, x⁆) (mem_sup_left (pow_mem_agemo hu_comm))
  refine commutator_le.mpr fun g _ y hy ↦ ?_
  change ⁅g, y⁆ ∈ L
  rw [← QuotientGroup.ker_mk' L, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_commute]
  exact mem_center_iff.mp (hle_center hy) (π g)

/-- **Frattini commutator bound for finite `2`-groups**:
`⁅(⊤ : Subgroup G), frattini G⁆ ≤ xSeries 2 2 (⊤ : Subgroup G)`. -/
theorem isPGroup_commutator_top_frattini_le_top_xSeries_two {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : ⁅(⊤ : Subgroup G), frattini G⁆ ≤ xSeries 2 2 (⊤ : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlcs2 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ xSeries 2 2 (⊤ : Subgroup G) :=
    isPGroup_lowerCentralSeries_pow_pred_le_top_xSeries hG (i := 2) (by decide)
  rw [hG.frattini_eq_top_agemo_sup_commutator, commutator_sup_left]
  refine sup_le ((commutator_top_agemo_two_one_le G).trans (sup_le ?_ hlcs2)) ?_
  · have hmap := map_mono (f := (frattini G).subtype)
      (hG.to_subgroup (frattini G)).top_agemo_one_le_frattini
    rw [map_agemo, ← MonoidHom.range_eq_map, (frattini G).range_subtype] at hmap
    have hfs2 : frattiniSeries 2 (⊤ : Subgroup G) =
        (frattini ↥(frattini G)).map (frattini G).subtype :=
      (frattiniSeries_succ 1 ⊤).trans (congrArg (fun K : Subgroup G ↦ (frattini ↥K).map K.subtype)
        (top_frattiniSeries_one (G := G)))
    exact (agemo_mono hG.commutator_le_frattini).trans
      ((hmap.trans_eq hfs2.symm).trans
        (isPGroup_frattiniSeries_le_xSeries (hG.to_subgroup ⊤) 2))
  · exact (by rw [commutator_comm, lowerCentralSeries_succ, lowerCentralSeries_succ,
      lowerCentralSeries_zero, _root_.commutator_def] :
        ⁅(⊤ : Subgroup G), _root_.commutator G⁆ = (⊤ : Subgroup G).lowerCentralSeries 2).trans_le
      hlcs2

/-- **Odd-prime failure (`2 < p`)** on `iteratedCyclicWreath p 2` ($C_p \wr C_p$). -/
theorem not_commutator_top_frattini_le_top_xSeries_two_iteratedCyclicWreath {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) :
    ¬ (⁅(⊤ : Subgroup (iteratedCyclicWreath p 2)), frattini (iteratedCyclicWreath p 2)⁆ ≤
        xSeries p 2 (⊤ : Subgroup (iteratedCyclicWreath p 2))) := fun hle ↦ by
  have hlcs1_le : (⊤ : Subgroup (iteratedCyclicWreath p 2)).lowerCentralSeries 1 ≤
      frattini (iteratedCyclicWreath p 2) := by
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero, ← _root_.commutator_def]
    exact (isPGroup_iteratedCyclicWreath p 2).commutator_le_frattini
  exact not_lowerCentralSeries_le_top_xSeries_iteratedCyclicWreath (p := p) (i := 2) (by decide)
    (show 2 < p ^ (2 - 1) by simpa using hp) <| by
      rw [lowerCentralSeries_succ, commutator_comm]
      exact (commutator_mono le_rfl hlcs1_le).trans hle

/-- For every odd prime `p > 2`, `frattini (iteratedCyclicWreath p 2)` is not central. -/
theorem not_frattini_le_center_iteratedCyclicWreath_two {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ¬ (frattini (iteratedCyclicWreath p 2) ≤ center (iteratedCyclicWreath p 2)) := fun hle ↦
  not_commutator_top_frattini_le_top_xSeries_two_iteratedCyclicWreath hp
    (((commutator_mono le_rfl hle).trans_eq
      (commutator_top_left_eq_bot_iff_le_center.mpr le_rfl)).trans bot_le)

/-- Existential odd-prime counterexample packaging `iteratedCyclicWreath p 2` for `2 < p`. -/
theorem exists_isPGroup_not_commutator_top_frattini_le_top_xSeries_two {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsPGroup p G ∧
      xSeries p 2 (⊤ : Subgroup G) = ⊥ ∧
      ¬ (⁅(⊤ : Subgroup G), frattini G⁆ ≤ xSeries p 2 (⊤ : Subgroup G)) :=
  ⟨iteratedCyclicWreath p 2, inferInstance, inferInstance, isPGroup_iteratedCyclicWreath p 2,
    top_xSeries_iteratedCyclicWreath_eq_bot (by decide),
    not_commutator_top_frattini_le_top_xSeries_two_iteratedCyclicWreath hp⟩

end TwoGroups

end Papers.arxiv_2212_02217

end
