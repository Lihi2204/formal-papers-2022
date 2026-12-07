module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.Minimal
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.GroupTheory.IndexNormal

/-!
# Subgroup-Closed Classes, Subgroup Counting Quantities, and Basic Observations

This module defines subgroup-closed classes of finite groups, the five subgroup counting and
minimal-maximal-order quantities (`aCount`, `bCount`, `cCount`, `supX`, `nsupX`), the congruence
condition predicates (`CondA`, `CondB`, `CondC`, `CondB1`, `CondB2`), the basic observations
connecting them, and canonical subgroup-closed classes (abelian groups, abelian groups of bounded
exponent, and elementary abelian groups). All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Subgroup-Closed Classes and Maximal Subgroups -/

/-- A predicate on finite groups (equipped with `Group` and `Finite` instances). -/
abbrev FiniteGroupClass.{v} := ∀ (K : Type v) [Group K] [Finite K], Prop

/-- A class of finite groups `X` is subgroup-closed when it is closed under group isomorphisms
and passing to subgroups. -/
class IsSubgroupClosed.{v} (X : FiniteGroupClass.{v}) : Prop where
  /-- Closure under group isomorphisms. -/
  iso_closed : ∀ {K L : Type v} [Group K] [Finite K] [Group L] [Finite L],
    (K ≃* L) → X K → X L
  /-- Closure under subgroups. -/
  subgroup_closed : ∀ {K : Type v} [Group K] [Finite K] (H : Subgroup K),
    X K → X ↥H

section ClassAPI

variable (X : FiniteGroupClass.{u}) {G : Type u} [Group G] [Finite G]

/-- A subgroup `H` of a finite group `G` belongs to the class `X` when `↥H` lies in `X`. -/
def IsXSubgroup (H : Subgroup G) : Prop :=
  X ↥H

theorem isXSubgroup_def (H : Subgroup G) : IsXSubgroup X H = X ↥H := by
  rfl

@[simp]
theorem isXSubgroup_iff (H : Subgroup G) : IsXSubgroup X H ↔ X ↥H := by
  rfl

/-- Subgroup-closedness on subgroups of a fixed finite ambient group. -/
theorem IsXSubgroup.mono {X : FiniteGroupClass.{u}} [IsSubgroupClosed X] {H K : Subgroup G}
    (hHK : H ≤ K) (hK : IsXSubgroup X K) : IsXSubgroup X H :=
  IsSubgroupClosed.iso_closed (Subgroup.subgroupOfEquivOfLe hHK)
    (IsSubgroupClosed.subgroup_closed (H.subgroupOf K) hK)

/-- Pushing an `X`-subgroup forward along a group isomorphism preserves membership in `X`. -/
theorem IsXSubgroup.map_mulEquiv {X : FiniteGroupClass.{u}} [IsSubgroupClosed X]
    {G' : Type u} [Group G'] [Finite G'] (e : G ≃* G') {H : Subgroup G}
    (hH : IsXSubgroup X H) : IsXSubgroup X (H.map e.toMonoidHom) :=
  IsSubgroupClosed.iso_closed (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective) hH

/-- Membership of `H.map e` in `X` is equivalent to membership of `H` in `X` for an isomorphism. -/
theorem isXSubgroup_map_mulEquiv_iff [IsSubgroupClosed X] {G' : Type u} [Group G'] [Finite G']
    (e : G ≃* G') (H : Subgroup G) : IsXSubgroup X (H.map e.toMonoidHom) ↔ IsXSubgroup X H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h1 := h.map_mulEquiv e.symm
  rw [Subgroup.map_map] at h1
  have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x; simp
  simpa [hid] using h1

/-- Conjugates of an `X`-subgroup are `X`-subgroups. -/
theorem IsXSubgroup.conj {X : FiniteGroupClass.{u}} [IsSubgroupClosed X] {H : Subgroup G}
    (hH : IsXSubgroup X H) (g : G) : IsXSubgroup X (H.map (MulAut.conj g).toMonoidHom) :=
  hH.map_mulEquiv (MulAut.conj g)

/-- Viewing `H ≤ K` as a subgroup of `K` preserves membership in `X`. -/
theorem isXSubgroup_subgroupOf_iff [IsSubgroupClosed X] {H K : Subgroup G} (hHK : H ≤ K) :
    IsXSubgroup X (H.subgroupOf K) ↔ IsXSubgroup X H :=
  ⟨IsSubgroupClosed.iso_closed (Subgroup.subgroupOfEquivOfLe hHK),
    IsSubgroupClosed.iso_closed (Subgroup.subgroupOfEquivOfLe hHK).symm⟩

/-- Mapping a subgroup of `M` into the ambient group `G` preserves membership in `X`. -/
theorem isXSubgroup_map_subtype_iff [IsSubgroupClosed X] {M : Subgroup G} (K : Subgroup M) :
    IsXSubgroup X (K.map M.subtype) ↔ IsXSubgroup X K :=
  ⟨IsSubgroupClosed.iso_closed (Subgroup.equivMapOfInjective K M.subtype M.subtype_injective).symm,
    IsSubgroupClosed.iso_closed (Subgroup.equivMapOfInjective K M.subtype M.subtype_injective)⟩

/-- The top subgroup `⊤` belongs to `X` if and only if the ambient group `G` does. -/
theorem isXSubgroup_top_iff [IsSubgroupClosed X] : IsXSubgroup X (⊤ : Subgroup G) ↔ X G :=
  ⟨IsSubgroupClosed.iso_closed Subgroup.topEquiv,
    IsSubgroupClosed.iso_closed Subgroup.topEquiv.symm⟩

/-- A subgroup `H` of `G` is a maximal `X`-subgroup if it is maximal among `X`-subgroups of `G`. -/
def IsMaximalXSubgroup (H : Subgroup G) : Prop :=
  Maximal (IsXSubgroup X) H

theorem isMaximalXSubgroup_def (H : Subgroup G) :
    IsMaximalXSubgroup X H = Maximal (IsXSubgroup X) H := by
  rfl

/-- Characterization of maximal `X`-subgroups via containment. -/
theorem isMaximalXSubgroup_iff {H : Subgroup G} :
    IsMaximalXSubgroup X H ↔
      IsXSubgroup X H ∧ ∀ K : Subgroup G, IsXSubgroup X K → H ≤ K → K = H := by
  simp only [IsMaximalXSubgroup, maximal_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun K hK hle ↦ (h2 hK hle).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun K hK hle ↦ (h2 K hK hle).symm⟩⟩

/-- Characterization of maximal `X`-subgroups via strict overgroups. -/
theorem isMaximalXSubgroup_iff_forall_lt {H : Subgroup G} :
    IsMaximalXSubgroup X H ↔ IsXSubgroup X H ∧ ∀ K : Subgroup G, H < K → ¬ IsXSubgroup X K := by
  simp only [IsMaximalXSubgroup, maximal_iff_forall_gt]

theorem IsMaximalXSubgroup.isXSubgroup {X : FiniteGroupClass.{u}} {H : Subgroup G}
    (hH : IsMaximalXSubgroup X H) : IsXSubgroup X H :=
  hH.prop

theorem IsMaximalXSubgroup.eq_of_le {X : FiniteGroupClass.{u}} {H K : Subgroup G}
    (hH : IsMaximalXSubgroup X H) (hK : IsXSubgroup X K) (hle : H ≤ K) : K = H :=
  (isMaximalXSubgroup_iff X).mp hH |>.2 K hK hle

theorem IsMaximalXSubgroup.not_isXSubgroup_of_lt {X : FiniteGroupClass.{u}} {H K : Subgroup G}
    (hH : IsMaximalXSubgroup X H) (hlt : H < K) : ¬ IsXSubgroup X K :=
  (isMaximalXSubgroup_iff_forall_lt X).mp hH |>.2 K hlt

/-- A subgroup `H` of `G` is a maximal normal `X`-subgroup if it is maximal among normal
`X`-subgroups of `G`. -/
def IsMaximalNormalXSubgroup (H : Subgroup G) : Prop :=
  Maximal (fun K : Subgroup G ↦ K.Normal ∧ IsXSubgroup X K) H

theorem isMaximalNormalXSubgroup_def (H : Subgroup G) :
    IsMaximalNormalXSubgroup X H =
      Maximal (fun K : Subgroup G ↦ K.Normal ∧ IsXSubgroup X K) H := by
  rfl

/-- Characterization of maximal normal `X`-subgroups via containment. -/
theorem isMaximalNormalXSubgroup_iff {H : Subgroup G} :
    IsMaximalNormalXSubgroup X H ↔
      H.Normal ∧ IsXSubgroup X H ∧
        ∀ K : Subgroup G, K.Normal → IsXSubgroup X K → H ≤ K → K = H := by
  simp only [IsMaximalNormalXSubgroup, maximal_iff]
  refine ⟨fun ⟨⟨hN, hX⟩, hmax⟩ ↦ ⟨hN, hX, fun K hKN hKX hle ↦ (hmax ⟨hKN, hKX⟩ hle).symm⟩, ?_⟩
  rintro ⟨hN, hX, hmax⟩
  exact ⟨⟨hN, hX⟩, fun K ⟨hKN, hKX⟩ hle ↦ (hmax K hKN hKX hle).symm⟩

theorem IsMaximalNormalXSubgroup.normal {X : FiniteGroupClass.{u}} {H : Subgroup G}
    (hH : IsMaximalNormalXSubgroup X H) : H.Normal :=
  hH.prop.1

theorem IsMaximalNormalXSubgroup.isXSubgroup {X : FiniteGroupClass.{u}} {H : Subgroup G}
    (hH : IsMaximalNormalXSubgroup X H) : IsXSubgroup X H :=
  hH.prop.2

theorem IsMaximalNormalXSubgroup.eq_of_le {X : FiniteGroupClass.{u}} {H K : Subgroup G}
    (hH : IsMaximalNormalXSubgroup X H) (hKN : K.Normal) (hKX : IsXSubgroup X K) (hle : H ≤ K) :
    K = H :=
  (isMaximalNormalXSubgroup_iff X).mp hH |>.2.2 K hKN hKX hle

private lemma natCard_lt_natCard_of_lt {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have hmul : H.relIndex K * Nat.card H = Nat.card K := by
    have := Subgroup.relIndex_mul_card (H := H) (K := K)
    rwa [inf_eq_left.mpr h.le] at this
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hne1 : H.relIndex K ≠ 1 := by
    intro h1
    rw [Subgroup.relIndex, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at h1
    exact h.not_ge h1
  have hri_pos : 0 < H.relIndex K := by
    by_contra h0
    have h0' : H.relIndex K = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hmul
    exact Nat.card_pos.ne' hmul.symm
  have hgt1 : 1 < H.relIndex K := Nat.lt_of_le_of_ne hri_pos (Ne.symm hne1)
  calc Nat.card H = 1 * Nat.card H := (one_mul _).symm
    _ < H.relIndex K * Nat.card H := Nat.mul_lt_mul_of_pos_right hgt1 hpos
    _ = Nat.card K := hmul

private lemma finite_subgroup : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

private lemma exists_maximal_of_pred {P : Subgroup G → Prop} {H : Subgroup G} (hH : P H) :
    ∃ M : Subgroup G, H ≤ M ∧ Maximal P M := by
  classical
  have : Finite (Subgroup G) := finite_subgroup
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let s : Finset (Subgroup G) := Finset.univ.filter (fun K ↦ H ≤ K ∧ P K)
  have hne : s.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hH⟩⟩
  obtain ⟨M, hMs, hmax⟩ := s.exists_max_image (fun K : Subgroup G ↦ Nat.card K) hne
  obtain ⟨_, hHM, hPM⟩ := Finset.mem_filter.mp hMs
  refine ⟨M, hHM, maximal_iff_forall_gt.mpr ⟨hPM, fun K hMK hPK ↦ ?_⟩⟩
  have hlt := natCard_lt_natCard_of_lt hMK
  have hle := hmax K (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hHM.trans hMK.le, hPK⟩)
  omega

/-- Every `X`-subgroup of a finite group is contained in a maximal `X`-subgroup. -/
theorem exists_maximalXSubgroup_ge {H : Subgroup G} (hH : IsXSubgroup X H) :
    ∃ M : Subgroup G, H ≤ M ∧ IsMaximalXSubgroup X M :=
  exists_maximal_of_pred hH

/-- Every normal `X`-subgroup of a finite group is contained in a maximal normal `X`-subgroup. -/
theorem exists_maximalNormalXSubgroup_ge {H : Subgroup G} (hN : H.Normal) (hH : IsXSubgroup X H) :
    ∃ M : Subgroup G, H ≤ M ∧ IsMaximalNormalXSubgroup X M :=
  exists_maximal_of_pred (P := fun K ↦ K.Normal ∧ IsXSubgroup X K) ⟨hN, hH⟩

/-! ### Counting Quantities and Minimal Maximal Orders -/

/-- The number of `X`-subgroups strictly containing `H` with index `p` over `H`. -/
noncomputable def aCount (p : ℕ) (H : Subgroup G) : ℕ :=
  Nat.card {K : Subgroup G | H < K ∧ IsXSubgroup X K ∧ Nat.card K = p * Nat.card H}

/-- The number of maximal `X`-subgroups of `G` containing `H`. -/
noncomputable def bCount (H : Subgroup G) : ℕ :=
  Nat.card {K : Subgroup G | H ≤ K ∧ IsMaximalXSubgroup X K}

/-- The number of `X`-subgroups of `G` containing `H` and having order `p ^ k`. -/
noncomputable def cCount (p k : ℕ) (H : Subgroup G) : ℕ :=
  Nat.card {K : Subgroup G | H ≤ K ∧ IsXSubgroup X K ∧ Nat.card K = p ^ k}

/-- The minimum order of a maximal `X`-subgroup of `G` containing `H`. -/
noncomputable def supX (H : Subgroup G) : ℕ :=
  sInf {n : ℕ | ∃ K : Subgroup G, H ≤ K ∧ IsMaximalXSubgroup X K ∧ Nat.card K = n}

/-- The minimum order of a maximal normal `X`-subgroup of `G` containing `H`. -/
noncomputable def nsupX (H : Subgroup G) : ℕ :=
  sInf {n : ℕ | ∃ K : Subgroup G, H ≤ K ∧ IsMaximalNormalXSubgroup X K ∧ Nat.card K = n}

theorem aCount_def (p : ℕ) (H : Subgroup G) :
    aCount X p H =
      Nat.card {K : Subgroup G | H < K ∧ IsXSubgroup X K ∧ Nat.card K = p * Nat.card H} := by
  rfl

theorem bCount_def (H : Subgroup G) :
    bCount X H = Nat.card {K : Subgroup G | H ≤ K ∧ IsMaximalXSubgroup X K} := by
  rfl

theorem cCount_def (p k : ℕ) (H : Subgroup G) :
    cCount X p k H =
      Nat.card {K : Subgroup G | H ≤ K ∧ IsXSubgroup X K ∧ Nat.card K = p ^ k} := by
  rfl

theorem supX_def (H : Subgroup G) :
    supX X H =
      sInf {n : ℕ | ∃ K : Subgroup G, H ≤ K ∧ IsMaximalXSubgroup X K ∧ Nat.card K = n} := by
  rfl

theorem nsupX_def (H : Subgroup G) :
    nsupX X H =
      sInf {n : ℕ | ∃ K : Subgroup G, H ≤ K ∧ IsMaximalNormalXSubgroup X K ∧ Nat.card K = n} := by
  rfl

/-- When `H ≤ K` in a finite group, `H.relIndex K = p` is equivalent to `|K| = p * |H|`. -/
theorem relIndex_eq_iff_card_eq_mul {H K : Subgroup G} (hHK : H ≤ K) (p : ℕ) :
    H.relIndex K = p ↔ Nat.card K = p * Nat.card H := by
  have hmul : H.relIndex K * Nat.card H = Nat.card K := by
    have := Subgroup.relIndex_mul_card (H := H) (K := K)
    rwa [inf_eq_left.mpr hHK] at this
  have hpos : 0 < Nat.card H := Nat.card_pos
  exact ⟨fun h ↦ by rw [← hmul, h], fun h ↦ Nat.eq_of_mul_eq_mul_right hpos (hmul.trans h)⟩

/-- Express `aCount` directly in terms of relative index `H.relIndex K = p`. -/
theorem aCount_eq_card_relIndex (p : ℕ) (H : Subgroup G) :
    aCount X p H =
      Nat.card {K : Subgroup G | H < K ∧ IsXSubgroup X K ∧ H.relIndex K = p} := by
  rw [aCount_def]
  exact congrArg (fun S : Set (Subgroup G) ↦ Nat.card S) (by
    ext K
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (relIndex_eq_iff_card_eq_mul h1.le p).mpr h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (relIndex_eq_iff_card_eq_mul h1.le p).mp h3⟩⟩)

/-- For `2 ≤ p`, strict inclusion `H < K` in `aCount` is automatic from `H ≤ K` and
`|K| = p * |H|`. -/
theorem aCount_eq_card_le_of_two_le {p : ℕ} (hp : 2 ≤ p) (H : Subgroup G) :
    aCount X p H =
      Nat.card {K : Subgroup G | H ≤ K ∧ IsXSubgroup X K ∧ Nat.card K = p * Nat.card H} := by
  rw [aCount_def]
  exact congrArg (fun S : Set (Subgroup G) ↦ Nat.card S) (by
    ext K
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h2, h3⟩⟩
    refine lt_of_le_of_ne h1 ?_
    rintro rfl
    have hpos : 0 < Nat.card H := Nat.card_pos
    have : 1 * Nat.card H < p * Nat.card H := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    omega)

/-- `aCount X p H ≠ 0` if and only if there is an `X`-overgroup of `H` of index `p`. -/
theorem aCount_ne_zero_iff (p : ℕ) (H : Subgroup G) :
    aCount X p H ≠ 0 ↔
      ∃ K : Subgroup G, H < K ∧ IsXSubgroup X K ∧ Nat.card K = p * Nat.card H := by
  have : Finite (Subgroup G) := finite_subgroup
  rw [aCount_def, ne_eq, Nat.card_eq_zero]
  simp only [not_or, not_isEmpty_iff, not_infinite_iff_finite,
    Set.nonempty_coe_sort, Set.Nonempty, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- `bCount X H = 1` when `H` is a maximal `X`-subgroup. -/
theorem bCount_eq_one_of_maximal {H : Subgroup G} (hH : IsMaximalXSubgroup X H) :
    bCount X H = 1 := by
  rw [bCount_def]
  have hset : {K : Subgroup G | H ≤ K ∧ IsMaximalXSubgroup X K} = {H} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hle, hK⟩ ↦ hH.eq_of_le hK.isXSubgroup hle,
      fun hEq ↦ by subst hEq; exact ⟨le_rfl, hH⟩⟩
  rw [hset]
  exact Nat.card_unique

/-- `bCount X H = 0` when `H` is not an `X`-subgroup. -/
theorem bCount_eq_zero_of_not_isXSubgroup [IsSubgroupClosed X] {H : Subgroup G}
    (hH : ¬ IsXSubgroup X H) : bCount X H = 0 := by
  rw [bCount_def, Nat.card_eq_zero]
  left
  exact ⟨fun ⟨_, hle, hK⟩ ↦ hH (hK.isXSubgroup.mono hle)⟩

/-- `bCount X H` is positive whenever `H` is an `X`-subgroup. -/
theorem bCount_pos_of_isXSubgroup {H : Subgroup G} (hH : IsXSubgroup X H) :
    0 < bCount X H := by
  have : Finite (Subgroup G) := finite_subgroup
  obtain ⟨M, hHM, hM⟩ := exists_maximalXSubgroup_ge X hH
  rw [bCount_def, Nat.card_pos_iff]
  exact ⟨⟨⟨M, hHM, hM⟩⟩, inferInstance⟩

/-- `cCount X p k H = 1` when `H` is an `X`-subgroup of order `p ^ k`. -/
theorem cCount_self_eq_one {p k : ℕ} {H : Subgroup G} (hH : IsXSubgroup X H)
    (hcard : Nat.card H = p ^ k) : cCount X p k H = 1 := by
  rw [cCount_def]
  have hset : {K : Subgroup G | H ≤ K ∧ IsXSubgroup X K ∧ Nat.card K = p ^ k} = {H} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hle, _, hKcard⟩ ↦ ?_, fun hEq ↦ by subst hEq; exact ⟨le_rfl, hH, hcard⟩⟩
    by_contra hne
    have hlt : H < K := lt_of_le_of_ne hle (Ne.symm hne)
    have := natCard_lt_natCard_of_lt hlt
    omega
  rw [hset]
  exact Nat.card_unique

/-- `cCount X p k H = 0` when `H` is not an `X`-subgroup. -/
theorem cCount_eq_zero_of_not_isXSubgroup [IsSubgroupClosed X] {p k : ℕ} {H : Subgroup G}
    (hH : ¬ IsXSubgroup X H) : cCount X p k H = 0 := by
  rw [cCount_def, Nat.card_eq_zero]
  left
  exact ⟨fun ⟨_, hle, hK, _⟩ ↦ hH (hK.mono hle)⟩

/-- `supX X H` is attained by some maximal `X`-subgroup containing `H`. -/
theorem exists_maximal_card_eq_supX {H : Subgroup G} (hH : IsXSubgroup X H) :
    ∃ K : Subgroup G, H ≤ K ∧ IsMaximalXSubgroup X K ∧ Nat.card K = supX X H := by
  obtain ⟨M, hHM, hM⟩ := exists_maximalXSubgroup_ge X hH
  have hne :
      {n : ℕ | ∃ K : Subgroup G, H ≤ K ∧ IsMaximalXSubgroup X K ∧ Nat.card K = n}.Nonempty :=
    ⟨Nat.card M, M, hHM, hM, rfl⟩
  exact Nat.sInf_mem hne

/-- For any `X`-subgroup `H`, `|H| ≤ supX X H`. -/
theorem card_le_supX {H : Subgroup G} (hH : IsXSubgroup X H) : Nat.card H ≤ supX X H := by
  obtain ⟨K, hHK, _, hKcard⟩ := exists_maximal_card_eq_supX X hH
  rw [← hKcard]
  rcases eq_or_lt_of_le hHK with rfl | hlt
  · exact le_rfl
  · exact (natCard_lt_natCard_of_lt hlt).le

/-- `supX X H ≤ |K|` for every maximal `X`-subgroup `K` containing `H`. -/
theorem supX_le_of_maximal {H K : Subgroup G} (hHK : H ≤ K) (hK : IsMaximalXSubgroup X K) :
    supX X H ≤ Nat.card K :=
  Nat.sInf_le ⟨K, hHK, hK, rfl⟩

/-- `supX X H = |H|` when `H` is a maximal `X`-subgroup. -/
theorem supX_eq_card_of_maximal {H : Subgroup G} (hH : IsMaximalXSubgroup X H) :
    supX X H = Nat.card H :=
  le_antisymm (supX_le_of_maximal X le_rfl hH) (card_le_supX X hH.isXSubgroup)

/-- An `X`-subgroup `H` is maximal if and only if `supX X H = |H|`. -/
theorem supX_eq_card_iff_maximal {H : Subgroup G} (hH : IsXSubgroup X H) :
    supX X H = Nat.card H ↔ IsMaximalXSubgroup X H := by
  refine ⟨fun hEq ↦ ?_, supX_eq_card_of_maximal X⟩
  obtain ⟨K, hHK, hK, hKcard⟩ := exists_maximal_card_eq_supX X hH
  rcases eq_or_lt_of_le hHK with rfl | hlt
  · exact hK
  · have := natCard_lt_natCard_of_lt hlt
    omega

/-- `nsupX X H` is attained by some maximal normal `X`-subgroup containing `H`. -/
theorem exists_maximalNormal_card_eq_nsupX {H : Subgroup G} (hN : H.Normal)
    (hH : IsXSubgroup X H) :
    ∃ K : Subgroup G, H ≤ K ∧ IsMaximalNormalXSubgroup X K ∧ Nat.card K = nsupX X H := by
  obtain ⟨M, hHM, hM⟩ := exists_maximalNormalXSubgroup_ge X hN hH
  have hne :
      {n : ℕ | ∃ K : Subgroup G, H ≤ K ∧ IsMaximalNormalXSubgroup X K ∧ Nat.card K = n}.Nonempty :=
    ⟨Nat.card M, M, hHM, hM, rfl⟩
  exact Nat.sInf_mem hne

/-- For any normal `X`-subgroup `H`, `|H| ≤ nsupX X H`. -/
theorem card_le_nsupX {H : Subgroup G} (hN : H.Normal) (hH : IsXSubgroup X H) :
    Nat.card H ≤ nsupX X H := by
  obtain ⟨K, hHK, _, hKcard⟩ := exists_maximalNormal_card_eq_nsupX X hN hH
  rw [← hKcard]
  rcases eq_or_lt_of_le hHK with rfl | hlt
  · exact le_rfl
  · exact (natCard_lt_natCard_of_lt hlt).le

/-- `nsupX X H ≤ |K|` for every maximal normal `X`-subgroup `K` containing `H`. -/
theorem nsupX_le_of_maximalNormal {H K : Subgroup G} (hHK : H ≤ K)
    (hK : IsMaximalNormalXSubgroup X K) : nsupX X H ≤ Nat.card K :=
  Nat.sInf_le ⟨K, hHK, hK, rfl⟩

/-- `nsupX X H = |H|` when `H` is a maximal normal `X`-subgroup. -/
theorem nsupX_eq_card_of_maximalNormal {H : Subgroup G} (hH : IsMaximalNormalXSubgroup X H) :
    nsupX X H = Nat.card H :=
  le_antisymm (nsupX_le_of_maximalNormal X le_rfl hH) (card_le_nsupX X hH.normal hH.isXSubgroup)

/-- A normal `X`-subgroup `H` is maximal normal if and only if `nsupX X H = |H|`. -/
theorem nsupX_eq_card_iff_maximalNormal {H : Subgroup G} (hN : H.Normal)
    (hH : IsXSubgroup X H) : nsupX X H = Nat.card H ↔ IsMaximalNormalXSubgroup X H := by
  refine ⟨fun hEq ↦ ?_, nsupX_eq_card_of_maximalNormal X⟩
  obtain ⟨K, hHK, hK, hKcard⟩ := exists_maximalNormal_card_eq_nsupX X hN hH
  rcases eq_or_lt_of_le hHK with rfl | hlt
  · exact hK
  · have := natCard_lt_natCard_of_lt hlt
    omega

end ClassAPI

section Conditions

variable (X : FiniteGroupClass.{u})

/-! ### Main Congruence Conditions -/

/-- Every `X`-subgroup `H` of `G` with `aCount X p H ≠ 0` satisfies `aCount X p H ≡ 1 [MOD p]`. -/
def CondA (p : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ H : Subgroup G, IsXSubgroup X H → aCount X p H ≠ 0 → aCount X p H ≡ 1 [MOD p]

/-- Every `X`-subgroup `H` of `G` satisfies `bCount X H ≡ 1 [MOD p]`. -/
def CondB (p : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ H : Subgroup G, IsXSubgroup X H → bCount X H ≡ 1 [MOD p]

/-- Every `X`-subgroup `H` of `G` and every `k` with `|H| ≤ p ^ k ≤ supX X H` satisfies
`cCount X p k H ≡ 1 [MOD p]`. -/
def CondC (p : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ H : Subgroup G, IsXSubgroup X H → ∀ k : ℕ,
    Nat.card H ≤ p ^ k → p ^ k ≤ supX X H → cCount X p k H ≡ 1 [MOD p]

/-- Every maximal normal `X`-subgroup of `G` is also a maximal `X`-subgroup of `G`. -/
def CondB1 (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ H : Subgroup G, IsMaximalNormalXSubgroup X H → IsMaximalXSubgroup X H

/-- Every normal `X`-subgroup `H` of `G` and every `k` with `|H| ≤ p ^ k ≤ nsupX X H` satisfies
`cCount X p k H ≡ 1 [MOD p]`. -/
def CondB2 (p : ℕ) (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ H : Subgroup G, H.Normal → IsXSubgroup X H → ∀ k : ℕ,
    Nat.card H ≤ p ^ k → p ^ k ≤ nsupX X H → cCount X p k H ≡ 1 [MOD p]

theorem condA_iff (p : ℕ) (G : Type u) [Group G] [Finite G] :
    CondA X p G ↔
      ∀ H : Subgroup G, IsXSubgroup X H → aCount X p H ≠ 0 → aCount X p H ≡ 1 [MOD p] := by
  rfl

theorem condB_iff (p : ℕ) (G : Type u) [Group G] [Finite G] :
    CondB X p G ↔ ∀ H : Subgroup G, IsXSubgroup X H → bCount X H ≡ 1 [MOD p] := by
  rfl

theorem condC_iff (p : ℕ) (G : Type u) [Group G] [Finite G] :
    CondC X p G ↔
      ∀ H : Subgroup G, IsXSubgroup X H → ∀ k : ℕ,
        Nat.card H ≤ p ^ k → p ^ k ≤ supX X H → cCount X p k H ≡ 1 [MOD p] := by
  rfl

theorem condB1_iff (G : Type u) [Group G] [Finite G] :
    CondB1 X G ↔ ∀ H : Subgroup G, IsMaximalNormalXSubgroup X H → IsMaximalXSubgroup X H := by
  rfl

theorem condB2_iff (p : ℕ) (G : Type u) [Group G] [Finite G] :
    CondB2 X p G ↔
      ∀ H : Subgroup G, H.Normal → IsXSubgroup X H → ∀ k : ℕ,
        Nat.card H ≤ p ^ k → p ^ k ≤ nsupX X H → cCount X p k H ≡ 1 [MOD p] := by
  rfl

end Conditions

section ClassAPI

variable (X : FiniteGroupClass.{u}) {G : Type u} [Group G] [Finite G]

/-! ### Basic Observations on Counting Quantities -/

/-- In a finite `p`-group, any overgroup `K` of `H` with `|K| = p * |H|` normalizes `H`. -/
theorem le_normalizer_of_card_eq_prime_mul {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {H K : Subgroup G} (hHK : H ≤ K) (hcard : Nat.card K = p * Nat.card H) :
    K ≤ Subgroup.normalizer (H : Set G) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup K)
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hK_ne_one : Nat.card K ≠ 1 := by
    have := hp.two_le
    nlinarith
  have hminFac : (Nat.card K).minFac = p := by
    rw [hm]
    have hdvd : (p ^ m).minFac ∣ p ^ m := Nat.minFac_dvd _
    have hprime : (p ^ m).minFac.Prime := Nat.minFac_prime (by rw [← hm]; exact hK_ne_one)
    exact (hp.eq_one_or_self_of_dvd _ (hprime.dvd_of_dvd_pow hdvd)).resolve_left hprime.ne_one
  have hidx : (H.subgroupOf K).index = p := by
    rw [← Subgroup.relIndex, relIndex_eq_iff_card_eq_mul hHK p]
    exact hcard
  have : (H.subgroupOf K).Normal :=
    Subgroup.normal_of_index_eq_minFac_card (hidx.trans hminFac.symm)
  exact Subgroup.le_normalizer_of_normal_subgroupOf hHK

/-- In a finite `p`-group, every `X`-overgroup of `H` of index `p` normalizes `H`, so counting
minimal `X`-overgroups in `G` agrees with counting them in `N_G(H)`. -/
theorem remark_1_aCount_eq_normalizer [IsSubgroupClosed X] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (H : Subgroup G) :
    aCount X p H = aCount X p (H.subgroupOf (Subgroup.normalizer (H : Set G))) := by
  set N : Subgroup G := Subgroup.normalizer (H : Set G)
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hHcard : Nat.card (H.subgroupOf N) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHN).toEquiv
  rw [aCount_def, aCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨K, hlt, hKX, hKcard⟩ ↦ ?_
      invFun := fun ⟨L, hlt, hLX, hLcard⟩ ↦ ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hKN : K ≤ N := le_normalizer_of_card_eq_prime_mul hG hlt.le hKcard
    refine ⟨K.subgroupOf N, ?_, (isXSubgroup_subgroupOf_iff X hKN).mpr hKX, ?_⟩
    · refine lt_of_le_of_ne (Subgroup.subgroupOf_mono N hlt.le) ?_
      intro hEq
      have := congrArg (Subgroup.map N.subtype) hEq
      rw [Subgroup.map_subgroupOf_eq_of_le hHN, Subgroup.map_subgroupOf_eq_of_le hKN] at this
      exact hlt.ne this
    · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKN).toEquiv, hHcard, hKcard]
  · refine ⟨L.map N.subtype, ?_, (isXSubgroup_map_subtype_iff X L).mpr hLX, ?_⟩
    · have hle : H ≤ L.map N.subtype := by
        rw [← Subgroup.map_subgroupOf_eq_of_le hHN]
        exact Subgroup.map_mono hlt.le
      refine lt_of_le_of_ne hle ?_
      intro hEq
      have := congrArg (fun S : Subgroup G ↦ S.subgroupOf N) hEq
      have hL : (L.map N.subtype).subgroupOf N = L :=
        Subgroup.comap_map_eq_self_of_injective N.subtype_injective L
      rw [hL] at this
      exact hlt.ne this
    · have eL := (Subgroup.equivMapOfInjective L N.subtype N.subtype_injective).symm.toEquiv
      rw [Nat.card_congr eL, hLcard, hHcard]
  · rintro ⟨K, hlt, _, hKcard⟩
    ext1
    exact Subgroup.map_subgroupOf_eq_of_le (le_normalizer_of_card_eq_prime_mul hG hlt.le hKcard)
  · rintro ⟨L, _, _, _⟩
    ext1
    exact Subgroup.comap_map_eq_self_of_injective N.subtype_injective L

/-- A maximal `X`-subgroup has no `X`-overgroups of index `p`, so `aCount X p H = 0`. -/
theorem remark_2_aCount_eq_zero_of_maximal {p : ℕ} {H : Subgroup G}
    (hH : IsMaximalXSubgroup X H) : aCount X p H = 0 := by
  rw [aCount_def, Nat.card_eq_zero]
  left
  exact ⟨fun ⟨_, hlt, hKX, _⟩ ↦ hH.not_isXSubgroup_of_lt hlt hKX⟩

/-- For an `X`-subgroup `H` of order `p ^ m` with `p` prime, `aCount X p H = cCount X p (m + 1) H`.
-/
theorem remark_3_aCount_eq_cCount_succ {p m : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hcard : Nat.card H = p ^ m) : aCount X p H = cCount X p (m + 1) H := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [aCount_eq_card_le_of_two_le X hp, cCount_def]
  exact congrArg (fun S : Set (Subgroup G) ↦ Nat.card S) (by
    ext K
    simp only [Set.mem_ofPred_eq, hcard, pow_succ'])

/-- If `M` is a maximal `X`-subgroup containing `H`, then
`supX X H ≤ |M| = supX X (H.subgroupOf M)`. -/
theorem remark_4_supX_le_card_eq_supX_sub [IsSubgroupClosed X] {H M : Subgroup G} (hHM : H ≤ M)
    (hM : IsMaximalXSubgroup X M) :
    supX X H ≤ Nat.card M ∧ Nat.card M = supX X (H.subgroupOf M) := by
  refine ⟨supX_le_of_maximal X hHM hM, ?_⟩
  have htopX : IsXSubgroup X (⊤ : Subgroup M) := (isXSubgroup_top_iff X).mpr hM.isXSubgroup
  have htopMax : IsMaximalXSubgroup X (⊤ : Subgroup M) :=
    (isMaximalXSubgroup_iff X).mpr ⟨htopX, fun _ _ hle ↦ top_le_iff.mp hle⟩
  have htopCard : Nat.card (⊤ : Subgroup M) = Nat.card M :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hset :
      {n : ℕ | ∃ K : Subgroup M,
        H.subgroupOf M ≤ K ∧ IsMaximalXSubgroup X K ∧ Nat.card K = n} = {Nat.card M} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨K, _, hK, rfl⟩
      have hKtop : K = ⊤ := (hK.eq_of_le htopX le_top).symm
      rw [hKtop, htopCard]
    · rintro rfl
      exact ⟨⊤, le_top, htopMax, htopCard⟩
  rw [supX_def, hset, csInf_singleton]

end ClassAPI

/-! ### Canonical Subgroup-Closed Classes -/

/-- The subgroup-closed class of finite abelian groups. -/
def abelianClass.{v} : FiniteGroupClass.{v} :=
  fun K _ _ ↦ IsMulCommutative K

instance isSubgroupClosed_abelianClass.{v} : IsSubgroupClosed.{v} abelianClass where
  iso_closed e h := have : IsMulCommutative _ := h; e.surjective.isMulCommutative
  subgroup_closed H h := have : IsMulCommutative _ := h; (inferInstance : IsMulCommutative ↥H)

@[simp]
theorem abelianClass_mem (K : Type u) [Group K] [Finite K] :
    abelianClass K ↔ IsMulCommutative K := by
  rfl

/-- A subgroup belongs to `abelianClass` if and only if it is commutative. -/
theorem isXSubgroup_abelianClass_iff {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    IsXSubgroup abelianClass H ↔ IsMulCommutative ↥H := by
  rfl

/-- The subgroup-closed class of finite abelian groups of exponent dividing `e`. -/
def abelianExpDvdClass.{v} (e : ℕ) : FiniteGroupClass.{v} :=
  fun K _ _ ↦ IsMulCommutative K ∧ Monoid.exponent K ∣ e

instance isSubgroupClosed_abelianExpDvdClass.{v} (e : ℕ) :
    IsSubgroupClosed.{v} (abelianExpDvdClass e) where
  iso_closed eIso h :=
    have := h.1
    ⟨eIso.surjective.isMulCommutative,
      (Monoid.exponent_dvd_of_monoidHom eIso.symm.toMonoidHom eIso.symm.injective).trans h.2⟩
  subgroup_closed H h :=
    have := h.1
    ⟨inferInstance,
      (Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective).trans h.2⟩

@[simp]
theorem abelianExpDvdClass_mem (e : ℕ) (K : Type u) [Group K] [Finite K] :
    abelianExpDvdClass e K ↔ IsMulCommutative K ∧ Monoid.exponent K ∣ e := by
  rfl

/-- A subgroup belongs to `abelianExpDvdClass e` iff it is abelian of exponent dividing `e`. -/
theorem isXSubgroup_abelianExpDvdClass_iff (e : ℕ) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) :
    IsXSubgroup (abelianExpDvdClass e) H ↔ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ e := by
  rfl

/-- Equivalent elementwise characterization of membership in `abelianExpDvdClass e`. -/
theorem isXSubgroup_abelianExpDvdClass_iff_forall_pow (e : ℕ) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) :
    IsXSubgroup (abelianExpDvdClass e) H ↔ IsMulCommutative ↥H ∧ ∀ x ∈ H, x ^ e = 1 := by
  rw [isXSubgroup_abelianExpDvdClass_iff, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
  · have := congrArg Subtype.val (h ⟨x, hx⟩)
    simpa using this
  · ext
    simpa using h x hx

/-- The subgroup-closed class of finite elementary abelian `p`-groups (abelian groups satisfying
`x ^ p = 1` for all elements `x`). -/
def elemAbelianClass.{v} (p : ℕ) : FiniteGroupClass.{v} :=
  fun K _ _ ↦ IsMulCommutative K ∧ ∀ x : K, x ^ p = 1

instance isSubgroupClosed_elemAbelianClass.{v} (p : ℕ) :
    IsSubgroupClosed.{v} (elemAbelianClass p) where
  iso_closed eIso h :=
    have := h.1
    ⟨eIso.surjective.isMulCommutative, fun y ↦ by
      obtain ⟨x, rfl⟩ := eIso.surjective y
      rw [← map_pow, h.2 x, map_one]⟩
  subgroup_closed _ h :=
    have := h.1
    ⟨inferInstance, fun x ↦ by
      ext
      simpa using h.2 x.1⟩

@[simp]
theorem elemAbelianClass_mem (p : ℕ) (K : Type u) [Group K] [Finite K] :
    elemAbelianClass p K ↔ IsMulCommutative K ∧ ∀ x : K, x ^ p = 1 := by
  rfl

/-- `elemAbelianClass p` coincides with `abelianExpDvdClass p`. -/
theorem elemAbelianClass_eq_abelianExpDvdClass (p : ℕ) :
    elemAbelianClass.{u} p = abelianExpDvdClass.{u} p := by
  funext K _ _
  exact propext (and_congr_right fun _ ↦ Monoid.exponent_dvd_iff_forall_pow_eq_one.symm)

/-- Membership of a subgroup in `elemAbelianClass p` agrees with `Subgroup.IsElemAbelian p`. -/
theorem isXSubgroup_elemAbelianClass_iff (p : ℕ) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) :
    IsXSubgroup (elemAbelianClass p) H ↔ H.IsElemAbelian p := by
  rw [elemAbelianClass_eq_abelianExpDvdClass, isXSubgroup_abelianExpDvdClass_iff_forall_pow,
    Subgroup.isElemAbelian_iff]

end Papers.arxiv_2201_07504
