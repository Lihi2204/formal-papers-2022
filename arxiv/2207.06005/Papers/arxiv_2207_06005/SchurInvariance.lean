module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammu E. Antony, Sathasivam K, Viji Z.
   Thomas, "Invariance of Schur multiplier, Bogomolov multiplier and the minimal number of
   generators under a variant of isoclinism", arXiv:2207.06005,
   https://arxiv.org/abs/2207.06005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06005.Defs
public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Invariance of the $q$-Schur Multiplier under $q$-Exterior Isoclinism

This module formalizes Section 3 (`AKTQBogo9.tex`, lines 146–236) of Antony, Sathasivam, and
Thomas (`arXiv:2207.06005`):

- Classical Hall isoclinism (`IsIsoclinic`) and its commuting diagram
  (`isIsoclinic_comm_diagram`).
- Equivalence relation properties of `IsQExteriorIsoclinic` and `IsExteriorIsoclinic`, and the
  fact that every cyclic group is exterior isoclinic to `PUnit`.
- **Theorem 3.3 (`AKTQBogo9.tex:184–190`)**: Quotient invariance of $G \wedge^q G$ under subgroups
  of $E^\wedge_q(G)$ (`exteriorSquareModMulEquivOfQuotient`), intertwining with
  `etaHomToPowCommutator`, and invariance of $M^q(G)$ under weak $q$-exterior isoclinism
  (`schurMultiplierModMulEquivOfWeakQExteriorIsoclinic`) and $q$-exterior isoclinism.
- **Corollaries 3.4, 3.5, 3.7, and 3.8**: Invariance of $M(G)$ under exterior isoclinism, under
  factorization $G = HK$ with $K \le Z^\wedge(G)$ and $H \cap K \le Z^\wedge(H)$, for internal
  central products $G = H \circ_D K$ with $K$ cyclic and $\gcd(|H/D|, |K/D|) = 1$, and for
  direct products $H \times K$ with $K$ cyclic and $\gcd(|H|, |K|) = 1$.

## Main declarations

- `Papers.«arxiv-2207.06005».IsIsoclinic`, `isIsoclinic_comm_diagram`
- `Papers.«arxiv-2207.06005».isQExteriorIsoclinic_refl`, `isQExteriorIsoclinic_symm`,
  `isQExteriorIsoclinic_trans`, `isExteriorIsoclinic_punit_of_isCyclic`
- `Papers.«arxiv-2207.06005».exteriorSquareModMulEquivOfQuotient`,
  `schurMultiplierModMulEquivOfWeakQExteriorIsoclinic`
- `Papers.«arxiv-2207.06005».schurMultiplierAddEquivOfIsExteriorIsoclinic`,
  `schurMultiplierAddEquivOfSupExteriorCenter`,
  `schurMultiplierAddEquivOfInternalCentralProduct`,
  `schurMultiplierAddEquivProdOfIsCyclicOfCoprime`

## Source correspondence

- `AKTQBogo9.tex`, Section 3, lines 146–236.
-/

public section

namespace Papers.arxiv_2207_06005

open Subgroup Group.NonabelianTensorMod
open scoped commutatorElement

universe u v w

private def mulEquivOfSubsingleton (A : Type u) (B : Type v) [Group A] [Group B]
    [Subsingleton A] [Subsingleton B] : A ≃* B where
  toFun := fun _ ↦ 1
  invFun := fun _ ↦ 1
  left_inv := fun _ ↦ Subsingleton.elim _ _
  right_inv := fun _ ↦ Subsingleton.elim _ _
  map_mul' := fun _ _ ↦ (mul_one 1).symm

private def mulEquivToAddEquiv {A : Type u} {B : Type v} [AddMonoid A] [AddMonoid B]
    (e : Multiplicative A ≃* Multiplicative B) : A ≃+ B where
  toFun := fun x ↦ Multiplicative.toAdd (e (Multiplicative.ofAdd x))
  invFun := fun y ↦ Multiplicative.toAdd (e.symm (Multiplicative.ofAdd y))
  left_inv := fun x ↦ by simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd]
  right_inv := fun y ↦ by simp only [ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_add' := fun x₁ x₂ ↦ by simp only [ofAdd_add, map_mul, toAdd_mul]

/-! ## 1. Classical Hall Isoclinism and Commuting Diagram -/

section ClassicalIsoclinism

/-- The canonical central commutator pairing $(G / Z(G)) \times (G / Z(G)) \to [G, G]$ induced by
$(g_1 Z(G), g_2 Z(G)) \mapsto [g_1, g_2]$. -/
def centralCommutatorMap (G : Type*) [Group G] :
    (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → ↥(commutator G) :=
  fun p ↦ ⟨QuotientGroup.centralCommutator (le_rfl : Subgroup.center G ≤ Subgroup.center G) p,
    QuotientGroup.centralCommutator_mem_commutator le_rfl p⟩

/-- Definitional unfolding equality for `centralCommutatorMap`. -/
lemma centralCommutatorMap_def (G : Type*) [Group G] :
    centralCommutatorMap G = fun p ↦
      ⟨QuotientGroup.centralCommutator (le_rfl : Subgroup.center G ≤ Subgroup.center G) p,
        QuotientGroup.centralCommutator_mem_commutator le_rfl p⟩ := by rfl

/-- Evaluation of `centralCommutatorMap` on a pair of cosets. -/
@[simp, grind =]
theorem centralCommutatorMap_mk {G : Type*} [Group G] (x y : G) :
    centralCommutatorMap G ((x : G ⧸ Subgroup.center G), (y : G ⧸ Subgroup.center G)) =
      ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ :=
  Subtype.ext (QuotientGroup.centralCommutator_mk le_rfl x y)

/-- Coercion of `centralCommutatorMap` to `G` equals `QuotientGroup.centralCommutator`. -/
@[simp]
theorem coe_centralCommutatorMap_apply {G : Type*} [Group G]
    (p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G)) :
    (centralCommutatorMap G p : G) =
      QuotientGroup.centralCommutator (le_rfl : Subgroup.center G ≤ Subgroup.center G) p := by
  rfl

/-- Two groups $G$ and $H$ are **isoclinic** (Hall, 1940) if there exist isomorphisms
$\alpha : G / Z(G) \simeq_* H / Z(H)$ and $\beta : [G, G] \simeq_* [H, H]$ making the
commutator-pairing diagram commute: $\beta \circ \pi_1 = \pi_2 \circ (\alpha \times \alpha)$. -/
def IsIsoclinic (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∃ (α : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
    (β : ↥(commutator G) ≃* ↥(commutator H)),
    ∀ p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G),
      β (centralCommutatorMap G p) = centralCommutatorMap H (α p.1, α p.2)

/-- Definitional unfolding equality for `IsIsoclinic`. -/
lemma isIsoclinic_def (G : Type u) (H : Type v) [Group G] [Group H] :
    IsIsoclinic G H =
      ∃ (α : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
        (β : ↥(commutator G) ≃* ↥(commutator H)),
        ∀ p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G),
          β (centralCommutatorMap G p) = centralCommutatorMap H (α p.1, α p.2) := by rfl

/-- Characterization of `IsIsoclinic`. -/
@[simp, grind =]
theorem isIsoclinic_iff {G : Type u} {H : Type v} [Group G] [Group H] :
    IsIsoclinic G H ↔
      ∃ (α : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
        (β : ↥(commutator G) ≃* ↥(commutator H)),
        ∀ p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G),
          β (centralCommutatorMap G p) = centralCommutatorMap H (α p.1, α p.2) := Iff.rfl

/-- Elementwise coset characterization of classical Hall isoclinism. -/
theorem isIsoclinic_iff_commutator {G : Type u} {H : Type v} [Group G] [Group H] :
    IsIsoclinic G H ↔
      ∃ (α : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
        (β : ↥(commutator G) ≃* ↥(commutator H)),
        ∀ (g₁ g₂ : G) (h₁ h₂ : H),
          α (g₁ : G ⧸ Subgroup.center G) = (h₁ : H ⧸ Subgroup.center H) →
          α (g₂ : G ⧸ Subgroup.center G) = (h₂ : H ⧸ Subgroup.center H) →
          (β ⟨⁅g₁, g₂⁆,
            Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩ : H) =
            ⁅h₁, h₂⁆ := by
  rw [isIsoclinic_iff]
  refine ⟨fun ⟨α, β, hc⟩ ↦ ⟨α, β, fun g₁ g₂ h₁ h₂ ha₁ ha₂ ↦ ?_⟩,
    fun ⟨α, β, hc⟩ ↦ ⟨α, β, fun ⟨u₁, u₂⟩ ↦ ?_⟩⟩
  · have h := congrArg Subtype.val
      (hc ((g₁ : G ⧸ Subgroup.center G), (g₂ : G ⧸ Subgroup.center G)))
    rwa [centralCommutatorMap_mk, ha₁, ha₂, centralCommutatorMap_mk] at h
  · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective u₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective u₂
    obtain ⟨h₁, ha₁⟩ := QuotientGroup.mk_surjective (α (g₁ : G ⧸ Subgroup.center G))
    obtain ⟨h₂, ha₂⟩ := QuotientGroup.mk_surjective (α (g₂ : G ⧸ Subgroup.center G))
    rw [centralCommutatorMap_mk, ← ha₁, ← ha₂, centralCommutatorMap_mk]
    exact Subtype.ext (hc g₁ g₂ h₁ h₂ ha₁.symm ha₂.symm)

/-- Explicit commuting square for Hall isoclinism:
`β ∘ centralCommutatorMap G = centralCommutatorMap H ∘ Prod.map α α`. -/
theorem isIsoclinic_comm_diagram {G : Type u} {H : Type v} [Group G] [Group H]
    (α : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
    (β : ↥(commutator G) ≃* ↥(commutator H))
    (hcomm : ∀ p : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G),
      β (centralCommutatorMap G p) = centralCommutatorMap H (α p.1, α p.2)) :
    (β : ↥(commutator G) → ↥(commutator H)) ∘ centralCommutatorMap G =
      centralCommutatorMap H ∘ Prod.map α α := by
  funext ⟨u, v⟩; exact hcomm (u, v)

/-- Hall isoclinism is reflexive. -/
theorem isIsoclinic_refl (G : Type u) [Group G] : IsIsoclinic G G :=
  ⟨MulEquiv.refl _, MulEquiv.refl _, fun _ ↦ rfl⟩

/-- Hall isoclinism is symmetric. -/
theorem isIsoclinic_symm {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsIsoclinic G H) : IsIsoclinic H G := by
  obtain ⟨α, β, hcomm⟩ := h
  refine ⟨α.symm, β.symm, fun ⟨v₁, v₂⟩ ↦ ?_⟩
  have h1 := congrArg β.symm (hcomm (α.symm v₁, α.symm v₂))
  simp only [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- Hall isoclinism is transitive. -/
theorem isIsoclinic_trans {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K] (h₁ : IsIsoclinic G H) (h₂ : IsIsoclinic H K) :
    IsIsoclinic G K := by
  obtain ⟨α₁, β₁, hc₁⟩ := h₁; obtain ⟨α₂, β₂, hc₂⟩ := h₂
  refine ⟨α₁.trans α₂, β₁.trans β₂, fun p ↦ ?_⟩
  simp only [MulEquiv.trans_apply, hc₁, hc₂]

end ClassicalIsoclinism

/-! ## 2. Equivalence Relation and Cyclic Groups -/

section ExteriorIsoclinismEquivalence

/-- $q$-exterior isoclinism is reflexive. -/
theorem isQExteriorIsoclinic_refl (q : ℕ) (G : Type u) [Group G] :
    IsQExteriorIsoclinic q G G := by
  refine isQExteriorIsoclinic_iff.mpr
    ⟨MulEquiv.refl _, MulEquiv.refl _, fun g₁ g₂ h₁ h₂ ha₁ ha₂ ↦ ?_⟩
  have hg₁ : QuotientGroup.leftRel (exteriorQPowerCenter q G) g₁ h₁ :=
    QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp ha₁)
  have hg₂ : QuotientGroup.leftRel (exteriorQPowerCenter q G) g₂ h₂ :=
    QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp ha₂)
  have hcen := exteriorQPowerCenter_le_center (q := q) (G := G)
  refine ⟨QuotientGroup.commutatorElement_congr_of_le_center hcen hg₁ hg₂, ?_⟩
  have hz : g₁⁻¹ * h₁ ∈ Subgroup.center G := hcen (QuotientGroup.leftRel_apply.mp hg₁)
  have hpow1 : (g₁⁻¹ * h₁) ^ q = 1 := by
    have hη := congrArg (etaHom q G) (QuotientGroup.leftRel_apply.mp hg₁).2
    simpa only [etaHom_diagWedgeMod, map_one] using hη
  have hcomm : Commute g₁ (g₁⁻¹ * h₁) := Subgroup.mem_center_iff.mp hz g₁
  change g₁ ^ q = h₁ ^ q
  rw [← mul_inv_cancel_left g₁ h₁, hcomm.mul_pow, hpow1, mul_one]

/-- $q$-exterior isoclinism is symmetric. -/
theorem isQExteriorIsoclinic_symm {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsQExteriorIsoclinic q G H) : IsQExteriorIsoclinic q H G := by
  obtain ⟨α, β, hcompat⟩ := isQExteriorIsoclinic_iff.mp h
  refine isQExteriorIsoclinic_iff.mpr ⟨α.symm, β.symm, fun h₁ h₂ g₁ g₂ ha₁ ha₂ ↦ ?_⟩
  have h1 : α (g₁ : G ⧸ exteriorQPowerCenter q G) = (h₁ : H ⧸ exteriorQPowerCenter q H) := by
    rw [← ha₁, MulEquiv.apply_symm_apply]
  have h2 : α (g₂ : G ⧸ exteriorQPowerCenter q G) = (h₂ : H ⧸ exteriorQPowerCenter q H) := by
    rw [← ha₂, MulEquiv.apply_symm_apply]
  obtain ⟨hc, hp⟩ := hcompat g₁ g₂ h₁ h₂ h1 h2
  have hc' : β ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ =
      ⟨⁅h₁, h₂⁆, commutatorElement_mem_powCommutatorSubgroup h₁ h₂⟩ := Subtype.ext hc
  have hp' : β ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ =
      ⟨h₁ ^ q, pow_mem_powCommutatorSubgroup h₁⟩ := Subtype.ext hp
  have hsc := congrArg (fun x ↦ (β.symm x : G)) hc'
  have hsp := congrArg (fun x ↦ (β.symm x : G)) hp'
  exact ⟨by simpa only [MulEquiv.symm_apply_apply] using hsc.symm,
    by simpa only [MulEquiv.symm_apply_apply] using hsp.symm⟩

/-- $q$-exterior isoclinism is transitive. -/
theorem isQExteriorIsoclinic_trans {q : ℕ} {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K]
    (h₁ : IsQExteriorIsoclinic q G H) (h₂ : IsQExteriorIsoclinic q H K) :
    IsQExteriorIsoclinic q G K := by
  obtain ⟨α₁, β₁, hc₁⟩ := isQExteriorIsoclinic_iff.mp h₁
  obtain ⟨α₂, β₂, hc₂⟩ := isQExteriorIsoclinic_iff.mp h₂
  refine isQExteriorIsoclinic_iff.mpr ⟨α₁.trans α₂, β₁.trans β₂, fun g₁ g₂ k₁ k₂ ha₁ ha₂ ↦ ?_⟩
  obtain ⟨h₁', hh₁⟩ := QuotientGroup.mk_surjective (α₁ (g₁ : G ⧸ exteriorQPowerCenter q G))
  obtain ⟨h₂', hh₂⟩ := QuotientGroup.mk_surjective (α₁ (g₂ : G ⧸ exteriorQPowerCenter q G))
  obtain ⟨hcomm₁, hpow₁⟩ := hc₁ g₁ g₂ h₁' h₂' hh₁.symm hh₂.symm
  obtain ⟨hcomm₂, hpow₂⟩ := hc₂ h₁' h₂' k₁ k₂ (hh₁ ▸ ha₁) (hh₂ ▸ ha₂)
  have hsub₁ : β₁ ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ =
      ⟨⁅h₁', h₂'⁆, commutatorElement_mem_powCommutatorSubgroup h₁' h₂'⟩ := Subtype.ext hcomm₁
  have hsub₂ : β₁ ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ =
      ⟨h₁' ^ q, pow_mem_powCommutatorSubgroup h₁'⟩ := Subtype.ext hpow₁
  exact ⟨by rw [MulEquiv.trans_apply, hsub₁]; exact hcomm₂,
    by rw [MulEquiv.trans_apply, hsub₂]; exact hpow₂⟩

/-- Exterior isoclinism is reflexive. -/
theorem isExteriorIsoclinic_refl (G : Type u) [Group G] : IsExteriorIsoclinic G G := by
  rw [isExteriorIsoclinic_def]; exact isQExteriorIsoclinic_refl 0 G

/-- Exterior isoclinism is symmetric. -/
theorem isExteriorIsoclinic_symm {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsExteriorIsoclinic G H) : IsExteriorIsoclinic H G := by
  rw [isExteriorIsoclinic_def] at h ⊢; exact isQExteriorIsoclinic_symm h

/-- Exterior isoclinism is transitive. -/
theorem isExteriorIsoclinic_trans {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K]
    (h₁ : IsExteriorIsoclinic G H) (h₂ : IsExteriorIsoclinic H K) :
    IsExteriorIsoclinic G K := by
  rw [isExteriorIsoclinic_def] at h₁ h₂ ⊢; exact isQExteriorIsoclinic_trans h₁ h₂

/-- Every cyclic group is exterior isoclinic to any trivial (`Subsingleton`) group. -/
theorem isExteriorIsoclinic_of_isCyclic_of_subsingleton (G : Type u) (H : Type v)
    [Group G] [Group H] [IsCyclic G] [Subsingleton H] :
    IsExteriorIsoclinic G H := by
  rw [isExteriorIsoclinic_iff]
  have hzG : Group.exteriorCenter G = ⊤ := Group.exteriorCenter_eq_top_of_isCyclic G
  have : Subsingleton (G ⧸ Group.exteriorCenter G) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq, hzG]; exact Subgroup.mem_top _⟩
  have : Subsingleton (H ⧸ Group.exteriorCenter H) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim x y]⟩
  have hcommG : commutator G = ⊥ := by
    rw [_root_.commutator_def, eq_bot_iff, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' x y
  have : Subsingleton ↥(commutator G) := ⟨fun a b ↦ Subtype.ext <|
    (Subgroup.mem_bot.mp (hcommG.le a.2)).trans (Subgroup.mem_bot.mp (hcommG.le b.2)).symm⟩
  have : Subsingleton ↥(commutator H) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨mulEquivOfSubsingleton _ _, mulEquivOfSubsingleton _ _,
    fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Every cyclic group is exterior isoclinic to the trivial group `PUnit`. -/
theorem isExteriorIsoclinic_punit_of_isCyclic (G : Type u) [Group G] [IsCyclic G] :
    IsExteriorIsoclinic G PUnit :=
  isExteriorIsoclinic_of_isCyclic_of_subsingleton G PUnit

/-- Any two cyclic groups are exterior isoclinic. -/
theorem isExteriorIsoclinic_of_isCyclic (G : Type u) (H : Type v) [Group G] [Group H]
    [IsCyclic G] [IsCyclic H] : IsExteriorIsoclinic G H :=
  isExteriorIsoclinic_trans (isExteriorIsoclinic_punit_of_isCyclic G)
    (isExteriorIsoclinic_symm (isExteriorIsoclinic_punit_of_isCyclic.{v, 0} H))

end ExteriorIsoclinismEquivalence

/-! ## 3. Theorem 3.3: Invariance of $q$-Exterior Square and $q$-Schur Multiplier -/

section Theorem3_3

/-- **Theorem 3.3 (i)** (`AKTQBogo9.tex:184–190`): If $A \le E^\wedge_q(G)$,
$B \le E^\wedge_q(H)$, and $\varphi : G / A \simeq_* H / B$, then
$G \wedge^q G \simeq_* H \wedge^q H$. -/
noncomputable def exteriorSquareModMulEquivOfQuotient {q : ℕ} {G : Type u} {H : Type v}
    [Group G] [Group H] {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (hB : B ≤ exteriorQPowerCenter q H)
    (φ : (G ⧸ A) ≃* (H ⧸ B)) :
    NonabelianExteriorSquareMod q G ≃* NonabelianExteriorSquareMod q H :=
  ((exteriorSquareModQuotientMulEquiv q hA).trans (mapEquivExteriorMod q φ)).trans
    (exteriorSquareModQuotientMulEquiv q hB).symm

/-- Evaluation of `exteriorSquareModMulEquivOfQuotient` on `wedgeMod q g₁ g₂`. -/
theorem exteriorSquareModMulEquivOfQuotient_wedgeMod_of_mk_eq {q : ℕ} {G : Type u} {H : Type v}
    [Group G] [Group H] {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (hB : B ≤ exteriorQPowerCenter q H)
    (φ : (G ⧸ A) ≃* (H ⧸ B)) {g₁ g₂ : G} {h₁ h₂ : H}
    (hmk₁ : φ (g₁ : G ⧸ A) = (h₁ : H ⧸ B)) (hmk₂ : φ (g₂ : G ⧸ A) = (h₂ : H ⧸ B)) :
    exteriorSquareModMulEquivOfQuotient hA hB φ (wedgeMod q g₁ g₂) = wedgeMod q h₁ h₂ := by
  simp only [exteriorSquareModMulEquivOfQuotient, MulEquiv.trans_apply,
    exteriorSquareModQuotientMulEquiv_wedgeMod, mapEquivExteriorMod_apply,
    mapExteriorMod_wedgeMod, MulEquiv.coe_toMonoidHom, hmk₁, hmk₂,
    exteriorSquareModQuotientMulEquiv_symm_wedgeMod]

/-- Evaluation of `exteriorSquareModMulEquivOfQuotient` on `diagWedgeMod q g`. -/
theorem exteriorSquareModMulEquivOfQuotient_diagWedgeMod_of_mk_eq {q : ℕ} {G : Type u}
    {H : Type v} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (hB : B ≤ exteriorQPowerCenter q H)
    (φ : (G ⧸ A) ≃* (H ⧸ B)) {g : G} {h : H} (hmk : φ (g : G ⧸ A) = (h : H ⧸ B)) :
    exteriorSquareModMulEquivOfQuotient hA hB φ (diagWedgeMod q g) = diagWedgeMod q h := by
  simp only [exteriorSquareModMulEquivOfQuotient, MulEquiv.trans_apply,
    exteriorSquareModQuotientMulEquiv_diagWedgeMod, mapEquivExteriorMod_apply,
    mapExteriorMod_diagWedgeMod, MulEquiv.coe_toMonoidHom, hmk,
    exteriorSquareModQuotientMulEquiv_symm_diagWedgeMod]

/-- **Theorem 3.3 (i)** existential form: if $A \le E^\wedge_q(G)$, $B \le E^\wedge_q(H)$, and
$G / A \simeq_* H / B$, then $G \wedge^q G \simeq_* H \wedge^q H$. -/
theorem nonempty_exteriorSquareModMulEquiv_of_quotient {q : ℕ} {G : Type u} {H : Type v}
    [Group G] [Group H] {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (hB : B ≤ exteriorQPowerCenter q H)
    (hquot : Nonempty ((G ⧸ A) ≃* (H ⧸ B))) :
    Nonempty (NonabelianExteriorSquareMod q G ≃* NonabelianExteriorSquareMod q H) :=
  let ⟨φ⟩ := hquot; ⟨exteriorSquareModMulEquivOfQuotient hA hB φ⟩

/-- Commutative diagram for **Theorem 3.3 (ii)**: under compatible $(\alpha, \beta)$, the induced
isomorphism $\bar{\phi} : G \wedge^q G \simeq_* H \wedge^q H$ intertwines the boundary maps to
$G^q[G, G]$ and $H^q[H, H]$. -/
theorem etaHomToPowCommutator_comp_exteriorSquareModMulEquivOfQuotient {q : ℕ}
    {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (hB : B ≤ exteriorQPowerCenter q H)
    (α : (G ⧸ A) ≃* (H ⧸ B))
    (β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H))
    (hcompat : ∀ (g₁ g₂ : G) (h₁ h₂ : H),
      α (g₁ : G ⧸ A) = (h₁ : H ⧸ B) → α (g₂ : G ⧸ A) = (h₂ : H ⧸ B) →
      (β ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ : H) = ⁅h₁, h₂⁆ ∧
      (β ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ : H) = h₁ ^ q) :
    (etaHomToPowCommutator q H).comp (exteriorSquareModMulEquivOfQuotient hA hB α).toMonoidHom =
      β.toMonoidHom.comp (etaHomToPowCommutator q G) := by
  refine exteriorMod_hom_ext (fun g₁ g₂ ↦ ?_) (fun g ↦ ?_)
  · obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_surjective (α (g₁ : G ⧸ A))
    obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk_surjective (α (g₂ : G ⧸ A))
    have hw := exteriorSquareModMulEquivOfQuotient_wedgeMod_of_mk_eq hA hB α hh₁.symm hh₂.symm
    apply Subtype.ext
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw,
      coe_etaHomToPowCommutator_apply, etaHom_wedgeMod]
    have hη : etaHomToPowCommutator q G (wedgeMod q g₁ g₂) =
        ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ := Subtype.ext (by simp)
    rw [hη]
    exact (hcompat g₁ g₂ h₁ h₂ hh₁.symm hh₂.symm).1.symm
  · obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_surjective (α (g : G ⧸ A))
    have hd := exteriorSquareModMulEquivOfQuotient_diagWedgeMod_of_mk_eq hA hB α hh₁.symm
    apply Subtype.ext
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hd,
      coe_etaHomToPowCommutator_apply, etaHom_diagWedgeMod]
    have hη : etaHomToPowCommutator q G (diagWedgeMod q g) =
        ⟨g ^ q, pow_mem_powCommutatorSubgroup g⟩ := Subtype.ext (by simp)
    rw [hη]
    exact (hcompat g 1 h₁ 1 hh₁.symm (by simp)).2.symm

/-- **Theorem 3.3 (ii)** explicit kernel restriction: compatible $(\alpha, \beta)$ restricts
`exteriorSquareModMulEquivOfQuotient hA hB α` to an isomorphism $M^q(G) \simeq_* M^q(H)$. -/
noncomputable def schurMultiplierModMulEquivOfCompat {q : ℕ}
    {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    (hA : A ≤ exteriorQPowerCenter q G) (hB : B ≤ exteriorQPowerCenter q H)
    (α : (G ⧸ A) ≃* (H ⧸ B))
    (β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H))
    (hcompat : ∀ (g₁ g₂ : G) (h₁ h₂ : H),
      α (g₁ : G ⧸ A) = (h₁ : H ⧸ B) → α (g₂ : G ⧸ A) = (h₂ : H ⧸ B) →
      (β ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ : H) = ⁅h₁, h₂⁆ ∧
      (β ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ : H) = h₁ ^ q) :
    ↥(schurMultiplierMod q G) ≃* ↥(schurMultiplierMod q H) :=
  let Φ := exteriorSquareModMulEquivOfQuotient hA hB α
  have hdiag := etaHomToPowCommutator_comp_exteriorSquareModMulEquivOfQuotient hA hB α β hcompat
  have hmem : ∀ x : NonabelianExteriorSquareMod q G,
      Φ x ∈ schurMultiplierMod q H ↔ x ∈ schurMultiplierMod q G := fun x ↦ by
    rw [← ker_etaHomToPowCommutator, ← ker_etaHomToPowCommutator,
      MonoidHom.mem_ker, MonoidHom.mem_ker]
    have hx := DFunLike.congr_fun hdiag x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hx
    rw [hx, β.map_eq_one_iff]
  { toFun := fun x ↦ ⟨Φ x.1, (hmem x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨Φ.symm y.1, (hmem (Φ.symm y.1)).mp (by
      simpa only [Φ.apply_symm_apply] using y.2)⟩
    left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
    map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul Φ x₁.1 x₂.1) }

/-- **Theorem 3.3 (ii)** (`AKTQBogo9.tex:184–190`): If $G$ and $H$ are weak $q$-exterior
isoclinic, then $M^q(G) \simeq_* M^q(H)$. -/
theorem schurMultiplierModMulEquivOfWeakQExteriorIsoclinic {q : ℕ}
    {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsWeakQExteriorIsoclinic q G H) :
    Nonempty (↥(schurMultiplierMod q G) ≃* ↥(schurMultiplierMod q H)) := by
  obtain ⟨A, B, hAn, hBn, hA, hB, α, β, hcompat⟩ := isWeakQExteriorIsoclinic_iff.mp h
  exact ⟨schurMultiplierModMulEquivOfCompat hA hB α β hcompat⟩

/-- **Theorem 3.3 (ii)** (special case): $M^q(G)$ is invariant under $q$-exterior isoclinism. -/
theorem schurMultiplierModMulEquivOfIsQExteriorIsoclinic {q : ℕ}
    {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsQExteriorIsoclinic q G H) :
    Nonempty (↥(schurMultiplierMod q G) ≃* ↥(schurMultiplierMod q H)) :=
  schurMultiplierModMulEquivOfWeakQExteriorIsoclinic h.to_weak

end Theorem3_3

/-! ## 4. Corollary 3.4: Invariance of the Schur Multiplier under Exterior Isoclinism -/

section Corollary3_4

/-- **Corollary 3.4 (multiplicative)**: If $G$ and $H$ are exterior isoclinic, then
$\mathrm{Multiplicative}(M(G)) \simeq_* \mathrm{Multiplicative}(M(H))$. -/
theorem schurMultiplierMulEquivOfIsExteriorIsoclinic {G : Type u} {H : Type v}
    [Group G] [Group H] (h : IsExteriorIsoclinic G H) :
    Nonempty (Multiplicative (Group.SchurMultiplier G) ≃*
      Multiplicative (Group.SchurMultiplier H)) := by
  rw [isExteriorIsoclinic_def] at h
  obtain ⟨e⟩ := schurMultiplierModMulEquivOfIsQExteriorIsoclinic h
  exact ⟨(schurMultiplierModZeroMulEquiv G).symm.trans
    (e.trans (schurMultiplierModZeroMulEquiv H))⟩

/-- **Corollary 3.4**: If $G$ and $H$ are exterior isoclinic, then $M(G) \simeq_+ M(H)$. -/
theorem schurMultiplierAddEquivOfIsExteriorIsoclinic {G : Type u} {H : Type v}
    [Group G] [Group H] (h : IsExteriorIsoclinic G H) :
    Nonempty (Group.SchurMultiplier G ≃+ Group.SchurMultiplier H) :=
  let ⟨e⟩ := schurMultiplierMulEquivOfIsExteriorIsoclinic h
  ⟨mulEquivToAddEquiv e⟩

end Corollary3_4

/-! ## 5. Corollary 3.5: Factoring by an Exterior-Central Complement -/

section Corollary3_5

private lemma eq_mul_of_sup_eq_top_of_le_center {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ⊔ K = ⊤) (hKc : K ≤ Subgroup.center G) (g : G) :
    ∃ h ∈ H, ∃ k ∈ K, g = h * k := by
  let P : Subgroup G :=
    { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        have hcomm := Subgroup.mem_center_iff.mp (hKc hk₁) h₂
        calc (h₁ * k₁) * (h₂ * k₂) = h₁ * ((k₁ * h₂) * k₂) := by group
          _ = h₁ * ((h₂ * k₁) * k₂) := by rw [hcomm]
          _ = (h₁ * h₂) * (k₁ * k₂) := by group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
        rw [mul_inv_rev, Subgroup.mem_center_iff.mp (hKc (K.inv_mem hk)) h⁻¹] }
  have hP : P = ⊤ := by
    rw [eq_top_iff, ← hHK, sup_le_iff]
    exact ⟨fun h hh ↦ ⟨h, hh, 1, K.one_mem, (mul_one h).symm⟩,
      fun k hk ↦ ⟨1, H.one_mem, k, hk, (one_mul k).symm⟩⟩
  have hg : g ∈ P := by rw [hP]; exact Subgroup.mem_top g
  exact hg

/-- If $H \le G$, $K \le Z^\wedge(G)$, $H \sqcup K = \top$, and $H \cap K \le Z^\wedge(H)$ (viewed
as `(H ⊓ K).subgroupOf H ≤ Group.exteriorCenter H`), then $G$ and $H$ are weak $0$-exterior
isoclinic. -/
theorem isWeakQExteriorIsoclinic_zero_of_sup_exteriorCenter {G : Type u} [Group G]
    {H K : Subgroup G} (hK : K ≤ Group.exteriorCenter G) (hHK : H ⊔ K = ⊤)
    (hinf : (H ⊓ K).subgroupOf H ≤ Group.exteriorCenter H) :
    IsWeakQExteriorIsoclinic 0 G H := by
  have hKc : K ≤ Subgroup.center G := hK.trans (Group.exteriorCenter_le_center G)
  have hKn : K.Normal := Subgroup.normal_of_le_center hKc
  let D := (H ⊓ K).subgroupOf H
  have hDn : D.Normal :=
    Subgroup.normal_of_le_center (hinf.trans (Group.exteriorCenter_le_center H))
  have hA : K ≤ exteriorQPowerCenter 0 G :=
    (exteriorQPowerCenter_zero_eq_exteriorCenter G).symm ▸ hK
  have hB : D ≤ exteriorQPowerCenter 0 H :=
    (exteriorQPowerCenter_zero_eq_exteriorCenter H).symm ▸ hinf
  let φ : H →* (G ⧸ K) := (QuotientGroup.mk' K).comp H.subtype
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, hh, k, hk, rfl⟩ := eq_mul_of_sup_eq_top_of_le_center hHK hKc g
    refine ⟨⟨h, hh⟩, ?_⟩
    change ((h : G) : G ⧸ K) = ((h * k : G) : G ⧸ K)
    rw [QuotientGroup.eq, show h⁻¹ * (h * k) = k by group]
    exact hk
  have hφ_ker : D = φ.ker := by ext ⟨h, hh⟩; simp [D, φ, Subgroup.mem_subgroupOf]
  let α₀ : (H ⧸ D) ≃* (G ⧸ K) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  let α : (G ⧸ K) ≃* (H ⧸ D) := α₀.symm
  have hα_mk : ∀ h : H, α ((h : G) : G ⧸ K) = (h : H ⧸ D) := fun h ↦
    α₀.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
  have hcomm_eq : commutator G = (_root_.commutator ↥H).map H.subtype := by
    rw [Subgroup.commutator_eq_of_sup_le_center hKc hHK, _root_.commutator_def,
      Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  let fComm : ↥(_root_.commutator ↥H) →* ↥(commutator G) :=
    { toFun := fun x ↦ ⟨(x.1 : G), by rw [hcomm_eq]; exact ⟨x.1, x.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let eComm : ↥(_root_.commutator ↥H) ≃* ↥(commutator G) :=
    MulEquiv.ofBijective fComm
      ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(commutator G) ↦ (z : G)) h)),
       fun ⟨y, hy⟩ ↦ by rw [hcomm_eq] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let β : ↥(powCommutatorSubgroup 0 G) ≃* ↥(powCommutatorSubgroup 0 H) :=
    (MulEquiv.subgroupCongr (powCommutatorSubgroup_zero (G := G))).trans
      (eComm.symm.trans (MulEquiv.subgroupCongr (powCommutatorSubgroup_zero (G := H)).symm))
  refine IsWeakQExteriorIsoclinic.of_subgroups hA hB α β fun g₁ g₂ h₁ h₂ ha₁ ha₂ ↦ ?_
  have hr₁ : QuotientGroup.leftRel K (h₁ : G) g₁ :=
    QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp (α.injective (by rw [hα_mk, ha₁])))
  have hr₂ : QuotientGroup.leftRel K (h₂ : G) g₂ :=
    QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp (α.injective (by rw [hα_mk, ha₂])))
  have hcG : ⁅g₁, g₂⁆ = ⁅(h₁ : G), (h₂ : G)⁆ :=
    (QuotientGroup.commutatorElement_congr_of_le_center hKc hr₁ hr₂).symm
  refine ⟨?_, ?_⟩
  · have he : eComm ⟨⁅h₁, h₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top h₁) (Subgroup.mem_top h₂)⟩ =
        ⟨⁅g₁, g₂⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩ :=
      Subtype.ext hcG.symm
    change (eComm.symm ⟨⁅g₁, g₂⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩ : H) =
      ⁅h₁, h₂⁆
    simpa only [MulEquiv.symm_apply_apply] using (congrArg (fun x ↦ (eComm.symm x : H)) he).symm
  · simp only [pow_zero]; change (β 1 : H) = 1; rw [map_one, OneMemClass.coe_one]

/-- **Corollary 3.5** (`AKTQBogo9.tex:210–212`): Let $H \le G$, $K \le Z^\wedge(G)$. If $G = HK$
(`H ⊔ K = ⊤`) and $H \cap K \le Z^\wedge(H)$, then $M(G) \simeq_+ M(H)$. -/
theorem schurMultiplierAddEquivOfSupExteriorCenter {G : Type u} [Group G]
    {H K : Subgroup G} (hK : K ≤ Group.exteriorCenter G) (hHK : H ⊔ K = ⊤)
    (hinf : (H ⊓ K).subgroupOf H ≤ Group.exteriorCenter H) :
    Nonempty (Group.SchurMultiplier G ≃+ Group.SchurMultiplier H) := by
  obtain ⟨e⟩ := schurMultiplierModMulEquivOfWeakQExteriorIsoclinic
    (isWeakQExteriorIsoclinic_zero_of_sup_exteriorCenter hK hHK hinf)
  exact ⟨mulEquivToAddEquiv
    ((schurMultiplierModZeroMulEquiv G).symm.trans (e.trans (schurMultiplierModZeroMulEquiv H)))⟩

/-- **Corollary 3.5** (`AKTQBogo9.tex:210–212`, product hypothesis $G = HK$): Let $H \le G$,
$K \le Z^\wedge(G)$. If every $g \in G$ factors as $h k$ with $h \in H, k \in K$, and
$H \cap K \le Z^\wedge(H)$, then $M(G) \simeq_+ M(H)$. -/
theorem schurMultiplierAddEquivOfMulSupExteriorCenter {G : Type u} [Group G]
    {H K : Subgroup G} (hK : K ≤ Group.exteriorCenter G)
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hinf : (H ⊓ K).subgroupOf H ≤ Group.exteriorCenter H) :
    Nonempty (Group.SchurMultiplier G ≃+ Group.SchurMultiplier H) := by
  refine schurMultiplierAddEquivOfSupExteriorCenter hK ?_ hinf
  rw [eq_top_iff]; intro g _; obtain ⟨h, hh, k, hk, rfl⟩ := hHK g
  exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)

end Corollary3_5

/-! ## 6. Corollary 3.7: Internal Central Product with a Coprime Cyclic Factor -/

section Corollary3_7

private lemma wedge_zpow_right_of_commute {G : Type*} [Group G] {g h : G} (hgh : Commute g h)
    (n : ℤ) :
    NonabelianExteriorSquare.wedge g (h ^ n) = (NonabelianExteriorSquare.wedge g h) ^ n := by
  rw [← mulEquivNonabelianExteriorSquare_wedgeMod,
    ← mulEquivNonabelianExteriorSquare_wedgeMod, ← map_zpow,
    wedgeMod_zpow_right_of_commute hgh n]

private lemma wedge_zpow_left_of_commute {G : Type*} [Group G] {g h : G} (hgh : Commute g h)
    (n : ℤ) :
    NonabelianExteriorSquare.wedge (g ^ n) h = (NonabelianExteriorSquare.wedge g h) ^ n := by
  rw [← mulEquivNonabelianExteriorSquare_wedgeMod,
    ← mulEquivNonabelianExteriorSquare_wedgeMod, ← map_zpow,
    wedgeMod_zpow_left_of_commute hgh n]

/-- Key step of **Corollary 3.7**: in an internal central product $G = H \circ_D K$ with $K$
cyclic, $\gcd(|H / D|, |K / D|) = 1$, and $D \le Z^\wedge(H)$, we have $K \le Z^\wedge(G)$. -/
theorem IsInternalCentralProduct.right_le_exteriorCenter_of_isCyclic_of_coprime
    {G : Type u} [Group G] {H K D : Subgroup G}
    (hp : IsInternalCentralProduct H K D) [IsCyclic K]
    (hcop : Nat.Coprime (Nat.card (H ⧸ D.subgroupOf H)) (Nat.card (K ⧸ D.subgroupOf K)))
    (hD : D.subgroupOf H ≤ Group.exteriorCenter H) :
    K ≤ Group.exteriorCenter G := by
  have : (D.subgroupOf H).Normal := hp.normal_subgroupOf_left
  have : (D.subgroupOf K).Normal := hp.normal_subgroupOf_right
  obtain ⟨hp_mul, hp_inf, _⟩ := isInternalCentralProduct_iff.mp hp
  have hwedge_HD : ∀ (d h : G), d ∈ D → h ∈ H → NonabelianExteriorSquare.wedge h d = 1 := by
    intro d h hd hh
    have hw : NonabelianExteriorSquare.wedge (⟨d, (hp_inf ▸ hd).1⟩ : H) ⟨h, hh⟩ = 1 :=
      (Group.mem_exteriorCenter_iff.mp (hD hd)) ⟨h, hh⟩
    have hmap := congrArg (NonabelianExteriorSquare.map H.subtype) hw
    rw [NonabelianExteriorSquare.map_wedge, map_one] at hmap
    simpa only [NonabelianExteriorSquare.inv_wedge, Subgroup.coe_subtype, inv_one] using
      congrArg Inv.inv hmap
  have hwedge_KK : ∀ k₁ k₂ : G, k₁ ∈ K → k₂ ∈ K → NonabelianExteriorSquare.wedge k₁ k₂ = 1 := by
    intro k₁ k₂ hk₁ hk₂
    have hmem : (⟨k₁, hk₁⟩ : K) ∈ Group.exteriorCenter K :=
      (Group.exteriorCenter_eq_top_of_isCyclic K) ▸ Subgroup.mem_top _
    have hmap := congrArg (NonabelianExteriorSquare.map K.subtype)
      ((Group.mem_exteriorCenter_iff.mp hmem) ⟨k₂, hk₂⟩)
    rwa [NonabelianExteriorSquare.map_wedge, map_one] at hmap
  set n := Nat.card (H ⧸ D.subgroupOf H)
  set m := Nat.card (K ⧸ D.subgroupOf K)
  by_cases hn0 : n = 0
  · rw [hn0, Nat.coprime_zero_left] at hcop
    have : Finite (K ⧸ D.subgroupOf K) := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (K ⧸ D.subgroupOf K) := Fintype.ofFinite _
    have hsub : Subsingleton (K ⧸ D.subgroupOf K) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hKD : K ≤ D := fun k hk ↦ by
      have hq : ((⟨k, hk⟩ : K) : K ⧸ D.subgroupOf K) = 1 := Subsingleton.elim _ _
      exact (QuotientGroup.eq_one_iff (⟨k, hk⟩ : K)).mp hq
    have hHtop : H = ⊤ := by
      rw [← hp.sup_eq_top]
      exact le_antisymm le_sup_left (sup_le le_rfl fun k hk ↦ (hp_inf ▸ hKD hk).1)
    intro k hk
    rw [Group.mem_exteriorCenter_iff]
    intro g
    have hwd := hwedge_HD k g (hKD hk) (hHtop ▸ Subgroup.mem_top g)
    rw [NonabelianExteriorSquare.wedge_swap] at hwd
    exact inv_eq_one.mp hwd
  · by_cases hm0 : m = 0
    · rw [hm0, Nat.coprime_zero_right] at hcop
      have : Finite (H ⧸ D.subgroupOf H) := Nat.finite_of_card_ne_zero hn0
      have : Fintype (H ⧸ D.subgroupOf H) := Fintype.ofFinite _
      have hsub : Subsingleton (H ⧸ D.subgroupOf H) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      have hHD : H ≤ D := fun h hh ↦ by
        have hq : ((⟨h, hh⟩ : H) : H ⧸ D.subgroupOf H) = 1 := Subsingleton.elim _ _
        exact (QuotientGroup.eq_one_iff (⟨h, hh⟩ : H)).mp hq
      have hKtop : K = ⊤ := by
        rw [← hp.sup_eq_top]
        exact le_antisymm le_sup_right (sup_le (fun h hh ↦ (hp_inf ▸ hHD hh).2) le_rfl)
      have : IsCyclic G :=
        isCyclic_of_surjective (MulEquiv.ofBijective K.subtype
          ⟨K.subtype_injective, fun g ↦ ⟨⟨g, hKtop ▸ Subgroup.mem_top g⟩, rfl⟩⟩)
          (MulEquiv.surjective _)
      intro k _; rw [Group.exteriorCenter_eq_top_of_isCyclic G]; exact Subgroup.mem_top k
    · have : Finite (H ⧸ D.subgroupOf H) := Nat.finite_of_card_ne_zero hn0
      have : Finite (K ⧸ D.subgroupOf K) := Nat.finite_of_card_ne_zero hm0
      have : Fintype (H ⧸ D.subgroupOf H) := Fintype.ofFinite _
      have : Fintype (K ⧸ D.subgroupOf K) := Fintype.ofFinite _
      intro k hk
      obtain ⟨k₀, hk₀⟩ := IsCyclic.exists_generator (α := K)
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hk₀ ⟨k, hk⟩)
      have hbez : (n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m = 1 := by
        have h := Nat.gcd_eq_gcd_ab n m; rw [hcop, Nat.cast_one] at h; exact h.symm
      set i : ℤ := r * Nat.gcdA n m
      set j : ℤ := r * Nat.gcdB n m
      have hr_eq : r = (n : ℤ) * i + (m : ℤ) * j := by
        calc r = r * ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) := by rw [hbez, mul_one]
          _ = (n : ℤ) * i + (m : ℤ) * j := by ring
      let dK : K := (k₀ ^ j) ^ m
      have hdK : (dK : G) ∈ D := by
        change dK ∈ D.subgroupOf K
        rw [← QuotientGroup.eq_one_iff]
        have hm_eq : Fintype.card (K ⧸ D.subgroupOf K) = m := Nat.card_eq_fintype_card.symm
        change ((k₀ ^ j : K) : K ⧸ D.subgroupOf K) ^ m = 1
        rw [← hm_eq]; exact pow_card_eq_one
      have hk_eq : k = (k₀ : G) ^ ((n : ℤ) * i) * (dK : G) := by
        have hkeq : (⟨k, hk⟩ : K) = k₀ ^ ((n : ℤ) * i) * dK := by
          rw [← hr, hr_eq, zpow_add]
          congr 1; dsimp only [dK]
          rw [← zpow_natCast (k₀ ^ j) m, ← zpow_mul, mul_comm j (m : ℤ)]
        exact congrArg Subtype.val hkeq
      have hwedge_h : ∀ h ∈ H, NonabelianExteriorSquare.wedge k h = 1 := by
        intro h hh
        have hc_d : Commute ((k₀ : G) ^ ((n : ℤ) * i)) (dK : G) :=
          (hp.commute (hp_inf ▸ hdK).1 (K.zpow_mem k₀.2 _)).symm
        have hc_h : Commute ((k₀ : G) ^ ((n : ℤ) * i)) h :=
          (hp.commute hh (K.zpow_mem k₀.2 _)).symm
        rw [hk_eq, NonabelianExteriorSquare.wedge_mul_left, hc_d.eq, mul_inv_cancel_right,
          hc_h.eq, mul_inv_cancel_right]
        have h1 : NonabelianExteriorSquare.wedge (dK : G) h = 1 := by
          have hsw := hwedge_HD dK h hdK hh
          rw [NonabelianExteriorSquare.wedge_swap] at hsw; exact inv_eq_one.mp hsw
        have hc_k₀h : Commute (k₀ : G) h := (hp.commute hh k₀.2).symm
        have hpow_d : h ^ n ∈ D := by
          have hn_eq : Fintype.card (H ⧸ D.subgroupOf H) = n := Nat.card_eq_fintype_card.symm
          have hq : ((⟨h ^ n, H.pow_mem hh n⟩ : H) : H ⧸ D.subgroupOf H) = 1 := by
            change ((⟨h, hh⟩ : H) : H ⧸ D.subgroupOf H) ^ n = 1
            rw [← hn_eq]; exact pow_card_eq_one
          exact (QuotientGroup.eq_one_iff (⟨h ^ n, H.pow_mem hh n⟩ : H)).mp hq
        have h2 : NonabelianExteriorSquare.wedge ((k₀ : G) ^ ((n : ℤ) * i)) h = 1 := by
          rw [wedge_zpow_left_of_commute hc_k₀h, zpow_mul,
            ← wedge_zpow_right_of_commute hc_k₀h, zpow_natCast,
            hwedge_KK (k₀ : G) (h ^ n) k₀.2 (hp_inf ▸ hpow_d).2, one_zpow]
        rw [h1, h2, mul_one]
      rw [Group.mem_exteriorCenter_iff]
      intro g
      obtain ⟨h, hh, k₁, hk₁, rfl⟩ := hp_mul g
      rw [NonabelianExteriorSquare.wedge_mul_right, (hp.commute hh hk).eq, mul_inv_cancel_right,
        (hp.commute hh hk₁).eq, mul_inv_cancel_right, hwedge_h h hh, hwedge_KK k k₁ hk hk₁,
        mul_one]

/-- **Corollary 3.7** (`AKTQBogo9.tex:220–222`): Let $G$ be an internal central product of $H$
and $K$ amalgamating $D$. If $K$ is cyclic, $\gcd(|H / D|, |K / D|) = 1$, and $D \le Z^\wedge(H)$,
then $M(G) \simeq_+ M(H)$. -/
theorem schurMultiplierAddEquivOfInternalCentralProduct {G : Type u} [Group G]
    {H K D : Subgroup G} (hp : IsInternalCentralProduct H K D) [IsCyclic K]
    (hcop : Nat.Coprime (Nat.card (H ⧸ D.subgroupOf H)) (Nat.card (K ⧸ D.subgroupOf K)))
    (hD : D.subgroupOf H ≤ Group.exteriorCenter H) :
    Nonempty (Group.SchurMultiplier G ≃+ Group.SchurMultiplier H) := by
  have hK := hp.right_le_exteriorCenter_of_isCyclic_of_coprime hcop hD
  have hinf : (H ⊓ K).subgroupOf H ≤ Group.exteriorCenter H := by
    rw [(isInternalCentralProduct_iff.mp hp).2.1]; exact hD
  exact schurMultiplierAddEquivOfSupExteriorCenter hK hp.sup_eq_top hinf

end Corollary3_7

/-! ## 7. Corollary 3.8: Direct Product with a Coprime Cyclic Factor -/

section Corollary3_8

/-- **Corollary 3.8**: If $K$ is cyclic and $\gcd(|H|, |K|) = 1$, then
$M(H \times K) \simeq_+ M(H)$. -/
theorem schurMultiplierAddEquivProdOfIsCyclicOfCoprime {H : Type u} {K : Type v}
    [Group H] [Group K] [IsCyclic K] (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) :
    Nonempty (Group.SchurMultiplier (H × K) ≃+ Group.SchurMultiplier H) := by
  let H' : Subgroup (H × K) := (MonoidHom.inl H K).range
  let K' : Subgroup (H × K) := (MonoidHom.inr H K).range
  have hp : IsInternalCentralProduct H' K' ⊥ := by
    rw [isInternalCentralProduct_iff]
    refine ⟨fun ⟨h, k⟩ ↦ ⟨(h, 1), ⟨h, rfl⟩, (1, k), ⟨k, rfl⟩, ?_⟩, ?_, ?_⟩
    · ext <;> simp
    · rw [eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨h, hh⟩, ⟨k, hk⟩⟩
      simp only [Prod.mk.injEq, MonoidHom.inl_apply, MonoidHom.inr_apply] at hh hk
      rw [Subgroup.mem_bot]; ext <;> simp [← hh.2, ← hk.1]
    · rw [eq_bot_iff, Subgroup.commutator_le]
      rintro _ ⟨h, rfl⟩ _ ⟨k, rfl⟩
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; ext <;> simp
  let eH : H ≃* H' :=
    { toFun := fun h ↦ ⟨(h, 1), h, rfl⟩, invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _, rfl⟩ ↦ rfl
      map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  let eK : K ≃* K' :=
    { toFun := fun k ↦ ⟨(1, k), k, rfl⟩, invFun := fun y ↦ y.1.2
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _, rfl⟩ ↦ rfl
      map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  have : IsCyclic K' := isCyclic_of_surjective eK eK.surjective
  have : ((⊥ : Subgroup (H × K)).subgroupOf H').Normal := hp.normal_subgroupOf_left
  have : ((⊥ : Subgroup (H × K)).subgroupOf K').Normal := hp.normal_subgroupOf_right
  have hbotH : (⊥ : Subgroup (H × K)).subgroupOf H' = ⊥ := by
    ext x; rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subgroup.mem_bot,
      Subtype.ext_iff, OneMemClass.coe_one]
  have hbotK : (⊥ : Subgroup (H × K)).subgroupOf K' = ⊥ := by
    ext x; rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subgroup.mem_bot,
      Subtype.ext_iff, OneMemClass.coe_one]
  have hcardH : Nat.card (H' ⧸ (⊥ : Subgroup (H × K)).subgroupOf H') = Nat.card H :=
    Nat.card_congr
      (((QuotientGroup.quotientMulEquivOfEq hbotH).trans QuotientGroup.quotientBot).trans
        eH.symm).toEquiv
  have hcardK : Nat.card (K' ⧸ (⊥ : Subgroup (H × K)).subgroupOf K') = Nat.card K :=
    Nat.card_congr
      (((QuotientGroup.quotientMulEquivOfEq hbotK).trans QuotientGroup.quotientBot).trans
        eK.symm).toEquiv
  obtain ⟨e1⟩ := schurMultiplierAddEquivOfInternalCentralProduct hp
    (by rw [hcardH, hcardK]; exact hcop) (by rw [hbotH]; exact bot_le)
  exact ⟨e1.trans (Group.SchurMultiplier.congr eH.symm).toAddEquiv⟩

/-- Non-abelian witness for **Corollary 3.8**:
$M(D_8 \times \mathbb{Z}/3\mathbb{Z}) \simeq_+ M(D_8)$. -/
theorem schurMultiplierAddEquiv_dihedralGroup_four_prod_zmod_three :
    Nonempty (Group.SchurMultiplier (DihedralGroup 4 × Multiplicative (ZMod 3)) ≃+
      Group.SchurMultiplier (DihedralGroup 4)) := by
  have hcop : Nat.Coprime (Nat.card (DihedralGroup 4))
      (Nat.card (Multiplicative (ZMod 3))) := by
    rw [DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  exact schurMultiplierAddEquivProdOfIsCyclicOfCoprime hcop

end Corollary3_8

end Papers.arxiv_2207_06005
