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
public import PaperLib.GroupTheory.FiniteAbelian.Capable
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Exterior Center Bounds and Generator Rank Invariance for Finite $p$-Groups

This module formalizes the second half of Section 3 of Antony, Sathasivam, and Thomas
(`arXiv:2207.06005`, `AKTQBogo9.tex`, lines 238–264):

- **Lemma 3.9 (`AKTQBogo9.tex:240–242`)**: Universal factorization property of $G / Z^\wedge(G)$: if
  $G / N$ is capable, then $Z^\wedge(G) \le N$ (`exteriorCenter_le_of_isCapable_quotient`).
- **Corollary 3.10 (`AKTQBogo9.tex:246–248`)**: For a finite non-cyclic $p$-group $G$,
  $Z^\wedge(G) \le \Phi(G)$ (`exteriorCenter_le_frattini`).
- **Corollary 3.11**: For a finite group $G$ with
  $G / [G, G] \cong \mathbb{Z}_{n_1} \times \cdots \times \mathbb{Z}_{n_{k+2}}$
  ($n_i \mid n_{i+1}$), $Z^\wedge(G) \le [G, G] \cdot G^{n_{k+1}}$
  (`exteriorCenter_le_commutator_sup_agemo_of_abelianization_equiv`), and when $G / [G, G]$ is
  capable, $Z^\wedge(G) \le [G, G]$
  (`exteriorCenter_le_commutator_of_isCapable_abelianization`).
- **Theorem 3.12**: For nontrivial finite $p$-groups $G$ and $H$ (more generally whenever
  `Nontrivial G ↔ Nontrivial H`), if $G / Z^\wedge(G) \cong H / Z^\wedge(H)$, then $d(G) = d(H)$
  (`rank_eq_of_quotient_exteriorCenter_mulEquiv`,
  `rank_eq_of_quotient_exteriorCenter_mulEquiv_of_nontrivial_iff`), and in particular exterior
  isoclinism preserves $d(G)$ (`rank_eq_of_isExteriorIsoclinic`). Sharpness and non-vacuity
  witnesses clarify the nontriviality hypothesis (`PUnit` vs `Multiplicative (ZMod 2)`) and
  exhibit non-isomorphic exterior-isoclinic finite $2$-groups of rank $2$
  (`Multiplicative (ZMod 4) × Multiplicative (ZMod 2)` vs
  `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`).

## Main declarations

- `Papers.«arxiv-2207.06005».exteriorCenter_le_of_isCapable_quotient`
- `Papers.«arxiv-2207.06005».exteriorCenter_le_frattini`
- `Papers.«arxiv-2207.06005».exteriorCenter_le_commutator_sup_agemo_of_abelianization_equiv`,
  `exteriorCenter_le_commutator_of_isCapable_abelianization`
- `Papers.«arxiv-2207.06005».unicentral_finite_abelian_isCyclic`,
  `rank_eq_of_quotient_exteriorCenter_mulEquiv`,
  `rank_eq_of_quotient_exteriorCenter_mulEquiv_of_nontrivial_iff`,
  `rank_eq_of_isExteriorIsoclinic`,
  `rank_eq_of_isExteriorIsoclinic_of_nontrivial_iff`

## Source correspondence

- `AKTQBogo9.tex`, Section 3, lines 238–264.
-/

public section

namespace Papers.arxiv_2207_06005

open Subgroup Group.NonabelianTensorMod
open scoped commutatorElement

universe u v

/-! ## 1. Lemma 3.9 and Corollaries 3.10–3.11: Bounds on the Exterior Center -/

section ExteriorCenterBounds

/-- **Lemma 3.9** (`AKTQBogo9.tex:240–242`): Let $G$ be a group and $N \trianglelefteq G$. If
$G / N$ is capable, then $Z^\wedge(G) \le N$. -/
theorem exteriorCenter_le_of_isCapable_quotient {G : Type u} [Group G]
    {N : Subgroup G} [N.Normal] (hcap : Group.IsCapable (G ⧸ N)) :
    Group.exteriorCenter G ≤ N := by
  intro g hg
  by_contra hgN
  have hbot : Group.exteriorCenter (G ⧸ N) = ⊥ :=
    Group.isCapable_iff_exteriorCenter_eq_bot.mp hcap
  have hnot_mem : (g : G ⧸ N) ∉ Group.exteriorCenter (G ⧸ N) := by
    rwa [hbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  rw [Group.mem_exteriorCenter_iff] at hnot_mem
  push Not at hnot_mem
  obtain ⟨hbar, hw_ne⟩ := hnot_mem
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective hbar
  have hmap : NonabelianExteriorSquare.map (QuotientGroup.mk' N)
      (NonabelianExteriorSquare.wedge g h) = 1 := by
    rw [(Group.mem_exteriorCenter_iff.mp hg) h, map_one]
  rw [NonabelianExteriorSquare.map_wedge] at hmap
  exact hw_ne hmap

/-- **Corollary 3.10** (`AKTQBogo9.tex:246–248`): For a finite non-cyclic $p$-group $G$,
$Z^\wedge(G) \le \Phi(G)$. -/
theorem exteriorCenter_le_frattini {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    Group.exteriorCenter G ≤ frattini G :=
  exteriorCenter_le_of_isCapable_quotient (IsPGroup.isCapable_quotient_frattini hG hnc)

/-- **Corollary 3.11 (part 1)**: If $G$ is a finite group whose abelianization satisfies
$G / [G, G] \cong \prod_{i=0}^{k+1} \mathbb{Z}_{n_i}$ with $n_i \mid n_{i+1}$, then
$Z^\wedge(G) \le [G, G] \cdot G^{n_k}$. -/
theorem exteriorCenter_le_commutator_sup_agemo_of_abelianization_equiv
    {G : Type u} [Group G] [Finite G] {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn_dvd : ∀ i : Fin (k + 1), n i.castSucc ∣ n i.succ)
    (e : Group.Abelianization G ≃* ∀ i : Fin (k + 2), Multiplicative (ZMod (n i))) :
    Group.exteriorCenter G ≤
      commutator G ⊔ (⊤ : Subgroup G).agemo (n (Fin.castSucc (Fin.last k))) 1 :=
  exteriorCenter_le_of_isCapable_quotient
    (Group.isCapable_quotient_commutator_sup_agemo_of_abelianization_equiv n hn_dvd e)

/-- **Corollary 3.11 (part 2)**: If $G / [G, G]$ is capable, then $Z^\wedge(G) \le [G, G]$. -/
theorem exteriorCenter_le_commutator_of_isCapable_quotient_commutator {G : Type u} [Group G]
    (hcap : Group.IsCapable (G ⧸ commutator G)) :
    Group.exteriorCenter G ≤ commutator G :=
  exteriorCenter_le_of_isCapable_quotient hcap

/-- **Corollary 3.11 (part 2, via `Abelianization G`)**: If `Abelianization G` is capable, then
$Z^\wedge(G) \le [G, G]$. -/
theorem exteriorCenter_le_commutator_of_isCapable_abelianization {G : Type u} [Group G]
    (hcap : Group.IsCapable (Group.Abelianization G)) :
    Group.exteriorCenter G ≤ commutator G := by
  let e : Group.Abelianization G ≃* (G ⧸ commutator G) := MulEquiv.refl _
  exact exteriorCenter_le_commutator_of_isCapable_quotient_commutator
    (Group.IsCapable.of_mulEquiv e)

end ExteriorCenterBounds

/-! ## 2. Theorem 3.12: Generator Rank Invariance for Finite $p$-Groups -/

section RankInvariance

/-- A unicentral finite abelian group is cyclic. -/
theorem unicentral_finite_abelian_isCyclic {G : Type u} [CommGroup G] [Finite G]
    (hu : IsUnicentral G) : IsCyclic G := by
  have hepi : Group.epicenter G = ⊤ := by
    rw [← Group.exteriorCenter_eq_epicenter, isUnicentral_iff.mp hu]
    exact eq_top_iff.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr fun y ↦ mul_comm y x
  exact CommGroup.isCyclic_of_epicenter_eq_top hepi

/-- Any finite group satisfying $Z^\wedge(G) = G$ is cyclic. -/
theorem isCyclic_of_exteriorCenter_eq_top {G : Type u} [Group G] [Finite G]
    (h : Group.exteriorCenter G = ⊤) : IsCyclic G := by
  have hcen : Subgroup.center G = ⊤ :=
    top_le_iff.mp (h ▸ Group.exteriorCenter_le_center G)
  let commG : CommGroup G :=
    { mul_comm := fun a b ↦
        (Subgroup.mem_center_iff.mp (hcen ▸ Subgroup.mem_top a) b).symm }
  have hepi : @Group.epicenter G commG.toGroup = ⊤ := by
    change Group.epicenter G = ⊤
    rwa [← Group.exteriorCenter_eq_epicenter]
  exact @CommGroup.isCyclic_of_epicenter_eq_top G commG _ hepi

private lemma rank_eq_of_mulEquiv_isPGroup {p : ℕ} [Fact p.Prime] {A : Type u} {B : Type v}
    [Group A] [Group B] [Finite A] [Finite B]
    (hA : IsPGroup p A) (hB : IsPGroup p B) (e : A ≃* B) :
    Group.rank A = Group.rank B := by
  let φ : A →* (B ⧸ frattini B) := (QuotientGroup.mk' (frattini B)).comp e.toMonoidHom
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp e.surjective
  have hφ_ker : frattini A = φ.ker := by
    have hmap := hA.map_frattini_eq_of_surjective (f := e.toMonoidHom) e.surjective
    ext a
    simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rw [← hmap]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨a', ha', hae⟩ ↦ (e.injective hae) ▸ ha'⟩
  let eFrat : (A ⧸ frattini A) ≃* (B ⧸ frattini B) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have hpow : p ^ Group.rank A = p ^ Group.rank B := by
    rw [← hA.natCard_quotient_frattini_eq_pow_rank,
      ← hB.natCard_quotient_frattini_eq_pow_rank]
    exact Nat.card_congr eFrat.toEquiv
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow

private lemma rank_eq_rank_quotient_exteriorCenter {p : ℕ} [Fact p.Prime] {G : Type u}
    [Group G] [Finite G] (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    Group.rank G = Group.rank (G ⧸ Group.exteriorCenter G) := by
  let Z := Group.exteriorCenter G
  have hZ_le : Z ≤ frattini G := exteriorCenter_le_frattini hG hnc
  let π : G →* G ⧸ Z := QuotientGroup.mk' Z
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hGZ : IsPGroup p (G ⧸ Z) := hG.of_surjective π hπ_surj
  let ψ : G →* ((G ⧸ Z) ⧸ frattini (G ⧸ Z)) :=
    (QuotientGroup.mk' (frattini (G ⧸ Z))).comp π
  have hψ_surj : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective _).comp hπ_surj
  have hψ_ker : frattini G = ψ.ker := by
    have hcomap := hG.comap_frattini_eq_of_surjective hπ_surj
    rw [QuotientGroup.ker_mk', sup_eq_left.mpr hZ_le] at hcomap
    rw [← hcomap]
    ext g
    simp [ψ, π]
  let eFrat : (G ⧸ frattini G) ≃* ((G ⧸ Z) ⧸ frattini (G ⧸ Z)) :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hpow : p ^ Group.rank G = p ^ Group.rank (G ⧸ Z) := by
    rw [← hG.natCard_quotient_frattini_eq_pow_rank,
      ← hGZ.natCard_quotient_frattini_eq_pow_rank]
    exact Nat.card_congr eFrat.toEquiv
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow

/-- **Theorem 3.12 (with `Nontrivial G ↔ Nontrivial H`)**: Let $G$ and $H$ be finite $p$-groups
that are either both trivial or both nontrivial. If $G / Z^\wedge(G) \simeq_* H / Z^\wedge(H)$,
then $d(G) = d(H)$. -/
theorem rank_eq_of_quotient_exteriorCenter_mulEquiv_of_nontrivial_iff {p : ℕ} [Fact p.Prime]
    {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    (hnt : Nontrivial G ↔ Nontrivial H) (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : (G ⧸ Group.exteriorCenter G) ≃* (H ⧸ Group.exteriorCenter H)) :
    Group.rank G = Group.rank H := by
  by_cases hGnt : Nontrivial G
  · have hHnt : Nontrivial H := hnt.mp hGnt
    by_cases hGc : IsCyclic G
    · have hZtopG : Group.exteriorCenter G = ⊤ := Group.exteriorCenter_eq_top_of_isCyclic G
      have hsubQ_H : Subsingleton (H ⧸ Group.exteriorCenter H) := ⟨fun a b ↦ by
        apply e.symm.injective
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.symm a)
        obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e.symm b)
        rw [← hx, ← hy, QuotientGroup.eq, hZtopG]
        exact Subgroup.mem_top _⟩
      have hZtopH : Group.exteriorCenter H = ⊤ := by
        rw [eq_top_iff]
        intro h _
        have hq : (h : H ⧸ Group.exteriorCenter H) = 1 := Subsingleton.elim _ _
        exact (QuotientGroup.eq_one_iff _).mp hq
      have hHc : IsCyclic H := isCyclic_of_exteriorCenter_eq_top hZtopH
      rw [Group.isCyclic_iff_rank_eq_one.mp hGc, Group.isCyclic_iff_rank_eq_one.mp hHc]
    · by_cases hHc : IsCyclic H
      · have hZtopH : Group.exteriorCenter H = ⊤ := Group.exteriorCenter_eq_top_of_isCyclic H
        have hsubQ_G : Subsingleton (G ⧸ Group.exteriorCenter G) := ⟨fun a b ↦ by
          apply e.injective
          obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e a)
          obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e b)
          rw [← hx, ← hy, QuotientGroup.eq, hZtopH]
          exact Subgroup.mem_top _⟩
        have hZtopG : Group.exteriorCenter G = ⊤ := by
          rw [eq_top_iff]
          intro g _
          have hq : (g : G ⧸ Group.exteriorCenter G) = 1 := Subsingleton.elim _ _
          exact (QuotientGroup.eq_one_iff _).mp hq
        exact absurd (isCyclic_of_exteriorCenter_eq_top hZtopG) hGc
      · have hGZ : IsPGroup p (G ⧸ Group.exteriorCenter G) :=
          hG.of_surjective _ (QuotientGroup.mk'_surjective _)
        have hHZ : IsPGroup p (H ⧸ Group.exteriorCenter H) :=
          hH.of_surjective _ (QuotientGroup.mk'_surjective _)
        rw [rank_eq_rank_quotient_exteriorCenter hG hGc,
          rank_eq_rank_quotient_exteriorCenter hH hHc]
        exact rank_eq_of_mulEquiv_isPGroup hGZ hHZ e
  · have hHnt : ¬ Nontrivial H := mt hnt.mpr hGnt
    have hsubG : Subsingleton G := not_nontrivial_iff_subsingleton.mp hGnt
    have hsubH : Subsingleton H := not_nontrivial_iff_subsingleton.mp hHnt
    have hrG : Group.rank G = 0 := by
      have hcl : Subgroup.closure ((∅ : Finset G) : Set G) = ⊤ := by
        rw [eq_top_iff]
        intro g _
        rw [Subsingleton.elim g 1]
        exact Subgroup.one_mem _
      exact Nat.eq_zero_of_le_zero ((Group.rank_le hcl).trans_eq Finset.card_empty)
    have hrH : Group.rank H = 0 := by
      have hcl : Subgroup.closure ((∅ : Finset H) : Set H) = ⊤ := by
        rw [eq_top_iff]
        intro h _
        rw [Subsingleton.elim h 1]
        exact Subgroup.one_mem _
      exact Nat.eq_zero_of_le_zero ((Group.rank_le hcl).trans_eq Finset.card_empty)
    rw [hrG, hrH]

/-- **Theorem 3.12**: Let $G$ and $H$ be nontrivial finite $p$-groups. If
$G / Z^\wedge(G) \simeq_* H / Z^\wedge(H)$, then $d(G) = d(H)$. -/
theorem rank_eq_of_quotient_exteriorCenter_mulEquiv {p : ℕ} [Fact p.Prime]
    {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    [Nontrivial G] [Nontrivial H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : (G ⧸ Group.exteriorCenter G) ≃* (H ⧸ Group.exteriorCenter H)) :
    Group.rank G = Group.rank H :=
  rank_eq_of_quotient_exteriorCenter_mulEquiv_of_nontrivial_iff
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩ hG hH e

/-- **Theorem 3.12 (exterior isoclinism corollary with `Nontrivial G ↔ Nontrivial H`)**: if
$G$ and $H$ are exterior isoclinic finite $p$-groups that are either both trivial or both
nontrivial, then $d(G) = d(H)$. -/
theorem rank_eq_of_isExteriorIsoclinic_of_nontrivial_iff {p : ℕ} [Fact p.Prime]
    {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    (hnt : Nontrivial G ↔ Nontrivial H) (hG : IsPGroup p G) (hH : IsPGroup p H)
    (hiso : IsExteriorIsoclinic G H) :
    Group.rank G = Group.rank H := by
  obtain ⟨α, _, _⟩ := isExteriorIsoclinic_iff.mp hiso
  exact rank_eq_of_quotient_exteriorCenter_mulEquiv_of_nontrivial_iff hnt hG hH α

/-- **Theorem 3.12 (exterior isoclinism corollary)**: If $G$ and $H$ are exterior isoclinic
nontrivial finite $p$-groups, then $d(G) = d(H)$. -/
theorem rank_eq_of_isExteriorIsoclinic {p : ℕ} [Fact p.Prime]
    {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    [Nontrivial G] [Nontrivial H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (hiso : IsExteriorIsoclinic G H) :
    Group.rank G = Group.rank H :=
  rank_eq_of_isExteriorIsoclinic_of_nontrivial_iff
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩ hG hH hiso

end RankInvariance

/-! ## 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness witness for the nontriviality assumption in Theorem 3.12: `PUnit` and
`Multiplicative (ZMod 2)` are both finite $2$-groups that are exterior isoclinic with
$G / Z^\wedge(G) \simeq_* H / Z^\wedge(H) \simeq_* 1$, yet $d(PUnit) = 0 \neq 1 = d(C_2)$. -/
theorem quotient_exteriorCenter_mulEquiv_and_rank_ne_punit_zmod_two :
    IsPGroup 2 PUnit.{u + 1} ∧ IsPGroup 2 (Multiplicative (ZMod 2)) ∧
      Nonempty ((PUnit.{u + 1} ⧸ Group.exteriorCenter PUnit.{u + 1}) ≃*
        (Multiplicative (ZMod 2) ⧸ Group.exteriorCenter (Multiplicative (ZMod 2)))) ∧
      IsExteriorIsoclinic PUnit.{u + 1} (Multiplicative (ZMod 2)) ∧
      Group.rank PUnit.{u + 1} ≠ Group.rank (Multiplicative (ZMod 2)) := by
  have hp1 : IsPGroup 2 PUnit.{u + 1} := IsPGroup.of_card (n := 0) (by simp)
  have hp2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)
  have hz2 : Group.exteriorCenter (Multiplicative (ZMod 2)) = ⊤ :=
    Group.exteriorCenter_eq_top_of_isCyclic _
  have hsub1 : Subsingleton (PUnit.{u + 1} ⧸ Group.exteriorCenter PUnit.{u + 1}) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim x y]⟩
  have hsub2 : Subsingleton
      (Multiplicative (ZMod 2) ⧸ Group.exteriorCenter (Multiplicative (ZMod 2))) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq, hz2]
    exact Subgroup.mem_top _⟩
  let e : (PUnit.{u + 1} ⧸ Group.exteriorCenter PUnit.{u + 1}) ≃*
      (Multiplicative (ZMod 2) ⧸ Group.exteriorCenter (Multiplicative (ZMod 2))) :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  have hcomm2 : commutator (Multiplicative (ZMod 2)) = ⊥ := by
    rw [_root_.commutator_def, eq_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm a b
  have hiso : IsExteriorIsoclinic PUnit.{u + 1} (Multiplicative (ZMod 2)) := by
    rw [isExteriorIsoclinic_iff]
    let β : ↥(commutator PUnit.{u + 1}) ≃* ↥(commutator (Multiplicative (ZMod 2))) :=
      { toFun := fun _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun b ↦ Subtype.ext (Subgroup.mem_bot.mp (hcomm2.le b.2)).symm
        map_mul' := fun _ _ ↦ (mul_one 1).symm }
    refine ⟨e, β, fun _ _ h₁ h₂ _ _ ↦ ?_⟩
    change (1 : Multiplicative (ZMod 2)) = ⁅h₁, h₂⁆
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm h₁ h₂)]
  have hr1 : Group.rank PUnit.{u + 1} = 0 := by
    have hcl : Subgroup.closure ((∅ : Finset PUnit.{u + 1}) : Set PUnit.{u + 1}) = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _
    exact Nat.eq_zero_of_le_zero ((Group.rank_le hcl).trans_eq Finset.card_empty)
  have hr2 : Group.rank (Multiplicative (ZMod 2)) = 1 :=
    Group.isCyclic_iff_rank_eq_one.mp inferInstance
  exact ⟨hp1, hp2, ⟨e⟩, hiso, by omega⟩

/-- Non-vacuity witness for Theorem 3.12: $G = C_4 \times C_2$ and $H = C_2 \times C_2$ are
non-isomorphic ($|G| = 8 \neq 4 = |H|$) exterior-isoclinic finite $2$-groups, both of generator
rank $2$. -/
theorem witness_nonisomorphic_isExteriorIsoclinic_two_groups :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
    let H := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    IsPGroup 2 G ∧ IsPGroup 2 H ∧ Nat.card G ≠ Nat.card H ∧
      IsExteriorIsoclinic G H ∧ Group.rank G = 2 ∧ Group.rank H = 2 := by
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let H := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have hpG : IsPGroup 2 G :=
    IsPGroup.of_card (n := 3) (by
      rw [Nat.card_prod, Nat.card_congr (Multiplicative.toAdd (α := ZMod 4)),
        Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod, Nat.card_zmod]
      decide)
  have hpH : IsPGroup 2 H :=
    IsPGroup.of_card (n := 2) (by
      rw [Nat.card_prod, Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod]
      decide)
  have hcard_ne : Nat.card G ≠ Nat.card H := by
    rw [Nat.card_prod, Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd (α := ZMod 4)),
      Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod, Nat.card_zmod]
    decide
  let z : G := (Multiplicative.ofAdd (2 : ZMod 4), 1)
  let c42 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let φ : G →* H :=
    { toFun := fun ⟨a, b⟩ ↦ (Multiplicative.ofAdd (c42 a.toAdd), b)
      map_one' := by
        apply Prod.ext
        · change Multiplicative.ofAdd (c42 0) = 1
          rw [map_zero, ofAdd_zero]
        · rfl
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        apply Prod.ext
        · change Multiplicative.ofAdd (c42 (a₁.toAdd + a₂.toAdd)) =
            Multiplicative.ofAdd (c42 a₁.toAdd) * Multiplicative.ofAdd (c42 a₂.toAdd)
          rw [map_add, ofAdd_add]
        · rfl }
  have hφ_surj : Function.Surjective φ := fun ⟨a, b⟩ ↦ by
    refine ⟨(Multiplicative.ofAdd (a.toAdd.val : ZMod 4), b), ?_⟩
    apply Prod.ext
    · change Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
        (a.toAdd.val : ZMod 4)) = a
      rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · rfl
  have hφ_ker : φ.ker = Subgroup.zpowers z := by
    ext ⟨a, b⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [MonoidHom.mem_ker] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change b = 1 at h2
      have ha2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.toAdd = 0 := by
        simpa [φ, c42] using h1
      have hc42 : ∀ x : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 →
          x = 0 ∨ x = 2 := by
        intro x hx
        fin_cases x
        · exact Or.inl rfl
        · cases hx
        · exact Or.inr rfl
        · cases hx
      rcases hc42 a.toAdd ha2 with h0 | h2'
      · have ha1 : a = 1 := Multiplicative.toAdd.injective h0
        rw [ha1, h2]
        exact Subgroup.one_mem _
      · have ha2' : a = Multiplicative.ofAdd (2 : ZMod 4) := Multiplicative.toAdd.injective h2'
        rw [ha2', h2]
        exact Subgroup.mem_zpowers z
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      change φ (a, b) = 1
      rw [← hk, map_zpow]
      have hz1 : φ z = 1 := by decide
      rw [hz1, one_zpow]
  have hz_mem : z ∈ Group.exteriorCenter G := by
    rw [Group.mem_exteriorCenter_iff]
    intro ⟨h₁, h₂⟩
    have hsplit : (h₁, h₂) = (h₁, (1 : Multiplicative (ZMod 2))) * (1, h₂) := by
      ext <;> simp
    rw [hsplit, NonabelianExteriorSquare.wedge_mul_right_of_commGroup]
    let x : G := (Multiplicative.ofAdd (1 : ZMod 4), 1)
    have hz_eq : z = x * x := by decide
    have h1 : NonabelianExteriorSquare.wedge z (h₁, (1 : Multiplicative (ZMod 2))) = 1 := by
      have hx1 : (h₁, (1 : Multiplicative (ZMod 2))) = x ^ h₁.toAdd.val := by
        apply Prod.ext
        · change h₁ = Multiplicative.ofAdd (1 : ZMod 4) ^ h₁.toAdd.val
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
        · change (1 : Multiplicative (ZMod 2)) =
            (MonoidHom.snd (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)))
              (x ^ h₁.toAdd.val)
          rw [map_pow]
          simp [x]
      have hz2 : z = x ^ 2 := by rw [hz_eq, sq]
      rw [hz2, hx1]
      have hpow_l : ∀ m : ℕ, NonabelianExteriorSquare.wedge (x ^ m) (x ^ h₁.toAdd.val) =
          (NonabelianExteriorSquare.wedge x (x ^ h₁.toAdd.val)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup, ih, pow_succ]
      have hpow_r : ∀ k : ℕ, NonabelianExteriorSquare.wedge x (x ^ k) = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, NonabelianExteriorSquare.wedge_mul_right_of_commGroup, ih,
            NonabelianExteriorSquare.wedge_self, mul_one]
      rw [hpow_l, hpow_r, one_pow]
    have h2 : NonabelianExteriorSquare.wedge z (1, h₂) = 1 := by
      have hh2 : (1, h₂) * ((1 : Multiplicative (ZMod 4)), h₂) = 1 := by
        apply Prod.ext
        · simp
        · change h₂ * h₂ = 1
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_one]
          fin_cases h₂ <;> decide
      rw [hz_eq, NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup,
        ← NonabelianExteriorSquare.wedge_mul_right_of_commGroup, hh2,
        NonabelianExteriorSquare.wedge_one_right]
    rw [h1, h2, mul_one]
  have hzG_eq : Group.exteriorCenter G = φ.ker := by
    refine le_antisymm ?_ ?_
    · have : Group.IsCapable H := Group.instIsCapableMultiplicativeZModTwoProd
      have hcapQ : Group.IsCapable (G ⧸ φ.ker) :=
        Group.IsCapable.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm
      exact exteriorCenter_le_of_isCapable_quotient hcapQ
    · rw [hφ_ker, Subgroup.zpowers_le]
      exact hz_mem
  have hzH_eq : Group.exteriorCenter H = ⊥ :=
    Group.isCapable_iff_exteriorCenter_eq_bot.mp Group.instIsCapableMultiplicativeZModTwoProd
  let α : (G ⧸ Group.exteriorCenter G) ≃* (H ⧸ Group.exteriorCenter H) :=
    ((QuotientGroup.quotientMulEquivOfEq hzG_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)).trans
      ((QuotientGroup.quotientMulEquivOfEq hzH_eq).trans QuotientGroup.quotientBot).symm
  have hcommG : commutator G = ⊥ := by
    rw [_root_.commutator_def, eq_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm a b
  have hcommH : commutator H = ⊥ := by
    rw [_root_.commutator_def, eq_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm a b
  let β : ↥(commutator G) ≃* ↥(commutator H) :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun a ↦ Subtype.ext (Subgroup.mem_bot.mp (hcommG.le a.2)).symm
      right_inv := fun b ↦ Subtype.ext (Subgroup.mem_bot.mp (hcommH.le b.2)).symm
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  have hiso : IsExteriorIsoclinic G H := by
    rw [isExteriorIsoclinic_iff]
    refine ⟨α, β, fun g₁ g₂ h₁ h₂ _ _ ↦ ?_⟩
    change (1 : H) = ⁅h₁, h₂⁆
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm h₁ h₂)]
  have hrH : Group.rank H = 2 := by
    have eH : H ≃* Multiplicative (ZMod 2 × ZMod 2) :=
      { toFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
        invFun := fun q ↦ (Multiplicative.ofAdd q.toAdd.1, Multiplicative.ofAdd q.toAdd.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hp2' : IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) :=
      IsPGroup.of_card (n := 2) (by
        rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod 2 × ZMod 2)),
          Nat.card_prod, Nat.card_zmod]
        decide)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [rank_eq_of_mulEquiv_isPGroup hpH hp2' eH]
    exact rank_multiplicative_zmod_two_prod
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrG : Group.rank G = 2 :=
    (rank_eq_of_isExteriorIsoclinic hpG hpH hiso).trans hrH
  exact ⟨hpG, hpH, hcard_ne, hiso, hrG, hrH⟩

/-- Non-abelian positive witness: $D_8 = \mathrm{DihedralGroup}\, 4$ is a finite $2$-group with
trivial exterior center and generator rank $2$. -/
theorem witness_dihedralGroup_four_rank :
    IsPGroup 2 (DihedralGroup 4) ∧
      Group.exteriorCenter (DihedralGroup 4) = ⊥ ∧
      Group.rank (DihedralGroup 4) = 2 := by
  refine ⟨IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide),
    Group.exteriorCenter_dihedralGroup_four, ?_⟩
  exact rank_dihedralGroup_four

end Witnesses

end Papers.arxiv_2207_06005
