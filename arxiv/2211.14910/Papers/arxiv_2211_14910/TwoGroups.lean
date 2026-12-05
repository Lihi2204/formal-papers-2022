module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Burrell, William Cocke, Ryan
   McCulloch, "On groups with few subgroups not in the Chermak-Delgado lattice",
   arXiv:2211.14910, https://arxiv.org/abs/2211.14910, DOI:
   https://doi.org/10.1007/s40598-023-00237-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2211_14910.Defs

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Papers.arxiv_2211_14910.AbelianClassification
import Papers.arxiv_2211_14910.InductiveStep
import Papers.arxiv_2211_14910.NilpotentReduction
import Papers.arxiv_2211_14910.Preliminaries
import Papers.arxiv_2211_14910.Recognition
import Papers.arxiv_2211_14910.SmallTwoGroups
import Papers.arxiv_2211_14910.SubgroupConditions
import Papers.arxiv_2211_14910.ThreeGroups

/-!
# Classification of Nonabelian $2$-Groups with $\delta_{\mathcal{CD}}(G) \le 4$

This module completes the $2$-group classification track of Burrell–Cocke–McCulloch
(`arXiv:2211.14910v1`) under standard Lean axioms, without SmallGroups tables.

## Main declarations

- `Papers.arxiv_2211_14910.order_32_cond_classification`: classification of order-$32$ groups
  satisfying the three subgroup conditions of `lem: lt5_conds` and the order-$16$ coatom list.
- `Papers.arxiv_2211_14910.subgroup_order_32_classification`: classification of order-$32$
  subgroups of a finite $2$-group $G$ with $3 \le \delta_{\mathcal{CD}}(G) \le 4$ (`lem: 32`).
- `Papers.arxiv_2211_14910.subgroup_two_pow_classification`: inductive classification of
  order-$2^k$ ($k \ge 5$) subgroups via `thm: up`.
- `Papers.arxiv_2211_14910.nonempty_mulEquiv_quaternionGroup_two_of_isPGroup_two_deltaCD_le_four`:
  every finite nonabelian $2$-group with $\delta_{\mathcal{CD}}(G) \le 4$ is isomorphic to
  $Q_8 = \mathrm{QuaternionGroup}\; 2$ (`thm: lt52`).

## Source correspondence

- `alternative_proofs.tex` (lines 29–81, `arXiv:2211.14910v1`):
  - `lem: 32` (lines 29–42): `order_32_cond_classification`, `subgroup_order_32_classification`.
  - Higher $2$-power propagation (lines 44, 78): `subgroup_two_pow_classification`.
  - `thm: lt52` (lines 71–81):
    `nonempty_mulEquiv_quaternionGroup_two_of_isPGroup_two_deltaCD_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped commutatorElement

/-! ### 1. General Finite-Group and Order-$16$ Coatom Helpers -/

section Helpers

private abbrev Allowed16 (M : Type*) [Group M] : Prop :=
  Nonempty (M ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
    Nonempty (M ≃* ModularMaximalCyclicGroup 2 1) ∨
    Nonempty (M ≃* QuaternionGroup 2 × Multiplicative (ZMod 2))

private lemma eq_of_ne_one_of_card_two {G : Type*} [Group G] [Finite G]
    (h2 : Nat.card G = 2) {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  by_contra hne
  let f : Fin 3 → G | 0 => 1 | 1 => x | 2 => y
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, f] at hij
      first
        | exact absurd hij.symm hx | exact absurd hij hx
        | exact absurd hij.symm hy | exact absurd hij hy
        | exact absurd hij hne | exact absurd hij.symm hne
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin, h2] at hle; omega

private lemma natCard_diff_add_card {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card {x : K // x.1 ∉ H} + Nat.card H = Nat.card K := by
  classical
  let eSum : {x : K // x.1 ∉ H} ⊕ H ≃ K :=
    { toFun := Sum.elim Subtype.val fun x ↦ ⟨x.1, hHK x.2⟩
      invFun := fun x ↦ if hx : x.1 ∈ H then Sum.inr ⟨x.1, hx⟩ else Sum.inl ⟨x, hx⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x => dsimp only [Sum.elim_inl]; simp [x.2]
        | inr z => dsimp only [Sum.elim_inr]; simp [z.2]
      right_inv := fun x ↦ by by_cases hx : x.1 ∈ H <;> simp [hx] }
  rw [← Nat.card_sum, Nat.card_congr eSum]

private lemma mem_center_of_sup_eq_top {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A ⊔ B = ⊤) {c : G} (hA : ∀ a ∈ A, a * c = c * a) (hB : ∀ b ∈ B, b * c = c * b) :
    c ∈ Subgroup.center G := by
  have htop : Subgroup.centralizer ({c} : Set G) = ⊤ := by
    rw [eq_top_iff, ← hAB]
    exact sup_le
      (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦
        (Set.mem_singleton_iff.mp hx).symm ▸ (hA a ha).symm)
      (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦
        (Set.mem_singleton_iff.mp hx).symm ▸ (hB b hb).symm)
  exact Subgroup.mem_center_iff.mpr fun g ↦
    (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top g) c rfl).symm

private lemma isMulCommutative_of_center_index_le_two {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : C ≤ Subgroup.center G) (h2 : Nat.card G ≤ 2 * Nat.card C) :
    IsMulCommutative G := by
  have hZ_ge : Nat.card C ≤ Nat.card ↥(Subgroup.center G) := Subgroup.card_le_of_le hC
  have hq_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  have hC_pos : 0 < Nat.card C := Nat.card_pos
  have hq_le2 : Nat.card (G ⧸ Subgroup.center G) ≤ 2 := by
    by_contra hgt
    have h3 : 3 * Nat.card C ≤
        Nat.card (G ⧸ Subgroup.center G) * Nat.card ↥(Subgroup.center G) :=
      Nat.mul_le_mul (by omega) hZ_ge
    omega
  have hq_pos : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
  have : IsCyclic (G ⧸ Subgroup.center G) := by
    rcases (show Nat.card (G ⧸ Subgroup.center G) = 1 ∨
        Nat.card (G ⧸ Subgroup.center G) = 2 by omega) with h1 | h2'
    · have : Subsingleton (G ⧸ Subgroup.center G) :=
        Finite.card_le_one_iff_subsingleton.mp h1.le
      infer_instance
    · exact isCyclic_of_prime_card h2'
  exact isMulCommutative_of_isCyclic_quotient_center_self G

private lemma isMulCommutative_sup_zpowers {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] [IsMulCommutative N] {g : G}
    (hcomm : ∀ n ∈ N, Commute n g) : IsMulCommutative ↥(N ⊔ Subgroup.zpowers g) := by
  refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
  rw [Subgroup.mem_sup_of_normal_left] at ha hb
  obtain ⟨u₁, hu₁, _, ⟨k₁, rfl⟩, rfl⟩ := ha
  obtain ⟨u₂, hu₂, _, ⟨k₂, rfl⟩, rfl⟩ := hb
  have h12 : u₁ * u₂ = u₂ * u₁ := congrArg Subtype.val (mul_comm' (⟨u₁, hu₁⟩ : N) ⟨u₂, hu₂⟩)
  have hc1 := ((hcomm u₁ hu₁).zpow_right k₂).eq
  have hc2 := ((hcomm u₂ hu₂).zpow_right k₁).symm.eq
  have hcg := (Commute.zpow_zpow_self g k₁ k₂).eq
  calc u₁ * g ^ k₁ * (u₂ * g ^ k₂) = u₁ * (g ^ k₁ * u₂) * g ^ k₂ := by group
    _ = (u₁ * u₂) * (g ^ k₁ * g ^ k₂) := by rw [hc2]; group
    _ = u₂ * (u₁ * g ^ k₂) * g ^ k₁ := by rw [h12, hcg]; group
    _ = u₂ * g ^ k₂ * (u₁ * g ^ k₁) := by rw [hc1]; group

private lemma natCard_center_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card ↥(Subgroup.center A) = Nat.card ↥(Subgroup.center B) := by
  let eqv : Subgroup.center A ≃ Subgroup.center B :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, Subgroup.mem_center_iff.mpr fun g ↦ by
        simpa using congrArg e (Subgroup.mem_center_iff.mp hx (e.symm g))⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun g ↦ by
        simpa using congrArg e.symm (Subgroup.mem_center_iff.mp hy (e g))⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  exact Nat.card_congr eqv

private lemma q8_prod_c2_a2_ne_one :
    ((QuaternionGroup.a 2 : QuaternionGroup 2), (1 : Multiplicative (ZMod 2))) ≠ 1 := by
  decide

private lemma q8_sq_eq_one_iff_mem_center (q : QuaternionGroup 2) :
    q ^ 2 = 1 ↔ q ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [QuaternionGroup.center_eq_zpowers_a (n := 2) le_rfl]
  constructor
  · intro hq
    by_cases h1 : q = 1
    · exact h1 ▸ Subgroup.one_mem _
    · have hord : orderOf q = 2 := orderOf_eq_prime hq h1
      rw [(QuaternionGroup.orderOf_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp hord]
      exact Subgroup.mem_zpowers _
  · intro hmem
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have ha2 : (QuaternionGroup.a (2 : ℕ) : QuaternionGroup 2) ^ 2 = 1 := by decide
    rw [← zpow_natCast, ← zpow_mul, mul_comm k (2 : ℕ), zpow_mul, zpow_natCast, ha2, one_zpow]

private lemma q8_prod_c2_sq_eq_one_iff_mem_center
    (p : QuaternionGroup 2 × Multiplicative (ZMod 2)) :
    p ^ 2 = 1 ↔ p ∈ Subgroup.center (QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
  have hc2 : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1 := fun y ↦
    Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl,
        zero_mul])
  constructor
  · intro hp
    have h1 := (q8_sq_eq_one_iff_mem_center p.1).mp (congrArg Prod.fst hp)
    exact Subgroup.mem_center_iff.mpr fun g ↦
      Prod.ext (Subgroup.mem_center_iff.mp h1 g.1) (mul_comm g.2 p.2)
  · intro hp
    have h1 : p.1 ∈ Subgroup.center (QuaternionGroup 2) :=
      Subgroup.mem_center_iff.mpr fun q ↦
        congrArg Prod.fst (Subgroup.mem_center_iff.mp hp (q, 1))
    exact Prod.ext ((q8_sq_eq_one_iff_mem_center p.1).mpr h1) (hc2 p.2)

private lemma natCard_center_q8_prod_c2 :
    Nat.card ↥(Subgroup.center (QuaternionGroup 2 × Multiplicative (ZMod 2))) = 4 := by
  let e : Subgroup.center (QuaternionGroup 2) × Multiplicative (ZMod 2) ≃
      Subgroup.center (QuaternionGroup 2 × Multiplicative (ZMod 2)) :=
    { toFun := fun ⟨⟨q, hq⟩, c⟩ ↦ ⟨(q, c), Subgroup.mem_center_iff.mpr fun g ↦
        Prod.ext (Subgroup.mem_center_iff.mp hq g.1) (mul_comm g.2 c)⟩
      invFun := fun ⟨⟨q, c⟩, hp⟩ ↦ ⟨⟨q, Subgroup.mem_center_iff.mpr fun g ↦
        congrArg Prod.fst (Subgroup.mem_center_iff.mp hp (g, 1))⟩, c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_prod, QuaternionGroup.natCard_center (n := 2) le_rfl,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma allowed16_sq_props {M : Type*} [Group M] (hM : Allowed16 M) :
    Nat.card {x : M // x ^ 2 = 1} = 4 ∧
      ∀ x y : M, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
  rcases hM with h1 | h2 | h3
  · obtain ⟨e⟩ := h1
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · have ha := natCard_sq_eq_one_eq (Multiplicative (ZMod 8) × Multiplicative (ZMod 2))
      have hb := natCard_order_prime_subgroups_prod_zmod (p := 2) (a := 3) (b := 1)
        Nat.prime_two (by decide) le_rfl
      have hb' : Nat.card {H : Subgroup (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) //
          Nat.card H = 2} = 3 := hb
      rw [natCard_pow_eq_one_congr e 2, ha, hb']
    · have : IsMulCommutative M := (isMulCommutative_congr e).mpr inferInstance
      have hxy : Commute x y := mul_comm' x y
      rw [hxy.mul_pow, hx, hy, one_mul]
  · obtain ⟨e⟩ := h2
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · rw [natCard_pow_eq_one_congr e 2]
      exact modular_natCard_pow_prime_eq_one Nat.prime_two (Or.inr (by decide))
    · have hiff := modular_pow_prime_eq_one_iff (p := 2) Nat.prime_two (m := 1) (Or.inr (by decide))
      have hx' : (2 : ZMod 8) * Multiplicative.toAdd (e x).left = 0 := by
        simpa using (hiff (e x)).mp (by rw [← map_pow, hx, map_one])
      have hy' : (2 : ZMod 8) * Multiplicative.toAdd (e y).left = 0 := by
        simpa using (hiff (e y)).mp (by rw [← map_pow, hy, map_one])
      apply e.injective
      rw [map_pow, map_mul, map_one, hiff]
      simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
        Nat.cast_ofNat]
      rw [mul_add, hx', zero_add, ← mul_assoc, mul_comm (2 : ZMod 8), mul_assoc, hy', mul_zero]
  · obtain ⟨e⟩ := h3
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · rw [natCard_pow_eq_one_congr e 2,
        Nat.card_congr (Equiv.subtypeEquivRight q8_prod_c2_sq_eq_one_iff_mem_center),
        natCard_center_q8_prod_c2]
    · apply e.injective
      rw [map_pow, map_mul, map_one, q8_prod_c2_sq_eq_one_iff_mem_center]
      exact mul_mem
        ((q8_prod_c2_sq_eq_one_iff_mem_center (e x)).mp (by rw [← map_pow, hx, map_one]))
        ((q8_prod_c2_sq_eq_one_iff_mem_center (e y)).mp (by rw [← map_pow, hy, map_one]))

private lemma exists_pow_four_ne_one_c8_prod_c2 :
    ∃ x : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), x ^ 4 ≠ 1 := by
  refine ⟨(Multiplicative.ofAdd (1 : ZMod 8), 1), fun h ↦ ?_⟩
  have h1 := congrArg (fun p : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ↦
    Multiplicative.toAdd p.1) h
  simp only [Prod.pow_fst, toAdd_pow, toAdd_ofAdd, Prod.fst_one, toAdd_one, nsmul_eq_mul,
    mul_one] at h1
  exact absurd h1 (by decide)

private lemma exists_pow_four_ne_one_mod21 :
    ∃ x : ModularMaximalCyclicGroup 2 1, x ^ 4 ≠ 1 := by
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 8)), fun h ↦ ?_⟩
  have h1 := congrArg (fun g : ModularMaximalCyclicGroup 2 1 ↦ Multiplicative.toAdd g.left) h
  rw [← map_pow, SemidirectProduct.left_inl, toAdd_pow, toAdd_ofAdd, SemidirectProduct.one_left,
    toAdd_one, nsmul_eq_mul, mul_one] at h1
  exact absurd h1 (by decide)

private lemma natCard_center_of_nonabelian_allowed16 {M : Type*} [Group M]
    (hM : Nonempty (M ≃* ModularMaximalCyclicGroup 2 1) ∨
      Nonempty (M ≃* QuaternionGroup 2 × Multiplicative (ZMod 2))) :
    Nat.card ↥(Subgroup.center M) = 4 := by
  rcases hM with h1 | h2
  · obtain ⟨e⟩ := h1
    rw [natCard_center_congr e, ModularMaximalCyclicGroup.natCard_center Nat.prime_two 1]; decide
  · obtain ⟨e⟩ := h2
    rw [natCard_center_congr e, natCard_center_q8_prod_c2]

private lemma not_isMulCommutative_q8_prod_c2 :
    ¬ IsMulCommutative (QuaternionGroup 2 × Multiplicative (ZMod 2)) := fun _ ↦ by
  let a1 : QuaternionGroup 2 × Multiplicative (ZMod 2) := (QuaternionGroup.a 1, 1)
  let x0 : QuaternionGroup 2 × Multiplicative (ZMod 2) := (QuaternionGroup.xa 0, 1)
  exact absurd (congrArg Prod.fst (mul_comm' a1 x0)) (by decide)

private lemma commutator_q8_prod_c2 :
    commutator (QuaternionGroup 2 × Multiplicative (ZMod 2)) =
      Subgroup.zpowers
        ((QuaternionGroup.a 2 : QuaternionGroup 2), (1 : Multiplicative (ZMod 2))) := by
  let z : QuaternionGroup 2 × Multiplicative (ZMod 2) := (QuaternionGroup.a 2, 1)
  have hz_mem : z ∈ commutator (QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
    let p : QuaternionGroup 2 × Multiplicative (ZMod 2) := (QuaternionGroup.a 1, 1)
    let q : QuaternionGroup 2 × Multiplicative (ZMod 2) := (QuaternionGroup.xa 0, 1)
    have heq : ⁅p, q⁆ = z := Prod.ext (by decide) (by simp [p, q, z, commutatorElement_def])
    rw [← heq, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top p) (Subgroup.mem_top q)
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hz_mem)
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro p _ q _
  have h1 : ⁅p.1, q.1⁆ ∈ Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) := by
    rw [← QuaternionGroup.commutator_eq_zpowers_a_two 2, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top p.1) (Subgroup.mem_top q.1)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Prod.ext (by simpa [z, commutatorElement_def] using hk)
    (by simp [commutatorElement_def])⟩

private lemma q8_prod_c2_six_order4 :
    ∃ u : Fin 6 → QuaternionGroup 2 × Multiplicative (ZMod 2),
      Function.Injective u ∧
      (∀ i, (u i) ^ 2 = (QuaternionGroup.a 2, 1)) ∧
      (∀ i, orderOf (u i) = 4) ∧
      Function.Injective (fun i ↦ Subgroup.zpowers (u i)) := by
  let u : Fin 6 → QuaternionGroup 2 × Multiplicative (ZMod 2)
    | 0 => (QuaternionGroup.a 1, 1)
    | 1 => (QuaternionGroup.a 1, Multiplicative.ofAdd 1)
    | 2 => (QuaternionGroup.xa 0, 1)
    | 3 => (QuaternionGroup.xa 0, Multiplicative.ofAdd 1)
    | 4 => (QuaternionGroup.xa 1, 1)
    | 5 => (QuaternionGroup.xa 1, Multiplicative.ofAdd 1)
  have hu_sq : ∀ i : Fin 6, (u i) ^ 2 = (QuaternionGroup.a 2, 1) := fun i ↦ by
    fin_cases i <;> decide
  have hu_ord : ∀ i : Fin 6, orderOf (u i) = 4 := fun i ↦ by
    have h4 : (u i) ^ (2 ^ 2) = 1 := by
      rw [show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul, hu_sq i]; decide
    have h2 : (u i) ^ 2 ≠ 1 := by rw [hu_sq i]; exact q8_prod_c2_a2_ne_one
    obtain ⟨a, ha_le, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
    have ha2 : a = 2 := by
      by_contra hne
      exact h2 (orderOf_dvd_iff_pow_eq_one.mp
        (ha ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : a ≤ 1)))
    rw [ha, ha2]; decide
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  refine ⟨u, hu_inj, hu_sq, hu_ord, fun i j hij ↦ ?_⟩
  dsimp only at hij
  by_contra hne
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hij ▸ Subgroup.mem_zpowers (u i))
  have hk_mod : u j ^ ((k % 4).toNat) = u i := by
    have h4 : (u j) ^ (4 : ℤ) = 1 := by rw [zpow_ofNat, ← hu_ord j, pow_orderOf_eq_one]
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    calc u j ^ (k % 4).toNat = u j ^ (k % 4) := by rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      _ = (u j ^ (4 : ℤ)) ^ (k / 4) * u j ^ (k % 4) := by rw [h4, one_zpow, one_mul]
      _ = u j ^ (4 * (k / 4) + k % 4) := by rw [← zpow_mul, ← zpow_add]
      _ = u j ^ k := congrArg (u j ^ ·) (by omega)
      _ = u i := hk
  have hlt4 : (k % 4).toNat < 4 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4); omega
  have hex : ∃ m : Fin 4, u j ^ m.val = u i := ⟨⟨(k % 4).toNat, hlt4⟩, hk_mod⟩
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hne
      | (rcases hex with ⟨m, hm⟩; fin_cases m <;> exact absurd hm (by decide))

private lemma not_isChermakDelgado_coatom_of_center_card_four {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 32) (hZ4 : Nat.card ↥(Subgroup.center K) = 4)
    (htop : (⊤ : Subgroup K).IsChermakDelgado) {M : Subgroup K} (hM : IsCoatom M)
    (hM_card : Nat.card M = 16) (hZM4 : Nat.card ↥(Subgroup.center M) = 4) :
    ¬ M.IsChermakDelgado := by
  intro hMCD
  have hmeas : M.chermakDelgadoMeasure = (⊤ : Subgroup K).chermakDelgadoMeasure :=
    (Subgroup.isChermakDelgado_iff.mp hMCD).trans (Subgroup.isChermakDelgado_iff.mp htop).symm
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_top,
    hcard, hZ4, hM_card] at hmeas
  let C : Subgroup K := Subgroup.centralizer (M : Set K)
  have hC_card : Nat.card C = 8 := by change 16 * Nat.card C = 32 * 4 at hmeas; omega
  have hCM_eq : C ⊓ M = (Subgroup.center M).map M.subtype := by
    ext x
    refine ⟨fun ⟨hxC, hxM⟩ ↦ ⟨⟨x, hxM⟩, Subgroup.mem_center_iff.mpr fun m ↦ Subtype.ext
        (Subgroup.mem_centralizer_iff.mp hxC m.1 m.2), rfl⟩, ?_⟩
    rintro ⟨⟨m, hm⟩, hmZ, rfl⟩
    exact ⟨Subgroup.mem_centralizer_iff.mpr fun y hy ↦
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hmZ ⟨y, hy⟩), hm⟩
  have hCM_card : Nat.card ↥(C ⊓ M) = 4 := by rw [hCM_eq, Subgroup.card_subtype, hZM4]
  have hnotle : ¬ C ≤ M := fun hle ↦ by
    rw [inf_eq_left.mpr hle, hC_card] at hCM_card; omega
  have hsup_top : M ⊔ C = ⊤ :=
    (hM.le_iff.mp le_sup_left).resolve_right fun heq ↦ hnotle (le_sup_right.trans_eq heq)
  have hCM_le_ZC : (C ⊓ M).subgroupOf C ≤ Subgroup.center C := fun ⟨x, _⟩ hx ↦
    Subgroup.mem_center_iff.mpr fun ⟨y, hyC⟩ ↦
      Subtype.ext (Subgroup.mem_centralizer_iff.mp hyC x (Subgroup.mem_subgroupOf.mp hx).2).symm
  have hC_comm : IsMulCommutative C := isMulCommutative_of_center_index_le_two hCM_le_ZC (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, hCM_card, hC_card])
  have hC_le_ZK : C ≤ Subgroup.center K := fun c hc ↦
    mem_center_of_sup_eq_top hsup_top
      (fun m hm ↦ Subgroup.mem_centralizer_iff.mp hc m hm)
      (fun y hy ↦ congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : C) ⟨c, hc⟩))
  have hle4 := Subgroup.card_le_of_le hC_le_ZK
  rw [hC_card, hZ4] at hle4; omega

private lemma natCard_sup_zpowers_index_two {K : Type*} [Group K]
    {N : Subgroup K} [N.Normal] (hN : Nat.card N = 8) {g : K} (hg : g ∉ N) (hg2 : g ^ 2 ∈ N) :
    Nat.card (N ⊔ Subgroup.zpowers g : Subgroup K) = 16 := by
  let M := N ⊔ Subgroup.zpowers g
  let q : M →* K ⧸ N := (QuotientGroup.mk' N).comp M.subtype
  have hker : q.ker = N.subgroupOf M := by ext ⟨x, hx⟩; simp [q, Subgroup.mem_subgroupOf]
  have hq_g : (QuotientGroup.mk g : K ⧸ N) ≠ 1 := fun h ↦
    hg ((QuotientGroup.eq_one_iff g).mp h)
  have hq_g2 : (QuotientGroup.mk g : K ⧸ N) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hg2
  have hq_range : q.range = Subgroup.zpowers (QuotientGroup.mk g : K ⧸ N) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr
      ⟨⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩, rfl⟩)
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx' : x ∈ N ⊔ Subgroup.zpowers g := hx
    rw [Subgroup.mem_sup_of_normal_left] at hx'
    obtain ⟨n, hn, _, ⟨z, rfl⟩, rfl⟩ := hx'
    change QuotientGroup.mk (n * g ^ z) ∈ _
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, one_mul, QuotientGroup.mk_zpow]
    exact Subgroup.zpow_mem_zpowers _ z
  have hmul := q.ker.card_mul_index
  rw [Subgroup.index_ker, hq_range, Nat.card_zpowers, orderOf_eq_prime hq_g2 hq_g, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, hN] at hmul
  exact hmul.symm

end Helpers

/-! ### 2. Classification at Order $32$ (`lem: 32`) -/

section OrderThirtyTwo

private lemma order_32_phi8_z8_absurd {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 32) (hnc : ¬ IsMulCommutative K)
    (hcoatom : ∀ M : Subgroup K, IsCoatom M → Allowed16 M)
    {E : Subgroup K} (hE_mem : ∀ x, x ∈ E ↔ x ^ 2 = 1)
    (hΦ8 : Nat.card ↥(frattini K) = 8) (hE_le_Φ : E ≤ frattini K) (hE_card : Nat.card E = 4)
    (hsq_mem_Φ : ∀ g : K, g ^ 2 ∈ frattini K)
    [IsMulCommutative ↥(frattini K)]
    (hZ_ge8 : 8 ≤ Nat.card ↥(Subgroup.center K)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK5 : Nat.card K = 2 ^ 5 := by omega
  have hK_p : IsPGroup 2 K := IsPGroup.of_card hK5
  set Φ := frattini K
  have hE_norm : E.Normal := ⟨fun x hx g ↦ (hE_mem _).mpr (by
    rw [conj_pow, (hE_mem x).mp hx, mul_one, mul_inv_cancel])⟩
  have hE_sub_norm : (E.subgroupOf Φ).Normal := Subgroup.normal_subgroupOf
  have hΦ_quot_E : Nat.card (Φ ⧸ E.subgroupOf Φ) = 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (E.subgroupOf Φ)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE_le_Φ).toEquiv, hE_card, hΦ8] at hmul
    omega
  have hΦ_sq_mem_E : ∀ z ∈ Φ, z ^ 2 ∈ E := fun z hz ↦ by
    have h2 : (QuotientGroup.mk (⟨z, hz⟩ : Φ) : Φ ⧸ E.subgroupOf Φ) ^ 2 = 1 :=
      hΦ_quot_E ▸ pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h2
    exact Subgroup.mem_subgroupOf.mp h2
  obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hK5 ▸ (Subgroup.center K).card_subgroup_dvd_card)
  have hq_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center K)
  have hc3 : c = 3 := by
    by_contra hne
    rcases (show c ≤ 2 ∨ c = 4 ∨ c = 5 by omega) with hle2 | rfl | rfl
    · interval_cases c <;> omega
    · have hq2 : Nat.card (K ⧸ Subgroup.center K) = 2 := by rw [hcard, hc_eq] at hq_mul; omega
      have : IsCyclic (K ⧸ Subgroup.center K) := isCyclic_of_prime_card hq2
      exact hnc (isMulCommutative_of_isCyclic_quotient_center_self K)
    · have hZtop : Subgroup.center K = ⊤ :=
        (Subgroup.center K).card_eq_iff_eq_top.mp (by rw [hc_eq, hcard]; decide)
      exact hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hZtop ▸ Subgroup.mem_top y) x⟩⟩
  have hZ8 : Nat.card ↥(Subgroup.center K) = 8 := by rw [hc_eq, hc3]; decide
  have hQ4 : Nat.card (K ⧸ Subgroup.center K) = 4 := by rw [hcard, hZ8] at hq_mul; omega
  obtain ⟨hsqZ, _, hcommSq, hmulSq⟩ := quotient_center_card_four_props hnc hQ4
  have hΦ_eq_Z : Φ = Subgroup.center K := Subgroup.eq_of_le_of_card_ge
    (hK_p.frattini_le_iff.mpr
      ⟨IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card _ = 2 ^ 2 by omega),
        fun q ↦ QuotientGroup.induction_on q fun g ↦ by
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsqZ g⟩)
    (by omega)
  have hsq_not_E : ∀ g : K, g ∉ Subgroup.center K → g ^ 2 ∉ E := fun g hg hg2E ↦ by
    let M : Subgroup K := Φ ⊔ Subgroup.zpowers g
    have hM16 : Nat.card M = 16 :=
      natCard_sup_zpowers_index_two hΦ8 (hΦ_eq_Z ▸ hg) (hsq_mem_Φ g)
    have hM_idx : M.index = 2 := by
      have hmul := M.card_mul_index; rw [hM16, hcard] at hmul; omega
    have hM_coat : IsCoatom M := Subgroup.isCoatom_of_index_prime (hM_idx ▸ Nat.prime_two)
    have hM_comm : IsMulCommutative M := isMulCommutative_sup_zpowers fun n hn ↦
      (Subgroup.mem_center_iff.mp (hΦ_eq_Z ▸ hn) g).symm
    have hM_c8 : Nonempty (M ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) := by
      rcases hcoatom M hM_coat with hC | hMod | hQ
      · exact hC
      · obtain ⟨e⟩ := hMod
        exact absurd ((isMulCommutative_congr e).mp hM_comm)
          (ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two 1)
      · obtain ⟨e⟩ := hQ
        exact absurd ((isMulCommutative_congr e).mp hM_comm) not_isMulCommutative_q8_prod_c2
    obtain ⟨eM⟩ := hM_c8
    obtain ⟨u, hu⟩ := exists_pow_four_ne_one_c8_prod_c2
    have hpow4_M : ∀ m ∈ M, m ^ 4 = 1 := fun m hm ↦ by
      rw [Subgroup.mem_sup_of_normal_left] at hm
      obtain ⟨z, hz, _, ⟨k, rfl⟩, rfl⟩ := hm
      have hcz : Commute z (g ^ k) := (Subgroup.mem_center_iff.mp (hΦ_eq_Z ▸ hz) (g ^ k)).symm
      have hgk2 : (g ^ k) ^ 2 = (g ^ 2) ^ k := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k (2 : ℕ), zpow_mul, zpow_natCast]
      have hm2 : (z * g ^ k) ^ 2 ∈ E := by
        rw [hcz.mul_pow, hgk2]
        exact mul_mem (hΦ_sq_mem_E z hz) (zpow_mem hg2E k)
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact (hE_mem _).mp hm2
    exact hu (by
      have h4 : (eM.symm u) ^ 4 = 1 := Subtype.ext (hpow4_M _ (eM.symm u).2)
      simpa using congrArg eM h4)
  obtain ⟨x, y, hxZ, hyZ, hxyZ⟩ := exists_pair_noncentral_mul hnc hQ4
  have hq_ne1 : ∀ z : Φ, z.1 ∉ E → (QuotientGroup.mk z : Φ ⧸ E.subgroupOf Φ) ≠ 1 :=
    fun z hz h1 ↦ hz (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff z).mp h1))
  have hxy_prod_E : x ^ 2 * y ^ 2 ∈ E := by
    let qx : Φ ⧸ E.subgroupOf Φ := QuotientGroup.mk ⟨x ^ 2, hsq_mem_Φ x⟩
    let qy : Φ ⧸ E.subgroupOf Φ := QuotientGroup.mk ⟨y ^ 2, hsq_mem_Φ y⟩
    have hqxy : qx = qy := eq_of_ne_one_of_card_two hΦ_quot_E
      (hq_ne1 _ (hsq_not_E x hxZ)) (hq_ne1 _ (hsq_not_E y hyZ))
    have hmul1 : qx * qy = 1 := by rw [← hqxy, ← sq]; exact hΦ_quot_E ▸ pow_card_eq_one'
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hmul1
    exact Subgroup.mem_subgroupOf.mp hmul1
  exact hsq_not_E (x * y) hxyZ
    (hmulSq x y ▸ mul_mem hxy_prod_E ((hE_mem _).mpr (hcommSq y x)))

private lemma order_32_phi8_z2_absurd {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 32)
    (hcond3 : (⊤ : Subgroup K).IsChermakDelgado ∧
      Nat.card {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} ≤ 1)
    (hcoatom_nonab : ∀ M : Subgroup K, IsCoatom M →
      Nonempty (M ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (M ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)))
    {E : Subgroup K} (hE_mem : ∀ x, x ∈ E ↔ x ^ 2 = 1) (hE_card : Nat.card E = 4)
    (hE_norm : E.Normal) (hE_le_Φ : E ≤ frattini K)
    (hΦ8 : Nat.card ↥(frattini K) = 8) (hZ2 : Nat.card ↥(Subgroup.center K) = 2) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK5 : Nat.card K = 2 ^ 5 := by omega
  have hK_p : IsPGroup 2 K := IsPGroup.of_card hK5
  have : Group.IsNilpotent K := hK_p.isNilpotent
  have hfinSub : Finite (Subgroup K) :=
    Finite.of_injective (fun H : Subgroup K ↦ (H : Set K)) SetLike.coe_injective
  have hsub_cond3 : Subsingleton {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} :=
    Finite.card_le_one_iff_subsingleton.mp hcond3.2
  set Φ := frattini K
  have hZ_le_E : Subgroup.center K ≤ E := fun z hz ↦ (hE_mem z).mpr (by
    have h := pow_card_eq_one' (x := (⟨z, hz⟩ : Subgroup.center K))
    rw [hZ2] at h; exact congrArg Subtype.val h)
  have hex_e1 : ∃ e₁ ∈ E, e₁ ∉ Subgroup.center K := by
    by_contra hall; push Not at hall
    have hle := Subgroup.card_le_of_le (show E ≤ Subgroup.center K from hall)
    rw [hE_card, hZ2] at hle; omega
  obtain ⟨e₁, he1E, he1Z⟩ := hex_e1
  let C1 : Subgroup K := Subgroup.centralizer ({e₁} : Set K)
  have hC1_ne_top : C1 ≠ ⊤ := fun htop ↦ he1Z (Subgroup.mem_center_iff.mpr fun g ↦
    (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top g) e₁ rfl).symm)
  have hC1_idx : C1.index = 2 := by
    let S := {x : E // x.1 ∉ Subgroup.center K}
    have hS_card : Nat.card S = 2 := by
      have hdiff := natCard_diff_add_card hZ_le_E
      change Nat.card S + Nat.card ↥(Subgroup.center K) = Nat.card E at hdiff
      rw [hZ2, hE_card] at hdiff; omega
    let f : K → S := fun g ↦ ⟨⟨g * e₁ * g⁻¹, hE_norm.conj_mem e₁ he1E g⟩, fun hmem ↦
      he1Z (by
        have h := Subgroup.mem_center_iff.mp hmem g
        have heq : g * e₁ * g⁻¹ = e₁ := by
          calc g * e₁ * g⁻¹ = g⁻¹ * (g * (g * e₁ * g⁻¹)) := by group
            _ = g⁻¹ * ((g * e₁ * g⁻¹) * g) := by rw [h]
            _ = e₁ := by group
        exact heq ▸ hmem)⟩
    have hf_eq : ∀ g₁ g₂ : K, f g₁ = f g₂ ↔ QuotientGroup.leftRel C1 g₁ g₂ := fun g₁ g₂ ↦ by
      rw [QuotientGroup.leftRel_apply]
      constructor
      · intro heq
        have hval : g₁ * e₁ * g₁⁻¹ = g₂ * e₁ * g₂⁻¹ := congrArg (fun s : S ↦ s.1.1) heq
        refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
        rw [Set.mem_singleton_iff.mp hx]
        calc e₁ * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * e₁ * g₁⁻¹) * g₂ := by group
          _ = g₁⁻¹ * (g₂ * e₁ * g₂⁻¹) * g₂ := by rw [hval]
          _ = g₁⁻¹ * g₂ * e₁ := by group
      · intro hmem
        have hc := Subgroup.mem_centralizer_iff.mp hmem e₁ rfl
        refine Subtype.ext (Subtype.ext ?_)
        calc g₁ * e₁ * g₁⁻¹ = g₁ * (e₁ * (g₁⁻¹ * g₂)) * g₂⁻¹ := by group
          _ = g₁ * ((g₁⁻¹ * g₂) * e₁) * g₂⁻¹ := by rw [hc]
          _ = g₂ * e₁ * g₂⁻¹ := by group
    let qf : K ⧸ C1 → S := fun q ↦ Quotient.liftOn' q f fun _ _ h ↦ (hf_eq _ _).mpr h
    have hqf_inj : Function.Injective qf := fun a b hab ↦
      Quotient.inductionOn₂' a b (fun g₁ g₂ h ↦ Quotient.sound' ((hf_eq g₁ g₂).mp h)) hab
    have hle2 : C1.index ≤ 2 := by
      rw [Subgroup.index_eq_card]
      exact (Nat.card_le_card_of_injective qf hqf_inj).trans hS_card.le
    have hgt1 : 1 < C1.index := by
      by_contra hle1
      exact hC1_ne_top (Subgroup.index_eq_one.mp (by have := C1.index_pos; omega))
    omega
  have hC1_coat : IsCoatom C1 := Subgroup.isCoatom_of_index_prime (hC1_idx ▸ Nat.prime_two)
  have hC1_card : Nat.card C1 = 16 := by
    have hmul := C1.card_mul_index; rw [hC1_idx, hcard] at hmul; omega
  have hC1_norm : C1.Normal := (hK_p.normal_and_index_eq_prime_of_isCoatom hC1_coat).1
  have hE_le_C1 : E ≤ C1 := hE_le_Φ.trans (frattini_le_coatom hC1_coat)
  have hE_le_ZC1 : E.subgroupOf C1 ≤ Subgroup.center C1 := by
    have hZE_eq : Subgroup.center K ⊔ Subgroup.zpowers e₁ = E := by
      have hle : Subgroup.center K ⊔ Subgroup.zpowers e₁ ≤ E :=
        sup_le hZ_le_E (Subgroup.zpowers_le.mpr he1E)
      have hgt2 : 2 < Nat.card ↥(Subgroup.center K ⊔ Subgroup.zpowers e₁) :=
        hZ2 ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne le_sup_left fun heq ↦
          he1Z (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers e₁)))
      obtain ⟨k, hk⟩ := hE_card ▸ Subgroup.card_dvd_of_le hle
      have hk1 : k = 1 := by
        by_contra hne
        have h0 : 0 < k := by
          by_contra hz; have : k = 0 := by omega
          rw [this, mul_zero] at hk; omega
        have h6 : 3 * 2 ≤ Nat.card ↥(Subgroup.center K ⊔ Subgroup.zpowers e₁) * k :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [hk1, mul_one] at hk
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [hE_card]; omega)
    rintro ⟨x, _⟩ hxE
    have hx_sup : x ∈ Subgroup.center K ⊔ Subgroup.zpowers e₁ :=
      hZE_eq.symm ▸ Subgroup.mem_subgroupOf.mp hxE
    have : (Subgroup.center K).Normal := inferInstance
    rw [Subgroup.mem_sup_of_normal_left] at hx_sup
    obtain ⟨z, hzZ, _, ⟨k, rfl⟩, rfl⟩ := hx_sup
    refine Subgroup.mem_center_iff.mpr fun ⟨y, hyC1⟩ ↦ Subtype.ext ?_
    have hcyz : y * z = z * y := Subgroup.mem_center_iff.mp hzZ y
    have hcyek : y * e₁ ^ k = e₁ ^ k * y :=
      (Commute.zpow_right (Subgroup.mem_centralizer_iff.mp hyC1 e₁ rfl).symm k).eq
    calc y * (z * e₁ ^ k) = (y * z) * e₁ ^ k := by group
      _ = z * (y * e₁ ^ k) := by rw [hcyz]; group
      _ = z * e₁ ^ k * y := by rw [hcyek]; group
  have hC1_q8 : Nonempty (C1 ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
    rcases hcoatom_nonab C1 hC1_coat with hMod | hQ
    · exfalso; obtain ⟨e⟩ := hMod
      have hZC1_eq : E.subgroupOf C1 = Subgroup.center C1 :=
        Subgroup.eq_of_le_of_card_ge hE_le_ZC1 (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE_le_C1).toEquiv, hE_card,
            natCard_center_of_nonabelian_allowed16 (Or.inl ⟨e⟩)])
      let z₀ : ModularMaximalCyclicGroup 2 1 :=
        SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 8))
      have hz₀_cent : z₀ ∈ Subgroup.center (ModularMaximalCyclicGroup 2 1) := by
        rw [ModularMaximalCyclicGroup.center_eq_zpowers Nat.prime_two 1]
        exact Subgroup.mem_zpowers z₀
      have hpre_cent : e.symm z₀ ∈ Subgroup.center C1 :=
        Subgroup.mem_center_iff.mpr fun g ↦ by
          simpa using congrArg e.symm (Subgroup.mem_center_iff.mp hz₀_cent (e g))
      have hz₀_sq : z₀ ^ 2 = 1 := by
        have hpre_sq : (e.symm z₀) ^ 2 = 1 :=
          Subtype.ext ((hE_mem _).mp (Subgroup.mem_subgroupOf.mp (hZC1_eq ▸ hpre_cent)))
        simpa using congrArg e hpre_sq
      have hleft := congrArg (fun g : ModularMaximalCyclicGroup 2 1 ↦
        Multiplicative.toAdd g.left) hz₀_sq
      dsimp only [z₀] at hleft
      rw [← map_pow, SemidirectProduct.left_inl, toAdd_pow, toAdd_ofAdd,
        SemidirectProduct.one_left, toAdd_one, nsmul_eq_mul] at hleft
      exact absurd hleft (by decide)
    · exact hQ
  obtain ⟨eQ⟩ := hC1_q8
  let D : Subgroup K := (commutator C1).map C1.subtype
  have hD_map : (commutator C1).map eQ.toMonoidHom =
      commutator (QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective eQ.toMonoidHom eQ.surjective]
  have hD_card : Nat.card D = 2 := by
    rw [Subgroup.card_subtype,
      Nat.card_congr ((commutator C1).equivMapOfInjective eQ.toMonoidHom eQ.injective).toEquiv,
      hD_map, commutator_q8_prod_c2, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) q8_prod_c2_a2_ne_one
  have hD_norm : D.Normal := ⟨fun d hd g ↦ by
    obtain ⟨c, hc, rfl⟩ := hd
    let α : MulAut C1 := MulAut.conjNormal g
    have hmap : (commutator C1).map α.toMonoidHom = commutator C1 := by
      rw [_root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective α.toMonoidHom α.surjective]
    exact ⟨α c, hmap ▸ Subgroup.mem_map_of_mem α.toMonoidHom hc, rfl⟩⟩
  have hD_eq_Z : D = Subgroup.center K := Subgroup.eq_of_le_of_card_ge (fun d hd ↦ by
    by_cases hd1 : d = 1
    · exact hd1 ▸ Subgroup.one_mem _
    · refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
      have hconj : g * d * g⁻¹ ∈ D := hD_norm.conj_mem d hd g
      have hconj_ne1 : (⟨g * d * g⁻¹, hconj⟩ : D) ≠ 1 := fun h ↦ hd1 (by
        have hv : g * d * g⁻¹ = 1 := congrArg Subtype.val h
        calc d = g⁻¹ * (g * d * g⁻¹) * g := by group
          _ = 1 := by rw [hv]; group)
      have hd_ne1 : (⟨d, hd⟩ : D) ≠ 1 := fun h ↦ hd1 (congrArg Subtype.val h)
      have hconj_eq : g * d * g⁻¹ = d :=
        congrArg Subtype.val (eq_of_ne_one_of_card_two hD_card hconj_ne1 hd_ne1)
      calc g * d = (g * d * g⁻¹) * g := by group
        _ = d * g := by rw [hconj_eq]) (by omega)
  obtain ⟨u, hu_inj, hu_sq, hu_ord, hu_sub_inj⟩ := q8_prod_c2_six_order4
  let w : Fin 6 → K := fun i ↦ (eQ.symm (u i)).1
  let J : Fin 6 → Subgroup K := fun i ↦ Subgroup.zpowers (w i)
  have hw_inj : Function.Injective w := fun i j hij ↦
    hu_inj (eQ.symm.injective (Subtype.ext hij))
  have hJ_map : ∀ i : Fin 6,
      J i = ((Subgroup.zpowers (u i)).map eQ.symm.toMonoidHom).map C1.subtype := fun i ↦ by
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers]; rfl
  have hJ_inj : Function.Injective J := fun i j hij ↦ by
    rw [hJ_map i, hJ_map j] at hij
    exact hu_sub_inj (Subgroup.map_injective eQ.symm.injective
      (Subgroup.map_injective C1.subtype_injective hij))
  have hJ_card : ∀ i : Fin 6, Nat.card (J i) = 4 := fun i ↦ by
    rw [hJ_map i, Subgroup.card_subtype,
      Nat.card_congr ((Subgroup.zpowers (u i)).equivMapOfInjective eQ.symm.toMonoidHom
        eQ.symm.injective).symm.toEquiv, Nat.card_zpowers, hu_ord i]
  have hZ_le_J : ∀ i : Fin 6, Subgroup.center K ≤ J i := fun i ↦ by
    rw [← hD_eq_Z, hJ_map i]
    refine Subgroup.map_mono ?_
    have h1 :
        commutator (QuaternionGroup 2 × Multiplicative (ZMod 2)) ≤ Subgroup.zpowers (u i) := by
      rw [commutator_q8_prod_c2, Subgroup.zpowers_le, ← hu_sq i]
      exact pow_mem (Subgroup.mem_zpowers _) 2
    have h2 := Subgroup.map_mono (f := eQ.symm.toMonoidHom) h1
    rw [← hD_map, Subgroup.map_map,
      show eQ.symm.toMonoidHom.comp eQ.toMonoidHom = MonoidHom.id C1 by ext; simp,
      Subgroup.map_id] at h2
    exact h2
  have hw_not_E : ∀ i : Fin 6, w i ∉ E := fun i hmem ↦ by
    have hsq1 : (eQ.symm (u i)) ^ 2 = 1 := Subtype.ext ((hE_mem _).mp hmem)
    have hu1 : (u i) ^ 2 = 1 := by simpa using congrArg eQ hsq1
    rw [hu_sq i] at hu1
    exact q8_prod_c2_a2_ne_one hu1
  have hJ_notCD : ∀ i : Fin 6, ¬ J i ≤ Φ → ¬ (J i).IsChermakDelgado := fun i hnotΦ hJCD ↦ by
    have hmeas : (J i).chermakDelgadoMeasure = (⊤ : Subgroup K).chermakDelgadoMeasure :=
      (Subgroup.isChermakDelgado_iff.mp hJCD).trans
        (Subgroup.isChermakDelgado_iff.mp hcond3.1).symm
    rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_top, hcard, hZ2,
      hJ_card i] at hmeas
    let CJ : Subgroup K := Subgroup.centralizer (J i : Set K)
    have hCJ16 : Nat.card CJ = 16 := by change 4 * Nat.card CJ = 32 * 2 at hmeas; omega
    have hCJ_coat : IsCoatom CJ := Subgroup.isCoatom_of_index_prime (by
      have hmul := CJ.card_mul_index; rw [hCJ16, hcard] at hmul
      rw [show CJ.index = 2 by omega]; exact Nat.prime_two)
    have hJ_le_CJ : J i ≤ CJ := fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact (Commute.zpow_zpow_self (w i) a b).eq
    by_cases hCJ_eq : CJ = C1
    · have hwi_cent : eQ.symm (u i) ∈ Subgroup.center C1 :=
        Subgroup.mem_center_iff.mpr fun m ↦ Subtype.ext (by
          have hmCJ : m.1 ∈ CJ := by rw [hCJ_eq]; exact m.2
          exact (Subgroup.mem_centralizer_iff.mp hmCJ (w i) (Subgroup.mem_zpowers _)).symm)
      have hui_cent : u i ∈ Subgroup.center (QuaternionGroup 2 × Multiplicative (ZMod 2)) :=
        Subgroup.mem_center_iff.mpr fun g ↦ by
          simpa using congrArg eQ (Subgroup.mem_center_iff.mp hwi_cent (eQ.symm g))
      exact hw_not_E i ((hE_mem _).mpr (by
        have h1 : (u i) ^ 2 = 1 := (q8_prod_c2_sq_eq_one_iff_mem_center (u i)).mpr hui_cent
        exact congrArg Subtype.val (by simpa using congrArg eQ.symm h1 : (eQ.symm (u i)) ^ 2 = 1)))
    · have hΦ_le_inf : Φ ≤ C1 ⊓ CJ :=
        le_inf (frattini_le_coatom hC1_coat) (frattini_le_coatom hCJ_coat)
      have hinf_lt : C1 ⊓ CJ < C1 := lt_of_le_of_ne inf_le_left fun heq ↦
        hCJ_eq (Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_right) (by omega)).symm
      have hinf_card : Nat.card ↥(C1 ⊓ CJ) = 8 := by
        have hlt16 : Nat.card ↥(C1 ⊓ CJ) < 16 := hC1_card ▸ Subgroup.card_lt_of_lt hinf_lt
        have hge8 : 8 ≤ Nat.card ↥(C1 ⊓ CJ) := hΦ8 ▸ Subgroup.card_le_of_le hΦ_le_inf
        have hdvd : Nat.card ↥(C1 ⊓ CJ) ∣ 16 :=
          hC1_card ▸ Subgroup.card_dvd_of_le (inf_le_left : C1 ⊓ CJ ≤ C1)
        obtain ⟨k, hk⟩ := hdvd
        have hk2 : 2 ≤ k := by
          by_contra hlt
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
          · rw [mul_zero] at hk; omega
          · rw [mul_one] at hk; omega
        have hle8 : Nat.card ↥(C1 ⊓ CJ) ≤ 8 := by
          by_contra hgt
          have h18 : 9 * 2 ≤ Nat.card ↥(C1 ⊓ CJ) * k := Nat.mul_le_mul (by omega) hk2
          rw [← hk] at h18; omega
        omega
      have hinf_eq_Φ : C1 ⊓ CJ = Φ :=
        (Subgroup.eq_of_le_of_card_ge hΦ_le_inf (by omega)).symm
      exact hnotΦ (hinf_eq_Φ ▸ le_inf (hJ_map i ▸ Subgroup.map_subtype_le _) hJ_le_CJ)
  have hex_two : ∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ ¬ J i₁ ≤ Φ ∧ ¬ J i₂ ≤ Φ := by
    by_contra hlt2; push Not at hlt2
    have hex_good : ∃ i₀ : Fin 6, ∀ i : Fin 6, i ≠ i₀ → J i ≤ Φ := by
      by_cases h : ∃ i₀ : Fin 6, ¬ J i₀ ≤ Φ
      · obtain ⟨i₀, hi₀⟩ := h
        exact ⟨i₀, fun i hne ↦ hlt2 i₀ i hne.symm hi₀⟩
      · push Not at h; exact ⟨0, fun i _ ↦ h i⟩
    obtain ⟨i₀, hi₀⟩ := hex_good
    have hΦdiff : Nat.card {x : Φ // x.1 ∉ E} = 4 := by
      have := natCard_diff_add_card hE_le_Φ; rw [hE_card, hΦ8] at this; omega
    let g : {i : Fin 6 // i ≠ i₀} → {x : Φ // x.1 ∉ E} := fun ⟨i, hi⟩ ↦
      ⟨⟨w i, hi₀ i hi (Subgroup.mem_zpowers (w i))⟩, hw_not_E i⟩
    have hg_inj : Function.Injective g := fun a b h ↦
      Subtype.ext (hw_inj (congrArg (fun x : {x : Φ // x.1 ∉ E} ↦ x.1.1) h))
    have hle := Nat.card_le_card_of_injective g hg_inj
    have h5 : Nat.card {i : Fin 6 // i ≠ i₀} = 5 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    omega
  obtain ⟨i₁, i₂, hne, h1, h2⟩ := hex_two
  exact hne (hJ_inj (congrArg Subtype.val
    (hsub_cond3.elim ⟨J i₁, hZ_le_J i₁, hJ_notCD i₁ h1⟩
      ⟨J i₂, hZ_le_J i₂, hJ_notCD i₂ h2⟩)))

private lemma order_32_no_cyclic_maximal_absurd {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 32) (hnc : ¬ IsMulCommutative K)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4)
    (hcond3 : (⊤ : Subgroup K).IsChermakDelgado ∧
      Nat.card {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} ≤ 1)
    (hmax : ∀ M : Subgroup K, IsCoatom M →
      Nonempty (M ≃* Multiplicative (ZMod 16)) ∨ Allowed16 M)
    (hno_cyc : ¬ ∃ A : Subgroup K, IsCyclic A ∧ A.index = 2) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK5 : Nat.card K = 2 ^ 5 := by omega
  have hK_p : IsPGroup 2 K := IsPGroup.of_card hK5
  have : Group.IsNilpotent K := hK_p.isNilpotent
  have hK_ncyc : ¬ IsCyclic K := fun hc ↦ hnc IsCyclic.isMulCommutative
  have hfinSub : Finite (Subgroup K) :=
    Finite.of_injective (fun H : Subgroup K ↦ (H : Set K)) SetLike.coe_injective
  have hsub_cond3 : Subsingleton {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} :=
    Finite.card_le_one_iff_subsingleton.mp hcond3.2
  have hcoatom_props : ∀ M : Subgroup K, IsCoatom M →
      M.Normal ∧ M.index = 2 ∧ Nat.card M = 16 ∧ Allowed16 M := fun M hM ↦ by
    obtain ⟨hMn, hMidx⟩ := hK_p.normal_and_index_eq_prime_of_isCoatom hM
    have hMc : Nat.card M = 16 := by
      have hmul := M.card_mul_index; rw [hMidx, hcard] at hmul; omega
    have hMa : Allowed16 M := (hmax M hM).resolve_left fun hC ↦ by
      obtain ⟨e⟩ := hC; exact hno_cyc ⟨M, (MulEquiv.isCyclic e).mpr inferInstance, hMidx⟩
    exact ⟨hMn, hMidx, hMc, hMa⟩
  obtain ⟨M₁, M₂, hM12_ne, hM1_idx, hM2_idx⟩ :=
    hK_p.not_isCyclic_iff_exists_ne_index_eq_prime.mp hK_ncyc
  have hM1_coat : IsCoatom M₁ := Subgroup.isCoatom_of_index_prime (hM1_idx ▸ Nat.prime_two)
  have hM2_coat : IsCoatom M₂ := Subgroup.isCoatom_of_index_prime (hM2_idx ▸ Nat.prime_two)
  have hsq_le4 : Nat.card {g : K // g ^ 2 = 1} ≤ 4 :=
    natCard_sq_eq_one_le_four (by rw [hcard]; decide) hord2
  have hsq_mem_coatom : ∀ (M : Subgroup K), IsCoatom M → ∀ g : K, g ^ 2 = 1 → g ∈ M := by
    intro M hM g hg
    have hMsq4 := (allowed16_sq_props (hcoatom_props M hM).2.2.2).1
    let ι : {x : M // x ^ 2 = 1} → {x : K // x ^ 2 = 1} :=
      fun ⟨x, hx⟩ ↦ ⟨x.1, congrArg Subtype.val hx⟩
    have hι_inj : Function.Injective ι := fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : {x : K // x ^ 2 = 1} ↦ y.1) h))
    have hcard_eq : Nat.card {x : M // x ^ 2 = 1} = Nat.card {x : K // x ^ 2 = 1} :=
      le_antisymm (Nat.card_le_card_of_injective ι hι_inj) (by omega)
    let _ := Fintype.ofFinite K
    have hι_bij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨hι_inj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
    obtain ⟨⟨⟨x, hxM⟩, _⟩, hx⟩ := hι_bij.2 ⟨g, hg⟩
    have hxg : x = g := congrArg (fun y : {x : K // x ^ 2 = 1} ↦ y.1) hx
    exact hxg ▸ hxM
  let E : Subgroup K :=
    { carrier := {g : K | g ^ 2 = 1}
      one_mem' := one_pow 2
      mul_mem' := fun {a b} ha hb ↦ congrArg Subtype.val
        ((allowed16_sq_props (hcoatom_props M₁ hM1_coat).2.2.2).2
          ⟨a, hsq_mem_coatom M₁ hM1_coat a ha⟩ ⟨b, hsq_mem_coatom M₁ hM1_coat b hb⟩
          (Subtype.ext ha) (Subtype.ext hb))
      inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ 2 = 1; rw [inv_pow, ha, inv_one] }
  have hE_card : Nat.card E = 4 := by
    have hM1sq4 := (allowed16_sq_props (hcoatom_props M₁ hM1_coat).2.2.2).1
    let ι : {x : M₁ // x ^ 2 = 1} → E := fun ⟨x, hx⟩ ↦ ⟨x.1, congrArg Subtype.val hx⟩
    have hι_inj : Function.Injective ι := fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : E ↦ y.1) h))
    exact le_antisymm hsq_le4 (hM1sq4 ▸ Nat.card_le_card_of_injective ι hι_inj)
  have hE_norm : E.Normal := ⟨fun x hx g ↦ by
    change (g * x * g⁻¹) ^ 2 = 1; rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩
  let Φ : Subgroup K := frattini K
  have hE_le_Φ : E ≤ Φ := le_iInf₂ fun M hM g hg ↦ hsq_mem_coatom M hM g hg
  have hsq_mem_Φ : ∀ g : K, g ^ 2 ∈ Φ := fun g ↦
    (QuotientGroup.eq_one_iff (g ^ 2)).mp (by
      rw [QuotientGroup.mk_pow]; exact hK_p.mk_quotient_frattini_pow_eq_one g)
  have hΦ_ge4 : 4 ≤ Nat.card Φ := hE_card ▸ Subgroup.card_le_of_le hE_le_Φ
  have hΦ_idx_gt2 : 2 < Φ.index := by
    by_contra hle
    exact hK_ncyc (hK_p.isCyclic_iff_index_frattini_le.mpr (by change Φ.index ≤ 2; omega))
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hK5 ▸ Φ.card_subgroup_dvd_card)
  have hΦ_mul := Φ.card_mul_index
  rw [hcard] at hΦ_mul
  have hΦ_cases : Nat.card Φ = 4 ∨ Nat.card Φ = 8 := by
    have hr_cases : r = 2 ∨ r = 3 := by
      by_contra hne
      rcases (show r ≤ 1 ∨ 4 ≤ r by omega) with h1 | h4
      · interval_cases r <;> omega
      · interval_cases r <;> rw [hr_eq] at hΦ_mul <;> omega
    rcases hr_cases with rfl | rfl <;> [left; right] <;> omega
  have hcontra_Z4 : Nat.card ↥(Subgroup.center K) = 4 → Subgroup.center K ≤ Φ →
      (∀ M : Subgroup K, IsCoatom M → Nat.card ↥(Subgroup.center M) = 4) → False := by
    intro hZ4 hZ_le_Φ hZM4
    have h1 := not_isChermakDelgado_coatom_of_center_card_four hcard hZ4 hcond3.1 hM1_coat
      (hcoatom_props M₁ hM1_coat).2.2.1 (hZM4 M₁ hM1_coat)
    have h2 := not_isChermakDelgado_coatom_of_center_card_four hcard hZ4 hcond3.1 hM2_coat
      (hcoatom_props M₂ hM2_coat).2.2.1 (hZM4 M₂ hM2_coat)
    exact hM12_ne (congrArg Subtype.val (hsub_cond3.elim
      ⟨M₁, hZ_le_Φ.trans (frattini_le_coatom hM1_coat), h1⟩
      ⟨M₂, hZ_le_Φ.trans (frattini_le_coatom hM2_coat), h2⟩))
  rcases hΦ_cases with hΦ4 | hΦ8
  · -- Subcase 1: |Φ(K)| = 4, so Φ(K) = E and every element has order dividing 4.
    have hE_eq_Φ : E = Φ := Subgroup.eq_of_le_of_card_ge hE_le_Φ (by omega)
    have hpow4 : ∀ g : K, g ^ 4 = 1 := fun g ↦ by
      have hg2 : g ^ 2 ∈ E := hE_eq_Φ ▸ hsq_mem_Φ g
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact hg2
    have hcoatom_q8 : ∀ M : Subgroup K, IsCoatom M →
        Nonempty (M ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)) := fun M hM ↦ by
      rcases (hcoatom_props M hM).2.2.2 with hC | hMod | hQ
      · exfalso; obtain ⟨e⟩ := hC; obtain ⟨x, hx⟩ := exists_pow_four_ne_one_c8_prod_c2
        exact hx (by simpa using congrArg e (Subtype.ext (hpow4 (e.symm x).1) : (e.symm x) ^ 4 = 1))
      · exfalso; obtain ⟨e⟩ := hMod; obtain ⟨x, hx⟩ := exists_pow_four_ne_one_mod21
        exact hx (by simpa using congrArg e (Subtype.ext (hpow4 (e.symm x).1) : (e.symm x) ^ 4 = 1))
      · exact hQ
    have hE_le_Z : E ≤ Subgroup.center K := fun e he ↦ by
      have hsup12 : M₁ ⊔ M₂ = ⊤ :=
        (hM1_coat.le_iff.mp le_sup_left).resolve_right fun heq ↦ hM12_ne
          ((hM2_coat.le_iff.mp (le_sup_right.trans_eq heq)).resolve_left hM1_coat.1)
      have hcomm_M : ∀ M : Subgroup K, IsCoatom M → ∀ m ∈ M, m * e = e * m := fun M hM m hm ↦ by
        obtain ⟨φ⟩ := hcoatom_q8 M hM
        have heM : e ∈ M := hsq_mem_coatom M hM e he
        have hφe := (q8_prod_c2_sq_eq_one_iff_mem_center (φ ⟨e, heM⟩)).mp (by
          rw [← map_pow]
          exact (congrArg φ (Subtype.ext he : (⟨e, heM⟩ : M) ^ 2 = 1)).trans (map_one φ))
        have hme : (⟨m, hm⟩ : M) * ⟨e, heM⟩ = ⟨e, heM⟩ * ⟨m, hm⟩ := φ.injective (by
          rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hφe (φ ⟨m, hm⟩))
        exact congrArg Subtype.val hme
      exact mem_center_of_sup_eq_top hsup12 (hcomm_M M₁ hM1_coat) (hcomm_M M₂ hM2_coat)
    have hZ_ne_top : Subgroup.center K ≠ ⊤ := fun htop ↦
      hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top y) x⟩⟩
    obtain ⟨M₀, hM₀_coat, hZ_le_M₀⟩ :=
      (IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.center K)).resolve_left hZ_ne_top
    have hZ_le4 : Nat.card ↥(Subgroup.center K) ≤ 4 := by
      have hsub : (Subgroup.center K).subgroupOf M₀ ≤ Subgroup.center M₀ :=
        fun ⟨_, _⟩ hxZ ↦ Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦
          Subtype.ext (Subgroup.mem_center_iff.mp hxZ y)
      have hle := Subgroup.card_le_of_le hsub
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_M₀).toEquiv,
        natCard_center_of_nonabelian_allowed16 (Or.inr (hcoatom_q8 M₀ hM₀_coat))] at hle
      exact hle
    have hZ4 : Nat.card ↥(Subgroup.center K) = 4 :=
      le_antisymm hZ_le4 (hE_card ▸ Subgroup.card_le_of_le hE_le_Z)
    have hZ_eq_Φ : Subgroup.center K = Φ :=
      (Subgroup.eq_of_le_of_card_ge hE_le_Z (by omega)).symm.trans hE_eq_Φ
    exact hcontra_Z4 hZ4 hZ_eq_Φ.le fun M hM ↦
      natCard_center_of_nonabelian_allowed16 (Or.inr (hcoatom_q8 M hM))
  · -- Subcase 2: |Φ(K)| = 8.
    have hΦ_comm : IsMulCommutative Φ := by
      have hΦ_le_M1 : Φ ≤ M₁ := frattini_le_coatom hM1_coat
      rcases (hcoatom_props M₁ hM1_coat).2.2.2 with hC | hMod | hQ
      · obtain ⟨e⟩ := hC
        have : IsMulCommutative M₁ := (isMulCommutative_congr e).mpr inferInstance
        exact ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : M₁ → K)
          (mul_comm' (⟨a.1, hΦ_le_M1 a.2⟩ : M₁) ⟨b.1, hΦ_le_M1 b.2⟩))⟩⟩
      · obtain ⟨e⟩ := hMod
        have hZM1_le_Φ : (Subgroup.center M₁).map M₁.subtype ≤ Φ := by
          rintro _ ⟨x, hxZ, rfl⟩
          have hxZ' : e x ∈ Subgroup.center (ModularMaximalCyclicGroup 2 1) :=
            Subgroup.mem_center_iff.mpr fun g ↦ by
              simpa using congrArg e (Subgroup.mem_center_iff.mp hxZ (e.symm g))
          rw [ModularMaximalCyclicGroup.center_eq_zpowers Nat.prime_two 1] at hxZ'
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hxZ'
          let a₁ : ModularMaximalCyclicGroup 2 1 :=
            SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 8))
          have ha1_sq : a₁ ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 8)) := by
            rw [← map_pow]; congr 1
          have hx_eq : x = (e.symm a₁ ^ t) ^ 2 := e.injective (by
            rw [map_pow, map_zpow, e.apply_symm_apply, ← zpow_natCast, ← zpow_mul,
              mul_comm t (2 : ℕ), zpow_mul, zpow_natCast, ha1_sq]
            simpa using ht.symm)
          rw [hx_eq, map_pow]; exact hsq_mem_Φ _
        refine isMulCommutative_of_center_index_le_two
          (C := ((Subgroup.center M₁).map M₁.subtype).subgroupOf Φ) (fun ⟨x, hxΦ⟩ hx ↦ ?_) ?_
        · obtain ⟨y, hyZ, hyx⟩ := Subgroup.mem_subgroupOf.mp hx
          refine Subgroup.mem_center_iff.mpr fun ⟨z, hzΦ⟩ ↦ Subtype.ext ?_
          change z * x = x * z
          have hyx' : (y : K) = x := hyx
          rw [← hyx']
          exact congrArg (Subtype.val : M₁ → K)
            (Subgroup.mem_center_iff.mp hyZ ⟨z, hΦ_le_M1 hzΦ⟩)
        · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZM1_le_Φ).toEquiv,
            Subgroup.card_subtype, natCard_center_of_nonabelian_allowed16 (Or.inl ⟨e⟩), hΦ8]
      · obtain ⟨e⟩ := hQ
        refine isMulCommutative_of_center_index_le_two (C := E.subgroupOf Φ)
          (fun ⟨x, hxΦ⟩ hxE ↦ ?_) ?_
        · have hxe := (q8_prod_c2_sq_eq_one_iff_mem_center (e ⟨x, hΦ_le_M1 hxΦ⟩)).mp (by
            rw [← map_pow]
            have hsq : (⟨x, hΦ_le_M1 hxΦ⟩ : M₁) ^ 2 = 1 :=
              Subtype.ext (Subgroup.mem_subgroupOf.mp hxE)
            exact (congrArg e hsq).trans (map_one e))
          refine Subgroup.mem_center_iff.mpr fun ⟨y, hyΦ⟩ ↦ Subtype.ext ?_
          have hxy : (⟨y, hΦ_le_M1 hyΦ⟩ : M₁) * ⟨x, hΦ_le_M1 hxΦ⟩ =
              ⟨x, hΦ_le_M1 hxΦ⟩ * ⟨y, hΦ_le_M1 hyΦ⟩ := e.injective (by
            rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hxe (e ⟨y, hΦ_le_M1 hyΦ⟩))
          exact congrArg (Subtype.val : M₁ → K) hxy
        · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE_le_Φ).toEquiv, hE_card, hΦ8]
    have hZ_lt8 : Nat.card ↥(Subgroup.center K) < 8 := by
      by_contra hge8; push Not at hge8
      exact order_32_phi8_z8_absurd hcard hnc (fun M hM ↦ (hcoatom_props M hM).2.2.2)
        (fun _ ↦ Iff.rfl) hΦ8 hE_le_Φ hE_card hsq_mem_Φ hge8
    have hZ_le4 : Nat.card ↥(Subgroup.center K) ≤ 4 := by
      obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hK5 ▸ (Subgroup.center K).card_subgroup_dvd_card)
      have hc2 : c ≤ 2 := by
        by_contra hgt
        have : 8 ≤ 2 ^ c := calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      interval_cases c <;> omega
    have hcoatom_nonab : ∀ M : Subgroup K, IsCoatom M →
        Nonempty (M ≃* ModularMaximalCyclicGroup 2 1) ∨
          Nonempty (M ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)) := fun M hM ↦ by
      rcases (hcoatom_props M hM).2.2.2 with hC | hMod | hQ
      · exfalso; obtain ⟨e⟩ := hC
        have hM_comm : IsMulCommutative M := (isMulCommutative_congr e).mpr inferInstance
        have hM_le_C : M ≤ Subgroup.centralizer (M : Set K) := fun x hx ↦
          Subgroup.mem_centralizer_iff.mpr fun y hy ↦
            congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : M) ⟨x, hx⟩)
        have htop_ge := Subgroup.isChermakDelgado_iff_forall_le.mp hcond3.1 M
        rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_top, hcard,
          (hcoatom_props M hM).2.2.1] at htop_ge
        have hC_ge16 : 16 ≤ Nat.card ↥(Subgroup.centralizer (M : Set K)) :=
          (hcoatom_props M hM).2.2.1 ▸ Subgroup.card_le_of_le hM_le_C
        have h256 : 16 * 16 ≤ 16 * Nat.card ↥(Subgroup.centralizer (M : Set K)) :=
          Nat.mul_le_mul_left 16 hC_ge16
        omega
      · exact Or.inl hMod
      · exact Or.inr hQ
    have hZ_le_Φ : Subgroup.center K ≤ Φ := fun z hz ↦ by
      by_contra hzΦ
      let M : Subgroup K := Φ ⊔ Subgroup.zpowers z
      have hM16 : Nat.card M = 16 := natCard_sup_zpowers_index_two hΦ8 hzΦ (hsq_mem_Φ z)
      have hM_idx : M.index = 2 := by
        have hmul := M.card_mul_index; rw [hM16, hcard] at hmul; omega
      have hM_coat : IsCoatom M := Subgroup.isCoatom_of_index_prime (hM_idx ▸ Nat.prime_two)
      have hM_comm : IsMulCommutative M :=
        isMulCommutative_sup_zpowers fun n _ ↦ Subgroup.mem_center_iff.mp hz n
      rcases hcoatom_nonab M hM_coat with hMod | hQ
      · obtain ⟨e⟩ := hMod
        exact (ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two 1)
          ((isMulCommutative_congr e).mp hM_comm)
      · obtain ⟨e⟩ := hQ
        exact not_isMulCommutative_q8_prod_c2 ((isMulCommutative_congr e).mp hM_comm)
    have hZ_ne4 : Nat.card ↥(Subgroup.center K) ≠ 4 := fun hZ4 ↦
      hcontra_Z4 hZ4 hZ_le_Φ fun M hM ↦
        natCard_center_of_nonabelian_allowed16 (hcoatom_nonab M hM)
    have hZ2 : Nat.card ↥(Subgroup.center K) = 2 := by
      have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hK5 ▸ (Subgroup.center K).card_subgroup_dvd_card)
      have hc_pos : 1 ≤ c := by
        have := hK_p.center_nontrivial
        have hgt1 : 1 < Nat.card ↥(Subgroup.center K) := Finite.one_lt_card
        by_contra h0; have : c = 0 := by omega
        subst this; rw [pow_zero] at hc_eq; omega
      interval_cases c <;> omega
    exact order_32_phi8_z2_absurd hcard hcond3 hcoatom_nonab (fun _ ↦ Iff.rfl) hE_card
      hE_norm hE_le_Φ hΦ8 hZ2

/-- Every finite group $K$ of order $32$ satisfying the three subgroup conditions of
`lem: lt5_conds` at $p = 2$ and whose maximal subgroups lie in
$\{C_{16}, C_8 \times C_2, \mathrm{Mod}_{2, 1}, Q_8 \times C_2\}$ is isomorphic to $C_{32}$,
$C_{16} \times C_2$, or `ModularMaximalCyclicGroup 2 2`. -/
theorem order_32_cond_classification {K : Type*} [Group K] [Finite K] (hcard : Nat.card K = 32)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4)
    (hcond2 : ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 2 ∧
      Nat.card {H : Subgroup K // 4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1)
    (hcond3 : (⊤ : Subgroup K).IsChermakDelgado ∧
      Nat.card {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} ≤ 1)
    (hmax : ∀ M : Subgroup K, IsCoatom M →
      Nonempty (M ≃* Multiplicative (ZMod 16)) ∨
        Nonempty (M ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (M ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (M ≃* QuaternionGroup 2 × Multiplicative (ZMod 2))) :
    Nonempty (K ≃* Multiplicative (ZMod 32)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) ∨
      Nonempty (K ≃* ModularMaximalCyclicGroup 2 2) := by
  have hcard5 : Nat.card K = 2 ^ 5 := by omega
  by_cases hcomm : IsMulCommutative K
  · rcases comm_rank_le_two_two_pow (by decide : 2 ≤ 5) hcard5 hord2 with
      hC | ⟨b, a, hb1, hba, hsum, ⟨e⟩⟩
    · exact Or.inl hC
    · rcases (show (b = 1 ∧ a = 4) ∨ (b = 2 ∧ a = 3) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨e⟩)
      · exact False.elim (not_cond2_prod_two_pow (by decide) (by decide) (cond2_congr e hcond2))
  · by_cases hcyc : ∃ A : Subgroup K, IsCyclic A ∧ A.index = 2
    · rcases nonabelian_cyclic_maximal_two_pow (by decide : 3 ≤ 5) hcard5 hcomm hord2 hcyc with
        ⟨_, hMod⟩ | hQ
      · exact Or.inr (Or.inr hMod)
      · obtain ⟨eQ⟩ := hQ
        exact False.elim
          (not_top_isChermakDelgado_quaternion_two_pow (n := 5) (by decide) hcond3.1 eQ)
    · exact False.elim (order_32_no_cyclic_maximal_absurd hcard hcomm hord2 hcond3 hmax hcyc)

/-- In any finite $2$-group $G$ satisfying $3 \le \delta_{\mathcal{CD}}(G) \le 4$, every subgroup
$K \le G$ of cardinality $32$ is isomorphic to $C_{32}$, $C_{16} \times C_2$, or
`ModularMaximalCyclicGroup 2 2`. -/
theorem subgroup_order_32_classification {G : Type*} [Group G] [Finite G]
    (h2G : IsPGroup 2 G) (h3 : 3 ≤ deltaCD G) (h4 : deltaCD G ≤ 4)
    (K : Subgroup G) (hK : Nat.card K = 32) :
    Nonempty (K ≃* Multiplicative (ZMod 32)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) ∨
      Nonempty (K ≃* ModularMaximalCyclicGroup 2 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnc : ¬ IsMulCommutative G := fun hcomm ↦ by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp h2G
    have h32_le : 32 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (hK ▸ K.card_subgroup_dvd_card)
    have hprime_eq2 : ∀ {p : ℕ}, p.Prime → p ∣ Nat.card G → p = 2 := fun {p} hp hd ↦
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (hm ▸ hd))
    rcases (show deltaCD G = 3 ∨ deltaCD G = 4 by omega) with hd3 | hd4
    · rcases (abelian_deltaCD_eq_three_classification hd3).2 with
        ⟨p, q, hp, hq, hpq, hcardG⟩ | ⟨p, hp, hcardG⟩
      · exact hpq ((hprime_eq2 hp ⟨q, hcardG⟩).trans
          (hprime_eq2 hq ⟨p, mul_comm p q ▸ hcardG⟩).symm)
      · have hp2 : p = 2 := hprime_eq2 hp (hcardG ▸ dvd_pow_self p (by decide))
        rw [hp2] at hcardG; omega
    · rcases abelian_deltaCD_eq_four_classification hd4 with ⟨_, p, hp, hcardG⟩ | hV4
      · have hp2 : p = 2 := hprime_eq2 hp (hcardG ▸ dvd_pow_self p (by decide))
        rw [hp2] at hcardG; omega
      · obtain ⟨e⟩ := hV4
        have hc4 : Nat.card G = 4 := by
          rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
            Nat.card_zmod]
        omega
  have hK_ne : K ≠ ⊥ := fun hb ↦ by rw [hb, Subgroup.card_bot] at hK; omega
  have hcond2 : ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 2 ∧
      Nat.card {H : Subgroup K // 4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1 := by
    simpa only [Nat.reducePow, ↓reduceIte] using
      lt5_conds_two Nat.prime_two h2G hnc h3 h4 hK_ne
  have hcond3 := lt5_conds_three Nat.prime_two h2G hnc h3 h4 (by omega : 2 ^ 3 ≤ Nat.card K)
  refine order_32_cond_classification hK (lt5_conds_one Nat.prime_two h4 K) hcond2 hcond3
    fun M hM ↦ ?_
  have hK_p : IsPGroup 2 K := h2G.to_subgroup K
  have : Group.IsNilpotent K := hK_p.isNilpotent
  have hM_idx : M.index = 2 := hK_p.isCoatom_iff_index_eq_prime.mp hM
  have hM_card : Nat.card M = 16 := by
    have hmul := M.card_mul_index; rw [hM_idx, hK] at hmul; omega
  let eM : M ≃* M.map K.subtype := M.equivMapOfInjective K.subtype K.subtype_injective
  have hM'_card : Nat.card ↥(M.map K.subtype) = 16 :=
    (Nat.card_congr eM.symm.toEquiv).trans hM_card
  have hM'_ne : M.map K.subtype ≠ ⊥ := fun hb ↦ by rw [hb, Subgroup.card_bot] at hM'_card; omega
  have hM'_cond2 : ∃ Z : Subgroup ↥(M.map K.subtype), Z ≤ Subgroup.center _ ∧ Nat.card Z = 2 ∧
      Nat.card {H : Subgroup ↥(M.map K.subtype) // 4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1 := by
    simpa only [Nat.reducePow, ↓reduceIte] using
      lt5_conds_two Nat.prime_two h2G hnc h3 h4 hM'_ne
  have hM'_top : (⊤ : Subgroup ↥(M.map K.subtype)).IsChermakDelgado :=
    (lt5_conds_three Nat.prime_two h2G hnc h3 h4 (by omega : 2 ^ 3 ≤ Nat.card ↥(M.map K.subtype))).1
  rcases order_16_cond_classification hM'_card (lt5_conds_one Nat.prime_two h4 (M.map K.subtype))
      hM'_cond2 hM'_top with h1 | h2 | h3 | h4
  · obtain ⟨e⟩ := h1; exact Or.inl ⟨eM.trans e⟩
  · obtain ⟨e⟩ := h2; exact Or.inr (Or.inl ⟨eM.trans e⟩)
  · obtain ⟨e⟩ := h3; exact Or.inr (Or.inr (Or.inl ⟨eM.trans e⟩))
  · obtain ⟨e⟩ := h4; exact Or.inr (Or.inr (Or.inr ⟨eM.trans e⟩))

end OrderThirtyTwo

/-! ### 3. Higher $2$-Power Subgroups and Main $2$-Group Theorem (`thm: lt52`) -/

section TwoGroupClassification

/-- In any finite $2$-group $G$ satisfying $3 \le \delta_{\mathcal{CD}}(G) \le 4$, every subgroup
$K \le G$ of order $2^k$ ($k \ge 5$) is isomorphic to $C_{2^k}$, $C_{2^{k-1}} \times C_2$, or
`ModularMaximalCyclicGroup 2 (k - 3)`. -/
theorem subgroup_two_pow_classification {G : Type*} [Group G] [Finite G]
    (h2G : IsPGroup 2 G) (h3 : 3 ≤ deltaCD G) (h4 : deltaCD G ≤ 4) :
    ∀ {k : ℕ}, 5 ≤ k → ∀ (K : Subgroup G), Nat.card K = 2 ^ k →
      Nonempty (K ≃* Multiplicative (ZMod (2 ^ k))) ∨
        Nonempty (K ≃* Multiplicative (ZMod (2 ^ (k - 1))) × Multiplicative (ZMod 2)) ∨
        Nonempty (K ≃* ModularMaximalCyclicGroup 2 (k - 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro K hK
    rcases (show m = 4 ∨ 5 ≤ m by omega) with rfl | hm5
    · exact subgroup_order_32_classification h2G h3 h4 K hK
    · have hord2_le4 := lt5_conds_one Nat.prime_two h4 K
      have hsq_le4 := natCard_sq_eq_one_le_four
        (by rw [hK]; exact dvd_pow_self 2 (by omega)) hord2_le4
      have hord2_le3 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 2 + 1 := by
        have h := natCard_sq_eq_one_eq K; omega
      refine nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom Nat.prime_two
        (by omega : 4 < m) hK hord2_le3 fun M hM ↦ ?_
      have hK_p : IsPGroup 2 K := h2G.to_subgroup K
      have : Group.IsNilpotent K := hK_p.isNilpotent
      have hM_idx : M.index = 2 := hK_p.isCoatom_iff_index_eq_prime.mp hM
      have hM_card : Nat.card M = 2 ^ m := by
        have hmul := M.card_mul_index
        rw [hM_idx, hK, pow_succ] at hmul
        exact Nat.mul_right_cancel two_pos hmul
      let eM : M ≃* M.map K.subtype :=
        M.equivMapOfInjective K.subtype K.subtype_injective
      have hM'_card : Nat.card ↥(M.map K.subtype) = 2 ^ m :=
        (Nat.card_congr eM.symm.toEquiv).trans hM_card
      rcases ih hm5 (M.map K.subtype) hM'_card with h1 | h2 | h3
      · obtain ⟨e⟩ := h1; exact Or.inl ⟨eM.trans e⟩
      · obtain ⟨e⟩ := h2; exact Or.inr (Or.inl ⟨eM.trans e⟩)
      · obtain ⟨e⟩ := h3; exact Or.inr (Or.inr ⟨eM.trans e⟩)

/-- Every finite nonabelian $2$-group $G$ satisfying $\delta_{\mathcal{CD}}(G) \le 4$ is isomorphic
to the quaternion group $Q_8 = \mathrm{QuaternionGroup}\; 2$. -/
theorem nonempty_mulEquiv_quaternionGroup_two_of_isPGroup_two_deltaCD_le_four
    {G : Type*} [Group G] [Finite G]
    (h2G : IsPGroup 2 G) (hnc : ¬ IsMulCommutative G) (h4 : deltaCD G ≤ 4) :
    Nonempty (G ≃* QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hle1 : Nat.card {H : Subgroup G // Nat.card H = 2} ≤ 1
  · rcases isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
        Nat.prime_two h2G hle1 with hcyc | ⟨-, k, hk3, ⟨e⟩⟩
    · exact absurd IsCyclic.isMulCommutative hnc
    · rcases eq_or_lt_of_le hk3 with rfl | hgt3
      · exact ⟨e⟩
      · exfalso
        have hgt4 : 4 < deltaCD G := by
          rw [deltaCD_congr e]
          exact four_lt_deltaCD_quaternionGroup_two_pow hgt3
        omega
  · push Not at hle1
    have hge3 : 3 ≤ Nat.card {H : Subgroup G // Nat.card H = 2} :=
      add_one_le_natCard_order_prime_of_one_lt Nat.prime_two h2G hle1
    have hle_prime : Nat.card {H : Subgroup G // Nat.card H = 2} ≤
        Nat.card {H : Subgroup G // (Nat.card H).Prime} := by
      have : Finite (Subgroup G) :=
        Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
      exact Nat.card_le_card_of_injective
        (fun H : {H : Subgroup G // Nat.card H = 2} ↦
          ⟨H.1, by rw [H.2]; exact Nat.prime_two⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have h3 : 3 ≤ deltaCD G := hge3.trans (hle_prime.trans (natCard_prime_order_le_deltaCD G))
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h2G
    have hk3 : 3 ≤ k := by
      by_contra hlt
      interval_cases k
      · rw [pow_zero] at hk
        have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hk.le
        exact hnc inferInstance
      · rw [pow_one] at hk
        have : IsCyclic G := isCyclic_of_prime_card hk
        exact hnc IsCyclic.isMulCommutative
      · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hk)
    rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
    · have hord2 : Nat.card {H : Subgroup G // Nat.card H = 2} ≤ 4 :=
        hle_prime.trans ((natCard_prime_order_le_deltaCD G).trans h4)
      rcases order_8_cond_classification hk hord2 with h1 | h2 | hQ
      · obtain ⟨e⟩ := h1; exact absurd ((isMulCommutative_congr e).mpr inferInstance) hnc
      · obtain ⟨e⟩ := h2; exact absurd ((isMulCommutative_congr e).mpr inferInstance) hnc
      · exact hQ
    · exfalso
      have htop_card : Nat.card (⊤ : Subgroup G) = 16 := Subgroup.card_top.trans hk
      have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := fun hb ↦ by
        rw [hb, Subgroup.card_bot] at htop_card; omega
      have hcond2 : ∃ Z : Subgroup (⊤ : Subgroup G), Z ≤ Subgroup.center _ ∧ Nat.card Z = 2 ∧
          Nat.card {H : Subgroup (⊤ : Subgroup G) // 4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1 := by
        simpa only [Nat.reducePow, ↓reduceIte] using
          lt5_conds_two Nat.prime_two h2G hnc h3 h4 htop_ne
      have htop_CD : (⊤ : Subgroup (⊤ : Subgroup G)).IsChermakDelgado :=
        (lt5_conds_three Nat.prime_two h2G hnc h3 h4
          (by omega : 2 ^ 3 ≤ Nat.card (⊤ : Subgroup G))).1
      rcases order_16_cond_classification htop_card (lt5_conds_one Nat.prime_two h4 ⊤)
          hcond2 htop_CD with h1 | h2 | h3 | h4'
      · obtain ⟨e⟩ := h1
        exact hnc ((isMulCommutative_congr (Subgroup.topEquiv.symm.trans e)).mpr inferInstance)
      · obtain ⟨e⟩ := h2
        exact hnc ((isMulCommutative_congr (Subgroup.topEquiv.symm.trans e)).mpr inferInstance)
      · obtain ⟨e⟩ := h3
        have h5 := modular_prime_add_three_le_deltaCD_of_pos (p := 2) (m := 1) (by decide)
        rw [← deltaCD_congr (Subgroup.topEquiv.symm.trans e)] at h5; omega
      · obtain ⟨e⟩ := h4'
        have hgt4 := four_lt_deltaCD_quaternionGroup_two_prod_zmod_two
        rw [← deltaCD_congr (Subgroup.topEquiv.symm.trans e)] at hgt4; omega
    · exfalso
      have htop_card : Nat.card (⊤ : Subgroup G) = 2 ^ k := Subgroup.card_top.trans hk
      rcases subgroup_two_pow_classification h2G h3 h4 hk5 (⊤ : Subgroup G) htop_card with
        h1 | h2 | h3
      · obtain ⟨e⟩ := h1
        exact hnc ((isMulCommutative_congr (Subgroup.topEquiv.symm.trans e)).mpr inferInstance)
      · obtain ⟨e⟩ := h2
        exact hnc ((isMulCommutative_congr (Subgroup.topEquiv.symm.trans e)).mpr inferInstance)
      · obtain ⟨e⟩ := h3
        have h5 := modular_prime_add_three_le_deltaCD_of_pos (p := 2) (m := k - 3) (by omega)
        rw [← deltaCD_congr (Subgroup.topEquiv.symm.trans e)] at h5; omega

end TwoGroupClassification

end Papers.arxiv_2211_14910
