module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13042.Equivalence
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of `N`-Classes, Closure Operator, and Critical Classes

This module formalizes Chapter 3.2 Part 1 (from the start of Section 3.2 through
`\label{FirstTypeMethod_1}`, and the `C_{12}`, `D_{p^k}`, `D_{15}`,
`C_{15}` examples) of Pinzauti–Bubboloni, *Power Graphs of Finite Groups* (`arXiv:2208.13042`,
dated `2022-08-27`; version tag `vN` unstated in staged `SOURCE_LICENSE.txt`):

1. **Exponent-3 counterexample to generic reconstruction**: finite groups of exponent `3` have
   power graphs determined by their cardinality (`powerGraph_adj_iff_of_exponent_three`),
   exemplified by `C_3^3` and `TauCeti.HeisenbergGroup (ZMod 3)`
   (`exponentThree_nonIso_powerGraphIso`).
2. **Classification and trichotomy of `N`-classes**: `propC_y`,
   `IsFirstType`, `IsSecondTypeWith` / `IsSecondType`, `propC_y_diamondClasses`, and
   `nClass_trichotomy`.
3. **The closure operator**: `commonClosedNeighborSet` (`N[X]`) and `closureN`
   (`\hat{X} = N[N[X]]`), with all four parts of `\label{operatoreChiusura}` (i–iv), plus
   `c12_closure_example`.
4. **Cardinality and closure characterizations**: `secondType_card_and_closureN`, `claim1_1`, and
   `firstType_of_primePow_closure`.
5. **Critical classes and first-type recognition**: `IsCriticalClassWith` / `IsCriticalClass`,
   critical numbers `totient_eq_prime_pow_sub_one_ge_three`, repaired
   `\label{FirstTypeMethod_1}` (`critical_firstType_of_closureN_subset`) and its `N[y] = ⟨y⟩`,
   `C_G(y) = ⟨y⟩`, and no-proper-multiple-order criteria, plus dihedral witnesses (`D_{p^k}`,
   `D_{15}`) and the `C_{15}` boundary witness showing why `nClass y ≠ universalVerts` /
   `Subgroup.zpowers y ≠ ⊤` is needed.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 0. Shared Cyclic-Subgroup Order Helpers -/

section Helpers

private lemma mem_zpowers_of_orderOf_dvd_of_mem_zpowers {G : Type*} [Group G] [Finite G]
    {g u v : G} (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g)
    (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  classical
  let H := Subgroup.zpowers g
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers g
  let _ : Fintype H := Fintype.ofFinite H
  let u' : H := ⟨u, hu⟩; let v' : H := ⟨v, hv⟩
  have hv'_ord : orderOf v' = orderOf v := by simp [v']
  have hsub : (Subgroup.zpowers v' : Set H).toFinset ⊆
      Finset.univ.filter (fun a : H ↦ a ^ orderOf v' = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : H ↦ a ^ orderOf v' = 1)).card ≤
      (Subgroup.zpowers v' : Set H).toFinset.card := by
    calc _ ≤ orderOf v' := IsCyclic.card_pow_eq_one_le (orderOf_pos v')
      _ = Nat.card (Subgroup.zpowers v') := (Nat.card_zpowers v').symm
      _ = (Subgroup.zpowers v' : Set H).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu_mem : u' ∈ Finset.univ.filter (fun a : H ↦ a ^ orderOf v' = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u',
      orderOf_dvd_iff_pow_eq_one.mp (by simpa [u', hv'_ord] using hdvd)⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Set.mem_toFinset.mp (heq ▸ hu_mem))
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

private lemma zpowers_eq_of_mem_zpowers_of_orderOf_eq {G : Type*} [Group G] [Finite G]
    {g u v : G} (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g)
    (heq : orderOf u = orderOf v) : Subgroup.zpowers u = Subgroup.zpowers v :=
  le_antisymm
    (Subgroup.zpowers_le.mpr (mem_zpowers_of_orderOf_dvd_of_mem_zpowers hu hv heq.dvd))
    (Subgroup.zpowers_le.mpr (mem_zpowers_of_orderOf_dvd_of_mem_zpowers hv hu heq.symm.dvd))

private lemma prime_pow_eq_prime_pow_iff {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : 0 < r) : p ^ r = q ^ t ↔ p = q ∧ r = t := by
  refine ⟨fun h ↦ ?_, fun ⟨hpq, hrt⟩ ↦ by rw [hpq, hrt]⟩
  have hpq : p = q :=
    ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p hr.ne'))).symm
  subst hpq; exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

end Helpers

/-! ### 1. Generic Groups of Exponent 3 and Non-Reconstruction (Ch 3.2 Intro) -/

section ExponentThree

private lemma powerGraph_adj_iff_of_exponent_three {G : Type*} [Group G]
    (hexp : ∀ x : G, x ^ 3 = 1) {u v : G} :
    (Group.powerGraph G).Adj u v ↔ u ≠ v ∧ (u = 1 ∨ v = 1 ∨ v = u⁻¹) := by
  have hinv : ∀ {a b : G}, a ≠ 1 → b ≠ 1 → a ≠ b → a ∈ Subgroup.zpowers b → a = b⁻¹ := by
    intro a b ha1 hb1 hab ha
    have hb_ord : orderOf b = 3 := orderOf_eq_prime (hexp b) hb1
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hred : b ^ m = b ^ (m % 3) := by
      rw [← zpow_mod_orderOf b m, hb_ord]; rfl
    have h0 := Int.emod_nonneg m (by decide : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 3)
    rcases (by omega : m % (3 : ℤ) = 0 ∨ m % (3 : ℤ) = 1 ∨ m % (3 : ℤ) = 2) with h | h | h
    · exfalso; apply ha1; rw [hred, h, zpow_zero]
    · exfalso; apply hab; rw [hred, h, zpow_one]
    · rw [hred, h]
      have hb3 : b ^ (3 : ℤ) = 1 := by simpa using hexp b
      calc b ^ (2 : ℤ) = b ^ (3 : ℤ) * b⁻¹ := by group
        _ = b⁻¹ := by rw [hb3, one_mul]
  rw [Group.powerGraph_adj]
  refine and_congr_right fun huv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hu1 : u = 1; · exact Or.inl hu1
    by_cases hv1 : v = 1; · exact Or.inr (Or.inl hv1)
    exact Or.inr (Or.inr (h.elim (fun hm ↦ by rw [hinv hu1 hv1 huv hm, inv_inv])
      (fun hm ↦ hinv hv1 hu1 huv.symm hm)))
  · rcases h with rfl | rfl | h
    · exact Or.inl (one_mem _)
    · exact Or.inr (one_mem _)
    · rw [h]; exact Or.inr ((Subgroup.zpowers u).inv_mem (Subgroup.mem_zpowers u))

private def posHalfZMod3 (x y z : ZMod 3) : Bool :=
  (x == 1) || (x == 0 && y == 1) || (x == 0 && y == 0 && z == 1)

/-- **Section 3.2 Witness**: `C_3 × C_3 × C_3` and `TauCeti.HeisenbergGroup (ZMod 3)` are
non-isomorphic finite groups of order `27` and exponent `3`, yet their power graphs are isomorphic.
-/
theorem exponentThree_nonIso_powerGraphIso :
    let G₁ := Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)
    let G₂ := TauCeti.HeisenbergGroup (ZMod 3)
    Nat.card G₁ = 27 ∧ Nat.card G₂ = 27 ∧
      (∀ x : G₁, x ^ 3 = 1) ∧ (∀ y : G₂, y ^ 3 = 1) ∧
      ¬ Nonempty (G₁ ≃* G₂) ∧ Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂) := by
  intro G₁ G₂
  have hc1 : Nat.card G₁ = 27 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  have hc2 : Nat.card G₂ = 27 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; norm_num
  have hadd3 : ∀ a : ZMod 3, a + a + a = 0 := by decide
  have he1 : ∀ x : G₁, x ^ 3 = 1 := fun x ↦ Multiplicative.toAdd.injective <| by
    rw [pow_three, toAdd_mul, toAdd_mul, toAdd_one]; ext <;> simp [← add_assoc, hadd3]
  have he2 : ∀ y : G₂, y ^ 3 = 1 := fun y ↦ by
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [nsmul_eq_mul, h3]
  have hnot : ¬ Nonempty (G₁ ≃* G₂) := fun ⟨e⟩ ↦ by
    have hcomm : (⟨1, 0, 0⟩ : G₂) * ⟨0, 1, 0⟩ = ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ :=
      e.symm.injective (by rw [map_mul, map_mul, mul_comm])
    have hz := congrArg TauCeti.HeisenbergGroup.z hcomm
    simp at hz
  let toF' : ZMod 3 × ZMod 3 × ZMod 3 → G₂ := fun (x, y, z) ↦
    if posHalfZMod3 x y z || (x == 0 && y == 0 && z == 0) then ⟨x, y, z⟩
    else ⟨x, y, z + x * y⟩
  let toF : G₁ → G₂ := fun v ↦ toF' v.toAdd
  let invF : G₂ → G₁ := fun a ↦ Multiplicative.ofAdd
    (if posHalfZMod3 a.x a.y a.z || (a.x == 0 && a.y == 0 && a.z == 0) then (a.x, a.y, a.z)
     else (a.x, a.y, a.z - a.x * a.y))
  have hleft : Function.LeftInverse invF toF := fun v ↦ by
    have hv : v = Multiplicative.ofAdd (v.toAdd.1, v.toAdd.2.1, v.toAdd.2.2) := rfl
    rw [hv]; set x := v.toAdd.1; set y := v.toAdd.2.1; set z := v.toAdd.2.2
    clear_value x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      · dsimp [toF, toF', invF, posHalfZMod3]; decide
  have hright : Function.RightInverse invF toF := fun ⟨x, y, z⟩ ↦ by
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      · dsimp [toF, toF', invF, posHalfZMod3]; ext <;> decide
  have htoF1 : toF 1 = 1 := by dsimp [toF, toF', posHalfZMod3]; ext <;> decide
  have htoF_inv : ∀ v : G₁, toF (v⁻¹) = (toF v)⁻¹ := fun v ↦ by
    have hv : v = Multiplicative.ofAdd (v.toAdd.1, v.toAdd.2.1, v.toAdd.2.2) := rfl
    rw [hv]; set x := v.toAdd.1; set y := v.toAdd.2.1; set z := v.toAdd.2.2
    clear_value x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      · rw [← ofAdd_neg]; dsimp [toF, toF', posHalfZMod3]; ext <;> decide
  let φ : G₁ ≃ G₂ := ⟨toF, invF, hleft, hright⟩
  have hφ_eq1 : ∀ v : G₁, φ v = 1 ↔ v = 1 := fun v ↦
    ⟨fun h ↦ φ.injective (h.trans htoF1.symm), fun h ↦ h ▸ htoF1⟩
  refine ⟨hc1, hc2, he1, he2, hnot, ⟨⟨φ, fun {u v} ↦ ?_⟩⟩⟩
  rw [powerGraph_adj_iff_of_exponent_three he1, powerGraph_adj_iff_of_exponent_three he2,
    φ.injective.ne_iff, hφ_eq1 u, hφ_eq1 v]
  change (u ≠ v ∧ (u = 1 ∨ v = 1 ∨ toF v = (toF u)⁻¹)) ↔ (u ≠ v ∧ (u = 1 ∨ v = 1 ∨ v = u⁻¹))
  rw [← htoF_inv u, show toF v = toF u⁻¹ ↔ v = u⁻¹ from φ.injective.eq_iff]

end ExponentThree

/-! ### 2. Types of `N`-Classes and Proposition `\label{propC_y}` -/

section NClassTypes

variable {G : Type*} [Group G]

/-- `IsNClass C` holds if `C` is an `N`-equivalence class `nClass x` for some `x : G`. -/
def IsNClass (C : Set G) : Prop :=
  ∃ x : G, C = nClass x

/-- Every `N`-class is nonempty. -/
theorem IsNClass.nonempty {C : Set G} (hC : IsNClass C) : C.Nonempty :=
  let ⟨x, hx⟩ := hC; ⟨x, hx ▸ nRel_refl x⟩

/-- Every element `y ∈ C` of an `N`-class `C` satisfies `C = nClass y`. -/
theorem IsNClass.nClass_eq {C : Set G} (hC : IsNClass C) {y : G} (hy : y ∈ C) :
    C = nClass y := by
  obtain ⟨x, rfl⟩ := hC; ext z
  exact ⟨fun hx ↦ nRel_trans (nRel_symm hy) hx, fun hyz ↦ nRel_trans hy hyz⟩

/-- `IsDiamondClass C` holds if `C` is a `◇`-equivalence class `diamondClass x`. -/
def IsDiamondClass (C : Set G) : Prop :=
  ∃ x : G, C = diamondClass x

/-- Every element `y ∈ C` of a `◇`-class `C` satisfies `C = diamondClass y`. -/
theorem IsDiamondClass.diamondClass_eq {C : Set G} (hC : IsDiamondClass C) {y : G} (hy : y ∈ C) :
    C = diamondClass y := by
  obtain ⟨x, rfl⟩ := hC; ext z
  exact ⟨fun hx ↦ diamondRel_trans (diamondRel_symm hy) hx, fun hyz ↦ diamondRel_trans hy hyz⟩

/-- **Definition**: an `N`-class `C` distinct from
`(Group.powerGraph G).universalVerts` is of the *first type* if it is also a `◇`-class. -/
def IsFirstType (C : Set G) : Prop :=
  IsNClass C ∧ C ≠ (Group.powerGraph G).universalVerts ∧ IsDiamondClass C

/-- **Remark**: for `C` of the first type and `y ∈ C`,
`C = nClass y = diamondClass y`. -/
theorem isFirstType_eq_nClass_and_diamondClass {C : Set G} (hC : IsFirstType C) {y : G}
    (hy : y ∈ C) : C = nClass y ∧ C = diamondClass y :=
  ⟨hC.1.nClass_eq hy, hC.2.2.diamondClass_eq hy⟩

/-- **Definition (`\label{NsecondType}`, parameterized)**: `C` is an `N`-class of the
*second type* with parameters `(p, r, s)` if `p` is prime, `2 ≤ r`, `s ≤ r - 2`, and there exists
`y ∈ C` with `orderOf y = p ^ r` such that
`C = {z ∈ Subgroup.zpowers y | p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r}`. -/
def IsSecondTypeWith (C : Set G) (p r s : ℕ) : Prop :=
  IsNClass C ∧ p.Prime ∧ 2 ≤ r ∧ s ≤ r - 2 ∧
    ∃ y ∈ C, orderOf y = p ^ r ∧
      C = {z : G | z ∈ Subgroup.zpowers y ∧ p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r}

/-- **Definition**: `C` is an `N`-class of the *second type*. -/
def IsSecondType (C : Set G) : Prop :=
  ∃ p r s : ℕ, IsSecondTypeWith C p r s

/-- An `N`-class of the second type is distinct from `(Group.powerGraph G).universalVerts`. -/
theorem IsSecondTypeWith.ne_universalVerts {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) : C ≠ (Group.powerGraph G).universalVerts := by
  intro hstar
  have h1 : (1 : G) ∈ C :=
    hstar ▸ mem_universalVerts_iff.mpr fun _ hy ↦ Group.powerGraph_adj_one_left.mpr hy.symm
  have ⟨_, hp, _, _, y, _, _, hCeq⟩ := hC
  rw [hCeq] at h1
  have h1' : p ^ (s + 1) ≤ orderOf (1 : G) := h1.2.1
  rw [orderOf_one] at h1'
  have hpow : 2 ≤ p ^ (s + 1) :=
    hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (Nat.succ_pos s))
  omega

/-- An `N`-class of the second type is not a `◇`-class. -/
theorem IsSecondTypeWith.not_isDiamondClass {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) : ¬ IsDiamondClass C := by
  rintro ⟨x, hCx⟩
  have ⟨_, hp, hr, hs, y, hyC, hy_ord, hCeq⟩ := hC
  have hz_ord : orderOf (y ^ p) = p ^ (r - 1) := by
    rw [orderOf_pow' y hp.ne_zero, hy_ord, Nat.gcd_eq_right (dvd_pow_self p (by omega)),
      ← Nat.pow_sub_mul_pow p (by omega : 1 ≤ r), pow_one, Nat.mul_div_cancel _ hp.pos]
  have hz_mem : y ^ p ∈ C := hCeq.symm ▸ ⟨Subgroup.npow_mem_zpowers y p,
    hz_ord ▸ Nat.pow_le_pow_right hp.pos (by omega),
    hz_ord ▸ Nat.pow_le_pow_right hp.pos (by omega)⟩
  have hord_eq : ∀ u ∈ C, orderOf u = orderOf x := fun u hu ↦ by
    rw [hCx, mem_diamondClass_iff, diamondRel_iff_zpowers_eq] at hu
    rw [← Nat.card_zpowers u, ← Nat.card_zpowers x, hu]
  have heq_yz : orderOf (y ^ p) = orderOf y := (hord_eq _ hz_mem).trans (hord_eq y hyC).symm
  rw [hz_ord, hy_ord] at heq_yz
  have := (prime_pow_eq_prime_pow_iff hp hp (by omega)).mp heq_yz
  omega

/-- First-type and second-type `N`-classes are disjoint. -/
theorem isFirstType_not_isSecondType {C : Set G} (hC : IsFirstType C) : ¬ IsSecondType C :=
  fun ⟨_, _, _, h2⟩ ↦ h2.not_isDiamondClass hC.2.2

/-- In `IsSecondTypeWith C p r s`, any `y' ∈ C` of order `p ^ r` yields the same description. -/
theorem IsSecondTypeWith.eq_setOf_of_orderOf_eq [Finite G] {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) {y' : G} (hy' : y' ∈ C) (hy'_ord : orderOf y' = p ^ r) :
    C = {z : G | z ∈ Subgroup.zpowers y' ∧ p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r} := by
  have ⟨_, _, _, _, y, _, hy_ord, hCeq⟩ := hC
  have hsub_eq : Subgroup.zpowers y' = Subgroup.zpowers y :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hCeq ▸ hy').1)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hy'_ord, hy_ord])
  rw [hCeq, hsub_eq]

/-- Every element of a second-type `N`-class has order `p ^ k` with `s + 1 ≤ k ≤ r`. -/
theorem IsSecondTypeWith.orderOf_eq_pow_of_mem {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) {z : G} (hz : z ∈ C) :
    ∃ k : ℕ, s + 1 ≤ k ∧ k ≤ r ∧ orderOf z = p ^ k := by
  have ⟨_, hp, _, _, y, _, hy_ord, hCeq⟩ := hC
  obtain ⟨k, hk_le, hzk⟩ :=
    (Nat.dvd_prime_pow hp).mp (hy_ord ▸ orderOf_dvd_of_mem_zpowers (hCeq ▸ hz).1)
  have hk_ge : s + 1 ≤ k := by
    by_contra hlt
    have : p ^ k < p ^ (s + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hle := (hCeq ▸ hz).2.1
    omega
  exact ⟨k, hk_ge, hk_le, hzk⟩

private lemma same_prime_pow_of_orderOf_lt_of_nRel [Finite G] {x y : G}
    (hx1 : x ≠ 1) (hxy : nRel G x y) (hlt : orderOf x < orderOf y) :
    ∃ p a b : ℕ, p.Prime ∧ 1 ≤ a ∧ a < b ∧ orderOf x = p ^ a ∧ orderOf y = p ^ b := by
  have hxne : x ≠ y := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
  have hx_in_y : x ∈ Subgroup.zpowers y := by
    rcases (adj_of_nRel hxy hxne).2 with hmem | hmem
    · exact hmem
    · have := Nat.le_of_dvd (orderOf_pos x) (orderOf_dvd_of_mem_zpowers hmem); omega
  set k := orderOf x
  obtain ⟨l, hl_eq⟩ := orderOf_dvd_of_mem_zpowers hx_in_y
  have hk2 : 2 ≤ k := by
    by_contra hk; exact hx1 (orderOf_eq_one_iff.mp (by have := orderOf_pos x; omega))
  have hl2 : 2 ≤ l := by
    by_contra hl
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · simp only [mul_zero] at hl_eq; exact (orderOf_pos y).ne' hl_eq
    · simp only [mul_one] at hl_eq; omega
  have hsame : ∀ {p q : ℕ}, p.Prime → q.Prime → p ∣ k → q ∣ l → p = q := by
    intro p q hp hq hpk hql
    by_contra hpq
    have hkpq_dvd : (k / p) * q ∣ orderOf y := by
      rw [hl_eq]
      calc (k / p) * q ∣ (k / p) * l := mul_dvd_mul_left _ hql
        _ ∣ p * ((k / p) * l) := dvd_mul_left _ _
        _ = k * l := by rw [← mul_assoc, Nat.mul_div_cancel' hpk]
    obtain ⟨⟨z, hz⟩, hz_ord⟩ := exists_orderOf_eq_of_isCyclic
      (G := Subgroup.zpowers y) ((Nat.card_zpowers y).symm ▸ hkpq_dvd)
    have hz_ord' : orderOf z = (k / p) * q := by simpa using hz_ord
    have hz_mem_Ny : z ∈ (Group.powerGraph G).closedNeighborSet y := by
      by_cases hzy : z = y
      · rw [hzy]; exact SimpleGraph.self_mem_closedNeighborSet _ y
      · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr ⟨Ne.symm hzy, Or.inr hz⟩)
    rw [← hxy, SimpleGraph.mem_closedNeighborSet] at hz_mem_Ny
    have hkp_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) hp.pos
    have hdiv_or : (k / p) * q ∣ k ∨ k ∣ (k / p) * q := by
      rcases hz_mem_Ny with hzx | hadj'
      · exact Or.inl (by rw [← hz_ord', hzx])
      · exact hadj'.2.elim (fun h ↦ Or.inr (hz_ord' ▸ orderOf_dvd_of_mem_zpowers h))
          (fun h ↦ Or.inl (hz_ord' ▸ orderOf_dvd_of_mem_zpowers h))
    rcases hdiv_or with h1 | h2
    · conv_rhs at h1 => rw [← Nat.mul_div_cancel' hpk, mul_comm p _]
      exact hpq ((hp.dvd_iff_eq hq.ne_one).mp ((Nat.mul_dvd_mul_iff_left hkp_pos).mp h1))
    · conv_lhs at h2 => rw [← Nat.mul_div_cancel' hpk, mul_comm p _]
      exact hpq ((hq.dvd_iff_eq hp.ne_one).mp ((Nat.mul_dvd_mul_iff_left hkp_pos).mp h2)).symm
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hq, hql⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  have hpq : p = q := hsame hp hq hpk hql
  subst hpq
  have mk_pp : ∀ n : ℕ, n ≠ 0 → p ∣ n → (∀ r : ℕ, r.Prime → r ∣ n → r = p) →
      ∃ e : ℕ, 1 ≤ e ∧ n = p ^ e := fun n hn0 hpn hall ↦ by
    refine ⟨n.factorization p, hp.factorization_pos_of_dvd hn0 hpn, ?_⟩
    set m := n / p ^ (n.factorization p)
    have hpm : p ^ (n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hm1 : m = 1 := by
      by_contra hne1
      have hm0 : m ≠ 0 := fun h ↦ hn0 (by rw [← hpm, h, mul_zero])
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hne1
      have hr_dvd_n : r ∣ n :=
        hrm.trans ⟨p ^ (n.factorization p), by conv_lhs => rw [← hpm, mul_comm]⟩
      have hrp : r = p := hall r hr hr_dvd_n
      rw [hrp] at hrm
      exact Nat.not_dvd_ordCompl hp hn0 hrm
    conv_lhs => rw [← hpm, hm1, mul_one]
  obtain ⟨a, ha, hka⟩ := mk_pp k (by omega) hpk (fun r hr hrk ↦ hsame hr hp hrk hql)
  obtain ⟨b', _, hlb⟩ := mk_pp l (by omega) hql (fun r hr hrl ↦ (hsame hp hr hpk hrl).symm)
  exact ⟨p, a, a + b', hp, ha, by omega, hka,
    by rw [hl_eq, show orderOf x = k from rfl, hka, hlb, pow_add]⟩

/-- **Proposition**: if `C` is an `N`-class in a finite group `G` distinct from
`(Group.powerGraph G).universalVerts`, then **exactly one** of the following holds:
1. `C` is a `◇`-class (`IsDiamondClass C`), and not of the second type; or
2. `¬ IsDiamondClass C`, and there exist `p` prime, `r ≥ 2`, `s ≤ r - 2` such that every
   maximum-order element `y ∈ C` has `orderOf y = p ^ r` and
   `C = {z ∈ Subgroup.zpowers y | p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r}`. -/
theorem propC_y [Finite G] {C : Set G} (hC : IsNClass C)
    (hne : C ≠ (Group.powerGraph G).universalVerts) :
    (IsDiamondClass C ∧ ¬ IsSecondType C) ∨
      (¬ IsDiamondClass C ∧ ∃ p r s : ℕ, p.Prime ∧ 2 ≤ r ∧ s ≤ r - 2 ∧
        (∃ y ∈ C, ∀ z ∈ C, orderOf z ≤ orderOf y) ∧
        ∀ y ∈ C, (∀ z ∈ C, orderOf z ≤ orderOf y) →
          orderOf y = p ^ r ∧
          C = {z : G | z ∈ Subgroup.zpowers y ∧ p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r}) := by
  classical
  by_cases hsame : ∀ x ∈ C, ∀ y ∈ C, orderOf x = orderOf y
  · left
    obtain ⟨x, hx⟩ := hC.nonempty
    have hD : C = diamondClass x := by
      rw [← nClass_inter_sameOrderClass_eq_diamondClass (x := x) (y := x) (nRel_refl x),
        ← hC.nClass_eq hx]
      ext z; exact ⟨fun hz ↦ ⟨hz, hsame x hx z hz⟩, fun hz ↦ hz.1⟩
    exact ⟨⟨x, hD⟩, isFirstType_not_isSecondType ⟨hC, hne, ⟨x, hD⟩⟩⟩
  · right
    push Not at hsame
    obtain ⟨x₀, hx₀, y₀, hy₀, hneq⟩ := hsame
    have h1_not_mem : (1 : G) ∉ C := fun h1 ↦
      hne ((hC.nClass_eq h1).trans nClass_one_eq_universalVerts)
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ : ∃ a ∈ C, ∃ b ∈ C, orderOf a < orderOf b :=
      (lt_or_gt_of_ne hneq).elim (fun h ↦ ⟨x₀, hx₀, y₀, hy₀, h⟩) (fun h ↦ ⟨y₀, hy₀, x₀, hx₀, h⟩)
    have ha₀_ne1 : a₀ ≠ 1 := fun h ↦ h1_not_mem (h ▸ ha₀)
    have hna₀b₀ : nRel G a₀ b₀ := show b₀ ∈ nClass a₀ from hC.nClass_eq ha₀ ▸ hb₀
    obtain ⟨p, a, _, hp, ha_pos, _, ha₀_ord, _⟩ :=
      same_prime_pow_of_orderOf_lt_of_nRel ha₀_ne1 hna₀b₀ hab₀
    have hall_pow : ∀ z ∈ C, ∃ k : ℕ, 1 ≤ k ∧ orderOf z = p ^ k := fun z hz ↦ by
      have hz1 : z ≠ 1 := fun h ↦ h1_not_mem (h ▸ hz)
      rcases lt_trichotomy (orderOf z) (orderOf a₀) with hlt | heq | hgt
      · have hnz : nRel G z a₀ := show a₀ ∈ nClass z from hC.nClass_eq hz ▸ ha₀
        obtain ⟨q, c, _, hq, hc, _, hzc, haq⟩ := same_prime_pow_of_orderOf_lt_of_nRel hz1 hnz hlt
        exact ⟨c, hc, (prime_pow_eq_prime_pow_iff hq hp (by omega)).mp (haq.symm.trans ha₀_ord)
          |>.1 ▸ hzc⟩
      · exact ⟨a, ha_pos, heq.trans ha₀_ord⟩
      · have hnz : nRel G a₀ z := show z ∈ nClass a₀ from hC.nClass_eq ha₀ ▸ hz
        obtain ⟨q, _, d, hq, _, hcd, haq, hzd⟩ :=
          same_prime_pow_of_orderOf_lt_of_nRel ha₀_ne1 hnz hgt
        exact ⟨d, by omega, (prime_pow_eq_prime_pow_iff hq hp (by omega)).mp
          (haq.symm.trans ha₀_ord) |>.1 ▸ hzd⟩
    let _ : Fintype G := Fintype.ofFinite G
    let S : Finset G := (Set.toFinite C).toFinset
    have hSne : S.Nonempty := ⟨a₀, (Set.Finite.mem_toFinset _).mpr ha₀⟩
    obtain ⟨xmin, hxmin_S, hxmin⟩ := Finset.exists_min_image S orderOf hSne
    obtain ⟨ymax, hymax_S, hymax⟩ := Finset.exists_max_image S orderOf hSne
    have hxminC : xmin ∈ C := (Set.Finite.mem_toFinset _).mp hxmin_S
    have hymaxC : ymax ∈ C := (Set.Finite.mem_toFinset _).mp hymax_S
    have hxmin_le : ∀ z ∈ C, orderOf xmin ≤ orderOf z :=
      fun z hz ↦ hxmin z ((Set.Finite.mem_toFinset _).mpr hz)
    have hymax_ge : ∀ z ∈ C, orderOf z ≤ orderOf ymax :=
      fun z hz ↦ hymax z ((Set.Finite.mem_toFinset _).mpr hz)
    obtain ⟨kmin, hkmin_pos, hxmin_ord⟩ := hall_pow xmin hxminC
    obtain ⟨r, _, hymax_ord⟩ := hall_pow ymax hymaxC
    have hkmin_lt_r : kmin < r := by
      have hmin_lt_max : orderOf xmin < orderOf ymax :=
        lt_of_le_of_lt (hxmin_le a₀ ha₀) (lt_of_lt_of_le hab₀ (hymax_ge b₀ hb₀))
      rw [hxmin_ord, hymax_ord] at hmin_lt_max
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hmin_lt_max
    set s := kmin - 1
    have hs1 : s + 1 = kmin := Nat.sub_add_cancel hkmin_pos
    have hr2 : 2 ≤ r := by omega
    have hs_le : s ≤ r - 2 := by omega
    have hdesc : ∀ y ∈ C, (∀ z ∈ C, orderOf z ≤ orderOf y) →
        orderOf y = p ^ r ∧
        C = {z : G | z ∈ Subgroup.zpowers y ∧ p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r} := by
      intro y hy hy_max
      have hy_ord : orderOf y = p ^ r :=
        (le_antisymm (hymax_ge y hy) (hy_max ymax hymaxC)).trans hymax_ord
      refine ⟨hy_ord, ?_⟩
      ext z
      change z ∈ C ↔ z ∈ Subgroup.zpowers y ∧ p ^ (s + 1) ≤ orderOf z ∧ orderOf z ≤ p ^ r
      refine ⟨fun hz ↦ ⟨?_, hs1 ▸ hxmin_ord ▸ hxmin_le z hz, hy_ord ▸ hy_max z hz⟩,
        fun ⟨hz_in_y, hz_ge, hz_le⟩ ↦ ?_⟩
      · by_cases hzy : z = y
        · rw [hzy]; exact Subgroup.mem_zpowers y
        · have hnzy : nRel G z y := show y ∈ nClass z from hC.nClass_eq hz ▸ hy
          rcases (adj_of_nRel hnzy hzy).2 with hmem | hmem
          · exact hmem
          · have hord_eq : orderOf y = orderOf z :=
              le_antisymm (Nat.le_of_dvd (orderOf_pos z) (orderOf_dvd_of_mem_zpowers hmem))
                (hy_max z hz)
            exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq])) ▸ Subgroup.mem_zpowers z
      · obtain ⟨_, _, hzk⟩ :=
          (Nat.dvd_prime_pow hp).mp (hy_ord ▸ orderOf_dvd_of_mem_zpowers hz_in_y)
        have hz_in_Ny : z ∈ (Group.powerGraph G).closedNeighborSet y := by
          by_cases hzy : z = y
          · rw [hzy]; exact SimpleGraph.self_mem_closedNeighborSet _ y
          · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
              (Or.inr ⟨Ne.symm hzy, Or.inr hz_in_y⟩)
        have hny_x : nRel G y xmin := show xmin ∈ nClass y from hC.nClass_eq hy ▸ hxminC
        have hx_in_z : xmin ∈ Subgroup.zpowers z := by
          have hz_in_Nx : z ∈ (Group.powerGraph G).closedNeighborSet xmin := by
            rw [← (hny_x : (Group.powerGraph G).closedNeighborSet y =
              (Group.powerGraph G).closedNeighborSet xmin)]; exact hz_in_Ny
          rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hz_in_Nx with rfl | hadj
          · exact Subgroup.mem_zpowers z
          · rcases hadj.2 with hxz | hzx
            · exact hxz
            · have hord_eq : orderOf z = orderOf xmin :=
                le_antisymm (Nat.le_of_dvd (orderOf_pos xmin) (orderOf_dvd_of_mem_zpowers hzx))
                  (by rw [hxmin_ord, ← hs1]; exact hz_ge)
              exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzx)
                (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq])) ▸ Subgroup.mem_zpowers xmin
        have hNx_sup_Nz := (closedNeighborSet_subset_iff_mem_zpowers_of_primePow hp
          (hs1 ▸ hxmin_ord) hzk (by rw [hxmin_ord, ← hs1]; exact hz_ge)).mpr hx_in_z
        have hNz_sup_Ny := (closedNeighborSet_subset_iff_mem_zpowers_of_primePow hp hzk hy_ord
          (by rw [hy_ord]; exact hz_le)).mpr hz_in_y
        have hNy_eq_Nx : (Group.powerGraph G).closedNeighborSet y =
            (Group.powerGraph G).closedNeighborSet xmin := hny_x
        rw [← hNy_eq_Nx] at hNx_sup_Nz
        have hny_z : nRel G y z := le_antisymm hNz_sup_Ny hNx_sup_Nz
        rw [hC.nClass_eq hy]; exact hny_z
    obtain ⟨hy_ord, hCeq⟩ := hdesc ymax hymaxC hymax_ge
    have h2 : IsSecondTypeWith C p r s := ⟨hC, hp, hr2, hs_le, ymax, hymaxC, hy_ord, hCeq⟩
    exact ⟨h2.not_isDiamondClass, p, r, s, hp, hr2, hs_le, ⟨ymax, hymaxC, hymax_ge⟩, hdesc⟩

/-- **Proposition (`\label{propC_y}`, `◇`-splitting remark)**: a second-type `N`-class `C` with
parameters `(p, r, s)` partitions into `r - s ≥ 2` `◇`-classes of orders `p ^ (s + 1), ..., p ^ r`.
-/
theorem propC_y_diamondClasses [Finite G] {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) :
    2 ≤ r - s ∧ Nat.card {D : Set G | IsDiamondClass D ∧ D ⊆ C} = r - s ∧
      (orderOf '' C) = (fun k : ℕ ↦ p ^ k) '' Set.Icc (s + 1) r := by
  have ⟨hN, hp, hr, hs, y, _, hy_ord, hCeq⟩ := hC
  have hord_img : orderOf '' C = (fun k : ℕ ↦ p ^ k) '' Set.Icc (s + 1) r := by
    ext m
    simp only [Set.mem_image, Set.mem_Icc]
    refine ⟨fun ⟨z, hz, hzm⟩ ↦ ?_, fun ⟨k, ⟨hk1, hk2⟩, hkm⟩ ↦ ?_⟩
    · obtain ⟨k, hk1, hk2, hzk⟩ := hC.orderOf_eq_pow_of_mem hz
      exact ⟨k, ⟨hk1, hk2⟩, hzk.symm.trans hzm⟩
    · obtain ⟨⟨z, hz⟩, hz_ord⟩ := exists_orderOf_eq_of_isCyclic (G := Subgroup.zpowers y)
        (d := p ^ k) ((Nat.card_zpowers y).trans hy_ord ▸ Nat.pow_dvd_pow p hk2)
      have hz_ord' : orderOf z = p ^ k := by simpa using hz_ord
      exact ⟨z, hCeq.symm ▸ ⟨hz, hz_ord' ▸ Nat.pow_le_pow_right hp.pos hk1,
        hz_ord' ▸ Nat.pow_le_pow_right hp.pos hk2⟩, hz_ord'.trans hkm⟩
  have hI_card : Nat.card (Set.Icc (s + 1) r) = r - s := by
    rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hex : ∀ k ∈ Set.Icc (s + 1) r, ∃ z ∈ C, orderOf z = p ^ k := fun k hk ↦
    show p ^ k ∈ orderOf '' C from hord_img ▸ ⟨k, hk, rfl⟩
  have hdia_eq : ∀ {z : G}, z ∈ C → {w ∈ C | orderOf w = orderOf z} = diamondClass z := by
    intro z hz
    rw [← nClass_inter_sameOrderClass_eq_diamondClass (nRel_refl z), ← hN.nClass_eq hz]
    ext w
    change (w ∈ C ∧ orderOf w = orderOf z) ↔ (w ∈ C ∧ w ∈ sameOrderClass z)
    rw [mem_sameOrderClass_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  let g : Set.Icc (s + 1) r → {D : Set G | IsDiamondClass D ∧ D ⊆ C} := fun ⟨k, hk⟩ ↦
    ⟨{w ∈ C | orderOf w = p ^ k}, by
      obtain ⟨z, hzC, hz_ord⟩ := hex k hk
      exact ⟨⟨z, by rw [← hz_ord, hdia_eq hzC]⟩, fun _ hw ↦ hw.1⟩⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hgeq
    obtain ⟨z, hzC, hz_ord⟩ := hex k₁ hk₁
    have hset : {w ∈ C | orderOf w = p ^ k₁} = {w ∈ C | orderOf w = p ^ k₂} :=
      congrArg Subtype.val hgeq
    have hz_in : z ∈ {w ∈ C | orderOf w = p ^ k₁} := ⟨hzC, hz_ord⟩
    rw [hset] at hz_in
    exact Subtype.ext (Nat.pow_right_injective hp.two_le (hz_ord.symm.trans hz_in.2))
  have hg_surj : Function.Surjective g := by
    rintro ⟨D, ⟨x, rfl⟩, hDC⟩
    have hxC : x ∈ C := hDC (diamondRel_refl x)
    obtain ⟨k, hk1, hk2, hxk⟩ := hC.orderOf_eq_pow_of_mem hxC
    refine ⟨⟨k, Set.mem_Icc.mpr ⟨hk1, hk2⟩⟩, Subtype.ext ?_⟩
    dsimp only [g]
    rw [← hxk, hdia_eq hxC]
  exact ⟨by omega, (Nat.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)).symm.trans hI_card,
    hord_img⟩

/-- **Section 3.2 Trichotomy**: every `N`-class `C` of a finite group `G` is either of the first
type, of the second type, or equal to `(Group.powerGraph G).universalVerts`. -/
theorem nClass_trichotomy [Finite G] {C : Set G} (hC : IsNClass C) :
    IsFirstType C ∨ IsSecondType C ∨ C = (Group.powerGraph G).universalVerts := by
  by_cases hstar : C = (Group.powerGraph G).universalVerts
  · exact Or.inr (Or.inr hstar)
  · rcases propC_y hC hstar with ⟨hD, _⟩ | ⟨_, p, r, s, hp, hr, hs, ⟨y, hyC, hym⟩, hdesc⟩
    · exact Or.inl ⟨hC, hstar, hD⟩
    · obtain ⟨hy_ord, hCeq⟩ := hdesc y hyC hym
      exact Or.inr (Or.inl ⟨p, r, s, hC, hp, hr, hs, y, hyC, hy_ord, hCeq⟩)

/-- **Section 3.2 Remark**: if `C` is of the first or second type, then `C ⊆ ⟨y⟩` for some `y ∈ C`.
-/
theorem subset_zpowers_of_isFirstType_or_isSecondType {C : Set G}
    (hC : IsFirstType C ∨ IsSecondType C) :
    ∃ y ∈ C, C ⊆ (Subgroup.zpowers y : Set G) := by
  rcases hC with h1 | ⟨_, _, _, _, _, _, _, y, hyC, _, hCeq⟩
  · obtain ⟨y, hyC⟩ := h1.1.nonempty
    exact ⟨y, hyC, (isFirstType_eq_nClass_and_diamondClass h1 hyC).2 ▸ diamondClass_subset_zpowers⟩
  · exact ⟨y, hyC, fun _ hz ↦ (hCeq ▸ hz).1⟩

end NClassTypes

/-! ### 3. The Closure Operator `closureN` -/

section ClosureOperator

variable {V G : Type*} [Group G]

/-- Common closed neighborhood `N[X] := ⋂ x ∈ X, Γ.closedNeighborSet x` in a simple graph `Γ`. -/
def commonClosedNeighborSet (Γ : SimpleGraph V) (X : Set V) : Set V :=
  ⋂ x ∈ X, Γ.closedNeighborSet x

/-- Membership characterization for `commonClosedNeighborSet`. -/
@[simp]
theorem mem_commonClosedNeighborSet_iff {Γ : SimpleGraph V} {X : Set V} {y : V} :
    y ∈ commonClosedNeighborSet Γ X ↔ ∀ x ∈ X, y ∈ Γ.closedNeighborSet x := by
  simp [commonClosedNeighborSet]

/-- The closure operator `\hat{X} := N[N[X]]` in `Group.powerGraph G`. -/
def closureN (X : Set G) : Set G :=
  commonClosedNeighborSet (Group.powerGraph G) (commonClosedNeighborSet (Group.powerGraph G) X)

/-- Definitional expansion of `closureN`. -/
lemma closureN_def (X : Set G) :
    closureN X =
      commonClosedNeighborSet (Group.powerGraph G)
        (commonClosedNeighborSet (Group.powerGraph G) X) :=
  rfl

/-- Membership characterization for `closureN`. -/
theorem mem_closureN_iff {X : Set G} {y : G} :
    y ∈ closureN X ↔ ∀ z ∈ commonClosedNeighborSet (Group.powerGraph G) X,
      y ∈ (Group.powerGraph G).closedNeighborSet z :=
  mem_commonClosedNeighborSet_iff

/-- **Lemma (`\label{operatoreChiusura}` i)**: `commonClosedNeighborSet Γ` is antitone. -/
theorem commonClosedNeighborSet_antitone {Γ : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B) :
    commonClosedNeighborSet Γ B ⊆ commonClosedNeighborSet Γ A := fun _ hy ↦
  mem_commonClosedNeighborSet_iff.mpr fun x hx ↦ mem_commonClosedNeighborSet_iff.mp hy x (hAB hx)

/-- Monotonicity of `closureN`. -/
theorem closureN_mono {A B : Set G} (hAB : A ⊆ B) : closureN A ⊆ closureN B :=
  commonClosedNeighborSet_antitone (commonClosedNeighborSet_antitone hAB)

/-- **Lemma (`\label{operatoreChiusura}` ii, first part)**: `X ⊆ closureN X`. -/
theorem subset_closureN (X : Set G) : X ⊆ closureN X := fun y hy ↦
  mem_closureN_iff.mpr fun z hz ↦ by
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp
        (mem_commonClosedNeighborSet_iff.mp hz y hy) with hzy | hadj
    · rw [hzy]; exact SimpleGraph.self_mem_closedNeighborSet _ y
    · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj.symm)

/-- **Lemma (`\label{operatoreChiusura}` ii, second part)**: `universalVerts ⊆ closureN X`. -/
theorem universalVerts_subset_closureN (X : Set G) :
    (Group.powerGraph G).universalVerts ⊆ closureN X := fun s hs ↦
  mem_closureN_iff.mpr fun z _ ↦ by
    by_cases hzs : z = s
    · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inl hzs.symm)
    · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
        (Or.inr ((mem_universalVerts_iff.mp hs z (Ne.symm hzs)).symm))

/-- The identity `1` belongs to `closureN X` for every `X ⊆ G`. -/
theorem one_mem_closureN (X : Set G) : (1 : G) ∈ closureN X :=
  universalVerts_subset_closureN X (nClass_one_eq_universalVerts (G := G) ▸ nRel_refl (1 : G))

/-- **Lemma (`\label{operatoreChiusura}` iii, first part)**: for an `N`-class `C` and `y ∈ C`,
`N[C] = N[y]`. -/
theorem commonClosedNeighborSet_nClass_eq {C : Set G} (hC : IsNClass C) {y : G} (hy : y ∈ C) :
    commonClosedNeighborSet (Group.powerGraph G) C = (Group.powerGraph G).closedNeighborSet y := by
  ext z
  simp only [mem_commonClosedNeighborSet_iff]
  refine ⟨fun h ↦ h y hy, fun hz x hx ↦ ?_⟩
  rw [hC.nClass_eq hy] at hx
  exact (hx : nRel G y x) ▸ hz

/-- **Lemma (`\label{operatoreChiusura}` iii, second part)**: `\hat{C} = ⋂ z ∈ N[y], N[z]`. -/
theorem closureN_nClass_eq_iInter {C : Set G} (hC : IsNClass C) {y : G} (hy : y ∈ C) :
    closureN C =
      ⋂ z ∈ (Group.powerGraph G).closedNeighborSet y,
        (Group.powerGraph G).closedNeighborSet z := by
  rw [closureN, commonClosedNeighborSet_nClass_eq hC hy, commonClosedNeighborSet]

/-- **Lemma (`\label{operatoreChiusura}` iii, third part)**: `\hat{C} ⊆ N[y]`. -/
theorem closureN_nClass_subset {C : Set G} (hC : IsNClass C) {y : G} (hy : y ∈ C) :
    closureN C ⊆ (Group.powerGraph G).closedNeighborSet y := fun _ hz ↦
  (mem_closureN_iff.mp hz) y
    ((commonClosedNeighborSet_nClass_eq hC hy).symm ▸
      SimpleGraph.self_mem_closedNeighborSet _ y)

/-- **Lemma (`\label{operatoreChiusura}` iv, saturation)**: `closureN X` is saturated under `N`. -/
theorem nClass_subset_closureN_of_mem {X : Set G} {x : G} (hx : x ∈ closureN X) :
    nClass x ⊆ closureN X := fun z hz ↦ mem_closureN_iff.mpr fun y hy ↦ by
  have hyx : y ∈ (Group.powerGraph G).closedNeighborSet x := by
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp
        ((mem_closureN_iff.mp hx) y hy) with hxy | hadj
    · rw [hxy]; exact SimpleGraph.self_mem_closedNeighborSet _ y
    · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj.symm)
  have hyz : y ∈ (Group.powerGraph G).closedNeighborSet z := by
    rw [← (hz : nRel G x z)]; exact hyx
  rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hyz with hyz' | hadj
  · rw [hyz']; exact SimpleGraph.self_mem_closedNeighborSet _ z
  · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj.symm)

/-- **Lemma (`\label{operatoreChiusura}` iv)**: `closureN C` is a union of `N`-classes. -/
theorem closureN_eq_biUnion_nClass (C : Set G) :
    closureN C = ⋃ x ∈ closureN C, nClass x := by
  ext z
  simp only [Set.mem_iUnion₂, mem_nClass_iff]
  exact ⟨fun hz ↦ ⟨z, hz, nRel_refl z⟩, fun ⟨_, hx, hxz⟩ ↦ nClass_subset_closureN_of_mem hx hxz⟩

/-- Corollary of `\label{operatoreChiusura}` iv: `closureN C` is a union of `◇`-classes. -/
theorem diamondClass_subset_closureN_of_mem {C : Set G} {x : G} (hx : x ∈ closureN C) :
    diamondClass x ⊆ closureN C := fun _ hz ↦
  nClass_subset_closureN_of_mem hx (diamondRel_le_nRel hz)

end ClosureOperator

/-! ### 4. Cardinality and Closure Characterizations -/

section Characterizations

variable {G : Type*} [Group G]

private lemma closureN_eq_insert_one_of_diamondClass_of_not_isPrimePow [Finite G]
    {C : Set G} (hC : IsNClass C) {y : G} (hy : y ∈ C) (hCy : C = diamondClass y)
    (hy_npp : ¬ IsPrimePow (orderOf y))
    (hsub : closureN C ⊆ (Subgroup.zpowers y : Set G)) :
    closureN C = insert 1 C := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.insert_subset_iff.mpr ⟨one_mem_closureN C, subset_closureN C⟩)
  by_contra hx_not
  have hx1 : x ≠ 1 := fun h ↦ hx_not (Set.mem_insert_iff.mpr (Or.inl h))
  have hxC : x ∉ C := fun h ↦ hx_not (Set.mem_insert_iff.mpr (Or.inr h))
  have hx_zpow : x ∈ Subgroup.zpowers y := hsub hx
  let H := Subgroup.zpowers y
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers y
  have hH_npp : ¬ IsPrimePow (Nat.card H) := by rwa [Nat.card_zpowers]
  let x' : H := ⟨x, hx_zpow⟩
  have hx'_ngen : Subgroup.zpowers x' ≠ ⊤ := fun htop ↦ hxC <| by
    rw [hCy, mem_diamondClass_iff, diamondRel_iff_zpowers_eq]
    ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ Subgroup.zpowers_le.mpr hx_zpow hu⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨u, hu⟩ : H))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  obtain ⟨w', hxw', hnot_adj⟩ := exists_not_powerGraph_adj_of_isCyclic_of_not_isPrimePow
    hH_npp (fun h ↦ hx1 (congrArg Subtype.val h)) hx'_ngen
  have hw_Ny : w'.1 ∈ (Group.powerGraph G).closedNeighborSet y := by
    by_cases hwy : w'.1 = y
    · rw [hwy]; exact SimpleGraph.self_mem_closedNeighborSet _ y
    · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr ⟨Ne.symm hwy, Or.inr w'.2⟩)
  have hx_nNw : x ∉ (Group.powerGraph G).closedNeighborSet w'.1 := fun hmem ↦ by
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hmem with rfl | hadj
    · exact hxw' rfl
    · apply hnot_adj
      rw [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj]
      exact hadj.symm
  rw [closureN_nClass_eq_iInter hC hy, Set.mem_iInter₂] at hx
  exact hx_nNw (hx w'.1 hw_Ny)

/-- **Lemma**: if `C` is a second-type `N`-class with
parameters `(p, r, s)` and `y ∈ C` has order `p ^ r`, then `Nat.card C = p ^ r - p ^ s`,
`closureN C = (Subgroup.zpowers y : Set G)`, and `Nat.card (closureN C) = p ^ r`. -/
theorem secondType_card_and_closureN [Finite G] {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) {y : G} (hy : y ∈ C) (hy_ord : orderOf y = p ^ r) :
    Nat.card C = p ^ r - p ^ s ∧
      closureN C = (Subgroup.zpowers y : Set G) ∧
      Nat.card (closureN C) = p ^ r := by
  have hN : IsNClass C := hC.1
  have hCeq := hC.eq_setOf_of_orderOf_eq hy hy_ord
  have ⟨_, hp, hr, hs, _⟩ := hC
  let Y : Set G := (Subgroup.zpowers y : Set G)
  have hY_card : Nat.card Y = p ^ r := by rw [SetLike.coe_sort_coe, Nat.card_zpowers, hy_ord]
  let L : Set G := {z : G | z ∈ Subgroup.zpowers y ∧ orderOf z ≤ p ^ s}
  have hL_card : Nat.card L = p ^ s := by
    obtain ⟨⟨w, hw⟩, hw_ord⟩ := exists_orderOf_eq_of_isCyclic (G := Subgroup.zpowers y)
      (d := p ^ s) ((Nat.card_zpowers y).trans hy_ord ▸ Nat.pow_dvd_pow p (by omega))
    have hw_ord' : orderOf w = p ^ s := by simpa using hw_ord
    have hL_eq : L = (Subgroup.zpowers w : Set G) := by
      ext z
      refine ⟨fun ⟨hzY, hz_le⟩ ↦ ?_, fun hzw ↦ ⟨(Subgroup.zpowers_le.mpr hw) hzw, ?_⟩⟩
      · obtain ⟨k, _, hzk⟩ := (Nat.dvd_prime_pow hp).mp (hy_ord ▸ orderOf_dvd_of_mem_zpowers hzY)
        have hk_le : k ≤ s := by
          by_contra hgt; have := Nat.pow_lt_pow_right hp.one_lt (by omega : s < k); omega
        exact mem_zpowers_of_orderOf_dvd_of_mem_zpowers hzY hw
          (hzk ▸ hw_ord' ▸ Nat.pow_dvd_pow p hk_le)
      · exact Nat.le_of_dvd (pow_pos hp.pos s) (hw_ord' ▸ orderOf_dvd_of_mem_zpowers hzw)
    rw [hL_eq, SetLike.coe_sort_coe, Nat.card_zpowers, hw_ord']
  have hC_sub_Y : C ⊆ Y := fun _ hz ↦ (hCeq ▸ hz).1
  have hdisj : Disjoint C L := Set.disjoint_left.mpr fun _ hzC hzL ↦ by
    have h1 := (hCeq ▸ hzC).2.1; have h2 : orderOf _ ≤ p ^ s := hzL.2
    have := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one s); omega
  have hunion : C ∪ L = Y := by
    ext z; simp only [Set.mem_union]
    refine ⟨fun hz ↦ hz.elim (fun h ↦ hC_sub_Y h) (fun h ↦ h.1), fun hzY ↦ ?_⟩
    obtain ⟨k, hk_le, hzk⟩ := (Nat.dvd_prime_pow hp).mp (hy_ord ▸ orderOf_dvd_of_mem_zpowers hzY)
    by_cases hks : k ≤ s
    · right; exact ⟨hzY, hzk ▸ Nat.pow_le_pow_right hp.pos hks⟩
    · left; exact hCeq.symm ▸ ⟨hzY, hzk ▸ Nat.pow_le_pow_right hp.pos (by omega),
        hzk ▸ Nat.pow_le_pow_right hp.pos hk_le⟩
  have hcardC : Nat.card C = p ^ r - p ^ s := by
    have hunion' := Nat.card_coe_set_eq (C ∪ L) ▸
      Set.ncard_union_eq hdisj (Set.toFinite C) (Set.toFinite L)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hunion] at hunion'
    omega
  have hY_sub_closure : Y ⊆ closureN C := by
    have hNC_sub : commonClosedNeighborSet (Group.powerGraph G) C ⊆
        commonClosedNeighborSet (Group.powerGraph G) Y := by
      rw [commonClosedNeighborSet_nClass_eq hN hy]
      intro z hz
      rw [mem_commonClosedNeighborSet_iff]
      intro a ha
      dsimp only [Y, SetLike.mem_coe] at ha
      obtain ⟨k, hk_le, hak⟩ := (Nat.dvd_prime_pow hp).mp (hy_ord ▸ orderOf_dvd_of_mem_zpowers ha)
      exact (closedNeighborSet_subset_iff_mem_zpowers_of_primePow hp hak hy_ord
        (by rw [hak, hy_ord]; exact Nat.pow_le_pow_right hp.pos hk_le)).mpr ha hz
    exact (subset_closureN Y).trans (commonClosedNeighborSet_antitone hNC_sub)
  have hclosure_eq : closureN C = Y := by
    refine Set.Subset.antisymm (fun u hu ↦ ?_) hY_sub_closure
    by_contra huY
    have hy_in_u : y ∈ Subgroup.zpowers u := by
      rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp
          (closureN_nClass_subset hN hy hu) with rfl | hadj
      · exact (huY (Subgroup.mem_zpowers u)).elim
      · exact hadj.2.elim id fun hmem ↦ (huY hmem).elim
    by_cases hupp : ∃ k : ℕ, orderOf u = p ^ k
    · obtain ⟨k, hku⟩ := hupp
      have hNu_sub : (Group.powerGraph G).closedNeighborSet u ⊆
          (Group.powerGraph G).closedNeighborSet y :=
        (closedNeighborSet_subset_iff_mem_zpowers_of_primePow hp hy_ord hku
          (Nat.le_of_dvd (orderOf_pos u) (orderOf_dvd_of_mem_zpowers hy_in_u))).mpr hy_in_u
      have hNu_ne : (Group.powerGraph G).closedNeighborSet u ≠
          (Group.powerGraph G).closedNeighborSet y := fun heq ↦
        huY (hC_sub_Y (by rw [hN.nClass_eq hy, mem_nClass_iff, nRel_def]; exact heq.symm))
      obtain ⟨w, hw_Ny, hw_nNu⟩ := Set.exists_of_ssubset (ssubset_of_subset_of_ne hNu_sub hNu_ne)
      rw [closureN_nClass_eq_iInter hN hy, Set.mem_iInter₂] at hu
      exact hw_nNu <| by
        rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp (hu w hw_Ny) with hwu | hadj
        · rw [hwu]; exact SimpleGraph.self_mem_closedNeighborSet _ _
        · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj.symm)
    · have hord_u_pos : 0 < orderOf u := orderOf_pos u
      have hpr_dvd : p ^ r ∣ orderOf u := hy_ord ▸ orderOf_dvd_of_mem_zpowers hy_in_u
      set e := (orderOf u).factorization p
      have he_ge : r ≤ e := by
        simpa [hp.factorization_pow] using Finsupp.le_def.mp
          ((Nat.factorization_le_iff_dvd (pow_ne_zero r hp.ne_zero) hord_u_pos.ne').mpr hpr_dvd) p
      set t := e - r; set m := orderOf u / p ^ e
      have hord_u_eq : orderOf u = p ^ (r + t) * m := by
        rw [Nat.add_sub_of_le he_ge]
        exact (Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf u) p)).symm
      have hm_not_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hord_u_pos.ne'
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, mul_zero] at hord_u_eq; exact hord_u_pos.ne' hord_u_eq
      have hm_ge2 : 2 ≤ m := by
        by_contra hm1; have : m = 1 := by omega
        rw [this, mul_one] at hord_u_eq; exact hupp ⟨r + t, hord_u_eq⟩
      let v : G := u ^ (p ^ t * m); let w : G := u ^ (p ^ (t + 1))
      have hv_ord : orderOf v = p ^ r := by
        have hdvd_v : p ^ t * m ∣ orderOf u := by
          rw [hord_u_eq, pow_add, mul_assoc]; exact dvd_mul_left _ _
        rw [orderOf_pow, Nat.gcd_eq_right hdvd_v, hord_u_eq, pow_add, mul_assoc,
          Nat.mul_div_cancel _ (mul_pos (pow_pos hp.pos t) hm_pos)]
      have hzv_eq : Subgroup.zpowers y = Subgroup.zpowers v :=
        zpowers_eq_of_mem_zpowers_of_orderOf_eq hy_in_u
          (Subgroup.npow_mem_zpowers u (p ^ t * m)) (hy_ord.trans hv_ord.symm)
      have hw_ord : orderOf w = p ^ (r - 1) * m := by
        have hpt1_dvd : p ^ (t + 1) ∣ orderOf u := by
          rw [hord_u_eq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) m
        rw [orderOf_pow, Nat.gcd_eq_right hpt1_dvd, hord_u_eq,
          show r + t = (r - 1) + (t + 1) by omega, pow_add, mul_assoc,
          mul_comm (p ^ (t + 1)) m, ← mul_assoc, Nat.mul_div_cancel _ (pow_pos hp.pos (t + 1))]
      have hyp_in_w : y ^ p ∈ Subgroup.zpowers w := by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzv_eq ▸ Subgroup.mem_zpowers y)
        refine Subgroup.mem_zpowers_iff.mpr ⟨(m : ℤ) * k, ?_⟩
        rw [← hk]
        have hv_z : v = u ^ ((p ^ t * m : ℕ) : ℤ) := (zpow_natCast u (p ^ t * m)).symm
        have hw_z : w = u ^ ((p ^ (t + 1) : ℕ) : ℤ) := (zpow_natCast u (p ^ (t + 1))).symm
        rw [hv_z, hw_z, ← zpow_natCast (_ ^ k) p, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        congr 1; rw [pow_succ]; push_cast; ring
      have hyp_ord : orderOf (y ^ p) = p ^ (r - 1) := by
        rw [orderOf_pow, hy_ord, Nat.gcd_eq_right (dvd_pow_self p (by omega)),
          ← Nat.pow_sub_mul_pow p (by omega : 1 ≤ r), pow_one, Nat.mul_div_cancel _ hp.pos]
      have hyp_mem : y ^ p ∈ C := hCeq.symm ▸ ⟨Subgroup.npow_mem_zpowers y p,
        hyp_ord ▸ Nat.pow_le_pow_right hp.pos (by omega),
        hyp_ord ▸ Nat.pow_le_pow_right hp.pos (by omega)⟩
      have hNy_eq : nRel G y (y ^ p) := show y ^ p ∈ nClass y from hN.nClass_eq hy ▸ hyp_mem
      have hw_ne_yp : w ≠ y ^ p := fun h ↦ by
        have h1 := congrArg orderOf h
        rw [hw_ord, hyp_ord] at h1
        have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (r - 1)) (h1.trans (mul_one _).symm)
        omega
      have hw_in_Ny : w ∈ (Group.powerGraph G).closedNeighborSet y := by
        rw [show (Group.powerGraph G).closedNeighborSet y =
          (Group.powerGraph G).closedNeighborSet (y ^ p) from hNy_eq,
          SimpleGraph.mem_closedNeighborSet]
        exact Or.inr ⟨hw_ne_yp.symm, Or.inl hyp_in_w⟩
      have hdiv_or : orderOf w ∣ orderOf y ∨ orderOf y ∣ orderOf w := by
        rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hw_in_Ny with rfl | hadj
        · exact Or.inl dvd_rfl
        · exact hadj.2.elim (fun h ↦ Or.inr (orderOf_dvd_of_mem_zpowers h))
            (fun h ↦ Or.inl (orderOf_dvd_of_mem_zpowers h))
      rw [hw_ord, hy_ord] at hdiv_or
      rcases hdiv_or with h1 | h2
      · have hcop : Nat.Coprime m (p ^ r) :=
          (hp.coprime_iff_not_dvd.mpr hm_not_dvd).symm.pow_right r
        have := Nat.le_of_dvd zero_lt_one
          (hcop ▸ Nat.dvd_gcd dvd_rfl ((dvd_mul_left m (p ^ (r - 1))).trans h1))
        omega
      · rw [show p ^ r = p ^ (r - 1) * p by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]] at h2
        exact hm_not_dvd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (r - 1))).mp h2)
  exact ⟨hcardC, hclosure_eq, by rw [hclosure_eq, hY_card]⟩

/-- **Corollary of `\label{CarachetisationN-classes_1}`**: for `IsSecondTypeWith C p r s`,
`Nat.card C = p ^ r - p ^ s` and `Nat.card (closureN C) = p ^ r`. -/
theorem IsSecondTypeWith.card_eq [Finite G] {C : Set G} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) :
    Nat.card C = p ^ r - p ^ s ∧ Nat.card (closureN C) = p ^ r := by
  have ⟨_, _, _, _, y, hy, hy_ord, _⟩ := hC
  have h := secondType_card_and_closureN hC hy hy_ord
  exact ⟨h.1, h.2.2⟩

/-- **Claim 1 of `\label{CarachetisationN-classes_2}`**: if `C` is a
first-type `N`-class with `Nat.card (closureN C) < 2 * Nat.card C` and `y ∈ C`, then
`closureN C \ diamondClass y` contains no element of order `≥ orderOf y`. -/
theorem claim1_1 [Finite G] {C : Set G} (hC : IsFirstType C) {y : G} (hy : y ∈ C)
    (hlt : Nat.card (closureN C) < 2 * Nat.card C) {x : G}
    (hx : x ∈ closureN C \ diamondClass y) : orderOf x < orderOf y := by
  by_contra hle
  have hxy_ord : orderOf y ≤ orderOf x := Nat.le_of_not_lt hle
  have hx_hat : x ∈ closureN C := hx.1
  have hx_ndia : x ∉ diamondClass y := hx.2
  have hy_in_x : y ∈ Subgroup.zpowers x := by
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp
        (closureN_nClass_subset hC.1 hy hx_hat) with hxy | hadj
    · exact (hx_ndia (hxy ▸ diamondRel_refl y)).elim
    · rcases hadj.2 with hmem | hmem
      · exact hmem
      · have hord_eq : orderOf x = orderOf y :=
          le_antisymm (Nat.le_of_dvd (orderOf_pos y) (orderOf_dvd_of_mem_zpowers hmem)) hxy_ord
        have hzp := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq])
        exact (hx_ndia (diamondRel_iff_zpowers_eq.mpr hzp.symm)).elim
  have hC_dia : C = diamondClass y := (isFirstType_eq_nClass_and_diamondClass hC hy).2
  have hcard_le : Nat.card C ≤ Nat.card (diamondClass x) := by
    rw [hC_dia, card_diamondClass_eq_totient, card_diamondClass_eq_totient]
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (orderOf_pos x))
      (totient_dvd_and_eq_iff_of_dvd (orderOf_pos y) (orderOf_pos x)
        (orderOf_dvd_of_mem_zpowers hy_in_x)).1
  have hdisj : Disjoint C (diamondClass x) := Set.disjoint_left.mpr fun z hzC hzDx ↦ by
    rw [hC_dia] at hzC; exact hx_ndia (diamondRel_trans hzC (diamondRel_symm hzDx))
  have hun := Set.ncard_union_eq hdisj (Set.toFinite C) (Set.toFinite (diamondClass x))
  have hle_un := Set.ncard_le_ncard
    (Set.union_subset (subset_closureN C) (diamondClass_subset_closureN_of_mem hx_hat))
    (Set.toFinite (closureN C))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hun
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hle_un
  omega

/-- **Lemma**: if `C` is a first-type `N`-class with
`Nat.card (closureN C) = p ^ r` and `Nat.card C = p ^ r - p ^ s` (`p` prime, `2 ≤ r`, `s ≤ r - 2`),
then `closureN C = insert 1 C`, `s = 0`, and every `y ∈ C` satisfies `C = diamondClass y`,
`¬ IsPrimePow (orderOf y)`, and `Nat.totient (orderOf y) = p ^ r - 1`. -/
theorem firstType_of_primePow_closure [Finite G] {C : Set G} {p r s : ℕ}
    (hC : IsFirstType C) (hp : p.Prime) (hr : 2 ≤ r) (hs : s ≤ r - 2)
    (hhat : Nat.card (closureN C) = p ^ r) (hcard : Nat.card C = p ^ r - p ^ s) :
    closureN C = insert 1 C ∧ s = 0 ∧
      ∀ y ∈ C, C = diamondClass y ∧ ¬ IsPrimePow (orderOf y) ∧
        Nat.totient (orderOf y) = p ^ r - 1 := by
  have hps_le : p ^ s ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
  have hlt2 : Nat.card (closureN C) < 2 * Nat.card C := by
    have h2p : 2 < p ^ (r - s) := calc 2 < 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ (r - s) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2lt : 2 * p ^ s < p ^ r := by
      calc 2 * p ^ s < p ^ (r - s) * p ^ s := Nat.mul_lt_mul_of_pos_right h2p (pow_pos hp.pos s)
        _ = p ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    omega
  have h1_not_mem : (1 : G) ∉ C := fun h1 ↦
    hC.2.1 ((hC.1.nClass_eq h1).trans nClass_one_eq_universalVerts)
  have hall_y : ∀ y ∈ C, closureN C = insert 1 C ∧ s = 0 ∧
      C = diamondClass y ∧ ¬ IsPrimePow (orderOf y) ∧ Nat.totient (orderOf y) = p ^ r - 1 := by
    intro y hy
    have hCy : C = diamondClass y := (isFirstType_eq_nClass_and_diamondClass hC hy).2
    have hsub_zpow : closureN C ⊆ (Subgroup.zpowers y : Set G) := fun x hx ↦ by
      by_cases hxD : x ∈ diamondClass y
      · exact diamondClass_subset_zpowers hxD
      · have hord_lt := claim1_1 hC hy hlt2 ⟨hx, hxD⟩
        rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp
            (closureN_nClass_subset hC.1 hy hx) with hxy | hadj
        · rw [hxy]; exact Subgroup.mem_zpowers y
        · rcases hadj.2 with hmem | hmem
          · have := Nat.le_of_dvd (orderOf_pos x) (orderOf_dvd_of_mem_zpowers hmem); omega
          · exact hmem
    by_cases hy_pp : IsPrimePow (orderOf y)
    · exfalso
      have hclosure_eq : closureN C = (Subgroup.zpowers y : Set G) := by
        refine Set.Subset.antisymm hsub_zpow (fun a ha ↦ ?_)
        rw [closureN_nClass_eq_iInter hC.1 hy, Set.mem_iInter₂]
        intro z hz
        rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hz with rfl | hadj
        · by_cases haz : a = z
          · rw [haz]; exact SimpleGraph.self_mem_closedNeighborSet _ z
          · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr ⟨Ne.symm haz, Or.inr ha⟩)
        · rcases hadj.2 with hmem | hmem
          · by_cases haz : a = z
            · rw [haz]; exact SimpleGraph.self_mem_closedNeighborSet _ z
            · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
                (Or.inr ⟨Ne.symm haz, Or.inr ((Subgroup.zpowers_le.mpr hmem) ha)⟩)
          · have hH_top : Group.powerGraph (Subgroup.zpowers y) = ⊤ :=
              Group.powerGraph_eq_top_iff.mpr
                ⟨Subgroup.isCyclic_zpowers y, Or.inr (by rwa [Nat.card_zpowers])⟩
            by_cases haz : a = z
            · rw [haz]; exact SimpleGraph.self_mem_closedNeighborSet _ z
            · have htop_adj : (Group.powerGraph (Subgroup.zpowers y)).Adj ⟨z, hmem⟩ ⟨a, ha⟩ := by
                rw [hH_top]; exact fun h ↦ haz (congrArg Subtype.val h).symm
              rw [← powerGraph_induce_subgroup G (Subgroup.zpowers y),
                SimpleGraph.induce_adj] at htop_adj
              exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr htop_adj)
      have hord_eq : p ^ r = orderOf y := by
        rw [← hhat, hclosure_eq, SetLike.coe_sort_coe, Nat.card_zpowers]
      have hcard_phi : Nat.card C = Nat.totient (p ^ r) := by
        rw [hCy, card_diamondClass_eq_totient, hord_eq]
      rw [hcard, Nat.totient_prime_pow hp (by omega), Nat.mul_sub_left_distrib, mul_one,
        ← pow_succ, Nat.sub_add_cancel (by omega)] at hcard_phi
      have hps_lt : p ^ s < p ^ (r - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      have hpr1_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    · have hclosure_eq := closureN_eq_insert_one_of_diamondClass_of_not_isPrimePow
        hC.1 hy hCy hy_pp hsub_zpow
      have hcard_ins : Nat.card (closureN C) = Nat.card C + 1 := by
        rw [hclosure_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1_not_mem,
          ← Nat.card_coe_set_eq]
      have hps_eq1 : p ^ s = 1 := by omega
      have hs0 : s = 0 := by
        by_contra hs_ne; have : 1 < p ^ s := Nat.one_lt_pow hs_ne hp.one_lt; omega
      have hphi_eq : Nat.totient (orderOf y) = p ^ r - 1 := by
        rw [← card_diamondClass_eq_totient, ← hCy, hcard, hs0, pow_zero]
      exact ⟨hclosure_eq, hs0, hCy, hy_pp, hphi_eq⟩
  obtain ⟨y₀, hy₀⟩ := hC.1.nonempty
  obtain ⟨h1, h2, _⟩ := hall_y y₀ hy₀
  exact ⟨h1, h2, fun y hy ↦ (hall_y y hy).2.2⟩

end Characterizations

/-! ### 5. Critical Classes and First-Type Recognition -/

section CriticalClasses

variable {G : Type*} [Group G]

/-- **Definition (Ch 3.2)**: an `N`-class `C` distinct from `(Group.powerGraph G).universalVerts`
is a *critical class* with parameters `(p, r)` if `closureN C = insert 1 C`, `p` is prime, `2 ≤ r`,
and `Nat.card (closureN C) = p ^ r`. (The non-star requirement `C ≠ universalVerts` matches the
recognition scope in Ch 3.2 before the definition.) -/
def IsCriticalClassWith (C : Set G) (p r : ℕ) : Prop :=
  IsNClass C ∧ C ≠ (Group.powerGraph G).universalVerts ∧ closureN C = insert 1 C ∧
    p.Prime ∧ 2 ≤ r ∧ Nat.card (closureN C) = p ^ r

/-- An `N`-class `C` is a *critical class* if `IsCriticalClassWith C p r` holds for some `(p, r)`.
-/
def IsCriticalClass (C : Set G) : Prop :=
  ∃ p r : ℕ, IsCriticalClassWith C p r

/-- Every critical class with parameters `(p, r)` has cardinality `p ^ r - 1`. -/
theorem IsCriticalClassWith.card_eq [Finite G] {C : Set G} {p r : ℕ}
    (hC : IsCriticalClassWith C p r) : Nat.card C = p ^ r - 1 := by
  obtain ⟨hN, hne, hhat, _, _, hcard⟩ := hC
  have h1 : (1 : G) ∉ C := fun h1 ↦ hne ((hN.nClass_eq h1).trans nClass_one_eq_universalVerts)
  have hcard_ins : Nat.card (closureN C) = Nat.card C + 1 := by
    rw [hhat, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1, ← Nat.card_coe_set_eq]
  omega

/-- **Remark**: if `m` satisfies `Nat.totient m = p ^ r - 1` for a
prime `p` and `r ≥ 2`, then `p ≥ 3` and `m ≥ 15`. -/
theorem totient_eq_prime_pow_sub_one_ge_three {m p r : ℕ}
    (hp : p.Prime) (hr : 2 ≤ r) (hphi : Nat.totient m = p ^ r - 1) :
    3 ≤ p ∧ 15 ≤ m := by
  have hp3 : 3 ≤ p := by
    by_contra hp_lt
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    have h4 : 4 ≤ 2 ^ r := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hr
    have hodd : Odd (Nat.totient m) := by
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ r)
      exact hphi ▸ ⟨k - 1, by omega⟩
    have := odd_totient_iff_eq_one.mp hodd; omega
  have hm15 : 15 ≤ m := by
    by_contra hm_lt
    have hle : ∀ k : Fin 15, Nat.totient k.1 ≤ 12 := by decide
    have hne8 : ∀ k : Fin 15, Nat.totient k.1 ≠ 8 := by decide
    have hm_le : Nat.totient m ≤ 12 := hle ⟨m, by omega⟩
    have hpr_le13 : p ^ r ≤ 13 := by have := Nat.one_le_pow r p hp.pos; omega
    have hp_le3 : p ≤ 3 := by
      by_contra hgt
      have h16 : 16 ≤ p ^ r := (by norm_num : 16 = 4 ^ 2) ▸
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hp.pos hr)
      omega
    have hr_le2 : r ≤ 2 := by
      by_contra hgt
      have h27 : 27 ≤ p ^ r := (by norm_num : 27 = 3 ^ 3) ▸
        (Nat.pow_le_pow_left hp3 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
      omega
    have hp3_eq : p = 3 := by omega
    have hr2_eq : r = 2 := by omega
    exact hne8 ⟨m, by omega⟩ (by simpa [hp3_eq, hr2_eq] using hphi)
  exact ⟨hp3, hm15⟩

/-- **Remark (`\label{numeriCritici}`, `m = 15` case)**: `Nat.totient 15 = 3 ^ 2 - 1`, and `(3, 2)`
are the unique prime-power parameters. -/
theorem totient_fifteen_eq_prime_pow_sub_one :
    Nat.totient 15 = 3 ^ 2 - 1 ∧
      ∀ p r : ℕ, p.Prime → 2 ≤ r → Nat.totient 15 = p ^ r - 1 → p = 3 ∧ r = 2 := by
  refine ⟨by decide, fun p r hp hr hphi ↦ ?_⟩
  have hphi8 : Nat.totient 15 = 8 := by decide
  rw [hphi8] at hphi
  have := Nat.one_le_pow r p hp.pos
  exact (prime_pow_eq_prime_pow_iff hp (by decide) (by omega)).mp (by omega : p ^ r = 3 ^ 2)

/-- For a non-identity element `y` of a finite group `G` whose order is not a prime power,
`y ∉ (Group.powerGraph G).universalVerts ↔ Subgroup.zpowers y ≠ ⊤`. -/
theorem not_mem_universalVerts_iff_zpowers_ne_top_of_not_isPrimePow [Finite G] {y : G}
    (hy1 : y ≠ 1) (hnpp : ¬ IsPrimePow (orderOf y)) :
    y ∉ (Group.powerGraph G).universalVerts ↔ Subgroup.zpowers y ≠ ⊤ := by
  refine ⟨fun hnot htop ↦ hnot (mem_universalVerts_iff.mpr fun z hz ↦
    ⟨hz, Or.inr (htop ▸ Subgroup.mem_top z)⟩), fun hne hmem ↦ hne ?_⟩
  have hS : 1 < Nat.card (Group.powerGraph G).universalVerts := by
    have h1_mem : (1 : G) ∈ (Group.powerGraph G).universalVerts :=
      nClass_one_eq_universalVerts (G := G) ▸ nRel_refl (1 : G)
    have : Nontrivial (Group.powerGraph G).universalVerts :=
      ⟨⟨⟨1, h1_mem⟩, ⟨y, hmem⟩, fun h ↦ hy1 (congrArg Subtype.val h).symm⟩⟩
    exact Finite.one_lt_card
  rcases universalVerts_classify hS with ⟨_, hpp, _⟩ | ⟨_, _, hS_eq, _⟩ | ⟨hP, _, _, _⟩
  · obtain ⟨p, _, hp, _, hcard⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard y)
    have ha_pos : 0 < a := by
      by_contra ha0; rw [show a = 0 by omega, pow_zero] at ha; exact hy1 (orderOf_eq_one_iff.mp ha)
    exact (hnpp (ha ▸ hp.isPrimePow.pow ha_pos.ne')).elim
  · rw [hS_eq, Set.mem_insert_iff] at hmem; exact hmem.resolve_left hy1
  · obtain ⟨k, hk⟩ := hP.exists_orderOf_eq_pow y
    have hk_pos : 0 < k := by
      by_contra hk0; rw [show k = 0 by omega, pow_zero] at hk; exact hy1 (orderOf_eq_one_iff.mp hk)
    exact (hnpp (hk ▸ Nat.prime_two.isPrimePow.pow hk_pos.ne')).elim

/-- `nClass y ≠ (Group.powerGraph G).universalVerts ↔ y ∉ (Group.powerGraph G).universalVerts`.
-/
theorem nClass_ne_universalVerts_iff_not_mem {y : G} :
    nClass y ≠ (Group.powerGraph G).universalVerts ↔
      y ∉ (Group.powerGraph G).universalVerts := by
  refine ⟨fun hne hy ↦ hne ?_, fun hnot heq ↦ hnot (heq ▸ nRel_refl y)⟩
  rw [← nClass_one_eq_universalVerts]; ext z
  have hy_rel : nRel G 1 y := by rw [← nClass_one_eq_universalVerts (G := G)] at hy; exact hy
  exact ⟨fun hz ↦ nRel_trans hy_rel hz, fun hz ↦ nRel_trans (nRel_symm hy_rel) hz⟩

/-- **Remark (`\label{FirstTypeMethod_1}`, repaired)**: if `m` is not a prime power with
`Nat.totient m = p ^ r - 1` (`p` prime, `2 ≤ r`), `orderOf y = m`,
`nClass y ≠ (Group.powerGraph G).universalVerts`, and `closureN (nClass y) ⊆ Subgroup.zpowers y`,
then `nClass y` is a critical class of the first type with parameters `(p, r)`. -/
theorem critical_firstType_of_closureN_subset [Finite G] {m p r : ℕ}
    (hm_npp : ¬ IsPrimePow m) (hp : p.Prime) (hr : 2 ≤ r) (hphi : Nat.totient m = p ^ r - 1)
    {y : G} (hy_ord : orderOf y = m)
    (hne_star : nClass y ≠ (Group.powerGraph G).universalVerts)
    (hsub : closureN (nClass y) ⊆ (Subgroup.zpowers y : Set G)) :
    IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) p r := by
  have hC_N : IsNClass (nClass y) := ⟨y, rfl⟩
  have h1 : IsFirstType (nClass y) := by
    rcases nClass_trichotomy hC_N with hfirst | ⟨_, _, _, h2⟩ | hstar
    · exact hfirst
    · obtain ⟨k, _, _, hzk⟩ := h2.orderOf_eq_pow_of_mem (nRel_refl y)
      exact (hm_npp (hy_ord ▸ hzk ▸ h2.2.1.isPrimePow.pow (by omega))).elim
    · exact (hne_star hstar).elim
  have hC_dia : nClass y = diamondClass y :=
    (isFirstType_eq_nClass_and_diamondClass h1 (nRel_refl y)).2
  have hhat_eq := closureN_eq_insert_one_of_diamondClass_of_not_isPrimePow
    hC_N (nRel_refl y) hC_dia (hy_ord ▸ hm_npp) hsub
  have h1_not_mem : (1 : G) ∉ nClass y := fun h1m ↦
    hne_star ((hC_N.nClass_eq h1m).trans nClass_one_eq_universalVerts)
  have hcard_hat : Nat.card (closureN (nClass y)) = p ^ r := by
    rw [hhat_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1_not_mem,
      ← Nat.card_coe_set_eq, hC_dia, card_diamondClass_eq_totient, hy_ord, hphi]
    have := Nat.one_le_pow r p hp.pos; omega
  exact ⟨h1, ⟨hC_N, hne_star, hhat_eq, hp, hr, hcard_hat⟩⟩

/-- Variant of `critical_firstType_of_closureN_subset` using `Subgroup.zpowers y ≠ ⊤`. -/
theorem critical_firstType_of_closureN_subset_of_zpowers_ne_top [Finite G] {m p r : ℕ}
    (hm_npp : ¬ IsPrimePow m) (hp : p.Prime) (hr : 2 ≤ r) (hphi : Nat.totient m = p ^ r - 1)
    {y : G} (hy_ord : orderOf y = m) (hy_ngen : Subgroup.zpowers y ≠ ⊤)
    (hsub : closureN (nClass y) ⊆ (Subgroup.zpowers y : Set G)) :
    IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) p r := by
  have hy1 : y ≠ 1 := fun hy1 ↦ by
    have hm1 : m = 1 := by rw [← hy_ord, hy1, orderOf_one]
    rw [hm1, Nat.totient_one] at hphi
    have h2r : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have hpr : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
    omega
  exact critical_firstType_of_closureN_subset hm_npp hp hr hphi hy_ord
    (nClass_ne_universalVerts_iff_not_mem.mpr
      ((not_mem_universalVerts_iff_zpowers_ne_top_of_not_isPrimePow
        hy1 (hy_ord ▸ hm_npp)).mpr hy_ngen))
    hsub

/-- **Remark (lines 2934–2939, repaired)**: if `N[y] = ⟨y⟩` and `⟨y⟩ ≠ ⊤`, then `[y]_N` is a
critical class of the first type with parameters `(p, r)`. -/
theorem critical_firstType_of_closedNeighborSet_eq_zpowers [Finite G] {m p r : ℕ}
    (hm_npp : ¬ IsPrimePow m) (hp : p.Prime) (hr : 2 ≤ r) (hphi : Nat.totient m = p ^ r - 1)
    {y : G} (hy_ord : orderOf y = m) (hy_ngen : Subgroup.zpowers y ≠ ⊤)
    (hNy : (Group.powerGraph G).closedNeighborSet y = (Subgroup.zpowers y : Set G)) :
    IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) p r :=
  critical_firstType_of_closureN_subset_of_zpowers_ne_top hm_npp hp hr hphi hy_ord hy_ngen
    ((closureN_nClass_subset ⟨y, rfl⟩ (nRel_refl y)).trans (le_of_eq hNy))

/-- **Example criterion (lines 2941–2949, repaired conclusion `N[y] = ⟨y⟩`)**: if no element
`x : G` has order properly divisible by `orderOf y`, then `N[y] = ⟨y⟩`. -/
theorem closedNeighborSet_eq_zpowers_of_no_proper_dvd_orderOf [Finite G] {y : G}
    (hno : ∀ x : G, orderOf y ∣ orderOf x → orderOf x = orderOf y) :
    (Group.powerGraph G).closedNeighborSet y = (Subgroup.zpowers y : Set G) := by
  ext x
  rw [SimpleGraph.mem_closedNeighborSet, SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | hadj
    · exact Subgroup.mem_zpowers x
    · rcases hadj.2 with hmem | hmem
      · have hord_eq := hno x (orderOf_dvd_of_mem_zpowers hmem)
        exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq])) ▸ Subgroup.mem_zpowers x
      · exact hmem
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ⟨Ne.symm hxy, Or.inr hx⟩

/-- Corollary: when `⟨y⟩ ≠ ⊤` and no element has order properly divisible by `m = orderOf y`,
`[y]_N` is critical of the first type. -/
theorem critical_firstType_of_no_proper_dvd_orderOf [Finite G] {m p r : ℕ}
    (hm_npp : ¬ IsPrimePow m) (hp : p.Prime) (hr : 2 ≤ r) (hphi : Nat.totient m = p ^ r - 1)
    {y : G} (hy_ord : orderOf y = m) (hy_ngen : Subgroup.zpowers y ≠ ⊤)
    (hno : ∀ x : G, orderOf y ∣ orderOf x → orderOf x = orderOf y) :
    IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) p r :=
  critical_firstType_of_closedNeighborSet_eq_zpowers hm_npp hp hr hphi hy_ord hy_ngen
    (closedNeighborSet_eq_zpowers_of_no_proper_dvd_orderOf hno)

/-- **Remark (lines 2951–2956, repaired)**: if `C_G(y) = ⟨y⟩` and `⟨y⟩ ≠ ⊤`, then `[y]_N` is a
critical class of the first type with parameters `(p, r)`. -/
theorem critical_firstType_of_centralizer_eq_zpowers [Finite G] {m p r : ℕ}
    (hm_npp : ¬ IsPrimePow m) (hp : p.Prime) (hr : 2 ≤ r) (hphi : Nat.totient m = p ^ r - 1)
    {y : G} (hy_ord : orderOf y = m) (hy_ngen : Subgroup.zpowers y ≠ ⊤)
    (hcent : Subgroup.centralizer ({y} : Set G) = Subgroup.zpowers y) :
    IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) p r :=
  critical_firstType_of_closureN_subset_of_zpowers_ne_top hm_npp hp hr hphi hy_ord hy_ngen
    ((closureN_nClass_subset ⟨y, rfl⟩ (nRel_refl y)).trans
      ((closedNeighborSet_subset_centralizer y).trans (by rw [hcent])))

private lemma dihedral_not_adj_sr {n : ℕ} {i j : ZMod n} (hi : i ≠ 0) :
    ¬ (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.r i) (DihedralGroup.sr j) := by
  intro hadj
  rcases hadj.2 with hmem | hmem
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← zpow_mod_orderOf, DihedralGroup.orderOf_sr, show ((2 : ℕ) : ℤ) = 2 by rfl] at hk
    have h0 := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
    rcases (by omega : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1) with h0' | h1'
    · rw [h0', zpow_zero, ← DihedralGroup.r_zero] at hk; exact hi (DihedralGroup.r.inj hk.symm)
    · rw [h1', zpow_one] at hk; cases hk
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem; simp [DihedralGroup.r_zpow] at hk

private lemma closedNeighborSet_dihedral_r_one_eq {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.r 1) =
      (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) : Set (DihedralGroup n)) := by
  have : NeZero n := ⟨by omega⟩
  have hr1_ne0 : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
  ext x; rw [SimpleGraph.mem_closedNeighborSet, SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | hadj
    · exact Subgroup.mem_zpowers _
    · cases x with
      | r j => exact ⟨(j.val : ℤ), by simp⟩
      | sr j => exact (dihedral_not_adj_sr hr1_ne0 hadj).elim
  · by_cases hx1 : x = DihedralGroup.r 1; · exact Or.inl hx1
    · exact Or.inr ⟨Ne.symm hx1, Or.inr hx⟩

private lemma dihedral_r_one_zpowers_ne_top {n : ℕ} :
    Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) ≠ ⊤ := fun htop ↦ by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (htop ▸ Subgroup.mem_top (DihedralGroup.sr 0 : DihedralGroup n))
  simp at hk

/-- **Example (lines 2743–2784 & 2908–2913)**: in `DihedralGroup (p ^ k)` (`p` prime, `2 ≤ k`),
`[r 1]_N` is a critical class of the second type with parameters `(p, k, 0)`. -/
theorem dihedralGroup_primePow_secondType_critical {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    let a : DihedralGroup (p ^ k) := DihedralGroup.r 1
    IsSecondTypeWith (nClass a) p k 0 ∧ IsCriticalClassWith (nClass a) p k := by
  intro a
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpk2 : 2 ≤ p ^ k :=
    hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ k))
  have hN_r : ∀ i : ZMod (p ^ k), i ≠ 0 →
      (Group.powerGraph (DihedralGroup (p ^ k))).closedNeighborSet (DihedralGroup.r i) =
        (Subgroup.zpowers a : Set (DihedralGroup (p ^ k))) := fun i hi ↦ by
    ext x; rw [SimpleGraph.mem_closedNeighborSet, SetLike.mem_coe]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | hadj
      · exact ⟨(i.val : ℤ), by simp [a]⟩
      · cases x with
        | r j => exact ⟨(j.val : ℤ), by simp [a]⟩
        | sr j => exact (dihedral_not_adj_sr hi hadj).elim
    · cases x with
      | r j =>
        by_cases hij : j = i
        · exact Or.inl (hij ▸ rfl)
        · have hne : DihedralGroup.r i ≠ DihedralGroup.r j :=
            fun h ↦ hij (DihedralGroup.r.inj h).symm
          have htop : Group.powerGraph (Subgroup.zpowers a) = ⊤ :=
            Group.powerGraph_eq_top_iff.mpr ⟨Subgroup.isCyclic_zpowers a, Or.inr <| by
              rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
              exact hp.isPrimePow.pow (by omega)⟩
          have hadj_sub : (Group.powerGraph (Subgroup.zpowers a)).Adj
              ⟨DihedralGroup.r i, ⟨(i.val : ℤ), by simp [a]⟩⟩
              ⟨DihedralGroup.r j, ⟨(j.val : ℤ), by simp [a]⟩⟩ := by
            rw [htop]; exact fun h ↦ hne (congrArg Subtype.val h)
          rw [← powerGraph_induce_subgroup _ (Subgroup.zpowers a),
            SimpleGraph.induce_adj] at hadj_sub
          exact Or.inr hadj_sub
      | sr j =>
        obtain ⟨_, hm⟩ := Subgroup.mem_zpowers_iff.mp hx; simp [a] at hm
  have hC_eq : nClass a = (Subgroup.zpowers a : Set (DihedralGroup (p ^ k))) \ {1} := by
    ext x
    refine ⟨fun hx ↦ ⟨?_, fun h1 ↦ ?_⟩, fun ⟨hx_zpow, hx1⟩ ↦ ?_⟩
    · have hmem : x ∈ (Group.powerGraph (DihedralGroup (p ^ k))).closedNeighborSet a := by
        rw [hx]; exact SimpleGraph.self_mem_closedNeighborSet _ x
      rwa [closedNeighborSet_dihedral_r_one_eq hpk2] at hmem
    · have huniv : (Group.powerGraph (DihedralGroup (p ^ k))).closedNeighborSet
          (1 : DihedralGroup (p ^ k)) = Set.univ :=
        mem_universalVerts_iff_closedNeighborSet_eq_univ.mp
          (nClass_one_eq_universalVerts (G := DihedralGroup (p ^ k)) ▸
            nRel_refl (1 : DihedralGroup (p ^ k)))
      have hsr : DihedralGroup.sr (0 : ZMod (p ^ k)) ∈
          (Group.powerGraph (DihedralGroup (p ^ k))).closedNeighborSet a := by
        rw [hx, h1, huniv]; exact Set.mem_univ _
      rw [closedNeighborSet_dihedral_r_one_eq hpk2] at hsr
      obtain ⟨_, hm⟩ := Subgroup.mem_zpowers_iff.mp hsr; simp at hm
    · cases x with
      | r i =>
        rw [mem_nClass_iff, nRel_def, hN_r i (fun h ↦ hx1 (h ▸ DihedralGroup.r_zero)),
          closedNeighborSet_dihedral_r_one_eq hpk2]
      | sr j =>
        obtain ⟨_, hm⟩ := Subgroup.mem_zpowers_iff.mp hx_zpow; simp [a] at hm
  have ha_ord : orderOf a = p ^ k := DihedralGroup.orderOf_r_one
  have h2nd : IsSecondTypeWith (nClass a) p k 0 := by
    refine ⟨⟨a, rfl⟩, hp, hk, by omega, a, nRel_refl a, ha_ord, ?_⟩
    rw [hC_eq]; ext z
    refine ⟨fun ⟨hz, hz1⟩ ↦ ⟨hz, ?_, ?_⟩, fun ⟨hz, hz_ge, _⟩ ↦ ⟨hz, ?_⟩⟩
    · obtain ⟨j, _, hzj⟩ := (Nat.dvd_prime_pow hp).mp (ha_ord ▸ orderOf_dvd_of_mem_zpowers hz)
      have hj0 : j ≠ 0 := fun h ↦ hz1 (orderOf_eq_one_iff.mp (by rw [hzj, h, pow_zero]))
      rw [hzj]; exact (pow_one p).symm ▸ Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hj0)
    · calc orderOf z ≤ orderOf a := Nat.le_of_dvd (orderOf_pos a) (orderOf_dvd_of_mem_zpowers hz)
        _ = p ^ k := ha_ord
    · intro h1; rw [h1, orderOf_one] at hz_ge
      simp only [zero_add, pow_one] at hz_ge; have := hp.two_le; omega
  have hcard_closure := secondType_card_and_closureN h2nd (nRel_refl a) ha_ord
  have hhat_eq : closureN (nClass a) = insert 1 (nClass a) := by
    rw [hcard_closure.2.1, hC_eq]; ext z
    change z ∈ (Subgroup.zpowers a : Set _) ↔ z = 1 ∨ (z ∈ (Subgroup.zpowers a : Set _) ∧ z ≠ 1)
    by_cases hz1 : z = 1
    · subst hz1; simp [one_mem]
    · simp [hz1]
  exact ⟨h2nd, ⟨⟨a, rfl⟩, h2nd.ne_universalVerts, hhat_eq, hp, hk, hcard_closure.2.2⟩⟩

/-- **Example (lines 2896–2906)**: in `DihedralGroup 15`, `[r 1]_N` is a critical class of the
first type with parameters `(3, 2)`, with `N[r 1] = ⟨r 1⟩` and `\hat{[r 1]_N} ≠ ⟨r 1⟩`. -/
theorem dihedralGroup_fifteen_firstType_critical :
    let a : DihedralGroup 15 := DihedralGroup.r 1
    IsFirstType (nClass a) ∧ IsCriticalClassWith (nClass a) 3 2 ∧
      (Group.powerGraph (DihedralGroup 15)).closedNeighborSet a =
        (Subgroup.zpowers a : Set (DihedralGroup 15)) ∧
      closureN (nClass a) ≠ (Subgroup.zpowers a : Set (DihedralGroup 15)) := by
  intro a
  have ha_ord : orderOf a = 15 := DihedralGroup.orderOf_r_one
  have hnpp : ¬ IsPrimePow (15 : ℕ) := fun ⟨p, k, hp, _, hpk⟩ ↦ by
    have hp' := Nat.prime_iff.mpr hp
    have := (hp'.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 3 ∣ 15)))
    have := (hp'.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 5 ∣ 15)))
    omega
  have hNy := closedNeighborSet_dihedral_r_one_eq (n := 15) (by decide)
  have hres := critical_firstType_of_closedNeighborSet_eq_zpowers hnpp (by decide : Nat.Prime 3)
    (le_refl 2) (by decide : Nat.totient 15 = 3 ^ 2 - 1) ha_ord
    dihedral_r_one_zpowers_ne_top hNy
  have hne_hat : closureN (nClass a) ≠ (Subgroup.zpowers a : Set (DihedralGroup 15)) := fun h ↦ by
    have hcard := congrArg (fun S : Set (DihedralGroup 15) ↦ Nat.card S) h
    rw [hres.2.2.2.2.2.2, SetLike.coe_sort_coe, Nat.card_zpowers, ha_ord] at hcard; omega
  exact ⟨hres.1, hres.2, hNy, hne_hat⟩

/-- **Boundary witness for `\label{FirstTypeMethod_1}`**: in
`C_{15} = Multiplicative (ZMod 15)`, a generator `y` satisfies every un-repaired hypothesis of
`\label{FirstTypeMethod_1}` and its immediate remarks, yet
`nClass y = (Group.powerGraph _).universalVerts` and `¬ IsFirstType (nClass y)`. -/
theorem zmod_fifteen_generator_not_firstType :
    let y : Multiplicative (ZMod 15) := Multiplicative.ofAdd 1
    orderOf y = 15 ∧ Subgroup.zpowers y = ⊤ ∧
      (Group.powerGraph (Multiplicative (ZMod 15))).closedNeighborSet y =
        (Subgroup.zpowers y : Set (Multiplicative (ZMod 15))) ∧
      Subgroup.centralizer ({y} : Set (Multiplicative (ZMod 15))) = Subgroup.zpowers y ∧
      closureN (nClass y) ⊆ (Subgroup.zpowers y : Set (Multiplicative (ZMod 15))) ∧
      nClass y = (Group.powerGraph (Multiplicative (ZMod 15))).universalVerts ∧
      ¬ IsFirstType (nClass y) := by
  intro y
  have hy_ord : orderOf y = 15 := by
    change orderOf (Multiplicative.ofAdd (1 : ZMod 15)) = 15
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have htop : Subgroup.zpowers y = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
    rw [Nat.card_zpowers, hy_ord, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hstar : y ∈ (Group.powerGraph (Multiplicative (ZMod 15))).universalVerts :=
    mem_universalVerts_iff.mpr fun z hz ↦ ⟨hz, Or.inr (htop ▸ Subgroup.mem_top z)⟩
  have hN : nClass y = (Group.powerGraph (Multiplicative (ZMod 15))).universalVerts := by
    by_contra hne; exact (nClass_ne_universalVerts_iff_not_mem.mp hne) hstar
  have hNy : (Group.powerGraph (Multiplicative (ZMod 15))).closedNeighborSet y =
      (Subgroup.zpowers y : Set (Multiplicative (ZMod 15))) := by
    rw [mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hstar, htop, Subgroup.coe_top]
  have hcent : Subgroup.centralizer ({y} : Set (Multiplicative (ZMod 15))) =
      Subgroup.zpowers y := by
    rw [htop, Subgroup.eq_top_iff']
    intro _ ; rw [Subgroup.mem_centralizer_iff]
    intro _ hh; rw [Set.mem_singleton_iff.mp hh, mul_comm]
  exact ⟨hy_ord, htop, hNy, hcent, fun z _ ↦ htop ▸ Subgroup.mem_top z, hN, fun h ↦ h.2.1 hN⟩

/-- **Chapter 3.2 Example (`C_{12}`, Fig. `\label{UPG_C_12_Nclassi}`, lines 2659–2661)**:
in `C_{12} = Multiplicative (ZMod 12)`, for the green order-`6` class `nClass (ofAdd 2)`,
the purple order-`3` class `nClass (ofAdd 4)`, and the pink involution `ofAdd 6`,
`N[nClass (ofAdd 2)] ≠ N[nClass (ofAdd 4)]` (`ofAdd 6` lies in the former, not the latter).
Moreover, since `ofAdd 6` is non-adjacent to `ofAdd 4`, neither `ofAdd 6` nor `ofAdd 4` lies in
`closureN (nClass (ofAdd 2))`, whence `closureN (nClass (ofAdd 2)) ≠ closureN (nClass (ofAdd 4))`.
-/
theorem c12_closure_example :
    let G := Multiplicative (ZMod 12)
    let y : G := Multiplicative.ofAdd 2
    let y' : G := Multiplicative.ofAdd 4
    let z : G := Multiplicative.ofAdd 6
    z ∈ commonClosedNeighborSet (Group.powerGraph G) (nClass y) ∧
      z ∉ commonClosedNeighborSet (Group.powerGraph G) (nClass y') ∧
      commonClosedNeighborSet (Group.powerGraph G) (nClass y) ≠
        commonClosedNeighborSet (Group.powerGraph G) (nClass y') ∧
      y' ∈ commonClosedNeighborSet (Group.powerGraph G) (nClass y) ∧
      z ∉ closureN (nClass y) ∧
      y' ∉ closureN (nClass y) ∧
      y' ∈ closureN (nClass y') ∧
      closureN (nClass y) ≠ closureN (nClass y') := by
  intro G y y' z
  have hCy := commonClosedNeighborSet_nClass_eq (⟨y, rfl⟩ : IsNClass (nClass y)) (nRel_refl y)
  have hCy' := commonClosedNeighborSet_nClass_eq (⟨y', rfl⟩ : IsNClass (nClass y')) (nRel_refl y')
  have hord_y' : orderOf y' = 3 := by
    change orderOf (Multiplicative.ofAdd (4 : ZMod 12)) = 3
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩
  have hord_z : orderOf z = 2 := by
    change orderOf (Multiplicative.ofAdd (6 : ZMod 12)) = 2
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m; decide⟩
  have hn_y'z : z ∉ (Group.powerGraph G).closedNeighborSet y' := by
    rw [SimpleGraph.mem_closedNeighborSet]; rintro (h | ⟨_, h | h⟩)
    · exact absurd h (by decide)
    · have := orderOf_dvd_of_mem_zpowers h; rw [hord_z, hord_y'] at this; revert this; decide
    · have := orderOf_dvd_of_mem_zpowers h; rw [hord_y', hord_z] at this; revert this; decide
  have hz_in : z ∈ commonClosedNeighborSet (Group.powerGraph G) (nClass y) :=
    hCy ▸ (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
      (Or.inr ⟨by decide, Or.inr ⟨(3 : ℤ), by decide⟩⟩)
  have hz_nin : z ∉ commonClosedNeighborSet (Group.powerGraph G) (nClass y') :=
    fun h ↦ hn_y'z (hCy' ▸ h)
  have hy'_in : y' ∈ commonClosedNeighborSet (Group.powerGraph G) (nClass y) :=
    hCy ▸ (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
      (Or.inr ⟨by decide, Or.inr ⟨(2 : ℤ), by decide⟩⟩)
  have hz_ncl : z ∉ closureN (nClass y) := fun h ↦ by
    rw [closureN_nClass_eq_iInter ⟨y, rfl⟩ (nRel_refl y), Set.mem_iInter₂] at h
    exact hn_y'z (h y' (hCy ▸ hy'_in))
  have hy'_ncl : y' ∉ closureN (nClass y) := fun h ↦ by
    rw [closureN_nClass_eq_iInter ⟨y, rfl⟩ (nRel_refl y), Set.mem_iInter₂] at h
    have hy'_in_z := h z (hCy ▸ hz_in)
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hy'_in_z with h | hadj
    · exact hn_y'z (h ▸ SimpleGraph.self_mem_closedNeighborSet _ y')
    · exact hn_y'z ((SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj.symm))
  have hy'_in_cl' : y' ∈ closureN (nClass y') := subset_closureN (nClass y') (nRel_refl y')
  exact ⟨hz_in, hz_nin, fun h ↦ hz_nin (h ▸ hz_in), hy'_in, hz_ncl, hy'_ncl, hy'_in_cl',
    fun h ↦ hy'_ncl (h ▸ hy'_in_cl')⟩

end CriticalClasses

end Papers.arxiv_2208_13042
