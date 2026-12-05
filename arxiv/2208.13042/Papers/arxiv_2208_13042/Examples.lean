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

public import Papers.arxiv_2208_13042.CriticalClasses
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases

/-!
# Critical-Class Examples in Symmetric and Linear Groups (Chapter 3.2)

This module formalizes the two Chapter 3.2 worked examples of Pinzauti–Bubboloni, *Power Graphs of
Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged
`SOURCE_LICENSE.txt`, following `\label{FirstTypeMethod_1}`):

1. **Symmetric group `S_8 = Equiv.Perm (Fin 8)`**:
   `perm_fin8_cycleType_three_five_firstType_critical` and `perm35_firstType_critical`, showing via
   `critical_firstType_of_no_proper_dvd_orderOf` that any permutation of cycle type `{3, 5}` in
   `S_8` (witnessed by `perm35 = c[0,1,2] * c[3,4,5,6,7]`) has order `15`, no proper multiple
   order in `S_8`, and hence a first-type critical `N`-class with parameters `(3, 2)`.
2. **General linear group `GL(2, 5)`**: `singerGL25_firstType_critical`, showing via
   `critical_firstType_of_centralizer_eq_zpowers` that the Singer cycle
   `singerGL25 ∈ Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)` has order `24`, centralizer
   `Subgroup.zpowers singerGL25`, and a first-type critical `N`-class with parameters `(3, 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. Cycle Type `[3, 5]` in `S_8 = Equiv.Perm (Fin 8)` -/

section SymmetricGroupExample

private lemma not_isPrimePow_fifteen : ¬ IsPrimePow (15 : ℕ) := fun ⟨p, k, hp, _, hpk⟩ ↦ by
  have hp' := Nat.prime_iff.mpr hp
  have h3 := (hp'.dvd_iff_eq (by decide)).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 3 ∣ 15)))
  have h5 := (hp'.dvd_iff_eq (by decide)).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 5 ∣ 15)))
  omega

private lemma exists_mem_dvd_of_prime_dvd_multiset_lcm {p : ℕ} (hp : p.Prime) :
    ∀ {s : Multiset ℕ}, p ∣ s.lcm → ∃ a ∈ s, p ∣ a := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro h
    exact absurd (Nat.le_of_dvd zero_lt_one (by simpa using h)) (Nat.not_le_of_lt hp.one_lt)
  | @cons a s ih =>
    rw [Multiset.lcm_cons]
    intro h
    have hlcm : lcm a s.lcm ∣ a * s.lcm :=
      lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    rcases hp.dvd_mul.mp (h.trans hlcm) with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨b, hb, hpb⟩ := ih hs
      exact ⟨b, Multiset.mem_cons_of_mem hb, hpb⟩

/-- Concrete `[3, 5]` permutation in `Equiv.Perm (Fin 8)`. -/
def perm35 : Equiv.Perm (Fin 8) :=
  ([0, 1, 2] : List (Fin 8)).formPerm * ([3, 4, 5, 6, 7] : List (Fin 8)).formPerm

/-- `perm35` has cycle type `{3, 5}`. -/
theorem perm35_cycleType : perm35.cycleType = {3, 5} := by
  have hl₁ : ([0, 1, 2] : List (Fin 8)).Nodup := by decide
  have hl₂ : ([3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide
  have hdisj : ([0, 1, 2] : List (Fin 8)).formPerm.Disjoint
      ([3, 4, 5, 6, 7] : List (Fin 8)).formPerm :=
    (List.formPerm_disjoint_iff hl₁ hl₂ (by decide) (by decide)).mpr
      (List.disjoint_left.mpr (by decide))
  have hcyc₁ : ([0, 1, 2] : List (Fin 8)).formPerm.IsCycle :=
    List.isCycle_formPerm hl₁ (by decide)
  have hcyc₂ : ([3, 4, 5, 6, 7] : List (Fin 8)).formPerm.IsCycle :=
    List.isCycle_formPerm hl₂ (by decide)
  have hsup₁ : ([0, 1, 2] : List (Fin 8)).formPerm.support = ({0, 1, 2} : Finset (Fin 8)) := by
    rw [List.support_formPerm_of_nodup _ hl₁ (by intro i hi; simp at hi)]; decide
  have hsup₂ : ([3, 4, 5, 6, 7] : List (Fin 8)).formPerm.support =
      ({3, 4, 5, 6, 7} : Finset (Fin 8)) := by
    rw [List.support_formPerm_of_nodup _ hl₂ (by intro i hi; simp at hi)]; decide
  rw [perm35, hdisj.cycleType_mul, hcyc₁.cycleType, hcyc₂.cycleType, hsup₁, hsup₂]
  decide

/-- In `Equiv.Perm (Fin 8)`, no element has order properly divisible by `15`. -/
theorem perm_fin8_orderOf_eq_fifteen_of_dvd {x : Equiv.Perm (Fin 8)} (h : 15 ∣ orderOf x) :
    orderOf x = 15 := by
  have hlcm : 15 ∣ x.cycleType.lcm := by rwa [Equiv.Perm.lcm_cycleType]
  have hsum : x.cycleType.sum ≤ 8 := by
    simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le x
  obtain ⟨a, ha, h3a⟩ := exists_mem_dvd_of_prime_dvd_multiset_lcm (by decide : Nat.Prime 3)
    ((by decide : 3 ∣ 15).trans hlcm)
  obtain ⟨b, hb, h5b⟩ := exists_mem_dvd_of_prime_dvd_multiset_lcm (by decide : Nat.Prime 5)
    ((by decide : 5 ∣ 15).trans hlcm)
  have ha_le : a ≤ 8 := (Multiset.le_sum_of_mem ha).trans hsum
  have hb_ge : 2 ≤ b := Equiv.Perm.two_le_of_mem_cycleType hb
  have hb_le : b ≤ 8 := (Multiset.le_sum_of_mem hb).trans hsum
  have hb_eq : b = 5 := by
    obtain ⟨k, rfl⟩ := h5b
    rcases k with _ | _ | k
    · omega
    · rfl
    · omega
  subst hb_eq
  have ha_ne : a ≠ 5 := fun heq ↦ (by decide : ¬ 3 ∣ 5) (heq ▸ h3a)
  have hcons_a : a ::ₘ x.cycleType.erase a = x.cycleType := Multiset.cons_erase ha
  have h5_mem : 5 ∈ x.cycleType.erase a := (Multiset.mem_erase_of_ne ha_ne.symm).mpr hb
  have hcons_5 : 5 ::ₘ (x.cycleType.erase a).erase 5 = x.cycleType.erase a :=
    Multiset.cons_erase h5_mem
  have hsum_split :
      x.cycleType.sum = a + 5 + ((x.cycleType.erase a).erase 5).sum := by
    conv_lhs => rw [← hcons_a, Multiset.sum_cons, ← hcons_5, Multiset.sum_cons]
    ring
  have ha_ge : 2 ≤ a := Equiv.Perm.two_le_of_mem_cycleType ha
  have ha_eq : a = 3 := by
    obtain ⟨k, rfl⟩ := h3a
    rcases k with _ | _ | k
    · omega
    · rfl
    · omega
  subst ha_eq
  have hrest_zero : (x.cycleType.erase 3).erase 5 = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc_mem : c ∈ x.cycleType :=
      Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc)
    have hc_ge : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc_mem
    have hc_le : c ≤ ((x.cycleType.erase 3).erase 5).sum := Multiset.le_sum_of_mem hc
    omega
  have hct_eq : x.cycleType = {3, 5} := by
    rw [← hcons_a, ← hcons_5, hrest_zero]; rfl
  rw [← Equiv.Perm.lcm_cycleType, hct_eq]
  decide

/-- **Example (Chapter 3.2, lines 2941–2949)**: every permutation `y : Equiv.Perm (Fin 8)` of
cycle type `{3, 5}` defines a critical `N`-class of the first type with parameters `(3, 2)`. -/
theorem perm_fin8_cycleType_three_five_firstType_critical {y : Equiv.Perm (Fin 8)}
    (hy : y.cycleType = {3, 5}) :
    IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) 3 2 := by
  have hy_ord : orderOf y = 15 := by
    rw [← Equiv.Perm.lcm_cycleType, hy]; decide
  have hy_ngen : Subgroup.zpowers y ≠ ⊤ := fun htop ↦ by
    let s : Equiv.Perm (Fin 8) := Equiv.swap 0 1
    have hs_in : s ∈ Subgroup.zpowers y := htop ▸ Subgroup.mem_top s
    have hdvd : orderOf s ∣ orderOf y := orderOf_dvd_of_mem_zpowers hs_in
    have hs_sq : s ^ 2 = 1 := by
      ext i; fin_cases i <;> decide
    have hs_ne1 : s ≠ 1 := by decide
    have hs_ord : orderOf s = 2 := orderOf_eq_prime hs_sq hs_ne1
    rw [hs_ord, hy_ord] at hdvd
    revert hdvd; decide
  exact critical_firstType_of_no_proper_dvd_orderOf not_isPrimePow_fifteen
    (by decide : Nat.Prime 3) (le_refl 2) (by decide : Nat.totient 15 = 3 ^ 2 - 1)
    hy_ord hy_ngen
      (fun x hx ↦ (perm_fin8_orderOf_eq_fifteen_of_dvd (hy_ord ▸ hx)).trans hy_ord.symm)

/-- Concrete witness for the Chapter 3.2 `S_8` `[3, 5]` example. -/
theorem perm35_firstType_critical :
    perm35.cycleType = {3, 5} ∧ orderOf perm35 = 15 ∧
      IsFirstType (nClass perm35) ∧ IsCriticalClassWith (nClass perm35) 3 2 := by
  have hct := perm35_cycleType
  have hord : orderOf perm35 = 15 := by rw [← Equiv.Perm.lcm_cycleType, hct]; decide
  exact ⟨hct, hord, perm_fin8_cycleType_three_five_firstType_critical hct⟩

end SymmetricGroupExample

/-! ### 2. Singer Cycle in `GL(2, 5)` -/

section SingerCycleExample

/-- Explicit Singer cycle `s = Matrix.of ![![0, 3], ![1, 4]]` in
`Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)`, arising as the companion matrix of the primitive
quadratic `X^2 + X + 2` over `ZMod 5`. -/
def singerGL25 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
  Units.mk (Matrix.of ![![(0 : ZMod 5), 3], ![1, 4]])
    (Matrix.of ![![(2 : ZMod 5), 1], ![2, 0]]) (by decide) (by decide)

private lemma not_isPrimePow_twentyFour : ¬ IsPrimePow (24 : ℕ) := fun ⟨p, k, hp, _, hpk⟩ ↦ by
  have hp' := Nat.prime_iff.mpr hp
  have h2 := (hp'.dvd_iff_eq (by decide)).mp
    ((by decide : Nat.Prime 2).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 2 ∣ 24)))
  have h3 := (hp'.dvd_iff_eq (by decide)).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow (hpk.symm ▸ (by decide : 3 ∣ 24)))
  omega

/-- The Singer cycle `singerGL25` has order `24` in `Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)`. -/
theorem singerGL25_orderOf : orderOf singerGL25 = 24 := by
  let s : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![(0 : ZMod 5), 3], ![1, 4]]
  have hs_eq : singerGL25.1 = s := rfl
  have hs2 : s ^ 2 = Matrix.of ![![(3 : ZMod 5), 2], ![4, 4]] := by rw [sq]; decide
  have hs4 : s ^ 4 = Matrix.of ![![(2 : ZMod 5), 4], ![3, 4]] := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hs2]; decide
  have hs6 : s ^ 6 = Matrix.of ![![(2 : ZMod 5), 0], ![0, 2]] := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, hs4, hs2]; decide
  have hs8 : s ^ 8 = Matrix.of ![![(1 : ZMod 5), 4], ![3, 3]] := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, hs6, hs2]; decide
  have hs12 : s ^ 12 = Matrix.of ![![(4 : ZMod 5), 0], ![0, 4]] := by
    rw [show (12 : ℕ) = 6 + 6 from rfl, pow_add, hs6]; decide
  have hs24 : s ^ 24 = 1 := by
    rw [show (24 : ℕ) = 12 + 12 from rfl, pow_add, hs12]; decide
  have h24 : singerGL25 ^ 24 = 1 := Units.ext (by simp [hs_eq, hs24])
  have h8 : singerGL25 ^ 8 ≠ 1 := fun h ↦ by
    have hv := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, hs_eq, hs8] at hv
    exact (by decide : Matrix.of ![![(1 : ZMod 5), 4], ![3, 3]] ≠ 1) hv
  have h12 : singerGL25 ^ 12 ≠ 1 := fun h ↦ by
    have hv := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, hs_eq, hs12] at hv
    exact (by decide : Matrix.of ![![(4 : ZMod 5), 0], ![0, 4]] ≠ 1) hv
  have hdvd : orderOf singerGL25 ∣ 24 := orderOf_dvd_iff_pow_eq_one.mpr h24
  have hle : orderOf singerGL25 ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hproper : orderOf singerGL25 ∣ 8 ∨ orderOf singerGL25 ∣ 12 := by
    have hfin : ∀ d : Fin 25, d.1 ∣ 24 → d.1 ≠ 24 → d.1 ∣ 8 ∨ d.1 ∣ 12 := by decide
    exact hfin ⟨orderOf singerGL25, by omega⟩ hdvd hne
  rcases hproper with h8d | h12d
  · exact h8 (orderOf_dvd_iff_pow_eq_one.mp h8d)
  · exact h12 (orderOf_dvd_iff_pow_eq_one.mp h12d)

private lemma centralizer_singerGL25_entries
    (A : Subgroup.centralizer ({singerGL25} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)))) :
    A.1.1 0 1 = 3 * A.1.1 1 0 ∧ A.1.1 1 1 = A.1.1 0 0 + 4 * A.1.1 1 0 := by
  have hcomm : A.1.1 * singerGL25.1 = singerGL25.1 * A.1.1 := by
    have hmul : A.1 * singerGL25 = singerGL25 * A.1 :=
      (Subgroup.mem_centralizer_iff.mp A.2 singerGL25 (Set.mem_singleton _)).symm
    exact congrArg Units.val hmul
  have h00 := congrFun (congrFun hcomm 0) 0
  have h10 := congrFun (congrFun hcomm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, singerGL25,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h00 h10
  ring_nf at h00 h10 ⊢
  exact ⟨h00, h10⟩

/-- `Subgroup.centralizer {singerGL25} = Subgroup.zpowers singerGL25` in `GL(2, 5)`. -/
theorem singerGL25_centralizer_eq_zpowers :
    Subgroup.centralizer ({singerGL25} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))) =
      Subgroup.zpowers singerGL25 := by
  refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff.mp hz]
  · let f : Subgroup.centralizer ({singerGL25} :
        Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))) →
        {p : ZMod 5 × ZMod 5 // p ≠ (0, 0)} := fun A ↦
      ⟨(A.1.1 0 0, A.1.1 1 0), fun hp ↦ by
        have hp00 : A.1.1 0 0 = 0 := congrArg Prod.fst hp
        have hp10 : A.1.1 1 0 = 0 := congrArg Prod.snd hp
        obtain ⟨h01, h11⟩ := centralizer_singerGL25_entries A
        have hzero : A.1.1 = 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hp00, hp10, h01, h11]
        have h1 : A.1.1 * (A.1⁻¹).1 = 1 := Units.mul_inv A.1
        rw [hzero, Matrix.zero_mul] at h1
        exact (by decide : (0 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ≠ 1) h1⟩
    have hf_inj : Function.Injective f := fun A B hAB ↦ by
      have hp00 : A.1.1 0 0 = B.1.1 0 0 := congrArg (Prod.fst ∘ Subtype.val) hAB
      have hp10 : A.1.1 1 0 = B.1.1 1 0 := congrArg (Prod.snd ∘ Subtype.val) hAB
      obtain ⟨hA01, hA11⟩ := centralizer_singerGL25_entries A
      obtain ⟨hB01, hB11⟩ := centralizer_singerGL25_entries B
      apply Subtype.ext; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> dsimp
      · exact hp00
      · rw [hA01, hB01, hp10]
      · exact hp10
      · rw [hA11, hB11, hp00, hp10]
    have hcard_target : Nat.card {p : ZMod 5 × ZMod 5 // p ≠ (0, 0)} = 24 := by
      rw [Nat.card_eq_fintype_card]; decide
    calc Nat.card (Subgroup.centralizer
          ({singerGL25} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))))
        ≤ Nat.card {p : ZMod 5 × ZMod 5 // p ≠ (0, 0)} :=
          Nat.card_le_card_of_injective f hf_inj
      _ = 24 := hcard_target
      _ = Nat.card (Subgroup.zpowers singerGL25) := by
          rw [Nat.card_zpowers, singerGL25_orderOf]

/-- **Example (Chapter 3.2, lines 2958–2963)**: in `GL(2, 5) = Matrix.GeneralLinearGroup (Fin 2)
(ZMod 5)`, the `N`-class of the Singer cycle `singerGL25` is a critical class of the first type
with parameters `(3, 2)`. -/
theorem singerGL25_firstType_critical :
    orderOf singerGL25 = 24 ∧
      Subgroup.centralizer ({singerGL25} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))) =
        Subgroup.zpowers singerGL25 ∧
      IsFirstType (nClass singerGL25) ∧ IsCriticalClassWith (nClass singerGL25) 3 2 := by
  have hy_ngen : Subgroup.zpowers singerGL25 ≠ ⊤ := fun htop ↦ by
    let B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
      Units.mk (Matrix.of ![![(1 : ZMod 5), 1], ![0, 1]])
        (Matrix.of ![![(1 : ZMod 5), 4], ![0, 1]]) (by decide) (by decide)
    have hB_cent : B ∈ Subgroup.centralizer
        ({singerGL25} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))) := by
      rw [singerGL25_centralizer_eq_zpowers, htop]; exact Subgroup.mem_top B
    have hcomm : singerGL25.1 * B.1 = B.1 * singerGL25.1 :=
      congrArg Units.val (Subgroup.mem_centralizer_iff.mp hB_cent singerGL25 (Set.mem_singleton _))
    have hne : Matrix.of ![![(0 : ZMod 5), 3], ![1, 4]] *
          Matrix.of ![![(1 : ZMod 5), 1], ![0, 1]] ≠
        Matrix.of ![![(1 : ZMod 5), 1], ![0, 1]] *
          Matrix.of ![![(0 : ZMod 5), 3], ![1, 4]] := by decide
    exact hne hcomm
  have hres := critical_firstType_of_centralizer_eq_zpowers not_isPrimePow_twentyFour
    (by decide : Nat.Prime 3) (le_refl 2) (by decide : Nat.totient 24 = 3 ^ 2 - 1)
    singerGL25_orderOf hy_ngen singerGL25_centralizer_eq_zpowers
  exact ⟨singerGL25_orderOf, singerGL25_centralizer_eq_zpowers, hres.1, hres.2⟩

end SingerCycleExample

end Papers.arxiv_2208_13042
