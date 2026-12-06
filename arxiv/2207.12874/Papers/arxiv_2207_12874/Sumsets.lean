module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Papers.arxiv_2207_12874.SumsetTools
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Arithmetic Progressions in Integer Sumsets

This module proves the integer sumset arithmetic progression lemma (Lemma 2.12) from
Section 2.4 ("Progressions in sumsets") of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`).

Specifically, given `δ > 0` and `B > 0`, there exist constants `C ≥ 1` and `d₀ ≥ 1` such that for
every family `A : Fin K → Finset ℤ` lying in `[-M, M]` (`0 ≤ M`) with `C * M ≤ K` and
`|A i| ≥ max (δ * M) 2` for all `i`, the sumset `∑ i : Fin K, A i` contains an arithmetic
progression `{a + j * d | 0 ≤ j ≤ B * M ^ 2}` of common difference `1 ≤ d ≤ d₀`.

## Main declarations

- `exists_arithProg_subset_sumset`: main arithmetic progression in sumsets lemma.
- `exists_arithProg_subset_sumset_of_two_le`: specialization assuming `2 ≤ δ * M` and
  `δ * M ≤ (A i).card`.
- `exists_arithProg_subset_sumset_witness`: concrete non-vacuity sanity check.

## Source correspondence

Corresponds to `main.tex`, Section 2.4 ("Progressions in sumsets",
lines 361–434, `arXiv:2207.12874v2`), Lemma 2.12.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Modular Stabilization and Lifting Helpers -/

section SumsetHelpers

private lemma exists_stable_sum_subset {K m : ℕ} [NeZero m]
    {I : Finset (Fin K)} {Bbar : Fin K → Finset (ZMod m)}
    (hB0 : ∀ i ∈ I, (0 : ZMod m) ∈ Bbar i) :
    ∃ J₀ ⊆ I, #J₀ + 1 ≤ #(∑ j ∈ J₀, Bbar j) ∧
      ∀ i ∈ I, i ∉ J₀ → (∑ j ∈ J₀, Bbar j) + Bbar i = ∑ j ∈ J₀, Bbar j := by
  have hrec : ∀ n : ℕ, ∀ J : Finset (Fin K), J ⊆ I → m - #(∑ j ∈ J, Bbar j) = n →
      #J + 1 ≤ #(∑ j ∈ J, Bbar j) →
      ∃ J₀ ⊆ I, #J₀ + 1 ≤ #(∑ j ∈ J₀, Bbar j) ∧
        ∀ i ∈ I, i ∉ J₀ → (∑ j ∈ J₀, Bbar j) + Bbar i = ∑ j ∈ J₀, Bbar j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hJI hn hcard
      by_cases hstab : ∀ i ∈ I, i ∉ J → (∑ j ∈ J, Bbar j) + Bbar i = ∑ j ∈ J, Bbar j
      · exact ⟨J, hJI, hcard, hstab⟩
      · push Not at hstab
        obtain ⟨i, hiI, hiJ, hne⟩ := hstab
        let J' := insert i J
        have hJ'I : J' ⊆ I := insert_subset_iff.mpr ⟨hiI, hJI⟩
        have hsum_eq : ∑ j ∈ J', Bbar j = (∑ j ∈ J, Bbar j) + Bbar i := by
          rw [sum_insert hiJ, add_comm]
        have hsub : ∑ j ∈ J, Bbar j ⊆ ∑ j ∈ J', Bbar j := by
          rw [hsum_eq]
          exact subset_add_left _ (hB0 i hiI)
        have hssub : ∑ j ∈ J, Bbar j ⊂ ∑ j ∈ J', Bbar j :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hne (heq.trans hsum_eq).symm⟩
        have hlt_card : #(∑ j ∈ J, Bbar j) < #(∑ j ∈ J', Bbar j) := card_lt_card hssub
        have hle_m : #(∑ j ∈ J', Bbar j) ≤ m := by
          calc
            #(∑ j ∈ J', Bbar j) ≤ Fintype.card (ZMod m) := card_le_univ _
            _ = m := ZMod.card m
        have hlt_n : m - #(∑ j ∈ J', Bbar j) < n := by omega
        have hcard' : #J' + 1 ≤ #(∑ j ∈ J', Bbar j) := by
          rw [card_insert_of_notMem hiJ]
          omega
        exact ih (m - #(∑ j ∈ J', Bbar j)) hlt_n J' hJ'I rfl hcard'
  have h0_sum : (∑ j ∈ (∅ : Finset (Fin K)), Bbar j) = {(0 : ZMod m)} := by
    rw [sum_empty]
    rfl
  have h0_card : #(∅ : Finset (Fin K)) + 1 ≤ #(∑ j ∈ (∅ : Finset (Fin K)), Bbar j) := by
    rw [card_empty, h0_sum, card_singleton]
  exact hrec (m - #(∑ j ∈ (∅ : Finset (Fin K)), Bbar j)) ∅ (empty_subset _) rfl h0_card

private lemma exists_dvd_step_subset_sum {m : ℕ} (hm : 1 ≤ m) {S B : Finset (ZMod m)}
    (hS0 : (0 : ZMod m) ∈ S) (hStab : S + B = S) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∣ m ∧ d * #B ≤ m ∧ ∀ k : ℕ, ((k * d : ℕ) : ZMod m) ∈ S := by
  have hne : NeZero m := ⟨by omega⟩
  let H : AddSubgroup (ZMod m) := AddSubgroup.closure (B : Set (ZMod m))
  have hH_add : ∀ x ∈ H, ∀ s ∈ S, s + x ∈ S := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem b hb =>
      intro s hs
      rw [← hStab]
      exact add_mem_add hs hb
    | zero =>
      intro s hs
      simpa using hs
    | add x y _ _ ihx ihy =>
      intro s hs
      rw [← add_assoc]
      exact ihy (s + x) (ihx s hs)
    | neg x _ ih =>
      have hnsmul : ∀ k : ℕ, ∀ s ∈ S, s + k • x ∈ S := by
        intro k
        induction k with
        | zero =>
          intro s hs
          simpa using hs
        | succ k ihk =>
          intro s hs
          rw [succ_nsmul, add_comm (k • x) x, ← add_assoc]
          exact ihk (s + x) (ih s hs)
      have hm_zero : m • x = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hneg : -x = (m - 1) • x := by
        symm
        apply eq_neg_of_add_eq_zero_left
        rw [← succ_nsmul, Nat.sub_add_cancel hm, hm_zero]
      intro s hs
      rw [hneg]
      exact hnsmul (m - 1) s hs
  have hH_sub_S : ∀ x ∈ H, x ∈ S := fun x hx ↦ by
    simpa using hH_add x hx 0 hS0
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ZMod m) ∈ H :=
    ⟨m, hm, by rw [ZMod.natCast_self]; exact H.zero_mem⟩
  classical
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ (d : ZMod m) ∈ H := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  have hd_mem : (d : ZMod m) ∈ H := hd_spec.2
  have hd_dvd : d ∣ m := by
    by_contra hndvd
    have hrem_pos : 0 < m % d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
    have hrem_lt : m % d < d := Nat.mod_lt m hd_pos
    have hdiv : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have hcast : ((m % d : ℕ) : ZMod m) = -((m / d) • (d : ZMod m)) := by
      apply eq_neg_of_add_eq_zero_left
      have hsum : ((m % d : ℕ) : ZMod m) + (m / d) • (d : ZMod m) = (m : ZMod m) := by
        calc
          ((m % d : ℕ) : ZMod m) + (m / d) • (d : ZMod m)
              = ((d * (m / d) + m % d : ℕ) : ZMod m) := by
                  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
                  ring
          _ = (m : ZMod m) := by rw [hdiv]
      rwa [ZMod.natCast_self] at hsum
    have hrem_mem : ((m % d : ℕ) : ZMod m) ∈ H := by
      rw [hcast]
      exact H.neg_mem (H.nsmul_mem hd_mem (m / d))
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_mem⟩
  have hH_repr : ∀ y ∈ H, ∃ k < m / d, y = ((k * d : ℕ) : ZMod m) := by
    intro y hy
    have hy_lt : y.val < m := ZMod.val_lt y
    have hdiv : d * (y.val / d) + y.val % d = y.val := Nat.div_add_mod y.val d
    have hcast : ((y.val % d : ℕ) : ZMod m) = y - (y.val / d) • (d : ZMod m) := by
      apply eq_sub_of_add_eq
      calc
        ((y.val % d : ℕ) : ZMod m) + (y.val / d) • (d : ZMod m)
            = ((d * (y.val / d) + y.val % d : ℕ) : ZMod m) := by
                simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
                ring
        _ = (y.val : ZMod m) := by rw [hdiv]
        _ = y := ZMod.natCast_zmod_val y
    have hrem_mem : ((y.val % d : ℕ) : ZMod m) ∈ H := by
      rw [hcast]
      exact H.sub_mem hy (H.nsmul_mem hd_mem (y.val / d))
    have hrem_zero : y.val % d = 0 := by
      by_contra hnz
      exact Nat.find_min hex (Nat.mod_lt y.val hd_pos) ⟨Nat.pos_of_ne_zero hnz, hrem_mem⟩
    have hy_val_eq : y.val = (y.val / d) * d := by
      have hm_zero : y.val % d = 0 := hrem_zero
      calc
        y.val = d * (y.val / d) + y.val % d := hdiv.symm
        _ = d * (y.val / d) := by rw [hm_zero, add_zero]
        _ = (y.val / d) * d := mul_comm d (y.val / d)
    have hm_eq : m = (m / d) * d := (Nat.div_mul_cancel hd_dvd).symm
    have hk_lt : y.val / d < m / d := by
      have hmul_lt : (y.val / d) * d < (m / d) * d := by
        rw [← hy_val_eq, ← hm_eq]
        exact hy_lt
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    refine ⟨y.val / d, hk_lt, ?_⟩
    calc
      y = (y.val : ZMod m) := (ZMod.natCast_zmod_val y).symm
      _ = (((y.val / d) * d : ℕ) : ZMod m) := congrArg Nat.cast hy_val_eq
  have hB_sub : B ⊆ (Finset.range (m / d)).image fun k ↦ ((k * d : ℕ) : ZMod m) := by
    intro b hb
    obtain ⟨k, hk, hbk⟩ := hH_repr b (AddSubgroup.subset_closure hb)
    exact mem_image.mpr ⟨k, mem_range.mpr hk, hbk.symm⟩
  have hB_le : #B ≤ m / d := by
    calc
      #B ≤ #((Finset.range (m / d)).image fun k ↦ ((k * d : ℕ) : ZMod m)) := card_le_card hB_sub
      _ ≤ #(Finset.range (m / d)) := card_image_le
      _ = m / d := card_range (m / d)
  have hdB_le : d * #B ≤ m := by
    calc
      d * #B ≤ d * (m / d) := Nat.mul_le_mul_left d hB_le
      _ = m := Nat.mul_div_cancel' hd_dvd
  refine ⟨d, hd_pos, hd_dvd, hdB_le, fun k ↦ hH_sub_S _ ?_⟩
  have hkd : ((k * d : ℕ) : ZMod m) = k • (d : ZMod m) := by
    simp [nsmul_eq_mul]
  rw [hkd]
  exact H.nsmul_mem hd_mem k

private lemma card_image_zmod_of_Icc {m : ℕ} (hm : 1 ≤ m) {B : Finset ℤ}
    (h0 : (0 : ℤ) ∈ B) (hm_mem : (m : ℤ) ∈ B) (hsub : B ⊆ Icc 0 (m : ℤ)) :
    #(B.image (Int.castAddHom (ZMod m))) = #B - 1 := by
  let π : ℤ →+ ZMod m := Int.castAddHom (ZMod m)
  have hne : (0 : ℤ) ≠ (m : ℤ) := by omega
  have himg : B.image π = (B.erase (m : ℤ)).image π := by
    ext z
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxm : x = (m : ℤ)
      · subst hxm
        refine ⟨0, ⟨hne, h0⟩, ?_⟩
        simp [π]
      · exact ⟨x, ⟨hxm, hx⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, card_image_of_injOn, card_erase_of_mem hm_mem]
  intro x hx y hy hxy
  rw [mem_coe, mem_erase] at hx hy
  have hx_bound := mem_Icc.mp (hsub hx.2)
  have hy_bound := mem_Icc.mp (hsub hy.2)
  have hx_lt : x < (m : ℤ) := lt_of_le_of_ne hx_bound.2 hx.1
  have hy_lt : y < (m : ℤ) := lt_of_le_of_ne hy_bound.2 hy.1
  have hmod : x % (m : ℤ) = y % (m : ℤ) :=
    (ZMod.intCast_eq_intCast_iff' x y m).mp hxy
  rw [Int.emod_eq_of_lt hx_bound.1 hx_lt, Int.emod_eq_of_lt hy_bound.1 hy_lt] at hmod
  exact hmod

private lemma lift_arithProg_of_mod {K m d L : ℕ} {J₀ J₁ J₂ : Finset (Fin K)}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hd_dvd : d ∣ m)
    (hJ₀_card : #J₀ ≤ m - 1) (hJ₁_card : #J₁ = m) (hJ₂_card : #J₂ = L)
    (hd₀₁ : Disjoint J₀ J₁) (hd₀₂ : Disjoint J₀ J₂) (hd₁₂ : Disjoint J₁ J₂)
    {B : Fin K → Finset ℤ}
    (hB_bound : ∀ i ∈ J₀, ∀ b ∈ B i, 0 ≤ b ∧ b ≤ (m : ℤ))
    (hB_ends₁ : ∀ i ∈ J₁, (0 : ℤ) ∈ B i ∧ (m : ℤ) ∈ B i)
    (hB_ends₂ : ∀ i ∈ J₂, (0 : ℤ) ∈ B i ∧ (m : ℤ) ∈ B i)
    (hS : ∀ r : ℕ, ((r * d : ℕ) : ZMod m) ∈
      (∑ i ∈ J₀, B i).image (Int.castAddHom (ZMod m)))
    {j : ℕ} (hj : j < (L + 1) * (m / d)) :
    ((m : ℤ) ^ 2) + ((j * d : ℕ) : ℤ) ∈ ∑ i ∈ (J₀ ∪ J₁) ∪ J₂, B i := by
  let q₀ := m / d
  have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd
  have hq₀_mul : q₀ * d = m := Nat.div_mul_cancel hd_dvd
  let s := j / q₀
  let r := j % q₀
  have hs_le : s ≤ L := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj))
  have hr_lt : r < q₀ := Nat.mod_lt j hq₀_pos
  have hj_eq : j = s * q₀ + r := by
    rw [mul_comm s q₀]
    exact (Nat.div_add_mod j q₀).symm
  obtain ⟨x, hxJ₀, hx_mod⟩ := mem_image.mp (hS r)
  obtain ⟨f₀, hf₀, rfl⟩ := mem_finset_sum_iff.mp hxJ₀
  have hx_nonneg : 0 ≤ ∑ i ∈ J₀, f₀ i :=
    sum_nonneg fun i hi ↦ (hB_bound i hi (f₀ i) (hf₀ i hi)).1
  have hx_le : ∑ i ∈ J₀, f₀ i ≤ ((m - 1 : ℕ) : ℤ) * (m : ℤ) := by
    calc
      ∑ i ∈ J₀, f₀ i ≤ ∑ _i ∈ J₀, (m : ℤ) :=
        sum_le_sum fun i hi ↦ (hB_bound i hi (f₀ i) (hf₀ i hi)).2
      _ = (#J₀ : ℤ) * (m : ℤ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((m - 1 : ℕ) : ℤ) * (m : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀_card) (Int.natCast_nonneg m)
  have hdvd_diff : (m : ℤ) ∣ (∑ i ∈ J₀, f₀ i) - ((r * d : ℕ) : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h1 : (((r * d : ℕ) : ℤ) : ZMod m) = ((r * d : ℕ) : ZMod m) := by norm_cast
    have h2 : ((∑ i ∈ J₀, f₀ i : ℤ) : ZMod m) = Int.castAddHom (ZMod m) (∑ i ∈ J₀, f₀ i) := rfl
    rw [h1, h2, hx_mod]
  let q : ℤ := ((∑ i ∈ J₀, f₀ i) - ((r * d : ℕ) : ℤ)) / (m : ℤ)
  have hq_mul : (m : ℤ) * q = (∑ i ∈ J₀, f₀ i) - ((r * d : ℕ) : ℤ) :=
    Int.mul_ediv_cancel' hdvd_diff
  have hrd_lt : ((r * d : ℕ) : ℤ) < (m : ℤ) := by
    have hnat : r * d < q₀ * d := Nat.mul_lt_mul_of_pos_right hr_lt hd
    rw [hq₀_mul] at hnat
    exact_mod_cast hnat
  have hm_pos_int : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hq_nonneg : 0 ≤ q := by
    have hlt_neg : -(m : ℤ) < (m : ℤ) * q := by
      have : (0 : ℤ) ≤ ∑ i ∈ J₀, f₀ i := hx_nonneg
      linarith
    nlinarith
  have hq_le : q ≤ (m : ℤ) := by
    have hle_prod : (m : ℤ) * q ≤ ((m - 1 : ℕ) : ℤ) * (m : ℤ) := by
      have : (0 : ℤ) ≤ ((r * d : ℕ) : ℤ) := Int.natCast_nonneg _
      linarith
    have hsub_le : ((m - 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  let qnat : ℕ := q.toNat
  have hqnat_cast : (qnat : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
  have hqnat_le : qnat ≤ m := by exact_mod_cast hqnat_cast.symm ▸ hq_le
  have hy₁ : ((m - qnat : ℕ) : ℤ) * (m : ℤ) ∈ ∑ i ∈ J₁, B i :=
    natCast_mul_mem_finset_sum_of_zero_mem hB_ends₁ (by rw [hJ₁_card]; exact Nat.sub_le m qnat)
  have hy₂ : (s : ℤ) * (m : ℤ) ∈ ∑ i ∈ J₂, B i :=
    natCast_mul_mem_finset_sum_of_zero_mem hB_ends₂ (by rw [hJ₂_card]; exact hs_le)
  have hsum_union : ∑ i ∈ (J₀ ∪ J₁) ∪ J₂, B i =
      (∑ i ∈ J₀, B i) + (∑ i ∈ J₁, B i) + ∑ i ∈ J₂, B i := by
    have hd₀₁₂ : Disjoint (J₀ ∪ J₁) J₂ := disjoint_union_left.mpr ⟨hd₀₂, hd₁₂⟩
    rw [sum_union hd₀₁₂, sum_union hd₀₁]
  rw [hsum_union]
  have hmem_sum : (∑ i ∈ J₀, f₀ i) + ((m - qnat : ℕ) : ℤ) * (m : ℤ) + (s : ℤ) * (m : ℤ) ∈
      (∑ i ∈ J₀, B i) + (∑ i ∈ J₁, B i) + ∑ i ∈ J₂, B i :=
    add_mem_add (add_mem_add (sum_mem_finset_sum J₀ B hf₀) hy₁) hy₂
  have hcast_sub : ((m - qnat : ℕ) : ℤ) = (m : ℤ) - q := by
    rw [Nat.cast_sub hqnat_le, hqnat_cast]
  have hval_eq : (∑ i ∈ J₀, f₀ i) + ((m - qnat : ℕ) : ℤ) * (m : ℤ) + (s : ℤ) * (m : ℤ) =
      ((m : ℤ) ^ 2) + ((j * d : ℕ) : ℤ) := by
    have hj_cast : ((j * d : ℕ) : ℤ) = (s : ℤ) * (m : ℤ) + ((r * d : ℕ) : ℤ) := by
      have hm_nat : (s * q₀ + r) * d = s * m + r * d := by
        rw [add_mul, mul_assoc, hq₀_mul]
      calc
        ((j * d : ℕ) : ℤ) = (((s * q₀ + r) * d : ℕ) : ℤ) := by rw [hj_eq]
        _ = ((s * m + r * d : ℕ) : ℤ) := by rw [hm_nat]
        _ = (s : ℤ) * (m : ℤ) + ((r * d : ℕ) : ℤ) := by push_cast; ring
    rw [hcast_sub, hj_cast]
    linarith [hq_mul]
  rwa [hval_eq] at hmem_sum

end SumsetHelpers

/-! ### 2. Arithmetic Progressions in Sumsets (Lemma 2.12) -/

section MainSumsetLemma

/-- Given `δ > 0` and `B > 0`, there exist `C ≥ 1` and `d₀ ≥ 1` such that for any `K : ℕ`,
`M ≥ 0`, and family `A : Fin K → Finset ℤ` with `C * M ≤ K`, `A i ⊆ [-M, M]`, and
`|A i| ≥ max (δ * M) 2` for all `i : Fin K`, the sumset `∑ i : Fin K, A i` contains an
arithmetic progression `{a + j * d | 0 ≤ j ≤ B * M ^ 2}` with step `1 ≤ d ≤ d₀`. -/
theorem exists_arithProg_subset_sumset :
    ∀ {δ B : ℝ}, 0 < δ → 0 < B → ∃ (C : ℝ) (d₀ : ℕ), 1 ≤ C ∧ 1 ≤ d₀ ∧
      ∀ {K : ℕ} {M : ℝ} (A : Fin K → Finset ℤ),
        0 ≤ M →
        C * M ≤ (K : ℝ) →
        (∀ i : Fin K, ∀ x ∈ A i, -M ≤ (x : ℝ) ∧ (x : ℝ) ≤ M) →
        (∀ i : Fin K, δ * M ≤ ((A i).card : ℝ) ∧ 2 ≤ (A i).card) →
        ∃ (a : ℤ) (d : ℕ), 1 ≤ d ∧ d ≤ d₀ ∧
          ∀ j : ℕ, (j : ℝ) ≤ B * M ^ 2 → a + ((j * d : ℕ) : ℤ) ∈ ∑ i : Fin K, A i := by
  intro δ B hδ hB
  refine ⟨1 + 30 / δ + 108 * B / δ ^ 3, max 1 ⌈6 / δ⌉₊, ?_, le_max_left 1 _, ?_⟩
  · have h30 : 0 ≤ 30 / δ := by positivity
    have h108 : 0 ≤ 108 * B / δ ^ 3 := by positivity
    linarith
  intro K M A hM0 hKM hA_bound hA_card
  by_cases hK0 : K = 0
  · subst hK0
    have hM_eq0 : M = 0 := by
      have hC_pos : 0 < 1 + 30 / δ + 108 * B / δ ^ 3 := by positivity
      nlinarith
    refine ⟨0, 1, le_rfl, le_max_left 1 _, fun j hj ↦ ?_⟩
    rw [hM_eq0] at hj
    have hj_le : j ≤ 0 := by exact_mod_cast (show (j : ℝ) ≤ 0 by nlinarith)
    have hj0 : j = 0 := by omega
    subst hj0
    simp [Finset.mem_zero]
  · have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    obtain ⟨m, c, I, Bset, hM1, hm1, hm_lower, hm_le_2M, hI_card, hA'_zero, hB_sub_A', hB_props⟩ :=
      exists_common_filtered_sumset_family hK_pos hM0 hδ hA_bound hA_card
    have hM_pos : 0 < M := by linarith
    have hne_m : NeZero m := ⟨by omega⟩
    let π : ℤ →+ ZMod m := Int.castAddHom (ZMod m)
    let Bbar : Fin K → Finset (ZMod m) := fun i ↦ (Bset i).image π
    have hBbar_0 : ∀ i ∈ I, (0 : ZMod m) ∈ Bbar i := fun i hi ↦
      mem_image.mpr ⟨0, (hB_props i hi).2.1, by simp [π]⟩
    have hBbar_card : ∀ i ∈ I, #(Bbar i) = #(Bset i) - 1 := fun i hi ↦
      card_image_zmod_of_Icc hm1 (hB_props i hi).2.1 (hB_props i hi).2.2.1 (hB_props i hi).1
    have hBbar_real : ∀ i ∈ I, (δ / 6) * (m : ℝ) ≤ (#(Bbar i) : ℝ) := by
      intro i hi
      have hc2 := (hB_props i hi).2.2.2.1
      have hcast_sub : (#(Bbar i) : ℝ) = (#(Bset i) : ℝ) - 1 := by
        rw [hBbar_card i hi, Nat.cast_sub (by omega), Nat.cast_one]
      have hhalf : (#(Bset i) : ℝ) / 2 ≤ (#(Bset i) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (#(Bset i) : ℝ) := by exact_mod_cast hc2
        linarith
      have hBi := (hB_props i hi).2.2.2.2
      have hm_le : (δ / 6) * (m : ℝ) ≤ (δ / 3) * M := by nlinarith
      linarith
    obtain ⟨J₀, hJ₀I, hJ₀_card_lt, hJ₀_stab⟩ := exists_stable_sum_subset hBbar_0
    have hJ₀_le_m : #(∑ j ∈ J₀, Bbar j) ≤ m :=
      (card_le_univ _).trans_eq (ZMod.card m)
    have hJ₀_card : #J₀ ≤ m - 1 := by omega
    let L : ℕ := ⌈(18 * B / δ ^ 2) * M⌉₊
    have hL_lt : (L : ℝ) < (18 * B / δ ^ 2 + 1) * M := by
      have hceil_lt : (L : ℝ) < (18 * B / δ ^ 2) * M + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      nlinarith
    have hI_big : 2 * m + L ≤ #I := by
      have hsum_lt : ((2 * m + L : ℕ) : ℝ) < (#I : ℝ) := by
        have hC_mul : (5 + 18 * B / δ ^ 2) * M < (δ / 6) * (K : ℝ) := by
          have h2 : (δ / 6) * ((1 + 30 / δ + 108 * B / δ ^ 3) * M) ≤ (δ / 6) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hKM (by positivity)
          have hid : (δ / 6) * ((1 + 30 / δ + 108 * B / δ ^ 3) * M) =
              (δ / 6) * M + (5 + 18 * B / δ ^ 2) * M := by
            field_simp; ring
          have hpos_dM : 0 < (δ / 6) * M := by positivity
          linarith
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast hsum_lt : 2 * m + L < #I)
    have hI_diff1 : m ≤ #(I \ J₀) := by rw [card_sdiff_of_subset hJ₀I]; omega
    obtain ⟨J₁, hJ₁_sub, hJ₁_card⟩ := exists_subset_card_eq hI_diff1
    have hJ₁_I : J₁ ⊆ I := hJ₁_sub.trans sdiff_subset
    have hd₀₁ : Disjoint J₀ J₁ :=
      disjoint_left.mpr fun i hi0 hi1 ↦ (mem_sdiff.mp (hJ₁_sub hi1)).2 hi0
    obtain ⟨i₁, hi₁_J₁⟩ := card_pos.mp (by omega : 0 < #J₁)
    have hi₁_I : i₁ ∈ I := hJ₁_I hi₁_J₁
    have hi₁_nJ₀ : i₁ ∉ J₀ := (mem_sdiff.mp (hJ₁_sub hi₁_J₁)).2
    have hS0 : (0 : ZMod m) ∈ ∑ j ∈ J₀, Bbar j := by
      simpa using sum_mem_finset_sum J₀ Bbar fun j hj ↦ hBbar_0 j (hJ₀I hj)
    obtain ⟨d, hd1, hd_dvd, hdB_le, hkd_mem⟩ :=
      exists_dvd_step_subset_sum hm1 hS0 (hJ₀_stab i₁ hi₁_I hi₁_nJ₀)
    have hd_real : (d : ℝ) ≤ 6 / δ := by
      have hdB_real : (d : ℝ) * (#(Bbar i₁) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdB_le
      have hprod : (d : ℝ) * ((δ / 6) * (m : ℝ)) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_left (hBbar_real i₁ hi₁_I) (Nat.cast_nonneg d)).trans hdB_real
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hmul_le : (d : ℝ) * (δ / 6) ≤ 1 := by nlinarith
      exact (le_div_iff₀ hδ).mpr (by linarith)
    have hd_le_d0 : d ≤ max 1 ⌈6 / δ⌉₊ :=
      (by exact_mod_cast (hd_real.trans (Nat.le_ceil (6 / δ))) : d ≤ ⌈6 / δ⌉₊).trans
        (le_max_right 1 _)
    have hI_diff2 : L ≤ #((I \ J₀) \ J₁) := by
      rw [card_sdiff_of_subset hJ₁_sub, card_sdiff_of_subset hJ₀I, hJ₁_card]; omega
    obtain ⟨J₂, hJ₂_sub, hJ₂_card⟩ := exists_subset_card_eq hI_diff2
    have hJ₂_I : J₂ ⊆ I := hJ₂_sub.trans (sdiff_subset.trans sdiff_subset)
    have hd₀₂ : Disjoint J₀ J₂ :=
      disjoint_left.mpr fun i hi0 hi2 ↦ (mem_sdiff.mp (mem_sdiff.mp (hJ₂_sub hi2)).1).2 hi0
    have hd₁₂ : Disjoint J₁ J₂ :=
      disjoint_left.mpr fun i hi1 hi2 ↦ (mem_sdiff.mp (hJ₂_sub hi2)).2 hi1
    let q₀ : ℕ := m / d
    have hq₀_mul : q₀ * d = m := Nat.div_mul_cancel hd_dvd
    have hq₀_pos : 1 ≤ q₀ := Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd1
    have hq₀_lower : (δ ^ 2 / 18) * M ≤ (q₀ : ℝ) := by
      have hmul_eq : (d : ℝ) * (q₀ : ℝ) = (m : ℝ) := by exact_mod_cast (mul_comm q₀ d ▸ hq₀_mul)
      have hle2 : (δ / 3) * M ≤ (6 / δ) * (q₀ : ℝ) := hm_lower.trans <| by
        calc (m : ℝ) = (d : ℝ) * (q₀ : ℝ) := hmul_eq.symm
          _ ≤ (6 / δ) * (q₀ : ℝ) := mul_le_mul_of_nonneg_right hd_real (Nat.cast_nonneg q₀)
      have hmul_δ : (δ / 6) * ((δ / 3) * M) ≤ (δ / 6) * ((6 / δ) * (q₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hle2 (by positivity)
      have hid1 : (δ / 6) * ((δ / 3) * M) = (δ ^ 2 / 18) * M := by ring
      have hid2 : (δ / 6) * ((6 / δ) * (q₀ : ℝ)) = (q₀ : ℝ) := by field_simp
      linarith
    have hS_img : ∀ r : ℕ, ((r * d : ℕ) : ZMod m) ∈ (∑ i ∈ J₀, Bset i).image π := fun r ↦ by
      rw [image_addMonoidHom_finset_sum π J₀ Bset]
      exact hkd_mem r
    refine ⟨((m : ℤ) ^ 2) + ∑ i : Fin K, c i, d, hd1, hd_le_d0, fun j hj ↦ ?_⟩
    have hj_lt : j < (L + 1) * q₀ := by
      have hL_ge : (18 * B / δ ^ 2) * M ≤ (L : ℝ) := Nat.le_ceil _
      have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pos
      have hprod_ge : B * M ^ 2 ≤ (L : ℝ) * (q₀ : ℝ) := by
        calc B * M ^ 2 = ((18 * B / δ ^ 2) * M) * ((δ ^ 2 / 18) * M) := by field_simp
          _ ≤ (L : ℝ) * (q₀ : ℝ) := mul_le_mul hL_ge hq₀_lower (by positivity) (by positivity)
      have hsucc : ((L + 1 : ℕ) : ℝ) * (q₀ : ℝ) = (L : ℝ) * (q₀ : ℝ) + (q₀ : ℝ) := by
        push_cast; ring
      exact_mod_cast (by linarith : (j : ℝ) < ((L + 1 : ℕ) : ℝ) * (q₀ : ℝ))
    have hmem_B : ((m : ℤ) ^ 2) + ((j * d : ℕ) : ℤ) ∈ ∑ i ∈ (J₀ ∪ J₁) ∪ J₂, Bset i :=
      lift_arithProg_of_mod hm1 hd1 hd_dvd hJ₀_card hJ₁_card hJ₂_card hd₀₁ hd₀₂ hd₁₂
        (fun i hi b hb ↦ mem_Icc.mp ((hB_props i (hJ₀I hi)).1 hb))
        (fun i hi ↦ ⟨(hB_props i (hJ₁_I hi)).2.1, (hB_props i (hJ₁_I hi)).2.2.1⟩)
        (fun i hi ↦ ⟨(hB_props i (hJ₂_I hi)).2.1, (hB_props i (hJ₂_I hi)).2.2.1⟩)
        hS_img hj_lt
    have hmem_A' : ((m : ℤ) ^ 2) + ((j * d : ℕ) : ℤ) ∈ ∑ i : Fin K, ((-c i) +ᵥ A i) :=
      sum_mono_of_zero_mem (subset_univ _) (fun i _ ↦ hB_sub_A' i)
        (fun i _ _ ↦ hA'_zero i) hmem_B
    have hmem_A : (((m : ℤ) ^ 2) + ((j * d : ℕ) : ℤ)) + ∑ i : Fin K, c i ∈ ∑ i : Fin K, A i :=
      mem_finset_sum_vadd_neg_iff.mp hmem_A'
    have hadd_eq : (((m : ℤ) ^ 2) + ((j * d : ℕ) : ℤ)) + ∑ i : Fin K, c i =
        ((m : ℤ) ^ 2 + ∑ i : Fin K, c i) + ((j * d : ℕ) : ℤ) := by ring
    rwa [← hadd_eq]

/-- Literal `|A i| ≥ δ M ≥ 2` form of `exists_arithProg_subset_sumset`: given `δ > 0`
and `B > 0`, there exist `C ≥ 1` and `d₀ ≥ 1` such that any family `A : Fin K → Finset ℤ` in
`[-M, M]` with `C * M ≤ K`, `2 ≤ δ * M`, and `δ * M ≤ (A i).card` has an arithmetic progression
of step `1 ≤ d ≤ d₀` and length `B * M ^ 2` inside `∑ i : Fin K, A i`. -/
theorem exists_arithProg_subset_sumset_of_two_le :
    ∀ {δ B : ℝ}, 0 < δ → 0 < B → ∃ (C : ℝ) (d₀ : ℕ), 1 ≤ C ∧ 1 ≤ d₀ ∧
      ∀ {K : ℕ} {M : ℝ} (A : Fin K → Finset ℤ),
        C * M ≤ (K : ℝ) →
        2 ≤ δ * M →
        (∀ i : Fin K, ∀ x ∈ A i, -M ≤ (x : ℝ) ∧ (x : ℝ) ≤ M) →
        (∀ i : Fin K, δ * M ≤ ((A i).card : ℝ)) →
        ∃ (a : ℤ) (d : ℕ), 1 ≤ d ∧ d ≤ d₀ ∧
          ∀ j : ℕ, (j : ℝ) ≤ B * M ^ 2 → a + ((j * d : ℕ) : ℤ) ∈ ∑ i : Fin K, A i := by
  intro δ B hδ hB
  obtain ⟨C, d₀, hC, hd₀, hmain⟩ := exists_arithProg_subset_sumset hδ hB
  refine ⟨C, d₀, hC, hd₀, fun {K} {M} A hKM h2M hbound hcard ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    have h2 : 0 ≤ δ * M := by linarith
    exact nonneg_of_mul_nonneg_right h2 hδ
  have hcard' : ∀ i : Fin K, δ * M ≤ ((A i).card : ℝ) ∧ 2 ≤ (A i).card := fun i ↦
    ⟨hcard i, by exact_mod_cast h2M.trans (hcard i)⟩
  exact hmain A hM0 hKM hbound hcard'

/-- Concrete non-vacuity sanity check for `exists_arithProg_subset_sumset`: instantiating
`δ = 1`, `B = 1`, `M = 2`, `K = ⌈2 * C⌉₊ + 1`, and the non-interval set `{-2, -1, 2}` satisfies
every hypothesis of `exists_arithProg_subset_sumset` and produces an arithmetic progression of
step `1 ≤ d ≤ d₀` and length at least `4` in the sumset. -/
theorem exists_arithProg_subset_sumset_witness :
    ∃ (C : ℝ) (d₀ K : ℕ) (a : ℤ) (d : ℕ),
      1 ≤ C ∧ 1 ≤ d₀ ∧ 1 ≤ K ∧ C * 2 ≤ (K : ℝ) ∧ 1 ≤ d ∧ d ≤ d₀ ∧
      ∀ j : ℕ, (j : ℝ) ≤ 1 * (2 : ℝ) ^ 2 →
        a + ((j * d : ℕ) : ℤ) ∈ ∑ _i : Fin K, ({-2, -1, 2} : Finset ℤ) := by
  obtain ⟨C, d₀, hC, hd₀, hmain⟩ :=
    exists_arithProg_subset_sumset (δ := 1) (B := 1) one_pos one_pos
  let K : ℕ := ⌈C * 2⌉₊ + 1
  have hKM : C * 2 ≤ (K : ℝ) := by
    have hceil : C * 2 ≤ (⌈C * 2⌉₊ : ℝ) := Nat.le_ceil _
    push_cast [K]
    linarith
  have hbound : ∀ _i : Fin K, ∀ x ∈ ({-2, -1, 2} : Finset ℤ),
      -(2 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (2 : ℝ) := by
    intro _ x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hcard : ∀ _i : Fin K, (1 : ℝ) * 2 ≤ (({-2, -1, 2} : Finset ℤ).card : ℝ) ∧
      2 ≤ ({-2, -1, 2} : Finset ℤ).card := by
    intro _
    have h3 : ({-2, -1, 2} : Finset ℤ).card = 3 := by decide
    rw [h3]
    constructor <;> norm_num
  obtain ⟨a, d, hd1, hdd0, hap⟩ :=
    hmain (fun _ : Fin K ↦ ({-2, -1, 2} : Finset ℤ)) (by norm_num) hKM hbound hcard
  exact ⟨C, d₀, K, a, d, hC, hd₀, Nat.succ_pos _, hKM, hd1, hdd0, hap⟩

end MainSumsetLemma

end Papers.arxiv_2207_12874
