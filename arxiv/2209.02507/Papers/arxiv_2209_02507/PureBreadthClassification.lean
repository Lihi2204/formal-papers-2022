module

public import Papers.arxiv_2209_02507.GradedCosets
public import Papers.arxiv_2209_02507.CodimTwoSubBreadth
public import Papers.arxiv_2209_02507.SmallBreadth
public import Papers.arxiv_2209_02507.CentralizerReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Pure Superbreadth `(2, 0)` and `(0, 2)` Nilpotent Lie Superalgebras

This module formalizes Theorems 4.1 and 4.2 of Shamsaki, Niroomand, and Ladra (`arXiv:2209.02507`),
proved under standard Lean axioms:

- **Theorem 4.1 (`main.tex:764`)**: A finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` over a
  field of characteristic `≠ 2` has `b(L) = (2, 0)` if and only if `superdim [L, L] = (2, 0)`, or
  `superdim [L, L] = (3, 0)` and `quotSuperdim (Z(L)) ∈ {(0, 2), (3, 0)}`.
- **Theorem 4.2 (`main.tex:822`)**: `(L, ℒ)` has `b(L) = (0, 2)` if and only if
  `superdim [L, L] = (0, 2)`.

## Main declarations

- `Papers.arxiv_2209_02507.hasSuperbreadth_two_zero_iff`: Theorem 4.1 (`main.tex:764`).
- `Papers.arxiv_2209_02507.hasSuperbreadth_zero_two_iff`: Theorem 4.2 (`main.tex:822`).

## Source correspondence

- `main.tex` (`arXiv:2209.02507`, Section 4, lines 762–832):
  Theorem 4.1 (`main.tex:764–821`) and Theorem 4.2 (`main.tex:822–833`).

## Formalization notes

- None for Theorems 4.1 and 4.2.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

/-! ### Theorem 4.1 (`main.tex:764–821`): Superbreadth `(2, 0)` -/

section Theorem4_1

variable {K L : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private lemma finrank_derived_le_two_of_odd_three_coset_indep
    (htot2 : totalBreadth ℒ = 2) {v₁ v₂ v₃ : L}
    (hv1 : v₁ ∈ ℒ 1) (hv2 : v₂ ∈ ℒ 1) (hv3 : v₃ ∈ ℒ 1)
    (hv11 : bracket ℒ v₁ v₁ = 0)
    (hD_le : derivedSubmodule ℒ ≤ Submodule.span K
      ({bracket ℒ v₁ v₂, bracket ℒ v₁ v₃, bracket ℒ v₂ v₃,
        bracket ℒ v₂ v₂, bracket ℒ v₃ v₃} : Set L))
    (h12 : LinIndep2 (K := K) (bracket ℒ v₁ v₂) (bracket ℒ v₁ v₃)) :
    Module.finrank K (derivedSubmodule ℒ) ≤ 2 := by
  set w₁ := bracket ℒ v₁ v₂; set w₂ := bracket ℒ v₁ v₃; set w₃ := bracket ℒ v₂ v₃
  set s₂ := bracket ℒ v₂ v₂; set s₃ := bracket ℒ v₃ v₃
  have hw21 : bracket ℒ v₂ v₁ = w₁ := bracket_odd_comm ℒ hv1 hv2
  have hw31 : bracket ℒ v₃ v₁ = w₂ := bracket_odd_comm ℒ hv1 hv3
  have hw32 : bracket ℒ v₃ v₂ = w₃ := bracket_odd_comm ℒ hv2 hv3
  have hle_ad (x : L) : Module.finrank K (LinearMap.range (ad ℒ x)) ≤ 2 := by
    rw [← elemBreadth_def, ← htot2]; exact elemBreadth_le_totalBreadth ℒ x
  have hmem_ad {x y z : L} (h : bracket ℒ x y = z) : z ∈ LinearMap.range (ad ℒ x) := ⟨y, h⟩
  have hspan_eq {x a b : L} (ha : a ∈ LinearMap.range (ad ℒ x))
      (hb : b ∈ LinearMap.range (ad ℒ x)) (hab : LinIndep2 (K := K) a b) :=
    span_pair_eq_range_ad ℒ htot2 ha hb hab
  have hw₃_mem : w₃ ∈ Submodule.span K ({w₁, w₂} : Set L) := by
    by_contra hw₃_not
    have h123 : LinIndep3 (K := K) w₁ w₂ w₃ := linIndep3_of_linIndep2_not_mem_span h12 hw₃_not
    have hsq_lin (u₂ u₃ : L) (hu2 : u₂ ∈ ℒ 1) (hu3 : u₃ ∈ ℒ 1)
        (hli : LinIndep3 (K := K) (bracket ℒ v₁ u₂) (bracket ℒ v₁ u₃) (bracket ℒ u₂ u₃)) :
        ∃ c : K, bracket ℒ u₂ u₂ = c • bracket ℒ v₁ u₂ := by
      set a₁ := bracket ℒ v₁ u₂; set a₂ := bracket ℒ v₁ u₃; set a₃ := bracket ℒ u₂ u₃
      set q₂ := bracket ℒ u₂ u₂
      have ha21 : bracket ℒ u₂ v₁ = a₁ := bracket_odd_comm ℒ hv1 hu2
      have ha31 : bracket ℒ u₃ v₁ = a₂ := bracket_odd_comm ℒ hv1 hu3
      have hplus_li : LinIndep2 (K := K) a₁ (a₂ + a₃) := LinIndep2.mk fun a b h ↦ by
        rcases hli.elim (a := a) (b := b) (c := b) (by rw [← h]; module) with ⟨ha, hb, _⟩
        exact ⟨ha, hb⟩
      have hminus_li : LinIndep2 (K := K) a₁ (a₂ - a₃) := LinIndep2.mk fun a b h ↦ by
        rcases hli.elim (a := a) (b := b) (c := -b) (by rw [← h]; module) with ⟨ha, hb, _⟩
        exact ⟨ha, hb⟩
      have hsp_p := hspan_eq
        (hmem_ad (x := v₁ + u₂) (y := v₁) (by
          simp only [map_add, LinearMap.add_apply, hv11, ha21, zero_add]))
        (hmem_ad (x := v₁ + u₂) (y := u₃) (by simp only [map_add, LinearMap.add_apply]; rfl))
        hplus_li
      have hq2_p : q₂ ∈ Submodule.span K ({a₁, a₂ + a₃} : Set L) := by
        rw [hsp_p]
        have h1 : a₁ + q₂ ∈ LinearMap.range (ad ℒ (v₁ + u₂)) :=
          hmem_ad (y := u₂) (by simp only [map_add, LinearMap.add_apply]; rfl)
        have h2 : a₁ ∈ LinearMap.range (ad ℒ (v₁ + u₂)) := by
          rw [← hsp_p]; exact Submodule.subset_span (by simp)
        simpa [add_sub_cancel_left] using (LinearMap.range (ad ℒ (v₁ + u₂))).sub_mem h1 h2
      have hsp_m := hspan_eq
        (hmem_ad (x := v₁ - u₂) (y := -v₁) (by
          simp only [map_sub, map_neg, LinearMap.sub_apply, hv11, ha21]; module))
        (hmem_ad (x := v₁ - u₂) (y := u₃) (by simp only [map_sub, LinearMap.sub_apply]; rfl))
        hminus_li
      have hq2_m : q₂ ∈ Submodule.span K ({a₁, a₂ - a₃} : Set L) := by
        rw [hsp_m]
        have h1 : a₁ - q₂ ∈ LinearMap.range (ad ℒ (v₁ - u₂)) :=
          hmem_ad (y := u₂) (by simp only [map_sub, LinearMap.sub_apply]; rfl)
        have h2 : a₁ ∈ LinearMap.range (ad ℒ (v₁ - u₂)) := by
          rw [← hsp_m]; exact Submodule.subset_span (by simp)
        simpa [sub_sub_cancel] using (LinearMap.range (ad ℒ (v₁ - u₂))).sub_mem h2 h1
      rw [Submodule.mem_span_pair] at hq2_p hq2_m
      rcases hq2_p with ⟨c₁, d₁, hc1⟩; rcases hq2_m with ⟨c₂, d₂, hc2⟩
      have hdiff : (c₁ - c₂) • a₁ + (d₁ - d₂) • a₂ + (d₁ + d₂) • a₃ = 0 := by
        have h0 : (c₁ • a₁ + d₁ • (a₂ + a₃)) - (c₂ • a₁ + d₂ • (a₂ - a₃)) = 0 := by
          rw [hc1, hc2, sub_self]
        rw [← h0]; module
      rcases hli.elim hdiff with ⟨_, hd_sub, hd_add⟩
      have hd1 : d₁ = 0 :=
        (mul_eq_zero.mp (by linear_combination hd_sub + hd_add : (2 : K) * d₁ = 0)).resolve_left
          (NeZero.ne (2 : K))
      exact ⟨c₁, by rw [← hc1, hd1, zero_smul, add_zero]⟩
    rcases hsq_lin v₂ v₃ hv2 hv3 h123 with ⟨c₁, hs2_eq⟩
    have h132 : LinIndep3 (K := K) w₂ w₁ w₃ := LinIndep3.mk fun a b c h ↦ by
      rcases h123.elim (a := b) (b := a) (c := c) (by rw [← h]; module) with ⟨hb, ha, hc⟩
      exact ⟨ha, hb, hc⟩
    rcases hsq_lin v₃ v₂ hv3 hv2 (by
      simpa only [w₁, w₂, w₃, bracket_odd_comm ℒ hv2 hv3] using h132) with ⟨c₃, hs3_eq⟩
    have h4 : (2 + c₁ + c₃) + (2 - c₁ - c₃) = (2 : K) * 2 := by ring
    have h4_ne : (2 + c₁ + c₃) + (2 - c₁ - c₃) ≠ 0 := by
      rw [h4]; exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
    by_cases hden1 : 2 + c₁ + c₃ ≠ 0
    · let x := v₁ + v₂ + v₃
      have hli_x :
          LinIndep3 (K := K) (w₁ + w₂) ((1 + c₁) • w₁ + w₃) ((1 + c₃) • w₂ + w₃) :=
        LinIndep3.mk fun a b c h ↦ by
          rcases h123.elim (a := a + b * (1 + c₁)) (b := a + c * (1 + c₃)) (c := b + c)
            (by rw [← h]; module) with ⟨h1, h2, h3⟩
          have hb0 : b = 0 := (mul_eq_zero.mp (by
            linear_combination h1 - h2 + (1 + c₃) * h3 : b * (2 + c₁ + c₃) = 0)).resolve_right
            hden1
          have hc0 : c = 0 := eq_of_sub_eq_zero (by linear_combination h3 - hb0)
          exact ⟨eq_of_sub_eq_zero (by linear_combination h1 - (1 + c₁) * hb0), hb0, hc0⟩
      have h3le := three_le_finrank_of_linIndep3
        (hmem_ad (x := x) (y := v₁) (by
          simp only [x, map_add, LinearMap.add_apply, hv11, hw21, hw31, zero_add]))
        (hmem_ad (x := x) (y := v₂) (by
          have : bracket ℒ x v₂ = (1 + c₁) • w₁ + w₃ := by
            simp only [x, map_add, LinearMap.add_apply, hw32, hs2_eq]; module
          exact this))
        (hmem_ad (x := x) (y := v₃) (by
          have : bracket ℒ x v₃ = (1 + c₃) • w₂ + w₃ := by
            simp only [x, map_add, LinearMap.add_apply, hs3_eq]; module
          exact this))
        hli_x
      have hle2 := hle_ad x; omega
    · push Not at hden1
      have hden2 : 2 - c₁ - c₃ ≠ 0 := fun h ↦ h4_ne (by rw [hden1, h, add_zero])
      let x := v₁ - v₂ - v₃
      have hli_x :
          LinIndep3 (K := K) (-w₁ - w₂) ((1 - c₁) • w₁ - w₃) ((1 - c₃) • w₂ - w₃) :=
        LinIndep3.mk fun a b c h ↦ by
          rcases h123.elim (a := -a + b * (1 - c₁)) (b := -a + c * (1 - c₃)) (c := -b - c)
            (by rw [← h]; module) with ⟨h1, h2, h3⟩
          have hb0 : b = 0 := (mul_eq_zero.mp (by
            linear_combination h1 - h2 - (1 - c₃) * h3 : b * (2 - c₁ - c₃) = 0)).resolve_right
            hden2
          have hc0 : c = 0 := eq_of_sub_eq_zero (by linear_combination -h3 - hb0)
          exact ⟨eq_of_sub_eq_zero (by linear_combination -h1 + (1 - c₁) * hb0), hb0, hc0⟩
      have h3le := three_le_finrank_of_linIndep3
        (hmem_ad (x := x) (y := v₁) (by
          have : bracket ℒ x v₁ = -w₁ - w₂ := by
            simp only [x, map_sub, LinearMap.sub_apply, hv11, hw21, hw31]; module
          exact this))
        (hmem_ad (x := x) (y := v₂) (by
          have : bracket ℒ x v₂ = (1 - c₁) • w₁ - w₃ := by
            simp only [x, map_sub, LinearMap.sub_apply, hw32, hs2_eq]; module
          exact this))
        (hmem_ad (x := x) (y := v₃) (by
          have : bracket ℒ x v₃ = (1 - c₃) • w₂ - w₃ := by
            simp only [x, map_sub, LinearMap.sub_apply, hs3_eq]; module
          exact this))
        hli_x
      have hle2 := hle_ad x; omega
  have hs_in_span {u₂ u₃ : L} (hu2 : u₂ ∈ ℒ 1) (hu3 : u₃ ∈ ℒ 1)
      (hli : LinIndep2 (K := K) (bracket ℒ v₁ u₂) (bracket ℒ v₁ u₃))
      (hbr23 : bracket ℒ u₂ u₃ ∈ Submodule.span K ({bracket ℒ v₁ u₂, bracket ℒ v₁ u₃} : Set L)) :
      bracket ℒ u₂ u₂ ∈ Submodule.span K ({bracket ℒ v₁ u₂, bracket ℒ v₁ u₃} : Set L) := by
    set a₁ := bracket ℒ v₁ u₂; set a₂ := bracket ℒ v₁ u₃; set a₃ := bracket ℒ u₂ u₃
    set q₂ := bracket ℒ u₂ u₂
    have ha21 : bracket ℒ u₂ v₁ = a₁ := bracket_odd_comm ℒ hv1 hu2
    have hor : a₂ + a₃ ∉ (K ∙ a₁) ∨ a₂ - a₃ ∉ (K ∙ a₁) := by
      by_contra hboth; push Not at hboth
      have h2a3 : (2 : K) • a₃ ∈ (K ∙ a₁) := by
        have hsub := (K ∙ a₁).sub_mem hboth.1 hboth.2
        have heq : (a₂ + a₃) - (a₂ - a₃) = (2 : K) • a₃ := by module
        rwa [heq] at hsub
      have ha3_sp : a₃ ∈ (K ∙ a₁) := by
        simpa [smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K))] using
          (K ∙ a₁).smul_mem (2 : K)⁻¹ h2a3
      have ha2_sp : a₂ ∈ (K ∙ a₁) := by
        simpa [add_sub_cancel_right] using (K ∙ a₁).sub_mem hboth.1 ha3_sp
      rcases Submodule.mem_span_singleton.mp ha2_sp with ⟨c, hc⟩
      exact one_ne_zero (hli.elim (a := -c) (b := 1) (by rw [← hc]; module)).2
    have hstep (ε : K) (hε : ε = 1 ∨ ε = -1) (hnot : a₂ + ε • a₃ ∉ (K ∙ a₁)) :
        q₂ ∈ Submodule.span K ({a₁, a₂} : Set L) := by
      have ha1_ne : a₁ ≠ 0 := fun h0 ↦ one_ne_zero (hli.elim (a := 1) (b := 0) (by simp [h0])).1
      have hsp := hspan_eq
        (hmem_ad (x := v₁ + ε • u₂) (y := ε • v₁) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv11, ha21]
          rcases hε with rfl | rfl <;> module))
        (hmem_ad (x := v₁ + ε • u₂) (y := u₃) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; rfl))
        (linIndep2_of_ne_zero_not_mem_span ha1_ne hnot)
      have hmem1 : a₁ + ε • q₂ ∈ Submodule.span K ({a₁, a₂ + ε • a₃} : Set L) := by
        rw [hsp]; exact hmem_ad (x := v₁ + ε • u₂) (y := u₂) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; rfl)
      have hsub_le : Submodule.span K ({a₁, a₂ + ε • a₃} : Set L) ≤
          Submodule.span K ({a₁, a₂} : Set L) := Submodule.span_le.mpr (by
        rintro z (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.smul_mem _ ε hbr23))
      have hmem2 := hsub_le hmem1
      have hq2_eq : q₂ = ε • ((a₁ + ε • q₂) - a₁) := by rcases hε with rfl | rfl <;> module
      rw [hq2_eq]
      exact Submodule.smul_mem _ ε (Submodule.sub_mem _ hmem2 (Submodule.subset_span (by simp)))
    rcases hor with hp | hm
    · exact hstep 1 (Or.inl rfl) (by simpa using hp)
    · exact hstep (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using hm)
  have hs2_mem : s₂ ∈ Submodule.span K ({w₁, w₂} : Set L) := hs_in_span hv2 hv3 h12 hw₃_mem
  have hs3_mem : s₃ ∈ Submodule.span K ({w₁, w₂} : Set L) := by
    have h21 : LinIndep2 (K := K) w₂ w₁ := LinIndep2.mk fun a b h ↦ by
      rcases h12.elim (a := b) (b := a) (by rw [← h]; module) with ⟨hb, ha⟩; exact ⟨ha, hb⟩
    have hw3_21 : w₃ ∈ Submodule.span K ({w₂, w₁} : Set L) := by
      have hsp_eq : Submodule.span K ({w₁, w₂} : Set L) = Submodule.span K ({w₂, w₁} : Set L) := by
        rw [Set.pair_comm]
      rwa [← hsp_eq]
    have h := hs_in_span hv3 hv2 h21 (by rw [bracket_odd_comm ℒ hv2 hv3]; exact hw3_21)
    rwa [Set.pair_comm] at h
  have hle_sp : derivedSubmodule ℒ ≤ Submodule.span K ({w₁, w₂} : Set L) :=
    hD_le.trans (Submodule.span_le.mpr (by
      rintro z (rfl | rfl | rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact hw₃_mem
      · exact hs2_mem
      · exact hs3_mem))
  exact (Submodule.finrank_mono hle_sp).trans (finrank_span_pair_le (K := K) w₁ w₂)

private lemma finrank_derived_le_two_of_odd_three_coset_dep
    (htot2 : totalBreadth ℒ = 2) {v₁ v₂ v₃ : L}
    (hv1 : v₁ ∈ ℒ 1) (hv2 : v₂ ∈ ℒ 1) (hv3 : v₃ ∈ ℒ 1)
    (hv11 : bracket ℒ v₁ v₁ = 0)
    (hD_le : derivedSubmodule ℒ ≤ Submodule.span K
      ({bracket ℒ v₁ v₂, bracket ℒ v₁ v₃, bracket ℒ v₂ v₃,
        bracket ℒ v₂ v₂, bracket ℒ v₃ v₃} : Set L))
    (hne : bracket ℒ v₁ v₂ ≠ 0 ∨ bracket ℒ v₁ v₃ ≠ 0)
    (hdep : ¬ LinIndep2 (K := K) (bracket ℒ v₁ v₂) (bracket ℒ v₁ v₃)) :
    Module.finrank K (derivedSubmodule ℒ) ≤ 2 := by
  have hle_ad (x : L) : Module.finrank K (LinearMap.range (ad ℒ x)) ≤ 2 := by
    rw [← elemBreadth_def, ← htot2]; exact elemBreadth_le_totalBreadth ℒ x
  have hmem_ad {x y z : L} (h : bracket ℒ x y = z) : z ∈ LinearMap.range (ad ℒ x) := ⟨y, h⟩
  have hspan_eq {x a b : L} (ha : a ∈ LinearMap.range (ad ℒ x))
      (hb : b ∈ LinearMap.range (ad ℒ x)) (hab : LinIndep2 (K := K) a b) :=
    span_pair_eq_range_ad ℒ htot2 ha hb hab
  have hcore : ∀ {u₂ u₃ : L}, u₂ ∈ ℒ 1 → u₃ ∈ ℒ 1 → bracket ℒ v₁ u₂ ≠ 0 →
      (∃ c : K, bracket ℒ v₁ u₃ = c • bracket ℒ v₁ u₂) →
      derivedSubmodule ℒ ≤ Submodule.span K
        ({bracket ℒ v₁ u₂, bracket ℒ v₁ u₃, bracket ℒ u₂ u₃,
          bracket ℒ u₂ u₂, bracket ℒ u₃ u₃} : Set L) →
      Module.finrank K (derivedSubmodule ℒ) ≤ 2 := by
    intro u₂ u₃ hu2 hu3 hw1_ne ⟨c, hw2_eq⟩ hD_sub
    set w₁ := bracket ℒ v₁ u₂; set w₂ := bracket ℒ v₁ u₃; set w₃ := bracket ℒ u₂ u₃
    set s₂ := bracket ℒ u₂ u₂; set s₃ := bracket ℒ u₃ u₃
    have hw21 : bracket ℒ u₂ v₁ = w₁ := bracket_odd_comm ℒ hv1 hu2
    have hw31 : bracket ℒ u₃ v₁ = w₂ := bracket_odd_comm ℒ hv1 hu3
    have hw32 : bracket ℒ u₃ u₂ = w₃ := bracket_odd_comm ℒ hu2 hu3
    by_cases hboth_kw1 : w₃ ∈ (K ∙ w₁) ∧ s₂ ∈ (K ∙ w₁)
    · have hs3_case (ε : K) (hε : ε = 1 ∨ ε = -1) (hε_ne : w₁ + ε • w₃ ≠ 0)
          (hε_mem : w₁ + ε • w₃ ∈ (K ∙ w₁)) : Module.finrank K (derivedSubmodule ℒ) ≤ 2 := by
        rcases Submodule.mem_span_singleton.mp hε_mem with ⟨α, hα⟩
        have hα_ne : α ≠ 0 := fun h0 ↦ hε_ne (by rw [← hα, h0, zero_smul])
        have hw1_in : w₁ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) := by
          have hm : w₁ + ε • w₃ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) :=
            hmem_ad (y := u₂) (by
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw32]; rfl)
          rw [← hα] at hm
          simpa [smul_smul, inv_mul_cancel₀ hα_ne] using
            (LinearMap.range (ad ℒ (v₁ + ε • u₃))).smul_mem α⁻¹ hm
        have hs3_in : s₃ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) := by
          have hm : c • w₁ + ε • s₃ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) :=
            hmem_ad (y := u₃) (by
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
                w₂, hw2_eq]; rfl)
          have hsub := (LinearMap.range (ad ℒ (v₁ + ε • u₃))).sub_mem hm
            ((LinearMap.range (ad ℒ (v₁ + ε • u₃))).smul_mem c hw1_in)
          rw [add_sub_cancel_left] at hsub
          have heq : s₃ = ε • (ε • s₃) := by rcases hε with rfl | rfl <;> module
          rw [heq]; exact (LinearMap.range (ad ℒ (v₁ + ε • u₃))).smul_mem ε hsub
        have hle_rg : derivedSubmodule ℒ ≤ LinearMap.range (ad ℒ (v₁ + ε • u₃)) :=
          hD_sub.trans (Submodule.span_le.mpr (by
            rintro z (rfl | rfl | rfl | rfl | rfl)
            · exact hw1_in
            · rw [hw2_eq]; exact (LinearMap.range _).smul_mem c hw1_in
            · rcases Submodule.mem_span_singleton.mp hboth_kw1.1 with ⟨r, hr⟩
              rw [← hr]; exact (LinearMap.range _).smul_mem r hw1_in
            · rcases Submodule.mem_span_singleton.mp hboth_kw1.2 with ⟨r, hr⟩
              rw [← hr]; exact (LinearMap.range _).smul_mem r hw1_in
            · exact hs3_in))
        exact (Submodule.finrank_mono hle_rg).trans (hle_ad (v₁ + ε • u₃))
      have hm_p : w₁ + w₃ ∈ (K ∙ w₁) :=
        (K ∙ w₁).add_mem (Submodule.mem_span_singleton_self w₁) hboth_kw1.1
      have hm_m : w₁ - w₃ ∈ (K ∙ w₁) :=
        (K ∙ w₁).sub_mem (Submodule.mem_span_singleton_self w₁) hboth_kw1.1
      by_cases hp0 : w₁ + w₃ = 0
      · refine hs3_case (-1) (Or.inr rfl) (fun hm0 ↦ hw1_ne ?_)
          (by simpa [sub_eq_add_neg] using hm_m)
        have h2 : (2 : K) • w₁ = 0 := by
          have heq : (2 : K) • w₁ = (w₁ + w₃) + (w₁ - w₃) := by module
          have hm0' : w₁ - w₃ = 0 := by simpa [sub_eq_add_neg] using hm0
          rw [heq, hp0, hm0', add_zero]
        exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
      · exact hs3_case 1 (Or.inl rfl) (by simpa using hp0) (by simpa using hm_p)
    · have hex_u : ∃ u ∈ ({w₃, s₂} : Set L), u ∉ (K ∙ w₁) := by
        by_contra hall; push Not at hall; exact hboth_kw1 ⟨hall w₃ (by simp), hall s₂ (by simp)⟩
      rcases hex_u with ⟨u, hu_set, hu_not⟩
      have hu_in_u2 : u ∈ LinearMap.range (ad ℒ u₂) := by
        rcases hu_set with rfl | rfl
        · exact hmem_ad (x := u₂) (y := u₃) rfl
        · exact hmem_ad (x := u₂) (y := u₂) rfl
      have hsp_u2 := hspan_eq (hmem_ad (x := u₂) (y := v₁) hw21) hu_in_u2
        (linIndep2_of_ne_zero_not_mem_span hw1_ne hu_not)
      have hw3_in : w₃ ∈ Submodule.span K ({w₁, u} : Set L) := by
        rw [hsp_u2]; exact hmem_ad (x := u₂) (y := u₃) rfl
      have hs2_in : s₂ ∈ Submodule.span K ({w₁, u} : Set L) := by
        rw [hsp_u2]; exact hmem_ad (x := u₂) (y := u₂) rfl
      have hsp_pair_eq {z : L} (hz_in : z ∈ Submodule.span K ({w₁, u} : Set L))
          (hz_not : z ∉ (K ∙ w₁)) :
          Submodule.span K ({w₁, z} : Set L) = Submodule.span K ({w₁, u} : Set L) := by
        have hle : Submodule.span K ({w₁, z} : Set L) ≤ Submodule.span K ({w₁, u} : Set L) :=
          Submodule.span_le.mpr (by
            rintro y (rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · exact hz_in)
        have hge2 := two_le_finrank_of_linIndep2
          (Submodule.subset_span (by simp) : w₁ ∈ Submodule.span K ({w₁, z} : Set L))
          (Submodule.subset_span (by simp) : z ∈ Submodule.span K ({w₁, z} : Set L))
          (linIndep2_of_ne_zero_not_mem_span hw1_ne hz_not)
        exact Submodule.eq_of_le_of_finrank_eq hle
          (by have := finrank_span_pair_le (K := K) w₁ u
              have := Submodule.finrank_mono hle; omega)
      have htry (ε : K) (hε : ε = 1 ∨ ε = -1) (h1c : 1 + ε * c ≠ 0)
          (hnot : s₂ + ε • w₃ ∉ (K ∙ w₁)) : s₃ ∈ Submodule.span K ({w₁, u} : Set L) := by
        let x := v₁ + u₂ + ε • u₃
        have hw1_x : w₁ ∈ LinearMap.range (ad ℒ x) := by
          have hm : (1 + ε * c) • w₁ ∈ LinearMap.range (ad ℒ x) := hmem_ad (y := v₁) (by
            have : bracket ℒ x v₁ = (1 + ε * c) • w₁ := by
              simp only [x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
                hv11, hw21, hw31, w₂, hw2_eq]; module
            exact this)
          simpa [smul_smul, inv_mul_cancel₀ h1c] using
            (LinearMap.range (ad ℒ x)).smul_mem (1 + ε * c)⁻¹ hm
        have hm2 : s₂ + ε • w₃ ∈ LinearMap.range (ad ℒ x) := by
          have hm : w₁ + (s₂ + ε • w₃) ∈ LinearMap.range (ad ℒ x) := hmem_ad (y := u₂) (by
            have : bracket ℒ x u₂ = w₁ + (s₂ + ε • w₃) := by
              simp only [x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw32]
              module
            exact this)
          simpa [add_sub_cancel_left] using (LinearMap.range (ad ℒ x)).sub_mem hm hw1_x
        have hsp_x := hspan_eq hw1_x hm2 (linIndep2_of_ne_zero_not_mem_span hw1_ne hnot)
        have hsp_eq := hsp_pair_eq (Submodule.add_mem _ hs2_in (Submodule.smul_mem _ ε hw3_in)) hnot
        have hm3 : c • w₁ + w₃ + ε • s₃ ∈ LinearMap.range (ad ℒ x) := hmem_ad (y := u₃) (by
          have : bracket ℒ x u₃ = c • w₁ + w₃ + ε • s₃ := by
            simp only [x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              w₂, hw2_eq]; module
          exact this)
        rw [← hsp_x, hsp_eq] at hm3
        have hsub := (Submodule.span K ({w₁, u} : Set L)).sub_mem hm3
          ((Submodule.span K ({w₁, u} : Set L)).add_mem
            ((Submodule.span K ({w₁, u} : Set L)).smul_mem c
              (Submodule.subset_span (by simp) : w₁ ∈ Submodule.span K ({w₁, u} : Set L)))
            hw3_in)
        have heq : ε • s₃ = (c • w₁ + w₃ + ε • s₃) - (c • w₁ + w₃) := by module
        rw [← heq] at hsub
        have hs3_eq : s₃ = ε • (ε • s₃) := by rcases hε with rfl | rfl <;> module
        rw [hs3_eq]; exact Submodule.smul_mem _ ε hsub
      have hw3_not_of_sum_mem (ε : K) (hmem : s₂ + ε • w₃ ∈ (K ∙ w₁)) : w₃ ∉ (K ∙ w₁) := by
        intro hw3_k; apply hboth_kw1; refine ⟨hw3_k, ?_⟩
        simpa [add_sub_cancel_right] using (K ∙ w₁).sub_mem hmem ((K ∙ w₁).smul_mem ε hw3_k)
      have h_of_w3_not (ε : K) (hε : ε = 1 ∨ ε = -1) (hcε : c = ε)
          (hw3_not : w₃ ∉ (K ∙ w₁)) : s₃ ∈ Submodule.span K ({w₁, u} : Set L) := by
        have hw1_v : w₁ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) := hmem_ad (y := v₁) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            hv11, hw31, w₂, hw2_eq, hcε]; rcases hε with rfl | rfl <;> module)
        have h13_v : w₁ + ε • w₃ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) := hmem_ad (y := u₂) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw32]; module)
        have hnot_13 : w₁ + ε • w₃ ∉ (K ∙ w₁) := by
          intro hm; apply hw3_not
          have hsub := (K ∙ w₁).sub_mem hm (Submodule.mem_span_singleton_self w₁)
          rw [add_sub_cancel_left] at hsub
          have heq : w₃ = ε • (ε • w₃) := by rcases hε with rfl | rfl <;> module
          rw [heq]; exact (K ∙ w₁).smul_mem ε hsub
        have hsp_v13 := hspan_eq hw1_v h13_v (linIndep2_of_ne_zero_not_mem_span hw1_ne hnot_13)
        have hsp_eq13 := hsp_pair_eq (Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ ε hw3_in)) hnot_13
        have hm3 : ε • w₁ + ε • s₃ ∈ LinearMap.range (ad ℒ (v₁ + ε • u₃)) := hmem_ad (y := u₃) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            w₂, hw2_eq, hcε]; module)
        rw [← hsp_v13, hsp_eq13] at hm3
        have hsub := (Submodule.span K ({w₁, u} : Set L)).sub_mem hm3
          ((Submodule.span K ({w₁, u} : Set L)).smul_mem ε
            (Submodule.subset_span (by simp) : w₁ ∈ Submodule.span K ({w₁, u} : Set L)))
        rw [add_sub_cancel_left] at hsub
        have heq : s₃ = ε • (ε • s₃) := by rcases hε with rfl | rfl <;> module
        rw [heq]; exact Submodule.smul_mem _ ε hsub
      have hs3_in : s₃ ∈ Submodule.span K ({w₁, u} : Set L) := by
        by_cases h1c_p : 1 + c ≠ 0
        · by_cases hs2w3_p : s₂ + (1 : K) • w₃ ∈ (K ∙ w₁)
          · have hw3_not := hw3_not_of_sum_mem 1 hs2w3_p
            by_cases h1c_m : 1 + (-1 : K) * c ≠ 0
            · have hs2w3_m : s₂ + (-1 : K) • w₃ ∉ (K ∙ w₁) := by
                intro hm; apply hw3_not
                have h2w3 : (2 : K) • w₃ ∈ (K ∙ w₁) := by
                  have hsub := (K ∙ w₁).sub_mem hs2w3_p hm
                  have heq : (s₂ + (1 : K) • w₃) - (s₂ + (-1 : K) • w₃) = (2 : K) • w₃ := by
                    module
                  rwa [heq] at hsub
                simpa [smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K))] using
                  (K ∙ w₁).smul_mem (2 : K)⁻¹ h2w3
              exact htry (-1) (Or.inr rfl) h1c_m hs2w3_m
            · push Not at h1c_m
              exact h_of_w3_not 1 (Or.inl rfl)
                (eq_of_sub_eq_zero (by linear_combination -h1c_m)) hw3_not
          · exact htry 1 (Or.inl rfl) (by simpa using h1c_p) hs2w3_p
        · push Not at h1c_p
          have hc_eq : c = -1 := eq_of_sub_eq_zero (by linear_combination h1c_p)
          have h1c_m : 1 + (-1 : K) * c ≠ 0 := by
            rw [hc_eq]; have htwo : (1 : K) + (-1) * (-1) = 2 := by ring
            rw [htwo]; exact NeZero.ne (2 : K)
          by_cases hs2w3_m : s₂ + (-1 : K) • w₃ ∈ (K ∙ w₁)
          · exact h_of_w3_not (-1) (Or.inr rfl) hc_eq (hw3_not_of_sum_mem (-1) hs2w3_m)
          · exact htry (-1) (Or.inr rfl) h1c_m hs2w3_m
      have hle_sp : derivedSubmodule ℒ ≤ Submodule.span K ({w₁, u} : Set L) :=
        hD_sub.trans (Submodule.span_le.mpr (by
          rintro z (rfl | rfl | rfl | rfl | rfl)
          · exact Submodule.subset_span (by simp)
          · rw [hw2_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
          · exact hw3_in
          · exact hs2_in
          · exact hs3_in))
      exact (Submodule.finrank_mono hle_sp).trans (finrank_span_pair_le (K := K) w₁ u)
  by_cases hw1 : bracket ℒ v₁ v₂ = 0
  · have hw2 : bracket ℒ v₁ v₃ ≠ 0 := hne.resolve_left (not_not.mpr hw1)
    have hD_swap : derivedSubmodule ℒ ≤ Submodule.span K
        ({bracket ℒ v₁ v₃, bracket ℒ v₁ v₂, bracket ℒ v₃ v₂,
          bracket ℒ v₃ v₃, bracket ℒ v₂ v₂} : Set L) :=
      hD_le.trans (Submodule.span_le.mpr (by
        rintro z (rfl | rfl | rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · rw [bracket_odd_comm ℒ hv2 hv3]; exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)))
    exact hcore hv3 hv2 hw2 ⟨0, by simp [hw1]⟩ hD_swap
  · refine hcore hv2 hv3 hw1 ?_ hD_le
    by_contra hall; push Not at hall; apply hdep; refine LinIndep2.mk fun a b hab ↦ ?_
    by_cases hb : b = 0
    · subst hb; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hw1, rfl⟩
    · exfalso; apply hall (-(b⁻¹ * a))
      have h1 := congrArg (b⁻¹ • ·) hab
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at h1
      rw [eq_neg_of_add_eq_zero_right h1, ← neg_smul]

/-- **Theorem 4.1 (`main.tex:764`)**: A finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` over
a field of characteristic `≠ 2` has `b(L) = (2, 0)` if and only if `superdim [L, L] = (2, 0)`,
or `superdim [L, L] = (3, 0)` and `quotSuperdim (Z(L)) = (0, 2)`, or `superdim [L, L] = (3, 0)`
and `quotSuperdim (Z(L)) = (3, 0)`. -/
theorem hasSuperbreadth_two_zero_iff (hN : IsNilpotent ℒ) :
    HasSuperbreadth ℒ 2 0 ↔
      superdim ℒ (derivedSubmodule ℒ) = (2, 0) ∨
        (superdim ℒ (derivedSubmodule ℒ) = (3, 0) ∧ quotSuperdim ℒ (centerSubmodule ℒ) = (0, 2)) ∨
        (superdim ℒ (derivedSubmodule ℒ) = (3, 0) ∧
          quotSuperdim ℒ (centerSubmodule ℒ) = (3, 0)) := by
  set D := derivedSubmodule ℒ
  set Z := centerSubmodule ℒ
  refine ⟨fun hb ↦ ?_, fun hdisj ↦ ?_⟩
  · have htot2 : totalBreadth ℒ = 2 := by simpa using hb.1
    have hD1_bot : D ⊓ ℒ 1 = ⊥ := ((hasSuperbreadth_iff ℒ).mp hb).2.2.mp rfl
    have h01_zero : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 1, bracket ℒ x y = 0 :=
      (bracket_zero_one_eq_zero_of_derived_inf_one_eq_bot ℒ).mp hD1_bot
    have h10_zero : ∀ x ∈ ℒ 1, ∀ y ∈ ℒ 0, bracket ℒ x y = 0 := fun x hx y hy ↦
      (bracket_eq_zero_comm_of_mem ℒ hy hx).mp (h01_zero y hy x hx)
    have hsd2 : (superdim ℒ D).2 = 0 := by rw [superdim_snd, hD1_bot, finrank_bot]
    have hsd_sum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    change (superdim ℒ D).1 + (superdim ℒ D).2 = Module.finrank K D at hsd_sum
    have hD_ge2 : 2 ≤ Module.finrank K D :=
      htot2 ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
    have hsd_of_le2 (hle2 : Module.finrank K D ≤ 2) : superdim ℒ D = (2, 0) :=
      Prod.ext (by omega) hsd2
    have hsd_of_le3 (hle3 : Module.finrank K D ≤ 3) :
        superdim ℒ D = (2, 0) ∨ superdim ℒ D = (3, 0) := by
      rcases (by omega : Module.finrank K D = 2 ∨ Module.finrank K D = 3) with h2 | h3
      · exact Or.inl (Prod.ext (by omega) hsd2)
      · exact Or.inr (Prod.ext (by omega) hsd2)
    rcases exists_isMaximalAbelianIdeal ℒ with ⟨A, hA⟩
    have hA_le2 : subTotalBreadth ℒ A ≤ 2 := htot2 ▸ subTotalBreadth_le_totalBreadth ℒ A
    have hBA1 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_right (ℒ 1)
        ((bracketSubmodule_mono ℒ le_top le_top).trans_eq
          (bracketSubmodule_top_top_eq_derivedSubmodule ℒ))).trans hD1_bot.le)
    rcases (by omega : subTotalBreadth ℒ A = 0 ∨ subTotalBreadth ℒ A = 1 ∨
        subTotalBreadth ℒ A = 2) with hbA0 | hbA1 | hbA2
    · rcases pr3_4 ℒ hN hA hb (hasSubSuperbreadth_zero_zero_of_subTotalBreadth_eq_zero ℒ hbA0) with
        h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hbA_sub : HasSubSuperbreadth ℒ A 1 0 :=
        hasSubSuperbreadth_right_zero_of_inf_one_eq_bot ℒ hA.1.isGradedSubmodule
          hbA1 (by omega) hBA1
      rcases pro3_10 ℒ hN hA hb hbA_sub with ⟨hAZ1, hLZ3⟩ | hD20
      · have hq_sum := quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)
        change (quotSuperdim ℒ Z).1 + (quotSuperdim ℒ Z).2 = Module.finrank K (L ⧸ Z) at hq_sum
        change Module.finrank K (L ⧸ Z) ≤ 3 at hLZ3
        have hLZ2 : 2 ≤ Module.finrank K (L ⧸ Z) := by
          rcases exists_elemBreadth_eq_finrank_quot_center_ge ℒ hb (by omega) with ⟨x, _, hne, heq⟩
          by_cases hxx : bracket ℒ x x = 0
          · have := heq hxx; change 2 + 1 ≤ Module.finrank K (L ⧸ Z) at this; omega
          · have := hne hxx; change 2 ≤ Module.finrank K (L ⧸ Z) at this; omega
        set p := (quotSuperdim ℒ Z).1; set q := (quotSuperdim ℒ Z).2
        have hpq_sum : p + q = Module.finrank K (L ⧸ Z) := hq_sum
        rcases exists_homogeneous_coset_basis ℒ Z
            (Prod.ext rfl rfl : quotSuperdim ℒ Z = (p, q)) with
          ⟨u, v, hu0, hv1, hrep0, _, hrep⟩
        have hbr_of_basis (p' q' : ℕ) (hp : p = p') (hq : q = q') :
            ∃ (u' : Fin p' → L) (v' : Fin q' → L),
              (∀ i, u' i ∈ ℒ 0) ∧ (∀ j, v' j ∈ ℒ 1) ∧
              ∀ x y : L, ∃ (a₁ a₂ : Fin p' → K) (b₁ b₂ : Fin q' → K),
                bracket ℒ x y =
                  (∑ i : Fin p', ∑ i' : Fin p', (a₁ i * a₂ i') • bracket ℒ (u' i) (u' i')) +
                  (∑ j : Fin q', ∑ j' : Fin q', (b₁ j * b₂ j') • bracket ℒ (v' j) (v' j')) := by
          subst hp hq; refine ⟨u, v, hu0, hv1, fun x y ↦ ?_⟩
          rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
          rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
          refine ⟨ax, ay, bx, by_, ?_⟩
          rw [bracket_coset_decomp ℒ u v hzx hzy]
          have hmid1 :
              ∑ i : Fin p, ∑ j' : Fin q, (ax i * by_ j') • bracket ℒ (u i) (v j') = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
              rw [h01_zero _ (hu0 i) _ (hv1 j'), smul_zero]
          have hmid2 :
              ∑ j : Fin q, ∑ i' : Fin p, (bx j * ay i') • bracket ℒ (v j) (u i') = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
              rw [h10_zero _ (hv1 j) _ (hu0 i'), smul_zero]
          rw [hmid1, hmid2, add_zero, add_zero]
        have hpq_cases : (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨
            (p = 3 ∧ q = 0) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 3) := by omega
        rcases hpq_cases with ⟨hp2, hq0⟩ | ⟨hp1, hq1⟩ | ⟨hp0, hq2⟩ |
            ⟨hp3, hq0⟩ | ⟨hp2, hq1⟩ | ⟨hp1, hq2⟩ | ⟨hp0, hq3⟩
        · rcases hbr_of_basis 2 0 hp2 hq0 with ⟨u', _, hu'0, _, hbr⟩
          have hle1 : Module.finrank K D ≤ 1 := (Submodule.finrank_mono (by
            dsimp only [D]; rw [derivedSubmodule_le_iff]; intro x y
            rcases hbr x y with ⟨a₁, a₂, _, _, hxy⟩; rw [hxy]
            simp only [Fin.sum_univ_two, Fin.sum_univ_zero, add_zero,
              bracket_self_eq_zero_of_mem_zero' ℒ (hu'0 _),
              bracket_skew_of_mem_zero_left ℒ (hu'0 1) (u' 0), smul_zero, zero_add]
            have heq : (a₁ 0 * a₂ 1) • bracket ℒ (u' 0) (u' 1) +
                (a₁ 1 * a₂ 0) • (-bracket ℒ (u' 0) (u' 1)) =
                (a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0) • bracket ℒ (u' 0) (u' 1) := by module
            rw [heq]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩ :
              D ≤ (K ∙ bracket ℒ (u' 0) (u' 1)))).trans ((finrank_span_le_card _).trans (by simp))
          omega
        · rcases hbr_of_basis 1 1 hp1 hq1 with ⟨u', v', hu'0, _, hbr⟩
          have hle1 : Module.finrank K D ≤ 1 := (Submodule.finrank_mono (by
            dsimp only [D]; rw [derivedSubmodule_le_iff]; intro x y
            rcases hbr x y with ⟨a₁, a₂, b₁, b₂, hxy⟩; rw [hxy]
            simp only [Fin.sum_univ_one, bracket_self_eq_zero_of_mem_zero' ℒ (hu'0 0),
              smul_zero, zero_add]
            exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩ :
              D ≤ (K ∙ bracket ℒ (v' 0) (v' 0)))).trans ((finrank_span_le_card _).trans (by simp))
          omega
        · rcases hbr_of_basis 0 2 hp0 hq2 with ⟨_, v', _, hv'1, hbr⟩
          have hle3 : Module.finrank K D ≤ 3 := (Submodule.finrank_mono (by
            dsimp only [D]; rw [derivedSubmodule_le_iff]; intro x y
            rcases hbr x y with ⟨_, _, b₁, b₂, hxy⟩; rw [hxy]
            simp only [Fin.sum_univ_zero, Fin.sum_univ_two, zero_add,
              bracket_odd_comm ℒ (hv'1 0) (hv'1 1)]
            have heq : ((b₁ 0 * b₂ 0) • bracket ℒ (v' 0) (v' 0) +
                (b₁ 0 * b₂ 1) • bracket ℒ (v' 0) (v' 1)) +
                ((b₁ 1 * b₂ 0) • bracket ℒ (v' 0) (v' 1) +
                (b₁ 1 * b₂ 1) • bracket ℒ (v' 1) (v' 1)) =
                (b₁ 0 * b₂ 0) • bracket ℒ (v' 0) (v' 0) +
                (b₁ 0 * b₂ 1 + b₁ 1 * b₂ 0) • bracket ℒ (v' 0) (v' 1) +
                (b₁ 1 * b₂ 1) • bracket ℒ (v' 1) (v' 1) := by module
            rw [heq]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) :
              D ≤ Submodule.span K ({bracket ℒ (v' 0) (v' 0), bracket ℒ (v' 0) (v' 1),
                bracket ℒ (v' 1) (v' 1)} : Set L))).trans (finrank_span_triple_le (K := K) _ _ _)
          rcases hsd_of_le3 hle3 with h20 | h30
          · exact Or.inl h20
          · exact Or.inr (Or.inl ⟨h30, Prod.ext hp0 hq2⟩)
        · rcases hbr_of_basis 3 0 hp3 hq0 with ⟨u', _, hu'0, _, hbr⟩
          have hle3 : Module.finrank K D ≤ 3 := (Submodule.finrank_mono (by
            dsimp only [D]; rw [derivedSubmodule_le_iff]; intro x y
            rcases hbr x y with ⟨a₁, a₂, _, _, hxy⟩; rw [hxy]
            simp only [Fin.sum_univ_three, Fin.sum_univ_zero, add_zero,
              bracket_self_eq_zero_of_mem_zero' ℒ (hu'0 _),
              bracket_skew_of_mem_zero_left ℒ (hu'0 1) (u' 0),
              bracket_skew_of_mem_zero_left ℒ (hu'0 2) (u' 0),
              bracket_skew_of_mem_zero_left ℒ (hu'0 2) (u' 1), smul_zero, zero_add, add_zero]
            have heq : ((a₁ 0 * a₂ 1) • bracket ℒ (u' 0) (u' 1) +
                (a₁ 0 * a₂ 2) • bracket ℒ (u' 0) (u' 2)) +
                ((a₁ 1 * a₂ 0) • (-bracket ℒ (u' 0) (u' 1)) +
                (a₁ 1 * a₂ 2) • bracket ℒ (u' 1) (u' 2)) +
                ((a₁ 2 * a₂ 0) • (-bracket ℒ (u' 0) (u' 2)) +
                (a₁ 2 * a₂ 1) • (-bracket ℒ (u' 1) (u' 2))) =
                (a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0) • bracket ℒ (u' 0) (u' 1) +
                (a₁ 0 * a₂ 2 - a₁ 2 * a₂ 0) • bracket ℒ (u' 0) (u' 2) +
                (a₁ 1 * a₂ 2 - a₁ 2 * a₂ 1) • bracket ℒ (u' 1) (u' 2) := by module
            rw [heq]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) :
              D ≤ Submodule.span K ({bracket ℒ (u' 0) (u' 1), bracket ℒ (u' 0) (u' 2),
                bracket ℒ (u' 1) (u' 2)} : Set L))).trans (finrank_span_triple_le (K := K) _ _ _)
          rcases hsd_of_le3 hle3 with h20 | h30
          · exact Or.inl h20
          · exact Or.inr (Or.inr ⟨h30, Prod.ext hp3 hq0⟩)
        · rcases hbr_of_basis 2 1 hp2 hq1 with ⟨u', v', hu'0, _, hbr⟩
          have hle2 : Module.finrank K D ≤ 2 := (Submodule.finrank_mono (by
            dsimp only [D]; rw [derivedSubmodule_le_iff]; intro x y
            rcases hbr x y with ⟨a₁, a₂, b₁, b₂, hxy⟩; rw [hxy]
            simp only [Fin.sum_univ_two, Fin.sum_univ_one,
              bracket_self_eq_zero_of_mem_zero' ℒ (hu'0 _),
              bracket_skew_of_mem_zero_left ℒ (hu'0 1) (u' 0), smul_zero, zero_add, add_zero]
            have heq : (a₁ 0 * a₂ 1) • bracket ℒ (u' 0) (u' 1) +
                (a₁ 1 * a₂ 0) • (-bracket ℒ (u' 0) (u' 1)) +
                (b₁ 0 * b₂ 0) • bracket ℒ (v' 0) (v' 0) =
                (a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0) • bracket ℒ (u' 0) (u' 1) +
                (b₁ 0 * b₂ 0) • bracket ℒ (v' 0) (v' 0) := by module
            rw [heq]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) :
              D ≤ Submodule.span K ({bracket ℒ (u' 0) (u' 1),
                bracket ℒ (v' 0) (v' 0)} : Set L))).trans (finrank_span_pair_le (K := K) _ _)
          exact Or.inl (hsd_of_le2 hle2)
        · exfalso
          have hpos : 0 < Module.finrank K ↥((ℒ 0).map Z.mkQ) := by
            change 0 < (quotSuperdim ℒ Z).1; change 0 < p; omega
          have hnt := (Module.finrank_pos_iff (R := K)).mp hpos
          obtain ⟨⟨_, ⟨u₀, hu₀0, rfl⟩⟩, hne0⟩ := exists_ne (0 : ↥((ℒ 0).map Z.mkQ))
          apply hne0; ext; change Submodule.Quotient.mk u₀ = 0
          rw [Submodule.Quotient.mk_eq_zero]; dsimp only [Z]
          rw [mem_centerSubmodule_iff]; intro y
          rw [← proj_zero_add_proj_one ℒ y, map_add, h01_zero u₀ hu₀0 _ (proj_mem ℒ 1 y), add_zero]
          rcases hrep0 (proj ℒ 0 y) (proj_mem ℒ 0 y) with ⟨zy, ay, hzy, hy_eq⟩
          rcases hrep0 u₀ hu₀0 with ⟨zu, au, hzu, hu₀_eq⟩
          have hsum_eq (w : Fin p → K) : ∑ i : Fin p, w i • u i =
              w ⟨0, by omega⟩ • u ⟨0, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · intro i _ hi; exact False.elim (hi (Fin.ext (by omega)))
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hy_eq, hsum_eq ay, map_add, map_smul,
            bracket_eq_zero_of_mem_center_right ℒ u₀ hzy, zero_add]
          rw [hu₀_eq, hsum_eq au, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            (mem_centerSubmodule_iff ℒ).mp hzu,
            bracket_self_eq_zero_of_mem_zero' ℒ (hu0 _), smul_zero, zero_add, smul_zero]
        · have hZA_lt : Z < A := lt_of_le_of_ne (hA.centerSubmodule_le ℒ) fun heq ↦ by
            have htop : Z.comap A.subtype = ⊤ := eq_top_iff.mpr fun a _ ↦ by
              rw [Submodule.mem_comap, Submodule.coe_subtype]
              exact heq ▸ a.2
            have hq0 : Module.finrank K (↥A ⧸ Z.comap A.subtype) = 0 := by
              rw [htop]; exact Module.finrank_zero_of_subsingleton
            dsimp only [Z] at hq0; omega
          rcases exists_homogeneous_mem_sdiff_bracket_le ℒ hN hA.1 hZA_lt with
            ⟨ia, v₁, hv₁A, hv₁_i, hv₁Z, _⟩
          have h0_le_Z : ℒ 0 ≤ Z := fun x hx ↦ by
            have hmap0 : (ℒ 0).map Z.mkQ = ⊥ := Submodule.finrank_eq_zero.mp hp0
            have hmem0 : Z.mkQ x ∈ (⊥ : Submodule K (L ⧸ Z)) := hmap0 ▸ ⟨x, hx, rfl⟩
            exact (Submodule.Quotient.mk_eq_zero Z).mp ((Submodule.mem_bot _).mp hmem0)
          have hv₁1 : v₁ ∈ ℒ 1 := by
            rcases eq_zero_or_eq_one ia with rfl | rfl
            · exact False.elim (hv₁Z (h0_le_Z hv₁_i))
            · exact hv₁_i
          have hv₁_mk_ne : Z.mkQ v₁ ≠ 0 :=
            fun h0 ↦ hv₁Z ((Submodule.Quotient.mk_eq_zero Z).mp h0)
          let w₁_q : ↥((ℒ 1).map Z.mkQ) := ⟨Z.mkQ v₁, ⟨v₁, hv₁1, rfl⟩⟩
          have hli1 : LinearIndepOn K id ({w₁_q} : Set ↥((ℒ 1).map Z.mkQ)) :=
            (linearIndepOn_singleton_iff (R := K) (v := id) (i := w₁_q)).mpr
              (fun h ↦ hv₁_mk_ne (congrArg Subtype.val h))
          let b₁_ext := Module.Basis.extend hli1
          let ι := hli1.extend (Set.subset_univ ({w₁_q} : Set ↥((ℒ 1).map Z.mkQ)))
          have : Fintype ι := Fintype.ofFinite ι
          let eι : ι ≃ Fin 3 := Fintype.equivFinOfCardEq
            (by rw [← Module.finrank_eq_card_basis b₁_ext]; exact hq3)
          let i₀ : ι := ⟨w₁_q, hli1.subset_extend _ (Set.mem_singleton w₁_q)⟩
          let perm0 : Fin 3 ≃ Fin 3 := Equiv.swap 0 (eι i₀)
          let b₁ := b₁_ext.reindex (eι.trans perm0)
          have hb₁0 : b₁ 0 = w₁_q := by
            dsimp only [b₁]; rw [Module.Basis.reindex_apply]
            have hsymm : (eι.trans perm0).symm 0 = i₀ := by
              rw [Equiv.symm_trans_apply, Equiv.symm_swap,
                Equiv.swap_apply_left, Equiv.symm_apply_apply]
            rw [hsymm]
            exact Module.Basis.extend_apply_self hli1 i₀
          have hex_v (j : Fin 3) : ∃ y ∈ ℒ 1, Z.mkQ y = (b₁ j : L ⧸ Z) := (b₁ j).2
          choose v' hv'1 hv'_mk using hex_v
          have hrep_v (w : L) : ∃ (z : L) (c₀ c₁ c₂ : K),
              z ∈ Z ∧ w = z + c₀ • v₁ + c₁ • v' 1 + c₂ • v' 2 := by
            let w₁p : ↥((ℒ 1).map Z.mkQ) := ⟨Z.mkQ (proj ℒ 1 w), ⟨proj ℒ 1 w, proj_mem ℒ 1 w, rfl⟩⟩
            let c : Fin 3 → K := fun j ↦ b₁.repr w₁p j
            have hw1_eq : Z.mkQ (proj ℒ 1 w) = Z.mkQ (c 0 • v₁ + c 1 • v' 1 + c 2 • v' 2) := by
              have hsum := congrArg Subtype.val (b₁.sum_repr w₁p)
              rw [Fin.sum_univ_three] at hsum
              change (b₁.repr w₁p 0 • (b₁ 0 : L ⧸ Z) + b₁.repr w₁p 1 • (b₁ 1 : L ⧸ Z) +
                b₁.repr w₁p 2 • (b₁ 2 : L ⧸ Z)) = Z.mkQ (proj ℒ 1 w) at hsum
              rw [hb₁0, ← hv'_mk 1, ← hv'_mk 2] at hsum
              change c 0 • Z.mkQ v₁ + c 1 • Z.mkQ (v' 1) + c 2 • Z.mkQ (v' 2) =
                Z.mkQ (proj ℒ 1 w) at hsum
              rw [map_add, map_add, map_smul, map_smul, map_smul]
              exact hsum.symm
            let z : L := w - (c 0 • v₁ + c 1 • v' 1 + c 2 • v' 2)
            have hzZ : z ∈ Z := by
              rw [← Submodule.Quotient.mk_eq_zero Z]; change Z.mkQ z = 0
              have hp0_z : Z.mkQ (proj ℒ 0 w) = 0 :=
                (Submodule.Quotient.mk_eq_zero Z).mpr (h0_le_Z (proj_mem ℒ 0 w))
              dsimp only [z]; rw [map_sub]
              conv_lhs =>
                left
                rw [← proj_zero_add_proj_one ℒ w, map_add, hp0_z, zero_add, hw1_eq]
              rw [sub_self]
            exact ⟨z, c 0, c 1, c 2, hzZ, by dsimp only [z]; abel⟩
          have hv11 : bracket ℒ v₁ v₁ = 0 := hA.2.1 v₁ hv₁A v₁ hv₁A
          have hD_le : derivedSubmodule ℒ ≤ Submodule.span K
              ({bracket ℒ v₁ (v' 1), bracket ℒ v₁ (v' 2), bracket ℒ (v' 1) (v' 2),
                bracket ℒ (v' 1) (v' 1), bracket ℒ (v' 2) (v' 2)} : Set L) := by
            rw [derivedSubmodule_le_iff]; intro x y
            rcases hrep_v x with ⟨zx, a₀, a₁, a₂, hzx, rfl⟩
            rcases hrep_v y with ⟨zy, d₀, d₁, d₂, hzy, rfl⟩
            have hbr_exp : bracket ℒ (zx + a₀ • v₁ + a₁ • v' 1 + a₂ • v' 2)
                (zy + d₀ • v₁ + d₁ • v' 1 + d₂ • v' 2) =
                (a₀ * d₁ + a₁ * d₀) • bracket ℒ v₁ (v' 1) +
                (a₀ * d₂ + a₂ * d₀) • bracket ℒ v₁ (v' 2) +
                (a₁ * d₂ + a₂ * d₁) • bracket ℒ (v' 1) (v' 2) +
                (a₁ * d₁) • bracket ℒ (v' 1) (v' 1) +
                (a₂ * d₂) • bracket ℒ (v' 2) (v' 2) := by
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
                (mem_centerSubmodule_iff ℒ).mp hzx, bracket_eq_zero_of_mem_center_right ℒ _ hzy,
                hv11, bracket_odd_comm ℒ hv₁1 (hv'1 1), bracket_odd_comm ℒ hv₁1 (hv'1 2),
                bracket_odd_comm ℒ (hv'1 1) (hv'1 2), zero_add, add_zero, smul_zero]
              module
            rw [hbr_exp]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have hv1_br_ne : bracket ℒ v₁ (v' 1) ≠ 0 ∨ bracket ℒ v₁ (v' 2) ≠ 0 := by
            by_contra hall; push Not at hall; apply hv₁Z; rw [mem_centerSubmodule_iff]; intro y
            rcases hrep_v y with ⟨zy, c₀, c₁, c₂, hzy, rfl⟩
            simp only [map_add, map_smul,
              bracket_eq_zero_of_mem_center_right ℒ v₁ hzy, hv11, hall.1, hall.2,
              smul_zero, add_zero]
          have hle2 : Module.finrank K D ≤ 2 := by
            by_cases h12 : LinIndep2 (K := K) (bracket ℒ v₁ (v' 1)) (bracket ℒ v₁ (v' 2))
            · exact finrank_derived_le_two_of_odd_three_coset_indep ℒ htot2
                hv₁1 (hv'1 1) (hv'1 2) hv11 hD_le h12
            · exact finrank_derived_le_two_of_odd_three_coset_dep ℒ htot2
                hv₁1 (hv'1 1) (hv'1 2) hv11 hD_le hv1_br_ne h12
          exact Or.inl (hsd_of_le2 hle2)
      · exact Or.inl hD20
    · exact Or.inl (pr3_16 ℒ hN hA hb
        (hasSubSuperbreadth_right_zero_of_inf_one_eq_bot ℒ hA.1.isGradedSubmodule
          hbA2 (by omega) hBA1) rfl)
  · have hcommon (hD_ge2 : 2 ≤ Module.finrank K (derivedSubmodule ℒ))
        (hD1 : (superdim ℒ (derivedSubmodule ℒ)).2 = 0)
        (htot_le2 : totalBreadth ℒ ≤ 2) : HasSuperbreadth ℒ 2 0 := by
      have hD1_bot : derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ :=
        (derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mpr hD1
      have hD_ne : derivedSubmodule ℒ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD_ge2; omega
      have htot2 : totalBreadth ℒ = 2 :=
        le_antisymm htot_le2 (two_le_totalBreadth_of_two_le_finrank_derived ℒ hD_ge2)
      refine ⟨htot2, ⟨fun h ↦ by omega, fun h0 ↦ False.elim (hD_ne ?_)⟩,
        ⟨fun _ ↦ hD1_bot, fun _ ↦ rfl⟩⟩
      rw [eq_bot_iff]; intro v hv; rw [← proj_zero_add_proj_one ℒ v]
      have hv0 : proj ℒ 0 v ∈ (⊥ : Submodule K L) :=
        h0 ▸ ⟨(isGradedSubmodule_derivedSubmodule ℒ) 0 v hv, proj_mem ℒ 0 v⟩
      have hv1 : proj ℒ 1 v ∈ (⊥ : Submodule K L) :=
        hD1_bot ▸ ⟨(isGradedSubmodule_derivedSubmodule ℒ) 1 v hv, proj_mem ℒ 1 v⟩
      rw [Submodule.mem_bot] at hv0 hv1 ⊢; rw [hv0, hv1, add_zero]
    rcases hdisj with h20 | ⟨h30, hq02⟩ | ⟨h30, hq30⟩
    · have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
      rw [h20] at hsum; simp only at hsum
      exact hcommon (by omega) (congrArg Prod.snd h20)
        ((totalBreadth_le_finrank_derivedSubmodule ℒ).trans (by omega))
    · have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
      rw [h30] at hsum; simp only at hsum
      have hq_sum := quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)
      rw [hq02] at hq_sum; simp only at hq_sum
      have htot_le3 : totalBreadth ℒ ≤ 3 :=
        (totalBreadth_le_finrank_derivedSubmodule ℒ).trans (by omega)
      have htot_ne3 : totalBreadth ℒ ≠ 3 := fun h3 ↦ by
        have hsb3 : HasSuperbreadth ℒ 3 0 := ⟨h3, ⟨fun h ↦ by omega, fun h0 ↦ by
          have := (derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mp h0
          rw [h30] at this; simp only at this; omega⟩,
          ⟨fun _ ↦ (derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mpr (congrArg Prod.snd h30),
           fun _ ↦ rfl⟩⟩
        rcases exists_elemBreadth_eq_finrank_quot_center_ge ℒ hsb3 (by omega) with ⟨x, _, hne, heq⟩
        by_cases hxx : bracket ℒ x x = 0
        · have := heq hxx; omega
        · have := hne hxx; omega
      exact hcommon (by omega) (congrArg Prod.snd h30) (by omega)
    · have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
      rw [h30] at hsum; simp only at hsum
      have hq_sum := quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)
      rw [hq30] at hq_sum; simp only at hq_sum
      have h1_le_Z : ℒ 1 ≤ Z := fun x hx ↦ by
        have hmap1 : (ℒ 1).map Z.mkQ = ⊥ := Submodule.finrank_eq_zero.mp (congrArg Prod.snd hq30)
        have hmem1 : Z.mkQ x ∈ (⊥ : Submodule K (L ⧸ Z)) := hmap1 ▸ ⟨x, hx, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero Z).mp ((Submodule.mem_bot _).mp hmem1)
      have hself : ∀ x : L, bracket ℒ x x = 0 := fun x ↦ by
        rw [← proj_zero_add_proj_one ℒ x]
        simp only [map_add, LinearMap.add_apply,
          bracket_self_eq_zero_of_mem_zero' ℒ (proj_mem ℒ 0 x),
          (mem_centerSubmodule_iff ℒ).mp (h1_le_Z (proj_mem ℒ 1 x)),
          bracket_eq_zero_of_mem_center_right ℒ _ (h1_le_Z (proj_mem ℒ 1 x)),
          add_zero]
      have htot_le3 : totalBreadth ℒ ≤ 3 :=
        (totalBreadth_le_finrank_derivedSubmodule ℒ).trans (by omega)
      have htot_ne3 : totalBreadth ℒ ≠ 3 := fun h3 ↦ by
        have hsb3 : HasSuperbreadth ℒ 3 0 := ⟨h3, ⟨fun h ↦ by omega, fun h0 ↦ by
          have := (derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mp h0
          rw [h30] at this; simp only at this; omega⟩,
          ⟨fun _ ↦ (derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mpr (congrArg Prod.snd h30),
           fun _ ↦ rfl⟩⟩
        rcases exists_elemBreadth_eq_finrank_quot_center_ge ℒ hsb3 (by omega) with ⟨x, _, _, heq⟩
        have := heq (hself x); omega
      exact hcommon (by omega) (congrArg Prod.snd h30) (by omega)

end Theorem4_1

/-! ### Theorem 4.2 (`main.tex:822–833`): Superbreadth `(0, 2)` -/

section Theorem4_2

variable {K L : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- **Theorem 4.2 (`main.tex:822`)**: A finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` over
a field of characteristic `≠ 2` has `b(L) = (0, 2)` if and only if `superdim [L, L] = (0, 2)`. -/
theorem hasSuperbreadth_zero_two_iff (hN : IsNilpotent ℒ) :
    HasSuperbreadth ℒ 0 2 ↔ superdim ℒ (derivedSubmodule ℒ) = (0, 2) := by
  set D := derivedSubmodule ℒ
  refine ⟨fun hb ↦ ?_, fun h02 ↦ ?_⟩
  · have htot2 : totalBreadth ℒ = 2 := by simpa using hb.1
    have hD0_bot : D ⊓ ℒ 0 = ⊥ := ((hasSuperbreadth_iff ℒ).mp hb).2.1.mp rfl
    rcases exists_isMaximalAbelianIdeal ℒ with ⟨A, hA⟩
    have hA_le2 : subTotalBreadth ℒ A ≤ 2 := htot2 ▸ subTotalBreadth_le_totalBreadth ℒ A
    have hBA0 : bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_right (ℒ 0)
        ((bracketSubmodule_mono ℒ le_top le_top).trans_eq
          (bracketSubmodule_top_top_eq_derivedSubmodule ℒ))).trans hD0_bot.le)
    rcases (by omega : subTotalBreadth ℒ A = 0 ∨ subTotalBreadth ℒ A = 1 ∨
        subTotalBreadth ℒ A = 2) with hbA0 | hbA1 | hbA2
    · exact False.elim (not_hasSuperbreadth_zero_two_of_subSuperbreadth_zero ℒ hN hA
        ⟨hb, hasSubSuperbreadth_zero_zero_of_subTotalBreadth_eq_zero ℒ hbA0⟩)
    · exact pro_131 ℒ hN hA hb
        (hasSubSuperbreadth_left_zero_of_inf_zero_eq_bot ℒ hA.1.isGradedSubmodule
          hbA1 (by omega) hBA0)
    · exact pr3_16 ℒ hN hA hb
        (hasSubSuperbreadth_left_zero_of_inf_zero_eq_bot ℒ hA.1.isGradedSubmodule
          hbA2 (by omega) hBA0) rfl
  · have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    rw [h02] at hsum; simp only at hsum
    have hD0_bot : derivedSubmodule ℒ ⊓ ℒ 0 = ⊥ :=
      (derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mpr (congrArg Prod.fst h02)
    have hD_ne : derivedSubmodule ℒ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hsum; omega
    have htot2 : totalBreadth ℒ = 2 := le_antisymm
      ((totalBreadth_le_finrank_derivedSubmodule ℒ).trans (by omega))
      (two_le_totalBreadth_of_two_le_finrank_derived ℒ (by omega))
    refine ⟨htot2, ⟨fun _ ↦ hD0_bot, fun _ ↦ rfl⟩,
      ⟨fun h ↦ by omega, fun h1bot ↦ False.elim (hD_ne ?_)⟩⟩
    rw [eq_bot_iff]; intro v hv; rw [← proj_zero_add_proj_one ℒ v]
    have hv0 : proj ℒ 0 v ∈ (⊥ : Submodule K L) :=
      hD0_bot ▸ ⟨(isGradedSubmodule_derivedSubmodule ℒ) 0 v hv, proj_mem ℒ 0 v⟩
    have hv1 : proj ℒ 1 v ∈ (⊥ : Submodule K L) :=
      h1bot ▸ ⟨(isGradedSubmodule_derivedSubmodule ℒ) 1 v hv, proj_mem ℒ 1 v⟩
    rw [Submodule.mem_bot] at hv0 hv1 ⊢; rw [hv0, hv1, add_zero]

end Theorem4_2

end Papers.arxiv_2209_02507
