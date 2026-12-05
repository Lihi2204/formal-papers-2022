/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2207_04432.Preliminary

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extreme Weight Spaces of $\mathrm{Y}(\mathfrak{sl}_{2})$-Modules

This module proves the structural weight-space results from Section 2 (`main.tex:192-194`) of
Zhou, Tan, and Xia (`arXiv:2207.04432`):

1. Every highest weight (respectively, lowest weight) $\mathrm{Y}(\mathfrak{sl}_{2})$-module
   is a weight module whose extreme weight space $V_{\mu_0}$ (respectively, $V_{\nu_0}$) is
   1-dimensional (`isHighestWeight_isWeightModule_and_oneDim`,
   `isLowestWeight_isWeightModule_and_oneDim`), including the Verma highest weight space
   (`verma_highestWeightSpace_finrank`).
2. Every finite-dimensional simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module over $\mathbb{C}$
   is a highest weight module (via `Yangian.exists_isHighestWeightModule_sl2`) and therefore a
   weight module admitting a 1-dimensional weight space (`isFiniteDimSimple_isHighestWeight`,
   `isFiniteDimSimple_isWeightModule_and_oneDim`).
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section ExtremeWeightSpaces

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

private lemma y_smul_c_smul (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

/-- Inductive lowering-monomial subspaces `M r = span_ℂ { sl2F k₁ ⋯ sl2F kᵣ v }`
for a highest weight vector `v`. -/
private noncomputable def hwLayer (v : V) : ℕ → Submodule ℂ V
  | 0 => Submodule.span ℂ {v}
  | r + 1 => Submodule.span ℂ
      {w | ∃ (k : ℕ) (u : V), u ∈ hwLayer v r ∧ w = sl2F k • u}

omit [IsScalarTower ℂ YangianSl2 V] in
private lemma hwLayer_xMinus_mem (v : V) (r k : ℕ) {u : V} (hu : u ∈ hwLayer v r) :
    sl2F k • u ∈ hwLayer v (r + 1) :=
  Submodule.subset_span ⟨k, u, hu, rfl⟩

private lemma hwLayer_subset_weightSpace {μ : ℕ → ℂ} {v : V}
    (hh : ∀ k, sl2H k • v = μ k • v) (r : ℕ) :
    hwLayer v r ≤ sl2WeightSpace V (μ 0 - 2 * (r : ℂ)) := by
  induction r with
  | zero =>
    rw [hwLayer, Submodule.span_singleton_le_iff_mem, mem_sl2WeightSpace_iff]
    simpa using hh 0
  | succ r ih =>
    rw [hwLayer, Submodule.span_le]
    rintro _ ⟨k, u, hu, rfl⟩
    have hmem := lemma2_9_xMinus_mem (ih hu) k
    have heq : μ 0 - 2 * (r : ℂ) - 2 = μ 0 - 2 * ((r + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rwa [heq] at hmem

private lemma hwLayer_h_and_xPlus_mem {μ : ℕ → ℂ} {v : V}
    (hxp : ∀ k, sl2E k • v = 0) (hh : ∀ k, sl2H k • v = μ k • v) :
    ∀ r : ℕ,
      (∀ k : ℕ, ∀ u ∈ hwLayer v r, sl2H k • u ∈ hwLayer v r) ∧
      (∀ k : ℕ, ∀ u ∈ hwLayer v r,
        match r with
        | 0 => sl2E k • u = 0
        | r' + 1 => sl2E k • u ∈ hwLayer v r') := by
  intro r
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro k u hu
      rw [hwLayer, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [y_smul_c_smul, hh k, ← mul_smul, hwLayer]
      exact Submodule.mem_span_singleton.mpr ⟨c * μ k, rfl⟩
    · intro k u hu
      rw [hwLayer, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [y_smul_c_smul, hxp k, smul_zero]
  | succ r ih =>
    obtain ⟨ihH, ihP⟩ := ih
    have h_step_h : ∀ (k l : ℕ) {u : V}, u ∈ hwLayer v r →
        sl2H k • (sl2F l • u) ∈ hwLayer v (r + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro l u hu
        cases k with
        | zero =>
          have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2H_zero_comm_sl2F l)
          simp only [sub_smul, mul_smul, neg_smul, smul_assoc] at hc
          have h1 : sl2H 0 • (sl2F l • u) =
              sl2F l • (sl2H 0 • u) - (2 : ℂ) • (sl2F l • u) := by
            rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at hc
            exact hc
          rw [h1]
          exact (hwLayer v (r + 1)).sub_mem
            (hwLayer_xMinus_mem v r l (ihH 0 u hu))
            ((hwLayer v (r + 1)).smul_mem (2 : ℂ) (hwLayer_xMinus_mem v r l hu))
        | succ k' =>
          have hs := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2H_succ_comm_sl2F k' l)
          simp only [sub_smul, add_smul, mul_smul, neg_smul] at hs
          have h1 : sl2H (k' + 1) • (sl2F l • u) =
              sl2F l • (sl2H (k' + 1) • u) +
                (sl2H k' • (sl2F (l + 1) • u) - sl2F (l + 1) • (sl2H k' • u)) -
                (sl2H k' • (sl2F l • u) + sl2F l • (sl2H k' • u)) := by
            rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hs
            have hs' : sl2H (k' + 1) • (sl2F l • u) =
                -(sl2H k' • (sl2F l • u) + sl2F l • (sl2H k' • u)) +
                  (sl2H k' • (sl2F (l + 1) • u) - sl2F (l + 1) • (sl2H k' • u)) +
                  sl2F l • (sl2H (k' + 1) • u) := hs
            rw [hs']
            abel
          rw [h1]
          refine (hwLayer v (r + 1)).sub_mem ((hwLayer v (r + 1)).add_mem ?_ ?_) ?_
          · exact hwLayer_xMinus_mem v r l (ihH (k' + 1) u hu)
          · exact (hwLayer v (r + 1)).sub_mem
              (ihk k' (Nat.lt_succ_self k') (l + 1) hu)
              (hwLayer_xMinus_mem v r (l + 1) (ihH k' u hu))
          · exact (hwLayer v (r + 1)).add_mem
              (ihk k' (Nat.lt_succ_self k') l hu)
              (hwLayer_xMinus_mem v r l (ihH k' u hu))
    have hH_succ : ∀ k : ℕ, ∀ w ∈ hwLayer v (r + 1), sl2H k • w ∈ hwLayer v (r + 1) := by
      intro k w hw
      rw [hwLayer] at hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨l, u, hu, rfl⟩
        exact h_step_h k l hu
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact (hwLayer v (r + 1)).add_mem hx hy
      | smul c x _ hx => rw [y_smul_c_smul]; exact (hwLayer v (r + 1)).smul_mem c hx
    have hP_succ : ∀ k : ℕ, ∀ w ∈ hwLayer v (r + 1), sl2E k • w ∈ hwLayer v r := by
      intro k w hw
      rw [hwLayer] at hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨l, u, hu, rfl⟩
        have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F k l)
        simp only [sub_smul, mul_smul] at hc
        have h1 : sl2E k • (sl2F l • u) = sl2F l • (sl2E k • u) + sl2H (k + l) • u := by
          rw [sub_eq_iff_eq_add] at hc
          rw [hc, add_comm]
        rw [h1]
        refine (hwLayer v r).add_mem ?_ (ihH (k + l) u hu)
        cases r with
        | zero =>
          have h0 : sl2E k • u = 0 := ihP k u hu
          rw [h0, smul_zero]
          exact (hwLayer v 0).zero_mem
        | succ r' =>
          exact hwLayer_xMinus_mem v r' l (ihP k u hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact (hwLayer v r).add_mem hx hy
      | smul c x _ hx => rw [y_smul_c_smul]; exact (hwLayer v r).smul_mem c hx
    exact ⟨hH_succ, hP_succ⟩

private lemma hw_weightSpace_eq_span {v : V} {μ : ℕ → ℂ}
    (hgen : Submodule.span YangianSl2 {v} = ⊤)
    (hxp : ∀ k, sl2E k • v = 0) (hh : ∀ k, sl2H k • v = μ k • v) :
    IsSl2WeightModule V ∧ sl2WeightSpace V (μ 0) = Submodule.span ℂ {v} := by
  have hstab := hwLayer_h_and_xPlus_mem hxp hh
  set S : Submodule ℂ V := ⨆ r : ℕ, hwLayer v r
  have hS_y : ∀ a : YangianSl2, ∀ w ∈ S, a • w ∈ S := by
    intro a w hw
    induction a using Yangian.sl2_induction generalizing w with
    | algebraMap c =>
      rw [algebraMap_smul]
      exact S.smul_mem c hw
    | sl2E k =>
      induction hw using Submodule.iSup_induction' with
      | mem r u hu =>
        cases r with
        | zero =>
          have h0 : sl2E k • u = 0 := (hstab 0).2 k u hu
          rw [h0]; exact S.zero_mem
        | succ r' =>
          exact Submodule.mem_iSup_of_mem r' ((hstab (r' + 1)).2 k u hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | sl2F k =>
      induction hw using Submodule.iSup_induction' with
      | mem r u hu =>
        exact Submodule.mem_iSup_of_mem (r + 1) (hwLayer_xMinus_mem v r k hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | sl2H k =>
      induction hw using Submodule.iSup_induction' with
      | mem r u hu =>
        exact Submodule.mem_iSup_of_mem r ((hstab r).1 k u hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | mul a b iha ihb =>
      rw [mul_smul]
      exact iha _ (ihb w hw)
    | add a b iha ihb =>
      rw [add_smul]
      exact S.add_mem (iha w hw) (ihb w hw)
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Submodule.span YangianSl2 {v} := hgen ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨a, rfl⟩
    exact hS_y a v (Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self v))
  have h_sup_ws : (⨆ ν : ℂ, sl2WeightSpace V ν) = ⊤ := by
    rw [eq_top_iff, ← hS_top]
    exact iSup_le fun r ↦
      le_trans (hwLayer_subset_weightSpace hh r) (le_iSup (sl2WeightSpace V) _)
  refine ⟨(isSl2WeightModule_iff V).mpr
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (sl2WeightSpace_iSupIndep V) h_sup_ws), ?_⟩
  apply le_antisymm
  · intro x hx
    have hxS : x ∈ S := hS_top ▸ Submodule.mem_top
    have hdecomp : x ∈ hwLayer v 0 ⊔ ⨆ (r : ℕ) (_ : r ≠ 0), hwLayer v r := by
      have h_eq : S = hwLayer v 0 ⊔ ⨆ (r : ℕ) (_ : r ≠ 0), hwLayer v r := by
        apply le_antisymm
        · refine iSup_le fun r ↦ ?_
          by_cases hr : r = 0
          · subst hr; exact le_sup_left
          · exact le_trans
              (le_iSup₂ (f := fun (r : ℕ) (_ : r ≠ 0) ↦ hwLayer v r) r hr) le_sup_right
        · exact sup_le (le_iSup (hwLayer v) 0)
            (iSup₂_le fun r _ ↦ le_iSup (hwLayer v) r)
      rwa [← h_eq]
    rw [Submodule.mem_sup] at hdecomp
    rcases hdecomp with ⟨y, hy0, z, hz_rest, rfl⟩
    have hy_ws : y ∈ sl2WeightSpace V (μ 0) := by
      have h0 := hwLayer_subset_weightSpace hh 0 hy0
      simpa using h0
    have hz_ws : z ∈ sl2WeightSpace V (μ 0) := by
      have hsub : y + z - y = z := add_sub_cancel_left y z
      exact hsub ▸ (sl2WeightSpace V (μ 0)).sub_mem hx hy_ws
    have hz_rest_ws : z ∈ ⨆ (ν : ℂ) (_ : ν ≠ μ 0), sl2WeightSpace V ν := by
      have h_mono : (⨆ (r : ℕ) (_ : r ≠ 0), hwLayer v r) ≤
          ⨆ (ν : ℂ) (_ : ν ≠ μ 0), sl2WeightSpace V ν := by
        refine iSup₂_le fun r hr ↦ ?_
        have hne : μ 0 - 2 * (r : ℂ) ≠ μ 0 := by
          intro heq
          have hr0 : (r : ℂ) = 0 := by linear_combination -heq / 2
          exact hr (Nat.cast_eq_zero.mp hr0)
        exact le_trans (hwLayer_subset_weightSpace hh r)
          (le_iSup₂ (f := fun (ν : ℂ) (_ : ν ≠ μ 0) ↦ sl2WeightSpace V ν)
            (μ 0 - 2 * (r : ℂ)) hne)
      exact h_mono hz_rest
    have hz0 : z = 0 :=
      Submodule.disjoint_def.mp (sl2WeightSpace_iSupIndep V (μ 0)) z hz_ws hz_rest_ws
    rw [hz0, add_zero]
    exact hy0
  · simpa [hwLayer] using hwLayer_subset_weightSpace hh 0

/-- Every highest weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module over $\mathbb{C}$ is a
weight module whose highest weight space $V_{\mu_0}$ is 1-dimensional. -/
theorem isHighestWeight_isWeightModule_and_oneDim
    (hhw : IsHighestWeightModule V) :
    IsSl2WeightModule V ∧ ∃ μ₀ : ℂ, Module.finrank ℂ (sl2WeightSpace V μ₀) = 1 := by
  rw [isHighestWeightModule_iff_sl2] at hhw
  rcases hhw with ⟨v, μ, hv0, hgen, hxp, hh⟩
  obtain ⟨hwt, h_eq_span⟩ := hw_weightSpace_eq_span hgen hxp hh
  refine ⟨hwt, μ 0, ?_⟩
  rw [h_eq_span]
  exact finrank_span_singleton hv0

/-- **Section 2** (`main.tex:192`): The highest weight space $M(\mu(u))_{\mu_0}$ of the Verma
module $M(\mu(u))$ is 1-dimensional. -/
theorem verma_highestWeightSpace_finrank (μ : ℕ → ℂ) :
    Module.finrank ℂ
      (sl2WeightSpace (VermaModule sl2Cartan sl2Symm (fun _ ↦ μ)) (μ 0)) = 1 := by
  have heq := (hw_weightSpace_eq_span
    (span_vermaGen_eq_top sl2Cartan sl2Symm (fun _ ↦ μ))
    (vermaGen_sl2_xPlus μ) (vermaGen_sl2_h μ)).2
  rw [heq]
  exact finrank_span_singleton (vermaGen_sl2_ne_zero μ)

/-- Inductive raising-monomial subspaces `L r = span_ℂ { sl2E k₁ ⋯ sl2E kᵣ v }`
for a lowest weight vector `v`. -/
private noncomputable def lwLayer (v : V) : ℕ → Submodule ℂ V
  | 0 => Submodule.span ℂ {v}
  | r + 1 => Submodule.span ℂ
      {w | ∃ (k : ℕ) (u : V), u ∈ lwLayer v r ∧ w = sl2E k • u}

omit [IsScalarTower ℂ YangianSl2 V] in
private lemma lwLayer_xPlus_mem (v : V) (r k : ℕ) {u : V} (hu : u ∈ lwLayer v r) :
    sl2E k • u ∈ lwLayer v (r + 1) :=
  Submodule.subset_span ⟨k, u, hu, rfl⟩

private lemma lwLayer_subset_weightSpace {ν : ℕ → ℂ} {v : V}
    (hh : ∀ k, sl2H k • v = ν k • v) (r : ℕ) :
    lwLayer v r ≤ sl2WeightSpace V (ν 0 + 2 * (r : ℂ)) := by
  induction r with
  | zero =>
    rw [lwLayer, Submodule.span_singleton_le_iff_mem, mem_sl2WeightSpace_iff]
    simpa using hh 0
  | succ r ih =>
    rw [lwLayer, Submodule.span_le]
    rintro _ ⟨k, u, hu, rfl⟩
    have hmem := lemma2_9_xPlus_mem (ih hu) k
    have heq : ν 0 + 2 * (r : ℂ) + 2 = ν 0 + 2 * ((r + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rwa [heq] at hmem

private lemma lwLayer_h_and_xMinus_mem {ν : ℕ → ℂ} {v : V}
    (hxm : ∀ k, sl2F k • v = 0) (hh : ∀ k, sl2H k • v = ν k • v) :
    ∀ r : ℕ,
      (∀ k : ℕ, ∀ u ∈ lwLayer v r, sl2H k • u ∈ lwLayer v r) ∧
      (∀ k : ℕ, ∀ u ∈ lwLayer v r,
        match r with
        | 0 => sl2F k • u = 0
        | r' + 1 => sl2F k • u ∈ lwLayer v r') := by
  intro r
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro k u hu
      rw [lwLayer, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [y_smul_c_smul, hh k, ← mul_smul, lwLayer]
      exact Submodule.mem_span_singleton.mpr ⟨c * ν k, rfl⟩
    · intro k u hu
      rw [lwLayer, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [y_smul_c_smul, hxm k, smul_zero]
  | succ r ih =>
    obtain ⟨ihH, ihM⟩ := ih
    have h_step_h : ∀ (k l : ℕ) {u : V}, u ∈ lwLayer v r →
        sl2H k • (sl2E l • u) ∈ lwLayer v (r + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro l u hu
        cases k with
        | zero =>
          have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2H_zero_comm_sl2E l)
          simp only [sub_smul, mul_smul, smul_assoc] at hc
          have h1 : sl2H 0 • (sl2E l • u) =
              sl2E l • (sl2H 0 • u) + (2 : ℂ) • (sl2E l • u) := by
            rw [sub_eq_iff_eq_add] at hc
            rw [hc, add_comm]
          rw [h1]
          exact (lwLayer v (r + 1)).add_mem
            (lwLayer_xPlus_mem v r l (ihH 0 u hu))
            ((lwLayer v (r + 1)).smul_mem (2 : ℂ) (lwLayer_xPlus_mem v r l hu))
        | succ k' =>
          have hs := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2H_succ_comm_sl2E k' l)
          simp only [sub_smul, add_smul, mul_smul] at hs
          have h1 : sl2H (k' + 1) • (sl2E l • u) =
              sl2E l • (sl2H (k' + 1) • u) +
                (sl2H k' • (sl2E (l + 1) • u) - sl2E (l + 1) • (sl2H k' • u)) +
                (sl2H k' • (sl2E l • u) + sl2E l • (sl2H k' • u)) := by
            rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hs
            have hs' : sl2H (k' + 1) • (sl2E l • u) =
                (sl2H k' • (sl2E l • u) + sl2E l • (sl2H k' • u)) +
                  (sl2H k' • (sl2E (l + 1) • u) - sl2E (l + 1) • (sl2H k' • u)) +
                  sl2E l • (sl2H (k' + 1) • u) := hs
            rw [hs']
            abel
          rw [h1]
          refine (lwLayer v (r + 1)).add_mem ((lwLayer v (r + 1)).add_mem ?_ ?_) ?_
          · exact lwLayer_xPlus_mem v r l (ihH (k' + 1) u hu)
          · exact (lwLayer v (r + 1)).sub_mem
              (ihk k' (Nat.lt_succ_self k') (l + 1) hu)
              (lwLayer_xPlus_mem v r (l + 1) (ihH k' u hu))
          · exact (lwLayer v (r + 1)).add_mem
              (ihk k' (Nat.lt_succ_self k') l hu)
              (lwLayer_xPlus_mem v r l (ihH k' u hu))
    have hH_succ : ∀ k : ℕ, ∀ w ∈ lwLayer v (r + 1), sl2H k • w ∈ lwLayer v (r + 1) := by
      intro k w hw
      rw [lwLayer] at hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨l, u, hu, rfl⟩
        exact h_step_h k l hu
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact (lwLayer v (r + 1)).add_mem hx hy
      | smul c x _ hx => rw [y_smul_c_smul]; exact (lwLayer v (r + 1)).smul_mem c hx
    have hM_succ : ∀ k : ℕ, ∀ w ∈ lwLayer v (r + 1), sl2F k • w ∈ lwLayer v r := by
      intro k w hw
      rw [lwLayer] at hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨l, u, hu, rfl⟩
        have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F l k)
        simp only [sub_smul, mul_smul] at hc
        have h1 : sl2F k • (sl2E l • u) = sl2E l • (sl2F k • u) - sl2H (l + k) • u := by
          rw [sub_eq_iff_eq_add] at hc
          rw [hc]
          abel
        rw [h1]
        refine (lwLayer v r).sub_mem ?_ (ihH (l + k) u hu)
        cases r with
        | zero =>
          have h0 : sl2F k • u = 0 := ihM k u hu
          rw [h0, smul_zero]
          exact (lwLayer v 0).zero_mem
        | succ r' =>
          exact lwLayer_xPlus_mem v r' l (ihM k u hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact (lwLayer v r).add_mem hx hy
      | smul c x _ hx => rw [y_smul_c_smul]; exact (lwLayer v r).smul_mem c hx
    exact ⟨hH_succ, hM_succ⟩

/-- Every lowest weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module over $\mathbb{C}$ is a
weight module whose lowest weight space $V_{\nu_0}$ is 1-dimensional. -/
theorem isLowestWeight_isWeightModule_and_oneDim
    (hlw : IsLowestWeightModule V) :
    IsSl2WeightModule V ∧ ∃ ν₀ : ℂ, Module.finrank ℂ (sl2WeightSpace V ν₀) = 1 := by
  simp only [isLowestWeightModule_iff, isSl2LowestWeightModule_iff] at hlw
  rcases hlw with ⟨ν, v, hv0, hgen, hxm, hh⟩
  have hstab := lwLayer_h_and_xMinus_mem hxm hh
  set S : Submodule ℂ V := ⨆ r : ℕ, lwLayer v r
  have hS_y : ∀ a : YangianSl2, ∀ w ∈ S, a • w ∈ S := by
    intro a w hw
    induction a using Yangian.sl2_induction generalizing w with
    | algebraMap c =>
      rw [algebraMap_smul]
      exact S.smul_mem c hw
    | sl2E k =>
      induction hw using Submodule.iSup_induction' with
      | mem r u hu =>
        exact Submodule.mem_iSup_of_mem (r + 1) (lwLayer_xPlus_mem v r k hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | sl2F k =>
      induction hw using Submodule.iSup_induction' with
      | mem r u hu =>
        cases r with
        | zero =>
          have h0 : sl2F k • u = 0 := (hstab 0).2 k u hu
          rw [h0]; exact S.zero_mem
        | succ r' =>
          exact Submodule.mem_iSup_of_mem r' ((hstab (r' + 1)).2 k u hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | sl2H k =>
      induction hw using Submodule.iSup_induction' with
      | mem r u hu =>
        exact Submodule.mem_iSup_of_mem r ((hstab r).1 k u hu)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | mul a b iha ihb =>
      rw [mul_smul]
      exact iha _ (ihb w hw)
    | add a b iha ihb =>
      rw [add_smul]
      exact S.add_mem (iha w hw) (ihb w hw)
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Submodule.span YangianSl2 {v} := hgen ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨a, rfl⟩
    exact hS_y a v (Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self v))
  have h_sup_ws : (⨆ μ : ℂ, sl2WeightSpace V μ) = ⊤ := by
    rw [eq_top_iff, ← hS_top]
    exact iSup_le fun r ↦
      le_trans (lwLayer_subset_weightSpace hh r) (le_iSup (sl2WeightSpace V) _)
  refine ⟨(isSl2WeightModule_iff V).mpr
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (sl2WeightSpace_iSupIndep V) h_sup_ws), ν 0, ?_⟩
  have h_eq_span : sl2WeightSpace V (ν 0) = Submodule.span ℂ {v} := by
    apply le_antisymm
    · intro x hx
      have hxS : x ∈ S := hS_top ▸ Submodule.mem_top
      have hdecomp : x ∈ lwLayer v 0 ⊔ ⨆ (r : ℕ) (_ : r ≠ 0), lwLayer v r := by
        have h_eq : S = lwLayer v 0 ⊔ ⨆ (r : ℕ) (_ : r ≠ 0), lwLayer v r := by
          apply le_antisymm
          · refine iSup_le fun r ↦ ?_
            by_cases hr : r = 0
            · subst hr; exact le_sup_left
            · exact le_trans
                (le_iSup₂ (f := fun (r : ℕ) (_ : r ≠ 0) ↦ lwLayer v r) r hr) le_sup_right
          · exact sup_le (le_iSup (lwLayer v) 0)
              (iSup₂_le fun r _ ↦ le_iSup (lwLayer v) r)
        rwa [← h_eq]
      rw [Submodule.mem_sup] at hdecomp
      rcases hdecomp with ⟨y, hy0, z, hz_rest, rfl⟩
      have hy_ws : y ∈ sl2WeightSpace V (ν 0) := by
        have h0 := lwLayer_subset_weightSpace hh 0 hy0
        simpa using h0
      have hz_ws : z ∈ sl2WeightSpace V (ν 0) := by
        have hsub : y + z - y = z := add_sub_cancel_left y z
        exact hsub ▸ (sl2WeightSpace V (ν 0)).sub_mem hx hy_ws
      have hz_rest_ws : z ∈ ⨆ (μ : ℂ) (_ : μ ≠ ν 0), sl2WeightSpace V μ := by
        have h_mono : (⨆ (r : ℕ) (_ : r ≠ 0), lwLayer v r) ≤
            ⨆ (μ : ℂ) (_ : μ ≠ ν 0), sl2WeightSpace V μ := by
          refine iSup₂_le fun r hr ↦ ?_
          have hne : ν 0 + 2 * (r : ℂ) ≠ ν 0 := by
            intro heq
            have hr0 : (r : ℂ) = 0 := by linear_combination heq / 2
            exact hr (Nat.cast_eq_zero.mp hr0)
          exact le_trans (lwLayer_subset_weightSpace hh r)
            (le_iSup₂ (f := fun (μ : ℂ) (_ : μ ≠ ν 0) ↦ sl2WeightSpace V μ)
              (ν 0 + 2 * (r : ℂ)) hne)
        exact h_mono hz_rest
      have hz0 : z = 0 :=
        Submodule.disjoint_def.mp (sl2WeightSpace_iSupIndep V (ν 0)) z hz_ws hz_rest_ws
      rw [hz0, add_zero]
      exact hy0
    · simpa [lwLayer] using lwLayer_subset_weightSpace hh 0
  rw [h_eq_span]
  exact finrank_span_singleton hv0

/-- Every finite-dimensional simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module over $\mathbb{C}$ is
a highest weight module (`main.tex:194`), via `Yangian.exists_isHighestWeightModule_sl2`. -/
theorem isFiniteDimSimple_isHighestWeight
    (hfin : Module.Finite ℂ V) (hsimp : IsSimpleModule YangianSl2 V) :
    IsHighestWeightModule V := by
  rw [isHighestWeightModule_iff]
  exact @Yangian.exists_isHighestWeightModule_sl2 V _ _ _ _ hfin hsimp

/-- Every finite-dimensional simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module over $\mathbb{C}$ is
a weight module admitting a 1-dimensional weight space. -/
theorem isFiniteDimSimple_isWeightModule_and_oneDim
    (hfin : Module.Finite ℂ V) (hsimp : IsSimpleModule YangianSl2 V) :
    IsSl2WeightModule V ∧ ∃ μ₀ : ℂ, Module.finrank ℂ (sl2WeightSpace V μ₀) = 1 :=
  isHighestWeight_isWeightModule_and_oneDim (isFiniteDimSimple_isHighestWeight hfin hsimp)

end ExtremeWeightSpaces

end Papers.arxiv_2207_04432
