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

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 2.10 (Mazorchuk Theorem 3.4.1)

This module proves **Lemma 2.10** (`main.tex:224–232`, paraphrasing Theorem 3.4.1 of Mazorchuk's
*Lectures on $\mathfrak{sl}_2(\mathbb{C})$-modules*) unconditionally under standard Lean axioms:
any simple weight $\mathfrak{sl}_{2}$-module $V$ over $\mathbb{C}$ that is neither highest
weight nor lowest weight is infinite-dimensional and admits parameters $\mu, \tau \in \mathbb{C}$
and a $\mathbb{C}$-basis $\{v_{\mu+2k} \mid k \in \mathbb{Z}\}$ on which
$X_0^- \cdot v_{\mu+2k} = v_{\mu+2k-2}$,
$X_0^+ \cdot v_{\mu+2k} = a_{\mu+2k} v_{\mu+2k+2}$, and
$H_0 \cdot v_{\mu+2k} = (\mu+2k) v_{\mu+2k}$, with
$a_{\mu+2k} = \frac{1}{4}(\tau - (\mu+2k+1)^2) \neq 0$ for all $k \in \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

/-- A weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module whose underlying
$\mathfrak{sl}_{2}$-module is simple and is neither highest weight nor lowest weight
(hypotheses of Lemma 2.10 / Mazorchuk Theorem 3.4.1). -/
structure IsSimpleSl2WeightModule (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] [IsScalarTower ℂ YangianSl2 V] : Prop where
  /-- $V = \bigoplus_{\mu \in \mathbb{C}} V_\mu$. -/
  isWeight : IsSl2WeightModule V
  /-- $V$ is nontrivial. -/
  nontrivial : Nontrivial V
  /-- $V$ has no proper nonzero $\mathfrak{sl}_{2}$-submodule. -/
  sl2_simple : ∀ W : Submodule ℂ V, W ≠ ⊥ →
    (∀ u ∈ W, sl2E 0 • u ∈ W) →
    (∀ u ∈ W, sl2F 0 • u ∈ W) →
    (∀ u ∈ W, sl2H 0 • u ∈ W) → W = ⊤
  /-- $V$ is not a highest weight $\mathfrak{sl}_{2}$-module. -/
  no_highest_weight : ∀ v : V, v ≠ 0 → sl2E 0 • v ≠ 0
  /-- $V$ is not a lowest weight $\mathfrak{sl}_{2}$-module. -/
  no_lowest_weight : ∀ v : V, v ≠ 0 → sl2F 0 • v ≠ 0

section MazorchukProof

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

private lemma y_smul_c_smul (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
private lemma casimir_comm_elem {y : YangianSl2} (hy : bracket y sl2Casimir = 0) (u : V) :
    sl2Casimir • (y • u) = y • (sl2Casimir • u) := by
  have hc := congr_arg (fun a : YangianSl2 ↦ a • u) hy
  simp only [bracket_def, sub_smul, mul_smul, zero_smul, sub_eq_zero] at hc
  exact hc.symm

private lemma casimir_mem_weightSpace {ν : ℂ} {u : V} (hu : u ∈ sl2WeightSpace V ν) :
    sl2Casimir • u ∈ sl2WeightSpace V ν := by
  rw [mem_sl2WeightSpace_iff] at hu ⊢
  rw [← casimir_comm_elem sl2Casimir_comm_h0, hu, y_smul_c_smul]

private lemma casimir_apply_weightVec {ν : ℂ} {u : V} (hu : u ∈ sl2WeightSpace V ν) :
    sl2Casimir • u =
      (4 : ℂ) • (sl2F 0 • (sl2E 0 • u)) + (ν ^ 2 + 2 * ν) • u := by
  rw [mem_sl2WeightSpace_iff] at hu
  rw [sl2Casimir_def, add_smul, add_smul, smul_assoc, mul_smul, sq, mul_smul, hu,
    y_smul_c_smul, hu, smul_assoc, hu, add_assoc]
  congr 1
  rw [smul_smul, ← sq, smul_smul, ← add_smul]

private lemma xMinus_xPlus_weightVec {ν : ℂ} {u : V} (hu : u ∈ sl2WeightSpace V ν) :
    sl2F 0 • (sl2E 0 • u) =
      ((1 : ℂ) / 4) • (sl2Casimir • u) - (((1 : ℂ) / 4) * (ν ^ 2 + 2 * ν)) • u := by
  have hc := casimir_apply_weightVec hu
  have h1 : (4 : ℂ) • (sl2F 0 • (sl2E 0 • u)) = sl2Casimir • u - (ν ^ 2 + 2 * ν) • u := by
    rw [hc, add_sub_cancel_right]
  calc sl2F 0 • (sl2E 0 • u)
      = ((1 : ℂ) / 4) • ((4 : ℂ) • (sl2F 0 • (sl2E 0 • u))) := by
          rw [one_div, inv_smul_smul₀ (by norm_num)]
    _ = ((1 : ℂ) / 4) • (sl2Casimir • u - (ν ^ 2 + 2 * ν) • u) := by rw [h1]
    _ = ((1 : ℂ) / 4) • (sl2Casimir • u) - (((1 : ℂ) / 4) * (ν ^ 2 + 2 * ν)) • u := by
          rw [smul_sub, smul_smul]

private lemma xPlus_xMinus_weightVec {ν : ℂ} {u : V} (hu : u ∈ sl2WeightSpace V ν) :
    sl2E 0 • (sl2F 0 • u) = sl2F 0 • (sl2E 0 • u) + ν • u := by
  rw [mem_sl2WeightSpace_iff] at hu
  have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F 0 0)
  simp only [Nat.zero_add, sub_smul, mul_smul, hu] at hc
  rw [sub_eq_iff_eq_add, add_comm] at hc
  exact hc

private lemma xPlus_pow_mem_weightSpace {ν : ℂ} {u : V} (hu : u ∈ sl2WeightSpace V ν) (n : ℕ) :
    (sl2E 0 ^ n) • u ∈ sl2WeightSpace V (ν + 2 * (n : ℂ)) := by
  induction n with
  | zero => simpa using hu
  | succ n ihn =>
    rw [pow_succ', mul_smul]
    have hmem := lemma2_9_xPlus_mem ihn 0
    have heq : ν + 2 * (n : ℂ) + 2 = ν + 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rwa [heq] at hmem

private lemma xMinus_pow_mem_weightSpace {ν : ℂ} {u : V} (hu : u ∈ sl2WeightSpace V ν) (n : ℕ) :
    (sl2F 0 ^ n) • u ∈ sl2WeightSpace V (ν - 2 * (n : ℂ)) := by
  induction n with
  | zero => simpa using hu
  | succ n ihn =>
    rw [pow_succ', mul_smul]
    have hmem := lemma2_9_xMinus_mem ihn 0
    have heq : ν - 2 * (n : ℂ) - 2 = ν - 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rwa [heq] at hmem

private lemma xPlus_xMinus_pow_mem_pbw {μ : ℂ} {v₀ : V} (hv₀ : v₀ ∈ sl2WeightSpace V μ) :
    ∀ (a b : ℕ),
      sl2E 0 • ((sl2F 0 ^ a) • ((sl2E 0 ^ b) • v₀)) ∈
        ⨆ (a' : ℕ) (b' : ℕ),
          Submodule.span ℂ {(sl2F 0 ^ a') • ((sl2E 0 ^ b') • v₀)} := by
  set M : Submodule ℂ V :=
    ⨆ (a' : ℕ) (b' : ℕ), Submodule.span ℂ {(sl2F 0 ^ a') • ((sl2E 0 ^ b') • v₀)}
  have hmem_M : ∀ a' b' : ℕ, (sl2F 0 ^ a') • ((sl2E 0 ^ b') • v₀) ∈ M := fun a' b' ↦
    Submodule.mem_iSup_of_mem a'
      (Submodule.mem_iSup_of_mem b' (Submodule.mem_span_singleton_self _))
  intro a
  induction a with
  | zero =>
    intro b
    simpa [pow_succ', mul_smul] using hmem_M 0 (b + 1)
  | succ a iha =>
    intro b
    have hw : (sl2F 0 ^ a) • ((sl2E 0 ^ b) • v₀) ∈
        sl2WeightSpace V (μ + 2 * (b : ℂ) - 2 * (a : ℂ)) :=
      xMinus_pow_mem_weightSpace (xPlus_pow_mem_weightSpace hv₀ b) a
    have hcomm := xPlus_xMinus_weightVec hw
    rw [pow_succ', mul_smul, hcomm]
    refine M.add_mem ?_ ?_
    · have hrec : sl2E 0 • ((sl2F 0 ^ a) • ((sl2E 0 ^ b) • v₀)) ∈ M := iha b
      have hXMinus_M : ∀ w ∈ M, sl2F 0 • w ∈ M := by
        intro w hw
        induction hw using Submodule.iSup_induction' with
        | mem a' _ ha' =>
          induction ha' using Submodule.iSup_induction' with
          | mem b' z hz =>
            rw [Submodule.mem_span_singleton] at hz
            rcases hz with ⟨c, rfl⟩
            rw [y_smul_c_smul, ← mul_smul, ← pow_succ']
            exact M.smul_mem c (hmem_M (a' + 1) b')
          | zero => simp
          | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
        | zero => simp
        | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
      exact hXMinus_M _ hrec
    · exact M.smul_mem _ (hmem_M a b)

private lemma casimir_poly_diag {μ : ℂ} {v₀ : V} (hv₀ : v₀ ∈ sl2WeightSpace V μ) (n : ℕ) :
    (sl2F 0 ^ n) • ((sl2E 0 ^ n) • v₀) ∈
      Submodule.span ℂ (Set.range fun m : ℕ ↦ (sl2Casimir ^ m) • v₀) := by
  set S : Submodule ℂ V := Submodule.span ℂ (Set.range fun m : ℕ ↦ (sl2Casimir ^ m) • v₀)
  have hS_casimir : ∀ u ∈ S, sl2Casimir • u ∈ S := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨m, rfl⟩
      rw [← mul_smul, ← pow_succ']
      exact Submodule.subset_span ⟨m + 1, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [y_smul_c_smul]; exact S.smul_mem c hx
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    exact Submodule.subset_span ⟨0, by simp⟩
  | succ n ihn =>
    have hw : (sl2E 0 ^ n) • v₀ ∈ sl2WeightSpace V (μ + 2 * (n : ℂ)) :=
      xPlus_pow_mem_weightSpace hv₀ n
    have hstep : (sl2F 0 ^ (n + 1)) • ((sl2E 0 ^ (n + 1)) • v₀) =
        (sl2F 0 ^ n) • (sl2F 0 • (sl2E 0 • ((sl2E 0 ^ n) • v₀))) := by
      rw [pow_succ, pow_succ', mul_smul, mul_smul]
    rw [hstep, xMinus_xPlus_weightVec hw, smul_sub, y_smul_c_smul, y_smul_c_smul]
    have hcas_comm : ∀ m : ℕ,
        (sl2F 0 ^ m) • (sl2Casimir • ((sl2E 0 ^ n) • v₀)) =
          sl2Casimir • ((sl2F 0 ^ m) • ((sl2E 0 ^ n) • v₀)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_smul, mul_smul, ihm, casimir_comm_elem sl2Casimir_comm_xMinus0]
    rw [hcas_comm n]
    exact S.sub_mem (S.smul_mem _ (hS_casimir _ ihn)) (S.smul_mem _ ihn)

private def casimirEigenSubmodule (c : ℂ) : Submodule ℂ V where
  carrier := {w : V | sl2Casimir • w = c • w}
  zero_mem' := by simp
  add_mem' ha hb := by
    change sl2Casimir • (_ + _) = c • (_ + _)
    rw [smul_add, smul_add, ha, hb]
  smul_mem' α _ ha := by
    change sl2Casimir • (α • _) = c • (α • _)
    rw [y_smul_c_smul, ha, smul_comm]

private lemma casimirEigenSubmodule_eq_bot_or_top (h : IsSimpleSl2WeightModule V) (c : ℂ) :
    (casimirEigenSubmodule c : Submodule ℂ V) = ⊥ ∨
      (casimirEigenSubmodule c : Submodule ℂ V) = ⊤ := by
  by_cases hbot : (casimirEigenSubmodule c : Submodule ℂ V) = ⊥
  · exact Or.inl hbot
  · refine Or.inr (h.sl2_simple _ hbot ?_ ?_ ?_)
    · intro u hu
      change sl2Casimir • (sl2E 0 • u) = c • (sl2E 0 • u)
      rw [casimir_comm_elem sl2Casimir_comm_xPlus0, hu, y_smul_c_smul]
    · intro u hu
      change sl2Casimir • (sl2F 0 • u) = c • (sl2F 0 • u)
      rw [casimir_comm_elem sl2Casimir_comm_xMinus0, hu, y_smul_c_smul]
    · intro u hu
      change sl2Casimir • (sl2H 0 • u) = c • (sl2H 0 • u)
      rw [casimir_comm_elem sl2Casimir_comm_h0, hu, y_smul_c_smul]

private lemma exists_casimir_eigenvalue (h : IsSimpleSl2WeightModule V) {μ : ℂ} {v₀ : V}
    (hv₀_mem : v₀ ∈ sl2WeightSpace V μ) (hv₀_ne : v₀ ≠ 0) :
    ∃ τ_C : ℂ, ∀ w : V, sl2Casimir • w = τ_C • w := by
  let Wμ := sl2WeightSpace V μ
  let Cμ : Wμ →ₗ[ℂ] Wμ :=
    { toFun := fun x ↦ ⟨sl2Casimir • (x : V), casimir_mem_weightSpace x.2⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (y_smul_c_smul sl2Casimir c (x : V)) }
  let x₀ : Wμ := ⟨v₀, hv₀_mem⟩
  have hx₀_ne : x₀ ≠ 0 := Subtype.coe_ne_coe.mp hv₀_ne
  -- Wμ is spanned by the countable family { (sl2Casimir ^ m) • v₀ | m : ℕ }
  have hWμ_countable_span : Module.rank ℂ Wμ ≤ Cardinal.aleph0 := by
    let M : Submodule ℂ V :=
      ⨆ (a : ℕ) (b : ℕ), Submodule.span ℂ {(sl2F 0 ^ a) • ((sl2E 0 ^ b) • v₀)}
    have hM_top : M = ⊤ := by
      have hM_smul : ∀ y : YangianSl2,
          (∀ a b : ℕ, y • ((sl2F 0 ^ a) • ((sl2E 0 ^ b) • v₀)) ∈ M) →
          ∀ u ∈ M, y • u ∈ M := by
        intro y hy u hu
        induction hu using Submodule.iSup_induction' with
        | mem a _ ha =>
          induction ha using Submodule.iSup_induction' with
          | mem b z hz =>
            rw [Submodule.mem_span_singleton] at hz
            rcases hz with ⟨c, rfl⟩
            rw [y_smul_c_smul]
            exact M.smul_mem c (hy a b)
          | zero => simp
          | add _ _ _ _ hx hy' => rw [smul_add]; exact M.add_mem hx hy'
        | zero => simp
        | add _ _ _ _ hx hy' => rw [smul_add]; exact M.add_mem hx hy'
      refine h.sl2_simple M ?_
        (hM_smul (sl2E 0) fun a b ↦ xPlus_xMinus_pow_mem_pbw hv₀_mem a b)
        (hM_smul (sl2F 0) fun a b ↦ by
          rw [← mul_smul, ← pow_succ']
          exact Submodule.mem_iSup_of_mem (a + 1)
            (Submodule.mem_iSup_of_mem b (Submodule.mem_span_singleton_self _)))
        (hM_smul (sl2H 0) fun a b ↦ by
          have hw := xMinus_pow_mem_weightSpace (xPlus_pow_mem_weightSpace hv₀_mem b) a
          rw [mem_sl2WeightSpace_iff] at hw
          rw [hw]
          exact M.smul_mem _ (Submodule.mem_iSup_of_mem a
            (Submodule.mem_iSup_of_mem b (Submodule.mem_span_singleton_self _))))
      intro hbot
      have hv0 : v₀ ∈ M := by
        have h0 : (sl2F 0 ^ 0) • ((sl2E 0 ^ 0) • v₀) ∈ M :=
          Submodule.mem_iSup_of_mem 0
            (Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self _))
        simpa using h0
      rw [hbot, Submodule.mem_bot] at hv0
      exact hv₀_ne hv0
    let f : ℕ → Wμ := fun m ↦
      ⟨(sl2Casimir ^ m) • v₀, by
        induction m with
        | zero => rw [pow_zero, one_smul]; exact hv₀_mem
        | succ m ihm => rw [pow_succ', mul_smul]; exact casimir_mem_weightSpace ihm⟩
    have hspan_top : Submodule.span ℂ (Set.range f) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hyM : (y : V) ∈ M := hM_top ▸ Submodule.mem_top
      have hdecomp : (y : V) ∈
          (⨆ n : ℕ, Submodule.span ℂ {(sl2F 0 ^ n) • ((sl2E 0 ^ n) • v₀)}) ⊔
            ⨆ (p : ℕ × ℕ) (_ : p.1 ≠ p.2),
              Submodule.span ℂ {(sl2F 0 ^ p.1) • ((sl2E 0 ^ p.2) • v₀)} := by
        have hM_le : M ≤
            (⨆ n : ℕ, Submodule.span ℂ {(sl2F 0 ^ n) • ((sl2E 0 ^ n) • v₀)}) ⊔
              ⨆ (p : ℕ × ℕ) (_ : p.1 ≠ p.2),
                Submodule.span ℂ {(sl2F 0 ^ p.1) • ((sl2E 0 ^ p.2) • v₀)} := by
          refine iSup₂_le fun a b ↦ ?_
          by_cases hab : a = b
          · subst hab
            exact le_trans
              (le_iSup (fun n : ℕ ↦ Submodule.span ℂ {(sl2F 0 ^ n) • ((sl2E 0 ^ n) • v₀)}) a)
              le_sup_left
          · refine le_trans ?_ le_sup_right
            exact le_iSup₂ (f := fun (p : ℕ × ℕ) (_ : p.1 ≠ p.2) ↦
              Submodule.span ℂ {(sl2F 0 ^ p.1) • ((sl2E 0 ^ p.2) • v₀)}) (a, b) hab
        exact hM_le hyM
      rw [Submodule.mem_sup] at hdecomp
      rcases hdecomp with ⟨y_diag, hy_diag, y_off, hy_off, hy_eq⟩
      have hdiag_ws : y_diag ∈ sl2WeightSpace V μ := by
        have h_le : (⨆ n : ℕ, Submodule.span ℂ {(sl2F 0 ^ n) • ((sl2E 0 ^ n) • v₀)}) ≤
            sl2WeightSpace V μ := by
          refine iSup_le fun n ↦ ?_
          rw [Submodule.span_singleton_le_iff_mem]
          have hw := xMinus_pow_mem_weightSpace (xPlus_pow_mem_weightSpace hv₀_mem n) n
          simpa using hw
        exact h_le hy_diag
      have hoff_ws : y_off ∈ sl2WeightSpace V μ := by
        have hy_off_eq : y_off = (y : V) - y_diag := eq_sub_of_add_eq' hy_eq
        rw [hy_off_eq]
        exact (sl2WeightSpace V μ).sub_mem y.2 hdiag_ws
      have hoff_rest : y_off ∈ ⨆ (ν : ℂ) (_ : ν ≠ μ), sl2WeightSpace V ν := by
        have h_le : (⨆ (p : ℕ × ℕ) (_ : p.1 ≠ p.2),
            Submodule.span ℂ {(sl2F 0 ^ p.1) • ((sl2E 0 ^ p.2) • v₀)}) ≤
            ⨆ (ν : ℂ) (_ : ν ≠ μ), sl2WeightSpace V ν := by
          refine iSup₂_le fun p hp ↦ ?_
          rw [Submodule.span_singleton_le_iff_mem]
          have hne : μ + 2 * (p.2 : ℂ) - 2 * (p.1 : ℂ) ≠ μ := by
            intro heq
            have hp12 : (p.1 : ℂ) = (p.2 : ℂ) := by linear_combination -heq / 2
            exact hp (Nat.cast_injective hp12)
          exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne
            (xMinus_pow_mem_weightSpace (xPlus_pow_mem_weightSpace hv₀_mem p.2) p.1))
        exact h_le hy_off
      have hy_off0 : y_off = 0 :=
        Submodule.disjoint_def.mp (sl2WeightSpace_iSupIndep V μ) y_off hoff_ws hoff_rest
      have hy_eq' : (y : V) = y_diag := by rw [← hy_eq, hy_off0, add_zero]
      have hdiag_S : y_diag ∈ Submodule.span ℂ (Set.range fun m : ℕ ↦ (sl2Casimir ^ m) • v₀) := by
        have h_le : (⨆ n : ℕ, Submodule.span ℂ {(sl2F 0 ^ n) • ((sl2E 0 ^ n) • v₀)}) ≤
            Submodule.span ℂ (Set.range fun m : ℕ ↦ (sl2Casimir ^ m) • v₀) := by
          refine iSup_le fun n ↦ ?_
          rw [Submodule.span_singleton_le_iff_mem]
          exact casimir_poly_diag hv₀_mem n
        exact h_le hy_diag
      have hspan_le : Submodule.span ℂ (Set.range fun m : ℕ ↦ (sl2Casimir ^ m) • v₀) ≤
          (Submodule.span ℂ (Set.range f)).map Wμ.subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        exact ⟨f m, Submodule.subset_span ⟨m, rfl⟩, rfl⟩
      rcases hspan_le hdiag_S with ⟨z, hz_mem, hz_eq⟩
      have hyz : y = z := Subtype.ext (hy_eq'.trans hz_eq.symm)
      rwa [hyz]
    have h1 : Module.rank ℂ Wμ ≤ Cardinal.mk (Set.range f) := by
      calc Module.rank ℂ Wμ
          = Module.rank ℂ (⊤ : Submodule ℂ Wμ) := (rank_top ℂ Wμ).symm
        _ = Module.rank ℂ (Submodule.span ℂ (Set.range f)) := by rw [hspan_top]
        _ ≤ Cardinal.mk (Set.range f) := rank_span_le _
    have h2 : Cardinal.lift.{0} (Cardinal.mk (Set.range f)) ≤ Cardinal.lift (Cardinal.mk ℕ) :=
      Cardinal.mk_range_le_lift
    rw [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] at h2
    exact le_trans h1 h2
  -- Suppose sl2Casimir • v₀ is never a scalar multiple of v₀; construct uncountably many
  -- linearly independent resolvent vectors in Wμ
  by_cases hex : ∃ τ_C : ℂ, sl2Casimir • v₀ = τ_C • v₀
  · rcases hex with ⟨τ_C, hτ⟩
    refine ⟨τ_C, ?_⟩
    have hE_ne_bot : (casimirEigenSubmodule τ_C : Submodule ℂ V) ≠ ⊥ := fun hbot ↦
      hv₀_ne (by have hm : v₀ ∈ (casimirEigenSubmodule τ_C : Submodule ℂ V) := hτ
                 rwa [hbot, Submodule.mem_bot] at hm)
    have hE_top : (casimirEigenSubmodule τ_C : Submodule ℂ V) = ⊤ :=
      (casimirEigenSubmodule_eq_bot_or_top h τ_C).resolve_left hE_ne_bot
    exact fun w ↦
      show w ∈ (casimirEigenSubmodule τ_C : Submodule ℂ V) from hE_top ▸ Submodule.mem_top
  · push Not at hex
    exfalso
    let idW : Wμ →ₗ[ℂ] Wμ := LinearMap.id
    -- Every T_c := sl2Casimir • · - c • id is bijective on V, hence Cμ - c • id is bijective on Wμ
    have h_res : ∀ c : ℂ, ∃ w : Wμ, (Cμ - c • idW) w = x₀ := by
      intro c
      let Tc : V →ₗ[ℂ] V :=
        { toFun := fun u ↦ sl2Casimir • u - c • u
          map_add' := fun u v ↦ by rw [smul_add, smul_add]; abel
          map_smul' := fun α u ↦ by
            simp only [RingHom.id_apply]
            rw [y_smul_c_smul sl2Casimir α u, smul_sub, smul_comm c α u] }
      have hTc_xPlus : ∀ u, Tc (sl2E 0 • u) = sl2E 0 • Tc u := fun u ↦ by
        simp only [Tc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [casimir_comm_elem sl2Casimir_comm_xPlus0, smul_sub, y_smul_c_smul (sl2E 0) c u]
      have hTc_xMinus : ∀ u, Tc (sl2F 0 • u) = sl2F 0 • Tc u := fun u ↦ by
        simp only [Tc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [casimir_comm_elem sl2Casimir_comm_xMinus0, smul_sub, y_smul_c_smul (sl2F 0) c u]
      have hTc_h0 : ∀ u, Tc (sl2H 0 • u) = sl2H 0 • Tc u := fun u ↦ by
        simp only [Tc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [casimir_comm_elem sl2Casimir_comm_h0, smul_sub, y_smul_c_smul (sl2H 0) c u]
      have hTc_v0 : Tc v₀ ≠ 0 := sub_ne_zero.mpr (hex c)
      have hrange : LinearMap.range Tc = ⊤ :=
        h.sl2_simple (LinearMap.range Tc)
          (fun hbot ↦ hTc_v0 (by
            have hm : Tc v₀ ∈ LinearMap.range Tc := ⟨v₀, rfl⟩
            rw [hbot, Submodule.mem_bot] at hm; exact hm))
          (fun _ ⟨u, hu⟩ ↦ ⟨sl2E 0 • u, by rw [hTc_xPlus, hu]⟩)
          (fun _ ⟨u, hu⟩ ↦ ⟨sl2F 0 • u, by rw [hTc_xMinus, hu]⟩)
          (fun _ ⟨u, hu⟩ ↦ ⟨sl2H 0 • u, by rw [hTc_h0, hu]⟩)
      have hv0_range : v₀ ∈ LinearMap.range Tc := hrange ▸ Submodule.mem_top
      rcases hv0_range with ⟨u, hu⟩
      have hwi : DirectSum.IsInternal (sl2WeightSpace V) :=
        (isSl2WeightModule_iff V).mp h.isWeight
      rcases hwi.2 u with ⟨d, rfl⟩
      refine ⟨d μ, Subtype.ext ?_⟩
      have hTc_ws : ∀ (ν : ℂ) (z : sl2WeightSpace V ν),
          Tc (z : V) ∈ sl2WeightSpace V ν := fun ν z ↦
        (sl2WeightSpace V ν).sub_mem (casimir_mem_weightSpace z.2)
          ((sl2WeightSpace V ν).smul_mem c z.2)
      have hex_d' : ∀ e : DirectSum ℂ (fun ν : ℂ ↦ sl2WeightSpace V ν),
          ∃ e' : DirectSum ℂ (fun ν : ℂ ↦ sl2WeightSpace V ν),
            DirectSum.coeAddMonoidHom (sl2WeightSpace V) e' =
              Tc (DirectSum.coeAddMonoidHom (sl2WeightSpace V) e) ∧
            (e' μ : V) = Tc (e μ : V) := by
        intro e
        induction e using DirectSum.induction_on with
        | zero => exact ⟨0, by simp, by simp⟩
        | of ν z =>
          refine ⟨DirectSum.of (fun ν ↦ sl2WeightSpace V ν) ν ⟨Tc (z : V), hTc_ws ν z⟩, ?_, ?_⟩
          · simp only [DirectSum.coeAddMonoidHom_of]
          · by_cases hνμ : μ = ν
            · subst hνμ; simp [DirectSum.of_eq_same]
            · simp [DirectSum.of_eq_of_ne ν μ _ hνμ]
        | add e₁ e₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨e₁', hcoe₁, hμ₁⟩
          rcases ih₂ with ⟨e₂', hcoe₂, hμ₂⟩
          refine ⟨e₁' + e₂', ?_, ?_⟩
          · rw [map_add, map_add, map_add, hcoe₁, hcoe₂]
          · simp [hμ₁, hμ₂, map_add]
      rcases hex_d' d with ⟨d', hd'_coe, hd'_μ⟩
      have hd'_eq : d' = DirectSum.of (fun ν ↦ sl2WeightSpace V ν) μ x₀ := by
        apply hwi.1
        rw [hd'_coe, hu, DirectSum.coeAddMonoidHom_of]
      have hμ_eq :=
        congr_arg (fun e : DirectSum ℂ (fun ν : ℂ ↦ sl2WeightSpace V ν) ↦ (e μ : V)) hd'_eq
      rw [hd'_μ, DirectSum.of_eq_same] at hμ_eq
      exact hμ_eq
    choose w hw using h_res
    have hCμ_inj : ∀ c : ℂ, Function.Injective (Cμ - c • idW) := by
      intro c
      rw [← LinearMap.ker_eq_bot]
      have hK_ne_top : (casimirEigenSubmodule c : Submodule ℂ V) ≠ ⊤ := fun htop ↦
        hex c (show v₀ ∈ (casimirEigenSubmodule c : Submodule ℂ V) from htop ▸ Submodule.mem_top)
      have hK_bot : (casimirEigenSubmodule c : Submodule ℂ V) = ⊥ :=
        (casimirEigenSubmodule_eq_bot_or_top h c).resolve_right hK_ne_top
      rw [eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        sub_eq_zero] at hz
      have hzK : (z : V) ∈ (casimirEigenSubmodule c : Submodule ℂ V) := congr_arg Subtype.val hz
      rw [hK_bot, Submodule.mem_bot] at hzK
      exact Subtype.ext hzK
    have hli : LinearIndependent ℂ w := by
      rw [linearIndependent_iff']
      intro s g hsum c₀ hc₀
      let Q : Finset ℂ → Polynomial ℂ := fun t ↦ ∏ d ∈ t, (Polynomial.X - Polynomial.C d)
      have hQ_eval : ∀ (t : Finset ℂ) (c : ℂ), c ∈ t →
          Polynomial.aeval Cμ (Q t) (w c) = Polynomial.aeval Cμ (Q (t.erase c)) x₀ := by
        intro t c hc
        have hQ_split : Q t = Q (t.erase c) * (Polynomial.X - Polynomial.C c) := by
          rw [mul_comm]
          exact (Finset.mul_prod_erase t (fun d ↦ Polynomial.X - Polynomial.C d) hc).symm
        rw [hQ_split, map_mul, mul_apply_eq_comp]
        have hlin : Polynomial.aeval Cμ (Polynomial.X - Polynomial.C c) = Cμ - c • idW := by
          simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, idW]
        rw [hlin, hw c]
      have h0 := congr_arg (Polynomial.aeval Cμ (Q s)) hsum
      rw [map_zero, map_sum] at h0
      let P : Polynomial ℂ := ∑ c ∈ s, Polynomial.C (g c) * Q (s.erase c)
      have hP_x0 : Polynomial.aeval Cμ P x₀ = 0 := by
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Module.End.one_eq_id, LinearMap.sum_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply]
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [map_smul, hQ_eval s c hc]
      have hP_zero : P = 0 := by
        by_contra hP_ne
        have hP_eq := (IsAlgClosed.splits P).eq_prod_roots
        let roots := P.roots
        have h_eval := hP_x0
        rw [hP_eq, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Module.End.one_eq_id, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply] at h_eval
        have h_prod_inj : Function.Injective
            (Polynomial.aeval Cμ (roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod) := by
          induction roots using Multiset.induction_on with
          | empty => simp [Function.injective_id]
          | cons r rs ihrs =>
            rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
            have hlin : Polynomial.aeval Cμ (Polynomial.X - Polynomial.C r) = Cμ - r • idW := by
              simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, idW]
            rw [hlin]
            intro x y hxy
            apply ihrs
            apply hCμ_inj r
            simpa [mul_apply_eq_comp] using hxy
        have h_nonz : Polynomial.aeval Cμ
            (roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod x₀ ≠ 0 := by
          intro hz
          apply hx₀_ne
          apply h_prod_inj
          rw [map_zero]
          exact hz
        have h_smul0 := smul_eq_zero.mp h_eval
        rcases h_smul0 with hlc | h_zero
        · exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hlc
        · exact h_nonz h_zero
      have heval_c0 := congr_arg (Polynomial.evalRingHom c₀) hP_zero
      simp only [P, Q, map_zero, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at heval_c0
      rw [Finset.sum_eq_single c₀
        (fun c hc hcc0 ↦ by
          have hmem_erase : c₀ ∈ s.erase c := Finset.mem_erase.mpr ⟨hcc0.symm, hc₀⟩
          rw [Finset.prod_eq_zero hmem_erase (sub_self c₀), mul_zero])
        (fun hc ↦ absurd hc₀ hc)] at heval_c0
      refine (mul_eq_zero.mp heval_c0).resolve_right ?_
      rw [Finset.prod_eq_zero_iff]
      push Not
      intro d hd
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
    have hcard : Cardinal.lift (Cardinal.mk ℂ) ≤ Module.rank ℂ Wμ := by
      have h1 := hli.cardinal_lift_le_rank
      rwa [Cardinal.lift_uzero] at h1
    have hle_aleph0 : Cardinal.lift (Cardinal.mk ℂ) ≤ Cardinal.aleph0 :=
      le_trans hcard hWμ_countable_span
    have halt : (Cardinal.aleph0 : Cardinal) < Cardinal.lift (Cardinal.mk ℂ) := by
      have hlt : (Cardinal.aleph0 : Cardinal.{0}) < Cardinal.mk ℂ :=
        lt_of_lt_of_le (by rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum)
          (Cardinal.mk_le_of_injective Complex.ofReal_injective)
      have hlt' := Cardinal.lift_lt.mpr hlt
      rwa [Cardinal.lift_aleph0] at hlt'
    exact not_lt_of_ge hle_aleph0 halt

/-- **Lemma 2.10** (`main.tex:224–232`, Mazorchuk Theorem 3.4.1): Any simple weight
$\mathfrak{sl}_{2}$-module $V$ over $\mathbb{C}$ that is neither highest weight nor lowest
weight is infinite-dimensional and admits parameters $\mu, \tau \in \mathbb{C}$ and a
$\mathbb{C}$-basis $\{v_{\mu+2k} \mid k \in \mathbb{Z}\}$ satisfying the explicit
$\mathfrak{sl}_{2}$-action formulas of Lemma 2.10. -/
theorem lemma2_10_sl2_dense_basis (h : IsSimpleSl2WeightModule V) :
    ¬ Module.Finite ℂ V ∧
      ∃ (μ τ : ℂ) (B : Module.Basis ℤ ℂ V), IsSl2DenseBasis μ τ B := by
  have hex_ws : ∃ μ : ℂ, sl2WeightSpace V μ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : Submodule ℂ V) = ⊥ := by
      rw [← ((isSl2WeightModule_iff V).mp h.isWeight).submodule_iSup_eq_top]
      simp [hall]
    have := h.nontrivial
    exact bot_ne_top htop.symm
  classical
  let μ := Classical.choose hex_ws
  have hμ_ne_bot : sl2WeightSpace V μ ≠ ⊥ := Classical.choose_spec hex_ws
  have hex_v₀ : ∃ v : V, v ∈ sl2WeightSpace V μ ∧ v ≠ 0 := by
    have : Nontrivial (sl2WeightSpace V μ) := Submodule.nontrivial_iff_ne_bot.mpr hμ_ne_bot
    obtain ⟨v₀_sub, hv₀_sub_ne⟩ := exists_ne (0 : sl2WeightSpace V μ)
    exact ⟨v₀_sub, v₀_sub.2, fun h0 ↦ hv₀_sub_ne (Subtype.ext h0)⟩
  let v₀ : V := Classical.choose hex_v₀
  have hv₀_mem : v₀ ∈ sl2WeightSpace V μ := (Classical.choose_spec hex_v₀).1
  have hv₀_ne : v₀ ≠ 0 := (Classical.choose_spec hex_v₀).2
  let τ_C := Classical.choose (exists_casimir_eigenvalue h hv₀_mem hv₀_ne)
  have hcas : ∀ w : V, sl2Casimir • w = τ_C • w :=
    Classical.choose_spec (exists_casimir_eigenvalue h hv₀_mem hv₀_ne)
  let τ : ℂ := τ_C + 1
  -- On any weight vector u ∈ V_{μ + 2k}, sl2F 0 • (sl2E 0 • u) = aCoeff τ (μ + 2k) • u
  have h_xm_xp_on_ws : ∀ (k : ℤ) {u : V}, u ∈ sl2WeightSpace V (μ + 2 * (k : ℂ)) →
      sl2F 0 • (sl2E 0 • u) = aCoeff τ (μ + 2 * (k : ℂ)) • u := by
    intro k u hu
    rw [xMinus_xPlus_weightVec hu, hcas u, smul_smul, ← sub_smul]
    congr 1
    simp only [τ, aCoeff_def]
    ring
  have ha_ne : ∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0 := by
    intro k ha0
    -- Construct a nonzero vector of weight μ + 2k
    have hex_k : ∃ u : V, u ∈ sl2WeightSpace V (μ + 2 * (k : ℂ)) ∧ u ≠ 0 := by
      rcases le_total 0 k with hnonneg | hnonpos
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnonneg
        have hpos : ∀ m : ℕ, (sl2E 0 ^ m) • v₀ ∈ sl2WeightSpace V (μ + 2 * (m : ℂ)) ∧
            (sl2E 0 ^ m) • v₀ ≠ 0 := by
          intro m
          induction m with
          | zero =>
            simp only [pow_zero, one_smul, Nat.cast_zero, mul_zero, add_zero]
            exact ⟨hv₀_mem, hv₀_ne⟩
          | succ m ihm =>
            rw [pow_succ', mul_smul]
            refine ⟨?_, h.no_highest_weight _ ihm.2⟩
            have hm := lemma2_9_xPlus_mem ihm.1 0
            have heq : μ + 2 * (m : ℂ) + 2 = μ + 2 * ((m + 1 : ℕ) : ℂ) := by push_cast; ring
            rwa [heq] at hm
        have hk_eq : (k : ℂ) = (n : ℂ) := by rw [hn]; simp
        rw [hk_eq]
        exact ⟨_, hpos n⟩
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnonpos)
        have hneg : ∀ m : ℕ, (sl2F 0 ^ m) • v₀ ∈ sl2WeightSpace V (μ - 2 * (m : ℂ)) ∧
            (sl2F 0 ^ m) • v₀ ≠ 0 := by
          intro m
          induction m with
          | zero =>
            simp only [pow_zero, one_smul, Nat.cast_zero, mul_zero, sub_zero]
            exact ⟨hv₀_mem, hv₀_ne⟩
          | succ m ihm =>
            rw [pow_succ', mul_smul]
            refine ⟨?_, h.no_lowest_weight _ ihm.2⟩
            have hm := lemma2_9_xMinus_mem ihm.1 0
            have heq : μ - 2 * (m : ℂ) - 2 = μ - 2 * ((m + 1 : ℕ) : ℂ) := by push_cast; ring
            rwa [heq] at hm
        have hk_eq : μ + 2 * (k : ℂ) = μ - 2 * (n : ℂ) := by
          have : k = -(n : ℤ) := by omega
          rw [this]; push_cast; ring
        rw [hk_eq]
        exact ⟨_, hneg n⟩
    rcases hex_k with ⟨u, hu_mem, hu_ne⟩
    have hxp_ne : sl2E 0 • u ≠ 0 := h.no_highest_weight u hu_ne
    have hxm_ne : sl2F 0 • (sl2E 0 • u) ≠ 0 := h.no_lowest_weight _ hxp_ne
    rw [h_xm_xp_on_ws k hu_mem, ha0, zero_smul] at hxm_ne
    exact hxm_ne rfl
  -- Define vPos : ℕ → V and vNeg : ℕ → V recursively
  let vPos : ℕ → V := Nat.rec v₀ fun n prev ↦
    (aCoeff τ (μ + 2 * (n : ℂ)))⁻¹ • (sl2E 0 • prev)
  let vNeg : ℕ → V := Nat.rec v₀ fun _ prev ↦ sl2F 0 • prev
  let v : ℤ → V
    | Int.ofNat n => vPos n
    | Int.negSucc n => vNeg (n + 1)
  have hv_mem : ∀ k : ℤ, v k ∈ sl2WeightSpace V (μ + 2 * (k : ℂ)) := by
    have hvPos_mem : ∀ n : ℕ, vPos n ∈ sl2WeightSpace V (μ + 2 * (n : ℂ)) := by
      intro n
      induction n with
      | zero => simpa [vPos] using hv₀_mem
      | succ n ihn =>
        simp only [vPos]
        refine (sl2WeightSpace V _).smul_mem _ ?_
        have hm := lemma2_9_xPlus_mem ihn 0
        have heq : μ + 2 * (n : ℂ) + 2 = μ + 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rwa [heq] at hm
    have hvNeg_mem : ∀ n : ℕ, vNeg n ∈ sl2WeightSpace V (μ - 2 * (n : ℂ)) := by
      intro n
      induction n with
      | zero => simpa [vNeg] using hv₀_mem
      | succ n ihn =>
        simp only [vNeg]
        have hm := lemma2_9_xMinus_mem ihn 0
        have heq : μ - 2 * (n : ℂ) - 2 = μ - 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rwa [heq] at hm
    intro k
    cases k with
    | ofNat n => simpa [v] using hvPos_mem n
    | negSucc n =>
      have heq : μ + 2 * (Int.negSucc n : ℂ) = μ - 2 * ((n + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [heq]
      exact hvNeg_mem (n + 1)
  have hv_ne : ∀ k : ℤ, v k ≠ 0 := by
    have hvPos_ne : ∀ n : ℕ, vPos n ≠ 0 := by
      intro n
      induction n with
      | zero => exact hv₀_ne
      | succ n ihn =>
        simp only [vPos]
        exact smul_ne_zero (inv_ne_zero (by simpa using ha_ne n)) (h.no_highest_weight _ ihn)
    have hvNeg_ne : ∀ n : ℕ, vNeg n ≠ 0 := by
      intro n
      induction n with
      | zero => exact hv₀_ne
      | succ n ihn =>
        simp only [vNeg]
        exact h.no_lowest_weight _ ihn
    intro k
    cases k with
    | ofNat n => exact hvPos_ne n
    | negSucc n => exact hvNeg_ne (n + 1)
  have hxMinus_v : ∀ k : ℤ, sl2F 0 • v k = v (k - 1) := by
    intro k
    cases k with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        have hk_eq : (Int.ofNat (n + 1) - 1 : ℤ) = Int.ofNat n := by simp
        rw [hk_eq]
        change sl2F 0 • ((aCoeff τ (μ + 2 * (n : ℂ)))⁻¹ • (sl2E 0 • vPos n)) = vPos n
        have ha_n : aCoeff τ (μ + 2 * (n : ℂ)) ≠ 0 := by simpa using ha_ne (n : ℤ)
        rw [y_smul_c_smul, h_xm_xp_on_ws (n : ℤ) (hv_mem (n : ℤ)), smul_smul]
        simp only [Int.cast_natCast]
        rw [inv_mul_cancel₀ ha_n, one_smul]
    | negSucc n =>
      have hk_eq : (Int.negSucc n - 1 : ℤ) = Int.negSucc (n + 1) := by simp
      rw [hk_eq]
  have hxPlus_v : ∀ k : ℤ, sl2E 0 • v k = aCoeff τ (μ + 2 * (k : ℂ)) • v (k + 1) := by
    intro k
    cases k with
    | ofNat n =>
      have hk_eq : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
      rw [hk_eq]
      change sl2E 0 • vPos n =
        aCoeff τ (μ + 2 * (n : ℂ)) • ((aCoeff τ (μ + 2 * (n : ℂ)))⁻¹ • (sl2E 0 • vPos n))
      have ha_n : aCoeff τ (μ + 2 * (n : ℂ)) ≠ 0 := by simpa using ha_ne (n : ℤ)
      rw [smul_smul, mul_inv_cancel₀ ha_n, one_smul]
    | negSucc n =>
      cases n with
      | zero =>
        have hk_eq : (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 := rfl
        rw [hk_eq]
        simp only [v, vNeg, vPos, Int.cast_negSucc, zero_add, Nat.cast_one, Nat.rec_zero]
        rw [xPlus_xMinus_weightVec hv₀_mem, h_xm_xp_on_ws 0 (hv_mem 0), ← add_smul]
        congr 1
        have hs := aCoeff_shift τ μ
        have heq : μ + 2 * (-1 : ℂ) = μ - 2 := by ring
        rw [heq, hs]
        simp
      | succ n =>
        have hk_eq : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := rfl
        rw [hk_eq]
        change sl2E 0 • (sl2F 0 • vNeg (n + 1)) =
          aCoeff τ (μ + 2 * (Int.negSucc (n + 1) : ℂ)) • vNeg (n + 1)
        rw [xPlus_xMinus_weightVec (hv_mem (Int.negSucc n)),
          h_xm_xp_on_ws (Int.negSucc n) (hv_mem (Int.negSucc n)), ← add_smul]
        congr 1
        have hs := aCoeff_shift τ (μ + 2 * (Int.negSucc n : ℂ))
        have heq : μ + 2 * (Int.negSucc (n + 1) : ℂ) = μ + 2 * (Int.negSucc n : ℂ) - 2 := by
          push_cast; ring
        rw [heq, hs]
  have hh0_v : ∀ k : ℤ, sl2H 0 • v k = (μ + 2 * (k : ℂ)) • v k := by
    intro k
    have hmem := hv_mem k
    rwa [mem_sl2WeightSpace_iff] at hmem
  have hli : LinearIndependent ℂ v := by
    have h_indep : iSupIndep (fun k : ℤ ↦ sl2WeightSpace V (μ + 2 * (k : ℂ))) := by
      refine (sl2WeightSpace_iSupIndep V).comp (f := fun k : ℤ ↦ μ + 2 * (k : ℂ)) ?_
      intro k₁ k₂ heq
      have hk : (k₁ : ℂ) = (k₂ : ℂ) := by linear_combination heq / 2
      exact Int.cast_injective hk
    exact iSupIndep.linearIndependent _ h_indep hv_mem hv_ne
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    have hspan_smul : ∀ y : YangianSl2,
        (∀ k : ℤ, y • v k ∈ Submodule.span ℂ (Set.range v)) →
        ∀ u ∈ Submodule.span ℂ (Set.range v), y • u ∈ Submodule.span ℂ (Set.range v) := by
      intro y hy u hu
      induction hu using Submodule.span_induction with
      | mem _ hmem => rcases hmem with ⟨k, rfl⟩; exact hy k
      | zero => simp
      | add _ _ _ _ hx hy' =>
        rw [smul_add]; exact (Submodule.span ℂ (Set.range v)).add_mem hx hy'
      | smul c _ _ hx =>
        rw [y_smul_c_smul]; exact (Submodule.span ℂ (Set.range v)).smul_mem c hx
    refine h.sl2_simple (Submodule.span ℂ (Set.range v)) ?_
      (hspan_smul (sl2E 0) fun k ↦ by
        rw [hxPlus_v]
        exact (Submodule.span ℂ (Set.range v)).smul_mem _ (Submodule.subset_span ⟨k + 1, rfl⟩))
      (hspan_smul (sl2F 0) fun k ↦ by
        rw [hxMinus_v]; exact Submodule.subset_span ⟨k - 1, rfl⟩)
      (hspan_smul (sl2H 0) fun k ↦ by
        rw [hh0_v]
        exact (Submodule.span ℂ (Set.range v)).smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
    intro hbot
    have h0 : v 0 ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
    rw [hbot, Submodule.mem_bot] at h0
    exact hv_ne 0 h0
  let B : Module.Basis ℤ ℂ V := Module.Basis.mk hli (le_of_eq hspan.symm)
  refine ⟨fun _ ↦ Module.Finite.not_linearIndependent_of_infinite B B.linearIndependent,
    μ, τ, B, (isSl2DenseBasis_iff μ τ B).mpr ⟨?_, ?_, ?_, ha_ne⟩⟩
  · intro k; simp [B, Module.Basis.mk_apply, hxMinus_v]
  · intro k; simp [B, Module.Basis.mk_apply, hxPlus_v]
  · intro k; simp [B, Module.Basis.mk_apply, hh0_v]

end MazorchukProof

end Papers.arxiv_2207_04432
