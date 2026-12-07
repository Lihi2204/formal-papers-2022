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

public import Papers.arxiv_2207_04432.DenseModules
public import Papers.arxiv_2207_04432.MazorchukDenseSl2
public import Papers.arxiv_2207_04432.Section4Annihilation
public import Papers.arxiv_2207_04432.Section4Chain
public import Papers.arxiv_2207_04432.WeightSubmodule

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Simple Weight $\mathrm{Y}(\mathfrak{sl}_{2})$-Modules (Theorem 1.1)

This module completes the proof of Main **Theorem 1.1** (`main.tex:115–123`,
`theorem1_1_classification`) of Zhou, Tan, and Xia (`arXiv:2207.04432`):

1. Stability of $W = \mathrm{span}\{\ldots, w_{-2}, w_{-1}, w_0, w_1, w_2, \ldots\}$ under the
   generating set $\{X_0^+, X_0^-, H_0, H_1\}$ (`chainSpan_eq_top`), yielding $V = W$.
2. Irreducibility of $V$ as an $\mathfrak{sl}_2$-module (`isSimpleSl2WeightModule_of_oneDim`).
3. Application of **Lemma 2.10** (Mazorchuk Theorem 3.4.1) and **Proposition 3.1** (`DenseModules`)
   to show $V \cong V(\mu, \tau, b_\mu)$ when $V$ is neither finite-dimensional, highest weight,
   nor lowest weight (`theorem1_1_classification`), together with concrete non-vacuity checks
   (`theorem1_1_nonvacuity`) and a module-level counterexample showing why the complex condition
   $\mu \neq 0$ cannot be narrowed to a real interval $\mu_0 \in (0, 2]$
   (`theorem1_1_real_interval_counterexample`).
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section MainClassification

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

private lemma y_smul_c_smul (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

/-- Step (2) of the proof of Theorem 1.1 (`main.tex`, lines 601–626):
$X_0^+ \cdot w_{-n} = p_n w_{-n+1}$ for all $n \in \mathbb{Z}_{>0}$. -/
private lemma xPlus_zero_chainVec_neg {μ : ℂ} {w : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) :
    ∀ m : ℕ, ∃ p : ℂ,
      sl2E 0 • chainVec w (Int.negSucc m) = p • chainVec w (Int.negSucc m + 1) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  intro m
  induction m with
  | zero =>
    have hneg1 : chainVec w (Int.negSucc 0) = sl2F 0 • w := by
      rw [show Int.negSucc 0 = (-1 : ℤ) from rfl, chainVec_neg_one]
    have hsucc : Int.negSucc 0 + 1 = (0 : ℤ) := rfl
    rw [hneg1, hsucc, chainVec_zero]
    have hm : sl2E 0 • (sl2F 0 • w) ∈ Submodule.span ℂ {w} := by
      rw [← hws]
      have h1 := lemma2_9_xPlus_mem (lemma2_9_xMinus_mem hw_mem 0) 0
      have heq : μ - 2 + 2 = μ := sub_add_cancel μ 2
      rwa [heq] at h1
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨p, hp⟩
    exact ⟨p, hp.symm⟩
  | succ m ihm =>
    rcases ihm with ⟨pm, hpm⟩
    refine ⟨μ + 2 * (Int.negSucc m : ℂ) + pm, ?_⟩
    rw [chainVec_negSucc_succ]
    have hc := congr_arg (fun z : YangianSl2 ↦ z • chainVec w (Int.negSucc m))
      (sl2E_comm_sl2F 0 0)
    simp only [Nat.zero_add, sub_smul, mul_smul] at hc
    have hh0 : sl2H 0 • chainVec w (Int.negSucc m) =
        (μ + 2 * (Int.negSucc m : ℂ)) • chainVec w (Int.negSucc m) :=
      mem_sl2WeightSpace_iff.mp (chainVec_mem_weightSpace hw_mem (Int.negSucc m))
    have heq : sl2E 0 • (sl2F 0 • chainVec w (Int.negSucc m)) =
        (μ + 2 * (Int.negSucc m : ℂ)) • chainVec w (Int.negSucc m) +
          sl2F 0 • (sl2E 0 • chainVec w (Int.negSucc m)) := by
      rw [← hh0, ← hc]; abel
    have hxm_step : sl2F 0 • chainVec w (Int.negSucc m + 1) =
        chainVec w (Int.negSucc (m + 1) + 1) := by
      cases m with
      | zero =>
        change sl2F 0 • chainVec w 0 = chainVec w (-1)
        rw [chainVec_zero, chainVec_neg_one]
      | succ m' =>
        have h1 : Int.negSucc (m' + 1) + 1 = Int.negSucc m' := by omega
        have h2 : Int.negSucc (m' + 2) + 1 = Int.negSucc (m' + 1) := by omega
        rw [h1, h2, chainVec_negSucc_succ]
    rw [heq, hpm, y_smul_c_smul, hxm_step]
    have hidx : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
    rw [hidx, ← add_smul]

/-- Step (3) of the proof of Theorem 1.1 (`main.tex`, line 629):
$X_0^- \cdot w_{m+1} = q_m w_m$ for all $m \in \mathbb{N}$. -/
private lemma xMinus_zero_chainVec_pos {μ : ℂ} {w : V}
    (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) :
    ∀ m : ℕ, ∃ q : ℂ,
      sl2F 0 • chainVec w ((m + 1 : ℕ) : ℤ) = q • chainVec w (m : ℤ) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  intro m
  induction m with
  | zero =>
    have h1 : chainVec w ((1 : ℕ) : ℤ) = sl2E 0 • w := by
      simp only [Nat.cast_one, chainVec_one]
    rw [h1, Nat.cast_zero, chainVec_zero]
    have hm : sl2F 0 • (sl2E 0 • w) ∈ Submodule.span ℂ {w} := by
      rw [← hws]
      have h2 := lemma2_9_xMinus_mem (lemma2_9_xPlus_mem hw_mem 0) 0
      have heq : μ + 2 - 2 = μ := add_sub_cancel_right μ 2
      rwa [heq] at h2
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨q, hq⟩
    exact ⟨q, hq.symm⟩
  | succ m ihm =>
    rcases ihm with ⟨qm, hqm⟩
    refine ⟨qm - (μ + 2 * ((m + 1 : ℕ) : ℂ)), ?_⟩
    rw [chainVec_ofNat_succ]
    have hc := congr_arg (fun z : YangianSl2 ↦ z • chainVec w ((m + 1 : ℕ) : ℤ))
      (sl2E_comm_sl2F 0 0)
    simp only [Nat.zero_add, sub_smul, mul_smul] at hc
    have hh0 : sl2H 0 • chainVec w ((m + 1 : ℕ) : ℤ) =
        (μ + 2 * ((m + 1 : ℕ) : ℂ)) • chainVec w ((m + 1 : ℕ) : ℤ) :=
      mem_sl2WeightSpace_iff.mp (chainVec_mem_weightSpace hw_mem ((m + 1 : ℕ) : ℤ))
    have heq : sl2F 0 • (sl2E 0 • chainVec w ((m + 1 : ℕ) : ℤ)) =
        sl2E 0 • (sl2F 0 • chainVec w ((m + 1 : ℕ) : ℤ)) -
          (μ + 2 * ((m + 1 : ℕ) : ℂ)) • chainVec w ((m + 1 : ℕ) : ℤ) := by
      rw [← hh0, ← hc]; abel
    rw [heq, hqm, y_smul_c_smul, ← chainVec_ofNat_succ, ← sub_smul]

/-- $W = \mathrm{span}\{w_n \mid n \in \mathbb{Z}\}$ is a nonzero
$\mathrm{Y}(\mathfrak{sl}_{2})$-submodule of $V$, hence $W = V$. -/
theorem chainSpan_eq_top (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) (h_not_lw : ¬ IsLowestWeightModule V)
    {μ : ℂ} {w : V} (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0) :
    Submodule.span ℂ (Set.range (chainVec w)) = ⊤ := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  obtain ⟨u, hu_mem, hu_w⟩ := lemma4_1_exists_u hsimp h_not_hw h_not_lw hws hw_ne
  obtain ⟨v, hv_mem, hv_w⟩ := dual_exists_v hsimp h_not_hw h_not_lw hws hw_ne
  set W : Submodule ℂ V := Submodule.span ℂ (Set.range (chainVec w))
  have hmem_W : ∀ n : ℤ, chainVec w n ∈ W := fun n ↦ Submodule.subset_span ⟨n, rfl⟩
  have hW_xp0 : ∀ y ∈ W, sl2E 0 • y ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨n, rfl⟩
      cases n with
      | ofNat n =>
        change sl2E 0 • chainVec w (n : ℤ) ∈ W
        rw [← chainVec_ofNat_succ]
        exact hmem_W _
      | negSucc m =>
        obtain ⟨p, hp⟩ := xPlus_zero_chainVec_neg hws m
        rw [hp]
        exact W.smul_mem p (hmem_W _)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact W.add_mem ha hb
    | smul c a _ ha => rw [y_smul_c_smul]; exact W.smul_mem c ha
  have hW_xm0 : ∀ y ∈ W, sl2F 0 • y ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨n, rfl⟩
      cases n with
      | ofNat n =>
        cases n with
        | zero =>
          change sl2F 0 • chainVec w (0 : ℤ) ∈ W
          rw [chainVec_zero, ← chainVec_neg_one]
          exact hmem_W (-1)
        | succ m =>
          obtain ⟨q, hq⟩ := xMinus_zero_chainVec_pos hws m
          change sl2F 0 • chainVec w ((m + 1 : ℕ) : ℤ) ∈ W
          rw [hq]
          exact W.smul_mem q (hmem_W _)
      | negSucc m =>
        rw [← chainVec_negSucc_succ]
        exact hmem_W _
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact W.add_mem ha hb
    | smul c a _ ha => rw [y_smul_c_smul]; exact W.smul_mem c ha
  have hW_h0 : ∀ y ∈ W, sl2H 0 • y ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨n, rfl⟩
      obtain ⟨d, hd⟩ := proposition4_7_common_eigenvector hws hu_mem hu_w hv_mem hv_w n 0
      rw [hd]
      exact W.smul_mem d (hmem_W n)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact W.add_mem ha hb
    | smul c a _ ha => rw [y_smul_c_smul]; exact W.smul_mem c ha
  have hW_h1 : ∀ y ∈ W, sl2H 1 • y ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨n, rfl⟩
      obtain ⟨d, hd⟩ := proposition4_7_common_eigenvector hws hu_mem hu_w hv_mem hv_w n 1
      rw [hd]
      exact W.smul_mem d (hmem_W n)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact W.add_mem ha hb
    | smul c a _ ha => rw [y_smul_c_smul]; exact W.smul_mem c ha
  let WY : Submodule YangianSl2 V :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := by
        intro a y hy
        have ha_mem :
            a ∈ Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) := by
          rw [lemma2_4_adjoin_lowGenerators]
          exact Algebra.mem_top
        revert y
        induction ha_mem using Algebra.adjoin_induction with
        | mem g hg =>
          intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact hW_xp0 y hy
          · exact hW_xm0 y hy
          · exact hW_h0 y hy
          · exact hW_h1 y hy
        | algebraMap c =>
          intro y hy
          rw [algebraMap_smul]
          exact W.smul_mem c hy
        | add a b _ _ iha ihb =>
          intro y hy
          rw [add_smul]
          exact W.add_mem (iha hy) (ihb hy)
        | mul a b _ _ iha ihb =>
          intro y hy
          rw [mul_smul]
          exact iha (ihb hy) }
  have hWY_top : WY = ⊤ := by
    refine (hsimp.eq_bot_or_eq_top WY).resolve_left ?_
    intro hbot
    apply hw_ne
    have hwWY : w ∈ WY := by
      change w ∈ W
      simpa [chainVec_zero] using hmem_W 0
    rw [hbot, Submodule.mem_bot] at hwWY
    exact hwWY
  rw [eq_top_iff]
  intro y _
  have hyWY : y ∈ WY := hWY_top ▸ Submodule.mem_top
  exact hyWY

/-- Exact description of every weight space of $V$ in terms of the chain basis $\{w_n\}$. -/
private lemma weightSpace_chain_eq (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) (h_not_lw : ¬ IsLowestWeightModule V)
    {μ : ℂ} {w : V} (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0) :
    (∀ n : ℤ, sl2WeightSpace V (μ + 2 * (n : ℂ)) = Submodule.span ℂ {chainVec w n}) ∧
    (∀ ν : ℂ, (∀ n : ℤ, ν ≠ μ + 2 * (n : ℂ)) → sl2WeightSpace V ν = ⊥) := by
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  have hspan_top := chainSpan_eq_top hsimp h_not_hw h_not_lw hws hw_ne
  have h_decomp : ∀ (ν : ℂ) {y : V}, y ∈ sl2WeightSpace V ν →
      y ∈ ⨆ (n : ℤ) (_ : μ + 2 * (n : ℂ) = ν), Submodule.span ℂ {chainVec w n} := by
    intro ν y hy_ws
    have hy_span : y ∈ Submodule.span ℂ (Set.range (chainVec w)) := hspan_top ▸ Submodule.mem_top
    have h_le_sup : Submodule.span ℂ (Set.range (chainVec w)) ≤
        (⨆ (n : ℤ) (_ : μ + 2 * (n : ℂ) = ν), Submodule.span ℂ {chainVec w n}) ⊔
          ⨆ (n : ℤ) (_ : μ + 2 * (n : ℂ) ≠ ν), Submodule.span ℂ {chainVec w n} := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      by_cases hn : μ + 2 * (n : ℂ) = ν
      · exact Submodule.mem_sup_left
          (Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn
            (Submodule.mem_span_singleton_self _)))
      · exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn
            (Submodule.mem_span_singleton_self _)))
    have hy_sup := h_le_sup hy_span
    rw [Submodule.mem_sup] at hy_sup
    rcases hy_sup with ⟨y_eq, hy_eq, y_ne, hy_ne, rfl⟩
    have hy_eq_ws : y_eq ∈ sl2WeightSpace V ν := by
      have h_le : (⨆ (n : ℤ) (_ : μ + 2 * (n : ℂ) = ν), Submodule.span ℂ {chainVec w n}) ≤
          sl2WeightSpace V ν := by
        refine iSup₂_le fun n hn ↦ ?_
        rw [Submodule.span_singleton_le_iff_mem, ← hn]
        exact chainVec_mem_weightSpace hw_mem n
      exact h_le hy_eq
    have hy_ne_ws : y_ne ∈ sl2WeightSpace V ν :=
      add_sub_cancel_left y_eq y_ne ▸ (sl2WeightSpace V ν).sub_mem hy_ws hy_eq_ws
    have hy_ne_rest : y_ne ∈ ⨆ (ν' : ℂ) (_ : ν' ≠ ν), sl2WeightSpace V ν' := by
      have h_le : (⨆ (n : ℤ) (_ : μ + 2 * (n : ℂ) ≠ ν), Submodule.span ℂ {chainVec w n}) ≤
          ⨆ (ν' : ℂ) (_ : ν' ≠ ν), sl2WeightSpace V ν' := by
        refine iSup₂_le fun n hn ↦ ?_
        rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hn
          (chainVec_mem_weightSpace hw_mem n))
      exact h_le hy_ne
    have hy_ne0 : y_ne = 0 :=
      Submodule.disjoint_def.mp (sl2WeightSpace_iSupIndep V ν) y_ne hy_ne_ws hy_ne_rest
    rwa [hy_ne0, add_zero]
  refine ⟨fun n ↦ ?_, fun ν hν ↦ ?_⟩
  · apply le_antisymm
    · intro y hy
      have hm := h_decomp (μ + 2 * (n : ℂ)) hy
      have h_le : (⨆ (m : ℤ) (_ : μ + 2 * (m : ℂ) = μ + 2 * (n : ℂ)),
          Submodule.span ℂ {chainVec w m}) ≤ Submodule.span ℂ {chainVec w n} := by
        refine iSup₂_le fun m hm_eq ↦ ?_
        have hmn : m = n := by
          have hmn' : (m : ℂ) - (n : ℂ) = 0 :=
            (mul_eq_zero.mp (show (2 : ℂ) * ((m : ℂ) - (n : ℂ)) = 0 by
              linear_combination hm_eq)).resolve_left two_ne_zero
          exact Int.cast_injective (sub_eq_zero.mp hmn')
        subst hmn
        exact le_rfl
      exact h_le hm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact chainVec_mem_weightSpace hw_mem n
  · rw [eq_bot_iff]
    intro y hy
    have hm := h_decomp ν hy
    have h_bot : (⨆ (n : ℤ) (_ : μ + 2 * (n : ℂ) = ν),
        Submodule.span ℂ {chainVec w n}) = ⊥ := by
      rw [eq_bot_iff]
      refine iSup₂_le fun n hn ↦ ?_
      exact absurd hn.symm (hν n)
    rwa [h_bot] at hm

/-- Under the hypotheses of Theorem 1.1 (non-highest-weight, non-lowest-weight), $V$ is an
irreducible $\mathfrak{sl}_{2}$-weight module (`main.tex`, lines 636–637). -/
theorem isSimpleSl2WeightModule_of_oneDim (hwt : IsSl2WeightModule V)
    (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) (h_not_lw : ¬ IsLowestWeightModule V)
    {μ : ℂ} {w : V} (hws : sl2WeightSpace V μ = Submodule.span ℂ {w}) (hw_ne : w ≠ 0) :
    IsSimpleSl2WeightModule V := by
  classical
  have hw_mem : w ∈ sl2WeightSpace V μ := hws ▸ Submodule.mem_span_singleton_self w
  obtain ⟨u, hu_mem, hu_w⟩ := lemma4_1_exists_u hsimp h_not_hw h_not_lw hws hw_ne
  obtain ⟨v, hv_mem, hv_w⟩ := dual_exists_v hsimp h_not_hw h_not_lw hws hw_ne
  obtain ⟨hws_chain, hws_other⟩ := weightSpace_chain_eq hsimp h_not_hw h_not_lw hws hw_ne
  have hdecomp_eig : ∀ (ν : ℂ) {y : V}, y ∈ sl2WeightSpace V ν → y ≠ 0 →
      ∀ k : ℕ, ∃ d : ℂ, sl2H k • y = d • y := by
    intro ν y hy_ws hy_ne k
    have hex_n : ∃ n : ℤ, ν = μ + 2 * (n : ℂ) := by
      by_contra! hno
      have hbot := hws_other ν hno
      rw [hbot, Submodule.mem_bot] at hy_ws
      exact hy_ne hy_ws
    rcases hex_n with ⟨n, rfl⟩
    have hy_span : y ∈ Submodule.span ℂ {chainVec w n} := by
      rw [← hws_chain n]
      exact hy_ws
    rcases Submodule.mem_span_singleton.mp hy_span with ⟨c, hc⟩
    obtain ⟨d, hd⟩ := proposition4_7_common_eigenvector hws hu_mem hu_w hv_mem hv_w n k
    refine ⟨d, ?_⟩
    rw [← hc, y_smul_c_smul, hd, smul_comm c d _, hc]
  have hwi := (isSl2WeightModule_iff V).mp hwt
  let _ : DirectSum.Decomposition (sl2WeightSpace V) := hwi.chooseDecomposition
  refine
    { isWeight := hwt
      nontrivial := ⟨⟨w, 0, hw_ne⟩⟩
      sl2_simple := ?_
      no_highest_weight := ?_
      no_lowest_weight := ?_ }
  · intro U hU_ne hU_xp hU_xm hU_h0
    have hU_h1 : ∀ y ∈ U, sl2H 1 • y ∈ U := by
      intro y hyU
      let decomp := DirectSum.decompose (sl2WeightSpace V) y
      rw [← DirectSum.sum_support_decompose (sl2WeightSpace V) y, Finset.smul_sum]
      refine sum_mem fun ν _ ↦ ?_
      have hcomp_in_U : (decomp ν : V) ∈ U := by
        simpa only [decomp] using submodule_mem_weight_component_of_h0 hwt U hU_h0 hyU ν
      by_cases hex : ∃ n : ℤ, ν = μ + 2 * (n : ℂ)
      · rcases hex with ⟨n, rfl⟩
        have hcomp_span :
            (decomp (μ + 2 * (n : ℂ)) : V) ∈ Submodule.span ℂ {chainVec w n} := by
          rw [← hws_chain n]
          exact (decomp (μ + 2 * (n : ℂ))).2
        rw [Submodule.mem_span_singleton] at hcomp_span
        rcases hcomp_span with ⟨c, hc⟩
        obtain ⟨d, hd⟩ := proposition4_7_common_eigenvector hws hu_mem hu_w hv_mem hv_w n 1
        rw [← hc, y_smul_c_smul, hd, smul_comm c d _, hc]
        exact U.smul_mem d hcomp_in_U
      · push Not at hex
        have hbot := hws_other ν hex
        have hcomp0 : (decomp ν : V) = 0 := by
          have hm : (decomp ν : V) ∈ (⊥ : Submodule ℂ V) := hbot ▸ (decomp ν).2
          exact (Submodule.mem_bot ℂ).mp hm
        rw [hcomp0, smul_zero]
        exact U.zero_mem
    let UY : Submodule YangianSl2 V :=
      { carrier := U
        zero_mem' := U.zero_mem
        add_mem' := U.add_mem
        smul_mem' := by
          intro a y hy
          have ha_mem :
              a ∈ Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) := by
            rw [lemma2_4_adjoin_lowGenerators]
            exact Algebra.mem_top
          revert y
          induction ha_mem using Algebra.adjoin_induction with
          | mem g hg =>
            intro y hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact hU_xp y hy
            · exact hU_xm y hy
            · exact hU_h0 y hy
            · exact hU_h1 y hy
          | algebraMap c =>
            intro y hy
            rw [algebraMap_smul]
            exact U.smul_mem c hy
          | add a b _ _ iha ihb =>
            intro y hy
            rw [add_smul]
            exact U.add_mem (iha hy) (ihb hy)
          | mul a b _ _ iha ihb =>
            intro y hy
            rw [mul_smul]
            exact iha (ihb hy) }
    have hUY_top : UY = ⊤ := (hsimp.eq_bot_or_eq_top UY).resolve_left fun hbot ↦
      hU_ne (Submodule.ext fun z ↦ by
        change z ∈ UY ↔ z ∈ (⊥ : Submodule ℂ V)
        rw [hbot]; rfl)
    rw [eq_top_iff]
    intro z _
    change z ∈ UY
    rw [hUY_top]
    exact Submodule.mem_top
  · intro x hx0 hxp0
    let decomp := DirectSum.decompose (sl2WeightSpace V) x
    have hsupp_ne : decomp.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hx0
      rw [← DirectSum.sum_support_decompose (sl2WeightSpace V) x, hemp, Finset.sum_empty]
    obtain ⟨ν, hν⟩ := hsupp_ne
    have hcomp_ne : (decomp ν : V) ≠ 0 := by
      intro h0
      exact DFinsupp.mem_support_iff.mp hν (Subtype.ext h0)
    let f : ℂ → DirectSum ℂ (fun ν ↦ ↥(sl2WeightSpace V ν)) := fun ν' ↦
      DirectSum.of (fun ν ↦ ↥(sl2WeightSpace V ν)) (ν' + 2)
        ⟨sl2E 0 • (decomp ν' : V), lemma2_9_xPlus_mem (decomp ν').2 0⟩
    have hf_coe : ∀ ν',
        (DirectSum.coeAddMonoidHom (sl2WeightSpace V)) (f ν') = sl2E 0 • (decomp ν' : V) :=
      fun ν' ↦ DirectSum.coeAddMonoidHom_of (sl2WeightSpace V) (ν' + 2) _
    have hxp_sum : ∑ ν' ∈ decomp.support, f ν' = 0 := by
      apply hwi.injective
      rw [map_sum, map_zero]
      simp only [hf_coe, ← Finset.smul_sum]
      dsimp only [decomp]
      rw [DirectSum.sum_support_decompose (sl2WeightSpace V) x, hxp0]
    have hc_ν := congr_arg (DFinsupp.evalAddMonoidHom (ν + 2)) hxp_sum
    rw [map_sum, map_zero, Finset.sum_eq_single ν] at hc_ν
    · change (f ν) (ν + 2) = 0 at hc_ν
      dsimp [f] at hc_ν
      rw [DirectSum.of_eq_same] at hc_ν
      exact exists_xPlus_annihilated_impossible hsimp h_not_hw (decomp ν).2 hcomp_ne
        (hdecomp_eig ν (decomp ν).2 hcomp_ne) (congr_arg Subtype.val hc_ν)
    · intro ν' _ hne
      change (f ν') (ν + 2) = 0
      exact DirectSum.of_eq_of_ne _ _ _ (fun heq ↦ hne (by linear_combination -heq))
    · intro hnm
      exact absurd hν hnm
  · intro x hx0 hxm0
    let decomp := DirectSum.decompose (sl2WeightSpace V) x
    have hsupp_ne : decomp.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hx0
      rw [← DirectSum.sum_support_decompose (sl2WeightSpace V) x, hemp, Finset.sum_empty]
    obtain ⟨ν, hν⟩ := hsupp_ne
    have hcomp_ne : (decomp ν : V) ≠ 0 := by
      intro h0
      exact DFinsupp.mem_support_iff.mp hν (Subtype.ext h0)
    let g : ℂ → DirectSum ℂ (fun ν ↦ ↥(sl2WeightSpace V ν)) := fun ν' ↦
      DirectSum.of (fun ν ↦ ↥(sl2WeightSpace V ν)) (ν' - 2)
        ⟨sl2F 0 • (decomp ν' : V), lemma2_9_xMinus_mem (decomp ν').2 0⟩
    have hg_coe : ∀ ν',
        (DirectSum.coeAddMonoidHom (sl2WeightSpace V)) (g ν') = sl2F 0 • (decomp ν' : V) :=
      fun ν' ↦ DirectSum.coeAddMonoidHom_of (sl2WeightSpace V) (ν' - 2) _
    have hxm_sum : ∑ ν' ∈ decomp.support, g ν' = 0 := by
      apply hwi.injective
      rw [map_sum, map_zero]
      simp only [hg_coe, ← Finset.smul_sum]
      dsimp only [decomp]
      rw [DirectSum.sum_support_decompose (sl2WeightSpace V) x, hxm0]
    have hc_ν := congr_arg (DFinsupp.evalAddMonoidHom (ν - 2)) hxm_sum
    rw [map_sum, map_zero, Finset.sum_eq_single ν] at hc_ν
    · change (g ν) (ν - 2) = 0 at hc_ν
      dsimp [g] at hc_ν
      rw [DirectSum.of_eq_same] at hc_ν
      exact exists_xMinus_annihilated_impossible hsimp h_not_lw (decomp ν).2 hcomp_ne
        (hdecomp_eig ν (decomp ν).2 hcomp_ne) (congr_arg Subtype.val hc_ν)
    · intro ν' _ hne
      change (g ν') (ν - 2) = 0
      exact DirectSum.of_eq_of_ne _ _ _ (fun heq ↦ hne (by linear_combination -heq))
    · intro hnm
      exact absurd hν hnm

/-- **Theorem 1.1** (`main.tex:115–123`, Zhou–Tan–Xia):
Let $V$ be a simple weight module for $\mathrm{Y}(\mathfrak{sl}_{2})$ over $\mathbb{C}$
admitting a one-dimensional weight space. Then $V$ is one of:
1. a finite-dimensional simple module;
2. an infinite-dimensional simple highest-weight module;
3. an infinite-dimensional simple lowest-weight module;
4. isomorphic to a simple dense module $V(\mu, \tau, b_\mu)$ with $\mu \neq 0$ and
   $\tau \neq (\mu + 2k + 1)^2$ for all $k \in \mathbb{Z}$. -/
theorem theorem1_1_classification
    (hwt : IsSl2WeightModule V) (hsimp : IsSimpleModule YangianSl2 V)
    (hone : ∃ μ₀ : ℂ, Module.finrank ℂ (sl2WeightSpace V μ₀) = 1) :
    Module.Finite ℂ V ∨
    (¬ Module.Finite ℂ V ∧ IsHighestWeightModule V) ∨
    (¬ Module.Finite ℂ V ∧ IsLowestWeightModule V) ∨
    ∃ (μ τ bμ : ℂ) (hμ : μ ≠ 0),
      (∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) ∧
      IsSimpleModule YangianSl2 (DenseModule μ τ bμ hμ) ∧
      Nonempty (V ≃ₗ[YangianSl2] DenseModule μ τ bμ hμ) := by
  by_cases hfin : Module.Finite ℂ V
  · exact Or.inl hfin
  by_cases hhw : IsHighestWeightModule V
  · exact Or.inr (Or.inl ⟨hfin, hhw⟩)
  by_cases hlw : IsLowestWeightModule V
  · exact Or.inr (Or.inr (Or.inl ⟨hfin, hlw⟩))
  right; right; right
  rcases hone with ⟨μ₀, hfinrank⟩
  obtain ⟨w_sub, hw_sub_ne, hws_sub⟩ := finrank_eq_one_iff'.mp hfinrank
  let w : V := w_sub.1
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_sub_ne (Subtype.ext h0)
  have hw_mem : w ∈ sl2WeightSpace V μ₀ := w_sub.2
  have hws : sl2WeightSpace V μ₀ = Submodule.span ℂ {w} := by
    apply le_antisymm
    · intro x hx
      rcases hws_sub ⟨x, hx⟩ with ⟨c, hc⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congr_arg Subtype.val hc⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)
  obtain ⟨u, hu_mem, hu_w⟩ := lemma4_1_exists_u hsimp hhw hlw hws hw_ne
  obtain ⟨v, hv_mem, hv_w⟩ := dual_exists_v hsimp hhw hlw hws hw_ne
  obtain ⟨hws_chain, hws_other⟩ := weightSpace_chain_eq hsimp hhw hlw hws hw_ne
  have hsl2 := isSimpleSl2WeightModule_of_oneDim hwt hsimp hhw hlw hws hw_ne
  obtain ⟨_, μd, τd, B, hB⟩ := lemma2_10_sl2_dense_basis hsl2
  have ⟨hB_xm, hB_xp, hB_h0, hB_a⟩ := (isSl2DenseBasis_iff μd τd B).mp hB
  have hb_ex : ∀ k : ℤ, ∃ bk : ℂ, sl2H 1 • B k = bk • B k := by
    intro k
    have hdk_ws : B k ∈ sl2WeightSpace V (μd + 2 * (k : ℂ)) :=
      mem_sl2WeightSpace_iff.mpr (hB_h0 k)
    have hdk_ne : B k ≠ 0 := B.ne_zero k
    have hex_n : ∃ n : ℤ, μd + 2 * (k : ℂ) = μ₀ + 2 * (n : ℂ) := by
      by_contra! hno
      have hbot := hws_other (μd + 2 * (k : ℂ)) hno
      rw [hbot, Submodule.mem_bot] at hdk_ws
      exact hdk_ne hdk_ws
    rcases hex_n with ⟨n, hn⟩
    have hdk_span : B k ∈ Submodule.span ℂ {chainVec w n} := by
      rw [← hws_chain n, ← hn]
      exact hdk_ws
    rw [Submodule.mem_span_singleton] at hdk_span
    rcases hdk_span with ⟨c, hc⟩
    obtain ⟨bk, hbk⟩ := proposition4_7_common_eigenvector hws hu_mem hu_w hv_mem hv_w n 1
    refine ⟨bk, ?_⟩
    rw [← hc, y_smul_c_smul, hbk, smul_comm c bk _, hc]
  choose b hb using hb_ex
  by_cases hd_μ : μd ≠ 0
  · exact ⟨μd, τd, b 0, hd_μ, hB_a, DenseModule.isSimpleModule hB_a,
      ⟨DenseModule.isoOfDenseBasis hd_μ hB b hb⟩⟩
  · push Not at hd_μ
    let B' : Module.Basis ℤ ℂ V := B.reindex (Equiv.addRight (1 : ℤ)).symm
    have hB' : IsSl2DenseBasis 2 τd B' := by
      refine (isSl2DenseBasis_iff 2 τd B').mpr ⟨?_, ?_, ?_, ?_⟩
      · intro k
        simp only [B', Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.coe_addRight]
        rw [hB_xm]
        congr 1; ring
      · intro k
        simp only [B', Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.coe_addRight]
        rw [hB_xp]
        have heq : 2 + 2 * (k : ℂ) = μd + 2 * ((k + 1 : ℤ) : ℂ) := by
          rw [hd_μ]; push_cast; ring
        rw [heq]
      · intro k
        simp only [B', Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.coe_addRight]
        rw [hB_h0]
        have heq : 2 + 2 * (k : ℂ) = μd + 2 * ((k + 1 : ℤ) : ℂ) := by
          rw [hd_μ]; push_cast; ring
        rw [heq]
      · intro k
        have heq : 2 + 2 * (k : ℂ) = μd + 2 * ((k + 1 : ℤ) : ℂ) := by
          rw [hd_μ]; push_cast; ring
        rw [heq]
        exact hB_a (k + 1)
    have hb' : ∀ k : ℤ, sl2H 1 • B' k = b (k + 1) • B' k := fun k ↦ by
      simp only [B', Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.coe_addRight]
      exact hb (k + 1)
    have ha' : ∀ k : ℤ, aCoeff τd (2 + 2 * (k : ℂ)) ≠ 0 :=
      ((isSl2DenseBasis_iff 2 τd B').mp hB').2.2.2
    exact ⟨2, τd, b 1, two_ne_zero, ha', DenseModule.isSimpleModule ha',
      ⟨DenseModule.isoOfDenseBasis two_ne_zero hB' (fun k ↦ b (k + 1)) hb'⟩⟩

/-- Joint non-vacuity witness for **Theorem 1.1**: exhibits both a non-highest-weight,
non-lowest-weight infinite-dimensional simple weight module (`DenseModule (1 / 2) 0 0`) and a
finite-dimensional simple weight module (`Sl2EvalModule 1 0`) satisfying the hypotheses of
`theorem1_1_classification`. -/
theorem theorem1_1_nonvacuity :
    (∃ (μ τ bμ : ℂ) (hμ : μ ≠ 0),
      IsSl2WeightModule (DenseModule μ τ bμ hμ) ∧
      IsSimpleModule YangianSl2 (DenseModule μ τ bμ hμ) ∧
      (∃ μ₀ : ℂ, Module.finrank ℂ (sl2WeightSpace (DenseModule μ τ bμ hμ) μ₀) = 1) ∧
      ¬ Module.Finite ℂ (DenseModule μ τ bμ hμ)) ∧
    (IsSl2WeightModule (Sl2EvalModule 1 (0 : ℂ)) ∧
      IsSimpleModule YangianSl2 (Sl2EvalModule 1 (0 : ℂ)) ∧
      (∃ μ₀ : ℂ, Module.finrank ℂ (sl2WeightSpace (Sl2EvalModule 1 (0 : ℂ)) μ₀) = 1) ∧
      Module.Finite ℂ (Sl2EvalModule 1 (0 : ℂ))) := by
  obtain ⟨μ, τ, bμ, hμ, _, hwt, hsimp, hinf, hdim⟩ := DenseModule.nonvacuity
  have eval1_eq : ∀ u : Sl2EvalModule 1 (0 : ℂ),
      u = (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr u 0 •
            Sl2EvalModule.basis 1 (0 : ℂ) 0 +
          (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr u 1 •
            Sl2EvalModule.basis 1 (0 : ℂ) 1 := by
    intro u
    have h := (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).sum_repr u
    rw [Fin.sum_univ_two, Sl2EvalModule.stdBasis_apply, Sl2EvalModule.stdBasis_apply] at h
    exact h.symm
  refine ⟨⟨μ, τ, bμ, hμ, hwt, hsimp, ⟨μ, ?_⟩, hinf⟩, ⟨?_, ?_, ⟨1, ?_⟩, inferInstance⟩⟩
  · have h0 : μ + 2 * ((0 : ℤ) : ℂ) = μ := by simp
    have hdim0 := hdim 0
    rwa [h0] at hdim0
  · have hmem0 : Sl2EvalModule.basis 1 (0 : ℂ) 0 ∈
        sl2WeightSpace (Sl2EvalModule 1 (0 : ℂ)) (-1) := by
      rw [mem_sl2WeightSpace_iff, Sl2EvalModule.sl2H_one_basis_zero, pow_zero, neg_one_smul]
    have hmem1 : Sl2EvalModule.basis 1 (0 : ℂ) 1 ∈
        sl2WeightSpace (Sl2EvalModule 1 (0 : ℂ)) 1 := by
      rw [mem_sl2WeightSpace_iff, Sl2EvalModule.sl2H_one_basis_one, pow_zero, one_smul]
    have hsup : (⨆ ν : ℂ, sl2WeightSpace (Sl2EvalModule 1 (0 : ℂ)) ν) = ⊤ := by
      rw [eq_top_iff]
      intro u _
      rw [eval1_eq u]
      exact Submodule.add_mem _
        (Submodule.mem_iSup_of_mem (-1) ((sl2WeightSpace _ _).smul_mem _ hmem0))
        (Submodule.mem_iSup_of_mem 1 ((sl2WeightSpace _ _).smul_mem _ hmem1))
    exact (isSl2WeightModule_iff (Sl2EvalModule 1 (0 : ℂ))).mpr
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (sl2WeightSpace_iSupIndep _) hsup)
  · refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ Sl2EvalModule.basis_ne_zero (m := 1) (a := (0 : ℂ))
      0 ((Submodule.mem_bot YangianSl2).mp (h ▸ Submodule.mem_top))⟩, eq_bot_or_eq_top := ?_ }
    intro W
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hx_eq := eval1_eq x
      set c₀ := (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr x 0
      set c₁ := (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr x 1
      have hw01 : Sl2EvalModule.basis 1 (0 : ℂ) 0 ∈ W ∧ Sl2EvalModule.basis 1 (0 : ℂ) 1 ∈ W := by
        by_cases hc0 : c₀ = 0
        · have hc1 : c₁ ≠ 0 := fun h1 ↦ hx0 (by rw [hx_eq, hc0, h1, zero_smul, zero_smul, add_zero])
          have h1 : c₁ • Sl2EvalModule.basis 1 (0 : ℂ) 1 ∈ W := by
            simpa [hx_eq, hc0] using hxW
          have hw1 : Sl2EvalModule.basis 1 (0 : ℂ) 1 ∈ W := by
            have hi := W.smul_mem (algebraMap ℂ YangianSl2 c₁⁻¹) h1
            rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc1, one_smul] at hi
          have hw0 : Sl2EvalModule.basis 1 (0 : ℂ) 0 ∈ W := by
            have hf := W.smul_mem (sl2F 0) hw1
            rwa [Sl2EvalModule.sl2F_one_basis_one, pow_zero, one_smul] at hf
          exact ⟨hw0, hw1⟩
        · have h0 : c₀ • Sl2EvalModule.basis 1 (0 : ℂ) 0 ∈ W := by
            have he := W.smul_mem (sl2E 0) hxW
            rw [hx_eq, smul_add, y_smul_c_smul, y_smul_c_smul,
              Sl2EvalModule.sl2E_one_basis_zero, Sl2EvalModule.sl2E_one_basis_one,
              pow_zero, one_smul, smul_zero, add_zero] at he
            have hw1 : Sl2EvalModule.basis 1 (0 : ℂ) 1 ∈ W := by
              have hi := W.smul_mem (algebraMap ℂ YangianSl2 c₀⁻¹) he
              rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hi
            have hsub := W.sub_mem hxW (W.smul_mem (algebraMap ℂ YangianSl2 c₁) hw1)
            rw [algebraMap_smul] at hsub
            convert hsub using 1
            rw [hx_eq]; abel
          have hw0 : Sl2EvalModule.basis 1 (0 : ℂ) 0 ∈ W := by
            have hi := W.smul_mem (algebraMap ℂ YangianSl2 c₀⁻¹) h0
            rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hi
          have hw1 : Sl2EvalModule.basis 1 (0 : ℂ) 1 ∈ W := by
            have he := W.smul_mem (sl2E 0) hw0
            rwa [Sl2EvalModule.sl2E_one_basis_zero, pow_zero, one_smul] at he
          exact ⟨hw0, hw1⟩
      rw [eq_top_iff]
      intro u _
      rw [eval1_eq u]
      exact W.add_mem
        (by rw [← algebraMap_smul YangianSl2]; exact W.smul_mem _ hw01.1)
        (by rw [← algebraMap_smul YangianSl2]; exact W.smul_mem _ hw01.2)
  · have hspan : sl2WeightSpace (Sl2EvalModule 1 (0 : ℂ)) 1 =
        Submodule.span ℂ {Sl2EvalModule.basis 1 (0 : ℂ) 1} := by
      apply le_antisymm
      · intro u hu
        have heig := mem_sl2WeightSpace_iff.mp hu
        have hu_eq := eval1_eq u
        have hact : sl2H 0 • u =
            -((Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr u 0 •
              Sl2EvalModule.basis 1 (0 : ℂ) 0) +
            (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr u 1 •
              Sl2EvalModule.basis 1 (0 : ℂ) 1 := by
          conv_lhs => rw [hu_eq]
          rw [smul_add, y_smul_c_smul, y_smul_c_smul,
            Sl2EvalModule.sl2H_one_basis_zero, Sl2EvalModule.sl2H_one_basis_one,
            pow_zero, neg_one_smul, one_smul, smul_neg]
        rw [heig, hu_eq] at hact
        have hc0 : (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr u 0 = 0 := by
          have h0 := congr_arg
            ((Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr · 0) hact
          have h10 : (Finsupp.single (1 : Fin 2) (1 : ℂ)) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h01 : (Finsupp.single (0 : Fin 2) (1 : ℂ)) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          simp only [map_add, map_neg, map_smul, ← Sl2EvalModule.stdBasis_apply,
            Module.Basis.repr_self, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
            Finsupp.single_eq_same, h10, h01, mul_zero, add_zero, zero_add, smul_eq_mul,
            mul_one] at h0
          have hmul : (2 : ℂ) *
              (Sl2EvalModule.stdBasis (m := 1) (a := (0 : ℂ))).repr u 0 = 0 := by
            linear_combination h0
          exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
        rw [hu_eq, hc0, zero_smul, zero_add]
        exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem, mem_sl2WeightSpace_iff,
          Sl2EvalModule.sl2H_one_basis_one, pow_zero, one_smul]
    rw [hspan]
    exact finrank_span_singleton (Sl2EvalModule.basis_ne_zero 1)

/-- **Theorem 1.1 / Remark 3.2 counterexample to literal real-interval restriction**
(`main.tex:115–123, 366`): over $\mathbb{C}$, the simple dense module $V(1 + i, 0, 0)$ is a
simple weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module admitting a 1-dimensional weight space that is
neither finite-dimensional, highest weight, nor lowest weight, yet is not isomorphic to any dense
module $V(\mu_0, \tau', b')$ with real parameter $\mu_0 \in \mathbb{R} \setminus \{0\}$ (in
particular $\mu_0 \in (0, 2]$). -/
theorem theorem1_1_real_interval_counterexample :
    ∃ (μ τ bμ : ℂ) (hμ : μ ≠ 0),
      IsSl2WeightModule (DenseModule μ τ bμ hμ) ∧
      IsSimpleModule YangianSl2 (DenseModule μ τ bμ hμ) ∧
      (∃ μ₀ : ℂ, Module.finrank ℂ (sl2WeightSpace (DenseModule μ τ bμ hμ) μ₀) = 1) ∧
      ¬ Module.Finite ℂ (DenseModule μ τ bμ hμ) ∧
      ¬ IsHighestWeightModule (DenseModule μ τ bμ hμ) ∧
      ¬ IsLowestWeightModule (DenseModule μ τ bμ hμ) ∧
      ∀ (μ₀ : ℝ) (hμ₀ : (μ₀ : ℂ) ≠ 0) (τ' b' : ℂ),
        ¬ Nonempty (DenseModule μ τ bμ hμ ≃ₗ[YangianSl2] DenseModule (μ₀ : ℂ) τ' b' hμ₀) := by
  let μ : ℂ := 1 + Complex.I
  have hμ : μ ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp [μ] at him
  have ha : ∀ k : ℤ, aCoeff 0 (μ + 2 * (k : ℂ)) ≠ 0 := by
    intro k hk
    rw [aCoeff_def] at hk
    have hsq : (μ + 2 * (k : ℂ) + 1) ^ 2 = 0 := by linear_combination -4 * hk
    have hlin : μ + 2 * (k : ℂ) + 1 = 0 := sq_eq_zero_iff.mp hsq
    have him := congr_arg Complex.im hlin
    simp [μ] at him
  have hwt := (DenseModule.isWeightModule_and_oneDim (μ := μ) (τ := 0) (bμ := 0) (hμ := hμ)).1
  have hdim := (DenseModule.isWeightModule_and_oneDim (μ := μ) (τ := 0) (bμ := 0) (hμ := hμ)).2
  have hsimp : IsSimpleModule YangianSl2 (DenseModule μ 0 0 hμ) := DenseModule.isSimpleModule ha
  have hinf : ¬ Module.Finite ℂ (DenseModule μ 0 0 hμ) := DenseModule.infinite_dimensional
  have hnot_hw : ¬ IsHighestWeightModule (DenseModule μ 0 0 hμ) := by
    intro hhw
    obtain ⟨v, _, hv_ne, _, hxp, _⟩ := (isHighestWeightModule_iff_sl2 _).mp hhw
    have hv0 : sl2E 0 • v = 0 := hxp 0
    let B := DenseModule.basis μ 0 0 hμ
    have hr_ne : B.repr v ≠ 0 := fun h0 ↦ hv_ne (B.repr.injective (by simpa using h0))
    have hsupp : (B.repr v).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr_ne
    let kmax := (B.repr v).support.max' hsupp
    have hkmax_mem : kmax ∈ (B.repr v).support := Finset.max'_mem _ _
    have hc_ne : B.repr v kmax ≠ 0 := Finsupp.mem_support_iff.mp hkmax_mem
    have hv_sum : (∑ k ∈ (B.repr v).support, B.repr v k • B k) = v := by
      have h := B.linearCombination_repr v
      rwa [Finsupp.linearCombination_apply] at h
    have hcoord := congr_arg (B.coord (kmax + 1)) hv0
    conv_lhs at hcoord => rw [← hv_sum, Finset.smul_sum]
    rw [map_zero, map_sum] at hcoord
    rw [Finset.sum_eq_single kmax] at hcoord
    · simp only [Module.Basis.coord_apply] at hcoord
      rw [y_smul_c_smul, DenseModule.xPlus_zero_basis, smul_smul, LinearEquiv.map_smul,
        B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
      exact mul_ne_zero hc_ne (ha kmax) hcoord
    · intro k _ hkk
      simp only [Module.Basis.coord_apply]
      rw [y_smul_c_smul, DenseModule.xPlus_zero_basis, smul_smul, LinearEquiv.map_smul,
        B.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (fun h ↦ hkk (by omega)), smul_zero]
    · intro hnot; exact absurd hkmax_mem hnot
  have hnot_lw : ¬ IsLowestWeightModule (DenseModule μ 0 0 hμ) := by
    intro hlw
    obtain ⟨ν, hlw'⟩ := (isLowestWeightModule_iff _).mp hlw
    obtain ⟨v, hv_ne, _, hxm, _⟩ := (isSl2LowestWeightModule_iff _ ν).mp hlw'
    have hv0 : sl2F 0 • v = 0 := hxm 0
    let B := DenseModule.basis μ 0 0 hμ
    have hr_ne : B.repr v ≠ 0 := fun h0 ↦ hv_ne (B.repr.injective (by simpa using h0))
    have hsupp : (B.repr v).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr_ne
    let kmin := (B.repr v).support.min' hsupp
    have hkmin_mem : kmin ∈ (B.repr v).support := Finset.min'_mem _ _
    have hc_ne : B.repr v kmin ≠ 0 := Finsupp.mem_support_iff.mp hkmin_mem
    have hv_sum : (∑ k ∈ (B.repr v).support, B.repr v k • B k) = v := by
      have h := B.linearCombination_repr v
      rwa [Finsupp.linearCombination_apply] at h
    have hcoord := congr_arg (B.coord (kmin - 1)) hv0
    conv_lhs at hcoord => rw [← hv_sum, Finset.smul_sum]
    rw [map_zero, map_sum] at hcoord
    rw [Finset.sum_eq_single kmin] at hcoord
    · simp only [Module.Basis.coord_apply] at hcoord
      rw [y_smul_c_smul, DenseModule.xMinus_zero_basis, LinearEquiv.map_smul,
        B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
      exact hc_ne hcoord
    · intro k _ hkk
      simp only [Module.Basis.coord_apply]
      rw [y_smul_c_smul, DenseModule.xMinus_zero_basis, LinearEquiv.map_smul,
        B.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (fun h ↦ hkk (by omega)), smul_zero]
    · intro hnot; exact absurd hkmin_mem hnot
  refine ⟨μ, 0, 0, hμ, hwt, hsimp, ⟨μ, ?_⟩, hinf, hnot_hw, hnot_lw, ?_⟩
  · have h0 : μ + 2 * ((0 : ℤ) : ℂ) = μ := by simp
    have hdim0 := hdim 0
    rwa [h0] at hdim0
  · intro μ₀ hμ₀ τ' b' ⟨e⟩
    let B' := DenseModule.basis (μ₀ : ℂ) τ' b' hμ₀
    let x : DenseModule μ 0 0 hμ := DenseModule.basis μ 0 0 hμ 0
    let y : DenseModule (μ₀ : ℂ) τ' b' hμ₀ := e x
    have hy_ne : y ≠ 0 := by
      intro hy0
      exact (DenseModule.basis μ 0 0 hμ).ne_zero 0 (e.injective (by simpa [y] using hy0))
    have hy_h0 : sl2H 0 • y = μ • y := by
      dsimp only [y]
      have hx_h0 : sl2H 0 • x = μ • x := by
        simpa [x] using DenseModule.h_zero_basis (μ := μ) (τ := 0) (bμ := 0) (hμ := hμ) 0
      rw [← e.map_smul, hx_h0, ← algebraMap_smul YangianSl2 μ x, e.map_smul,
        algebraMap_smul YangianSl2 μ (e x)]
    have hr_ne : B'.repr y ≠ 0 := fun h0 ↦ hy_ne (B'.repr.injective (by simpa using h0))
    have hsupp : (B'.repr y).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr_ne
    obtain ⟨k, hk_mem⟩ := hsupp
    have hc_ne : B'.repr y k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
    have hy_sum : (∑ j ∈ (B'.repr y).support, B'.repr y j • B' j) = y := by
      have h := B'.linearCombination_repr y
      rwa [Finsupp.linearCombination_apply] at h
    have hcoord := congr_arg (B'.coord k) hy_h0
    conv_lhs at hcoord => rw [← hy_sum, Finset.smul_sum]
    rw [map_sum, map_smul] at hcoord
    rw [Finset.sum_eq_single k] at hcoord
    · simp only [Module.Basis.coord_apply] at hcoord
      rw [y_smul_c_smul, DenseModule.h_zero_basis, smul_smul, LinearEquiv.map_smul,
        B'.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        smul_eq_mul] at hcoord
      have hmul : ((μ₀ : ℂ) + 2 * (k : ℂ) - μ) * B'.repr y k = 0 := by
        linear_combination hcoord
      have heq : (μ₀ : ℂ) + 2 * (k : ℂ) = μ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hc_ne)
      have him := congr_arg Complex.im heq
      simp [μ] at him
    · intro j _ hjk
      simp only [Module.Basis.coord_apply]
      rw [y_smul_c_smul, DenseModule.h_zero_basis, smul_smul, LinearEquiv.map_smul,
        B'.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hjk.symm, smul_zero]
    · intro hnot; exact absurd hk_mem hnot

end MainClassification

end Papers.arxiv_2207_04432
