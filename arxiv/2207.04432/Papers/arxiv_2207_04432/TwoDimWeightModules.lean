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
public import Papers.arxiv_2207_04432.WeightSubmodule

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tensor Product Weight Modules $V(\mu, \tau, b_\mu) \otimes W_1(r)$ (Section 5)

This module constructs and analyzes the uniformly two-dimensional weight modules
$U = V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$ from Section 5
(`Modules with two-dimensional weight spaces`) of Zhou, Tan, and Xia (`arXiv:2207.04432`),
instantiated on `Yangian.Sl2Tensor`:

- Standard weight-space basis vectors `eMinus` ($e_k^- = v_{\mu+2k+2} \otimes w_0$) and
  `ePlus` ($e_k^+ = v_{\mu+2k} \otimes w_1$) in `U_{\mu+2k+1}`, and global basis `twoDimBasis`.
- Uniform 2-dimensionality of every weight space $U_{\mu+2k+1}$
  (`twoDim_isWeightModule_and_finrank_two`).
- Explicit $X_0^{\pm}$ and $H_1$ action formulas (`twoDim_sl2_actions`, `twoDim_h1_actions`).
- **Lemma 5.1** (`main.tex:653–655`, `lemma5_1_submodule_eq_top`): Any submodule $V \le U$
  containing a single weight space $U_{\mu+2k_0+1}$ equals $U$.
- Joint non-vacuity witness (`twoDim_nonvacuity`).
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section Section5Setup

variable (μ τ bμ : ℂ) (hμ : μ ≠ 0) (r : ℂ)

/-- First basis vector $e_k^- = v_{\mu+2k+2} \otimes w_0$ of $U_{\mu+2k+1}$
(where $w_{-1}$ in Section 5 corresponds to `Sl2EvalModule.basis 1 r 0`). -/
noncomputable def eMinus (k : ℤ) : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r) :=
  Sl2Tensor.tmul (DenseModule.basis μ τ bμ hμ (k + 1)) (Sl2EvalModule.basis 1 r 0)

/-- Second basis vector $e_k^+ = v_{\mu+2k} \otimes w_1$ of $U_{\mu+2k+1}$
(where $w_1$ in Section 5 corresponds to `Sl2EvalModule.basis 1 r 1`). -/
noncomputable def ePlus (k : ℤ) : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r) :=
  Sl2Tensor.tmul (DenseModule.basis μ τ bμ hμ k) (Sl2EvalModule.basis 1 r 1)

/-- Standard $\mathbb{C}$-basis of $U = V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$
indexed by `ℤ × Fin 2`. -/
noncomputable def twoDimBasis :
    Module.Basis (ℤ × Fin 2) ℂ (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) :=
  Sl2Tensor.basis (DenseModule.basis μ τ bμ hμ) Sl2EvalModule.stdBasis

@[simp]
theorem twoDimBasis_apply (m : ℤ) (s : Fin 2) :
    twoDimBasis μ τ bμ hμ r (m, s) =
      Sl2Tensor.tmul (DenseModule.basis μ τ bμ hμ m) (Sl2EvalModule.basis 1 r s) := by
  simp [twoDimBasis]

end Section5Setup

section Section5Lemmas

variable {μ τ bμ : ℂ} {hμ : μ ≠ 0} {r : ℂ}

private lemma twoDimBasis_sum_repr
    (u : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) :
    ∑ p ∈ ((twoDimBasis μ τ bμ hμ r).repr u).support,
      (twoDimBasis μ τ bμ hμ r).repr u p • twoDimBasis μ τ bμ hμ r p = u := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (twoDimBasis μ τ bμ hμ r).linearCombination_repr u

private lemma y_smul_c_smul_tensor (y : YangianSl2) (c : ℂ)
    (u : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) :
    y • (c • u) = c • (y • u) := by
  rw [← algebraMap_smul YangianSl2 c u, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

/-- Weight-space membership of $e_k^-$ and $e_k^+$ in $U_{\mu+2k+1}$. -/
theorem eMinus_and_ePlus_mem_weightSpace (k : ℤ) :
    eMinus μ τ bμ hμ r k ∈
      sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
        (μ + 2 * (k : ℂ) + 1) ∧
    ePlus μ τ bμ hμ r k ∈
      sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
        (μ + 2 * (k : ℂ) + 1) := by
  refine ⟨?_, ?_⟩
  · rw [mem_sl2WeightSpace_iff, eMinus, Sl2Tensor.sl2H_zero_tmul, DenseModule.h_zero_basis,
      Sl2EvalModule.sl2H_one_basis_zero, pow_zero, neg_one_smul, ← Sl2Tensor.smul_tmul',
      Sl2Tensor.tmul_neg]
    rw [show μ + 2 * (k : ℂ) + 1 = μ + 2 * ((k + 1 : ℤ) : ℂ) + -1 by push_cast; ring]
    module
  · rw [mem_sl2WeightSpace_iff, ePlus, Sl2Tensor.sl2H_zero_tmul, DenseModule.h_zero_basis,
      Sl2EvalModule.sl2H_one_basis_one, pow_zero, one_smul, ← Sl2Tensor.smul_tmul']
    module

private lemma twoDimBasis_mem_weightSpace (m : ℤ) (s : Fin 2) :
    twoDimBasis μ τ bμ hμ r (m, s) ∈
      sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
        (μ + 2 * (m : ℂ) + (if s = 0 then -1 else 1)) := by
  fin_cases s
  · rw [twoDimBasis_apply, Fin.zero_eta]
    simp only [↓reduceIte]
    have hm := (eMinus_and_ePlus_mem_weightSpace (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
      (r := r) (m - 1)).1
    have hk : m - 1 + 1 = m := sub_add_cancel m 1
    have hw : μ + 2 * ((m - 1 : ℤ) : ℂ) + 1 = μ + 2 * (m : ℂ) + -1 := by push_cast; ring
    rw [eMinus, hk, hw] at hm
    exact hm
  · simp only [twoDimBasis_apply, Fin.mk_one, one_ne_zero, ↓reduceIte]
    exact (eMinus_and_ePlus_mem_weightSpace (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
      (r := r) m).2

/-- Every vector $u \in U_{\mu+2k+1}$ decomposes uniquely as a linear combination of
$e_k^-$ and $e_k^+$. -/
theorem mem_sl2WeightSpace_twoDim_eq (k : ℤ)
    {u : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)}
    (hu : u ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
      (μ + 2 * (k : ℂ) + 1)) :
    u = (twoDimBasis μ τ bμ hμ r).repr u (k + 1, 0) • eMinus μ τ bμ hμ r k +
      (twoDimBasis μ τ bμ hμ r).repr u (k, 1) • ePlus μ τ bμ hμ r k := by
  let B := twoDimBasis μ τ bμ hμ r
  have hcoord : ∀ p ∈ (B.repr u).support, p ≠ (k + 1, 0) → p ≠ (k, 1) → B.repr u p = 0 := by
    rintro ⟨m, s⟩ _ hne0 hne1
    have heig := mem_sl2WeightSpace_iff.mp hu
    conv_lhs at heig => rw [← twoDimBasis_sum_repr u]
    simp only [Finset.smul_sum, y_smul_c_smul_tensor] at heig
    have h_act : ∀ q : ℤ × Fin 2,
        sl2H 0 • twoDimBasis μ τ bμ hμ r q =
          (μ + 2 * (q.1 : ℂ) + (if q.2 = 0 then -1 else 1)) •
            twoDimBasis μ τ bμ hμ r q := fun q ↦
      mem_sl2WeightSpace_iff.mp (twoDimBasis_mem_weightSpace q.1 q.2)
    have hc := congr_arg ((twoDimBasis μ τ bμ hμ r).coord (m, s)) heig
    simp only [map_sum, map_smul, h_act, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single (m, s)] at hc
    · simp only [↓reduceIte, mul_one] at hc
      have hdiff : (μ + 2 * (m : ℂ) + (if s = 0 then -1 else 1)) -
          (μ + 2 * (k : ℂ) + 1) ≠ 0 := by
        cases s using Fin.cases with
        | zero =>
          simp only [↓reduceIte]
          intro hz
          have hmk : (m : ℂ) - ((k + 1 : ℤ) : ℂ) = 0 :=
            (mul_eq_zero.mp (show (2 : ℂ) * ((m : ℂ) - ((k + 1 : ℤ) : ℂ)) = 0 by
              push_cast; linear_combination hz)).resolve_left two_ne_zero
          exact hne0 (Prod.ext (Int.cast_injective (sub_eq_zero.mp hmk)) rfl)
        | succ s' =>
          obtain rfl : s' = 0 := Subsingleton.elim _ _
          simp only [Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte]
          intro hz
          have hmk : (m : ℂ) - (k : ℂ) = 0 :=
            (mul_eq_zero.mp (show (2 : ℂ) * ((m : ℂ) - (k : ℂ)) = 0 by
              linear_combination hz)).resolve_left two_ne_zero
          exact hne1 (Prod.ext (Int.cast_injective (sub_eq_zero.mp hmk)) rfl)
      have hzero : ((μ + 2 * (m : ℂ) + (if s = 0 then -1 else 1)) -
          (μ + 2 * (k : ℂ) + 1)) * B.repr u (m, s) = 0 := by linear_combination hc
      exact (mul_eq_zero.mp hzero).resolve_left hdiff
    · intro q _ hqm
      simp only [hqm, ↓reduceIte, mul_zero]
    · intro hnot
      have h0 : (twoDimBasis μ τ bμ hμ r).repr u (m, s) = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      rw [h0, zero_mul]
  conv_lhs => rw [← twoDimBasis_sum_repr u]
  change ∑ p ∈ (B.repr u).support, B.repr u p • B p = _
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := {(k + 1, 0), (k, 1)}))]
  · have h_union : ∑ p ∈ (B.repr u).support ∪ {(k + 1, 0), (k, 1)}, B.repr u p • B p =
        ∑ p ∈ {(k + 1, 0), (k, 1)}, B.repr u p • B p := by
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro p hp hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hcoord p (Finset.mem_union.mp hp |>.resolve_right (by
        simp [hnot.1, hnot.2])) hnot.1 hnot.2, zero_smul]
    rw [h_union, Finset.sum_pair (by simp)]
    simp [B, twoDimBasis_apply, eMinus, ePlus]
  · intro p _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

/-- Linear independence of `eMinus μ τ bμ hμ r k` and `ePlus μ τ bμ hμ r k`. -/
theorem eMinus_ePlus_linearIndependent (k : ℤ) (a b : ℂ)
    (h : a • eMinus μ τ bμ hμ r k + b • ePlus μ τ bμ hμ r k = 0) :
    a = 0 ∧ b = 0 := by
  let B := twoDimBasis μ τ bμ hμ r
  have ha := congr_arg (B.repr · (k + 1, 0)) h
  have hb := congr_arg (B.repr · (k, 1)) h
  have h1 : eMinus μ τ bμ hμ r k = B (k + 1, 0) := by simp [B, twoDimBasis_apply, eMinus]
  have h2 : ePlus μ τ bμ hμ r k = B (k, 1) := by simp [B, twoDimBasis_apply, ePlus]
  rw [h1, h2] at ha hb
  simp only [map_add, map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_false,
    ↓reduceIte, add_zero, zero_add, map_zero, Finsupp.zero_apply] at ha hb
  exact ⟨ha, hb⟩

/-- $U = V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$ is a weight module whose weight
spaces $U_{\mu+2k+1}$ are uniformly 2-dimensional for all $k \in \mathbb{Z}$
(Section 5, line 646). -/
theorem twoDim_isWeightModule_and_finrank_two :
    IsSl2WeightModule (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ∧
      ∀ k : ℤ,
        Module.finrank ℂ
          (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
            (μ + 2 * (k : ℂ) + 1)) = 2 := by
  let B := twoDimBasis μ τ bμ hμ r
  have hsup :
      (⨆ ν : ℂ, sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ν) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rw [← twoDimBasis_sum_repr u]
    refine sum_mem fun p _ ↦ ?_
    exact Submodule.mem_iSup_of_mem _
      ((sl2WeightSpace _ _).smul_mem _ (twoDimBasis_mem_weightSpace p.1 p.2))
  refine ⟨(isSl2WeightModule_iff _).mpr
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (sl2WeightSpace_iSupIndep _) hsup), fun k ↦ ?_⟩
  let pair : Fin 2 → Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r) :=
    fun i ↦ if i = 0 then eMinus μ τ bμ hμ r k else ePlus μ τ bμ hμ r k
  have hli : LinearIndependent ℂ pair := by
    have heq : pair = fun i : Fin 2 ↦ B (if i = 0 then (k + 1, 0) else (k, 1)) := by
      ext i
      fin_cases i <;> simp [pair, B, twoDimBasis_apply, eMinus, ePlus]
    rw [heq]
    refine B.linearIndependent.comp _ ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hspan :
      sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
          (μ + 2 * (k : ℂ) + 1) =
        Submodule.span ℂ (Set.range pair) := by
    apply le_antisymm
    · intro u hu
      rw [mem_sl2WeightSpace_twoDim_eq k hu]
      have hb0 : eMinus μ τ bμ hμ r k = pair 0 := by simp [pair]
      have hb1 : ePlus μ τ bμ hμ r k = pair 1 := by simp [pair]
      rw [hb0, hb1]
      exact (Submodule.span ℂ (Set.range pair)).add_mem
        ((Submodule.span ℂ (Set.range pair)).smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        ((Submodule.span ℂ (Set.range pair)).smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (eMinus_and_ePlus_mem_weightSpace (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
          (r := r) k).1
      · exact (eMinus_and_ePlus_mem_weightSpace (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
          (r := r) k).2
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Explicit $X_0^{\pm}$ actions on $e_k^-$ and $e_k^+$ (Lemma 5.1, lines 659–662). -/
theorem twoDim_sl2_actions (k : ℤ) :
    sl2E 0 • eMinus μ τ bμ hμ r k =
      aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ)) • eMinus μ τ bμ hμ r (k + 1) +
        ePlus μ τ bμ hμ r (k + 1) ∧
    sl2E 0 • ePlus μ τ bμ hμ r k =
      aCoeff τ (μ + 2 * (k : ℂ)) • ePlus μ τ bμ hμ r (k + 1) ∧
    sl2F 0 • eMinus μ τ bμ hμ r k = eMinus μ τ bμ hμ r (k - 1) ∧
    sl2F 0 • ePlus μ τ bμ hμ r k =
      eMinus μ τ bμ hμ r (k - 1) + ePlus μ τ bμ hμ r (k - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [eMinus, ePlus, Sl2Tensor.sl2E_zero_tmul, DenseModule.xPlus_zero_basis,
      Sl2EvalModule.sl2E_one_basis_zero, pow_zero, one_smul, ← Sl2Tensor.smul_tmul']
  · simp only [ePlus, Sl2Tensor.sl2E_zero_tmul, DenseModule.xPlus_zero_basis,
      Sl2EvalModule.sl2E_one_basis_one, Sl2Tensor.tmul_zero, add_zero, ← Sl2Tensor.smul_tmul']
  · simp only [eMinus, Sl2Tensor.sl2F_zero_tmul, DenseModule.xMinus_zero_basis,
      Sl2EvalModule.sl2F_one_basis_zero, Sl2Tensor.tmul_zero, add_zero,
      add_sub_cancel_right, sub_add_cancel]
  · simp only [ePlus, eMinus, Sl2Tensor.sl2F_zero_tmul, DenseModule.xMinus_zero_basis,
      Sl2EvalModule.sl2F_one_basis_one, pow_zero, one_smul, sub_add_cancel]
    rw [add_comm]

/-- **Lemma 5.1**: Let $V \le U$ be a submodule of
$U = V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$. If $U_{\mu+2k_0+1} \subseteq V$
for some $k_0 \in \mathbb{Z}$, then $V = U$. -/
theorem lemma5_1_submodule_eq_top (ha : ∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) (k₀ : ℤ)
    (V : Submodule YangianSl2 (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)))
    (hle : sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
      (μ + 2 * (k₀ : ℂ) + 1) ≤ V.restrictScalars ℂ) :
    V = ⊤ := by
  have hmem0 : eMinus μ τ bμ hμ r k₀ ∈ V ∧ ePlus μ τ bμ hμ r k₀ ∈ V :=
    ⟨hle (eMinus_and_ePlus_mem_weightSpace k₀).1,
     hle (eMinus_and_ePlus_mem_weightSpace k₀).2⟩
  have hstep_up : ∀ k : ℤ, eMinus μ τ bμ hμ r k ∈ V ∧ ePlus μ τ bμ hμ r k ∈ V →
      eMinus μ τ bμ hμ r (k + 1) ∈ V ∧ ePlus μ τ bμ hμ r (k + 1) ∈ V := by
    rintro k ⟨hm, hp⟩
    obtain ⟨hxm, hxp, _, _⟩ := twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
      (r := r) k
    have h1 := V.smul_mem (sl2E 0) hp
    rw [hxp] at h1
    have hp1 : ePlus μ τ bμ hμ r (k + 1) ∈ V := by
      have hinv := V.smul_mem (algebraMap ℂ YangianSl2
        (aCoeff τ (μ + 2 * (k : ℂ)))⁻¹) h1
      rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ (ha k), one_smul] at hinv
    have h2 := V.smul_mem (sl2E 0) hm
    rw [hxm] at h2
    have h3 : aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ)) • eMinus μ τ bμ hμ r (k + 1) ∈ V := by
      have hsub := V.sub_mem h2 hp1
      rwa [add_sub_cancel_right] at hsub
    have hm1 : eMinus μ τ bμ hμ r (k + 1) ∈ V := by
      have hinv := V.smul_mem (algebraMap ℂ YangianSl2
        (aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ)))⁻¹) h3
      rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ (ha (k + 1)), one_smul] at hinv
    exact ⟨hm1, hp1⟩
  have hstep_dn : ∀ k : ℤ, eMinus μ τ bμ hμ r k ∈ V ∧ ePlus μ τ bμ hμ r k ∈ V →
      eMinus μ τ bμ hμ r (k - 1) ∈ V ∧ ePlus μ τ bμ hμ r (k - 1) ∈ V := by
    rintro k ⟨hm, hp⟩
    obtain ⟨_, _, hxm, hxp⟩ := twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
      (r := r) k
    have hm1 : eMinus μ τ bμ hμ r (k - 1) ∈ V := by
      have h1 := V.smul_mem (sl2F 0) hm
      rwa [hxm] at h1
    have hp1 : ePlus μ τ bμ hμ r (k - 1) ∈ V := by
      have h2 := V.smul_mem (sl2F 0) hp
      rw [hxp] at h2
      have hsub := V.sub_mem h2 hm1
      rwa [add_sub_cancel_left] at hsub
    exact ⟨hm1, hp1⟩
  have hall_k : ∀ k : ℤ, eMinus μ τ bμ hμ r k ∈ V ∧ ePlus μ τ bμ hμ r k ∈ V := by
    intro k
    rcases le_total k₀ k with hge | hle'
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hge)
      have hpos : ∀ m : ℕ, eMinus μ τ bμ hμ r (k₀ + (m : ℤ)) ∈ V ∧
          ePlus μ τ bμ hμ r (k₀ + (m : ℤ)) ∈ V := by
        intro m
        induction m with
        | zero => simpa using hmem0
        | succ m ihm =>
          have heq : k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + (m : ℤ) + 1 := by push_cast; ring
          rw [heq]; exact hstep_up _ ihm
      have heq : k₀ + (n : ℤ) = k := by omega
      simpa [heq] using hpos n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle')
      have hneg : ∀ m : ℕ, eMinus μ τ bμ hμ r (k₀ - (m : ℤ)) ∈ V ∧
          ePlus μ τ bμ hμ r (k₀ - (m : ℤ)) ∈ V := by
        intro m
        induction m with
        | zero => simpa using hmem0
        | succ m ihm =>
          have heq : k₀ - ((m + 1 : ℕ) : ℤ) = k₀ - (m : ℤ) - 1 := by push_cast; ring
          rw [heq]; exact hstep_dn _ ihm
      have heq : k₀ - (n : ℤ) = k := by omega
      simpa [heq] using hneg n
  rw [eq_top_iff]
  intro u _
  rw [← twoDimBasis_sum_repr u]
  refine sum_mem fun p _ ↦ ?_
  rw [← algebraMap_smul YangianSl2]
  refine V.smul_mem _ ?_
  rcases p with ⟨m, s⟩
  fin_cases s
  · have hm := (hall_k (m - 1)).1
    have hk : m - 1 + 1 = m := sub_add_cancel m 1
    simpa [twoDimBasis_apply, eMinus, hk] using hm
  · simpa [twoDimBasis_apply, ePlus] using (hall_k m).2

/-- Explicit $H_1$ actions on $e_k^-$ and $e_k^+$ (Theorem 5.2, lines 679 & 683). -/
theorem twoDim_h1_actions (k : ℤ) :
    sl2H 1 • eMinus μ τ bμ hμ r k =
      (denseCoeffB μ τ bμ (k + 1) - (μ + 2 * ((k + 1 : ℤ) : ℂ)) - r) •
        eMinus μ τ bμ hμ r k - (2 : ℂ) • ePlus μ τ bμ hμ r k ∧
    sl2H 1 • ePlus μ τ bμ hμ r k =
      (denseCoeffB μ τ bμ k + (μ + 2 * (k : ℂ)) + r) • ePlus μ τ bμ hμ r k := by
  refine ⟨?_, ?_⟩
  · rw [eMinus, Sl2Tensor.sl2H_one_tmul, DenseModule.h_one_basis, DenseModule.h_zero_basis,
      DenseModule.xMinus_zero_basis, Sl2EvalModule.sl2H_one_basis_zero 0,
      Sl2EvalModule.sl2H_one_basis_zero 1, Sl2EvalModule.sl2E_one_basis_zero,
      pow_zero, pow_one, one_smul, add_sub_cancel_right]
    rw [← Sl2Tensor.smul_tmul', Sl2Tensor.tmul_smul, ← Sl2Tensor.smul_tmul',
      Sl2Tensor.tmul_smul]
    change denseCoeffB μ τ bμ (k + 1) • eMinus μ τ bμ hμ r k +
        (-1 : ℂ) • ((μ + 2 * ((k + 1 : ℤ) : ℂ)) • eMinus μ τ bμ hμ r k) +
        (-r) • eMinus μ τ bμ hμ r k - (2 : ℂ) • ePlus μ τ bμ hμ r k =
      (denseCoeffB μ τ bμ (k + 1) - (μ + 2 * ((k + 1 : ℤ) : ℂ)) - r) •
        eMinus μ τ bμ hμ r k - (2 : ℂ) • ePlus μ τ bμ hμ r k
    module
  · simp only [ePlus, Sl2Tensor.sl2H_one_tmul, DenseModule.h_one_basis,
      DenseModule.h_zero_basis, Sl2EvalModule.sl2H_one_basis_one,
      Sl2EvalModule.sl2E_one_basis_one, pow_zero, pow_one, one_smul, Sl2Tensor.tmul_zero,
      smul_zero, sub_zero, ← Sl2Tensor.smul_tmul', Sl2Tensor.tmul_smul]
    simp only [add_smul]

/-- Joint non-vacuity witness for Section 5 at $\mu = \frac{1}{2}$, $\tau = 0$,
$b_\mu = 0$, $r = 0$: the tensor product $V(\frac{1}{2}, 0, 0) \otimes W_1(0)$ is a weight
module whose weight spaces $U_{\mu+2k+1}$ are uniformly 2-dimensional. -/
theorem twoDim_nonvacuity :
    ∃ (μ τ bμ r : ℂ) (hμ : μ ≠ 0),
      (∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) ∧
      IsSl2WeightModule (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ∧
      ∀ k : ℤ,
        Module.finrank ℂ
          (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
            (μ + 2 * (k : ℂ) + 1)) = 2 := by
  obtain ⟨μ, τ, bμ, hμ, ha, _, _, _, _⟩ := DenseModule.nonvacuity
  obtain ⟨hwt, hdim⟩ := twoDim_isWeightModule_and_finrank_two (μ := μ) (τ := τ) (bμ := bμ)
    (hμ := hμ) (r := (0 : ℂ))
  exact ⟨μ, τ, bμ, (0 : ℂ), hμ, ha, hwt, hdim⟩

end Section5Lemmas

end Papers.arxiv_2207_04432
