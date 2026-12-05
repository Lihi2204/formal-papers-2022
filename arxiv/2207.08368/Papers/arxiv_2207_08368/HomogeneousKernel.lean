/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Homogeneous Degree-$-1$ Kernels, Beta Integrals, and Dirichlet Kernel Bounds

This module proves the discrete Schur-type bound for homogeneous degree-$-1$ kernels
(Hardy–Littlewood–Pólya Theorem 318), establishes the standard Beta function integral identities,
and specializes them to the homogeneous kernel arising in the boundedness analysis of the
Derivative-Hilbert operator $\mathcal{DH}_\mu$ on Dirichlet spaces $\mathcal{D}_\alpha$.

## Main declarations

* `Papers.arxiv_2207_08368.IsSplitMonotoneOnIoi`: the split monotonicity condition $(iii')$ on
  $(0, \infty)$ from Hardy–Littlewood–Pólya Theorem 318.
* `Papers.arxiv_2207_08368.summable_riemannSum_of_antitoneOn`,
  `Papers.arxiv_2207_08368.tsum_riemannSum_le_integral_of_antitoneOn`,
  `Papers.arxiv_2207_08368.summable_riemannSum_of_isSplitMonotoneOnIoi`,
  `Papers.arxiv_2207_08368.tsum_riemannSum_le_integral_of_isSplitMonotoneOnIoi`: Riemann-sum
  upper bounds by $\int_0^\infty f(x)\,dx$ under global antitone or split monotone hypotheses.
* `Papers.arxiv_2207_08368.hardy_littlewood_polya_thm318`,
  `Papers.arxiv_2207_08368.hardy_littlewood_polya_thm318_hardySpace`: Lemma 2.1 (Schur bound for
  homogeneous degree-$-1$ kernels on $\ell^2$ and $H^2$).
* `Papers.arxiv_2207_08368.realBeta`, `Papers.arxiv_2207_08368.realBeta_eq_gamma_div`,
  `Papers.arxiv_2207_08368.realBeta_pos`, `Papers.arxiv_2207_08368.realBeta_symm`,
  `Papers.arxiv_2207_08368.integrableOn_rpow_div_one_add_rpow`,
  `Papers.arxiv_2207_08368.integral_Ioi_rpow_div_one_add_rpow`: real Beta function identities.
* `Papers.arxiv_2207_08368.dirichletKernel`,
  `Papers.arxiv_2207_08368.strictAntiOn_dirichletKernel_left`,
  `Papers.arxiv_2207_08368.strictAntiOn_dirichletKernel_right`,
  `Papers.arxiv_2207_08368.integral_dirichletKernel_left`,
  `Papers.arxiv_2207_08368.integral_dirichletKernel_right`,
  `Papers.arxiv_2207_08368.dirichletKernel_hardySpace_bound`: kernel specialization and $H^2$
  boundedness estimate.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Lemma 2.1 (, `main.tex:124-144`): Hardy–Littlewood–Pólya Theorem 318 and its $H^2$
  corollary.
- Beta function identities (`main.tex:157-162`): Euler Beta integral on $(0, 1)$, $(0, \infty)$
  substitution formula, and Gamma-function ratio.
- Dirichlet kernel specialization (`main.tex:196-208`): strict monotonicity, Beta-value
  evaluation, and $H^2$ quadratic estimate for $K(x, y)$.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

/-! ### Section 1: Riemann-Sum Bounds and Hardy–Littlewood–Pólya Theorem 318 -/

/-- The split monotonicity condition $(iii')$ of Hardy–Littlewood–Pólya Theorem 318:
$f$ decreases on $(0, \xi] \cap (0, 1)$, increases on $[\xi, 1) \cap (0, 1)$, and decreases on
$(1, \infty)$ for some $\xi \in [0, 1]$. -/
def IsSplitMonotoneOnIoi (f : ℝ → ℝ) : Prop :=
  ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
    AntitoneOn f (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic ξ) ∧
    MonotoneOn f (Set.Ioo (0 : ℝ) 1 ∩ Set.Ici ξ) ∧
    AntitoneOn f (Set.Ioi (1 : ℝ))

/-- Definitional equality for `IsSplitMonotoneOnIoi`. -/
theorem isSplitMonotoneOnIoi_def (f : ℝ → ℝ) :
    IsSplitMonotoneOnIoi f =
      (∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        AntitoneOn f (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic ξ) ∧
        MonotoneOn f (Set.Ioo (0 : ℝ) 1 ∩ Set.Ici ξ) ∧
        AntitoneOn f (Set.Ioi (1 : ℝ))) := by rfl

/-- Characterization of `IsSplitMonotoneOnIoi`. -/
theorem isSplitMonotoneOnIoi_iff {f : ℝ → ℝ} :
    IsSplitMonotoneOnIoi f ↔
      ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        AntitoneOn f (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic ξ) ∧
        MonotoneOn f (Set.Ioo (0 : ℝ) 1 ∩ Set.Ici ξ) ∧
        AntitoneOn f (Set.Ioi (1 : ℝ)) := Iff.rfl

private lemma summable_and_tsum_le_integral_of_disjoint_sets {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    {g : ℕ → ℝ} (hg_nn : ∀ k : ℕ, 0 ≤ g k)
    {S : ℕ → Set ℝ} (hmeas : ∀ k : ℕ, MeasurableSet (S k))
    (hsub : ∀ k : ℕ, S k ⊆ Set.Ioi (0 : ℝ))
    (hdisj : Pairwise (Function.onFun Disjoint S))
    (hbound : ∀ k : ℕ, g k ≤ ∫ x in S k, f x) :
    Summable g ∧ ∑' k : ℕ, g k ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
    intro N
    calc ∑ k ∈ Finset.range N, g k
        ≤ ∑ k ∈ Finset.range N, ∫ x in S k, f x := Finset.sum_le_sum fun k _ ↦ hbound k
      _ = ∫ x in ⋃ k ∈ Finset.range N, S k, f x := by
          symm
          exact integral_biUnion_finset (Finset.range N) (fun k _ ↦ hmeas k)
            (fun i _ j _ hij ↦ hdisj hij) (fun k _ ↦ hf_int.mono_set (hsub k))
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
          refine setIntegral_mono_set hf_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hf_nn x hx)
            (Filter.Eventually.of_forall ?_)
          exact Set.iUnion₂_subset fun k _ ↦ hsub k
  have hsum : Summable g := summable_of_sum_range_le hg_nn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma dyadicInterval_disjoint {n : ℕ} (hn : 1 ≤ n) :
    Pairwise (Function.onFun Disjoint
      fun m : ℕ ↦ Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hdiv : ((i + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle hn_pos.le
    linarith [hi.2, hj.1]
  · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    have hdiv : ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (i : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle hn_pos.le
    linarith [hj.2, hi.1]

private lemma const_mul_le_setIntegral_Ioo {f : ℝ → ℝ} {n m : ℕ} (hn : 1 ≤ n)
    (hf_int : IntegrableOn f (Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ))) volume)
    {c : ℝ}
    (hle : ∀ x ∈ Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ)), c ≤ f x) :
    (1 / (n : ℝ)) * c ≤
      ∫ x in Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ)), f x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiff : ((m + 1 : ℕ) : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
    push_cast
    field_simp
    ring
  have hvol : volume.real (Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ))) =
      1 / (n : ℝ) := by
    rw [Measure.real, Real.volume_Ioo, hdiff, ENNReal.toReal_ofReal (by positivity)]
  have hconst : ∫ _ in Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ)), c =
      (1 / (n : ℝ)) * c := by
    rw [setIntegral_const, smul_eq_mul, hvol]
  rw [← hconst]
  refine setIntegral_mono_on (integrableOn_const (C := c) (hs := by simp [Real.volume_Ioo]))
    hf_int measurableSet_Ioo hle

private lemma riemannSum_bound_of_antitoneOn {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hanti : AntitoneOn f (Set.Ioi (0 : ℝ))) :
    Summable (fun k : ℕ ↦ (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) ∧
      ∑' k : ℕ, (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine summable_and_tsum_le_integral_of_disjoint_sets hf_nn hf_int
    (fun k ↦ mul_nonneg (by positivity) (hf_nn _ (by positivity)))
    (fun _ ↦ measurableSet_Ioo)
    (fun k x hx ↦ lt_of_le_of_lt (by positivity) hx.1)
    (dyadicInterval_disjoint hn) fun k ↦ ?_
  refine const_mul_le_setIntegral_Ioo hn
    (hf_int.mono_set fun x hx ↦ lt_of_le_of_lt (by positivity) hx.1) fun x hx ↦ ?_
  exact hanti (lt_of_le_of_lt (by positivity) hx.1) (Set.mem_Ioi.mpr (by positivity)) hx.2.le

/-- Summability of the right-endpoint Riemann sum for a nonnegative decreasing integrable function
on $(0, \infty)$. -/
theorem summable_riemannSum_of_antitoneOn {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hanti : AntitoneOn f (Set.Ioi (0 : ℝ))) :
    Summable (fun k : ℕ ↦ (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) :=
  (riemannSum_bound_of_antitoneOn hn hf_nn hf_int hanti).1

/-- Upper bound for the right-endpoint Riemann sum of a nonnegative decreasing integrable function
on $(0, \infty)$ by its integral. -/
theorem tsum_riemannSum_le_integral_of_antitoneOn {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hanti : AntitoneOn f (Set.Ioi (0 : ℝ))) :
    ∑' k : ℕ, (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      ∫ x in Set.Ioi (0 : ℝ), f x :=
  (riemannSum_bound_of_antitoneOn hn hf_nn hf_int hanti).2

private lemma riemannSum_bound_of_isSplitMonotoneOnIoi {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hsplit : IsSplitMonotoneOnIoi f) (hf1 : f 1 = 0) :
    Summable (fun k : ℕ ↦ (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) ∧
      ∑' k : ℕ, (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        ∫ x in Set.Ioi (0 : ℝ), f x := by
  classical
  obtain ⟨ξ, hξ, hanti₁, hmono, hanti₂⟩ := hsplit
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let J : ℕ → Set ℝ := fun m ↦ Set.Ioo ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ))
  let k₀ : ℕ := Nat.floor ((n : ℝ) * ξ)
  have hle_k₀ : ∀ m : ℕ, (m : ℝ) / (n : ℝ) ≤ ξ ↔ m ≤ k₀ := fun m ↦ by
    rw [div_le_iff₀ hn_pos, mul_comm ξ (n : ℝ), Nat.le_floor_iff (mul_nonneg hn_pos.le hξ.1)]
  let S : ℕ → Set ℝ := fun k ↦
    if k + 1 < n then
      if k + 1 ≤ k₀ then J k else J (k + 1)
    else if k + 1 = n then ∅
    else J k
  have hJ_sub : ∀ m : ℕ, J m ⊆ Set.Ioi (0 : ℝ) := fun m x hx ↦
    lt_of_le_of_lt (by positivity) hx.1
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := dyadicInterval_disjoint hn
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦ by
    dsimp only [S]
    split_ifs <;> simp [J, measurableSet_Ioo]
  have hS_sub : ∀ k : ℕ, S k ⊆ Set.Ioi (0 : ℝ) := fun k ↦ by
    dsimp only [S]
    split_ifs
    · exact hJ_sub k
    · exact hJ_sub (k + 1)
    · exact Set.empty_subset _
    · exact hJ_sub k
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    dsimp only [Function.onFun, S]
    split_ifs with hi1 hi2 hj1 hj2 hj3 hj1' hj2' hj3' hj1'' hj2'' hj3''
    · exact hJ_disj hij
    · exact hJ_disj (by omega)
    · exact disjoint_empty _
    · exact hJ_disj (by omega)
    · exact hJ_disj (by omega)
    · exact hJ_disj (by omega)
    · exact disjoint_empty _
    · exact hJ_disj (by omega)
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact hJ_disj (by omega)
    · exact hJ_disj (by omega)
    · exact disjoint_empty _
    · exact hJ_disj hij
  refine summable_and_tsum_le_integral_of_disjoint_sets hf_nn hf_int
    (fun k ↦ mul_nonneg (by positivity) (hf_nn _ (by positivity)))
    hS_meas hS_sub hS_disj fun k ↦ ?_
  dsimp only [S]
  split_ifs with hk1 hk2 hk3
  · refine const_mul_le_setIntegral_Ioo hn (hf_int.mono_set (hJ_sub k)) fun x hx ↦ ?_
    have hk_lt : ((k + 1 : ℕ) : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      exact_mod_cast hk1
    have hk_le : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ξ := (hle_k₀ (k + 1)).mpr hk2
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 ∩ Set.Iic ξ :=
      ⟨⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans hk_lt⟩, hx.2.le.trans hk_le⟩
    have hpt_mem : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∩ Set.Iic ξ :=
      ⟨⟨by positivity, hk_lt⟩, hk_le⟩
    exact hanti₁ hx_mem hpt_mem hx.2.le
  · refine const_mul_le_setIntegral_Ioo hn (hf_int.mono_set (hJ_sub (k + 1))) fun x hx ↦ ?_
    have hk_lt : ((k + 1 : ℕ) : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      exact_mod_cast hk1
    have hk2_le : ((k + 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (show k + 2 ≤ n by omega)
    have hξ_lt : ξ < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
      by_contra hle
      push Not at hle
      exact hk2 ((hle_k₀ (k + 1)).mp hle)
    have hpt_mem : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∩ Set.Ici ξ :=
      ⟨⟨by positivity, hk_lt⟩, hξ_lt.le⟩
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 ∩ Set.Ici ξ :=
      ⟨⟨lt_of_le_of_lt (by positivity) hx.1, lt_of_lt_of_le hx.2 hk2_le⟩, hξ_lt.le.trans hx.1.le⟩
    exact hmono hpt_mem hx_mem hx.1.le
  · have hdiv : ((k + 1 : ℕ) : ℝ) / (n : ℝ) = 1 := by
      rw [hk3, div_self hn_pos.ne']
    rw [hdiv, hf1, mul_zero, setIntegral_empty]
  · refine const_mul_le_setIntegral_Ioo hn (hf_int.mono_set (hJ_sub k)) fun x hx ↦ ?_
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
      rw [one_le_div hn_pos]
      exact_mod_cast (show n ≤ k by omega)
    have hx_gt : (1 : ℝ) < x := lt_of_le_of_lt hk_ge hx.1
    have hpt_gt : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := hx_gt.trans hx.2
    exact hanti₂ hx_gt hpt_gt hx.2.le

/-- Summability of the right-endpoint Riemann sum under the split monotonicity condition $(iii')$
with $f(1) = 0$. -/
theorem summable_riemannSum_of_isSplitMonotoneOnIoi {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hsplit : IsSplitMonotoneOnIoi f) (hf1 : f 1 = 0) :
    Summable (fun k : ℕ ↦ (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) :=
  (riemannSum_bound_of_isSplitMonotoneOnIoi hn hf_nn hf_int hsplit hf1).1

/-- Upper bound for the right-endpoint Riemann sum by $\int_0^\infty f(x)\,dx$ under the split
monotonicity condition $(iii')$ with $f(1) = 0$. -/
theorem tsum_riemannSum_le_integral_of_isSplitMonotoneOnIoi {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hsplit : IsSplitMonotoneOnIoi f) (hf1 : f 1 = 0) :
    ∑' k : ℕ, (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      ∫ x in Set.Ioi (0 : ℝ), f x :=
  (riemannSum_bound_of_isSplitMonotoneOnIoi hn hf_nn hf_int hsplit hf1).2

private lemma riemannSum_row_col_rewrite {K : ℝ → ℝ → ℝ}
    (hK_hom : ∀ t > 0, ∀ x > 0, ∀ y > 0, K (t * x) (t * y) = t⁻¹ * K x y) (n k : ℕ) :
    K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) *
        ((((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        (K 1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) =
      (((n + 1 : ℕ) : ℝ))⁻¹ * K 1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have h := hK_hom ((n + 1 : ℕ) : ℝ) hn 1 zero_lt_one
      (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (by positivity)
    rw [mul_one, mul_div_cancel₀ _ hn.ne'] at h
    exact h
  have h2 : (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) =
      (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hk.le hn.le, inv_div]
  rw [h1, h2, one_div]
  ring

private lemma riemannSum_col_rewrite {K : ℝ → ℝ → ℝ}
    (hK_hom : ∀ t > 0, ∀ x > 0, ∀ y > 0, K (t * x) (t * y) = t⁻¹ * K x y) (n k : ℕ) :
    K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) *
        ((((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) =
      (1 / ((k + 1 : ℕ) : ℝ)) *
        (K (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) 1 *
          (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) =
      (((k + 1 : ℕ) : ℝ))⁻¹ * K (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) 1 := by
    have h := hK_hom ((k + 1 : ℕ) : ℝ) hk
      (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity) 1 zero_lt_one
    rw [mul_one, mul_div_cancel₀ _ hk.ne'] at h
    exact h
  have h2 : (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) =
      (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hn.le hk.le, inv_div]
  rw [h1, h2, one_div]
  ring

private lemma schur_test_l2 {A : ℕ → ℕ → ℝ} {p : ℕ → ℝ} {C : ℝ} {b : ℕ → ℝ}
    (hA_nn : ∀ n k : ℕ, 0 ≤ A n k) (hp_pos : ∀ n : ℕ, 0 < p n) (hC_nn : 0 ≤ C)
    (hrow : ∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * (p n / p k)) ∧
      ∑' k : ℕ, A n k * (p n / p k) ≤ C)
    (hcol : ∀ k : ℕ, Summable (fun n : ℕ ↦ A n k * (p k / p n)) ∧
      ∑' n : ℕ, A n k * (p k / p n) ≤ C)
    (hb : Summable (fun k : ℕ ↦ (b k) ^ 2)) :
    (∀ n : ℕ, Summable (fun k : ℕ ↦ |A n k * b k|)) ∧
      Summable (fun n : ℕ ↦ (∑' k : ℕ, A n k * b k) ^ 2) ∧
      ∑' n : ℕ, (∑' k : ℕ, A n k * b k) ^ 2 ≤ C ^ 2 * ∑' k : ℕ, (b k) ^ 2 := by
  have hsum_weighted : ∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * (p k / p n) * (b k) ^ 2) := by
    intro n
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (hA_nn n k) (div_nonneg (hp_pos k).le (hp_pos n).le))
        (sq_nonneg _))
      (fun k ↦ ?_) (hb.mul_left C)
    have hle_C : A n k * (p k / p n) ≤ C :=
      ((hcol k).1.le_tsum n fun m _ ↦
        mul_nonneg (hA_nn m k) (div_nonneg (hp_pos k).le (hp_pos m).le)).trans (hcol k).2
    exact mul_le_mul_of_nonneg_right hle_C (sq_nonneg _)
  have hsplit_prod : ∀ n k : ℕ,
      |A n k * b k| =
        Real.sqrt (A n k * (p n / p k)) * (Real.sqrt (A n k * (p k / p n)) * |b k|) := by
    intro n k
    rw [abs_mul, abs_of_nonneg (hA_nn n k)]
    have h1 : 0 ≤ A n k * (p n / p k) :=
      mul_nonneg (hA_nn n k) (div_nonneg (hp_pos n).le (hp_pos k).le)
    have hmul : (A n k * (p n / p k)) * (A n k * (p k / p n)) = (A n k) ^ 2 := by
      have hpn : p n ≠ 0 := (hp_pos n).ne'
      have hpk : p k ≠ 0 := (hp_pos k).ne'
      field_simp
    rw [← mul_assoc, ← Real.sqrt_mul h1, hmul, Real.sqrt_sq (hA_nn n k)]
  have hsum_abs : ∀ n : ℕ, Summable (fun k : ℕ ↦ |A n k * b k|) := by
    intro n
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (((hrow n).1.add (hsum_weighted n)).mul_left (1 / 2 : ℝ))
    rw [hsplit_prod n k]
    set u : ℝ := Real.sqrt (A n k * (p n / p k))
    set v : ℝ := Real.sqrt (A n k * (p k / p n)) * |b k|
    have hu2 : u ^ 2 = A n k * (p n / p k) :=
      Real.sq_sqrt (mul_nonneg (hA_nn n k) (div_nonneg (hp_pos n).le (hp_pos k).le))
    have hv2 : v ^ 2 = A n k * (p k / p n) * (b k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hA_nn n k) (div_nonneg (hp_pos k).le (hp_pos n).le)),
        sq_abs]
    have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg _
    linarith
  have hrow_sq : ∀ n : ℕ, (∑' k : ℕ, A n k * b k) ^ 2 ≤
      C * ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 := by
    intro n
    have hcs_fin : ∀ M : ℕ, (∑ k ∈ Finset.range M, |A n k * b k|) ^ 2 ≤
        C * ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 := by
      intro M
      let f1 : ℕ → ℝ := fun k ↦ Real.sqrt (A n k * (p n / p k))
      let f2 : ℕ → ℝ := fun k ↦ Real.sqrt (A n k * (p k / p n)) * |b k|
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) f1 f2
      have hsum1 : ∑ k ∈ Finset.range M, f1 k ^ 2 ≤ C := by
        calc ∑ k ∈ Finset.range M, f1 k ^ 2
            = ∑ k ∈ Finset.range M, A n k * (p n / p k) :=
              Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt
                (mul_nonneg (hA_nn n k) (div_nonneg (hp_pos n).le (hp_pos k).le))
          _ ≤ ∑' k : ℕ, A n k * (p n / p k) :=
              (hrow n).1.sum_le_tsum (Finset.range M) fun k _ ↦
                mul_nonneg (hA_nn n k) (div_nonneg (hp_pos n).le (hp_pos k).le)
          _ ≤ C := (hrow n).2
      have hsum2 : ∑ k ∈ Finset.range M, f2 k ^ 2 ≤
          ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 := by
        calc ∑ k ∈ Finset.range M, f2 k ^ 2
            = ∑ k ∈ Finset.range M, A n k * (p k / p n) * (b k) ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ by
                dsimp only [f2]
                rw [mul_pow, Real.sq_sqrt
                  (mul_nonneg (hA_nn n k) (div_nonneg (hp_pos k).le (hp_pos n).le)), sq_abs]
          _ ≤ ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 :=
              (hsum_weighted n).sum_le_tsum (Finset.range M) fun k _ ↦
                mul_nonneg (mul_nonneg (hA_nn n k) (div_nonneg (hp_pos k).le (hp_pos n).le))
                  (sq_nonneg _)
      calc (∑ k ∈ Finset.range M, |A n k * b k|) ^ 2
          = (∑ k ∈ Finset.range M, f1 k * f2 k) ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ hsplit_prod n k
        _ ≤ (∑ k ∈ Finset.range M, f1 k ^ 2) * (∑ k ∈ Finset.range M, f2 k ^ 2) := hcs
        _ ≤ C * ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 :=
            mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hC_nn
    have htend : Tendsto (fun M : ℕ ↦ (∑ k ∈ Finset.range M, |A n k * b k|) ^ 2) atTop
        (𝓝 ((∑' k : ℕ, |A n k * b k|) ^ 2)) :=
      ((hsum_abs n).hasSum.tendsto_sum_nat).pow 2
    have habs_sq : (∑' k : ℕ, |A n k * b k|) ^ 2 ≤
        C * ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 :=
      le_of_tendsto htend (Filter.Eventually.of_forall hcs_fin)
    have htri : |∑' k : ℕ, A n k * b k| ≤ ∑' k : ℕ, |A n k * b k| := by
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖A n k * b k‖) := by
        simpa only [Real.norm_eq_abs] using hsum_abs n
      have hle := norm_tsum_le_tsum_norm hnorm_sum
      simpa only [Real.norm_eq_abs] using hle
    calc (∑' k : ℕ, A n k * b k) ^ 2
        = |∑' k : ℕ, A n k * b k| ^ 2 := (sq_abs _).symm
      _ ≤ (∑' k : ℕ, |A n k * b k|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ ≤ C * ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 := habs_sq
  have hpart_outer : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (∑' k : ℕ, A n k * b k) ^ 2 ≤ C ^ 2 * ∑' k : ℕ, (b k) ^ 2 := by
    intro N
    have hsum_col_fin : Summable (fun k : ℕ ↦
        ∑ n ∈ Finset.range N, A n k * (p k / p n) * (b k) ^ 2) :=
      summable_sum fun n _ ↦ hsum_weighted n
    calc ∑ n ∈ Finset.range N, (∑' k : ℕ, A n k * b k) ^ 2
        ≤ ∑ n ∈ Finset.range N, C * ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hrow_sq n
      _ = C * ∑ n ∈ Finset.range N, ∑' k : ℕ, A n k * (p k / p n) * (b k) ^ 2 := by
          rw [Finset.mul_sum]
      _ = C * ∑' k : ℕ, ∑ n ∈ Finset.range N, A n k * (p k / p n) * (b k) ^ 2 := by
          rw [Summable.tsum_finsetSum fun n _ ↦ hsum_weighted n]
      _ ≤ C * ∑' k : ℕ, C * (b k) ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (hsum_col_fin.tsum_le_tsum (fun k ↦ ?_) (hb.mul_left C)) hC_nn
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact ((hcol k).1.sum_le_tsum (Finset.range N) fun n _ ↦
            mul_nonneg (hA_nn n k) (div_nonneg (hp_pos k).le (hp_pos n).le)).trans (hcol k).2
      _ = C ^ 2 * ∑' k : ℕ, (b k) ^ 2 := by
          rw [tsum_mul_left]
          ring
  have hsum_outer : Summable (fun n : ℕ ↦ (∑' k : ℕ, A n k * b k) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart_outer
  exact ⟨hsum_abs, hsum_outer, hsum_outer.tsum_le_of_sum_range_le hpart_outer⟩

/-- Hardy–Littlewood–Pólya Theorem 318 (Lemma 2.1 of the paper): a nonnegative homogeneous
degree-$-1$ kernel $K(x, y)$ satisfying the integrability condition
$\int_0^\infty K(x, 1) x^{-1/2}\,dx = \int_0^\infty K(1, y) y^{-1/2}\,dy = C$ and either the
global decreasing condition $(iii)$ or the split monotonicity condition $(iii')$ with
$K(x, x) = 0$ defines a bounded linear operator on $\ell^2(\mathbb{N}_{\ge 1})$ of norm at most
$C$. -/
theorem hardy_littlewood_polya_thm318 {K : ℝ → ℝ → ℝ} {C : ℝ}
    (hK_nn : ∀ x > 0, ∀ y > 0, 0 ≤ K x y)
    (hK_hom : ∀ t > 0, ∀ x > 0, ∀ y > 0, K (t * x) (t * y) = t⁻¹ * K x y)
    (hfx_int : IntegrableOn (fun x : ℝ ↦ K x 1 * x ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) volume)
    (hfy_int : IntegrableOn (fun y : ℝ ↦ K 1 y * y ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) volume)
    (hCx : ∫ x in Set.Ioi (0 : ℝ), K x 1 * x ^ (-(1 / 2 : ℝ)) = C)
    (hCy : ∫ y in Set.Ioi (0 : ℝ), K 1 y * y ^ (-(1 / 2 : ℝ)) = C)
    (hmono :
      (AntitoneOn (fun x : ℝ ↦ K x 1 * x ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) ∧
        AntitoneOn (fun y : ℝ ↦ K 1 y * y ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ))) ∨
      (IsSplitMonotoneOnIoi (fun x : ℝ ↦ K x 1 * x ^ (-(1 / 2 : ℝ))) ∧
        IsSplitMonotoneOnIoi (fun y : ℝ ↦ K 1 y * y ^ (-(1 / 2 : ℝ))) ∧
        ∀ x > 0, K x x = 0))
    {a : ℕ → ℝ} (ha : Summable (fun k : ℕ ↦ (a (k + 1)) ^ 2)) :
    (∀ n : ℕ, Summable (fun k : ℕ ↦ |K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * a (k + 1)|)) ∧
      Summable (fun n : ℕ ↦
        (∑' k : ℕ, K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * a (k + 1)) ^ 2) ∧
      ∑' n : ℕ, (∑' k : ℕ, K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * a (k + 1)) ^ 2 ≤
        C ^ 2 * ∑' k : ℕ, (a (k + 1)) ^ 2 := by
  let A : ℕ → ℕ → ℝ := fun n k ↦ K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ)
  let p : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hA_nn : ∀ n k : ℕ, 0 ≤ A n k := fun n k ↦ hK_nn _ (by positivity) _ (by positivity)
  have hp_pos : ∀ n : ℕ, 0 < p n := fun n ↦ by positivity
  have hfx_nn : ∀ x > 0, 0 ≤ K x 1 * x ^ (-(1 / 2 : ℝ)) := fun x hx ↦
    mul_nonneg (hK_nn x hx 1 zero_lt_one) (Real.rpow_nonneg hx.le _)
  have hfy_nn : ∀ y > 0, 0 ≤ K 1 y * y ^ (-(1 / 2 : ℝ)) := fun y hy ↦
    mul_nonneg (hK_nn 1 zero_lt_one y hy) (Real.rpow_nonneg hy.le _)
  have hC_nn : 0 ≤ C := by
    rw [← hCx]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hfx_nn x hx
  have hrow : ∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * (p n / p k)) ∧
      ∑' k : ℕ, A n k * (p n / p k) ≤ C := by
    intro n
    have hfun : (fun k : ℕ ↦ A n k * (p n / p k)) =
        fun k : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) *
          (K 1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) :=
      funext fun k ↦ riemannSum_row_col_rewrite hK_hom n k
    rw [hfun, ← hCy]
    rcases hmono with ⟨_, hanti_y⟩ | ⟨_, hsplit_y, hdiag⟩
    · exact riemannSum_bound_of_antitoneOn (Nat.succ_le_succ (Nat.zero_le n)) hfy_nn hfy_int
        hanti_y
    · exact riemannSum_bound_of_isSplitMonotoneOnIoi (Nat.succ_le_succ (Nat.zero_le n)) hfy_nn
        hfy_int hsplit_y (by simp [hdiag 1 zero_lt_one])
  have hcol : ∀ k : ℕ, Summable (fun n : ℕ ↦ A n k * (p k / p n)) ∧
      ∑' n : ℕ, A n k * (p k / p n) ≤ C := by
    intro k
    have hfun : (fun n : ℕ ↦ A n k * (p k / p n)) =
        fun n : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) *
          (K (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) 1 *
            (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) :=
      funext fun n ↦ riemannSum_col_rewrite hK_hom n k
    rw [hfun, ← hCx]
    rcases hmono with ⟨hanti_x, _⟩ | ⟨hsplit_x, _, hdiag⟩
    · exact riemannSum_bound_of_antitoneOn (Nat.succ_le_succ (Nat.zero_le k)) hfx_nn hfx_int
        hanti_x
    · exact riemannSum_bound_of_isSplitMonotoneOnIoi (Nat.succ_le_succ (Nat.zero_le k)) hfx_nn
        hfx_int hsplit_x (by simp [hdiag 1 zero_lt_one])
  exact schur_test_l2 (A := A) (p := p) (b := fun k ↦ a (k + 1))
    hA_nn hp_pos hC_nn hrow hcol ha

/-- Corollary of Hardy–Littlewood–Pólya Theorem 318 for Taylor coefficient norms of functions in
the Hardy space $H^2$. -/
theorem hardy_littlewood_polya_thm318_hardySpace {K : ℝ → ℝ → ℝ} {C : ℝ}
    (hK_nn : ∀ x > 0, ∀ y > 0, 0 ≤ K x y)
    (hK_hom : ∀ t > 0, ∀ x > 0, ∀ y > 0, K (t * x) (t * y) = t⁻¹ * K x y)
    (hfx_int : IntegrableOn (fun x : ℝ ↦ K x 1 * x ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) volume)
    (hfy_int : IntegrableOn (fun y : ℝ ↦ K 1 y * y ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) volume)
    (hCx : ∫ x in Set.Ioi (0 : ℝ), K x 1 * x ^ (-(1 / 2 : ℝ)) = C)
    (hCy : ∫ y in Set.Ioi (0 : ℝ), K 1 y * y ^ (-(1 / 2 : ℝ)) = C)
    (hmono :
      (AntitoneOn (fun x : ℝ ↦ K x 1 * x ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) ∧
        AntitoneOn (fun y : ℝ ↦ K 1 y * y ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ))) ∨
      (IsSplitMonotoneOnIoi (fun x : ℝ ↦ K x 1 * x ^ (-(1 / 2 : ℝ))) ∧
        IsSplitMonotoneOnIoi (fun y : ℝ ↦ K 1 y * y ^ (-(1 / 2 : ℝ))) ∧
        ∀ x > 0, K x x = 0))
    (f : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) :
    (∀ n : ℕ, Summable (fun k : ℕ ↦ K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * ‖f.coeff k‖)) ∧
      Summable (fun n : ℕ ↦
        (∑' k : ℕ, K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * ‖f.coeff k‖) ^ 2) ∧
      ∑' n : ℕ, (∑' k : ℕ, K ((n + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * ‖f.coeff k‖) ^ 2 ≤
        C ^ 2 * ‖f‖ ^ 2 := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ‖f.coeff (k - 1)‖
  have ha_eq : ∀ k : ℕ, a (k + 1) = ‖f.coeff k‖ := fun k ↦ by simp [a]
  have ha_sum : Summable (fun k : ℕ ↦ (a (k + 1)) ^ 2) := by
    refine f.summable_norm_sq_mul.congr fun k ↦ ?_
    simp [ha_eq]
  have hthm := hardy_littlewood_polya_thm318 hK_nn hK_hom hfx_int hfy_int hCx hCy hmono ha_sum
  have hnorm : ‖f‖ ^ 2 = ∑' k : ℕ, (a (k + 1)) ^ 2 := by
    rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
    exact tsum_congr fun k ↦ by simp [ha_eq]
  refine ⟨fun n ↦ (hthm.1 n).congr fun k ↦ ?_, ?_, ?_⟩
  · rw [ha_eq, abs_of_nonneg (mul_nonneg (hK_nn _ (by positivity) _ (by positivity))
      (norm_nonneg _))]
  · simpa only [ha_eq] using hthm.2.1
  · rw [hnorm]
    simpa only [ha_eq] using hthm.2.2

/-! ### Section 2: Real Beta Function Identities -/

/-- The Euler Beta function $B(s, t) = \int_0^1 x^{s-1} (1 - x)^{t-1}\,dx$. -/
def realBeta (s t : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1)

/-- Definitional equality for `realBeta`. -/
theorem realBeta_def (s t : ℝ) :
    realBeta s t = ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1) := by rfl

/-- Gamma-function formula $B(s, t) = \Gamma(s)\Gamma(t)/\Gamma(s + t)$ for $s, t > 0$. -/
theorem realBeta_eq_gamma_div {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    realBeta s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) :=
  Real.betaIntegral_eq_gamma_div hs ht

/-- Positivity of $B(s, t)$ for $s, t > 0$. -/
theorem realBeta_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < realBeta s t := by
  rw [realBeta_eq_gamma_div hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))

/-- Symmetry $B(s, t) = B(t, s)$ for $s, t > 0$. -/
theorem realBeta_symm {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : realBeta s t = realBeta t s := by
  rw [realBeta_eq_gamma_div hs ht, realBeta_eq_gamma_div ht hs, mul_comm, add_comm]

/-- Integrability of $x \mapsto x^{s-1} / (1 + x)^{s + t}$ on $(0, \infty)$ for $s, t > 0$. -/
theorem integrableOn_rpow_div_one_add_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (1 + x) ^ (s + t)) (Set.Ioi (0 : ℝ)) volume := by
  refine (TauCeti.integrableOn_rpow_mul_one_add_rpow hs ht).congr_fun (fun x hx ↦ ?_)
    measurableSet_Ioi
  rw [Set.mem_Ioi] at hx
  dsimp only
  rw [Real.rpow_neg (by linarith), div_eq_mul_inv]

/-- Infinite-interval representation $B(s, t) = \int_0^\infty \frac{x^{s-1}}{(1 + x)^{s+t}}\,dx$
for $s, t > 0$. -/
theorem integral_Ioi_rpow_div_one_add_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) ^ (s + t) = realBeta s t := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) ^ (s + t) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) * (1 + x) ^ (-(s + t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [Real.rpow_neg (by linarith), div_eq_mul_inv]
  rw [h1, TauCeti.integral_rpow_mul_one_add_rpow hs ht,
    ← TauCeti.integral_rpow_mul_one_sub_rpow hs ht, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, realBeta_def]

/-! ### Section 3: Specialization to the Dirichlet Kernel -/

/-- The homogeneous degree-$-1$ kernel
$K_{\alpha,\beta}(x, y) = x^{(3-\beta)/2} y^{(\alpha-1)/2} (x + y)^{-(2 - (\beta - \alpha)/2)}$
governing the boundedness of $\mathcal{DH}_\mu : \mathcal{D}_\alpha \to \mathcal{D}_\beta$. -/
def dirichletKernel (α β x y : ℝ) : ℝ :=
  x ^ ((3 - β) / 2) * y ^ ((α - 1) / 2) / (x + y) ^ (2 - (β - α) / 2)

/-- Definitional equality for `dirichletKernel`. -/
theorem dirichletKernel_def (α β x y : ℝ) :
    dirichletKernel α β x y =
      x ^ ((3 - β) / 2) * y ^ ((α - 1) / 2) / (x + y) ^ (2 - (β - α) / 2) := by rfl

/-- Evaluation formula for `dirichletKernel`. -/
theorem dirichletKernel_apply (α β x y : ℝ) :
    dirichletKernel α β x y =
      x ^ ((3 - β) / 2) * y ^ ((α - 1) / 2) / (x + y) ^ (2 - (β - α) / 2) := by rfl

/-- Nonnegativity of `dirichletKernel` on $(0, \infty)^2$. -/
theorem dirichletKernel_nonneg (α β : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ dirichletKernel α β x y := by
  rw [dirichletKernel_apply]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _))
    (Real.rpow_nonneg (by linarith) _)

/-- Homogeneity of degree $-1$ for `dirichletKernel` on $(0, \infty)^2$. -/
theorem dirichletKernel_hom (α β : ℝ) {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    dirichletKernel α β (t * x) (t * y) = t⁻¹ * dirichletKernel α β x y := by
  rw [dirichletKernel_apply, dirichletKernel_apply, ← mul_add,
    Real.mul_rpow ht.le hx.le, Real.mul_rpow ht.le hy.le,
    Real.mul_rpow ht.le (by linarith : 0 ≤ x + y)]
  have hden : t ^ (2 - (β - α) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hpow : t ^ ((3 - β) / 2) * t ^ ((α - 1) / 2) / t ^ (2 - (β - α) / 2) = t⁻¹ := by
    rw [← Real.rpow_add ht, ← Real.rpow_sub ht]
    have hexp : (3 - β) / 2 + (α - 1) / 2 - (2 - (β - α) / 2) = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
  calc t ^ ((3 - β) / 2) * x ^ ((3 - β) / 2) * (t ^ ((α - 1) / 2) * y ^ ((α - 1) / 2)) /
        (t ^ (2 - (β - α) / 2) * (x + y) ^ (2 - (β - α) / 2))
      = (t ^ ((3 - β) / 2) * t ^ ((α - 1) / 2) / t ^ (2 - (β - α) / 2)) *
          (x ^ ((3 - β) / 2) * y ^ ((α - 1) / 2) / (x + y) ^ (2 - (β - α) / 2)) := by
        ring
    _ = t⁻¹ * (x ^ ((3 - β) / 2) * y ^ ((α - 1) / 2) / (x + y) ^ (2 - (β - α) / 2)) := by
        rw [hpow]

private lemma dirichletKernel_left_eq (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    dirichletKernel α β x 1 * x ^ (-(1 / 2 : ℝ)) =
      x ^ ((2 - β / 2) - 1) / (1 + x) ^ ((2 - β / 2) + α / 2) := by
  rw [dirichletKernel_apply, Real.one_rpow, mul_one, div_mul_eq_mul_div, ← Real.rpow_add hx,
    add_comm x 1]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

private lemma dirichletKernel_right_eq (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    dirichletKernel α β 1 y * y ^ (-(1 / 2 : ℝ)) =
      y ^ (α / 2 - 1) / (1 + y) ^ (α / 2 + (2 - β / 2)) := by
  rw [dirichletKernel_apply, Real.one_rpow, one_mul, div_mul_eq_mul_div, ← Real.rpow_add hy]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

private lemma strictAntiOn_rpow_div_one_add_rpow {p q : ℝ} (hp : p ≤ 0) (hq : 0 < q) :
    StrictAntiOn (fun x : ℝ ↦ x ^ p / (1 + x) ^ q) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  have hnum : y ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos hx hxy.le hp
  have hden : (1 + x) ^ q < (1 + y) ^ q :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hq
  have h1 : y ^ p / (1 + y) ^ q ≤ x ^ p / (1 + y) ^ q :=
    div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by linarith) _)
  have h2 : x ^ p / (1 + y) ^ q < x ^ p / (1 + x) ^ q :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos (by linarith) q) hden
  exact h1.trans_lt h2

/-- Strict monotonicity of $x \mapsto K_{\alpha,\beta}(x, 1) x^{-1/2}$ on $(0, \infty)$ for
$0 < \alpha \le 2$ and $2 \le \beta < 4$. -/
theorem strictAntiOn_dirichletKernel_left {α β : ℝ} (hα₀ : 0 < α) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4) :
    StrictAntiOn (fun x : ℝ ↦ dirichletKernel α β x 1 * x ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  rw [dirichletKernel_left_eq α β hx, dirichletKernel_left_eq α β hy]
  exact strictAntiOn_rpow_div_one_add_rpow (p := (2 - β / 2) - 1) (q := (2 - β / 2) + α / 2)
    (by linarith) (by linarith) hx hy hxy

/-- Strict monotonicity of $y \mapsto K_{\alpha,\beta}(1, y) y^{-1/2}$ on $(0, \infty)$ for
$0 < \alpha \le 2$ and $2 \le \beta < 4$. -/
theorem strictAntiOn_dirichletKernel_right {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₄ : β < 4) :
    StrictAntiOn (fun y : ℝ ↦ dirichletKernel α β 1 y * y ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  rw [dirichletKernel_right_eq α β hx, dirichletKernel_right_eq α β hy]
  exact strictAntiOn_rpow_div_one_add_rpow (p := α / 2 - 1) (q := α / 2 + (2 - β / 2))
    (by linarith) (by linarith) hx hy hxy

/-- Integrability of $x \mapsto K_{\alpha,\beta}(x, 1) x^{-1/2}$ on $(0, \infty)$ for
$0 < \alpha$ and $\beta < 4$. -/
theorem integrableOn_dirichletKernel_left {α β : ℝ} (hα₀ : 0 < α) (hβ₄ : β < 4) :
    IntegrableOn (fun x : ℝ ↦ dirichletKernel α β x 1 * x ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_rpow_div_one_add_rpow (s := 2 - β / 2) (t := α / 2)
    (by linarith) (by linarith)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  exact (dirichletKernel_left_eq α β hx).symm

/-- Integrability of $y \mapsto K_{\alpha,\beta}(1, y) y^{-1/2}$ on $(0, \infty)$ for
$0 < \alpha$ and $\beta < 4$. -/
theorem integrableOn_dirichletKernel_right {α β : ℝ} (hα₀ : 0 < α) (hβ₄ : β < 4) :
    IntegrableOn (fun y : ℝ ↦ dirichletKernel α β 1 y * y ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_rpow_div_one_add_rpow (s := α / 2) (t := 2 - β / 2)
    (by linarith) (by linarith)).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  exact (dirichletKernel_right_eq α β hy).symm

/-- Evaluation $\int_0^\infty K_{\alpha,\beta}(x, 1) x^{-1/2}\,dx = B(2 - \beta/2, \alpha/2)$. -/
theorem integral_dirichletKernel_left {α β : ℝ} (hα₀ : 0 < α) (hβ₄ : β < 4) :
    ∫ x in Set.Ioi (0 : ℝ), dirichletKernel α β x 1 * x ^ (-(1 / 2 : ℝ)) =
      realBeta (2 - β / 2) (α / 2) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ dirichletKernel_left_eq α β hx]
  exact integral_Ioi_rpow_div_one_add_rpow (by linarith) (by linarith)

/-- Evaluation $\int_0^\infty K_{\alpha,\beta}(1, y) y^{-1/2}\,dy = B(2 - \beta/2, \alpha/2)$. -/
theorem integral_dirichletKernel_right {α β : ℝ} (hα₀ : 0 < α) (hβ₄ : β < 4) :
    ∫ y in Set.Ioi (0 : ℝ), dirichletKernel α β 1 y * y ^ (-(1 / 2 : ℝ)) =
      realBeta (2 - β / 2) (α / 2) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ dirichletKernel_right_eq α β hy,
    integral_Ioi_rpow_div_one_add_rpow (by linarith) (by linarith)]
  exact realBeta_symm (by linarith) (by linarith)

/-- Quadratic $H^2$ bound for `dirichletKernel` for $0 < \alpha \le 2$ and $2 \le \beta < 4$. -/
theorem dirichletKernel_hardySpace_bound {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2)
    (hβ₂ : 2 ≤ β) (hβ₄ : β < 4) (f : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) :
    (∀ n : ℕ, Summable (fun k : ℕ ↦
      dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖)) ∧
    Summable (fun n : ℕ ↦
      (∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖) ^ 2) ∧
    ∑' n : ℕ, (∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖) ^ 2 ≤
      (realBeta (2 - β / 2) (α / 2)) ^ 2 * ‖f‖ ^ 2 := by
  have h := hardy_littlewood_polya_thm318_hardySpace
    (K := dirichletKernel α β) (C := realBeta (2 - β / 2) (α / 2))
    (fun _ hx _ hy ↦ dirichletKernel_nonneg α β hx hy)
    (fun _ ht _ hx _ hy ↦ dirichletKernel_hom α β ht hx hy)
    (integrableOn_dirichletKernel_left hα₀ hβ₄)
    (integrableOn_dirichletKernel_right hα₀ hβ₄)
    (integral_dirichletKernel_left hα₀ hβ₄)
    (integral_dirichletKernel_right hα₀ hβ₄)
    (Or.inl ⟨(strictAntiOn_dirichletKernel_left hα₀ hβ₂ hβ₄).antitoneOn,
      (strictAntiOn_dirichletKernel_right hα₀ hα₂ hβ₄).antitoneOn⟩)
    f
  simpa only [Nat.cast_add, Nat.cast_one] using h

end Papers.arxiv_2207_08368
