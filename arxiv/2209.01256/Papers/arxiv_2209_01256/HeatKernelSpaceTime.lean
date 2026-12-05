module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256 (v1),
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Space-Time Regularity and Weighted Integral Bounds for the Heat Kernel

Supporting joint space-time smoothness, derivative growth bounds, weighted `L¹` bounds, and
vanishing integral identities for `TauCeti.heatKernel` on `EuclideanSpace ℝ (Fin K)` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.contDiffOn_heatKernel_prod`: joint `C^∞` smoothness of
  `(t, x) ↦ TauCeti.heatKernel t x` on `(0, ∞) × ℝ^K`.
- `Papers.arxiv_2209_01256.exists_norm_iteratedFDeriv_heatKernel_prod_le`: local-in-time
  Gaussian derivative bounds on `iteratedFDeriv ℝ k` in the joint space-time variables.
- `Papers.arxiv_2209_01256.integrable_one_add_norm_pow_mul_exp_neg_sq`: integrability of
  polynomially weighted Gaussians.
- `Papers.arxiv_2209_01256.contDiffOn_iteratedDeriv_prod`,
  `Papers.arxiv_2209_01256.contDiffOn_iteratedFDeriv_heatKernel_prod`,
  `Papers.arxiv_2209_01256.continuous_iteratedDeriv_iteratedFDeriv_heatKernel`,
  `Papers.arxiv_2209_01256.continuous_iteratedDeriv_heatKernel`: continuity and joint
  smoothness of all mixed space-time derivatives of the heat kernel.
- Weighted `L¹` scaling bound (`∫ ‖∂ₜʲ Dₓᵐ K_s(y)‖ ‖y‖ dy ≤ C s^((1 - m - 2j) / 2)`):
  `Papers.arxiv_2209_01256.exists_integral_norm_iteratedDeriv_FDeriv_heatKernel_mul_norm_le`.
- `Papers.arxiv_2209_01256.integral_iteratedDeriv_iteratedFDeriv_heatKernel_eq_zero`,
  `Papers.arxiv_2209_01256.integral_iteratedDeriv_heatKernel_eq_zero`: vanishing spatial
  integrals for nontrivial mixed space-time derivatives of the heat kernel.
- `Papers.arxiv_2209_01256.heatConv`, `Papers.arxiv_2209_01256.contDiffOn_heatConv_prod`,
  `Papers.arxiv_2209_01256.iteratedFDeriv_heatConv`,
  `Papers.arxiv_2209_01256.iteratedDeriv_heatConv`,
  `Papers.arxiv_2209_01256.exists_deriv_fderiv_heatConv_le`: joint `C^∞` smoothness,
  differentiation under the integral sign, and `O(s⁻¹)` mixed time-space gradient blowup bounds
  for heat convolutions of globally `1`-Lipschitz functions.

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  auxiliary heat-kernel regularity and weighted moment estimates supporting the regularity analysis
  of the coordinatewise-maximum backward heat potential.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_01256

/-- Joint `C^∞` smoothness of `(t, x) ↦ TauCeti.heatKernel t x` on `(0, ∞) × ℝ^K`. -/
theorem contDiffOn_heatKernel_prod {K : ℕ} :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦ TauCeti.heatKernel q.1 q.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin K)
  have h1 : ContDiffOn ℝ ∞
      (fun q : ℝ × E ↦ (4 * Real.pi * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      (Set.Ioi 0 ×ˢ Set.univ) := by
    refine ContDiffOn.rpow_const_of_ne ?_ fun q hq ↦ ?_
    · exact contDiff_const.contDiffOn.mul (contDiff_fst.contDiffOn)
    · have hq0 : 0 < q.1 := Set.mem_Ioi.mp hq.1
      positivity
  have h2 : ContDiffOn ℝ ∞
      (fun q : ℝ × E ↦ Real.exp (-‖q.2‖ ^ 2 / (4 * q.1)))
      (Set.Ioi 0 ×ˢ Set.univ) := by
    refine ContDiffOn.exp ?_
    refine ContDiffOn.div ?_ (contDiff_const.mul contDiff_fst).contDiffOn fun q hq ↦ ?_
    · exact ((contDiff_norm_sq ℝ).comp contDiff_snd).neg.contDiffOn
    · have hq0 : 0 < q.1 := Set.mem_Ioi.mp hq.1
      positivity
  refine (h1.mul h2).congr fun q _ ↦ ?_
  rw [TauCeti.heatKernel_apply]

private lemma exists_norm_iteratedFDeriv_norm_sq_snd_le {K : ℕ} :
    ∃ C ≥ 0, ∀ (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin K)),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦ ‖q.2‖ ^ 2) p‖ ≤
        C * (1 + ‖p.2‖) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin K)
  let g : ℝ × E → ℝ := fun q ↦ ‖q.2‖ ^ 2
  let pre := (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ ℝ E) :
    (E →L[ℝ] ℝ) →L[ℝ] (ℝ × E →L[ℝ] ℝ))
  let L : ℝ × E →L[ℝ] (ℝ × E →L[ℝ] ℝ) :=
    (pre.comp (2 • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hf1 : ∀ q : ℝ × E, fderiv ℝ g q = L q := fun q ↦ by
    have h : HasFDerivAt g (L q) q := by
      have hg' : HasFDerivAt g ((2 • innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) q :=
        (hasStrictFDerivAt_norm_sq q.2).hasFDerivAt.comp q
          (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
      refine hg'.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [L, pre]
    exact h.fderiv
  have hf2 : ∀ q : ℝ × E, fderiv ℝ (fderiv ℝ g) q = L := fun q ↦ by
    rw [show fderiv ℝ g = L from funext hf1]
    exact L.fderiv
  refine ⟨max ‖L‖ 2, by positivity, fun k p ↦ ?_⟩
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖p.2‖ ^ 2 ≤ (1 + ‖p.2‖) ^ 2 := by nlinarith [norm_nonneg p.2]
    nlinarith [le_max_right ‖L‖ 2]
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hf1]
    have hL : ‖L p‖ ≤ ‖L‖ * ‖p.2‖ := by
      calc ‖L p‖ = ‖(pre.comp (2 • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))) p.2‖ := rfl
        _ ≤ ‖pre.comp (2 • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))‖ * ‖p.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * ‖p.2‖ := by
            gcongr
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ ?_
            simpa [L] using L.le_opNorm (0, v)
    have hp : ‖p.2‖ ≤ (1 + ‖p.2‖) ^ 2 := by nlinarith [norm_nonneg p.2]
    calc ‖L p‖ ≤ ‖L‖ * ‖p.2‖ := hL
      _ ≤ ‖L‖ * (1 + ‖p.2‖) ^ 2 := mul_le_mul_of_nonneg_left hp (norm_nonneg L)
      _ ≤ max ‖L‖ 2 * (1 + ‖p.2‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rcases k with _ | k
    · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hf2]
      have h1 : (1 : ℝ) ≤ (1 + ‖p.2‖) ^ 2 := by nlinarith [norm_nonneg p.2]
      calc ‖L‖ ≤ ‖L‖ * (1 + ‖p.2‖) ^ 2 := le_mul_of_one_le_right (norm_nonneg L) h1
        _ ≤ max ‖L‖ 2 * (1 + ‖p.2‖) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ (fderiv ℝ g) = fun _ ↦ L from funext hf2,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity

/-- Uniform-on-compact-time-intervals Gaussian derivative bound for the joint space-time heat
kernel `(s, w) ↦ TauCeti.heatKernel s w` on `[a, b] × ℝ^K` (`0 < a ≤ b`). -/
theorem exists_norm_iteratedFDeriv_heatKernel_prod_le {K : ℕ}
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) (k : ℕ) :
    ∃ C > 0, ∀ s ∈ Set.Icc a b, ∀ w : EuclideanSpace ℝ (Fin K),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦ TauCeti.heatKernel q.1 q.2)
          (s, w)‖ ≤
        C * (1 + ‖w‖) ^ (2 * k) * Real.exp (-‖w‖ ^ 2 / (4 * b)) := by
  let E := EuclideanSpace ℝ (Fin K)
  let V : Set (ℝ × E) := Set.Ioi 0 ×ˢ Set.univ
  have hV_open : IsOpen V := isOpen_Ioi.prod isOpen_univ
  have hV_uniq : UniqueDiffOn ℝ V := hV_open.uniqueDiffOn
  have hsub : ∀ s ∈ Set.Icc a b, ∀ w : E, (s, w) ∈ V := fun s hs _ ↦ ⟨ha.trans_le hs.1, mem_univ _⟩
  let c₁ : ℝ → ℝ := fun s ↦ (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let c₂ : ℝ → ℝ := fun s ↦ -(4 * s)⁻¹
  have hc₁ : ContDiffOn ℝ ∞ c₁ (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn.rpow_const_of_ne fun s hs ↦ by
      have hs0 : 0 < s := Set.mem_Ioi.mp hs
      change 4 * Real.pi * s ≠ 0
      positivity
  have hc₂ : ContDiffOn ℝ ∞ c₂ (Set.Ioi 0) :=
    ((contDiff_const.contDiffOn.mul contDiffOn_id).inv fun s hs ↦ by
      have hs0 : 0 < s := Set.mem_Ioi.mp hs
      change 4 * s ≠ 0
      positivity).neg
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hc_bdd : ∀ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f (Set.Ioi 0) → ∀ i : ℕ, ∃ M ≥ 0, ∀ s ∈ Set.Icc a b,
      ∀ w : E, ‖iteratedFDerivWithin ℝ i (fun q : ℝ × E ↦ f q.1) V (s, w)‖ ≤ M := by
    intro f hf i
    have hcont : ContinuousOn (fun s ↦ ‖iteratedFDerivWithin ℝ i f (Set.Ioi 0) s‖) (Set.Icc a b) :=
      ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_Ioi.uniqueDiffOn).mono fun (s : ℝ) (hs : s ∈ Set.Icc a b) ↦
          (ha.trans_le hs.1 : s ∈ Set.Ioi 0)).norm
    obtain ⟨M, hM⟩ := hcompact.bddAbove_image hcont
    refine ⟨max M 0, le_max_right _ _, fun s hs w ↦ ?_⟩
    have hs_mem : s ∈ Set.Ioi 0 := ha.trans_le hs.1
    have hle : ‖iteratedFDerivWithin ℝ i (f ∘ ContinuousLinearMap.fst ℝ ℝ E) V (s, w)‖ ≤
        ‖iteratedFDerivWithin ℝ i f (Set.Ioi 0) s‖ *
          (‖ContinuousLinearMap.fst ℝ ℝ E‖ ^ i) := by
      have hpre : ((ContinuousLinearMap.fst ℝ ℝ E) ⁻¹' Set.Ioi 0) = V := by
        ext ⟨r, z⟩; simp [V]
      have hV_pre : UniqueDiffOn ℝ ((ContinuousLinearMap.fst ℝ ℝ E) ⁻¹' Set.Ioi 0) :=
        hpre ▸ hV_uniq
      have hfd := (ContinuousLinearMap.fst ℝ ℝ E).iteratedFDerivWithin_comp_right hf
        isOpen_Ioi.uniqueDiffOn hV_pre (x := (s, w)) hs_mem
        (by exact_mod_cast le_top : (i : WithTop ℕ∞) ≤ ∞)
      rw [hpre] at hfd
      rw [hfd]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
      simp [Finset.prod_const]
    have hfst : ‖ContinuousLinearMap.fst ℝ ℝ E‖ ^ i ≤ 1 :=
      pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
          simpa using norm_fst_le p)
    calc ‖iteratedFDerivWithin ℝ i (fun q : ℝ × E ↦ f q.1) V (s, w)‖
        ≤ ‖iteratedFDerivWithin ℝ i f (Set.Ioi 0) s‖ *
            ‖ContinuousLinearMap.fst ℝ ℝ E‖ ^ i := hle
      _ ≤ ‖iteratedFDerivWithin ℝ i f (Set.Ioi 0) s‖ * 1 :=
          mul_le_mul_of_nonneg_left hfst (norm_nonneg _)
      _ = ‖iteratedFDerivWithin ℝ i f (Set.Ioi 0) s‖ := mul_one _
      _ ≤ M := hM (mem_image_of_mem _ hs)
      _ ≤ max M 0 := le_max_left _ _
  choose M₁ hM₁0 hM₁ using hc_bdd c₁ hc₁
  choose M₂ hM₂0 hM₂ using hc_bdd c₂ hc₂
  let qfun : ℝ × E → ℝ := fun q ↦ -(4 * q.1)⁻¹ * ‖q.2‖ ^ 2
  have hc₂V : ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ c₂ q.1) V :=
    ((contDiff_const.contDiffOn.mul contDiff_fst.contDiffOn).inv fun q hq ↦ by
      have hq0 : 0 < q.1 := Set.mem_Ioi.mp hq.1
      change 4 * q.1 ≠ 0
      positivity).neg
  have hc₁V : ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ c₁ q.1) V :=
    (contDiff_const.contDiffOn.mul contDiff_fst.contDiffOn).rpow_const_of_ne fun q hq ↦ by
      have hq0 : 0 < q.1 := Set.mem_Ioi.mp hq.1
      change 4 * Real.pi * q.1 ≠ 0
      positivity
  have hq_cd : ContDiffOn ℝ ∞ qfun V :=
    hc₂V.mul ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn
  obtain ⟨C_sq, hC_sq0, hC_sq⟩ := exists_norm_iteratedFDeriv_norm_sq_snd_le (K := K)
  have hq_bdd : ∀ j : ℕ, ∃ Cq ≥ 0, ∀ s ∈ Set.Icc a b, ∀ w : E,
      ‖iteratedFDerivWithin ℝ j qfun V (s, w)‖ ≤ Cq * (1 + ‖w‖) ^ 2 := by
    intro j
    refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M₂ i * C_sq,
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM₂0 i)) hC_sq0,
      fun s hs w ↦ ?_⟩
    have hmul := norm_iteratedFDerivWithin_mul_le hc₂V
      ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn hV_uniq (hsub s hs w)
      (n := j) (by exact_mod_cast le_top)
    refine hmul.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hM₂ i s hs w
    have h2 : ‖iteratedFDerivWithin ℝ (j - i) ((fun x : E ↦ ‖x‖ ^ 2) ∘ Prod.snd) V (s, w)‖ ≤
        C_sq * (1 + ‖w‖) ^ 2 := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hV_uniq
        (((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.of_le (by exact_mod_cast le_top))
        (hsub s hs w)]
      exact hC_sq (j - i) (s, w)
    have hM2_nn : 0 ≤ (j.choose i : ℝ) * M₂ i :=
      mul_nonneg (Nat.cast_nonneg _) (hM₂0 i)
    calc (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun q : ℝ × E ↦ c₂ q.1) V (s, w)‖ *
          ‖iteratedFDerivWithin ℝ (j - i) ((fun x : E ↦ ‖x‖ ^ 2) ∘ Prod.snd) V (s, w)‖
        ≤ (j.choose i : ℝ) * M₂ i * (C_sq * (1 + ‖w‖) ^ 2) := by gcongr
      _ = (j.choose i : ℝ) * M₂ i * C_sq * (1 + ‖w‖) ^ 2 := by ring
  choose Cq hCq0 hCq using hq_bdd
  let D₀ : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), Cq j
  have hD₀1 : 1 ≤ D₀ := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), Cq j := Finset.sum_nonneg fun j _ ↦ hCq0 j
    linarith
  have hD₀ : ∀ j ≤ k, ∀ s ∈ Set.Icc a b, ∀ w : E,
      ‖iteratedFDerivWithin ℝ j qfun V (s, w)‖ ≤ D₀ * (1 + ‖w‖) ^ 2 := by
    intro j hj s hs w
    have hle : Cq j ≤ D₀ := by
      have hterm : Cq j ≤ ∑ i ∈ Finset.range (k + 1), Cq i :=
        Finset.single_le_sum (fun i _ ↦ hCq0 i) (Finset.mem_range_succ_iff.mpr hj)
      linarith
    exact (hCq j s hs w).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hexp_bdd : ∀ j ≤ k, ∀ s ∈ Set.Icc a b, ∀ w : E,
      ‖iteratedFDerivWithin ℝ j (Real.exp ∘ qfun) V (s, w)‖ ≤
        (j.factorial : ℝ) * (D₀ ^ j * (1 + ‖w‖) ^ (2 * j)) * Real.exp (-‖w‖ ^ 2 / (4 * b)) := by
    intro j hj s hs w
    set D : ℝ := D₀ * (1 + ‖w‖) ^ 2
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hD₀1
      (one_le_pow₀ (by linarith [norm_nonneg w]))
    have hq_le : qfun (s, w) ≤ -‖w‖ ^ 2 / (4 * b) := by
      have hs0 : 0 < s := ha.trans_le hs.1
      have hdiv : ‖w‖ ^ 2 / (4 * b) ≤ ‖w‖ ^ 2 / (4 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
      calc qfun (s, w) = -(‖w‖ ^ 2 / (4 * s)) := by dsimp only [qfun]; ring
        _ ≤ -(‖w‖ ^ 2 / (4 * b)) := neg_le_neg hdiv
        _ = -‖w‖ ^ 2 / (4 * b) := by ring
    have hCexp : ∀ i, i ≤ j →
        ‖iteratedFDerivWithin ℝ i Real.exp Set.univ (qfun (s, w))‖ ≤
          Real.exp (-‖w‖ ^ 2 / (4 * b)) := fun i _ ↦ by
      have hiter' : deriv^[i] Real.exp = Real.exp := by
        induction i with
        | zero => rfl
        | succ m _ => simp [Function.iterate_succ_apply', Real.deriv_exp]
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_eq_iterate, hiter', Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hq_le
    have hDexp : ∀ i, 1 ≤ i → i ≤ j →
        ‖iteratedFDerivWithin ℝ i qfun V (s, w)‖ ≤ D ^ i := fun i hi1 hij ↦
      (hD₀ i (hij.trans hj) s hs w).trans (le_self_pow₀ hD1 (by omega))
    have hcomp := norm_iteratedFDerivWithin_comp_le Real.contDiff_exp.contDiffOn hq_cd (n := j)
      (by exact_mod_cast le_top) uniqueDiffOn_univ hV_uniq (mapsTo_univ _ _) (hsub s hs w)
      hCexp hDexp
    refine hcomp.trans_eq ?_
    simp only [D, mul_pow, ← pow_mul]
    ring
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i), ?_, fun s hs w ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ by
        have hM : 0 ≤ M₁ i := hM₁0 i
        have hD : 0 ≤ D₀ := by linarith
        positivity
    linarith
  · have hK_eq : (fun q : ℝ × E ↦ TauCeti.heatKernel q.1 q.2) =
        fun q ↦ c₁ q.1 * (Real.exp ∘ qfun) q := by
      ext q
      simp only [TauCeti.heatKernel_apply, Function.comp_apply, c₁, qfun]
      ring_nf
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hV_uniq
      ((contDiffOn_heatKernel_prod.contDiffAt (hV_open.mem_nhds (hsub s hs w))).of_le
        (by exact_mod_cast le_top))
      (hsub s hs w), hK_eq]
    have hmul := norm_iteratedFDerivWithin_mul_le hc₁V
      (Real.contDiff_exp.comp_contDiffOn hq_cd) hV_uniq (hsub s hs w) (n := k)
      (by exact_mod_cast le_top)
    refine hmul.trans ?_
    have hsum_le : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun q : ℝ × E ↦ c₁ q.1) V (s, w)‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (Real.exp ∘ qfun) V (s, w)‖ ≤
        ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i)) *
            ((1 + ‖w‖) ^ (2 * k) * Real.exp (-‖w‖ ^ 2 / (4 * b))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hA := hM₁ i s hs w
      have hB := hexp_bdd (k - i) (Nat.sub_le k i) s hs w
      have hP : (1 + ‖w‖) ^ (2 * (k - i)) ≤ (1 + ‖w‖) ^ (2 * k) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg w]) (by omega)
      have hnn1 : 0 ≤ (k.choose i : ℝ) * M₁ i := mul_nonneg (Nat.cast_nonneg _) (hM₁0 i)
      calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun q ↦ c₁ q.1) V (s, w)‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (Real.exp ∘ qfun) V (s, w)‖
          ≤ (k.choose i : ℝ) * M₁ i *
              (((k - i).factorial : ℝ) * (D₀ ^ (k - i) * (1 + ‖w‖) ^ (2 * (k - i))) *
                Real.exp (-‖w‖ ^ 2 / (4 * b))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) hB
              (norm_nonneg _) hnn1
        _ ≤ ((k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i)) *
              ((1 + ‖w‖) ^ (2 * k) * Real.exp (-‖w‖ ^ 2 / (4 * b))) := by
            have hD : 0 ≤ D₀ := by linarith
            rw [show (k.choose i : ℝ) * M₁ i * (((k - i).factorial : ℝ) *
                (D₀ ^ (k - i) * (1 + ‖w‖) ^ (2 * (k - i))) * Real.exp (-‖w‖ ^ 2 / (4 * b))) =
                ((k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i)) *
                  ((1 + ‖w‖) ^ (2 * (k - i)) * Real.exp (-‖w‖ ^ 2 / (4 * b))) by ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP
              (Real.exp_pos _).le) (by positivity)
    refine hsum_le.trans ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    have hsum_le1 : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i) ≤
        1 + ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * M₁ i * ((k - i).factorial : ℝ) * D₀ ^ (k - i) := by linarith
    gcongr

/-- Integrability of polynomially weighted Gaussians `(1 + ‖x₀ - z‖)^P * exp (-‖x₀ - z‖² / c)`
for `0 < c`. -/
theorem integrable_one_add_norm_pow_mul_exp_neg_sq {K : ℕ}
    {c : ℝ} (hc : 0 < c) (P : ℕ) (x₀ : EuclideanSpace ℝ (Fin K)) :
    Integrable fun z : EuclideanSpace ℝ (Fin K) ↦
      (1 + ‖x₀ - z‖) ^ P * Real.exp (-‖x₀ - z‖ ^ 2 / c) := by
  have hs : 0 < c / 2 := by positivity
  obtain ⟨C, -, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
    (E := EuclideanSpace ℝ (Fin K)) hs P
  have hint : Integrable fun w : EuclideanSpace ℝ (Fin K) ↦
      (1 + ‖w‖) ^ P * Real.exp (-‖w‖ ^ 2 / c) := by
    let d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) : ℝ)
    let M : ℝ := (4 * Real.pi * (c / 2)) ^ (d / 2)
    refine ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * (c / 2))).const_mul
      (M * C)).mono' (by fun_prop) (.of_forall fun w ↦ ?_)
    have hK : Real.exp (-‖w‖ ^ 2 / c) ≤ M * TauCeti.heatKernel (c / 2) w := by
      rw [TauCeti.heatKernel_apply, show 4 * (c / 2) = 2 * c by ring, ← mul_assoc,
        show M * (4 * Real.pi * (c / 2)) ^ (-d / 2) = 1 by
          dsimp only [M]
          rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero],
        one_mul]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ‖w‖ ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
      linarith [show -‖w‖ ^ 2 / (2 * c) = -(‖w‖ ^ 2 / c) / 2 by ring,
        show -‖w‖ ^ 2 / c = -(‖w‖ ^ 2 / c) by ring]
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖w‖) ^ P * Real.exp (-‖w‖ ^ 2 / c)
        ≤ (1 + ‖w‖) ^ P * (M * TauCeti.heatKernel (c / 2) w) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = M * ((1 + ‖w‖) ^ P * TauCeti.heatKernel (c / 2) w) := by ring
      _ ≤ M * (C * TauCeti.heatKernel (2 * (c / 2)) w) :=
          mul_le_mul_of_nonneg_left (hC w) (by positivity)
      _ = M * C * TauCeti.heatKernel (2 * (c / 2)) w := by ring
  exact hint.comp_sub_left x₀

/-- Any order `j` time derivative of a jointly `C^∞` map `G : (0, ∞) × ℝ^K → F` agrees on
`(0, ∞) × ℝ^K` with a jointly `C^∞` map `G_j`. -/
theorem contDiffOn_iteratedDeriv_prod {K : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :
    ∀ G : ℝ × EuclideanSpace ℝ (Fin K) → F,
      ContDiffOn ℝ ∞ G (Set.Ioi 0 ×ˢ Set.univ) →
      ∃ G_j : ℝ × EuclideanSpace ℝ (Fin K) → F,
        ContDiffOn ℝ ∞ G_j (Set.Ioi 0 ×ˢ Set.univ) ∧
          ∀ (s : ℝ), 0 < s → ∀ y : EuclideanSpace ℝ (Fin K),
            iteratedDeriv j (fun r ↦ G (r, y)) s = G_j (s, y) := by
  let E := EuclideanSpace ℝ (Fin K)
  let V : Set (ℝ × E) := Set.Ioi 0 ×ˢ Set.univ
  have hV : IsOpen V := isOpen_Ioi.prod isOpen_univ
  induction j with
  | zero =>
    intro G hG
    exact ⟨G, hG, fun _ _ _ ↦ rfl⟩
  | succ j ih =>
    intro G hG
    let G' : ℝ × E → F := fun p ↦ fderivWithin ℝ G V p (1, 0)
    have hG' : ContDiffOn ℝ ∞ G' V :=
      (hG.fderivWithin hV.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
    obtain ⟨Gj, hGj, hGj_eq⟩ := ih G' hG'
    refine ⟨Gj, hGj, fun s hs y ↦ ?_⟩
    have hderiv_eq : ∀ r ∈ Set.Ioi (0 : ℝ), deriv (fun r' ↦ G (r', y)) r = G' (r, y) := by
      intro r hr
      have hrV : (r, y) ∈ V := ⟨hr, mem_univ _⟩
      have hd : HasFDerivAt G (fderiv ℝ G (r, y)) (r, y) :=
        ((hG.contDiffAt (hV.mem_nhds hrV)).differentiableAt (by simp)).hasFDerivAt
      have hdc := hd.comp_hasDerivAt r
        (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r y))
      dsimp only [G']
      rw [fderivWithin_eq_fderiv (hV.uniqueDiffOn _ hrV)
        ((hG.contDiffAt (hV.mem_nhds hrV)).differentiableAt (by simp))]
      exact hdc.deriv
    have hev : deriv (fun r' ↦ G (r', y)) =ᶠ[𝓝 s] fun r' ↦ G' (r', y) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) hderiv_eq
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, hGj_eq s hs y]

/-- Joint `C^∞` smoothness of `(s, y) ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel s) y` on
`(0, ∞) × ℝ^K`. -/
theorem contDiffOn_iteratedFDeriv_heatKernel_prod {K : ℕ} (m : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel p.1) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin K)
  let V : Set (ℝ × E) := Set.Ioi 0 ×ˢ Set.univ
  have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ m (TauCeti.heatKernel (1 : ℝ) : E → ℝ)) :=
    (TauCeti.contDiff_heatKernel 1).iteratedFDeriv_right (by exact_mod_cast le_top)
  have hpow : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ p.1 ^ (-(Module.finrank ℝ E + m : ℝ) / 2)) V :=
    contDiff_fst.contDiffOn.rpow_const_of_ne fun p hp ↦ (Set.mem_Ioi.mp hp.1).ne'
  have hpow_neg : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ p.1 ^ (-1 / 2 : ℝ)) V :=
    contDiff_fst.contDiffOn.rpow_const_of_ne fun p hp ↦ (Set.mem_Ioi.mp hp.1).ne'
  have harg : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ p.1 ^ (-1 / 2 : ℝ) • p.2) V :=
    hpow_neg.smul contDiff_snd.contDiffOn
  have hsm : ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ p.1 ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
        iteratedFDeriv ℝ m (TauCeti.heatKernel (1 : ℝ) : E → ℝ) (p.1 ^ (-1 / 2 : ℝ) • p.2))
      V := hpow.smul (h1.comp_contDiffOn harg)
  change ContDiffOn ℝ ∞ _ V
  refine hsm.congr fun p hp ↦ ?_
  have hp0 : 0 < p.1 := Set.mem_Ioi.mp hp.1
  exact TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul hp0.le m p.2

/-- Spatial continuity of `y ↦ ∂ₜʲ Dₓᵐ K_s(y)` for every `s > 0`. -/
theorem continuous_iteratedDeriv_iteratedFDeriv_heatKernel {K : ℕ} (j m : ℕ)
    {s : ℝ} (hs : 0 < s) :
    Continuous fun y : EuclideanSpace ℝ (Fin K) ↦
      iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s := by
  obtain ⟨Gj, hGj, hGj_eq⟩ := contDiffOn_iteratedDeriv_prod (K := K) j _
    (contDiffOn_iteratedFDeriv_heatKernel_prod m)
  refine (hGj.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun y ↦ ⟨hs, mem_univ _⟩).congr fun y ↦ (hGj_eq s hs y).symm

/-- Spatial continuity of `y ↦ ∂ₜʲ K_s(y)` for every `s > 0`. -/
theorem continuous_iteratedDeriv_heatKernel {K : ℕ} (j : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun y : EuclideanSpace ℝ (Fin K) ↦
      iteratedDeriv j (fun r ↦ TauCeti.heatKernel r y) s := by
  obtain ⟨Gj, hGj, hGj_eq⟩ := contDiffOn_iteratedDeriv_prod (K := K) j _
    contDiffOn_heatKernel_prod
  refine (hGj.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun y ↦ ⟨hs, mem_univ _⟩).congr fun y ↦ (hGj_eq s hs y).symm

/-- Norm equivalence between `∂ₜʲ K_s(y)` and `∂ₜʲ Dₓ⁰ K_s(y)`. -/
theorem norm_iteratedDeriv_heatKernel_eq {K : ℕ} (j : ℕ) {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin K)) :
    ‖iteratedDeriv j (fun r ↦ TauCeti.heatKernel r y) s‖ =
      ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) y) s‖ := by
  let E := EuclideanSpace ℝ (Fin K)
  let e := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
  have heq : (fun r ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) y) =
      fun r ↦ e (TauCeti.heatKernel r y) := by
    ext r v
    simp [e, iteratedFDeriv_zero_apply]
  have hcd : ContDiffAt ℝ j (fun r ↦ TauCeti.heatKernel r y) s :=
    (contDiffOn_heatKernel_prod.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (s := Set.Ioi 0) fun r hr ↦ ⟨hr, mem_univ _⟩).contDiffAt
      (isOpen_Ioi.mem_nhds hs) |>.of_le (by exact_mod_cast le_top)
  rw [heq, show (fun r ↦ e (TauCeti.heatKernel r y)) = e.toContinuousLinearMap ∘
      (fun r ↦ TauCeti.heatKernel r y) from rfl,
    e.toContinuousLinearMap.iteratedDeriv_comp_left hcd le_rfl]
  change ‖iteratedDeriv j (fun r ↦ TauCeti.heatKernel r y) s‖ =
    ‖e (iteratedDeriv j (fun r ↦ TauCeti.heatKernel r y) s)‖
  rw [LinearIsometryEquiv.norm_map]

/-- Integrability of `y ↦ ‖∂ₜʲ Dₓᵐ K_s(y)‖ * (C + ‖y‖)` for every `s > 0` and `C : ℝ`. -/
theorem integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul {K : ℕ}
    (j m : ℕ) {s : ℝ} (hs : 0 < s) (C : ℝ) :
    Integrable fun y : EuclideanSpace ℝ (Fin K) ↦
      ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * (C + ‖y‖) := by
  let E := EuclideanSpace ℝ (Fin K)
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) j m
  have h0 := (integrable_one_add_norm_pow_mul_exp_neg_sq (K := K) (by positivity : 0 < 8 * s) 1
    0).const_mul ((|C| + 1) * (max C₁ 0 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2)))
  refine h0.mono' (((continuous_iteratedDeriv_iteratedFDeriv_heatKernel j m hs).norm.mul
    (continuous_const.add continuous_norm)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  have hCy : |C + ‖y‖| ≤ (|C| + 1) * (1 + ‖0 - y‖) ^ 1 := by
    rw [zero_sub, norm_neg, pow_one]
    have h1 : |C + ‖y‖| ≤ |C| + ‖y‖ := by
      simpa [Real.norm_of_nonneg (norm_nonneg y)] using abs_add_le C ‖y‖
    nlinarith [abs_nonneg C, norm_nonneg y]
  have hker := hC₁ s hs y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  calc ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * |C + ‖y‖|
      ≤ (max C₁ 0 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (8 * s))) * ((|C| + 1) * (1 + ‖0 - y‖) ^ 1) := by
        refine mul_le_mul (hker.trans ?_) hCy (abs_nonneg _) (by positivity)
        gcongr; exact le_max_left _ _
    _ = (|C| + 1) * (max C₁ 0 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2)) *
          ((1 + ‖0 - y‖) ^ 1 * Real.exp (-‖0 - y‖ ^ 2 / (8 * s))) := by
        simp only [zero_sub, norm_neg, pow_one]; ring

/-- Scale-invariant weighted `L¹` bound for mixed space-time derivatives of `TauCeti.heatKernel`:
`∫ ‖∂ₜʲ Dₓᵐ K_s(y)‖ ‖y‖ dy ≤ C s^((1 - m - 2j) / 2)`. -/
theorem exists_integral_norm_iteratedDeriv_FDeriv_heatKernel_mul_norm_le
    {K : ℕ} (j m : ℕ) :
    ∃ C > 0, ∀ s : ℝ, 0 < s →
      ∫ y : EuclideanSpace ℝ (Fin K),
        ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * ‖y‖ ≤
        C * s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) := by
  let E := EuclideanSpace ℝ (Fin K)
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) j m
  obtain ⟨C₂, hC₂0, hC₂⟩ := TauCeti.exists_norm_rpow_mul_heatKernel_le (E := E) (α := 1) zero_le_one
  let C : ℝ := max C₁ 1 * (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * C₂ * 2 ^ ((1 : ℝ) / 2)
  refine ⟨C, by positivity, fun s hs ↦ ?_⟩
  have hint_rhs : Integrable fun y : E ↦
      C * s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) * TauCeti.heatKernel (4 * s) y :=
    (TauCeti.integrable_heatKernel (by positivity)).const_mul _
  have hmono : ∀ y : E,
      ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * ‖y‖ ≤
        C * s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) * TauCeti.heatKernel (4 * s) y := by
    intro y
    have hexp_eq : Real.exp (-‖y‖ ^ 2 / (8 * s)) =
        (8 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (2 * s) y := by
      rw [TauCeti.heatKernel_apply, show 4 * Real.pi * (2 * s) = 8 * Real.pi * s by ring,
        show -‖y‖ ^ 2 / (4 * (2 * s)) = -‖y‖ ^ 2 / (8 * s) by ring, ← mul_assoc,
        show -(Module.finrank ℝ E : ℝ) / 2 = -((Module.finrank ℝ E : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity), mul_inv_cancel₀ (by positivity), one_mul]
    have hnorm1 : ‖y‖ * TauCeti.heatKernel (2 * s) y ≤
        C₂ * (2 * s) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (4 * s) y := by
      simpa [Real.rpow_one, show 2 * (2 * s) = 4 * s by ring] using hC₂ (2 * s) (by positivity) y
    have hpow : s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
        s ^ ((Module.finrank ℝ E : ℝ) / 2) * s ^ ((1 : ℝ) / 2) =
        s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    have hmul_rpow1 : (8 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) =
        (8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * s ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      Real.mul_rpow (by positivity) hs.le
    have hmul_rpow2 : (2 * s) ^ ((1 : ℝ) / 2) = 2 ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) :=
      Real.mul_rpow zero_le_two hs.le
    calc ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * ‖y‖
        ≤ (max C₁ 1 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
            Real.exp (-‖y‖ ^ 2 / (8 * s))) * ‖y‖ := by
          gcongr
          exact (hC₁ s hs y).trans (by gcongr; exact le_max_left _ _)
      _ = max C₁ 1 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
            (8 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (‖y‖ * TauCeti.heatKernel (2 * s) y) := by
          rw [hexp_eq]; ring
      _ ≤ max C₁ 1 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
            (8 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (C₂ * (2 * s) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (4 * s) y) := by
          gcongr
      _ = C * s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) * TauCeti.heatKernel (4 * s) y := by
          rw [hmul_rpow1, hmul_rpow2]
          calc max C₁ 1 * s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
                ((8 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
                  s ^ ((Module.finrank ℝ E : ℝ) / 2)) *
                (C₂ * (2 ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2)) * TauCeti.heatKernel (4 * s) y)
              = C * (s ^ (-(Module.finrank ℝ E + m + 2 * j : ℝ) / 2) *
                  s ^ ((Module.finrank ℝ E : ℝ) / 2) * s ^ ((1 : ℝ) / 2)) *
                  TauCeti.heatKernel (4 * s) y := by dsimp only [C]; ring
            _ = _ := by rw [hpow]
  calc ∫ y : E, ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * ‖y‖
      ≤ ∫ y : E, C * s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) * TauCeti.heatKernel (4 * s) y :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hint_rhs (.of_forall hmono)
    _ = C * s ^ ((1 - (m : ℝ) - 2 * (j : ℝ)) / 2) := by
        rw [integral_const_mul, TauCeti.integral_heatKernel (by positivity), mul_one]

private lemma norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_interval {K : ℕ}
    (j m : ℕ) {a b C : ℝ} (ha : 0 < a)
    (hC : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin K),
      ‖iteratedDeriv j (fun s ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel s) x) t‖ ≤
        C * t ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / (8 * t)))
    {u : ℝ} (hu : u ∈ Set.Ioo a b) (y : EuclideanSpace ℝ (Fin K)) :
    ‖iteratedDeriv j (fun v ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) u‖ ≤
      max C 0 * a ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2) *
        Real.exp (-‖y‖ ^ 2 / (8 * b)) := by
  have hu0 : 0 < u := ha.trans hu.1
  have hexp_neg :
      -(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2 ≤ 0 := by
    have hpos : 0 ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) := by
      positivity
    linarith
  have hp1 :
      u ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2) ≤
        a ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos ha hu.1.le hexp_neg
  have hexp : Real.exp (-‖y‖ ^ 2 / (8 * u)) ≤ Real.exp (-‖y‖ ^ 2 / (8 * b)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hu.2])
  have h1 :
      C * u ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2) ≤
        max C 0 * a ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) + m + 2 * j : ℝ) / 2) :=
    mul_le_mul (le_max_left _ _) hp1 (Real.rpow_nonneg hu0.le _) (le_max_right _ _)
  exact ((hC u hu0 y).trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Vanishing spatial integral `∫ ∂ₜʲ Dₓᵐ K_s(y) dy = 0` whenever `j ≠ 0 ∨ m ≠ 0`. -/
theorem integral_iteratedDeriv_iteratedFDeriv_heatKernel_eq_zero {K : ℕ}
    {j m : ℕ} (hjm : j ≠ 0 ∨ m ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∫ y : EuclideanSpace ℝ (Fin K),
      iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s = 0 := by
  let E := EuclideanSpace ℝ (Fin K)
  have hinter : ∀ k : ℕ, ∀ r > 0,
      iteratedDeriv k (fun u ↦ ∫ y : E, iteratedFDeriv ℝ m (TauCeti.heatKernel u) y) r =
        ∫ y : E, iteratedDeriv k (fun u ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel u) y) r := by
    intro k
    induction k with
    | zero => intro r _; rfl
    | succ k ih =>
      intro r hr
      let a := r / 2
      let b := 2 * r
      have ha : 0 < a := by dsimp only [a]; positivity
      have ha_lt : a < r := half_lt_self hr
      have hb_gt : r < b := lt_two_mul_self hr
      have hab : Set.Ioo a b ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩
      obtain ⟨C₁, hC₁⟩ :=
        TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) (k + 1) m
      let bound : E → ℝ := fun y ↦
        max C₁ 0 * a ^ (-(Module.finrank ℝ E + m + 2 * (k + 1) : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (8 * b))
      have hb_int : Integrable bound volume :=
        (integrable_one_add_norm_pow_mul_exp_neg_sq (K := K) (by positivity : 0 < 8 * b) 0
          0).const_mul (max C₁ 0 * a ^ (-(Module.finrank ℝ E + m + 2 * (k + 1) : ℝ) / 2))
          |>.congr (.of_forall fun y ↦ by simp [bound])
      have hmeas (u : ℝ) (hu : u ∈ Set.Ioo a b) :
          AEStronglyMeasurable (fun y : E ↦
            iteratedDeriv k (fun v ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) u) volume :=
        (continuous_iteratedDeriv_iteratedFDeriv_heatKernel k m
          (ha.trans hu.1)).aestronglyMeasurable
      have hint0 : Integrable (fun y : E ↦
          iteratedDeriv k (fun v ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) r) volume := by
        have h := (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul k m hr 1).mono'
          (hmeas r ⟨ha_lt, hb_gt⟩) (.of_forall fun y ↦ ?_)
        · exact h
        · have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
          exact le_mul_of_one_le_right (norm_nonneg _) hy
      have hmeas' : AEStronglyMeasurable (fun y : E ↦
          iteratedDeriv (k + 1) (fun v ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) r) volume :=
        (continuous_iteratedDeriv_iteratedFDeriv_heatKernel (k + 1) m hr).aestronglyMeasurable
      have hbd : ∀ᵐ y : E ∂volume, ∀ u ∈ Set.Ioo a b,
          ‖iteratedDeriv (k + 1) (fun v ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) u‖ ≤
            bound y := by
        refine .of_forall fun y u hu ↦ ?_
        dsimp only [bound]
        simpa [E, Nat.cast_add, Nat.cast_one] using
          norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_interval (k + 1) m ha (C := C₁)
            (fun t ht x ↦ by
              simpa [E, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
                hC₁ t ht x) hu y
      have hdiff : ∀ᵐ y : E ∂volume, ∀ u ∈ Set.Ioo a b,
          HasDerivAt (fun v ↦ iteratedDeriv k
              (fun w ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel w) y) v)
            (iteratedDeriv (k + 1)
              (fun w ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel w) y) u) u := by
        refine .of_forall fun y u hu ↦ ?_
        obtain ⟨Gj, hGj, hGj_eq⟩ := contDiffOn_iteratedDeriv_prod (K := K) k _
          (contDiffOn_iteratedFDeriv_heatKernel_prod m)
        have hu0 : 0 < u := ha.trans hu.1
        have huV : (u, y) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) := ⟨hu0, mem_univ _⟩
        have hcd_u : DifferentiableAt ℝ (fun v ↦ Gj (v, y)) u :=
          ((hGj.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds huV)).comp u
            (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
        have heq_u : (fun v ↦ iteratedDeriv k
            (fun w ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel w) y) v) =ᶠ[𝓝 u] fun v ↦ Gj (v, y) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu0) fun v hv ↦ hGj_eq v hv y
        have hda : DifferentiableAt ℝ (fun v ↦ iteratedDeriv k
            (fun w ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel w) y) v) u :=
          hcd_u.congr_of_eventuallyEq heq_u
        rw [iteratedDeriv_succ]
        exact hda.hasDerivAt
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hab
        (Filter.eventually_of_mem hab hmeas) hint0 hmeas' hbd hb_int hdiff).2
      have hev : (fun u ↦ iteratedDeriv k (fun v ↦ ∫ y : E,
          iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) u) =ᶠ[𝓝 r]
          fun u ↦ ∫ y : E, iteratedDeriv k
            (fun v ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel v) y) u :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu ↦ ih u hu
      rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
  rw [← hinter j s hs]
  rcases hjm with hj | hm
  · by_cases hm0 : m = 0
    · subst hm0
      let e := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
      have hconst : (fun u ↦ ∫ y : E, iteratedFDeriv ℝ 0 (TauCeti.heatKernel u) y) =ᶠ[𝓝 s]
          fun _ ↦ e 1 := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ ?_
        have heq : (fun y : E ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel u) y) =
            fun y ↦ e.toContinuousLinearMap (TauCeti.heatKernel u y) := by
          ext y v; simp [e, iteratedFDeriv_zero_apply]
        rw [heq, e.toContinuousLinearMap.integral_comp_comm (TauCeti.integrable_heatKernel hu),
          TauCeti.integral_heatKernel hu]
        rfl
      rw [hconst.iteratedDeriv_eq, iteratedDeriv_const]; simp [hj]
    · have hconst : (fun u ↦ ∫ y : E, iteratedFDeriv ℝ m (TauCeti.heatKernel u) y) =ᶠ[𝓝 s]
          fun _ ↦ (0 : E [×m]→L[ℝ] ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦
          TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hu hm0
      rw [hconst.iteratedDeriv_eq, iteratedDeriv_const]; simp [hj]
  · obtain rfl | hj0 := eq_or_ne j 0
    · exact TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hs hm
    · have hconst : (fun u ↦ ∫ y : E, iteratedFDeriv ℝ m (TauCeti.heatKernel u) y) =ᶠ[𝓝 s]
          fun _ ↦ (0 : E [×m]→L[ℝ] ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦
          TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hu hm
      rw [hconst.iteratedDeriv_eq, iteratedDeriv_const]; simp [hj0]

/-- Vanishing spatial integral `∫ ∂ₜʲ K_s(y) dy = 0` for every `j ≠ 0` and `s > 0`. -/
theorem integral_iteratedDeriv_heatKernel_eq_zero {K : ℕ} {j : ℕ} (hj : j ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    ∫ y : EuclideanSpace ℝ (Fin K), iteratedDeriv j (fun r ↦ TauCeti.heatKernel r y) s = 0 := by
  let E := EuclideanSpace ℝ (Fin K)
  have h := congrArg (fun L : E [×0]→L[ℝ] ℝ ↦ L (default : Fin 0 → E))
    (integral_iteratedDeriv_iteratedFDeriv_heatKernel_eq_zero (K := K)
      (j := j) (m := 0) (Or.inl hj) hs)
  rw [zero_apply] at h
  have hint : Integrable (fun y : E ↦
      iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) y) s) volume := by
    have hm : AEStronglyMeasurable (fun y : E ↦
        iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) y) s) volume :=
      (continuous_iteratedDeriv_iteratedFDeriv_heatKernel (K := K) j 0 hs).aestronglyMeasurable
    exact (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul (K := K) j 0 hs 1).mono' hm
      (.of_forall fun y ↦ le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg y]))
  rw [ContinuousMultilinearMap.integral_apply hint] at h
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans h
  let app : (E [×0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) ℝ default
  have hcd : ContDiffAt ℝ j (fun r ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) y) s :=
    ((contDiffOn_iteratedFDeriv_heatKernel_prod 0).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
      (s := Set.Ioi 0) fun r hr ↦ ⟨hr, mem_univ _⟩).contDiffAt (isOpen_Ioi.mem_nhds hs)
      |>.of_le (by exact_mod_cast le_top)
  have heq : app ∘ (fun r ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel r) y) =
      fun r ↦ TauCeti.heatKernel r y := by
    ext r; simp [app, iteratedFDeriv_zero_apply]
  have happ := app.iteratedDeriv_comp_left hcd le_rfl
  rw [heq] at happ
  change _ = app _
  exact happ

/-- Heat-kernel convolution `(s, x) ↦ ∫ y, TauCeti.heatKernel s y * g (x - y)`. -/
@[expose] def heatConv {K : ℕ} (g : EuclideanSpace ℝ (Fin K) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin K), TauCeti.heatKernel s y * g (x - y)

/-- Defining integral formula for `heatConv`. -/
theorem heatConv_apply {K : ℕ} (g : EuclideanSpace ℝ (Fin K) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatConv g s x = ∫ y : EuclideanSpace ℝ (Fin K), TauCeti.heatKernel s y * g (x - y) :=
  rfl

private lemma continuous_of_one_lip {K : ℕ} {g : EuclideanSpace ℝ (Fin K) → ℝ}
    (hg : ∀ x z, |g x - g z| ≤ ‖x - z‖) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
  rw [dist_eq_norm] at hz
  rw [Real.dist_eq]
  exact (hg z x).trans_lt hz

private lemma abs_le_of_one_lip {K : ℕ} {g : EuclideanSpace ℝ (Fin K) → ℝ}
    (hg : ∀ x z, |g x - g z| ≤ ‖x - z‖) (z : EuclideanSpace ℝ (Fin K)) :
    |g z| ≤ |g 0| + ‖z‖ := by
  have h1 := hg z 0
  rw [sub_zero] at h1
  have htri : |g z| ≤ |g z - g 0| + |g 0| := by
    simpa only [sub_add_cancel] using abs_add_le (g z - g 0) (g 0)
  linarith

/-- Spatial integrability of `y ↦ g (x - y) • ∂ₜʲ Dₓᵐ K_s(y)` for any globally `1`-Lipschitz
`g`. -/
theorem integrable_lip_smul_iteratedDeriv_heatKernel {K : ℕ}
    {g : EuclideanSpace ℝ (Fin K) → ℝ} (hg : ∀ x z, |g x - g z| ≤ ‖x - z‖)
    (j m : ℕ) {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin K)) :
    Integrable fun y : EuclideanSpace ℝ (Fin K) ↦
      g (x - y) • iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s := by
  refine (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul j m hs (|g 0| + ‖x‖)).mono'
    ((((continuous_of_one_lip hg).comp (continuous_const.sub continuous_id)).smul
      (continuous_iteratedDeriv_iteratedFDeriv_heatKernel j m hs)).aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hxy : |g (x - y)| ≤ |g 0| + ‖x‖ + ‖y‖ := by
    have h1 := abs_le_of_one_lip hg (x - y)
    have h2 := norm_sub_le x y
    linarith
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

private lemma heatConv_eq_sub {K : ℕ} (g : EuclideanSpace ℝ (Fin K) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatConv g s x =
      ∫ z : EuclideanSpace ℝ (Fin K), TauCeti.heatKernel s (x - z) * g z := by
  rw [heatConv, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [sub_sub_cancel]

private lemma iteratedFDeriv_heatKernel_prod_sub {K : ℕ}
    {g : EuclideanSpace ℝ (Fin K) → ℝ} (z : EuclideanSpace ℝ (Fin K))
    {q : ℝ × EuclideanSpace ℝ (Fin K)} (hq : 0 < q.1) (i : ℕ) :
    iteratedFDeriv ℝ i (fun r : ℝ × EuclideanSpace ℝ (Fin K) ↦
        TauCeti.heatKernel r.1 (r.2 - z) * g z) q =
      g z • iteratedFDeriv ℝ i (fun r : ℝ × EuclideanSpace ℝ (Fin K) ↦
        TauCeti.heatKernel r.1 r.2) (q.1, q.2 - z) := by
  let E := EuclideanSpace ℝ (Fin K)
  let Kprod : ℝ × E → ℝ := fun r' ↦ TauCeti.heatKernel r'.1 r'.2
  have hF_eq : (fun r : ℝ × E ↦ TauCeti.heatKernel r.1 (r.2 - z) * g z) =
      fun r ↦ g z • TauCeti.heatKernel r.1 (r.2 - z) := funext fun r ↦ mul_comm _ _
  have hs_sm : ContDiffAt ℝ i (fun r : ℝ × E ↦ TauCeti.heatKernel r.1 (r.2 - z)) q := by
    have hsub : ContDiff ℝ ∞ (fun r : ℝ × E ↦ (r.1, r.2 - z)) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
    exact ((contDiffOn_heatKernel_prod.comp hsub.contDiffOn
      (s := Set.Ioi 0 ×ˢ Set.univ) fun r hr ↦ ⟨hr.1, mem_univ _⟩).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)).of_le (by exact_mod_cast le_top)
  have h_add : (fun r : ℝ × E ↦ TauCeti.heatKernel r.1 (r.2 - z)) =
      fun r ↦ Kprod (r + ((0 : ℝ), -z)) :=
    funext fun r ↦ by simp [Kprod, sub_eq_add_neg]
  rw [hF_eq, iteratedFDeriv_const_smul_apply' hs_sm, h_add, iteratedFDeriv_comp_add_right]
  rw [show q + ((0 : ℝ), -z) = (q.1, q.2 - z) from Prod.ext (add_zero _) (by simp [sub_eq_add_neg])]

/-- Joint `C^∞` smoothness on `(0, ∞) × ℝ^K` of `(s, x) ↦ heatConv g s x` for any globally
`1`-Lipschitz `g`. -/
theorem contDiffOn_heatConv_prod {K : ℕ} {g : EuclideanSpace ℝ (Fin K) → ℝ}
    (hg : ∀ x z, |g x - g z| ≤ ‖x - z‖) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ heatConv g p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin K)
  rw [contDiffOn_iff_forall_nat_le]
  intro m _ p₀ hp₀
  set a := p₀.1 / 2
  set b := 2 * p₀.1
  have hp0 : 0 < p₀.1 := Set.mem_Ioi.mp hp₀.1
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  let U : Set (ℝ × E) := Set.Ioo a b ×ˢ Metric.ball p₀.2 1
  have hU_open : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  have hp₀U : p₀ ∈ U := ⟨⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩,
    Metric.mem_ball_self zero_lt_one⟩
  have hUV : U ⊆ Set.Ioi 0 ×ˢ Set.univ := fun q hq ↦ ⟨ha.trans hq.1.1, mem_univ _⟩
  let F : ℝ × E → E → ℝ := fun q z ↦ TauCeti.heatKernel q.1 (q.2 - z) * g z
  let p_ser : ℝ × E → E → FormalMultilinearSeries ℝ (ℝ × E) ℝ :=
    fun q z i ↦ iteratedFDeriv ℝ i (fun r : ℝ × E ↦ F r z) q
  choose C_ker hC_ker0 hC_ker using fun i ↦
    exists_norm_iteratedFDeriv_heatKernel_prod_le (K := K) ha hab i
  let bound : ℕ → E → ℝ := fun i z ↦
    C_ker i * (2 : ℝ) ^ (2 * i) * (|g 0| + ‖p₀.2‖ + 1) * Real.exp (1 / (4 * b)) *
      ((1 + ‖p₀.2 - z‖) ^ (2 * i + 1) * Real.exp (-‖p₀.2 - z‖ ^ 2 / (8 * b)))
  have hF_meas : ∀ q ∈ U, ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) →
      AEStronglyMeasurable (p_ser q · i) volume := by
    intro q hq i _
    have hq1 : 0 < q.1 := Set.mem_Ioi.mp (hUV hq).1
    have hcont : Continuous fun z : E ↦ p_ser q z i := by
      have hpeq : (fun z : E ↦ p_ser q z i) = fun z ↦
          g z • iteratedFDeriv ℝ i (fun r : ℝ × E ↦ TauCeti.heatKernel r.1 r.2) (q.1, q.2 - z) :=
        funext fun z ↦ iteratedFDeriv_heatKernel_prod_sub z hq1 i
      rw [hpeq]
      refine (continuous_of_one_lip hg).smul ?_
      have hc := ((contDiffOn_heatKernel_prod (K := K)).of_le
        (by exact_mod_cast le_top : (i : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
        le_rfl (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn
      have hcont_at : Continuous fun z : E ↦
          iteratedFDerivWithin ℝ i (fun r : ℝ × E ↦ TauCeti.heatKernel r.1 r.2)
            (Set.Ioi 0 ×ˢ Set.univ) (q.1, q.2 - z) :=
        hc.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          fun z ↦ ⟨hq1, mem_univ _⟩
      refine hcont_at.congr fun z ↦ ?_
      have hqz : (q.1, q.2 - z) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) := ⟨hq1, mem_univ _⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn
        (((contDiffOn_heatKernel_prod (K := K)).contDiffAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds hqz)).of_le (by exact_mod_cast le_top)) hqz]
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ q ∈ U, ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) →
      ‖p_ser q z i‖ ≤ bound i z := by
    refine .of_forall fun z q hq i _ ↦ ?_
    have hq1 : 0 < q.1 := Set.mem_Ioi.mp (hUV hq).1
    dsimp only [p_ser]
    rw [iteratedFDeriv_heatKernel_prod_sub z hq1, norm_smul, Real.norm_eq_abs]
    have hq_dist : ‖q.2 - p₀.2‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hq.2
    have hmax_le : |g z| ≤ (|g 0| + ‖p₀.2‖ + 1) * (1 + ‖p₀.2 - z‖) := by
      have hz1 : |g z| ≤ |g 0| + ‖z‖ := abs_le_of_one_lip hg z
      have hz2 : ‖z‖ ≤ ‖p₀.2‖ + ‖p₀.2 - z‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le p₀.2 (p₀.2 - z)
      have hz3 : |g 0| + ‖p₀.2‖ + ‖p₀.2 - z‖ ≤ (|g 0| + ‖p₀.2‖ + 1) * (1 + ‖p₀.2 - z‖) := by
        nlinarith [abs_nonneg (g 0), norm_nonneg p₀.2, norm_nonneg (p₀.2 - z)]
      linarith
    have hnorm_w : 1 + ‖q.2 - z‖ ≤ 2 * (1 + ‖p₀.2 - z‖) := by
      have htri : ‖q.2 - z‖ ≤ ‖q.2 - p₀.2‖ + ‖p₀.2 - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [norm_nonneg (p₀.2 - z)]
    have hexp_w : Real.exp (-‖q.2 - z‖ ^ 2 / (4 * b)) ≤
        Real.exp (1 / (4 * b)) * Real.exp (-‖p₀.2 - z‖ ^ 2 / (8 * b)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htri' : ‖p₀.2 - z‖ ≤ ‖q.2 - z‖ + ‖q.2 - p₀.2‖ := by
        rw [norm_sub_rev q.2 p₀.2, add_comm]
        exact norm_sub_le_norm_sub_add_norm_sub p₀.2 q.2 z
      have hsq : ‖p₀.2 - z‖ ^ 2 ≤ 2 * ‖q.2 - z‖ ^ 2 + 2 * ‖q.2 - p₀.2‖ ^ 2 := by
        nlinarith [sq_nonneg (‖q.2 - z‖ - ‖q.2 - p₀.2‖), norm_nonneg (p₀.2 - z)]
      have hsq1 : ‖q.2 - p₀.2‖ ^ 2 ≤ 1 := by nlinarith [hq_dist, norm_nonneg (q.2 - p₀.2)]
      have hb0 : 0 < b := by dsimp only [b]; positivity
      have hdiff : 1 / (4 * b) + -‖p₀.2 - z‖ ^ 2 / (8 * b) - -‖q.2 - z‖ ^ 2 / (4 * b) =
          (2 * ‖q.2 - z‖ ^ 2 + 2 - ‖p₀.2 - z‖ ^ 2) / (8 * b) := by
        field_simp; ring
      exact sub_nonneg.mp (hdiff ▸ div_nonneg (by linarith) (by positivity))
    have hker := hC_ker i q.1 ⟨hq.1.1.le, hq.1.2.le⟩ (q.2 - z)
    have hstep1 : C_ker i * (1 + ‖q.2 - z‖) ^ (2 * i) ≤
        C_ker i * (2 * (1 + ‖p₀.2 - z‖)) ^ (2 * i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_w _) (hC_ker0 i).le
    have hstep2 : C_ker i * (1 + ‖q.2 - z‖) ^ (2 * i) * Real.exp (-‖q.2 - z‖ ^ 2 / (4 * b)) ≤
        C_ker i * (2 * (1 + ‖p₀.2 - z‖)) ^ (2 * i) *
          (Real.exp (1 / (4 * b)) * Real.exp (-‖p₀.2 - z‖ ^ 2 / (8 * b))) :=
      mul_le_mul hstep1 hexp_w (Real.exp_pos _).le (by have := hC_ker0 i; positivity)
    calc |g z| *
          ‖iteratedFDeriv ℝ i (fun r : ℝ × E ↦ TauCeti.heatKernel r.1 r.2) (q.1, q.2 - z)‖
        ≤ ((|g 0| + ‖p₀.2‖ + 1) * (1 + ‖p₀.2 - z‖)) *
            (C_ker i * (1 + ‖q.2 - z‖) ^ (2 * i) * Real.exp (-‖q.2 - z‖ ^ 2 / (4 * b))) :=
          mul_le_mul hmax_le hker (norm_nonneg _) (by positivity)
      _ ≤ ((|g 0| + ‖p₀.2‖ + 1) * (1 + ‖p₀.2 - z‖)) *
            (C_ker i * (2 * (1 + ‖p₀.2 - z‖)) ^ (2 * i) *
              (Real.exp (1 / (4 * b)) * Real.exp (-‖p₀.2 - z‖ ^ 2 / (8 * b)))) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = bound i z := by
          simp only [bound, mul_pow]
          rw [pow_succ]
          ring
  have hbound_int : ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) → Integrable (bound i) volume := fun i _ ↦
    (integrable_one_add_norm_pow_mul_exp_neg_sq (by dsimp only [b]; positivity) (2 * i + 1)
      p₀.2).const_mul _
  have hdiff : ∀ᵐ z ∂volume, HasFTaylorSeriesUpToOn (m : ℕ∞ω) (F · z) (p_ser · z) U := by
    refine .of_forall fun z ↦ ?_
    have hcd : ContDiffOn ℝ (m : ℕ∞ω) (fun r : ℝ × E ↦ F r z) U := by
      have hsub_map : ContDiff ℝ ∞ (fun r : ℝ × E ↦ (r.1, r.2 - z)) :=
        contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
      refine (((contDiffOn_heatKernel_prod.comp hsub_map.contDiffOn
        fun r hr ↦ ⟨(hUV hr).1, mem_univ _⟩).mul contDiff_const.contDiffOn).of_le
        (by exact_mod_cast le_top))
    refine (ContDiffOn.ftaylorSeriesWithin hcd hU_open.uniqueDiffOn).congr_series
      fun i hi q hq ↦ ?_
    exact iteratedFDerivWithin_eq_iteratedFDeriv hU_open.uniqueDiffOn
      ((hcd.contDiffAt (hU_open.mem_nhds hq)).of_le hi) hq
  have htaylor :=
    hasFTaylorSeriesUpToOn_integral_of_le_bound hU_open hF_meas hbound hbound_int hdiff
  have hcongr : (fun q : ℝ × E ↦ ∫ z, F q z) = fun q : ℝ × E ↦ heatConv g q.1 q.2 :=
    funext fun q ↦ (heatConv_eq_sub g q.1 q.2).symm
  rw [hcongr] at htaylor
  exact (htaylor.contDiffOn.contDiffWithinAt hp₀U).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (hU_open.mem_nhds hp₀U))

/-- Spatial iterated Fréchet derivative of `heatConv g s` for `s > 0` and `1`-Lipschitz `g`. -/
theorem iteratedFDeriv_heatConv {K : ℕ} {g : EuclideanSpace ℝ (Fin K) → ℝ}
    (hg : ∀ x z, |g x - g z| ≤ ‖x - z‖) {s : ℝ} (hs : 0 < s)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin K)) :
    iteratedFDeriv ℝ m (heatConv g s) x =
      ∫ y : EuclideanSpace ℝ (Fin K),
        g (x - y) • iteratedFDeriv ℝ m (TauCeti.heatKernel s) y := by
  let E := EuclideanSpace ℝ (Fin K)
  let U : Set E := Metric.ball x 1
  let F : E → E → ℝ := fun u z ↦ TauCeti.heatKernel s (u - z) * g z
  let p_ser : E → E → FormalMultilinearSeries ℝ E ℝ :=
    fun u z i ↦ g z • iteratedFDeriv ℝ i (TauCeti.heatKernel s) (u - z)
  choose C_ker hC_ker0 hC_ker using fun i ↦
    TauCeti.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := E) hs i 1
  let bound : ℕ → E → ℝ := fun i z ↦
    (|g 0| + ‖x‖ + 2) * C_ker i *
      (2 ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (1 / (8 * s))) *
      TauCeti.heatKernel (4 * s) (x - z)
  have hF_meas : ∀ u ∈ U, ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) →
      AEStronglyMeasurable (p_ser u · i) volume := fun u _ i _ ↦
    ((continuous_of_one_lip hg).smul
      (((TauCeti.contDiff_heatKernel (E := E) s).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ u ∈ U, ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) →
      ‖p_ser u z i‖ ≤ bound i z := by
    refine .of_forall fun z u hu i _ ↦ ?_
    have hu_dist : ‖u - x‖ < 1 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hu
    have hmax : |g z| ≤ (|g 0| + ‖x‖ + 2) * (1 + ‖u - z‖) := by
      have hz1 : |g z| ≤ |g 0| + ‖z‖ := abs_le_of_one_lip hg z
      have hz2 : ‖z‖ ≤ ‖u‖ + ‖u - z‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le u (u - z)
      have hu2 : ‖u‖ ≤ ‖x‖ + 1 := by
        have h := norm_sub_le_norm_sub_add_norm_sub u x 0
        simp only [sub_zero] at h
        linarith
      nlinarith [abs_nonneg (g 0), norm_nonneg x, norm_nonneg (u - z)]
    have hker := hC_ker i (u - z)
    rw [pow_one] at hker
    have hadd := TauCeti.heatKernel_add_le (by positivity : 0 < 2 * s) (x - z) (u - x)
    have hsum_eq : (x - z) + (u - x) = u - z := by abel
    rw [hsum_eq] at hadd
    have hux_sq : ‖u - x‖ ^ 2 ≤ (1 : ℝ) := by nlinarith [hu_dist, norm_nonneg (u - x)]
    have hexp_le : Real.exp (‖u - x‖ ^ 2 / (4 * (2 * s))) ≤ Real.exp ((1 : ℝ) / (8 * s)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show 4 * (2 * s) = 8 * s by ring]
      exact div_le_div_of_nonneg_right hux_sq (by positivity)
    dsimp only [p_ser]
    rw [norm_smul, Real.norm_eq_abs]
    calc |g z| * ‖iteratedFDeriv ℝ i (TauCeti.heatKernel s) (u - z)‖
        ≤ ((|g 0| + ‖x‖ + 2) * (1 + ‖u - z‖)) *
            ‖iteratedFDeriv ℝ i (TauCeti.heatKernel s) (u - z)‖ :=
          mul_le_mul_of_nonneg_right hmax (norm_nonneg _)
      _ = (|g 0| + ‖x‖ + 2) *
            ((1 + ‖u - z‖) * ‖iteratedFDeriv ℝ i (TauCeti.heatKernel s) (u - z)‖) := by ring
      _ ≤ (|g 0| + ‖x‖ + 2) * (C_ker i * TauCeti.heatKernel (2 * s) (u - z)) :=
          mul_le_mul_of_nonneg_left (hker.trans_eq rfl) (by positivity)
      _ ≤ (|g 0| + ‖x‖ + 2) * (C_ker i *
            (2 ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (‖u - x‖ ^ 2 / (4 * (2 * s))) *
              TauCeti.heatKernel (2 * (2 * s)) (x - z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (hC_ker0 i).le) (by positivity)
      _ ≤ bound i z := by
          dsimp only [bound]
          rw [show 2 * (2 * s) = 4 * s by ring]
          have hnn : 0 ≤ (|g 0| + ‖x‖ + 2) * C_ker i * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) := by
            have := hC_ker0 i; positivity
          have hkpos := (TauCeti.heatKernel_pos (E := E) (by positivity : 0 < 4 * s) (x - z)).le
          calc (|g 0| + ‖x‖ + 2) * (C_ker i * (2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
                Real.exp (‖u - x‖ ^ 2 / (4 * (2 * s))) * TauCeti.heatKernel (4 * s) (x - z)))
              = ((|g 0| + ‖x‖ + 2) * C_ker i * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
                  Real.exp (‖u - x‖ ^ 2 / (4 * (2 * s))) * TauCeti.heatKernel (4 * s) (x - z) := by
                ring
            _ ≤ ((|g 0| + ‖x‖ + 2) * C_ker i * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
                  Real.exp ((1 : ℝ) / (8 * s)) * TauCeti.heatKernel (4 * s) (x - z) := by
                gcongr
            _ = _ := by ring
  have hbound_int : ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) → Integrable (bound i) volume := fun i _ ↦
    ((TauCeti.integrable_heatKernel (by positivity : 0 < 4 * s)).comp_sub_left x).const_mul _
  have hdiff : ∀ᵐ z ∂volume, HasFTaylorSeriesUpToOn (m : ℕ∞ω) (F · z) (p_ser · z) U := by
    refine .of_forall fun z ↦ ?_
    have hK_sm : ContDiff ℝ (m : ℕ∞ω) (fun u : E ↦ F u z) :=
      (((TauCeti.contDiff_heatKernel s).comp (contDiff_id.sub contDiff_const)).mul
        contDiff_const).of_le (by exact_mod_cast le_top)
    have hser := (contDiff_iff_ftaylorSeries.1 hK_sm).hasFTaylorSeriesUpToOn U
    refine hser.congr_series (fun i _ u _ ↦ ?_)
    have hF_eq : (fun u : E ↦ F u z) = fun u ↦ g z • TauCeti.heatKernel s (u - z) :=
      funext fun u ↦ mul_comm _ _
    have hsm : ContDiffAt ℝ i (fun u : E ↦ TauCeti.heatKernel s (u - z)) u :=
      ((TauCeti.contDiff_heatKernel s).comp (contDiff_id.sub contDiff_const)).contDiffAt
    simp only [ftaylorSeries, hF_eq, iteratedFDeriv_const_smul_apply' hsm,
      iteratedFDeriv_comp_sub, p_ser]
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound Metric.isOpen_ball hF_meas hbound
    hbound_int hdiff
  have hcongr : (fun u : E ↦ ∫ z, F u z) = heatConv g s :=
    funext fun u ↦ (heatConv_eq_sub g s u).symm
  rw [hcongr] at htaylor
  have hcd_conv : ContDiff ℝ ∞ (heatConv g s) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_heatConv_prod hg).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨hs, mem_univ _⟩
  have heq := htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) (by simp)
    Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self zero_lt_one)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
    (hcd_conv.contDiffAt.of_le (by exact_mod_cast le_top))
    (Metric.mem_ball_self zero_lt_one)] at heq
  rw [← heq, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [p_ser, sub_sub_cancel]

/-- Iterated time derivative of `r ↦ heatConv g r x` for `s > 0` and `1`-Lipschitz `g`. -/
theorem iteratedDeriv_heatConv {K : ℕ} {g : EuclideanSpace ℝ (Fin K) → ℝ}
    (hg : ∀ x z, |g x - g z| ≤ ‖x - z‖) (j : ℕ) :
    ∀ {s : ℝ}, 0 < s → ∀ x : EuclideanSpace ℝ (Fin K),
      iteratedDeriv j (fun r ↦ heatConv g r x) s =
        ∫ y : EuclideanSpace ℝ (Fin K),
          iteratedDeriv j (fun r ↦ TauCeti.heatKernel r y) s * g (x - y) := by
  let E := EuclideanSpace ℝ (Fin K)
  induction j with
  | zero => intro s _ x; rfl
  | succ j ih =>
    intro s hs x
    let a := s / 2
    let b := 2 * s
    have ha : 0 < a := by dsimp only [a]; positivity
    have hb : 0 < b := by dsimp only [b]; positivity
    have ha_lt : a < s := half_lt_self hs
    have hb_gt : s < b := lt_two_mul_self hs
    have hab : Set.Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩
    obtain ⟨C₁, hC₁⟩ :=
      TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) (j + 1) 0
    let bound : E → ℝ := fun y ↦
      max C₁ 0 * a ^ (-(Module.finrank ℝ E + 0 + 2 * (j + 1) : ℝ) / 2) *
        Real.exp (-‖y‖ ^ 2 / (8 * b)) * (|g 0| + ‖x‖ + ‖y‖)
    have hb_int : Integrable bound volume := by
      have h0 := (integrable_one_add_norm_pow_mul_exp_neg_sq (K := K)
        (by positivity : 0 < 8 * b) 1 0).const_mul
        ((|g 0| + ‖x‖ + 1) *
          (max C₁ 0 * a ^ (-(Module.finrank ℝ E + 0 + 2 * (j + 1) : ℝ) / 2)))
      refine h0.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      have hxy : |g 0| + ‖x‖ + ‖y‖ ≤ (|g 0| + ‖x‖ + 1) * (1 + ‖0 - y‖) ^ 1 := by
        rw [zero_sub, norm_neg, pow_one]
        nlinarith [abs_nonneg (g 0), norm_nonneg x, norm_nonneg y]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (by linarith [abs_nonneg (g 0), norm_nonneg x, norm_nonneg y]))]
      calc max C₁ 0 * a ^ (-(Module.finrank ℝ E + 0 + 2 * (j + 1) : ℝ) / 2) *
            Real.exp (-‖y‖ ^ 2 / (8 * b)) * (|g 0| + ‖x‖ + ‖y‖)
          ≤ max C₁ 0 * a ^ (-(Module.finrank ℝ E + 0 + 2 * (j + 1) : ℝ) / 2) *
              Real.exp (-‖y‖ ^ 2 / (8 * b)) * ((|g 0| + ‖x‖ + 1) * (1 + ‖0 - y‖) ^ 1) := by
            gcongr
        _ = _ := by simp only [zero_sub, norm_neg, pow_one]; ring
    have hmeas (u : ℝ) (hu : u ∈ Set.Ioo a b) :
        AEStronglyMeasurable (fun y : E ↦
          iteratedDeriv j (fun v ↦ TauCeti.heatKernel v y) u * g (x - y)) volume :=
      ((continuous_iteratedDeriv_heatKernel j (ha.trans hu.1)).mul
        ((continuous_of_one_lip hg).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hint0 : Integrable (fun y : E ↦
        iteratedDeriv j (fun v ↦ TauCeti.heatKernel v y) s * g (x - y)) volume := by
      have h :=
        (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul j 0 hs (|g 0| + ‖x‖)).mono'
          (hmeas s ⟨ha_lt, hb_gt⟩) (.of_forall fun y ↦ ?_)
      · exact h
      · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, norm_iteratedDeriv_heatKernel_eq j hs]
        have hxy : |g (x - y)| ≤ |g 0| + ‖x‖ + ‖y‖ := by
          have h1 := abs_le_of_one_lip hg (x - y)
          have h2 := norm_sub_le x y
          linarith
        exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
    have hmeas' : AEStronglyMeasurable (fun y : E ↦
        iteratedDeriv (j + 1) (fun v ↦ TauCeti.heatKernel v y) s * g (x - y)) volume :=
      ((continuous_iteratedDeriv_heatKernel (j + 1) hs).mul
        ((continuous_of_one_lip hg).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hbd : ∀ᵐ y : E ∂volume, ∀ u ∈ Set.Ioo a b,
        ‖iteratedDeriv (j + 1) (fun v ↦ TauCeti.heatKernel v y) u * g (x - y)‖ ≤
          bound y := by
      refine .of_forall fun y u hu ↦ ?_
      have hu0 : 0 < u := ha.trans hu.1
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs,
        norm_iteratedDeriv_heatKernel_eq (j + 1) hu0]
      have hker_le := norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_interval (j + 1) 0 ha
        (C := C₁) (fun t ht z ↦ by
          simpa [E, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using hC₁ t ht z)
        hu y
      have hxy : |g (x - y)| ≤ |g 0| + ‖x‖ + ‖y‖ := by
        linarith [abs_le_of_one_lip hg (x - y), norm_sub_le x y]
      dsimp only [bound]
      simpa [E] using mul_le_mul hker_le hxy (abs_nonneg _) (by positivity)
    have hdiff : ∀ᵐ y : E ∂volume, ∀ u ∈ Set.Ioo a b,
        HasDerivAt (fun v ↦ iteratedDeriv j (fun w ↦ TauCeti.heatKernel w y) v * g (x - y))
          (iteratedDeriv (j + 1) (fun w ↦ TauCeti.heatKernel w y) u * g (x - y)) u := by
      refine .of_forall fun y u hu ↦ ?_
      obtain ⟨Gj, hGj, hGj_eq⟩ := contDiffOn_iteratedDeriv_prod (K := K) j _
        contDiffOn_heatKernel_prod
      have hu0 : 0 < u := ha.trans hu.1
      have huV : (u, y) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) := ⟨hu0, mem_univ _⟩
      have hcd_u : DifferentiableAt ℝ (fun v ↦ Gj (v, y)) u :=
        ((hGj.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds huV)).comp u
          (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
      have heq_u : (fun v ↦ iteratedDeriv j (fun w ↦ TauCeti.heatKernel w y) v) =ᶠ[𝓝 u]
          fun v ↦ Gj (v, y) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu0) fun v hv ↦ hGj_eq v hv y
      have hda : DifferentiableAt ℝ
          (fun v ↦ iteratedDeriv j (fun w ↦ TauCeti.heatKernel w y) v) u :=
        hcd_u.congr_of_eventuallyEq heq_u
      rw [iteratedDeriv_succ]
      exact hda.hasDerivAt.mul_const (g (x - y))
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hab
      (Filter.eventually_of_mem hab hmeas) hint0 hmeas' hbd hb_int hdiff).2
    have hev : (fun u ↦ iteratedDeriv j (fun v ↦ heatConv g v x) u) =ᶠ[𝓝 s]
        fun u ↦ ∫ y : E, iteratedDeriv j (fun v ↦ TauCeti.heatKernel v y) u * g (x - y) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ ih hu x
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]

/-- Time derivative of the spatial gradient `r ↦ Dₓ (heatConv g r) x` satisfies
`‖∂ᵣ Dₓ (heatConv g r) x‖ ≤ C * s⁻¹` uniformly over all globally `1`-Lipschitz `g`. -/
theorem exists_deriv_fderiv_heatConv_le {K : ℕ} :
    ∃ C > 0, ∀ {g : EuclideanSpace ℝ (Fin K) → ℝ}, (∀ x z, |g x - g z| ≤ ‖x - z‖) →
      ∀ {s : ℝ}, 0 < s → ∀ x : EuclideanSpace ℝ (Fin K),
        DifferentiableAt ℝ (fun r ↦ fderiv ℝ (heatConv g r) x) s ∧
          ‖deriv (fun r ↦ fderiv ℝ (heatConv g r) x) s‖ ≤ C * s⁻¹ := by
  let E := EuclideanSpace ℝ (Fin K)
  obtain ⟨C₁₁, hC₁₁0, hC₁₁⟩ :=
    exists_integral_norm_iteratedDeriv_FDeriv_heatKernel_mul_norm_le (K := K) 1 1
  obtain ⟨C₁₁k, hC₁₁k⟩ :=
    TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 1 1
  refine ⟨C₁₁, hC₁₁0, fun {g} hg {s} hs x ↦ ?_⟩
  let a := s / 2
  let b := 2 * s
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha_lt : a < s := half_lt_self hs
  have hb_gt : s < b := lt_two_mul_self hs
  have hab : Set.Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩
  let e := continuousMultilinearCurryFin1 ℝ E ℝ
  let eL : (E [×1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := e.toLinearIsometry.toContinuousLinearMap
  let Fderiv (r : ℝ) (y : E) : E →L[ℝ] ℝ := e (iteratedFDeriv ℝ 1 (TauCeti.heatKernel r) y)
  have hfd_conv : ∀ r > 0, fderiv ℝ (heatConv g r) x =
      ∫ y : E, g (x - y) • Fderiv r y := fun r hr ↦ by
    have hint1 : Integrable (fun y : E ↦
        g (x - y) • iteratedFDeriv ℝ 1 (TauCeti.heatKernel r) y) volume := by
      simpa using integrable_lip_smul_iteratedDeriv_heatKernel hg 0 1 hr x
    have heq := congrArg eL (iteratedFDeriv_heatConv hg hr 1 x)
    rw [← eL.integral_comp_comm hint1] at heq
    have hleft : eL (iteratedFDeriv ℝ 1 (heatConv g r) x) =
        fderiv ℝ (heatConv g r) x := by
      ext v; simp [eL, e]
    rw [hleft] at heq
    exact heq.trans (integral_congr_ae (.of_forall fun y ↦ by simp [eL, e, Fderiv, map_smul]))
  let F' (r : ℝ) (y : E) : E →L[ℝ] ℝ := g (x - y) • deriv (fun u ↦ Fderiv u y) r
  let bound : E → ℝ := fun y ↦
    max C₁₁k 0 * a ^ (-(Module.finrank ℝ E + 1 + 2 * 1 : ℝ) / 2) *
      Real.exp (-‖y‖ ^ 2 / (8 * b)) * (|g 0| + ‖x‖ + ‖y‖)
  have hb_int : Integrable bound volume := by
    have h0 := (integrable_one_add_norm_pow_mul_exp_neg_sq (K := K)
      (by positivity : 0 < 8 * b) 1 0).const_mul
      ((|g 0| + ‖x‖ + 1) * (max C₁₁k 0 * a ^ (-(Module.finrank ℝ E + 1 + 2 * 1 : ℝ) / 2)))
    refine h0.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    have hxy : |g 0| + ‖x‖ + ‖y‖ ≤ (|g 0| + ‖x‖ + 1) * (1 + ‖0 - y‖) ^ 1 := by
      rw [zero_sub, norm_neg, pow_one]; nlinarith [abs_nonneg (g 0), norm_nonneg x, norm_nonneg y]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (by linarith [abs_nonneg (g 0), norm_nonneg x, norm_nonneg y]))]
    calc max C₁₁k 0 * a ^ (-(Module.finrank ℝ E + 1 + 2 * 1 : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (8 * b)) * (|g 0| + ‖x‖ + ‖y‖)
        ≤ max C₁₁k 0 * a ^ (-(Module.finrank ℝ E + 1 + 2 * 1 : ℝ) / 2) *
            Real.exp (-‖y‖ ^ 2 / (8 * b)) * ((|g 0| + ‖x‖ + 1) * (1 + ‖0 - y‖) ^ 1) := by
          gcongr
      _ = _ := by simp only [zero_sub, norm_neg, pow_one]; ring
  have hmeas (u : ℝ) (hu : u ∈ Set.Ioo a b) :
      AEStronglyMeasurable (fun y : E ↦ g (x - y) • Fderiv u y) volume :=
    (((continuous_of_one_lip hg).comp (continuous_const.sub continuous_id)).smul
      (e.continuous.comp (continuous_iteratedDeriv_iteratedFDeriv_heatKernel 0 1
        (ha.trans hu.1)))).aestronglyMeasurable
  have hint0 : Integrable (fun y : E ↦ g (x - y) • Fderiv s y) volume := by
    refine (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul 0 1 hs (|g 0| + ‖x‖)).mono'
      (hmeas s ⟨ha_lt, hb_gt⟩) (.of_forall fun y ↦ ?_)
    rw [iteratedDeriv_zero, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, mul_comm]
    have hxy : |g (x - y)| ≤ |g 0| + ‖x‖ + ‖y‖ := by
      linarith [abs_le_of_one_lip hg (x - y), norm_sub_le x y]
    exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
  have hderiv_Fderiv : ∀ {u : ℝ}, 0 < u → ∀ y : E,
      deriv (fun v ↦ Fderiv v y) u =
        e (iteratedDeriv 1 (fun v ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel v) y) u) :=
    fun {u} hu y ↦ by
      have hd_k := (TauCeti.differentiableAt_iteratedFDeriv_heatKernel hu 1 y).hasDerivAt
      have hd_e := eL.hasFDerivAt.comp_hasDerivAt u hd_k
      rw [iteratedDeriv_one]
      exact hd_e.deriv
  have hmeas' : AEStronglyMeasurable (F' s) volume :=
    ((((continuous_of_one_lip hg).comp (continuous_const.sub continuous_id)).smul
      (e.continuous.comp (continuous_iteratedDeriv_iteratedFDeriv_heatKernel 1 1 hs))).congr
      fun y ↦ by simp only [F', hderiv_Fderiv hs y]; rfl).aestronglyMeasurable
  have hbd : ∀ᵐ y : E ∂volume, ∀ u ∈ Set.Ioo a b, ‖F' u y‖ ≤ bound y := by
    refine .of_forall fun y u hu ↦ ?_
    have hu0 : 0 < u := ha.trans hu.1
    dsimp only [F']
    rw [norm_smul, Real.norm_eq_abs, hderiv_Fderiv hu0 y, LinearIsometryEquiv.norm_map, mul_comm]
    have hker_le := norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_interval 1 1 ha (C := C₁₁k)
      (fun t ht z ↦ by simpa [E, Nat.cast_one] using hC₁₁k t ht z) hu y
    have hxy : |g (x - y)| ≤ |g 0| + ‖x‖ + ‖y‖ := by
      linarith [abs_le_of_one_lip hg (x - y), norm_sub_le x y]
    dsimp only [bound]
    simpa [E, Nat.cast_one] using mul_le_mul hker_le hxy (abs_nonneg _) (by positivity)
  have hdiff : ∀ᵐ y : E ∂volume, ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun v ↦ g (x - y) • Fderiv v y) (F' u y) u := by
    refine .of_forall fun y u hu ↦ ?_
    have hda : DifferentiableAt ℝ (fun v ↦ Fderiv v y) u :=
      eL.differentiableAt.comp u
        (TauCeti.differentiableAt_iteratedFDeriv_heatKernel (ha.trans hu.1) 1 y)
    exact hda.hasDerivAt.const_smul (g (x - y))
  have hd_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le hab
    (Filter.eventually_of_mem hab hmeas) hint0 hmeas' hbd hb_int hdiff
  have hconv_f : (fun r ↦ fderiv ℝ (heatConv g r) x) =ᶠ[𝓝 s]
      fun r ↦ ∫ y : E, g (x - y) • Fderiv r y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦ hfd_conv r hr
  have hd_conv : HasDerivAt (fun r ↦ fderiv ℝ (heatConv g r) x) (∫ y : E, F' s y) s :=
    hd_pair.2.congr_of_eventuallyEq hconv_f
  refine ⟨hd_conv.differentiableAt, ?_⟩
  rw [hd_conv.deriv]
  have hzero : ∫ y : E, g x • deriv (fun u ↦ Fderiv u y) s = 0 := by
    have h0 := congrArg eL (integral_iteratedDeriv_iteratedFDeriv_heatKernel_eq_zero (K := K)
      (j := 1) (m := 1) (Or.inl one_ne_zero) hs)
    rw [map_zero] at h0
    have hint_d : Integrable (fun y : E ↦
        iteratedDeriv 1 (fun u ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel u) y) s) volume :=
      (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul 1 1 hs 1).mono'
        (continuous_iteratedDeriv_iteratedFDeriv_heatKernel 1 1 hs).aestronglyMeasurable
        (.of_forall fun y ↦ le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg y]))
    rw [← eL.integral_comp_comm hint_d] at h0
    have hceq : (fun y : E ↦ deriv (fun u ↦ Fderiv u y) s) =
        fun y ↦ eL (iteratedDeriv 1 (fun u ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel u) y) s) :=
      funext fun y ↦ hderiv_Fderiv hs y
    rw [integral_smul, hceq, h0, smul_zero]
  have hint_const : Integrable (fun y : E ↦ g x • deriv (fun u ↦ Fderiv u y) s) volume := by
    have h0 : Integrable (fun y : E ↦
        iteratedDeriv 1 (fun u ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel u) y) s) volume :=
      (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul 1 1 hs 1).mono'
        (continuous_iteratedDeriv_iteratedFDeriv_heatKernel 1 1 hs).aestronglyMeasurable
        (.of_forall fun y ↦ le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg y]))
    refine ((eL.integrable_comp h0).smul (g x)).congr
      (.of_forall fun y ↦ ?_)
    dsimp only [Pi.smul_apply]
    rw [hderiv_Fderiv hs y]
    rfl
  have hsub_eq : (∫ y : E, F' s y) =
      ∫ y : E, (g (x - y) - g x) • deriv (fun u ↦ Fderiv u y) s := by
    rw [← sub_zero (∫ y, F' s y), ← hzero, ← integral_sub hd_pair.1 hint_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); simp [F', sub_smul]
  rw [hsub_eq]
  have hnorm_i : ‖∫ y : E, (g (x - y) - g x) • deriv (fun u ↦ Fderiv u y) s‖ ≤
      ∫ y : E, ‖iteratedDeriv 1 (fun u ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel u) y) s‖ * ‖y‖ := by
    refine le_trans (norm_integral_le_integral_norm _) (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _)
      ((integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul 1 1 hs 0).congr
        (.of_forall fun y ↦ by simp)) (.of_forall fun y ↦ ?_))
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_comm, hderiv_Fderiv hs y, LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [sub_sub_cancel_left, norm_neg] using hg (x - y) x
  have hb := hnorm_i.trans (hC₁₁ s hs)
  rwa [show (1 - ((1 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ)) / 2 = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one] at hb

end Papers.arxiv_2209_01256
