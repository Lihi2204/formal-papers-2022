module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Tsirivas, "Uniform convergence of
   translation operators", arXiv:2203.00005, https://arxiv.org/abs/2203.00005. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00005.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Lemmas and the Base Non-Existence Proposition for `arXiv:2203.00005v1`

This module formalizes the core complex-analytic lemmas and the base non-existence case for
Nikolaos Tsirivas, *Uniform convergence of translation operators*, `arXiv:2203.00005v1`, under
standard Lean axioms:

1. **Derivatives and higher-order derivatives under uniform arc-translate convergence**:
   `differentiable_iteratedDeriv`, `hasArcUniformLimit_deriv`,
   `hasArcUniformLimit_deriv_tendsto_sSup`, `hasArcUniformLimit_iteratedDeriv`,
   `hasArcUniformLimit_iteratedDeriv_tendsto_sSup`, and `mem_uniformTransSet_iteratedDeriv`.
2. **Uniform convergence of parametric origin primitives**:
   `tendstoUniformlyOn_paramOriginPrimitive_of_continuous`,
   `tendstoUniformlyOn_paramOriginPrimitive`, `tendsto_sSup_paramOriginPrimitive`,
   `tendstoUniformlyOn_arcPrimitiveSeq`, and `tendsto_sSup_arcPrimitiveSeq`.
3. **Obstruction to arc-constant limits with vanishing segment integrals**:
   `tendsto_cocompact_iff_tendsto_norm_atTop`, `exp_two_pi_I_mul_ne_one_of_mem_Ioo`,
   `segmentIntegral_arc_eq_intervalIntegral`, and
   `not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero` (with cocompact and
   supremum-norm variants).
4. **Base non-existence case (`G(0) = 0`, `G'(0) ≠ 0`)**:
   `uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero` and its cocompact and
   `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` counterparts.

## Main declarations

* `Papers.arxiv_2203_00005.hasArcUniformLimit_deriv`,
  `Papers.arxiv_2203_00005.hasArcUniformLimit_iteratedDeriv`
* `Papers.arxiv_2203_00005.tendstoUniformlyOn_paramOriginPrimitive`,
  `Papers.arxiv_2203_00005.tendsto_sSup_paramOriginPrimitive`,
  `Papers.arxiv_2203_00005.tendstoUniformlyOn_arcPrimitiveSeq`
* `Papers.arxiv_2203_00005.not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero`,
  `Papers.arxiv_2203_00005.not_exists_entire_tendsto_sSup_arc_and_segmentIntegral_zero`
* `Papers.arxiv_2203_00005.uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`,
  `Papers.arxiv_2203_00005.entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`

## Source correspondence

In `main.tex`:

* : `hasArcUniformLimit_deriv`, `hasArcUniformLimit_deriv_tendsto_sSup`.
* : `hasArcUniformLimit_iteratedDeriv`,
  `hasArcUniformLimit_iteratedDeriv_tendsto_sSup`, `mem_uniformTransSet_iteratedDeriv`.
* : `tendstoUniformlyOn_paramOriginPrimitive`, `tendsto_sSup_paramOriginPrimitive`,
  `tendstoUniformlyOn_arcPrimitiveSeq`, `tendsto_sSup_arcPrimitiveSeq`.
* : `segmentIntegral_arc_eq_intervalIntegral`,
  `not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero`,
  `not_exists_entire_tendsto_sSup_arc_and_segmentIntegral_zero`.
* : `uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`,
  `uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero_cocompact`,
  `entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`,
  `entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero_cocompact`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Interval

namespace Papers.arxiv_2203_00005

/-! ### Section 1: Derivatives Under Uniform Arc-Translate Convergence -/

section DerivativeConvergence

/-- Every iterated complex derivative of an entire function `f : ℂ → ℂ` is entire. -/
theorem differentiable_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ν : ℕ) :
    Differentiable ℂ (iteratedDeriv ν f) := by
  induction ν generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ ν ih => simpa only [iteratedDeriv_succ'] using ih hf.deriv

/-- Uniform arc-translate convergence passes to complex derivatives: if `0 < θ`, `f, g : ℂ → ℂ`
are entire, and `HasArcUniformLimit m θ f g`, then `HasArcUniformLimit m θ (deriv f) (deriv g)`.
-/
theorem hasArcUniformLimit_deriv {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hlim : HasArcUniformLimit m θ f g) :
    HasArcUniformLimit m θ (deriv f) (deriv g) := by
  intro L hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R₀, hLR₀⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max R₀ 1)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hn₀)
  have hLR : L ⊆ Metric.closedBall (0 : ℂ) (n₀ : ℝ) :=
    hLR₀.trans (Metric.closedBall_subset_closedBall ((le_max_left R₀ 1).trans hn₀))
  set r : ℝ := (n₀ : ℝ) / 3
  have hr : 0 < r := by positivity
  set K : Set ℂ := Metric.closedBall (0 : ℂ) (2 * (n₀ : ℝ))
  have hK : IsCompact K := isCompact_closedBall 0 (2 * (n₀ : ℝ))
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have htend := hlim.tendsto_sSup hθ.le hK hK_ne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (r * ε) (mul_pos hr hε)
  refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
  set c : ℂ := m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))
  let F : ℂ → ℂ := fun w ↦ f (w + c) - g w
  have hF : Differentiable ℂ F := (hf.comp (differentiable_id.add_const c)).sub hg
  have hF_at : HasDerivAt F (deriv f (p.2 + c) - deriv g p.2) p.2 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w + c) 1 p.2 := (hasDerivAt_id p.2).add_const c
    have h2 : HasDerivAt (fun w : ℂ ↦ f (w + c)) (deriv f (p.2 + c)) p.2 := by
      simpa only [Function.comp_def, mul_one] using ((hf (p.2 + c)).hasDerivAt).comp p.2 h1
    exact h2.sub (hg p.2).hasDerivAt
  have hderivF : deriv F p.2 = deriv f (p.2 + c) - deriv g p.2 := hF_at.deriv
  set S : Set ℝ := (fun q : ℝ × ℂ ↦
    ‖f (q.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (q.1 : ℂ))) - g q.2‖) ''
    (Set.Icc 0 θ ×ˢ K)
  have hf_cont : Continuous f := hf.continuous
  have hg_cont : Continuous g := hg.continuous
  have hbdd : BddAbove S := ((isCompact_Icc.prod hK).image (by fun_prop)).bddAbove
  have hbound : ‖deriv F p.2‖ ≤ sSup S / r := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hF.diffContOnCl fun w hw ↦ ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hp2 : ‖p.2‖ ≤ (n₀ : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hLR hp.2
    have hwK : w ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖w‖ = ‖(w - p.2) + p.2‖ := by ring_nf
        _ ≤ ‖w - p.2‖ + ‖p.2‖ := norm_add_le _ _
        _ ≤ r + (n₀ : ℝ) := by linarith
        _ ≤ 2 * (n₀ : ℝ) := by dsimp only [r]; linarith
    exact le_csSup hbdd ⟨(p.1, w), ⟨hp.1, hwK⟩, rfl⟩
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hS_lt : sSup S < r * ε := by
    have hdist := hN n hn
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS_nonneg), sub_zero] at hdist
  have hdiv_lt : sSup S / r < ε := (div_lt_iff₀ hr).mpr (by simpa only [mul_comm ε r] using hS_lt)
  rw [dist_eq_norm, norm_sub_rev]
  simpa only [← hderivF] using hbound.trans_lt hdiv_lt

/-- Supremum-norm formulation of derivative preservation under uniform arc-translate convergence.
-/
theorem hasArcUniformLimit_deriv_tendsto_sSup {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hlim : ∀ L : Set ℂ, IsCompact L → L.Nonempty →
      Tendsto (fun n ↦ sSup
        ((fun p : ℝ × ℂ ↦
          ‖f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - g p.2‖) ''
          (Set.Icc 0 θ ×ˢ L))) atTop (𝓝 0))
    {L : Set ℂ} (hL : IsCompact L) (hL_ne : L.Nonempty) :
    Tendsto (fun n ↦ sSup
      ((fun p : ℝ × ℂ ↦
        ‖deriv f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) -
          deriv g p.2‖) '' (Set.Icc 0 θ ×ˢ L))) atTop (𝓝 0) := by
  have h_unif : HasArcUniformLimit m θ f g :=
    (hasArcUniformLimit_iff_tendsto_sSup hθ.le hf.continuous hg.continuous).mpr hlim
  exact (hasArcUniformLimit_deriv hθ hf hg h_unif).tendsto_sSup hθ.le hL hL_ne

/-- Uniform arc-translate convergence passes to all iterated complex derivatives `iteratedDeriv ν`.
-/
theorem hasArcUniformLimit_iteratedDeriv {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hlim : HasArcUniformLimit m θ f g) (ν : ℕ) :
    HasArcUniformLimit m θ (iteratedDeriv ν f) (iteratedDeriv ν g) := by
  induction ν generalizing f g with
  | zero => simpa only [iteratedDeriv_zero] using hlim
  | succ ν ih =>
    simpa only [iteratedDeriv_succ'] using
      ih hf.deriv hg.deriv (hasArcUniformLimit_deriv hθ hf hg hlim)

/-- Supremum-norm formulation of higher-order derivative preservation under uniform arc-translate
convergence. -/
theorem hasArcUniformLimit_iteratedDeriv_tendsto_sSup {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hlim : ∀ L : Set ℂ, IsCompact L → L.Nonempty →
      Tendsto (fun n ↦ sSup
        ((fun p : ℝ × ℂ ↦
          ‖f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - g p.2‖) ''
          (Set.Icc 0 θ ×ˢ L))) atTop (𝓝 0))
    (ν : ℕ) {L : Set ℂ} (hL : IsCompact L) (hL_ne : L.Nonempty) :
    Tendsto (fun n ↦ sSup
      ((fun p : ℝ × ℂ ↦
        ‖iteratedDeriv ν f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) -
          iteratedDeriv ν g p.2‖) '' (Set.Icc 0 θ ×ˢ L))) atTop (𝓝 0) := by
  have h_unif : HasArcUniformLimit m θ f g :=
    (hasArcUniformLimit_iff_tendsto_sSup hθ.le hf.continuous hg.continuous).mpr hlim
  exact (hasArcUniformLimit_iteratedDeriv hθ hf hg h_unif ν).tendsto_sSup hθ.le hL hL_ne

/-- Membership in `uniformTransSet` is preserved under taking the `ν`-th complex derivative. -/
theorem mem_uniformTransSet_iteratedDeriv {lam : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hf : f ∈ uniformTransSet lam θ G) (ν : ℕ) :
    iteratedDeriv ν f ∈ uniformTransSet lam θ (iteratedDeriv ν G) := by
  rcases hf with ⟨hf_diff, m, hm_range, hm_lim⟩
  exact ⟨differentiable_iteratedDeriv hf_diff ν, m, hm_range,
    hasArcUniformLimit_iteratedDeriv hθ hf_diff hG hm_lim ν⟩

end DerivativeConvergence

/-! ### Section 2: Uniform Convergence of Parametric Origin Primitives -/

section ParametricPrimitiveConvergence

/-- Uniform convergence on compact sets `Set.univ ×ˢ L` passes to `paramOriginPrimitive` for
continuous parametric families `Φ n : K × ℂ → ℂ` and continuous limit `g : ℂ → ℂ`. -/
theorem tendstoUniformlyOn_paramOriginPrimitive_of_continuous {g : ℂ → ℂ} (hg : Continuous g)
    {K : Set ℂ} {Φ : ℕ → K × ℂ → ℂ} (hΦ : ∀ n, Continuous (Φ n))
    (hlim : ∀ L : Set ℂ, IsCompact L →
      TendstoUniformlyOn Φ (fun p : K × ℂ ↦ g p.2) Filter.atTop (Set.univ ×ˢ L)) :
    ∀ L : Set ℂ, IsCompact L →
      TendstoUniformlyOn (fun n ↦ paramOriginPrimitive (Φ n))
        (fun p : K × ℂ ↦ originPrimitive g p.2) Filter.atTop (Set.univ ×ˢ L) := by
  intro L hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R₀, hLR₀⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hLR : L ⊆ Metric.closedBall (0 : ℂ) R :=
    hLR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hδ : 0 < ε / (2 * R) := div_pos hε (by positivity)
  have hlim_ball :=
    Metric.tendstoUniformlyOn_iff.mp (hlim (Metric.closedBall 0 R) (isCompact_closedBall 0 R))
      (ε / (2 * R)) hδ
  filter_upwards [hlim_ball] with n hn p hp
  have hpR : p.2 ∈ Metric.closedBall (0 : ℂ) R := hLR hp.2
  have h0R : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR_pos.le
  have hseg : segment ℝ (0 : ℂ) p.2 ⊆ Metric.closedBall (0 : ℂ) R :=
    (convex_closedBall (0 : ℂ) R).segment_subset h0R hpR
  have hΦ_slice : Continuous (fun j : ℂ ↦ Φ n (p.1, j)) :=
    (hΦ n).comp (continuous_const.prodMk continuous_id)
  have hdiff : paramOriginPrimitive (Φ n) p - originPrimitive g p.2 =
      segmentIntegral 0 p.2 (fun j ↦ Φ n (p.1, j) - g j) :=
    (segmentIntegral_sub hΦ_slice hg).symm
  have hbound : ‖segmentIntegral 0 p.2 (fun j ↦ Φ n (p.1, j) - g j)‖ ≤
      ‖p.2 - 0‖ * (ε / (2 * R)) := by
    refine norm_segmentIntegral_le fun w hw ↦ ?_
    have hdw := hn (p.1, w) ⟨Set.mem_univ p.1, hseg hw⟩
    rw [dist_eq_norm, norm_sub_rev] at hdw
    exact hdw.le
  have hp2_le : ‖p.2 - 0‖ ≤ R := by
    simpa only [sub_zero, Metric.mem_closedBall, dist_zero_right] using hpR
  have h_lt : ‖paramOriginPrimitive (Φ n) p - originPrimitive g p.2‖ < ε := calc
    ‖paramOriginPrimitive (Φ n) p - originPrimitive g p.2‖
      = ‖segmentIntegral 0 p.2 (fun j ↦ Φ n (p.1, j) - g j)‖ := by rw [hdiff]
    _ ≤ ‖p.2 - 0‖ * (ε / (2 * R)) := hbound
    _ ≤ R * (ε / (2 * R)) := mul_le_mul_of_nonneg_right hp2_le hδ.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε
  simpa only [dist_eq_norm, norm_sub_rev] using h_lt

/-- Uniform convergence on `K × L` for compact `L ⊆ ℂ` passes from `Φ n` to the parametric origin
primitives `paramOriginPrimitive (Φ n)` converging to `originPrimitive g`. -/
theorem tendstoUniformlyOn_paramOriginPrimitive {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {K : Set ℂ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {Φ : ℕ → K × ℂ → ℂ} (hΦ_cont : ∀ n, Continuous (Φ n))
    (hΦ_ent : ∀ n (a : K), Differentiable ℂ (fun z ↦ Φ n (a, z)))
    (hlim : ∀ L : Set ℂ, IsCompact L →
      TendstoUniformlyOn Φ (fun p : K × ℂ ↦ g p.2) Filter.atTop (Set.univ ×ˢ L)) :
    ∀ L : Set ℂ, IsCompact L →
      TendstoUniformlyOn (fun n ↦ paramOriginPrimitive (Φ n))
        (fun p : K × ℂ ↦ originPrimitive g p.2) Filter.atTop (Set.univ ×ˢ L) := by
  intro L hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R₀, hLR₀⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hLR : L ⊆ Metric.closedBall (0 : ℂ) R :=
    hLR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  set B : Set (K × ℂ) := Set.univ ×ˢ Metric.closedBall (0 : ℂ) R
  set S : ℕ → Set ℝ := fun n ↦
    (fun p : K × ℂ ↦ ‖paramOriginPrimitive (Φ n) p - originPrimitive g p.2‖) '' B
  obtain ⟨a₀, ha₀⟩ := hK_ne
  have hB_ne : B.Nonempty := ⟨(⟨a₀, ha₀⟩, 0), Set.mem_univ _, Metric.mem_closedBall_self hR_pos.le⟩
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ hB_ne.image _
  have hδ : 0 < ε / (2 * R) := div_pos hε (by positivity)
  have hlim_ball :=
    Metric.tendstoUniformlyOn_iff.mp (hlim (Metric.closedBall 0 R) (isCompact_closedBall 0 R))
      (ε / (2 * R)) hδ
  have hg_cont : Continuous g := hg.continuous
  have hPrim_g_cont : Continuous (originPrimitive g) :=
    (differentiable_originPrimitive hg).continuous
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hB_comp : IsCompact B := isCompact_univ.prod (isCompact_closedBall 0 R)
  filter_upwards [hlim_ball] with n hn p hp
  have hsSup_le : sSup (S n) ≤ ε / 2 := by
    refine csSup_le (hS_ne n) ?_
    rintro _ ⟨q, hq, rfl⟩
    have h0R : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR_pos.le
    have hseg : segment ℝ (0 : ℂ) q.2 ⊆ Metric.closedBall (0 : ℂ) R :=
      (convex_closedBall (0 : ℂ) R).segment_subset h0R hq.2
    have hΦ_slice : Continuous (fun j : ℂ ↦ Φ n (q.1, j)) :=
      (hΦ_cont n).comp (continuous_const.prodMk continuous_id)
    have hdiff : paramOriginPrimitive (Φ n) q - originPrimitive g q.2 =
        segmentIntegral 0 q.2 (fun j ↦ Φ n (q.1, j) - g j) :=
      (segmentIntegral_sub hΦ_slice hg_cont).symm
    have hbound : ‖segmentIntegral 0 q.2 (fun j ↦ Φ n (q.1, j) - g j)‖ ≤
        ‖q.2 - 0‖ * (ε / (2 * R)) := by
      refine norm_segmentIntegral_le fun w hw ↦ ?_
      have hdw := hn (q.1, w) ⟨Set.mem_univ q.1, hseg hw⟩
      rw [dist_eq_norm, norm_sub_rev] at hdw
      exact hdw.le
    have hq2_le : ‖q.2 - 0‖ ≤ R := by
      simpa only [sub_zero, Metric.mem_closedBall, dist_zero_right] using hq.2
    calc ‖paramOriginPrimitive (Φ n) q - originPrimitive g q.2‖
        = ‖segmentIntegral 0 q.2 (fun j ↦ Φ n (q.1, j) - g j)‖ := by rw [hdiff]
      _ ≤ ‖q.2 - 0‖ * (ε / (2 * R)) := hbound
      _ ≤ R * (ε / (2 * R)) := mul_le_mul_of_nonneg_right hq2_le hδ.le
      _ = ε / 2 := by field_simp
  have hΨ_cont : Continuous (paramOriginPrimitive (Φ n)) :=
    continuous_paramOriginPrimitive K hK (Φ n) (hΦ_cont n) (hΦ_ent n)
  have h_cont :
      Continuous (fun q : K × ℂ ↦ ‖paramOriginPrimitive (Φ n) q - originPrimitive g q.2‖) :=
    (hΨ_cont.sub (hPrim_g_cont.comp continuous_snd)).norm
  have hbdd : BddAbove (S n) := (hB_comp.image h_cont).bddAbove
  have hle : ‖paramOriginPrimitive (Φ n) p - originPrimitive g p.2‖ ≤ sSup (S n) :=
    le_csSup hbdd ⟨p, ⟨Set.mem_univ p.1, hLR hp.2⟩, rfl⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact (hle.trans hsSup_le).trans_lt (half_lt_self hε)

/-- Supremum-norm formulation of uniform convergence of parametric origin primitives. -/
theorem tendsto_sSup_paramOriginPrimitive {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {K : Set ℂ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {Φ : ℕ → K × ℂ → ℂ} (hΦ_cont : ∀ n, Continuous (Φ n))
    (hΦ_ent : ∀ n (a : K), Differentiable ℂ (fun z ↦ Φ n (a, z)))
    (hlim : ∀ L : Set ℂ, IsCompact L → L.Nonempty →
      Tendsto (fun n ↦ sSup ((fun p : K × ℂ ↦ ‖Φ n p - g p.2‖) '' (Set.univ ×ˢ L)))
        atTop (𝓝 0))
    {L : Set ℂ} (hL : IsCompact L) (hL_ne : L.Nonempty) :
    Tendsto (fun n ↦ sSup
      ((fun p : K × ℂ ↦ ‖paramOriginPrimitive (Φ n) p - originPrimitive g p.2‖) ''
        (Set.univ ×ˢ L))) atTop (𝓝 0) := by
  have hg_cont : Continuous g := hg.continuous
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h_unif : ∀ M : Set ℂ, IsCompact M →
      TendstoUniformlyOn Φ (fun p : K × ℂ ↦ g p.2) Filter.atTop (Set.univ ×ˢ M) := by
    intro M hM
    by_cases hM_ne : M.Nonempty
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim M hM hM_ne) ε hε
      refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
      set T : Set ℝ := (fun q : K × ℂ ↦ ‖Φ n q - g q.2‖) '' (Set.univ ×ˢ M)
      have hT_bdd : BddAbove T :=
        ((isCompact_univ.prod hM).image
          ((hΦ_cont n).sub (hg_cont.comp continuous_snd)).norm).bddAbove
      have hT_nonneg : 0 ≤ sSup T := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
      have hT_lt : sSup T < ε := by
        have hdist := hN n hn
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hT_nonneg), sub_zero] at hdist
      rw [dist_eq_norm, norm_sub_rev]
      exact (le_csSup hT_bdd ⟨p, hp, rfl⟩).trans_lt hT_lt
    · rw [Set.not_nonempty_iff_eq_empty] at hM_ne
      subst hM_ne
      simp [TendstoUniformlyOn]
  have hprim := tendstoUniformlyOn_paramOriginPrimitive hg hK hK_ne hΦ_cont hΦ_ent h_unif L hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hprim (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  set S : Set ℝ :=
    (fun p : K × ℂ ↦ ‖paramOriginPrimitive (Φ n) p - originPrimitive g p.2‖) '' (Set.univ ×ˢ L)
  obtain ⟨a₀, ha₀⟩ := hK_ne
  obtain ⟨z₀, hz₀⟩ := hL_ne
  have hS_ne : S.Nonempty := ⟨_, ⟨(⟨a₀, ha₀⟩, z₀), ⟨Set.mem_univ _, hz₀⟩, rfl⟩⟩
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hS_le : sSup S ≤ ε / 2 := csSup_le hS_ne fun _ ⟨p, hp, hx⟩ ↦ by
    rw [← hx]
    have hdp := hN n hn p hp
    rw [dist_eq_norm, norm_sub_rev] at hdp
    exact hdp.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS_nonneg), sub_zero]
  linarith

/-- Uniform convergence on `unitArc θ × L` for `arcPrimitiveSeq θ m (deriv F)` toward `G` when
`G 0 = 0` and `HasArcUniformLimit m θ (deriv F) (deriv G)`. -/
theorem tendstoUniformlyOn_arcPrimitiveSeq {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hG0 : G 0 = 0)
    (hlim : HasArcUniformLimit m θ (deriv F) (deriv G)) :
    ∀ L : Set ℂ, IsCompact L →
      TendstoUniformlyOn (arcPrimitiveSeq θ m (deriv F)) (fun p : unitArc θ × ℂ ↦ G p.2)
        Filter.atTop (Set.univ ×ˢ L) := by
  have hlim_sub : ∀ L : Set ℂ, IsCompact L →
      TendstoUniformlyOn (arcCompSeq θ m (deriv F))
        (fun p : unitArc θ × ℂ ↦ deriv G p.2) Filter.atTop (Set.univ ×ˢ L) := by
    intro L hL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (hasArcUniformLimit_iff_unitArc.mp hlim L hL) ε hε
    filter_upwards [hu] with n hn p hp
    simpa only [arcCompSeq_apply] using hn ((p.1 : ℂ), p.2) ⟨p.1.2, hp.2⟩
  have hprim := tendstoUniformlyOn_paramOriginPrimitive hG.deriv (isCompact_unitArc θ)
    (unitArc_nonempty hθ.le) (fun n ↦ continuous_arcCompSeq θ m hF.deriv.continuous n)
    (fun n t ↦ differentiable_arcCompSeq_snd θ m hF.deriv n t) hlim_sub
  have hG_eq : (fun p : unitArc θ × ℂ ↦ originPrimitive (deriv G) p.2) =
      fun p : unitArc θ × ℂ ↦ G p.2 := by
    funext p
    exact (eq_originPrimitive_of_deriv_eq hG hG0 (fun _ ↦ rfl) p.2).symm
  have h_arc_eq : (fun n ↦ paramOriginPrimitive (arcCompSeq θ m (deriv F) n)) =
      arcPrimitiveSeq θ m (deriv F) := rfl
  simpa only [h_arc_eq, hG_eq] using hprim

/-- Supremum-norm formulation of `tendstoUniformlyOn_arcPrimitiveSeq` on nonempty compact sets. -/
theorem tendsto_sSup_arcPrimitiveSeq {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hG0 : G 0 = 0)
    (hlim : HasArcUniformLimit m θ (deriv F) (deriv G))
    {L : Set ℂ} (hL : IsCompact L) (hL_ne : L.Nonempty) :
    Tendsto (fun n ↦ sSup
      ((fun p : unitArc θ × ℂ ↦ ‖arcPrimitiveSeq θ m (deriv F) n p - G p.2‖) ''
        (Set.univ ×ˢ L))) atTop (𝓝 0) := by
  have hunif := tendstoUniformlyOn_arcPrimitiveSeq hθ hF hG hG0 hlim L hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  set S : Set ℝ :=
    (fun p : unitArc θ × ℂ ↦ ‖arcPrimitiveSeq θ m (deriv F) n p - G p.2‖) '' (Set.univ ×ˢ L)
  obtain ⟨z₀, hz₀⟩ := hL_ne
  have hS_ne : S.Nonempty :=
    ⟨_, ⟨(⟨1, one_mem_unitArc hθ.le⟩, z₀), ⟨Set.mem_univ _, hz₀⟩, rfl⟩⟩
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hS_le : sSup S ≤ ε / 2 := csSup_le hS_ne fun _ ⟨p, hp, hx⟩ ↦ by
    rw [← hx]
    have hdp := hN n hn p hp
    rw [dist_eq_norm, norm_sub_rev] at hdp
    exact hdp.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS_nonneg), sub_zero]
  linarith

end ParametricPrimitiveConvergence

/-! ### Section 3: Obstruction for Arc-Constant Limits with Vanishing Segment Integrals -/

section ArcIntegralObstruction

/-- Convergence to `Filter.cocompact ℂ` is equivalent to norm divergence to `atTop`. -/
theorem tendsto_cocompact_iff_tendsto_norm_atTop {α : Type*} {l : Filter α} {m : α → ℂ} :
    Tendsto m l (Filter.cocompact ℂ) ↔ Tendsto (fun x ↦ ‖m x‖) l atTop := by
  rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]

/-- For `θ ∈ (0, 1)`, `Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1`. -/
theorem exp_two_pi_I_mul_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ≠ 1 := by
  intro hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h_eq_c : (θ : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI (by linear_combination hk)
  have h_eq_r : θ = (k : ℝ) := Complex.ofReal_inj.mp h_eq_c
  rcases hθ with ⟨hpos, hlt⟩
  rw [h_eq_r] at hpos hlt
  have hk0 : (0 : ℤ) < k := Int.cast_pos.mp hpos
  have hk1 : k < 1 := by exact_mod_cast hlt
  omega

/-- Cauchy-type path independence equating the segment integral
`segmentIntegral a (a * exp (2πi θ))` of an entire function `f` with the circular-arc integral
over `0..θ`. -/
theorem segmentIntegral_arc_eq_intervalIntegral {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) (θ : ℝ) :
    segmentIntegral a (a * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f =
      ∫ t in (0 : ℝ)..θ,
        f (a * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) *
          (a * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) := by
  let γ : ℝ → ℂ := fun t ↦ a * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  let g : ℝ → ℂ := fun t ↦ originPrimitive f (γ t)
  have hγ_deriv : ∀ t : ℝ,
      HasDerivAt γ (a * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))
        t := fun t ↦ by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (s : ℂ))
        (2 * Real.pi * Complex.I) t := by
      simpa only [mul_one] using hof.const_mul (2 * Real.pi * Complex.I)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)))
        (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * (2 * Real.pi * Complex.I)) t :=
      (Complex.hasDerivAt_exp _).comp t hlin
    simpa only [γ, mul_comm (Complex.exp _) (2 * Real.pi * Complex.I)] using hexp.const_mul a
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt g (f (γ t) *
        (a * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))) t :=
    fun t _ ↦ ((hasDerivAt_originPrimitive hf (γ t)).comp t (hγ_deriv t))
  have hγ_cont : Continuous γ := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ f (γ t) *
      (a * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))))
      volume 0 θ := by
    refine ((hf.continuous.comp hγ_cont).mul ?_).intervalIntegrable 0 θ
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  have hseg : segmentIntegral a (a * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f =
      g θ - g 0 := by
    have hderiv : deriv (originPrimitive f) = f := funext (deriv_originPrimitive hf)
    have hsub := segmentIntegral_deriv_eq_sub (differentiable_originPrimitive hf)
      (a := a) (b := a * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))
    rw [hderiv] at hsub
    simpa only [g, γ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hsub
  rw [hseg, ← hftc]

/-- No entire function `f` can converge uniformly along arcs `m n * exp (2πi t)` (`t ∈ [0, θ]`,
`θ ∈ (0, 1)`) to a nonzero constant `a` while its segment integrals from `m n` to
`m n * exp (2πi θ)` tend to `0`, whenever `‖m n‖ → +∞`. -/
theorem not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero
    {m : ℕ → ℂ} (hm : Tendsto (fun n ↦ ‖m n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {a : ℂ} (ha : a ≠ 0) :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoUniformlyOn
        (fun n (t : ℝ) ↦ f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))
        (fun _ ↦ a) atTop (Set.Icc 0 θ) ∧
      Tendsto (fun n ↦ segmentIntegral (m n)
        (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f) atTop (𝓝 0) := by
  rintro ⟨f, hf, h_unif, h_int⟩
  set c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1
  have hc : c ≠ 0 := sub_ne_zero.mpr (exp_two_pi_I_mul_ne_one_of_mem_Ioo hθ)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set δ : ℝ := ‖a‖ * ‖c‖ / (4 * Real.pi)
  have hδ : 0 < δ := div_pos (mul_pos ha_pos hc_pos) (by positivity)
  have h_unif_ev := Metric.tendstoUniformlyOn_iff.mp h_unif δ hδ
  have h_norm_large : ∀ᶠ n in atTop, 1 ≤ (‖a‖ * ‖c‖ / 2) * ‖m n‖ :=
    ((hm.const_mul_atTop (by positivity : 0 < ‖a‖ * ‖c‖ / 2)).eventually_ge_atTop 1)
  have h_int_small : ∀ᶠ n in atTop,
      ‖segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f‖ < 1 :=
    h_int.norm.eventually (Iio_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))
  obtain ⟨n, hn_unif, hn_large, hn_small⟩ :=
    (h_unif_ev.and (h_norm_large.and h_int_small)).exists
  let w : ℝ → ℂ := fun t ↦
    m n * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
  have hw_cont : Continuous w := by fun_prop
  have hf_arc_cont :
      Continuous (fun t : ℝ ↦ f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) :=
    hf.continuous.comp (by fun_prop)
  have h_const_int :
      ∫ t in (0 : ℝ)..θ, a * w t = a * (m n * c) := by
    let h : ℝ → ℂ := fun t ↦ a * (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
    have hh_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt h (a * w t) t := fun t _ ↦ by
      have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (s : ℂ))
          (2 * Real.pi * Complex.I) t := by
        simpa only [mul_one] using hof.const_mul (2 * Real.pi * Complex.I)
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * (2 * Real.pi * Complex.I)) t :=
        (Complex.hasDerivAt_exp _).comp t hlin
      have hmul : HasDerivAt (fun s : ℝ ↦ m n * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)))
          (w t) t := by
        simpa only [w, mul_comm (Complex.exp _) (2 * Real.pi * Complex.I)] using
          hexp.const_mul (m n)
      exact hmul.const_mul a
    have hh_int : IntervalIntegrable (fun t : ℝ ↦ a * w t) volume 0 θ :=
      (continuous_const.mul hw_cont).intervalIntegrable 0 θ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hh_int
    simpa only [h, c, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_sub] using hftc
  have h_f_int :
      segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f =
        ∫ t in (0 : ℝ)..θ, f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) * w t :=
    segmentIntegral_arc_eq_intervalIntegral hf (m n) θ
  have h_sub_int :
      segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f -
          a * (m n * c) =
        ∫ t in (0 : ℝ)..θ,
          (f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - a) * w t := by
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) * w t)
        volume 0 θ :=
      (hf_arc_cont.mul hw_cont).intervalIntegrable 0 θ
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ a * w t) volume 0 θ :=
      (continuous_const.mul hw_cont).intervalIntegrable 0 θ
    rw [h_f_int, ← h_const_int, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have h_norm_sub :
      ‖segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f -
          a * (m n * c)‖ ≤ (‖a‖ * ‖c‖ / 2) * ‖m n‖ := by
    rw [h_sub_int]
    have h_bd : ∀ t ∈ Ι (0 : ℝ) θ,
        ‖(f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - a) * w t‖ ≤
          δ * (‖m n‖ * (2 * Real.pi)) := fun t ht ↦ by
      rw [Set.uIoc_of_le hθ.1.le] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) θ := Set.Ioc_subset_Icc_self ht
      have h_f_lt := hn_unif t ht_icc
      rw [dist_eq_norm, norm_sub_rev] at h_f_lt
      have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
            ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hw_norm : ‖w t‖ = ‖m n‖ * (2 * Real.pi) := by
        simp only [w, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, hexp_norm]
      rw [norm_mul, hw_norm]
      exact mul_le_mul_of_nonneg_right h_f_lt.le (by positivity)
    have h_int_le := intervalIntegral.norm_integral_le_of_norm_le_const h_bd
    have h_abs_θ : |θ - 0| ≤ 1 := by
      rw [sub_zero, abs_of_pos hθ.1]
      exact hθ.2.le
    calc ‖∫ t in (0 : ℝ)..θ,
          (f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - a) * w t‖
        ≤ (δ * (‖m n‖ * (2 * Real.pi))) * |θ - 0| := h_int_le
      _ ≤ (δ * (‖m n‖ * (2 * Real.pi))) * 1 :=
          mul_le_mul_of_nonneg_left h_abs_θ (by positivity)
      _ = (‖a‖ * ‖c‖ / 2) * ‖m n‖ := by
          dsimp only [δ]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
  have h_rev : ‖a * (m n * c)‖ -
      ‖segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f‖ ≤
        ‖segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f -
          a * (m n * c)‖ := by
    have htri := norm_sub_norm_le (a * (m n * c))
      (segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f)
    rwa [norm_sub_rev] at htri
  have h_amc : ‖a * (m n * c)‖ = ‖a‖ * ‖c‖ * ‖m n‖ := by
    rw [norm_mul, norm_mul]
    ring
  rw [h_amc] at h_rev
  linarith

/-- Cocompact-convergence variant of
`not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero`. -/
theorem not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero_cocompact
    {m : ℕ → ℂ} (hm : Tendsto m atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {a : ℂ} (ha : a ≠ 0) :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoUniformlyOn
        (fun n (t : ℝ) ↦ f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))
        (fun _ ↦ a) atTop (Set.Icc 0 θ) ∧
      Tendsto (fun n ↦ segmentIntegral (m n)
        (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f) atTop (𝓝 0) :=
  not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hm) hθ ha

/-- Supremum-norm formulation of
`not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero`. -/
theorem not_exists_entire_tendsto_sSup_arc_and_segmentIntegral_zero
    {m : ℕ → ℂ} (hm : Tendsto (fun n ↦ ‖m n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {a : ℂ} (ha : a ≠ 0) :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      Tendsto (fun n ↦ sSup
        ((fun t : ℝ ↦ ‖f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - a‖) ''
          Set.Icc 0 θ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ segmentIntegral (m n)
        (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f) atTop (𝓝 0) := by
  rintro ⟨f, hf, h_sup, h_int⟩
  refine not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero hm hθ ha
    ⟨f, hf, ?_, h_int⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_sup ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  set S : Set ℝ :=
    (fun s : ℝ ↦ ‖f (m n * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) - a‖) '' Set.Icc 0 θ
  have hf_cont : Continuous f := hf.continuous
  have hbdd : BddAbove S := (isCompact_Icc.image (by fun_prop)).bddAbove
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hS_lt : sSup S < ε := by
    have hdist := hN n hn
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS_nonneg), sub_zero] at hdist
  rw [dist_eq_norm, norm_sub_rev]
  exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hS_lt

/-- Cocompact-convergence variant of
`not_exists_entire_tendsto_sSup_arc_and_segmentIntegral_zero`. -/
theorem not_exists_entire_tendsto_sSup_arc_and_segmentIntegral_zero_cocompact
    {m : ℕ → ℂ} (hm : Tendsto m atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {a : ℂ} (ha : a ≠ 0) :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      Tendsto (fun n ↦ sSup
        ((fun t : ℝ ↦ ‖f (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - a‖) ''
          Set.Icc 0 θ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ segmentIntegral (m n)
        (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) f) atTop (𝓝 0) :=
  not_exists_entire_tendsto_sSup_arc_and_segmentIntegral_zero
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hm) hθ ha

end ArcIntegralObstruction

/-! ### Section 4: Base Non-Existence Proposition (`G 0 = 0` and `deriv G 0 ≠ 0`) -/

section BaseNonExistence

/-- **Base non-existence proposition**: if `lam : ℕ → ℂ` consists of nonzero terms with
`‖lam n‖ → +∞`, `θ ∈ (0, 1)`, and `G : ℂ → ℂ` is entire with `G 0 = 0` and `deriv G 0 ≠ 0`, then
`uniformTransSet lam θ G = ∅`. -/
theorem uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG0 : G 0 = 0) (hG'0 : deriv G 0 ≠ 0) :
    uniformTransSet lam θ G = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro F hF
  have hF_diff : Differentiable ℂ F := hF.1
  obtain ⟨φ, hφ_mono, -, hlim⟩ :=
    exists_strictMono_subseq_of_mem_uniformTransSet_of_deriv_ne_zero hlam_ne hθ.1 hG hG'0 hF
  set m : ℕ → ℂ := lam ∘ φ
  have hm_lim : Tendsto (fun n ↦ ‖m n‖) atTop atTop := hlam_lim.comp hφ_mono.tendsto_atTop
  have hlim_deriv : HasArcUniformLimit m θ (deriv F) (deriv G) :=
    hasArcUniformLimit_deriv hθ.1 hF_diff hG hlim
  have h_prim := tendstoUniformlyOn_arcPrimitiveSeq hθ.1 hF_diff hG hG0 hlim_deriv
    {(0 : ℂ)} isCompact_singleton
  have h_F_zero := hasArcUniformLimit_iff_unitArc.mp hlim {(0 : ℂ)} isCompact_singleton
  have h_seg_arc_tend : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitArc θ,
      ‖segmentIntegral 0 (m n * (t : ℂ)) (deriv F) + F 0‖ < ε := by
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp h_F_zero (ε / 2) (half_pos hε)
    have h2 := Metric.tendstoUniformlyOn_iff.mp h_prim (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with n hn1 hn2 t
    have h_eq : segmentIntegral 0 (m n * (t : ℂ)) (deriv F) + F 0 =
        (F (0 + m n * (t : ℂ)) - G 0) - (arcPrimitiveSeq θ m (deriv F) n (t, 0) - G 0) := by
      rw [arcPrimitiveSeq_eq_sub hF_diff n t 0]
      ring
    have hd1 := hn1 ((t : ℂ), (0 : ℂ)) ⟨t.2, Set.mem_singleton 0⟩
    have hd2 := hn2 (t, (0 : ℂ)) ⟨Set.mem_univ t, Set.mem_singleton 0⟩
    rw [dist_eq_norm, norm_sub_rev] at hd1 hd2
    calc ‖segmentIntegral 0 (m n * (t : ℂ)) (deriv F) + F 0‖
        = ‖(F (0 + m n * (t : ℂ)) - G 0) - (arcPrimitiveSeq θ m (deriv F) n (t, 0) - G 0)‖ := by
          rw [h_eq]
      _ ≤ ‖F (0 + m n * (t : ℂ)) - G 0‖ + ‖arcPrimitiveSeq θ m (deriv F) n (t, 0) - G 0‖ :=
          norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
      _ = ε := add_halves ε
  have h_seg_int_zero :
      Tendsto (fun n ↦ segmentIntegral (m n)
        (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) (deriv F)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_seg_arc_tend (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    let t₁ : unitArc θ := ⟨1, one_mem_unitArc hθ.1.le⟩
    let tθ : unitArc θ := ⟨Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)),
      exp_two_pi_I_mul_mem_unitArc ⟨hθ.1.le, le_rfl⟩⟩
    have h_split :
        segmentIntegral (m n) (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) (deriv F) =
          (segmentIntegral 0 (m n * (tθ : ℂ)) (deriv F) + F 0) -
            (segmentIntegral 0 (m n * (t₁ : ℂ)) (deriv F) + F 0) := by
      have hadj := segmentIntegral_add_adjacent_of_differentiable hF_diff.deriv
        (m n) 0 (m n * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))
      rw [← hadj, segmentIntegral_symm 0 (m n)]
      simp only [t₁, tθ, mul_one]
      ring
    rw [dist_zero_right, h_split]
    calc ‖(segmentIntegral 0 (m n * (tθ : ℂ)) (deriv F) + F 0) -
          (segmentIntegral 0 (m n * (t₁ : ℂ)) (deriv F) + F 0)‖
        ≤ ‖segmentIntegral 0 (m n * (tθ : ℂ)) (deriv F) + F 0‖ +
          ‖segmentIntegral 0 (m n * (t₁ : ℂ)) (deriv F) + F 0‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN n hn tθ) (hN n hn t₁)
      _ = ε := add_halves ε
  have h_deriv_unif :
      TendstoUniformlyOn
        (fun n (t : ℝ) ↦ deriv F (m n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))
        (fun _ ↦ deriv G 0) atTop (Set.Icc 0 θ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (hlim_deriv {(0 : ℂ)} isCompact_singleton) ε hε
    filter_upwards [hu] with n hn t ht
    simpa only [zero_add] using hn (t, (0 : ℂ)) ⟨ht, Set.mem_singleton 0⟩
  exact not_exists_entire_tendstoUniformlyOn_arc_and_segmentIntegral_zero hm_lim hθ hG'0
    ⟨deriv F, hF_diff.deriv, h_deriv_unif, h_seg_int_zero⟩

/-- Cocompact-convergence variant of
`uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`. -/
theorem uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG0 : G 0 = 0) (hG'0 : deriv G 0 ≠ 0) :
    uniformTransSet lam θ G = ∅ :=
  uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ hG hG0 hG'0

/-- Bundled `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` form of
`uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`. -/
theorem entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)}
    (hG0 : TauCeti.HolomorphicFunctions.extend G 0 = 0)
    (hG'0 : deriv (TauCeti.HolomorphicFunctions.extend G) 0 ≠ 0) :
    entireUniformTransSet lam θ G = ∅ :=
  entireUniformTransSet_eq_empty_iff.mpr <|
    uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero hlam_ne hlam_lim hθ
      (TauCeti.HolomorphicFunctions.differentiable_extend G) hG0 hG'0

/-- Cocompact-convergence variant of
`entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero`. -/
theorem entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)}
    (hG0 : TauCeti.HolomorphicFunctions.extend G 0 = 0)
    (hG'0 : deriv (TauCeti.HolomorphicFunctions.extend G) 0 ≠ 0) :
    entireUniformTransSet lam θ G = ∅ :=
  entireUniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ hG0 hG'0

end BaseNonExistence

end Papers.arxiv_2203_00005
