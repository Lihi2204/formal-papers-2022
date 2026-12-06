module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs
public import Papers.arxiv_2209_12845.LandauSingularity
public import Papers.arxiv_2209_12845.PrimePowerDecomposition

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Converse of Theorem 3 and Non-RH Oscillations for $k > 0$ (`arXiv:2209.12845`)

This module formalizes the minimal-ordinate nontrivial zero singularity argument for
`logZetaSeries` and proves:

1. The `(2) → (1)` converse of Theorem 3 (`theorem3_converse`): for every $k > 0$, if
   $\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+))\,dt < 0$ for all sufficiently large $x$,
   then the Riemann Hypothesis holds.
2. The non-RH half of Theorem 1 for $k > 0$ (`theorem1_non_rh_pos`): assuming
   $\neg \mathrm{RiemannHypothesis}$ ($1/2 < \theta_0$), for every $k > 0$ and $\epsilon > 0$,
   $\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \Omega_{\pm}(x^{\theta_0 + k - \epsilon})$.

## Main declarations

- `Papers.arxiv_2209_12845.theorem3_converse`: `(2) → (1)` converse of Theorem 3 for all
  $k > 0$.
- `Papers.arxiv_2209_12845.theorem1_non_rh_pos`: non-RH half of Theorem 1 for $k > 0$.

## Source correspondence

- `main.tex` (lines 357–401, Section 3):
  `theorem3_converse`.
- `main.tex` (lines 39–45, 58, Theorem 1):
  `theorem1_non_rh_pos`.

## Formalization Notes

None in this module.
-/

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Minimal-Ordinate Zero Singularity (`main.tex:375–381`) -/

private lemma logZetaSeries_ofReal_im (u : ℝ) : (logZetaSeries (u : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [logZetaSeries_def]; unfold LSeries; rw [Complex.conj_tsum]; refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with hn | hn
  · simp [LSeries.term, hn]
  · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div, map_div₀]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]

private lemma exists_minimal_im_zeta_zero {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < zetaZeroSupRe) :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧
      zetaZeroSupRe - ε < ρ.re ∧ 0 < ρ.im ∧
      ∀ w : ℂ, zetaZeroSupRe - ε < w.re → 0 < w.im → w.im < ρ.im → riemannZeta w ≠ 0 := by
  obtain ⟨ρ₁, hre0, hre1, hζ₁, hgt₁⟩ :=
    exists_zero_lt_re_of_lt_zetaZeroSupRe (by linarith : zetaZeroSupRe - ε < zetaZeroSupRe)
  have him_ne : ρ₁.im ≠ 0 := fun h0 ↦ by
    have hlt := (Complex.lt_def.mp (TauCeti.riemannZeta_lt_zero hre0 hre1)).1
    have heq : (ρ₁.re : ℂ) = ρ₁ := Complex.ext rfl (by simp [h0])
    rw [heq, hζ₁, zero_re] at hlt; exact lt_irrefl _ hlt
  obtain ⟨ρ₂, hρ₂_re0, hρ₂_re1, hρ₂_ζ, hρ₂_gt, hρ₂_im⟩ :
      ∃ ρ₂ : ℂ, 0 < ρ₂.re ∧ ρ₂.re < 1 ∧ riemannZeta ρ₂ = 0 ∧
        zetaZeroSupRe - ε < ρ₂.re ∧ 0 < ρ₂.im := by
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · refine ⟨conj ρ₁, by simpa using hre0, by simpa using hre1, ?_, by simpa using hgt₁,
        by simpa using hneg⟩
      rw [riemannZeta_conj, hζ₁, map_zero]
    · exact ⟨ρ₁, hre0, hre1, hζ₁, hgt₁, hpos⟩
  let S : Set ℂ := {z : ℂ | TauCeti.LFunctions.zetaEntireCompletion z = 0 ∧ |z.im| ≤ ρ₂.im} ∩
    {z : ℂ | zetaZeroSupRe - ε < z.re ∧ 0 < z.im}
  have hS_fin : S.Finite :=
    (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip ρ₂.im).inter_of_left _
  have hρ₂_mem : ρ₂ ∈ hS_fin.toFinset := by
    rw [Set.Finite.mem_toFinset]; refine ⟨⟨?_, by rw [abs_of_pos hρ₂_im]⟩, hρ₂_gt, hρ₂_im⟩
    exact (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hρ₂_re0 (fun h1 ↦ by
      rw [h1, one_re] at hρ₂_re1; linarith)).mpr hρ₂_ζ
  obtain ⟨ρ, hρ_mem, hρ_min⟩ :=
    Finset.exists_min_image hS_fin.toFinset (fun z : ℂ ↦ z.im) ⟨ρ₂, hρ₂_mem⟩
  rw [Set.Finite.mem_toFinset] at hρ_mem
  have hρ_re0 : 0 < ρ.re := by linarith [hρ_mem.2.1]
  have hρ_re1 : ρ.re < 1 := by
    by_contra hge; push Not at hge; have hξ := hρ_mem.1.1
    exact riemannZeta_ne_zero_of_one_le_re hge
      ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hρ_re0
        (fun h1 ↦ by subst h1; simp at hξ)).mp hξ)
  refine ⟨ρ, hρ_re0, hρ_re1, ?_, hρ_mem.2.1, hρ_mem.2.2, fun w hw_re hw_im0 hw_im_lt hw_ζ ↦ ?_⟩
  · exact (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hρ_re0 (fun h1 ↦ by
      rw [h1, one_re] at hρ_re1; linarith)).mp hρ_mem.1.1
  · have hw_re0 : 0 < w.re := by linarith
    have hw_re1 : w.re < 1 := by
      by_contra hge; push Not at hge; exact riemannZeta_ne_zero_of_one_le_re hge hw_ζ
    have hw_mem : w ∈ hS_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨(Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hw_re0 (fun h1 ↦ by
          rw [h1, one_re] at hw_re1; linarith)).mpr hw_ζ, ?_⟩, hw_re, hw_im0⟩
      rw [abs_of_pos hw_im0]; exact (hw_im_lt.trans_le ((le_abs_self ρ.im).trans hρ_mem.1.2)).le
    exact not_le_of_gt hw_im_lt (hρ_min w hw_mem)

private lemma logDeriv_riemannZeta_eq_sub_logDeriv_riemannZeta₁ {w : ℂ}
    (hw1 : w ≠ 1) (hζ : riemannZeta w ≠ 0) :
    logDeriv riemannZeta w = -(w - 1)⁻¹ + logDeriv riemannZeta₁ w := by
  have hw_sub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hζ₁_ne : riemannZeta₁ w ≠ 0 := by
    rw [riemannZeta_eq_inv_sub_mul hw1] at hζ; intro h0; simp [h0] at hζ
  have hev : riemannZeta₁ =ᶠ[𝓝 w] fun z : ℂ ↦ (z - 1) * riemannZeta z :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw1) fun z hz ↦ by
      rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
  have hd2 := (((hasDerivAt_id w).sub_const (1 : ℂ)).mul
    (differentiableAt_riemannZeta hw1).hasDerivAt).congr_of_eventuallyEq hev
  rw [logDeriv_apply, logDeriv_apply, hd2.deriv, riemannZeta_eq_inv_sub_mul hw1]
  simp only [id_eq]; field_simp [hw_sub, hζ, hζ₁_ne]; ring

private lemma riemannZeta₁_ofReal_pos {u : ℝ} (hu : 0 < u) :
    0 < (riemannZeta₁ (u : ℂ)).re ∧ (riemannZeta₁ (u : ℂ)).im = 0 := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have h1 : (u : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
    have hζ_im : (riemannZeta (u : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [← riemannZeta_conj, conj_ofReal])
    have hζ_re : (riemannZeta (u : ℂ)).re < 0 := by
      simpa using (Complex.lt_def.mp (TauCeti.riemannZeta_lt_zero hu hlt)).1
    have heq : riemannZeta₁ (u : ℂ) = ((u : ℂ) - 1) * riemannZeta (u : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul h1, mul_inv_cancel_left₀ (sub_ne_zero.mpr h1)]
    rw [heq]; refine ⟨by simp [hζ_im]; nlinarith, by simp [hζ_im]⟩
  · simp [riemannZeta₁_one]
  · have h1 : (u : ℂ) ≠ 1 := by exact_mod_cast hgt.ne'
    have hlog_im := logZetaSeries_ofReal_im u
    have hζ_eq : riemannZeta (u : ℂ) = ((Real.exp (logZetaSeries (u : ℂ)).re : ℝ) : ℂ) := by
      rw [← exp_logZetaSeries (by simpa using hgt), Complex.ofReal_exp,
        ← (Complex.ext rfl (by simp [hlog_im]) :
          logZetaSeries (u : ℂ) = ((logZetaSeries (u : ℂ)).re : ℂ))]
    have heq : riemannZeta₁ (u : ℂ) = ((u : ℂ) - 1) * riemannZeta (u : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul h1, mul_inv_cancel_left₀ (sub_ne_zero.mpr h1)]
    rw [heq, hζ_eq]; refine ⟨?_, by simp⟩
    simp only [mul_re, sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_self,
      mul_zero, sub_zero]
    exact mul_pos (by linarith) (Real.exp_pos _)

private lemma isOpen_box (a b c d : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private lemma convex_box (a b c d : ℝ) :
    Convex ℝ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} :=
  (convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))

private lemma meromorphicOrderAt_riemannZeta₁_pos {ρ : ℂ} (hρ1 : ρ.re < 1)
    (hρ_ζ : riemannZeta ρ = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ meromorphicOrderAt riemannZeta₁ ρ = (n : WithTop ℤ) := by
  have han := differentiable_riemannZeta₁.analyticAt ρ
  have hne_top : meromorphicOrderAt riemannZeta₁ ρ ≠ ⊤ := by
    intro htop
    have hev := meromorphicOrderAt_eq_top_iff.mp htop
    have h0 := (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ ρ) hev.frequently
      (Set.mem_univ (1 : ℂ))
    rw [riemannZeta₁_one] at h0; exact one_ne_zero h0
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hm_nn : 0 ≤ m := by
    have := han.meromorphicOrderAt_nonneg; rw [← hm] at this; exact WithTop.coe_le_coe.mp this
  lift m to ℕ using hm_nn; refine ⟨m, ?_, hm.symm⟩
  by_contra h0; push Not at h0; interval_cases m
  have hζ₁0 : riemannZeta₁ ρ = 0 := by
    have hne1 : ρ ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hρ1; linarith
    rw [riemannZeta_eq_inv_sub_mul hne1] at hρ_ζ
    exact (mul_eq_zero.mp hρ_ζ).resolve_left (inv_ne_zero (sub_ne_zero.mpr hne1))
  exact (han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hm.symm) hζ₁0

private lemma false_of_deriv_eqOn_lower_box_logDeriv_riemannZeta₁
    {ρ k : ℂ} {δ : ℝ} (hδ : 0 < δ) (_hδ_y : δ < ρ.im) (hρ1 : ρ.re < 1) (hρ_ζ : riemannZeta ρ = 0)
    {R g_rest : ℂ → ℂ} (hR_an : AnalyticAt ℂ R (ρ + k)) (hg_cont : ContinuousAt g_rest (ρ + k))
    (heq : ∀ z : ℂ, (ρ + k).re - δ < z.re → z.re < (ρ + k).re + δ →
      (ρ + k).im - δ < z.im → z.im < (ρ + k).im →
      deriv R z = logDeriv riemannZeta₁ (z - k) - g_rest z) :
    False := by
  let s₀ : ℂ := ρ + k
  obtain ⟨n, hn1, hord⟩ := meromorphicOrderAt_riemannZeta₁_pos hρ1 hρ_ζ
  obtain ⟨g_loc, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (differentiable_riemannZeta₁.analyticAt ρ).meromorphicAt hord
  let q : ℕ → ℝ := fun j ↦ δ / ((j + 2 : ℕ) : ℝ)
  let seq : ℕ → ℂ := fun j ↦ s₀ - (q j : ℂ) * I
  have hseq_tendsto : Tendsto seq atTop (𝓝 s₀) := by
    have h1 : Tendsto q atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa [seq] using tendsto_const_nhds.sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
  have hseq_ne : ∀ j : ℕ, seq j ≠ s₀ := fun j h ↦ by
    have him : (seq j).im = s₀.im := congrArg Complex.im h
    simp only [seq, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, sub_eq_self] at him
    exact (div_pos hδ (by positivity) : 0 < q j).ne' him
  have hseq_box : ∀ j : ℕ, s₀.re - δ < (seq j).re ∧ (seq j).re < s₀.re + δ ∧
      s₀.im - δ < (seq j).im ∧ (seq j).im < s₀.im := fun j ↦ by
    have hq_pos : 0 < q j := div_pos hδ (by positivity)
    have hq_lt : q j < δ := div_lt_self hδ (by exact_mod_cast (show 1 < j + 2 by omega))
    have hre : (seq j).re = s₀.re := by simp [seq]
    have him : (seq j).im = s₀.im - q j := by simp [seq]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hlim_lhs : Tendsto (fun j : ℕ ↦ (seq j - s₀) * deriv R (seq j)) atTop (𝓝 0) := by
    simpa using (hseq_tendsto.sub (tendsto_const_nhds (x := s₀))).mul
      (hR_an.deriv.continuousAt.tendsto.comp hseq_tendsto)
  have hlim_rhs : Tendsto (fun j : ℕ ↦ (seq j - s₀) *
      (logDeriv riemannZeta₁ (seq j - k) - g_rest (seq j))) atTop (𝓝 (n : ℂ)) := by
    have htend_sub : Tendsto (fun j : ℕ ↦ seq j - k) atTop (𝓝[≠] ρ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [s₀] using hseq_tendsto.sub (tendsto_const_nhds (x := k)),
        Filter.Eventually.of_forall fun j h ↦ by
          simp only [Set.mem_singleton_iff] at h
          exact hseq_ne j (by dsimp only [s₀]; linear_combination h)⟩
    have hterm1 : Tendsto (fun j : ℕ ↦ (seq j - s₀) * logDeriv riemannZeta₁ (seq j - k))
        atTop (𝓝 (n : ℂ)) := by
      have hev1 : (fun j : ℕ ↦ (seq j - s₀) * logDeriv riemannZeta₁ (seq j - k)) =ᶠ[atTop]
          fun j : ℕ ↦ (n : ℂ) + (seq j - s₀) * logDeriv g_loc (seq j - k) := by
        filter_upwards [htend_sub.eventually hgerm] with j hj
        have hsub_eq : seq j - k - ρ = seq j - s₀ := by dsimp only [s₀]; ring
        rw [hj, hsub_eq]
        calc (seq j - s₀) * ((n : ℂ) * (seq j - s₀)⁻¹ + logDeriv g_loc (seq j - k))
            = (n : ℂ) * ((seq j - s₀) * (seq j - s₀)⁻¹) +
                (seq j - s₀) * logDeriv g_loc (seq j - k) := by ring
          _ = (n : ℂ) + (seq j - s₀) * logDeriv g_loc (seq j - k) := by
              rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hseq_ne j)), mul_one]
      have hlogg_cont : ContinuousAt (logDeriv g_loc) ρ :=
        (AnalyticAt.logDeriv hg_an hg_ne).continuousAt
      refine Tendsto.congr' hev1.symm ?_
      simpa using (tendsto_const_nhds (x := (n : ℂ))).add
        ((hseq_tendsto.sub (tendsto_const_nhds (x := s₀))).mul
          (hlogg_cont.tendsto.comp
            (by simpa [s₀] using hseq_tendsto.sub (tendsto_const_nhds (x := k)))))
    have hterm2 : Tendsto (fun j : ℕ ↦ (seq j - s₀) * g_rest (seq j)) atTop (𝓝 0) := by
      simpa using (hseq_tendsto.sub (tendsto_const_nhds (x := s₀))).mul
        (hg_cont.tendsto.comp hseq_tendsto)
    simpa [mul_sub] using hterm1.sub hterm2
  have heq_seq : (fun j : ℕ ↦ (seq j - s₀) * deriv R (seq j)) =
      fun j : ℕ ↦ (seq j - s₀) * (logDeriv riemannZeta₁ (seq j - k) - g_rest (seq j)) := by
    ext j; obtain ⟨h1, h2, h3, h4⟩ := hseq_box j; rw [heq (seq j) h1 h2 h3 h4]
  rw [heq_seq] at hlim_lhs
  exact (Nat.cast_ne_zero.mpr (by omega)).symm (tendsto_nhds_unique hlim_lhs hlim_rhs)

private lemma not_exists_holomorphic_extension_logZeta_sub
    {k ε : ℝ} (_hk : 0 ≤ k) (hε : 0 < ε) (hε_lt : ε < zetaZeroSupRe)
    {G_sub H_reg R : ℂ → ℂ} {V U_reg : Set ℂ}
    (hVopen : IsOpen V) (hVsub : {s : ℂ | zetaZeroSupRe + k - ε < s.re} ⊆ V)
    (hRdiff : DifferentiableOn ℂ R V)
    (hReq : ∀ s : ℂ, k + 1 < s.re → R s = logZetaSeries (s - (k : ℂ)) - G_sub s)
    (hG_deriv : ∀ z : ℂ, k + 1 < z.re →
      HasDerivAt G_sub (-((z - ((k + 1 : ℝ) : ℂ))⁻¹) + H_reg z) z)
    (hU_open : IsOpen U_reg) (hH_an : AnalyticOnNhd ℂ H_reg U_reg)
    (hU_ray : ∀ x : ℝ, zetaZeroSupRe + k - ε < x → ((x : ℝ) : ℂ) ∈ U_reg)
    (hU_strip : ∀ y₀ : ℝ, 0 < y₀ →
      (∀ w : ℂ, zetaZeroSupRe - ε < w.re → 0 < w.im → w.im < y₀ → riemannZeta w ≠ 0) →
      ∀ z : ℂ, zetaZeroSupRe + k - ε < z.re → |z.im| ≤ y₀ → z.im ≠ 0 → z ∈ U_reg) :
    False := by
  obtain ⟨ρ, _, hρ1, hρ_ζ, hρ_re, hρ_im, hρ_min⟩ := exists_minimal_im_zeta_zero hε hε_lt
  let s₀ : ℂ := ρ + (k : ℂ); let x₀ : ℝ := s₀.re; let y₀ : ℝ := s₀.im
  have hx₀ : x₀ = ρ.re + k := by simp [s₀, x₀]
  have hy₀ : y₀ = ρ.im := by simp [s₀, y₀]
  have hx₀_gt : zetaZeroSupRe + k - ε < x₀ := by linarith
  have hx₀_lt : x₀ < k + 1 := by linarith
  let U_nz : Set ℂ := {z : ℂ | riemannZeta₁ (z - (k : ℂ)) ≠ 0} ∩ U_reg
  have hU_nz_open : IsOpen U_nz :=
    (isOpen_ne.preimage (differentiable_riemannZeta₁.continuous.comp
      (continuous_id.sub continuous_const))).inter hU_open
  have hK_sub : Complex.ofReal '' Set.Icc x₀ (k + 2) ⊆ U_nz := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (riemannZeta₁_ofReal_pos (by linarith [hx.1] : 0 < x - k)).1
    refine ⟨fun h0 ↦ ?_, hU_ray x (by linarith [hx.1])⟩
    have : riemannZeta₁ (((x - k : ℝ) : ℂ)) = 0 := by convert h0 using 2; push_cast; ring
    rw [this, zero_re] at h1; linarith
  obtain ⟨r₁, hr₁_pos, hr₁_thick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hU_nz_open hK_sub
  let δ : ℝ := min (min (r₁ / 2) ((x₀ - (zetaZeroSupRe + k - ε)) / 2))
    (min ((k + 1 - x₀) / 2) (y₀ / 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hr₁_pos) (by linarith)) (lt_min (by linarith) (by linarith))
  have hδ_lo : zetaZeroSupRe + k - ε < x₀ - δ := by
    have : δ ≤ (x₀ - (zetaZeroSupRe + k - ε)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_hi : x₀ + δ < k + 1 := by
    have : δ ≤ (k + 1 - x₀) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hδ_y : δ < y₀ := by
    have : δ ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let R_h : Set ℂ := {z : ℂ | x₀ - δ < z.re ∧ z.re < k + 2 + δ ∧ -δ < z.im ∧ z.im < δ}
  let R_v : Set ℂ := {z : ℂ | x₀ - δ < z.re ∧ z.re < x₀ + δ ∧ -δ < z.im ∧ z.im < y₀}
  have hx₀_mem : ((x₀ : ℝ) : ℂ) ∈ R_h ∩ R_v :=
    ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩,
     ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩⟩
  have hW_sub_V : R_h ∪ R_v ⊆ V := by
    rintro z (hz | hz) <;> exact hVsub (by simp only [Set.mem_ofPred_eq]; linarith [hz.1])
  have hW_sub_Unz : R_h ∪ R_v ⊆ U_nz := by
    rintro z (hz | hz)
    · let p : ℝ := max x₀ (min (k + 2) z.re)
      have hp_mem : p ∈ Set.Icc x₀ (k + 2) :=
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hdist : dist z ((p : ℝ) : ℂ) < r₁ := by
        have hre_bd : |z.re - p| ≤ δ := by
          rw [abs_le]; dsimp only [p]; rw [max_def, min_def]
          split_ifs <;> constructor <;> linarith [hz.1, hz.2.1]
        have hδ_r₁ : δ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        calc dist z ((p : ℝ) : ℂ) ≤ |z.re - p| + |z.im| := by
              rw [dist_eq_norm]; simpa using Complex.norm_le_abs_re_add_abs_im (z - ((p : ℝ) : ℂ))
          _ < δ + δ := add_lt_add_of_le_of_lt hre_bd (abs_lt.mpr ⟨hz.2.2.1, hz.2.2.2⟩)
          _ ≤ r₁ / 2 + r₁ / 2 := add_le_add hδ_r₁ hδ_r₁
          _ = r₁ := add_halves r₁
      exact hr₁_thick (Metric.mem_thickening_iff.mpr ⟨(p : ℂ), ⟨p, hp_mem, rfl⟩, hdist⟩)
    · have hζ1 : riemannZeta (z - (k : ℂ)) ≠ 0 := by
        intro h0
        have hw_re : zetaZeroSupRe - ε < (z - (k : ℂ)).re := by simp; linarith [hz.1, hx₀]
        have hw_re0 : 0 < (z - (k : ℂ)).re := by linarith
        have hw_re1 : (z - (k : ℂ)).re < 1 := by
          by_contra hge; push Not at hge; exact riemannZeta_ne_zero_of_one_le_re hge h0
        have him : (z - (k : ℂ)).im ≠ 0 := fun hi ↦ by
          have hlt := (Complex.lt_def.mp (TauCeti.riemannZeta_lt_zero hw_re0 hw_re1)).1
          have heq : ((z - (k : ℂ)).re : ℂ) = z - (k : ℂ) := Complex.ext rfl (by simp [hi])
          rw [heq, h0, zero_re] at hlt; exact lt_irrefl _ hlt
        rcases lt_or_gt_of_ne him with hneg | hpos
        · refine hρ_min (conj (z - (k : ℂ))) (by simpa using hw_re) (by simpa using hneg) ?_ ?_
          · simp; linarith [hz.2.2.1, hδ_y, hy₀]
          · rw [riemannZeta_conj, h0, map_zero]
        · exact hρ_min (z - (k : ℂ)) hw_re hpos (by simp; linarith [hz.2.2.2, hy₀]) h0
      refine ⟨?_, ?_⟩
      · rw [riemannZeta_eq_inv_sub_mul (fun h1 ↦ by
          have hre := congrArg Complex.re h1; simp at hre; linarith [hz.2.1, hx₀])] at hζ1
        intro h0; simp [h0] at hζ1
      · by_cases him0 : z.im = 0
        · have heq : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him0])
          rw [heq]; exact hU_ray z.re (by linarith [hz.1, hx₀])
        · exact hU_strip ρ.im hρ_im
            (fun w hw_re hw_im0 hw_im_lt ↦ hρ_min w (by linarith) hw_im0 hw_im_lt)
            z (by linarith [hz.1, hx₀])
            (abs_le.mpr ⟨by linarith [hz.2.2.1, hδ_y, hy₀], by linarith [hz.2.2.2, hy₀]⟩) him0
  let M : ℂ → ℂ := fun z ↦ logDeriv riemannZeta₁ (z - (k : ℂ)) - H_reg z
  have hM_an : AnalyticOnNhd ℂ M (R_h ∪ R_v) := by
    intro z hz
    have hf_an : AnalyticAt ℂ (fun w : ℂ ↦ w - (k : ℂ)) z :=
      (analyticAt_id (𝕜 := ℂ)).sub (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (k : ℂ)) z)
    have hg_an := AnalyticAt.logDeriv
      (differentiable_riemannZeta₁.analyticAt _) (hW_sub_Unz hz).1
    exact (AnalyticAt.comp (f := fun w : ℂ ↦ w - (k : ℂ)) hg_an hf_an).sub
      (hH_an z (hW_sub_Unz hz).2)
  have heq_right : Set.EqOn (deriv R) M (R_h ∪ R_v) := by
    refine ((hRdiff.mono hW_sub_V).analyticOnNhd
      ((isOpen_box _ _ _ _).union
        (isOpen_box _ _ _ _))).deriv.eqOn_of_preconnected_of_frequently_eq
      hM_an
      ((convex_box _ _ _ _).isPreconnected.union' ⟨((x₀ : ℝ) : ℂ), hx₀_mem⟩
        (convex_box _ _ _ _).isPreconnected)
      (Or.inl ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩ :
        ((k + 2 : ℝ) : ℂ) ∈ R_h ∪ R_v) ?_
    have hopen_gt : IsOpen {z : ℂ | k + 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    refine (Filter.eventuallyEq_of_mem
      (hopen_gt.mem_nhds (by simp : ((k + 2 : ℝ) : ℂ) ∈ {z : ℂ | k + 1 < z.re}))
      fun z hz ↦ ?_).filter_mono nhdsWithin_le_nhds |>.frequently
    have hz_gt : k + 1 < z.re := hz
    have hev_R : R =ᶠ[𝓝 z] fun w : ℂ ↦ logZetaSeries (w - (k : ℂ)) - G_sub w :=
      Filter.eventuallyEq_of_mem (hopen_gt.mem_nhds hz) fun w hw ↦ hReq w hw
    have hd1 : HasDerivAt (fun w : ℂ ↦ logZetaSeries (w - (k : ℂ)))
        (logDeriv riemannZeta (z - (k : ℂ)) * 1) z :=
      (hasDerivAt_logZetaSeries (by simp; linarith)).comp z ((hasDerivAt_id z).sub_const (k : ℂ))
    have hsub_d : HasDerivAt (fun w : ℂ ↦ logZetaSeries (w - (k : ℂ)) - G_sub w)
        (logDeriv riemannZeta (z - (k : ℂ)) * 1 -
          (-((z - ((k + 1 : ℝ) : ℂ))⁻¹) + H_reg z)) z :=
      hd1.sub (hG_deriv z hz_gt)
    rw [hev_R.deriv_eq, hsub_d.deriv]
    have hz1 : z - (k : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [logDeriv_riemannZeta_eq_sub_logDeriv_riemannZeta₁ hz1
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))]
    dsimp only [M]
    have hsub_eq : z - (k : ℂ) - 1 = z - ((k + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub_eq]; ring
  have hs₀_reg : s₀ ∈ U_reg := hU_strip ρ.im hρ_im
    (fun w hw_re hw_im0 hw_im_lt ↦ hρ_min w (by linarith) hw_im0 hw_im_lt)
    s₀ (by dsimp only [s₀]; simp; linarith)
    (abs_le.mpr ⟨by dsimp only [s₀]; simp; linarith, by dsimp only [s₀]; simp⟩)
    (by dsimp only [s₀]; simp; linarith)
  exact false_of_deriv_eqOn_lower_box_logDeriv_riemannZeta₁ hδ_pos (by linarith [hδ_y, hy₀])
    hρ1 hρ_ζ ((hRdiff.analyticOnNhd hVopen) s₀ (hVsub (by dsimp only [s₀]; simp; linarith)))
    (hH_an s₀ hs₀_reg).continuousAt
    (fun z h1 h2 h3 h4 ↦ heq_right (Or.inr ⟨by dsimp only [x₀, s₀] at *; exact h1,
      by dsimp only [x₀, s₀] at *; exact h2,
      by dsimp only [y₀] at hδ_y; linarith,
      by dsimp only [y₀, s₀] at *; exact h4⟩))

private lemma logZeta_div_props {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    let G_sub : ℂ → ℂ := fun s ↦ logZetaSeries (s / ((k + 1 : ℝ) : ℂ))
    let H_reg : ℂ → ℂ := fun z ↦
      ((k + 1 : ℝ) : ℂ)⁻¹ * logDeriv riemannZeta₁ (z / ((k + 1 : ℝ) : ℂ))
    let U_reg : Set ℂ := {z : ℂ | riemannZeta₁ (z / ((k + 1 : ℝ) : ℂ)) ≠ 0}
    (∀ z : ℂ, k + 1 < z.re → HasDerivAt G_sub (-((z - ((k + 1 : ℝ) : ℂ))⁻¹) + H_reg z) z) ∧
    IsOpen U_reg ∧ AnalyticOnNhd ℂ H_reg U_reg ∧
    (∀ x : ℝ, k < x → ((x : ℝ) : ℂ) ∈ U_reg) ∧
    (∀ y₀ : ℝ, 0 < y₀ →
      (∀ w : ℂ, zetaZeroSupRe - ε < w.re → 0 < w.im → w.im < y₀ → riemannZeta w ≠ 0) →
      ∀ z : ℂ, zetaZeroSupRe + k - ε < z.re → |z.im| ≤ y₀ → z.im ≠ 0 → z ∈ U_reg) := by
  set c₁ : ℝ := k + 1
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₁_ne : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz_div : 1 < (z / (c₁ : ℂ)).re := by
      rw [Complex.div_ofReal_re, lt_div_iff₀ hc₁]; dsimp only [c₁]; linarith
    have hd := (hasDerivAt_logZetaSeries hz_div).comp z ((hasDerivAt_id z).div_const (c₁ : ℂ))
    simp only [id_eq] at hd
    have hz2 : z / (c₁ : ℂ) ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hz_div; linarith
    refine hd.congr_deriv ?_
    rw [logDeriv_riemannZeta_eq_sub_logDeriv_riemannZeta₁ hz2
      (riemannZeta_ne_zero_of_one_le_re hz_div.le)]
    have h2 : (c₁ : ℂ) * (z / (c₁ : ℂ) - 1) = z - (c₁ : ℂ) := by field_simp [hc₁_ne]
    calc (-(z / (c₁ : ℂ) - 1)⁻¹ + logDeriv riemannZeta₁ (z / (c₁ : ℂ))) * (1 / (c₁ : ℂ))
        = -((c₁ : ℂ) * (z / (c₁ : ℂ) - 1))⁻¹ +
            ((c₁ : ℂ))⁻¹ * logDeriv riemannZeta₁ (z / (c₁ : ℂ)) := by
          rw [one_div, mul_inv]; ring
      _ = -((z - (c₁ : ℂ))⁻¹) + ((c₁ : ℂ))⁻¹ * logDeriv riemannZeta₁ (z / (c₁ : ℂ)) := by rw [h2]
  · exact isOpen_ne.preimage
      (differentiable_riemannZeta₁.continuous.comp (continuous_id.div_const (c₁ : ℂ)))
  · intro z hz
    have hf_an : AnalyticAt ℂ (fun w : ℂ ↦ w / (c₁ : ℂ)) z :=
      (analyticAt_id (𝕜 := ℂ)).div
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (c₁ : ℂ)) z) hc₁_ne
    have hg_an := AnalyticAt.logDeriv
      (differentiable_riemannZeta₁.analyticAt _) hz
    exact analyticAt_const.mul (AnalyticAt.comp (f := fun w : ℂ ↦ w / (c₁ : ℂ)) hg_an hf_an)
  · intro x hx h0
    have hp := (riemannZeta₁_ofReal_pos (div_pos (by linarith) hc₁)).1
    have : riemannZeta₁ (((x / c₁ : ℝ) : ℂ)) = 0 := by convert h0 using 2; push_cast; ring
    rw [this, zero_re] at hp; linarith
  · intro y₀ hy₀ hρ_min z hz_re hz_im him0 h0
    have hmem1 : z / (c₁ : ℂ) ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.im h1
      rw [Complex.div_ofReal_im, one_im, div_eq_zero_iff] at this
      exact him0 (this.resolve_right hc₁.ne')
    have hζ0 : riemannZeta (z / (c₁ : ℂ)) = 0 := by
      have heq := riemannZeta_eq_inv_sub_mul hmem1; rw [h0, mul_zero] at heq; exact heq
    have hw_re : zetaZeroSupRe - ε < (z / (c₁ : ℂ)).re := by
      rw [Complex.div_ofReal_re, lt_div_iff₀ hc₁]
      have hsup1 : zetaZeroSupRe ≤ 1 := zetaZeroSupRe_le_one
      have hε_lt1 : zetaZeroSupRe - ε < 1 := by linarith
      dsimp only [c₁]; nlinarith
    have hw_im_lt : |(z / (c₁ : ℂ)).im| < y₀ := by
      rw [Complex.div_ofReal_im, abs_div, abs_of_pos hc₁, div_lt_iff₀ hc₁]
      dsimp only [c₁]; nlinarith
    have hw_im_ne : (z / (c₁ : ℂ)).im ≠ 0 := by
      rw [Complex.div_ofReal_im]; exact div_ne_zero him0 hc₁.ne'
    rcases lt_or_gt_of_ne hw_im_ne with hneg | hpos
    · refine hρ_min (conj (z / (c₁ : ℂ))) (by simpa using hw_re)
        (by simp only [Complex.conj_im]; linarith) ?_ ?_
      · simp only [Complex.conj_im, abs_lt] at hw_im_lt ⊢; linarith
      · rw [riemannZeta_conj, hζ0, map_zero]
    · exact hρ_min (z / (c₁ : ℂ)) hw_re hpos (abs_lt.mp hw_im_lt).2 hζ0

private lemma not_exists_holomorphic_extension_logZeta_diff
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (hε_lt : ε < zetaZeroSupRe)
    {R : ℂ → ℂ} {V : Set ℂ} (hVopen : IsOpen V)
    (hVsub : {s : ℂ | zetaZeroSupRe + k - ε < s.re} ⊆ V)
    (hRdiff : DifferentiableOn ℂ R V)
    (hReq : ∀ s : ℂ, k + 1 < s.re →
      R s = logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ))) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := logZeta_div_props (ε := ε) hk hε
  exact not_exists_holomorphic_extension_logZeta_sub hk.le hε hε_lt hVopen hVsub hRdiff hReq
    h1 h2 h3 (fun x hx ↦ h4 x (by linarith)) h5

/-! ### 2. Converse of Theorem 3 and Non-RH Oscillations for $k > 0$ (`main.tex:39–45, 357–401`) -/

/-- Little-o comparison $x^a = o(x^b)$ as $x \to \infty$ when $a < b$. -/
lemma isLittleO_rpow_atTop_of_lt {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] fun x : ℝ ↦ x ^ b := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0 using
      absurd h0 (Real.rpow_pos_of_pos hx b).ne')]
  refine (tendsto_rpow_neg_atTop (by linarith : 0 < b - a)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx, neg_sub]

private lemma isLittleO_const_rpow_atTop_of_pos {C b : ℝ} (hb : 0 < b) :
    (fun _ : ℝ ↦ C) =o[atTop] fun x : ℝ ↦ x ^ b := by
  simpa using (isLittleO_rpow_atTop_of_lt hb).const_mul_left C

private lemma integrableOn_Ioc_of_abs_le_rpow {f : ℝ → ℝ} (hm : Measurable f)
    {C σ b : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ)
    (hbd : ∀ t : ℝ, 1 ≤ t → |f t| ≤ C * t ^ σ) :
    IntegrableOn f (Set.Ioc 1 b) volume := by
  refine ((integrableOn_const (C := C * b ^ σ) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_)
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
  exact (hbd t ht.1.le).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hσ) hC)

private lemma exists_holomorphic_logZeta_diff_near_ray {k α x_c : ℝ}
    (hk : 0 < k) (hα : k < α) (hx_c : max α (k + 1) < x_c) :
    ∃ (V : Set ℂ) (R : ℂ → ℂ), IsOpen V ∧ (∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V) ∧
      DifferentiableOn ℂ R V ∧
      ∀ᶠ s in 𝓝 ((x_c : ℝ) : ℂ),
        R s = logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ)) := by
  have hk1 : 0 < k + 1 := by linarith
  have hk1_ne : ((k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk1.ne'
  have hx_c_gt : k + 1 < x_c := (le_max_right _ _).trans_lt hx_c
  let V : Set ℂ := {s : ℂ | riemannZeta₁ (s - (k : ℂ)) ∈ Complex.slitPlane ∧
    (((k + 1 : ℝ) : ℂ) * riemannZeta₁ (s / ((k + 1 : ℝ) : ℂ))) ∈ Complex.slitPlane}
  let R : ℂ → ℂ := fun s ↦ Complex.log (riemannZeta₁ (s - (k : ℂ))) -
    Complex.log (((k + 1 : ℝ) : ℂ) * riemannZeta₁ (s / ((k + 1 : ℝ) : ℂ)))
  have hVopen : IsOpen V :=
    (Complex.isOpen_slitPlane.preimage (differentiable_riemannZeta₁.continuous.comp
      (continuous_id.sub continuous_const))).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.mul
        (differentiable_riemannZeta₁.continuous.comp (continuous_id.div_const _))))
  have hVray : ∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V := fun x hx ↦ by
    have h1 := riemannZeta₁_ofReal_pos (by linarith : 0 < x - k)
    have h2 := riemannZeta₁_ofReal_pos (div_pos (by linarith : 0 < x) hk1)
    have h1' : 0 < (riemannZeta₁ ((x : ℂ) - (k : ℂ))).re := by
      have heq1 : (x : ℂ) - (k : ℂ) = (((x - k : ℝ) : ℂ)) := by push_cast; ring
      rw [heq1]; exact h1.1
    refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl h1'),
      Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
    have heq : ((k + 1 : ℝ) : ℂ) * riemannZeta₁ ((x : ℂ) / ((k + 1 : ℝ) : ℂ)) =
        ((k + 1 : ℝ) : ℂ) * riemannZeta₁ (((x / (k + 1) : ℝ) : ℂ)) := by
      congr 2; push_cast; ring
    rw [heq]; simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hk1 h2.1
  have hRdiff : DifferentiableOn ℂ R V := fun s hs ↦
    (((Complex.differentiableAt_log hs.1).comp s ((differentiable_riemannZeta₁ _).comp s
      ((differentiableAt_id (𝕜 := ℂ)).sub_const _))).sub
      ((Complex.differentiableAt_log hs.2).comp s
        (((differentiableAt_id (𝕜 := ℂ)).div_const _ |>
          (differentiable_riemannZeta₁ _).comp s).const_mul _))).differentiableWithinAt
  refine ⟨V, R, hVopen, hVray, hRdiff, ?_⟩
  let L_diff : ℂ → ℂ := fun z ↦
    logZetaSeries (z - (k : ℂ)) - logZetaSeries (z / ((k + 1 : ℝ) : ℂ))
  have hopen_gt : IsOpen {z : ℂ | k + 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hVopen.inter hopen_gt) _
    ⟨hVray x_c ((le_max_left _ _).trans_lt hx_c), by simp [hx_c_gt]⟩
  have heq_ball : Set.EqOn R L_diff (Metric.ball ((x_c : ℝ) : ℂ) r) := by
    refine ((hRdiff.mono (hr_sub.trans Set.inter_subset_left)).analyticOnNhd
      Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (DifferentiableOn.analyticOnNhd (fun z hz ↦ by
        have hz_gt : k + 1 < z.re := (hr_sub hz).2
        have hz_div : 1 < (z / ((k + 1 : ℝ) : ℂ)).re := by
          rw [Complex.div_ofReal_re, lt_div_iff₀ hk1]; linarith
        exact (((hasDerivAt_logZetaSeries (by simp; linarith)).differentiableAt.comp z
          ((differentiableAt_id (𝕜 := ℂ)).sub_const _)).sub
          ((hasDerivAt_logZetaSeries hz_div).differentiableAt.comp z
            ((differentiableAt_id (𝕜 := ℂ)).div_const _))).differentiableWithinAt)
        Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr_pos) ?_
    have hreal_eq : ∀ x : ℝ, k + 1 < x → R (x : ℂ) = L_diff (x : ℂ) := fun x hx ↦ by
      have hx_div1 : 1 < x / (k + 1) := (lt_div_iff₀ hk1).mpr (by linarith)
      have hp1 := riemannZeta₁_ofReal_pos (by linarith : 0 < x - k)
      have hp2 := riemannZeta₁_ofReal_pos (by linarith : 0 < x / (k + 1))
      have heq1 : riemannZeta₁ ((x : ℂ) - (k : ℂ)) = riemannZeta₁ (((x - k : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      have heq2 : ((k + 1 : ℝ) : ℂ) * riemannZeta₁ ((x : ℂ) / ((k + 1 : ℝ) : ℂ)) =
          ((k + 1 : ℝ) : ℂ) * riemannZeta₁ (((x / (k + 1) : ℝ) : ℂ)) := by
        congr 2; push_cast; ring
      have h1_slit : riemannZeta₁ ((x : ℂ) - (k : ℂ)) ∈ Complex.slitPlane := by
        rw [heq1]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp1.1))
      have h2_slit :
          (((k + 1 : ℝ) : ℂ) * riemannZeta₁ ((x : ℂ) / ((k + 1 : ℝ) : ℂ))) ∈
            Complex.slitPlane := by
        rw [heq2]; refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact mul_pos hk1 hp2.1
      have hexp_eq : Complex.exp (R (x : ℂ)) = Complex.exp (L_diff (x : ℂ)) := by
        dsimp only [R, L_diff]
        rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero h1_slit),
          Complex.exp_log (Complex.slitPlane_ne_zero h2_slit),
          Complex.exp_sub, exp_logZetaSeries (by simp; linarith),
          exp_logZetaSeries (by rw [Complex.div_ofReal_re]; simpa using hx_div1)]
        have hne1 : (x : ℂ) - (k : ℂ) ≠ 1 := fun h1 ↦ by
          have := congrArg Complex.re h1; simp at this; linarith
        have hne2 : (x : ℂ) / ((k + 1 : ℝ) : ℂ) ≠ 1 := fun h1 ↦ by
          have := congrArg Complex.re h1
          rw [Complex.div_ofReal_re, one_re, div_eq_one_iff_eq hk1.ne'] at this
          simp at this; linarith
        rw [riemannZeta_eq_inv_sub_mul hne1, riemannZeta_eq_inv_sub_mul hne2]
        have h1' : (x : ℂ) - (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne1
        have h2' : (x : ℂ) / ((k + 1 : ℝ) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne2
        field_simp [hk1_ne, h1', h2']; push_cast; ring
      have hR_im : (R (x : ℂ)).im = 0 := by
        dsimp only [R]; rw [sub_im, Complex.log_im, Complex.log_im, heq1, heq2]
        have harg1 : (riemannZeta₁ (((x - k : ℝ) : ℂ))).arg = 0 :=
          Complex.arg_eq_zero_iff.mpr ⟨hp1.1.le, hp1.2⟩
        have harg2 : (((k + 1 : ℝ) : ℂ) * riemannZeta₁ (((x / (k + 1) : ℝ) : ℂ))).arg = 0 :=
          Complex.arg_eq_zero_iff.mpr
            ⟨by simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero];
                exact mul_nonneg hk1.le hp2.1.le,
             by simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hp2.2, mul_zero]⟩
        rw [harg1, harg2, sub_self]
      have hL_im : (L_diff (x : ℂ)).im = 0 := by
        dsimp only [L_diff]
        have h1 : (logZetaSeries ((x : ℂ) - (k : ℂ))).im = 0 := by
          have heq : (x : ℂ) - (k : ℂ) = (((x - k : ℝ) : ℂ)) := by push_cast; ring
          rw [heq]; exact logZetaSeries_ofReal_im (x - k)
        have h2 : (logZetaSeries ((x : ℂ) / ((k + 1 : ℝ) : ℂ))).im = 0 := by
          have heq : (x : ℂ) / ((k + 1 : ℝ) : ℂ) = (((x / (k + 1) : ℝ) : ℂ)) := by
            push_cast; ring
          rw [heq]; exact logZetaSeries_ofReal_im (x / (k + 1))
        rw [sub_im, h1, h2, sub_self]
      have hre_exp := congrArg Complex.re hexp_eq
      rw [Complex.exp_re, Complex.exp_re, hR_im, hL_im,
        Real.cos_zero, mul_one, mul_one] at hre_exp
      exact Complex.ext (Real.exp_injective hre_exp) (by rw [hR_im, hL_im])
    have hseq_lim : Tendsto (fun n : ℕ ↦ ((x_c + r / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop
        (𝓝 ((x_c : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (by
        simpa using (tendsto_const_nhds (x := x_c)).add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
    rw [Metric.nhdsWithin_basis_ball.frequently_iff]; intro δ' hδ'
    obtain ⟨n, hn⟩ := (hseq_lim.eventually (Metric.ball_mem_nhds _ (lt_min hr_pos hδ'))).exists
    have hq_pos : 0 < r / ((n + 2 : ℕ) : ℝ) := div_pos hr_pos (by positivity)
    refine ⟨((x_c + r / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ),
      ⟨Metric.ball_subset_ball (min_le_right _ _) hn, fun h0 ↦ ?_⟩, hreal_eq _ (by linarith)⟩
    rw [Set.mem_singleton_iff, Complex.ofReal_inj] at h0; linarith
  exact Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hr_pos) heq_ball

private lemma mellin_rpow_sub_mul_eq {f : ℝ → ℝ} (hf_meas : Measurable f)
    {C_f σ₁ α : ℝ} (hC_f : 0 < C_f) (hbd : ∀ t : ℝ, 1 ≤ t → |f t| ≤ C_f * t ^ σ₁)
    (c : ℝ) {s : ℂ} (hα : α < s.re) (hσ₁ : σ₁ < s.re) :
    (∫ t in Set.Ioi (1 : ℝ), ((t ^ α - c * f t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (s - (α : ℂ))⁻¹ - (c : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (f t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hint1 :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_cpow_of_lt (a := (α : ℂ) + (-s - 1))
      (by simp; linarith) zero_lt_one).congr_fun
      (fun t ht ↦ by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')])
      measurableSet_Ioi
  have hint2 :
      IntegrableOn (fun t : ℝ ↦ ((c * f t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume := by
    have hbig : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |c * f t| ≤ C * t ^ σ₁ :=
      ⟨(|c| + 1) * C_f, by positivity, fun t ht ↦ by
        rw [abs_mul]; nlinarith [hbd t ht, abs_nonneg c, show 0 ≤ t ^ σ₁ by positivity]⟩
    simpa using integrableOn_mellin_of_isBigO (measurable_const.mul hf_meas) hbig hσ₁ 0
  have hcongr : (∫ t in Set.Ioi (1 : ℝ), ((t ^ α - c * f t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) -
        ∫ t in Set.Ioi (1 : ℝ), ((c * f t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← integral_sub hint1 hint2]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    push_cast; rw [Complex.ofReal_cpow (zero_lt_one.trans ht).le]; ring
  have hval1 :
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) = (s - (α : ℂ))⁻¹ := by
    have hc : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((α : ℂ) + (-s - 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')).symm
    rw [hc, integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow, show (α : ℂ) + (-s - 1) + 1 = -(s - (α : ℂ)) by ring,
      neg_div, one_div, inv_neg, neg_neg]
  have hval2 : (∫ t in Set.Ioi (1 : ℝ), ((c * f t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (c : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (f t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  rw [hcongr, hval1, hval2]

/-- Big-O bound $x^{k + 1/2} / \log x + \log x = O(x^{k + 1/2})$ as $x \to \infty$
for $k \ge 0$. -/
lemma isBigO_rpow_half_div_log_add_log {k : ℝ} (hk : 0 ≤ k) :
    (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC⟩ :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).isBigO.bound
  refine IsBigO.of_bound (1 / Real.log 2 + max 1 C) ?_
  filter_upwards [hC, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.rpow_one, Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity)] at hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : x ^ (k + 1 / 2 : ℝ) / Real.log x ≤ (1 / Real.log 2) * x ^ (k + 1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by rw [one_div]; exact inv_anti₀ hlog2 (Real.log_le_log (by norm_num) hx2)) (by positivity)
  have h2 : Real.log x ≤ max 1 C * x ^ (k + 1 / 2 : ℝ) := by
    have hx_le : x ^ (1 / 2 : ℝ) ≤ x ^ (k + 1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc Real.log x ≤ C * x ^ (1 / 2 : ℝ) := hx
      _ ≤ max 1 C * x ^ (k + 1 / 2 : ℝ) := by gcongr; exact le_max_right _ _
  linarith

private lemma isBigO_primePowerCountingPow_sub_piPow_sub {k : ℝ} (hk : 0 < k) :
    (fun u : ℝ ↦
      (primePowerCountingPow k u - primePowerCountingPow 0 (u ^ (k + 1))) -
        (piPow k u - (Nat.primeCounting ⌊u ^ (k + 1)⌋₊ : ℝ))) =O[atTop]
      fun u : ℝ ↦ u ^ (k + 1 / 2 : ℝ) := by
  have hk1 : 0 < k + 1 := by linarith
  have h1 :=
    (lemma1_part2 (by linarith : -1 < k)).trans (isBigO_rpow_half_div_log_add_log hk.le)
  have h2_0 :=
    (lemma1_part2 (by norm_num : (-1 : ℝ) < 0)).trans
      (isBigO_rpow_half_div_log_add_log le_rfl)
  have h2_comp : (fun u : ℝ ↦ primePowerCountingPow 0 (u ^ (k + 1)) -
      (Nat.primeCounting ⌊u ^ (k + 1)⌋₊ : ℝ)) =O[atTop] fun u : ℝ ↦ u ^ (k + 1 / 2 : ℝ) := by
    refine ((h2_0.comp_tendsto (tendsto_rpow_atTop hk1)).congr' ?_ EventuallyEq.rfl).trans
      (IsBigO.of_bound 1 ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      dsimp only [Function.comp_def]
      rw [piPow_zero_eq_primeCounting (Real.rpow_nonneg (by linarith) _)]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      dsimp only [Function.comp_def]
      rw [← Real.rpow_mul (by linarith), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  refine (h1.sub h2_comp).congr' ?_ EventuallyEq.rfl; filter_upwards with u; ring

/-- **Converse `(2) → (1)` of Theorem 3** (`main.tex:357–401`): for any $k > 0$, if
$\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+))\,dt < 0$ for all sufficiently large $x$, then
the Riemann Hypothesis holds. -/
theorem theorem3_converse {k : ℝ} (hk : 0 < k)
    (hneg : ∀ᶠ x in atTop,
      (∫ t in (1 : ℝ)..x, (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ))) < 0) :
    RiemannHypothesis := by
  by_contra hNRH
  have hθ : 1 / 2 < zetaZeroSupRe := not_riemannHypothesis_iff_half_lt_zetaZeroSupRe.mp hNRH
  have hk1 : 0 < k + 1 := by linarith
  let ε : ℝ := (zetaZeroSupRe - 1 / 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < zetaZeroSupRe := by dsimp only [ε]; linarith
  let α : ℝ := zetaZeroSupRe + k + 1 - ε
  have hα_lo : k + 3 / 2 < α := by dsimp only [α, ε]; linarith
  have hα_hi : α < k + 2 := by dsimp only [α]; linarith [zetaZeroSupRe_le_one]
  let g : ℝ → ℝ := fun u ↦ primePowerCountingPow k u - primePowerCountingPow 0 (u ^ (k + 1))
  let d_pi : ℝ → ℝ := fun u ↦ piPow k u - (Nat.primeCounting ⌊u ^ (k + 1)⌋₊ : ℝ)
  let F : ℝ → ℝ := fun t ↦ ∫ u in Set.Ioc 1 t, g u
  let H : ℝ → ℝ := fun t ↦ t ^ α - F t
  have hm1 : Measurable (primePowerCountingPow k) :=
    (primePowerCountingPow_mono_right k).measurable
  have hm2 : Measurable (fun u : ℝ ↦ primePowerCountingPow 0 (u ^ (k + 1))) :=
    (primePowerCountingPow_mono_right 0).measurable.comp (Measurable.pow_const measurable_id _)
  have hg_meas : Measurable g := hm1.sub hm2
  have hg_bd : ∀ u : ℝ, 1 ≤ u → |g u| ≤ 2 * u ^ (k + 1) := fun u hu ↦
    (abs_sub _ _).trans (by
      have := abs_primePowerCountingPow_le_rpow hk.le hu
      have := abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow hu hk1.le)
      simp at *; linarith)
  have hF_bd : ∀ t : ℝ, 1 ≤ t → |F t| ≤ 2 * t ^ (k + 2) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have hint_t : IntegrableOn g (Set.Ioc 1 t) volume :=
      integrableOn_Ioc_of_abs_le_rpow hg_meas two_pos.le hk1.le hg_bd
    calc |F t| = ‖F t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioc 1 t, ‖g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc 1 t, 2 * t ^ (k + 1) :=
          setIntegral_mono_on hint_t.norm
            (integrableOn_const (C := 2 * t ^ (k + 1)) (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun u hu ↦ by
              rw [Real.norm_eq_abs]; exact (hg_bd u hu.1.le).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hk1.le) two_pos.le)
      _ = 2 * (t - 1) * t ^ (k + 1) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      _ ≤ 2 * (t ^ (k + 1) * t) := by nlinarith [show 0 ≤ t ^ (k + 1) by positivity]
      _ = 2 * t ^ (k + 2) := by
          rw [← Real.rpow_add_one ht_pos.ne']; congr 2; ring
  have hF_meas : Measurable F := by
    have hF_eq : F = fun t : ℝ ↦ (∫ u in Set.Ioc 1 t, primePowerCountingPow k u) -
        ∫ u in Set.Ioc 1 t, primePowerCountingPow 0 (u ^ (k + 1)) := by
      ext t; by_cases ht1 : t ≤ 1
      · simp [F, Set.Ioc_eq_empty_of_le ht1]
      · push Not at ht1
        exact integral_sub
          (integrableOn_Ioc_of_abs_le_rpow hm1 zero_le_one hk1.le
            (fun u hu ↦ by simpa using abs_primePowerCountingPow_le_rpow hk.le hu))
          (integrableOn_Ioc_of_abs_le_rpow hm2 zero_le_one hk1.le
            (fun u hu ↦ by
              simpa using abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow hu hk1.le)))
    rw [hF_eq]
    refine (Monotone.measurable fun a b hab ↦ ?_).sub (Monotone.measurable fun a b hab ↦ ?_)
    · by_cases hb1 : 1 ≤ b
      · exact setIntegral_mono_set
          (integrableOn_Ioc_of_abs_le_rpow hm1 zero_le_one hk1.le
            (fun u hu ↦ by simpa using abs_primePowerCountingPow_le_rpow hk.le hu))
          (Filter.Eventually.of_forall fun u ↦ primePowerCountingPow_nonneg k u)
          (Set.Ioc_subset_Ioc_right hab).eventuallySubset
      · push Not at hb1
        simp [Set.Ioc_eq_empty_of_le hb1.le, Set.Ioc_eq_empty_of_le (hab.trans hb1.le)]
    · by_cases hb1 : 1 ≤ b
      · exact setIntegral_mono_set
          (integrableOn_Ioc_of_abs_le_rpow hm2 zero_le_one hk1.le
            (fun u hu ↦ by
              simpa using abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow hu hk1.le)))
          (Filter.Eventually.of_forall fun u ↦ primePowerCountingPow_nonneg _ _)
          (Set.Ioc_subset_Ioc_right hab).eventuallySubset
      · push Not at hb1
        simp [Set.Ioc_eq_empty_of_le hb1.le, Set.Ioc_eq_empty_of_le (hab.trans hb1.le)]
  have hmeas : Measurable H := (Measurable.pow_const measurable_id _).sub hF_meas
  have hloc : ∀ b : ℝ, 1 ≤ b → IntegrableOn H (Set.Ioc 1 b) volume := fun b hb ↦ by
    refine (integrableOn_const (C := 3 * b ^ (k + 2)) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 : t ^ α ≤ b ^ (k + 2) :=
      (Real.rpow_le_rpow_of_exponent_le ht.1.le hα_hi.le).trans
        (Real.rpow_le_rpow ht_pos.le ht.2 (by positivity))
    have h2 : |F t| ≤ 2 * b ^ (k + 2) :=
      (hF_bd t ht.1.le).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2 (by positivity)) two_pos.le)
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.rpow_pos_of_pos ht_pos α)]; linarith)
  have hbigO : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |H t| ≤ C * t ^ (k + 2) :=
    ⟨3, by norm_num, fun t ht ↦ (abs_sub _ _).trans (by
      have h1 : t ^ α ≤ t ^ (k + 2) := Real.rpow_le_rpow_of_exponent_le ht hα_hi.le
      have h2 := hF_bd t ht
      rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) α)]; linarith)⟩
  have hnonneg : ∀ᶠ t in atTop, 0 ≤ H t := by
    obtain ⟨C₁, hC₁, hbd_diff⟩ := (isBigO_primePowerCountingPow_sub_piPow_sub hk).exists_pos
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hbd_diff.bound
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp hneg
    let T₃ : ℝ := max (max 1 T₁) T₂
    have hT₃_ge1 : 1 ≤ T₃ := (le_max_left 1 T₁).trans (le_max_left _ T₂)
    let M₀ : ℝ := primePowerCountingPow k T₃ + primePowerCountingPow 0 (T₃ ^ (k + 1)) +
      piPow k T₃ + (Nat.primeCounting ⌊T₃ ^ (k + 1)⌋₊ : ℝ)
    have hlittle : (fun t : ℝ ↦ M₀ * (T₃ - 1) + C₁ * t ^ (k + 3 / 2 : ℝ)) =o[atTop]
        fun t : ℝ ↦ t ^ α :=
      (isLittleO_const_rpow_atTop_of_pos (by linarith : 0 < α)).add
        ((isLittleO_rpow_atTop_of_lt hα_lo).const_mul_left C₁)
    filter_upwards [eventually_ge_atTop (max T₃ 2), hlittle.bound zero_lt_one] with t ht hlt
    have ht_T₃ : T₃ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := by linarith
    have hpi_meas : Measurable d_pi := by
      refine (piPow_mono_right k).measurable.sub ?_
      exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((Nat.monotone_primeCounting.comp Nat.floor_mono).measurable.comp
          (measurable_id.pow_const (k + 1)))
    have hd_bd_t : ∀ u ∈ Set.Ioc 1 t, |d_pi u| ≤
        piPow k t + (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) := fun u hu ↦
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (piPow_nonneg _ _)]; exact piPow_mono_right k hu.2)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast Nat.monotone_primeCounting
              (Nat.floor_mono (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hk1.le))))
    have hint_g : IntervalIntegrable g volume 1 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (integrableOn_Ioc_of_abs_le_rpow hg_meas two_pos.le hk1.le hg_bd)
    have hint_pi : IntervalIntegrable d_pi volume 1 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        ((integrableOn_const (C := piPow k t + (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ))
          (hs := measure_Ioc_lt_top.ne)).mono' hpi_meas.aestronglyMeasurable (by
            rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with u hu; exact hd_bd_t u hu))
    have hF_split : F t = (∫ u in (1 : ℝ)..t, d_pi u) + ∫ u in (1 : ℝ)..t, (g u - d_pi u) := by
      dsimp only [F]; rw [← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add hint_pi (hint_g.sub hint_pi)]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hmem_T₃ : T₃ ∈ Set.uIcc (1 : ℝ) t := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨hT₃_ge1, ht_T₃⟩
    have hrem_le :
        ∫ u in (1 : ℝ)..t, (g u - d_pi u) ≤ M₀ * (T₃ - 1) + C₁ * t ^ (k + 3 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hint_g.sub hint_pi).mono_set (Set.uIcc_subset_uIcc_left hmem_T₃))
        ((hint_g.sub hint_pi).mono_set (Set.uIcc_subset_uIcc_right hmem_T₃))]
      have h1 : ∫ u in (1 : ℝ)..T₃, (g u - d_pi u) ≤ M₀ * (T₃ - 1) := by
        rw [intervalIntegral.integral_of_le hT₃_ge1]
        calc ∫ u in Set.Ioc 1 T₃, (g u - d_pi u)
            ≤ ∫ u in Set.Ioc 1 T₃, ‖g u - d_pi u‖ :=
              (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _)
          _ ≤ ∫ _ in Set.Ioc 1 T₃, M₀ :=
              setIntegral_mono_on ((hint_g.sub hint_pi).mono_set
                (Set.uIcc_subset_uIcc_left hmem_T₃)).1.norm
                (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc fun u hu ↦ by
                  rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
                  have ha : |primePowerCountingPow k u -
                      primePowerCountingPow 0 (u ^ (k + 1))| ≤
                      primePowerCountingPow k T₃ + primePowerCountingPow 0 (T₃ ^ (k + 1)) :=
                    (abs_sub _ _).trans (add_le_add
                      (by rw [abs_of_nonneg (primePowerCountingPow_nonneg _ _)]
                          exact primePowerCountingPow_mono_right k hu.2)
                      (by rw [abs_of_nonneg (primePowerCountingPow_nonneg _ _)]
                          exact primePowerCountingPow_mono_right 0
                            (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hk1.le)))
                  have hb : |piPow k u - (Nat.primeCounting ⌊u ^ (k + 1)⌋₊ : ℝ)| ≤
                      piPow k T₃ + (Nat.primeCounting ⌊T₃ ^ (k + 1)⌋₊ : ℝ) :=
                    (abs_sub _ _).trans (add_le_add
                      (by rw [abs_of_nonneg (piPow_nonneg _ _)]; exact piPow_mono_right k hu.2)
                      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]
                          exact_mod_cast Nat.monotone_primeCounting
                            (Nat.floor_mono (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hk1.le))))
                  dsimp only [M₀]; linarith
          _ = M₀ * (T₃ - 1) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      have h2 : ∫ u in T₃..t, (g u - d_pi u) ≤ C₁ * t ^ (k + 3 / 2 : ℝ) := by
        rw [intervalIntegral.integral_of_le ht_T₃]
        calc ∫ u in Set.Ioc T₃ t, (g u - d_pi u)
            ≤ ∫ u in Set.Ioc T₃ t, ‖g u - d_pi u‖ :=
              (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _)
          _ ≤ ∫ _ in Set.Ioc T₃ t, C₁ * t ^ (k + 1 / 2 : ℝ) :=
              setIntegral_mono_on ((hint_g.sub hint_pi).mono_set
                (Set.uIcc_subset_uIcc_right hmem_T₃)).1.norm
                (integrableOn_const (C := C₁ * t ^ (k + 1 / 2 : ℝ))
                  (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ by
                  have hu_pos : 0 < u := by linarith [hu.1]
                  have h1' := hT₁ u ((le_max_right 1 T₁).trans ((le_max_left _ T₂).trans hu.1.le))
                  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1'
                  exact h1'.trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by linarith)) hC₁.le)
          _ = (C₁ * t ^ (k + 1 / 2 : ℝ)) * (t - T₃) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
          _ ≤ (C₁ * t ^ (k + 1 / 2 : ℝ)) * t := by
              nlinarith [show 0 ≤ C₁ * t ^ (k + 1 / 2 : ℝ) by positivity]
          _ = C₁ * t ^ (k + 3 / 2 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add_one ht_pos.ne']; congr 2; ring
      linarith
    have hlt' : M₀ * (T₃ - 1) + C₁ * t ^ (k + 3 / 2 : ℝ) ≤ t ^ α := by
      have := le_abs_self (M₀ * (T₃ - 1) + C₁ * t ^ (k + 3 / 2 : ℝ))
      rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (by positivity)] at hlt; linarith
    have hneg_t := hT₂ t ((le_max_right _ T₂).trans ht_T₃)
    dsimp only [H]; linarith
  obtain ⟨V₀, R₀, hV₀_open, hV₀_ray, hR₀_diff, hR₀_eq⟩ :=
    exists_holomorphic_logZeta_diff_near_ray hk (by linarith : k < α - 1)
      (max_lt (by dsimp only [α]; linarith) (by linarith) : max (α - 1) (k + 1) < k + 2)
  let V : Set ℂ := {s : ℂ | s - 1 ∈ V₀ ∧ s ≠ (α : ℂ) ∧ s ≠ 0 ∧ s ≠ 1}
  let R : ℂ → ℂ := fun s ↦ (s - (α : ℂ))⁻¹ - R₀ (s - 1) / ((s - 1) * s)
  have hVopen : IsOpen V :=
    (hV₀_open.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_ne.inter (isOpen_ne.inter isOpen_ne))
  have hVray : ∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    refine ⟨?_, ?_, Complex.ofReal_ne_zero.mpr hx_pos.ne', ?_⟩
    · convert hV₀_ray (x - 1) (by linarith) using 1; push_cast; ring
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hRdiff : DifferentiableOn ℂ R V := fun s hs ↦ by
    have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2.2.2
    exact ((((differentiableAt_id : DifferentiableAt ℂ id s).sub_const _).inv
      (sub_ne_zero.mpr hs.2.1)).sub
      (((hR₀_diff.analyticOnNhd hV₀_open _ hs.1).differentiableAt.comp s
        ((differentiableAt_id : DifferentiableAt ℂ id s).sub_const _)).div
        (((differentiableAt_id : DifferentiableAt ℂ id s).sub_const _).mul
          (differentiableAt_id : DifferentiableAt ℂ id s))
        (mul_ne_zero hs_sub hs.2.2.1))).differentiableWithinAt
  have hReq : ∀ᶠ s in 𝓝 (((k + 2 + 1 : ℝ) : ℂ)),
      R s = ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have hopen_gt : IsOpen {s : ℂ | k + 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hpt : (((k + 2 + 1 : ℝ) : ℂ)) - 1 = (((k + 2 : ℝ) : ℂ)) := by push_cast; ring
    have hshift :
        Tendsto (fun s : ℂ ↦ s - 1) (𝓝 (((k + 2 + 1 : ℝ) : ℂ))) (𝓝 (((k + 2 : ℝ) : ℂ))) := by
      rw [← hpt]; exact tendsto_id.sub_const (1 : ℂ)
    filter_upwards [hshift.eventually hR₀_eq,
      hopen_gt.mem_nhds (by simp : k + 2 < (((k + 2 + 1 : ℝ) : ℂ)).re)] with s hs_eq hs_gt
    have hs_gt' : k + 2 < s.re := hs_gt
    have hm_F :
        (∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1)) =
          (s - (α : ℂ))⁻¹ - ∫ t in Set.Ioi (1 : ℝ), (F t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      simpa [H] using mellin_rpow_sub_mul_eq hF_meas (c := 1) two_pos hF_bd
        (by linarith : α < s.re) (by linarith : k + 2 < s.re)
    have hcongr_F : (∫ t in Set.Ioi (1 : ℝ), (F t : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∫ t in Set.Ioi (1 : ℝ),
          ((∫ u in (1 : ℝ)..t, g u : ℝ) : ℂ) * (t : ℂ) ^ (-(s - 1) - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [intervalIntegral.integral_of_le (le_of_lt ht)]; congr 1; congr 1; ring
    have hm_g := mellin_integral_primePowerCountingPow_sub hk (s := s - 1) (by simp; linarith)
    dsimp only [R]; rw [hm_F, hcongr_F, hm_g, hs_eq]; ring
  obtain ⟨_, hM_diff⟩ :=
    landau_mellin_continuation hmeas hloc hα_hi hbigO hVopen hVray hRdiff hReq hnonneg
  let W : Set ℂ := {w : ℂ | zetaZeroSupRe + k - ε < w.re}
  let R_diff : ℂ → ℂ := fun w ↦ w * (w + 1) * (((w + 1) - (α : ℂ))⁻¹ -
    ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-(w + 1) - 1))
  have hW_sub : ∀ w ∈ W, w + 1 ∈ {s : ℂ | α < s.re} := fun w hw ↦ by
    have hw_gt : zetaZeroSupRe + k - ε < w.re := hw
    simp only [Set.mem_ofPred_eq, add_re, one_re]; dsimp only [α]; linarith
  have hR_diff_on : DifferentiableOn ℂ R_diff W := fun w hw ↦ by
    have hw_add := hW_sub w hw
    have hw_add_gt : α < (w + 1).re := hw_add
    simp only [add_re, one_re] at hw_add_gt
    have hne_α : (w + 1) - (α : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp only [add_re, sub_re, one_re, ofReal_re, zero_re] at this
      linarith
    exact (((differentiableAt_id (𝕜 := ℂ)).mul
      ((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ))).mul
      ((((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ)).sub_const (α : ℂ) |>.inv hne_α).sub
        ((hM_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _
          hw_add).differentiableAt.comp w
          ((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ))))).differentiableWithinAt
  have hR_diff_eq : ∀ w : ℂ, k + 1 < w.re →
      R_diff w = logZetaSeries (w - (k : ℂ)) - logZetaSeries (w / ((k + 1 : ℝ) : ℂ)) := by
    let U₁ : Set ℂ := {w : ℂ | k + 1 < w.re}
    have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_re
    have hR1_an : AnalyticOnNhd ℂ R_diff U₁ :=
      (hR_diff_on.mono fun w hw ↦ by
        have : k + 1 < w.re := hw; simp only [W, Set.mem_ofPred_eq]
        linarith).analyticOnNhd hU₁_open
    have hL1_an : AnalyticOnNhd ℂ
        (fun w : ℂ ↦ logZetaSeries (w - (k : ℂ)) - logZetaSeries (w / ((k + 1 : ℝ) : ℂ))) U₁ :=
      DifferentiableOn.analyticOnNhd (fun w hw ↦ by
        have hw_gt : k + 1 < w.re := hw
        have hw_div : 1 < (w / ((k + 1 : ℝ) : ℂ)).re := by
          rw [Complex.div_ofReal_re, lt_div_iff₀ hk1]; linarith
        exact (((hasDerivAt_logZetaSeries (by simp; linarith)).differentiableAt.comp w
          ((differentiableAt_id (𝕜 := ℂ)).sub_const _)).sub
          ((hasDerivAt_logZetaSeries hw_div).differentiableAt.comp w
            ((differentiableAt_id (𝕜 := ℂ)).div_const _))).differentiableWithinAt) hU₁_open
    refine fun w hw ↦ hR1_an.eqOn_of_preconnected_of_frequently_eq hL1_an
      (convex_halfSpace_re_gt _).isPreconnected
      (by simp only [U₁, Set.mem_ofPred_eq, ofReal_re]; linarith : ((k + 3 : ℝ) : ℂ) ∈ U₁)
      ?_ hw
    have hopen2 : IsOpen {z : ℂ | k + 2 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    refine (Filter.eventuallyEq_of_mem
      (hopen2.mem_nhds (by simp only [Set.mem_ofPred_eq, ofReal_re]; linarith))
      fun z hz ↦ ?_).filter_mono nhdsWithin_le_nhds |>.frequently
    have hz_gt : k + 2 < z.re := hz
    have hm_F :
        (∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-(z + 1) - 1)) =
          ((z + 1) - (α : ℂ))⁻¹ - ∫ t in Set.Ioi (1 : ℝ), (F t : ℂ) * (t : ℂ) ^ (-(z + 1) - 1) := by
      simpa [H] using mellin_rpow_sub_mul_eq hF_meas (c := 1) two_pos hF_bd
        (by simp; linarith : α < (z + 1).re) (by simp; linarith : k + 2 < (z + 1).re)
    have hcongr_F : (∫ t in Set.Ioi (1 : ℝ), (F t : ℂ) * (t : ℂ) ^ (-(z + 1) - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), ((∫ u in (1 : ℝ)..t, g u : ℝ) : ℂ) * (t : ℂ) ^ (-z - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [intervalIntegral.integral_of_le (le_of_lt ht)]; congr 1; congr 1; ring
    have hm_g := mellin_integral_primePowerCountingPow_sub hk (s := z) (by linarith)
    have hz1 : z + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hz_gt; linarith
    dsimp only [R_diff]; rw [hm_F, hcongr_F, hm_g]
    field_simp [hz1, hz0]; ring
  exact not_exists_holomorphic_extension_logZeta_diff hk hε hε_lt
    (isOpen_lt continuous_const Complex.continuous_re) (fun _ h ↦ h) hR_diff_on hR_diff_eq

/-- Exponent monotonicity for `IsOmegaPlusMinus` on power comparison functions. -/
lemma IsOmegaPlusMinus.rpow_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : IsOmegaPlusMinus f (fun x : ℝ ↦ x ^ b)) :
    IsOmegaPlusMinus f (fun x : ℝ ↦ x ^ a) := by
  have hb_nn : ∀ᶠ x in atTop, (0 : ℝ) ≤ x ^ b :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_nonneg hx _
  have ha_nn : ∀ᶠ x in atTop, (0 : ℝ) ≤ x ^ a :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_nonneg hx _
  rcases (isOmegaPlusMinus_iff_of_nonneg hb_nn).mp h with ⟨c, hc, hp, hn⟩
  refine (isOmegaPlusMinus_iff_of_nonneg ha_nn).mpr ⟨c, hc, ?_, ?_⟩
  · exact (hp.and_eventually (eventually_ge_atTop (1 : ℝ))).mono fun x ⟨hx, hx1⟩ ↦
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hab) hc.le) hx
  · exact (hn.and_eventually (eventually_ge_atTop (1 : ℝ))).mono fun x ⟨hx, hx1⟩ ↦
      lt_of_lt_of_le hx (by
        have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hab) hc.le
        linarith)

/-- Landau-Mellin $\Omega_{\pm}$ oscillation criterion for functions $g$ whose Mellin transform
has the form $(\mathrm{logZetaSeries}(s - k) - G_{\mathrm{sub}}(s)) / s$. -/
lemma omegaPlusMinus_of_mellin_sub
    {k C_g ε : ℝ} (hk : 0 ≤ k) (hCg : 0 < C_g) (hε : 0 < ε)
    (hNRH : ¬ RiemannHypothesis)
    {g : ℝ → ℝ} (hm : Measurable g) (hg_bd : ∀ t : ℝ, 1 ≤ t → |g t| ≤ C_g * t ^ (k + 1))
    {G_sub H_reg R₀ : ℂ → ℂ} {V₀ U_reg : Set ℂ}
    (hV₀_open : IsOpen V₀) (hV₀_ray : ∀ x : ℝ, k + 1 / 2 < x → ((x : ℝ) : ℂ) ∈ V₀)
    (hR₀_diff : DifferentiableOn ℂ R₀ V₀)
    (hR₀_eq : ∀ᶠ s in 𝓝 (((k + 2 : ℝ) : ℂ)), R₀ s = logZetaSeries (s - (k : ℂ)) - G_sub s)
    (hmellin : ∀ s : ℂ, k + 1 < s.re →
      (∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1)) =
        (logZetaSeries (s - (k : ℂ)) - G_sub s) / s)
    (hG_deriv : ∀ z : ℂ, k + 1 < z.re →
      HasDerivAt G_sub (-((z - ((k + 1 : ℝ) : ℂ))⁻¹) + H_reg z) z)
    (hU_open : IsOpen U_reg) (hH_an : AnalyticOnNhd ℂ H_reg U_reg)
    (hU_ray : ∀ x : ℝ, k < x → ((x : ℝ) : ℂ) ∈ U_reg)
    (hU_strip : ∀ ε' : ℝ, 0 < ε' → ∀ y₀ : ℝ, 0 < y₀ →
      (∀ w : ℂ, zetaZeroSupRe - ε' < w.re → 0 < w.im → w.im < y₀ → riemannZeta w ≠ 0) →
      ∀ z : ℂ, zetaZeroSupRe + k - ε' < z.re → |z.im| ≤ y₀ → z.im ≠ 0 → z ∈ U_reg) :
    IsOmegaPlusMinus g (fun t : ℝ ↦ t ^ (zetaZeroSupRe + k - ε)) := by
  have hθ : 1 / 2 < zetaZeroSupRe := not_riemannHypothesis_iff_half_lt_zetaZeroSupRe.mp hNRH
  let ε' : ℝ := min ε ((zetaZeroSupRe - 1 / 2) / 2)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hε'_lt : ε' < zetaZeroSupRe := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let α : ℝ := zetaZeroSupRe + k - ε'
  have hα_lo : k + 1 / 2 < α := by
    have := min_le_right ε ((zetaZeroSupRe - 1 / 2) / 2); dsimp only [α, ε']; linarith
  have hα_hi : α < k + 1 := by dsimp only [α]; linarith [zetaZeroSupRe_le_one]
  let V : Set ℂ := {s : ℂ | s ∈ V₀ ∧ s ≠ (α : ℂ) ∧ s ≠ 0}
  have hVopen : IsOpen V := hV₀_open.inter (isOpen_ne.inter isOpen_ne)
  have hVray : ∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V := fun x hx ↦
    ⟨hV₀_ray x (by linarith), fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith,
      Complex.ofReal_ne_zero.mpr (by linarith : 0 < x).ne'⟩
  have h_one_side : ∀ c : ℝ, c = 1 ∨ c = -1 → ¬ (∀ᶠ t in atTop, 0 ≤ t ^ α - c * g t) := by
    intro c hc hnn
    let H : ℝ → ℝ := fun t ↦ t ^ α - c * g t
    have hH_meas : Measurable H :=
      (Measurable.pow_const measurable_id _).sub (measurable_const.mul hm)
    have hH_loc : ∀ b : ℝ, 1 ≤ b → IntegrableOn H (Set.Ioc 1 b) volume := fun b _ ↦
      (((ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (by linarith [ht.1] : 0 < t).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).sub
        ((integrableOn_Ioc_of_abs_le_rpow hm hCg.le (by linarith) hg_bd).const_mul c))
    have hH_bigO : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |H t| ≤ C * t ^ (k + 1) :=
      ⟨|c| * C_g + 2, by positivity, fun t ht ↦ (abs_sub _ _).trans (by
        have h1 : t ^ α ≤ t ^ (k + 1) := Real.rpow_le_rpow_of_exponent_le ht hα_hi.le
        have h2 := hg_bd t ht
        have hpow_nn : 0 ≤ t ^ (k + 1) := by positivity
        rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) α), abs_mul]
        nlinarith [abs_nonneg c])⟩
    let R : ℂ → ℂ := fun s ↦ (s - (α : ℂ))⁻¹ - (c : ℂ) * (R₀ s / s)
    have hRdiff : DifferentiableOn ℂ R V := fun s hs ↦
      ((((differentiableAt_id (𝕜 := ℂ)).sub_const (α : ℂ)).inv (sub_ne_zero.mpr hs.2.1)).sub
        ((differentiableAt_const (c := (c : ℂ))).mul
          (((hR₀_diff.analyticOnNhd hV₀_open _ hs.1).differentiableAt).div
            (differentiableAt_id (𝕜 := ℂ)) hs.2.2))).differentiableWithinAt
    have hReq : ∀ᶠ s in 𝓝 (((k + 1 + 1 : ℝ) : ℂ)),
        R s = ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      have hopen_gt : IsOpen {s : ℂ | k + 1 < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hshift : (𝓝 (((k + 1 + 1 : ℝ) : ℂ))) = (𝓝 (((k + 2 : ℝ) : ℂ))) := by
        congr 2; ring
      rw [hshift] at *
      filter_upwards [hR₀_eq, hopen_gt.mem_nhds (by simp : k + 1 < (((k + 2 : ℝ) : ℂ)).re)] with
        s hs_eq hs_gt
      have hs_gt' : k + 1 < s.re := hs_gt
      dsimp only [H, R]
      rw [mellin_rpow_sub_mul_eq hm hCg hg_bd c (by linarith : α < s.re) hs_gt',
        hmellin s hs_gt', hs_eq]
    obtain ⟨_, hM_diff⟩ :=
      landau_mellin_continuation hH_meas hH_loc hα_hi hH_bigO hVopen hVray hRdiff hReq hnn
    let W : Set ℂ := {s : ℂ | zetaZeroSupRe + k - ε' < s.re}
    let R_ext : ℂ → ℂ := fun s ↦ (c : ℂ) * s * ((s - (α : ℂ))⁻¹ -
      ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1))
    have hc2 : (c : ℂ) * (c : ℂ) = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hR_ext_diff : DifferentiableOn ℂ R_ext W := fun s hs ↦ by
      have hs_gt : α < s.re := hs
      have hne_α : s - (α : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      exact (((differentiableAt_const (c := (c : ℂ))).mul (differentiableAt_id (𝕜 := ℂ))).mul
        ((((differentiableAt_id (𝕜 := ℂ)).sub_const (α : ℂ)).inv hne_α).sub
          ((hM_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _
            hs_gt).differentiableAt))).differentiableWithinAt
    have hR_ext_eq : ∀ s : ℂ, k + 1 < s.re →
        R_ext s = logZetaSeries (s - (k : ℂ)) - G_sub s := fun s hs ↦ by
      have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs; linarith
      dsimp only [R_ext, H]
      rw [mellin_rpow_sub_mul_eq hm hCg hg_bd c (by linarith : α < s.re) hs, hmellin s hs]
      calc (c : ℂ) * s * ((s - (α : ℂ))⁻¹ - ((s - (α : ℂ))⁻¹ -
            (c : ℂ) * ((logZetaSeries (s - (k : ℂ)) - G_sub s) / s)))
          = ((c : ℂ) * (c : ℂ)) * (s * ((logZetaSeries (s - (k : ℂ)) - G_sub s) / s)) := by ring
        _ = logZetaSeries (s - (k : ℂ)) - G_sub s := by rw [hc2, one_mul, mul_div_cancel₀ _ hs0]
    exact not_exists_holomorphic_extension_logZeta_sub hk hε' hε'_lt
      (isOpen_lt continuous_const Complex.continuous_re) (fun _ h ↦ h) hR_ext_diff hR_ext_eq
      hG_deriv hU_open hH_an (fun x hx ↦ hU_ray x (by linarith)) (hU_strip ε' hε')
  have hle_exp : zetaZeroSupRe + k - ε ≤ α := by
    have := min_le_left ε ((zetaZeroSupRe - 1 / 2) / 2); dsimp only [α, ε']; linarith
  have hα_nn : ∀ᶠ x in atTop, (0 : ℝ) ≤ x ^ α :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_nonneg hx _
  refine IsOmegaPlusMinus.rpow_mono hle_exp
    ((isOmegaPlusMinus_iff_of_nonneg hα_nn).mpr ⟨1, zero_lt_one, ?_, ?_⟩)
  · by_contra hnot; rw [Filter.not_frequently] at hnot
    exact h_one_side 1 (Or.inl rfl) (hnot.mono fun t ht ↦ by linarith [not_lt.mp ht])
  · by_contra hnot; rw [Filter.not_frequently] at hnot
    exact h_one_side (-1) (Or.inr rfl) (hnot.mono fun t ht ↦ by linarith [not_lt.mp ht])

/-- **First half of Theorem 1 for $k > 0$** (`main.tex:39–42`): assuming
$\neg \mathrm{RiemannHypothesis}$, for every $k > 0$ and $\epsilon > 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \Omega_{\pm}(x^{\theta_0 + k - \epsilon})$$
as $x \to \infty$, where $\theta_0 = \mathrm{zetaZeroSupRe} > 1/2$. -/
theorem theorem1_non_rh_pos (hNRH : ¬ RiemannHypothesis) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ (zetaZeroSupRe + k - ε)) := by
  have hθ : 1 / 2 < zetaZeroSupRe := not_riemannHypothesis_iff_half_lt_zetaZeroSupRe.mp hNRH
  have hk1 : 0 < k + 1 := by linarith
  let ε' : ℝ := min ε ((zetaZeroSupRe - 1 / 2) / 2)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  obtain ⟨V₀, R₀, hV₀_open, hV₀_ray, hR₀_diff, hR₀_eq⟩ :=
    exists_holomorphic_logZeta_diff_near_ray hk (by linarith : k < k + 1 / 2)
      (max_lt (by linarith) (by linarith) : max (k + 1 / 2) (k + 1) < k + 2)
  obtain ⟨hp1, hp2, hp3, hp4, _⟩ := logZeta_div_props (ε := ε') hk hε'
  have hom_g : IsOmegaPlusMinus
      (fun t : ℝ ↦ primePowerCountingPow k t - primePowerCountingPow 0 (t ^ (k + 1)))
      (fun x : ℝ ↦ x ^ (zetaZeroSupRe + k - ε')) :=
    omegaPlusMinus_of_mellin_sub hk.le two_pos hε' hNRH
      ((primePowerCountingPow_mono_right k).measurable.sub
        ((primePowerCountingPow_mono_right 0).measurable.comp
          (Measurable.pow_const measurable_id _)))
      (fun t ht ↦ (abs_sub _ _).trans (by
        have := abs_primePowerCountingPow_le_rpow hk.le ht
        have := abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow ht hk1.le)
        simp at *; linarith))
      hV₀_open hV₀_ray hR₀_diff hR₀_eq
      (fun s hs ↦ mellin_primePowerCountingPow_sub hk hs) hp1 hp2 hp3 hp4
      (fun ε₀ hε₀ ↦ (logZeta_div_props (ε := ε₀) hk hε₀).2.2.2.2)
  have hlt : k + 1 / 2 < zetaZeroSupRe + k - ε' := by
    have := min_le_right ε ((zetaZeroSupRe - 1 / 2) / 2); dsimp only [ε']; linarith
  have ho : (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (primePowerCountingPow k x - primePowerCountingPow 0 (x ^ (k + 1)))) =o[atTop]
      fun x : ℝ ↦ x ^ (zetaZeroSupRe + k - ε') :=
    ((isBigO_primePowerCountingPow_sub_piPow_sub hk).neg_left.congr'
      (Filter.Eventually.of_forall fun _ ↦ neg_sub _ _) EventuallyEq.rfl).trans_isLittleO
      (isLittleO_rpow_atTop_of_lt hlt)
  have hpos : ∀ᶠ x in atTop, (0 : ℝ) < x ^ (zetaZeroSupRe + k - ε') :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
  have hle_exp : zetaZeroSupRe + k - ε ≤ zetaZeroSupRe + k - ε' := by
    have := min_le_left ε ((zetaZeroSupRe - 1 / 2) / 2); dsimp only [ε']; linarith
  exact (hom_g.congr_of_isLittleO hpos ho).rpow_mono hle_exp

end

end Papers.arxiv_2209_12845
