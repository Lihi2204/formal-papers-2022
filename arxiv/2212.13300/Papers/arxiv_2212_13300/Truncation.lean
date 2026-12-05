module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.WeightedSpace

import PaperLib.Analysis.Sobolev.SharpEuclidean.PowerApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Chain Rule, Truncations, and Moser Iteration Test Functions in $E$

This module establishes the Lipschitz-$C^1$ chain rule on $D^{1,2}(\mathbb{R}^N)$ and on the
weighted space $E$ (`WeightedD12 N V`), shifted positive/negative truncations $(u - k)^+$, $u^+$,
$u^-$ with orthogonal decomposition in $E$, and the smooth-cutoff Moser test functions
$w_m, v_m \in E$ with the gradient inequality required in Section 3.

## Main declarations

* `Papers.arxiv_2212_13300.D12.exists_testFunction_approx`,
  `Papers.arxiv_2212_13300.D12.exists_of_contDiff_cpt_tendsto`,
  `Papers.arxiv_2212_13300.D12.exists_compLipschitzC1`,
  `Papers.arxiv_2212_13300.D12.exists_posPartAbove`.
* `Papers.arxiv_2212_13300.WeightedD12.compLipschitzC1`,
  `Papers.arxiv_2212_13300.WeightedD12.posPartAbove`,
  `Papers.arxiv_2212_13300.WeightedD12.posPart`,
  `Papers.arxiv_2212_13300.WeightedD12.negPart`,
  `Papers.arxiv_2212_13300.WeightedD12.posPart_sub_negPart`.
* `Papers.arxiv_2212_13300.WeightedD12.moserW`,
  `Papers.arxiv_2212_13300.WeightedD12.moserV`,
  `Papers.arxiv_2212_13300.WeightedD12.moser_integral_grad_le`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`), Section 2 (testing with
  `u^-`) and Section 3 (`\label{infinity}`, `(3.2)` `\label{27}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Test-function approximation and Lipschitz-`C¹` chain rule in `D^{1,2}(ℝ^N)` -/

/-- Leibniz rule for the Euclidean gradient of a product `f * g`. -/
theorem gradient_mul_eq {N : ℕ} {f g : RN N → ℝ} {x : RN N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  apply ext_inner_right ℝ; intro z
  rw [inner_gradient_left]
  have hmul : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, inner_gradient_left]

/-- Uniformly bounded scalar multipliers preserve `eLpNorm → 0`. -/
theorem tendsto_eLpNorm_smul_le {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {a : ℕ → RN N → ℝ} {b : ℕ → RN N → F} {M : ℝ} (hM : 0 ≤ M)
    (ha_b : ∀ k x, |a k x| ≤ M) (hm : ∀ k, AEStronglyMeasurable (fun x ↦ a k x • b k x) volume)
    (hb : Tendsto (fun k ↦ eLpNorm (b k) p volume) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ a k x • b k x) p volume) atTop (𝓝 0) := by
  have hmul : Tendsto (fun k ↦ ENNReal.ofReal M * eLpNorm (b k) p volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hb (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
    fun k ↦ ?_
  calc eLpNorm (fun x ↦ a k x • b k x) p volume
      ≤ eLpNorm (M • b k) p volume := eLpNorm_mono_ae (hm k) (.of_forall fun x ↦ by
        rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (ha_b k x) (norm_nonneg _))
    _ = ENNReal.ofReal M * eLpNorm (b k) p volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]

/-- Every `u ∈ D^{1,2}(ℝ^N)` admits a sequence of smooth test functions converging to `u` a.e.,
in `L^{2^*}(ℝ^N)`, and with gradients converging in `L²(ℝ^N, ℝ^N)`. -/
theorem D12.exists_testFunction_approx {N : ℕ} (hN : 3 ≤ N) (u : D12 N) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (RN N)), ℝ),
      (∀ᵐ x, Tendsto (fun k ↦ (φ k : _ → ℝ) x) atTop (𝓝 (d12Val hN u x))) ∧
      Tendsto (fun k ↦ eLpNorm ((φ k : _ → ℝ) - d12Val hN u) (d12Exp N) volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (∇ (φ k : _ → ℝ) - d12Grad u) 2 volume) atTop (𝓝 0) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  obtain ⟨uSeq, huSeq_mem, huSeq_lim⟩ := mem_closure_iff_seq_limit.mp
    (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) u)
  choose φ_raw hφ_raw using huSeq_mem
  have hgrad_lim : Tendsto (fun k ↦ TauCeti.gradientTestFunctionLp (mu := volume) 2 (φ_raw k))
      atTop (𝓝 u.1) := (tendsto_subtype_rng.mp huSeq_lim).congr fun k ↦ by
    rw [← hφ_raw k, TauCeti.D1p0.coe_ofTestFunctionₗ]
  have hval_lim : Tendsto (fun k ↦ TauCeti.testFunctionLp (mu := volume) (d12Exp N) (φ_raw k))
      atTop (𝓝 (d12ValL hN u)) :=
    (((d12ValL hN).continuous.tendsto u).comp huSeq_lim).congr fun k ↦ by
      rw [Function.comp_apply, ← hφ_raw k, d12ValL_def,
        TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ d12Exp_ne_top (d12Exp_eq hN)]
  obtain ⟨ns, hns, hae_val1⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  let φ : ℕ → 𝓓((⊤ : Opens (RN N)), ℝ) := fun k ↦ φ_raw (ns k)
  have hφ_val_ae : ∀ k, (TauCeti.testFunctionLp (mu := volume) (d12Exp N) (φ k) : _ → ℝ) =ᵐ[volume]
      (φ k : _ → ℝ) := fun k ↦
    ae_volume_of_restrict_top (TauCeti.testFunctionLp_apply_ae (d12Exp N) (φ k))
  have hφ_grad_ae : ∀ k, (TauCeti.gradientTestFunctionLp (mu := volume) 2 (φ k) :
      _ → RN N) =ᵐ[volume] ∇ (φ k : _ → ℝ) := fun k ↦
    ae_volume_of_restrict_top (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 (φ k))
  refine ⟨φ, ?_, ?_, ?_⟩
  · filter_upwards [ae_volume_of_restrict_top hae_val1, ae_all_iff.mpr hφ_val_ae] with x hx hφx
    exact hx.congr fun k ↦ hφx k
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (hval_lim.comp hns.tendsto_atTop)).congr fun k ↦ ?_
    exact (congrArg (fun ν ↦ eLpNorm _ (d12Exp N) ν) (restrict_top_eq N)).trans
      (eLpNorm_congr_ae ((hφ_val_ae k).mono fun _ hx ↦ by
        change (TauCeti.testFunctionLp (d12Exp N) (φ k) : _ → ℝ) _ - (d12ValL hN u : _ → ℝ) _ = _
        rw [hx]; rfl))
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (hgrad_lim.comp hns.tendsto_atTop)).congr fun k ↦ ?_
    exact (congrArg (fun ν ↦ eLpNorm _ 2 ν) (restrict_top_eq N)).trans
      (eLpNorm_congr_ae ((hφ_grad_ae k).mono fun _ hx ↦ by
        change (TauCeti.gradientTestFunctionLp 2 (φ k) : _ → _) _ - (u.1 : _ → _) _ = _
        rw [hx]; rfl))

/-- Criterion for membership in `D^{1,2}(ℝ^N)` via compactly supported `C¹` approximations. -/
theorem D12.exists_of_contDiff_cpt_tendsto {N : ℕ} (hN : 3 ≤ N)
    {g : RN N → ℝ} {G : RN N → RN N}
    (hg_lp : MemLp g (d12Exp N) volume) (hG_lp : MemLp G 2 volume)
    (gSeq : ℕ → RN N → ℝ)
    (hgSeq_c1 : ∀ k, ContDiff ℝ (1 : ℕ∞) (gSeq k)) (hgSeq_cpt : ∀ k, HasCompactSupport (gSeq k))
    (hg_lim : Tendsto (fun k ↦ eLpNorm (gSeq k - g) (d12Exp N) volume) atTop (𝓝 0))
    (hG_lim : Tendsto (fun k ↦ eLpNorm (∇ (gSeq k) - G) 2 volume) atTop (𝓝 0)) :
    ∃ w : D12 N, d12Val hN w =ᵐ[volume] g ∧ d12Grad w =ᵐ[volume] G := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have hpstar1 := TauCeti.one_lt_sobolevConjugate one_lt_two (two_lt_cast_of_three_le hN)
  choose ψ hψ_val hψ_grad using fun k : ℕ ↦
    TauCeti.exists_testFunction_close_in_Lp_and_grad_Lp hpstar1.le one_le_two
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (hgSeq_c1 k) (hgSeq_cpt k)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hψ_val_lim : Tendsto (fun k ↦ eLpNorm ((ψ k : _ → ℝ) - g) (d12Exp N)
      (volume.restrict ((⊤ : Opens (RN N)) : Set _))) atTop (𝓝 0) := by
    rw [restrict_top_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinv_lim.add hg_lim) (fun _ ↦ zero_le) fun k ↦ ?_
    rw [show ((ψ k : _ → ℝ) - g) = ((ψ k : _ → ℝ) - gSeq k) + (gSeq k - g) from
      (sub_add_sub_cancel _ _ _).symm]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add (by simpa [d12Exp_def] using hψ_val k) le_rfl)
  have hψ_grad_lim : Tendsto (fun k ↦ eLpNorm (∇ (ψ k : _ → ℝ) - G) 2
      (volume.restrict ((⊤ : Opens (RN N)) : Set _))) atTop (𝓝 0) := by
    rw [restrict_top_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinv_lim.add hG_lim) (fun _ ↦ zero_le) fun k ↦ ?_
    rw [show ∇ (ψ k : _ → ℝ) - G = (∇ (ψ k : _ → ℝ) - ∇ (gSeq k)) + (∇ (gSeq k) - G) from
      (sub_add_sub_cancel _ _ _).symm]
    have hgk : eLpNorm (∇ (ψ k : _ → ℝ) - ∇ (gSeq k)) 2 volume ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using hψ_grad k
    simpa only [one_div] using (eLpNorm_add_le one_le_two).trans (add_le_add hgk le_rfl)
  obtain ⟨w, hw_val, hw_grad⟩ := TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    d12Exp_ne_top (d12Exp_eq hN) (by rw [restrict_top_eq]; exact hg_lp)
    (by rw [restrict_top_eq]; exact hG_lp) ψ hψ_val_lim hψ_grad_lim
  exact ⟨w, ae_volume_of_restrict_top hw_val, ae_volume_of_restrict_top hw_grad⟩

/-- Composition of `u : D12 N` with a Lipschitz `C¹` function `F : ℝ → ℝ` satisfying `F 0 = 0`
and bounded derivative `‖deriv F t‖₊ ≤ M`. -/
theorem D12.exists_compLipschitzC1 {N : ℕ} (hN : 3 ≤ N) {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : D12 N) :
    ∃ w : D12 N,
      d12Val hN w =ᵐ[volume] (fun x ↦ F (d12Val hN u x)) ∧
      d12Grad w =ᵐ[volume] (fun x ↦ deriv F (d12Val hN u x) • d12Grad u x) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM
  obtain ⟨φ, hae_val, hval_eLp, hgrad_eLp⟩ := D12.exists_testFunction_approx hN u
  have hF_mem : MemLp (fun x ↦ F (d12Val hN u x)) (d12Exp N) volume :=
    hlip.comp_memLp hF0 (memLp_d12Val hN u)
  have hF_eLp : Tendsto (fun k ↦ eLpNorm ((fun x ↦ F ((φ k : _ → ℝ) x)) -
      fun x ↦ F (d12Val hN u x)) (d12Exp N) volume) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ (M : ℝ≥0∞) * eLpNorm ((φ k : _ → ℝ) - d12Val hN u)
        (d12Exp N) volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hval_eLp (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    have hm : AEStronglyMeasurable ((fun x ↦ F ((φ k : _ → ℝ) x)) -
        fun x ↦ F (d12Val hN u x)) volume :=
      ((hF.continuous.comp (φ k).continuous).aestronglyMeasurable).sub hF_mem.aestronglyMeasurable
    calc eLpNorm _ (d12Exp N) volume
        ≤ eLpNorm ((M : ℝ) • ((φ k : _ → ℝ) - d12Val hN u)) (d12Exp N) volume :=
          eLpNorm_mono_eNorm hm fun x ↦ by
            rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
              Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg M.coe_nonneg]
            exact ENNReal.ofReal_le_ofReal (by
              simpa [Real.dist_eq] using hlip.dist_le_mul ((φ k : _ → ℝ) x) (d12Val hN u x))
      _ = (M : ℝ≥0∞) * eLpNorm ((φ k : _ → ℝ) - d12Val hN u) (d12Exp N) volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hF_deriv_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hDF_mem : MemLp (fun x ↦ deriv F (d12Val hN u x) • d12Grad u x) 2 volume :=
    ((memLp_d12Grad u).const_smul (M : ℝ)).of_le
      ((hF_deriv_cont.comp_aestronglyMeasurable
        (memLp_d12Val hN u).aestronglyMeasurable).smul (memLp_d12Grad u).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
        exact mul_le_mul_of_nonneg_right
          (by simpa [← NNReal.coe_le_coe] using hM (d12Val hN u x)) (norm_nonneg _))
  have hDF_eLp : Tendsto (fun k ↦ eLpNorm
      ((fun x ↦ deriv F ((φ k : _ → ℝ) x) • ∇ (φ k : _ → ℝ) x) -
        fun x ↦ deriv F (d12Val hN u x) • d12Grad u x) 2 volume) atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun k ↦ eLpNorm
        (fun x ↦ deriv F ((φ k : _ → ℝ) x) • (∇ (φ k : _ → ℝ) x - d12Grad u x)) 2 volume)
        atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_le M.coe_nonneg
        (fun k x ↦ by simpa [Real.norm_eq_abs, ← NNReal.coe_le_coe] using hM ((φ k : _ → ℝ) x))
        (fun k ↦ (hF_deriv_cont.comp (φ k).continuous).aestronglyMeasurable.smul
          (((φ k).contDiff.continuous_gradient (by simp)).aestronglyMeasurable.sub
            (memLp_d12Grad u).aestronglyMeasurable)) hgrad_eLp
    have hterm2 : Tendsto (fun k ↦ eLpNorm
        ((fun x ↦ (deriv F ((φ k : _ → ℝ) x) - deriv F (d12Val hN u x)) • d12Grad u x) - 0)
        2 volume) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 * M : ℝ≥0))
        ENNReal.ofNat_ne_top (.of_forall fun k ↦
          ((hF_deriv_cont.comp (φ k).continuous).aestronglyMeasurable.sub
            (hF_deriv_cont.comp_aestronglyMeasurable
              (memLp_d12Val hN u).aestronglyMeasurable)).smul
            (memLp_d12Grad u).aestronglyMeasurable) (memLp_d12Grad u)
        (.of_forall fun k ↦ .of_forall fun x ↦ ?_) ?_
      · rw [Pi.zero_apply, sub_zero, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), norm_smul, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h1 : |deriv F ((φ k : _ → ℝ) x)| ≤ (M : ℝ) := by
          simpa [Real.norm_eq_abs, ← NNReal.coe_le_coe] using hM ((φ k : _ → ℝ) x)
        have h2 : |deriv F (d12Val hN u x)| ≤ (M : ℝ) := by
          simpa [Real.norm_eq_abs, ← NNReal.coe_le_coe] using hM (d12Val hN u x)
        calc |deriv F ((φ k : _ → ℝ) x) - deriv F (d12Val hN u x)|
            ≤ |deriv F ((φ k : _ → ℝ) x)| + |deriv F (d12Val hN u x)| := abs_sub _ _
          _ ≤ ((2 * M : ℝ≥0) : ℝ) := by push_cast; linarith
      · filter_upwards [hae_val] with x hx
        have hlim : Tendsto (fun k ↦ deriv F ((φ k : _ → ℝ) x) - deriv F (d12Val hN u x))
            atTop (𝓝 0) :=
          sub_self (deriv F (d12Val hN u x)) ▸
            ((hF_deriv_cont.continuousAt.tendsto.comp hx).sub tendsto_const_nhds)
        simpa [Pi.zero_apply] using hlim.smul_const (d12Grad u x)
    simp only [sub_zero] at hterm2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hterm1.add hterm2) (fun _ ↦ zero_le) fun k ↦ ?_
    rw [show (fun x ↦ deriv F ((φ k : _ → ℝ) x) • ∇ (φ k : _ → ℝ) x) -
        (fun x ↦ deriv F (d12Val hN u x) • d12Grad u x) =
      (fun x ↦ deriv F ((φ k : _ → ℝ) x) • (∇ (φ k : _ → ℝ) x - d12Grad u x)) +
        fun x ↦ (deriv F ((φ k : _ → ℝ) x) - deriv F (d12Val hN u x)) • d12Grad u x from by
      ext x; simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul, sub_add_sub_cancel]]
    exact eLpNorm_add_le one_le_two
  let gSeq : ℕ → RN N → ℝ := fun k x ↦ F ((φ k : _ → ℝ) x)
  have hgSeq_grad : ∀ k, ∇ (gSeq k) = fun x ↦ deriv F ((φ k : _ → ℝ) x) • ∇ (φ k : _ → ℝ) x :=
    fun k ↦ funext fun x ↦ by
      have hd1 := (hF.differentiable one_ne_zero ((φ k : _ → ℝ) x)).hasDerivAt
      have hd2 := (((φ k).contDiff.differentiable (by simp)) x).hasGradientAt.hasFDerivAt
      apply ext_inner_right ℝ; intro z
      rw [inner_gradient_left]; change fderiv ℝ (F ∘ fun y ↦ (φ k : _ → ℝ) y) x z = _
      rw [(hd1.comp_hasFDerivAt x hd2).fderiv]; simp [real_inner_smul_left, inner_gradient_left]
  refine D12.exists_of_contDiff_cpt_tendsto hN hF_mem hDF_mem gSeq
    (fun k ↦ (hF.of_le (by simp)).comp ((φ k).contDiff.of_le (by simp)))
    (fun k ↦ (φ k).hasCompactSupport.comp_left hF0) hF_eLp (hDF_eLp.congr fun k ↦ by
      rw [hgSeq_grad k])

/-! ### 2. Shifted positive truncations `(u - k)⁺` in `D^{1,2}(ℝ^N)` -/

private def posPartApprox (δ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)

private theorem continuous_smoothTransition_div (δ : ℝ) :
    Continuous fun s : ℝ ↦ Real.smoothTransition (s / δ) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const _)

private theorem hasDerivAt_posPartApprox (δ t : ℝ) :
    HasDerivAt (posPartApprox δ) (Real.smoothTransition (t / δ)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_smoothTransition_div δ).intervalIntegrable _ _)
    ((continuous_smoothTransition_div δ).stronglyMeasurableAtFilter _ _)
    (continuous_smoothTransition_div δ).continuousAt

private theorem deriv_posPartApprox (δ : ℝ) :
    deriv (posPartApprox δ) = fun t ↦ Real.smoothTransition (t / δ) :=
  funext fun t ↦ (hasDerivAt_posPartApprox δ t).deriv

private theorem contDiff_posPartApprox (δ : ℝ) : ContDiff ℝ 1 (posPartApprox δ) := by
  rw [contDiff_one_iff_deriv, deriv_posPartApprox]
  exact ⟨fun t ↦ (hasDerivAt_posPartApprox δ t).differentiableAt, continuous_smoothTransition_div δ⟩

private theorem nnnorm_deriv_posPartApprox_le (δ t : ℝ) : ‖deriv (posPartApprox δ) t‖₊ ≤ 1 := by
  rw [deriv_posPartApprox, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  simpa using Real.smoothTransition.le_one (t / δ)

private theorem posPartApprox_of_nonpos {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ 0) :
    posPartApprox δ t = 0 := by
  have hcongr : posPartApprox δ t = ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_ge ht] at hs
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_iff.mpr (Or.inr ⟨hs.2, hδ.le⟩))
  rw [hcongr, intervalIntegral.integral_zero]

private theorem abs_posPartApprox_sub_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |posPartApprox δ t - max t 0| ≤ δ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [posPartApprox_of_nonpos hδ ht, max_eq_right ht, sub_zero, abs_zero]; exact hδ.le
  · rw [max_eq_left ht.le]
    have h1 : posPartApprox δ t ≤ t := by
      simpa [posPartApprox] using intervalIntegral.integral_mono_on ht.le
        ((continuous_smoothTransition_div δ).intervalIntegrable 0 t)
        (intervalIntegrable_const (μ := volume) : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 t)
        fun _ _ ↦ Real.smoothTransition.le_one _
    have h2 : t - δ ≤ posPartApprox δ t := by
      rcases le_or_gt t δ with htd | htd
      · have h0 : 0 ≤ posPartApprox δ t := intervalIntegral.integral_nonneg ht.le
          fun _ _ ↦ Real.smoothTransition.nonneg _
        linarith
      · have hsp := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_smoothTransition_div δ).intervalIntegrable (μ := volume) 0 δ)
          ((continuous_smoothTransition_div δ).intervalIntegrable (μ := volume) δ t)
        have hone : ∫ s in δ..t, Real.smoothTransition (s / δ) = ∫ _ in δ..t, (1 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le htd.le] at hs
            exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hs.1)
        have h0 : 0 ≤ ∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ) :=
          intervalIntegral.integral_nonneg hδ.le fun _ _ ↦ Real.smoothTransition.nonneg _
        change (∫ s in (0 : ℝ)..δ, _) + (∫ s in δ..t, _) = posPartApprox δ t at hsp
        simp only [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsp; linarith
    rw [abs_le]; constructor <;> linarith

private theorem tendsto_deriv_posPartApprox {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hd0 : Tendsto d atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ deriv (posPartApprox (d n)) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  simp only [deriv_posPartApprox]
  rcases le_or_gt t 0 with ht | ht
  · simp only [not_lt.mpr ht, ↓reduceIte]
    exact tendsto_const_nhds.congr fun n ↦
      (Real.smoothTransition.zero_of_nonpos (div_nonpos_iff.mpr (Or.inr ⟨ht, (hd n).le⟩))).symm
  · simp only [ht, ↓reduceIte]
    refine tendsto_const_nhds.congr' ((hd0.eventually (gt_mem_nhds ht)).mono fun n hn ↦ ?_)
    exact (Real.smoothTransition.one_of_one_le ((one_le_div (hd n)).2 hn.le)).symm

/-- Shifted positive truncation `(u - k)⁺` in `D12 N` for `k ≥ 0`. -/
theorem D12.exists_posPartAbove {N : ℕ} (hN : 3 ≤ N) {k : ℝ} (hk : 0 ≤ k) (u : D12 N) :
    ∃ w : D12 N,
      d12Val hN w =ᵐ[volume] (fun x ↦ max (d12Val hN u x - k) 0) ∧
      d12Grad w =ᵐ[volume] ({x | k < d12Val hN u x}.indicator (d12Grad u)) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  let d : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by positivity
  have hd_lim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → ℝ → ℝ := fun n t ↦ posPartApprox (d n) (t - k)
  have hF_c1 : ∀ n, ContDiff ℝ 1 (F n) := fun n ↦
    (contDiff_posPartApprox (d n)).comp (contDiff_id.sub contDiff_const)
  have hF_deriv : ∀ n t, deriv (F n) t = deriv (posPartApprox (d n)) (t - k) := fun n t ↦ by
    have hd := ((hasDerivAt_posPartApprox (d n) (t - k)).comp t
      ((hasDerivAt_id t).sub_const k)).deriv
    change deriv (posPartApprox (d n) ∘ fun y ↦ y - k) t = _
    simpa [deriv_posPartApprox, mul_one] using hd
  have hF_M : ∀ n t, ‖deriv (F n) t‖₊ ≤ 1 := fun n t ↦ by
    rw [hF_deriv]; exact nnnorm_deriv_posPartApprox_le (d n) (t - k)
  have hF_0 : ∀ n, F n 0 = 0 := fun n ↦ by
    dsimp [F]; rw [zero_sub]; exact posPartApprox_of_nonpos (hd_pos n) (neg_nonpos.mpr hk)
  choose wSeq hw_val hw_grad using fun n ↦
    D12.exists_compLipschitzC1 hN (hF_c1 n) (hF_M n) (hF_0 n) u
  let targetGrad : RN N → RN N := {x | k < d12Val hN u x}.indicator (d12Grad u)
  have hgrad_lim_ae : ∀ x, Tendsto (fun n ↦ deriv (F n) (d12Val hN u x) • d12Grad u x)
      atTop (𝓝 (targetGrad x)) := fun x ↦ by
    have hpt : targetGrad x = (if k < d12Val hN u x then (1 : ℝ) else 0) • d12Grad u x := by
      by_cases hx : k < d12Val hN u x <;> simp [targetGrad, hx]
    rw [hpt]; simp_rw [hF_deriv]
    simpa only [sub_pos] using
      (tendsto_deriv_posPartApprox hd_pos hd_lim (d12Val hN u x - k)).smul_const (d12Grad u x)
  have hgrad_eLp : Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - targetGrad) 2 volume)
      atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) ENNReal.ofNat_ne_top
      (.of_forall fun n ↦ ((contDiff_one_iff_deriv.mp (hF_c1 n)).2.comp_aestronglyMeasurable
        (memLp_d12Val hN u).aestronglyMeasurable).smul (memLp_d12Grad u).aestronglyMeasurable)
      (memLp_d12Grad u) (.of_forall fun n ↦ .of_forall fun x ↦ ?_) (.of_forall hgrad_lim_ae)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖deriv (F n) (d12Val hN u x) • d12Grad u x‖ ≤ ‖d12Grad u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by simpa [Real.norm_eq_abs, ← NNReal.coe_le_coe] using hF_M n (d12Val hN u x))
    have h2 : ‖targetGrad x‖ ≤ ‖d12Grad u x‖ := by
      by_cases hx : k < d12Val hN u x <;> simp [targetGrad, hx]
    calc ‖deriv (F n) (d12Val hN u x) • d12Grad u x - targetGrad x‖
        ≤ ‖deriv (F n) (d12Val hN u x) • d12Grad u x‖ + ‖targetGrad x‖ := norm_sub_le _ _
      _ ≤ ((2 : ℝ≥0) : ℝ) * ‖d12Grad u x‖ := by push_cast; linarith
  have hgrad_cauchy : CauchySeq wSeq := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := (hgrad_eLp.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr
      (half_pos hε)))).exists_forall_of_atTop
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← Submodule.norm_coe, Lp.norm_def]
    have hsub_ae : (wSeq m - wSeq n).1 =ᵐ[volume]
        fun x ↦ deriv (F m) (d12Val hN u x) • d12Grad u x -
          deriv (F n) (d12Val hN u x) • d12Grad u x := by
      filter_upwards [d12Grad_sub_ae (wSeq m) (wSeq n), hw_grad m, hw_grad n] with x hs h1 h2
      change d12Grad (wSeq m - wSeq n) x = _; rw [hs, h1, h2]
    have heLp_le : eLpNorm (wSeq m - wSeq n).1 2 volume ≤
        eLpNorm ((fun x ↦ deriv (F m) (d12Val hN u x) • d12Grad u x) - targetGrad) 2 volume +
          eLpNorm ((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - targetGrad) 2 volume := by
      rw [eLpNorm_congr_ae hsub_ae, show (fun x ↦ deriv (F m) (d12Val hN u x) • d12Grad u x -
          deriv (F n) (d12Val hN u x) • d12Grad u x) =
        ((fun x ↦ deriv (F m) (d12Val hN u x) • d12Grad u x) - targetGrad) -
          ((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - targetGrad) from
        funext fun _ ↦ (sub_sub_sub_cancel_right _ _ _).symm]
      exact eLpNorm_sub_le one_le_two
    have hlt_e : eLpNorm (wSeq m - wSeq n).1 2
        (volume.restrict ((⊤ : Opens (RN N)) : Set _)) < ENNReal.ofReal ε := by
      rw [congrArg (fun ν ↦ eLpNorm _ 2 ν) (restrict_top_eq N),
        ← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
      exact heLp_le.trans_lt (ENNReal.add_lt_add (hK m hm) (hK n hn))
    have hlt_r := (ENNReal.toReal_lt_toReal (Lp.eLpNorm_ne_top _) ENNReal.ofReal_ne_top).mpr hlt_e
    rwa [ENNReal.toReal_ofReal hε.le] at hlt_r
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hgrad_cauchy
  have hw_grad_eLp :
      Tendsto (fun n ↦ eLpNorm (d12Grad (wSeq n) - d12Grad w) 2 volume) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (tendsto_subtype_rng.mp hw)).congr
      fun n ↦ congrArg (fun ν ↦ eLpNorm _ 2 ν) (restrict_top_eq N)
  have hgrad_diff_zero : eLpNorm (targetGrad - d12Grad w) 2 volume = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun c hc ↦ ?_) bot_le
    rw [zero_add]
    have hsum_t : Tendsto (fun n ↦
        eLpNorm ((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - targetGrad) 2 volume +
        eLpNorm (d12Grad (wSeq n) - d12Grad w) 2 volume) atTop (𝓝 0) := by
      simpa using hgrad_eLp.add hw_grad_eLp
    obtain ⟨n, hn⟩ := (hsum_t.eventually (Iio_mem_nhds hc)).exists
    have hid : targetGrad - d12Grad w =
        -((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - targetGrad) +
          ((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - d12Grad w) := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply, neg_sub]; abel_nf
    have h1 := eLpNorm_add_le (μ := volume) one_le_two
      (f := -((fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - targetGrad))
      (g := (fun x ↦ deriv (F n) (d12Val hN u x) • d12Grad u x) - d12Grad w)
    rw [← hid, eLpNorm_neg] at h1
    exact (h1.trans (add_le_add le_rfl (eLpNorm_congr_ae
      ((hw_grad n).mono fun _ hx ↦ by simp [hx])).le)).trans hn.le
  have hw_grad_ae : d12Grad w =ᵐ[volume] targetGrad :=
    ((eLpNorm_eq_zero_iff (p := 2) (μ := volume) two_ne_zero).mp hgrad_diff_zero).mono
      fun _ hx ↦ (sub_eq_zero.mp hx).symm
  obtain ⟨ns, hns, hae_w⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((d12ValL hN).continuous.tendsto w).comp hw)).exists_seq_tendsto_ae
  have hw_val_ae : d12Val hN w =ᵐ[volume] fun x ↦ max (d12Val hN u x - k) 0 := by
    filter_upwards [ae_volume_of_restrict_top hae_w, ae_all_iff.mpr hw_val] with x hx hws
    have h_sub : Tendsto (fun j ↦ F (ns j) (d12Val hN u x) - max (d12Val hN u x - k) 0)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j ↦ ?_) (hd_lim.comp hns.tendsto_atTop)
      rw [Real.norm_eq_abs]; exact abs_posPartApprox_sub_le (hd_pos (ns j)) (d12Val hN u x - k)
    have h_lim : Tendsto (fun j ↦ F (ns j) (d12Val hN u x)) atTop
        (𝓝 (max (d12Val hN u x - k) 0)) := by
      simpa using h_sub.add_const (max (d12Val hN u x - k) 0)
    exact tendsto_nhds_unique hx (h_lim.congr fun j ↦ (hws (ns j)).symm)
  exact ⟨w, hw_val_ae, hw_grad_ae⟩

/-! ### 3. Truncations and Moser test functions `v_m, w_m` in `WeightedD12 N V` -/

private def truncPowFun (α c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ c then t ^ α else c ^ α + α * c ^ (α - 1) * (t - c)

private theorem truncPowFun_of_nonpos {α : ℝ} (_ : 1 < α) {c : ℝ} (_ : 0 ≤ c)
    {t : ℝ} (ht : t ≤ 0) : truncPowFun α c t = 0 := by
  unfold truncPowFun; split_ifs; rfl

private theorem truncPowFun_eq_of_nonneg {α : ℝ} (hα : 1 < α) {c : ℝ} (hc : 0 ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    truncPowFun α c t = if t ≤ c then t ^ α else c ^ α + α * c ^ (α - 1) * (t - c) := by
  unfold truncPowFun
  rcases eq_or_lt_of_le ht with rfl | ht0
  · by_cases hc0 : 0 ≤ c
    · simp [hc0, Real.zero_rpow (zero_lt_one.trans hα).ne']
    · exact absurd hc hc0
  · simp [not_le.mpr ht0]

private theorem continuous_truncPowIntegrand (α c : ℝ) (hα : 1 < α) :
    Continuous fun s : ℝ ↦ α * (min (max s 0) c) ^ (α - 1) :=
  continuous_const.mul (((continuous_id.max continuous_const).min continuous_const).rpow_const
    fun _ ↦ Or.inr (sub_pos.mpr hα).le)

private theorem hasDerivAt_truncPowFun {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c) (t : ℝ) :
    HasDerivAt (truncPowFun α c) (α * (min (max t 0) c) ^ (α - 1)) t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [max_eq_right ht0.le, min_eq_left hc, Real.zero_rpow hα1.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds ht0).mono fun s hs ↦ truncPowFun_of_nonpos hα hc hs.le)
  · rw [max_self, min_eq_left hc, Real.zero_rpow hα1.ne', mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (Real.rpow_pos_of_pos (div_pos hε hα0) (1 / (α - 1)))] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    simp only [sub_zero, truncPowFun_of_nonpos hα hc le_rfl, smul_zero, Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [truncPowFun_of_nonpos hα hc hs0, abs_zero]; positivity
    · rw [truncPowFun_eq_of_nonneg hα hc hs0.le, abs_of_pos hs0]
      have hmin_pow : min s c ^ (α - 1) ≤ ε / α := by
        have hms : min s c ≤ (ε / α) ^ (1 / (α - 1)) := (min_le_left s c).trans
          ((abs_of_pos hs0).symm ▸ hs.le)
        calc min s c ^ (α - 1)
            ≤ ((ε / α) ^ (1 / (α - 1))) ^ (α - 1) :=
              Real.rpow_le_rpow (le_min hs0.le hc) hms hα1.le
          _ = ε / α := by
              rw [← Real.rpow_mul (div_pos hε hα0).le, one_div_mul_cancel hα1.ne', Real.rpow_one]
      have hlin : (if s ≤ c then s ^ α else c ^ α + α * c ^ (α - 1) * (s - c)) ≤
          α * min s c ^ (α - 1) * s := by
        by_cases hsc : s ≤ c
        · rw [show (if s ≤ c then s ^ α else c ^ α + α * c ^ (α - 1) * (s - c)) = s ^ α by
              simp [hsc], min_eq_left hsc,
            show s ^ α = 1 * s ^ (α - 1) * s by
              rw [one_mul, ← Real.rpow_add_one hs0.ne', sub_add_cancel]]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα.le
            (Real.rpow_nonneg hs0.le _)) hs0.le
        · have hcs : c < s := lt_of_not_ge hsc
          rw [show (if s ≤ c then s ^ α else c ^ α + α * c ^ (α - 1) * (s - c)) =
              c ^ α + α * c ^ (α - 1) * (s - c) by simp [hsc], min_eq_right hcs.le]
          rcases eq_or_lt_of_le hc with rfl | hcp
          · rw [Real.zero_rpow hα0.ne', Real.zero_rpow hα1.ne', mul_zero, zero_mul, zero_add,
              zero_mul]
          · have hc_pow : c ^ α = c ^ (α - 1) * c := by
              rw [← Real.rpow_add_one hcp.ne', sub_add_cancel]
            have hc1 : c ^ (α - 1) * c ≤ α * c ^ (α - 1) * c :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
                (Real.rpow_nonneg hc _) hα.le) hc
            linarith
      have hnn : 0 ≤ if s ≤ c then s ^ α else c ^ α + α * c ^ (α - 1) * (s - c) := by
        split_ifs with hsc
        · exact Real.rpow_nonneg hs0.le α
        · exact add_nonneg (Real.rpow_nonneg hc α) (mul_nonneg (mul_nonneg hα0.le
            (Real.rpow_nonneg hc _)) (sub_nonneg.mpr (le_of_not_ge hsc)))
      rw [abs_of_nonneg hnn]
      calc _ ≤ α * min s c ^ (α - 1) * s := hlin
        _ ≤ α * (ε / α) * s := by gcongr
        _ = ε * s := by field_simp [hα0.ne']
  · rcases lt_trichotomy t c with htc | rfl | htc
    · rw [max_eq_left ht0.le, min_eq_left htc.le]
      refine (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).congr_of_eventuallyEq ?_
      filter_upwards [(lt_mem_nhds ht0).and (gt_mem_nhds htc)] with s hs
      exact (truncPowFun_eq_of_nonneg hα hc hs.1.le).trans (by simp [hs.2.le])
    · have hrc : 0 < t := ht0
      have hd_rpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl hrc.ne')
      have hd_lin : HasDerivAt (fun s ↦ t ^ α + α * t ^ (α - 1) * (s - t))
          (α * t ^ (α - 1)) t := by
        simpa [mul_one] using (((hasDerivAt_id t).sub_const t).const_mul
          (α * t ^ (α - 1))).const_add (t ^ α)
      have h_eq_c : truncPowFun α t t = t ^ α := by
        rw [truncPowFun_eq_of_nonneg hα hc hrc.le]; simp
      rw [max_eq_left hrc.le, min_self, hasDerivAt_iff_tendsto] at *
      have h1 : Tendsto (fun x ↦ ‖x - t‖⁻¹ * ‖truncPowFun α t x - truncPowFun α t t -
          (x - t) * (α * t ^ (α - 1))‖) (𝓝[≤] t) (𝓝 0) := by
        refine (hd_rpow.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioc_mem_nhdsLE hrc] with s hs
        rw [h_eq_c, truncPowFun_eq_of_nonneg hα hc hs.1.le]; simp [hs.2]
      have h2 : Tendsto (fun x ↦ ‖x - t‖⁻¹ * ‖truncPowFun α t x - truncPowFun α t t -
          (x - t) * (α * t ^ (α - 1))‖) (𝓝[≥] t) (𝓝 0) := by
        refine (hd_lin.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
        rcases eq_or_lt_of_le hs with rfl | hcs
        · simp [h_eq_c]
        · rw [h_eq_c, truncPowFun_eq_of_nonneg hα hc (hrc.le.trans hs)]; simp [hcs.not_ge]
      rw [← nhdsLE_sup_nhdsGE (a := t), tendsto_sup]
      exact ⟨h1, h2⟩
    · rw [max_eq_left ht0.le, min_eq_right htc.le]
      have hd_lin : HasDerivAt (fun s ↦ c ^ α + α * c ^ (α - 1) * (s - c))
          (α * c ^ (α - 1)) t := by
        simpa [mul_one] using (((hasDerivAt_id t).sub_const c).const_mul
          (α * c ^ (α - 1))).const_add (c ^ α)
      refine hd_lin.congr_of_eventuallyEq ?_
      filter_upwards [(lt_mem_nhds ht0).and (lt_mem_nhds htc)] with s hs
      exact (truncPowFun_eq_of_nonneg hα hc hs.1.le).trans (by simp [not_le.mpr hs.2])

private theorem deriv_truncPowFun {α : ℝ} (hα : 1 < α) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    deriv (truncPowFun α c) t = α * (min (max t 0) c) ^ (α - 1) :=
  (hasDerivAt_truncPowFun hα hc t).deriv

private theorem contDiff_truncPowFun {α : ℝ} (hα : 1 < α) {c : ℝ} (hc : 0 ≤ c) :
    ContDiff ℝ 1 (truncPowFun α c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_truncPowFun hα hc t).differentiableAt, ?_⟩
  simp_rw [funext (deriv_truncPowFun hα hc)]; exact continuous_truncPowIntegrand α c hα

private theorem nnnorm_deriv_truncPowFun_le {α : ℝ} (hα : 1 < α) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖deriv (truncPowFun α c) t‖₊ ≤ (α * c ^ (α - 1)).toNNReal := by
  rw [deriv_truncPowFun hα hc t, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (mul_nonneg (zero_lt_one.trans hα).le
      (Real.rpow_nonneg (le_min (le_max_right _ _) hc) _))]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min (le_max_right _ _) hc)
    (min_le_right _ _) (sub_pos.mpr hα).le) (zero_lt_one.trans hα).le).trans
    (Real.le_coe_toNNReal _)

private def moserCut (σ m : ℝ) : ℝ := if m ≤ 0 then 0 else m ^ (1 / (σ - 1))

private theorem moserCut_nonneg (σ m : ℝ) : 0 ≤ moserCut σ m := by
  unfold moserCut; split_ifs with hm <;> [exact le_rfl; exact Real.rpow_nonneg (le_of_not_ge hm) _]

private theorem moserCut_rpow_sub_one {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    moserCut σ m ^ (σ - 1) = m := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  unfold moserCut; split_ifs with hm0
  · rw [le_antisymm hm0 hm, Real.zero_rpow hσ1.ne']
  · rw [← Real.rpow_mul (le_of_not_ge hm0), one_div_mul_cancel hσ1.ne', Real.rpow_one]

private theorem moserCut_le_iff {σ m x : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    x ^ (σ - 1) ≤ m ↔ x ≤ moserCut σ m := by
  nth_rw 1 [← moserCut_rpow_sub_one hσ hm]
  exact Real.rpow_le_rpow_iff hx (moserCut_nonneg σ m) (sub_pos.mpr hσ)

namespace WeightedD12

variable {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}

/-- Composition of `u ∈ WeightedD12 N V hV` with a Lipschitz `C¹` function `F : ℝ → ℝ`
(`F 0 = 0`). -/
def compLipschitzC1 {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (hF0 : F 0 = 0) (u : WeightedD12 N V hV) : WeightedD12 N V hV :=
  let h := D12.exists_compLipschitzC1 hV.dim_ge hF hM hF0 u.toD12
  ⟨h.choose, MemWeightedD12.of_abs_le hV u.mem (h.choose_spec.1.mono fun x hx ↦ by
    rw [hx]
    simpa [Real.dist_eq, hF0, val_def] using
      (lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM).dist_le_mul
        (u.val x) 0)⟩

/-- Representative of `u.compLipschitzC1` equals `F ∘ u.val` a.e. -/
theorem val_compLipschitzC1_ae {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : WeightedD12 N V hV) :
    (u.compLipschitzC1 hF hM hF0).val =ᵐ[volume] fun x ↦ F (u.val x) :=
  (D12.exists_compLipschitzC1 hV.dim_ge hF hM hF0 u.toD12).choose_spec.1

/-- Weak gradient of `u.compLipschitzC1` equals `(F' ∘ u.val) • u.grad` a.e. -/
theorem grad_compLipschitzC1_ae {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : WeightedD12 N V hV) :
    (u.compLipschitzC1 hF hM hF0).grad =ᵐ[volume] fun x ↦ deriv F (u.val x) • u.grad x :=
  (D12.exists_compLipschitzC1 hV.dim_ge hF hM hF0 u.toD12).choose_spec.2

/-- Shifted positive truncation `(u - k)⁺` in `WeightedD12 N V hV` for `k ≥ 0`. -/
def posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : WeightedD12 N V hV) : WeightedD12 N V hV :=
  let h := D12.exists_posPartAbove hV.dim_ge hk u.toD12
  ⟨h.choose, MemWeightedD12.of_abs_le hV u.mem (M := 1) (h.choose_spec.1.mono fun x hx ↦ by
    rw [hx, one_mul, abs_of_nonneg (le_max_right _ _)]
    have hle : max (u.val x - k) 0 ≤ max (u.val x) 0 := max_le_max (sub_le_self _ hk) le_rfl
    simpa only [val_def] using hle.trans (max_le (le_abs_self _) (abs_nonneg _)))⟩

/-- Representative of `u.posPartAbove hk` equals `max (u.val x - k) 0` a.e. -/
theorem val_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : WeightedD12 N V hV) :
    (u.posPartAbove hk).val =ᵐ[volume] fun x ↦ max (u.val x - k) 0 :=
  (D12.exists_posPartAbove hV.dim_ge hk u.toD12).choose_spec.1

/-- Weak gradient of `u.posPartAbove hk` equals `{u > k}.indicator u.grad` a.e. -/
theorem grad_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : WeightedD12 N V hV) :
    (u.posPartAbove hk).grad =ᵐ[volume] {x | k < u.val x}.indicator u.grad :=
  (D12.exists_posPartAbove hV.dim_ge hk u.toD12).choose_spec.2

/-- Positive part `u⁺` in `WeightedD12 N V hV`. -/
def posPart (u : WeightedD12 N V hV) : WeightedD12 N V hV := u.posPartAbove le_rfl

/-- Negative part `u⁻ = (-u)⁺` in `WeightedD12 N V hV`. -/
def negPart (u : WeightedD12 N V hV) : WeightedD12 N V hV := (-u).posPart

/-- Representative of `u.posPart` equals `max (u.val x) 0` a.e. -/
theorem val_posPart_ae (u : WeightedD12 N V hV) :
    u.posPart.val =ᵐ[volume] fun x ↦ max (u.val x) 0 := by
  filter_upwards [u.val_posPartAbove_ae le_rfl] with x hx; simpa only [posPart, sub_zero] using hx

/-- Weak gradient of `u.posPart` equals `{u > 0}.indicator u.grad` a.e. -/
theorem grad_posPart_ae (u : WeightedD12 N V hV) :
    u.posPart.grad =ᵐ[volume] {x | 0 < u.val x}.indicator u.grad :=
  u.grad_posPartAbove_ae le_rfl

/-- Representative of `u.negPart` equals `max (-u.val x) 0` a.e. -/
theorem val_negPart_ae (u : WeightedD12 N V hV) :
    u.negPart.val =ᵐ[volume] fun x ↦ max (-u.val x) 0 := by
  filter_upwards [(-u).val_posPart_ae, val_neg_ae u] with x hx hn
  change (-u).posPart.val x = _; rw [hx, hn]

/-- Weak gradient of `u.negPart` equals `-{u < 0}.indicator u.grad` a.e. -/
theorem grad_negPart_ae (u : WeightedD12 N V hV) :
    u.negPart.grad =ᵐ[volume] fun x ↦ -({y | u.val y < 0}.indicator u.grad x) := by
  filter_upwards [(-u).grad_posPart_ae, val_neg_ae u, grad_neg_ae u] with x hx hvn hgn
  change (-u).posPart.grad x = _; rw [hx]
  by_cases hy : u.val x < 0
  · rw [indicator_of_mem (by rw [hvn]; exact neg_pos.mpr hy : 0 < (-u).val x),
      indicator_of_mem hy, hgn]
  · rw [indicator_of_notMem (by rw [hvn]; exact not_lt.mpr (neg_nonpos.mpr (not_lt.mp hy)) :
      ¬ 0 < (-u).val x), indicator_of_notMem hy, neg_zero]

@[simp] theorem posPart_sub_negPart (u : WeightedD12 N V hV) : u.posPart - u.negPart = u := by
  refine WeightedD12.ext (D12.ext_val hV.dim_ge ?_)
  filter_upwards [val_sub_ae u.posPart u.negPart, u.val_posPart_ae, u.val_negPart_ae]
    with x hs hp hn
  change (u.posPart - u.negPart).val x = u.val x; rw [hs, hp, hn]
  rcases le_or_gt (u.val x) 0 with h | h <;> simp [h]

/-- Orthogonality `⟪u⁺, u⁻⟫ = 0` in `WeightedD12 N V hV`. -/
theorem inner_posPart_negPart (u : WeightedD12 N V hV) : ⟪u.posPart, u.negPart⟫_ℝ = 0 := by
  rw [inner_eq_integral]; refine integral_eq_zero_of_ae ?_
  filter_upwards [u.val_posPart_ae, u.val_negPart_ae, u.grad_posPart_ae, u.grad_negPart_ae]
    with x hvp hvn hgp hgn
  rw [hvp, hvn, hgp, hgn]
  rcases le_or_gt (u.val x) 0 with hx | hx
  · simp [hx, not_lt.mpr hx]
  · simp [hx.le, not_lt.mpr hx.le]

/-- Identity `⟪u, u⁻⟫ = -‖u⁻‖²` in `WeightedD12 N V hV`. -/
theorem inner_negPart (u : WeightedD12 N V hV) : ⟪u, u.negPart⟫_ℝ = -‖u.negPart‖ ^ 2 := by
  rw [show ⟪u, u.negPart⟫_ℝ = ⟪u.posPart - u.negPart, u.negPart⟫_ℝ by rw [u.posPart_sub_negPart],
    inner_sub_left, u.inner_posPart_negPart, zero_sub, real_inner_self_eq_norm_sq]

/-- Pythagorean identity `‖u⁺‖² + ‖u⁻‖² = ‖u‖²` in `WeightedD12 N V hV`. -/
theorem norm_posPart_sq_add_norm_negPart_sq (u : WeightedD12 N V hV) :
    ‖u.posPart‖ ^ 2 + ‖u.negPart‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [show ‖u‖ ^ 2 = ‖u.posPart - u.negPart‖ ^ 2 by rw [u.posPart_sub_negPart],
    norm_sub_sq_real, u.inner_posPart_negPart]; ring

/-- Norm contraction `‖u⁺‖ ≤ ‖u‖`. -/
theorem norm_posPart_le (u : WeightedD12 N V hV) : ‖u.posPart‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by linarith [u.norm_posPart_sq_add_norm_negPart_sq, sq_nonneg ‖u.negPart‖])
    (norm_nonneg u)

/-- Norm contraction `‖u⁻‖ ≤ ‖u‖`. -/
theorem norm_negPart_le (u : WeightedD12 N V hV) : ‖u.negPart‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by linarith [u.norm_posPart_sq_add_norm_negPart_sq, sq_nonneg ‖u.posPart‖])
    (norm_nonneg u)

private def moserAux (v : WeightedD12 N V hV) {σ α m M : ℝ} (hα : 1 < α) : WeightedD12 N V hV :=
  v.compLipschitzC1 (contDiff_truncPowFun hα (moserCut_nonneg σ m))
    (nnnorm_deriv_truncPowFun_le hα (moserCut_nonneg σ m))
    (truncPowFun_of_nonpos hα (moserCut_nonneg σ m) le_rfl) -
    ((α - 1) * M) • v.posPartAbove (moserCut_nonneg σ m)

/-- **Moser test function `w_m`**: `w_m ∈ WeightedD12 N V hV`, equal a.e.
to `v^σ` on `{v^{σ-1} ≤ m}` and `m v` on `{v^{σ-1} > m}`, for `v ≥ 0` a.e. (`σ > 1`,
`m ≥ 0`). -/
def moserW (v : WeightedD12 N V hV) {σ m : ℝ} (hσ : 1 < σ) (_ : 0 ≤ m) :
    WeightedD12 N V hV :=
  moserAux v (σ := σ) (m := m) (M := m) hσ

/-- **Moser test function `v_m`**: `v_m ∈ WeightedD12 N V hV`, equal a.e.
to `v^{2σ-1}` on `{v^{σ-1} ≤ m}` and `m² v` on `{v^{σ-1} > m}`, for `v ≥ 0` a.e. (`σ > 1`,
`m ≥ 0`). -/
def moserV (v : WeightedD12 N V hV) {σ m : ℝ} (hσ : 1 < σ) (_ : 0 ≤ m) :
    WeightedD12 N V hV :=
  moserAux v (σ := σ) (m := m) (M := m ^ 2) (by linarith : 1 < 2 * σ - 1)

private lemma val_moserAux_ae (v : WeightedD12 N V hV) (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ α m M : ℝ} (hσ : 1 < σ) (hα : 1 < α) (hm : 0 ≤ m)
    (hc_pow_α : moserCut σ m ^ (α - 1) = M) :
    (moserAux v (σ := σ) (m := m) (M := M) hα).val =ᵐ[volume]
      fun x ↦ if v.val x ^ (σ - 1) ≤ m then v.val x ^ α else M * v.val x := by
  have hc := moserCut_nonneg σ m
  filter_upwards [hv, val_sub_ae (hV := hV) _ _,
    v.val_compLipschitzC1_ae (contDiff_truncPowFun hα hc)
      (nnnorm_deriv_truncPowFun_le hα hc) (truncPowFun_of_nonpos hα hc le_rfl),
    val_smul_ae (hV := hV) ((α - 1) * M) (v.posPartAbove hc), v.val_posPartAbove_ae hc]
    with x hx hsub hcomp hsm hpos
  rw [moserAux, hsub, hcomp, hsm, hpos, truncPowFun_eq_of_nonneg hα hc hx]
  have hiff := moserCut_le_iff hσ hm hx
  by_cases hxc : v.val x ≤ moserCut σ m
  · simp [hxc, hiff.mpr hxc]
  · have hcx : moserCut σ m < v.val x := lt_of_not_ge hxc
    have hc_pow2 : moserCut σ m ^ α = M * moserCut σ m := by
      rcases eq_or_lt_of_le hc with hc0 | hc0
      · rw [← hc0, Real.zero_rpow (zero_lt_one.trans hα).ne', mul_zero]
      · rw [show α = (α - 1) + 1 by ring, Real.rpow_add hc0, Real.rpow_one, hc_pow_α]
    simp only [hxc, ↓reduceIte, mt hiff.mp hxc, max_eq_left (sub_pos.mpr hcx).le,
      hc_pow_α, hc_pow2]; ring

private lemma grad_moserAux_ae (v : WeightedD12 N V hV) (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ α m M : ℝ} (hσ : 1 < σ) (hα : 1 < α) (hm : 0 ≤ m)
    (hc_pow_α : moserCut σ m ^ (α - 1) = M) :
    (moserAux v (σ := σ) (m := m) (M := M) hα).grad =ᵐ[volume]
      fun x ↦ if v.val x ^ (σ - 1) ≤ m then (α * v.val x ^ (α - 1)) • v.grad x
        else M • v.grad x := by
  have hc := moserCut_nonneg σ m
  filter_upwards [hv, grad_sub_ae (hV := hV) _ _,
    v.grad_compLipschitzC1_ae (contDiff_truncPowFun hα hc)
      (nnnorm_deriv_truncPowFun_le hα hc) (truncPowFun_of_nonpos hα hc le_rfl),
    grad_smul_ae (hV := hV) ((α - 1) * M) (v.posPartAbove hc), v.grad_posPartAbove_ae hc]
    with x hx hsub hcomp hsm hpos
  rw [moserAux, hsub, hcomp, hsm, hpos, deriv_truncPowFun hα hc]
  have hiff := moserCut_le_iff hσ hm hx
  by_cases hxc : v.val x ≤ moserCut σ m
  · simp [hiff.mpr hxc, hx, hxc, not_lt.mpr hxc]
  · have hcx : moserCut σ m < v.val x := lt_of_not_ge hxc
    have hmem_ind : {y | moserCut σ m < v.val y}.indicator v.grad x = v.grad x :=
      indicator_of_mem (s := {y | moserCut σ m < v.val y}) hcx v.grad
    rw [ite_eq_right (fun h ↦ absurd (hiff.mp h) hxc), max_eq_left hx, min_eq_right hcx.le,
      hc_pow_α, hmem_ind, ← sub_smul]
    congr 1; ring

/-- Piecewise a.e. formula for `w_m` (`v.moserW`). -/
theorem val_moserW_ae {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    (v.moserW hσ hm).val =ᵐ[volume] fun x ↦
      if v.val x ^ (σ - 1) ≤ m then v.val x ^ σ else m * v.val x :=
  val_moserAux_ae v hv hσ hσ hm (moserCut_rpow_sub_one hσ hm)

/-- Piecewise a.e. gradient formula for `w_m` (`v.moserW`). -/
theorem grad_moserW_ae {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    (v.moserW hσ hm).grad =ᵐ[volume] fun x ↦
      if v.val x ^ (σ - 1) ≤ m then (σ * v.val x ^ (σ - 1)) • v.grad x else m • v.grad x :=
  grad_moserAux_ae v hv hσ hσ hm (moserCut_rpow_sub_one hσ hm)

private lemma moserCut_rpow_two_sub {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    moserCut σ m ^ ((2 * σ - 1) - 1) = m ^ 2 := by
  rw [show (2 * σ - 1) - 1 = (σ - 1) * (2 : ℕ) by norm_num; ring,
    Real.rpow_mul (moserCut_nonneg σ m), moserCut_rpow_sub_one hσ hm, Real.rpow_natCast]

/-- Piecewise a.e. formula for `v_m` (`v.moserV`). -/
theorem val_moserV_ae {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    (v.moserV hσ hm).val =ᵐ[volume] fun x ↦
      if v.val x ^ (σ - 1) ≤ m then v.val x ^ (2 * σ - 1) else m ^ 2 * v.val x :=
  val_moserAux_ae v hv hσ (by linarith : 1 < 2 * σ - 1) hm (moserCut_rpow_two_sub hσ hm)

/-- Piecewise a.e. gradient formula for `v_m` (`v.moserV`). -/
theorem grad_moserV_ae {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    (v.moserV hσ hm).grad =ᵐ[volume] fun x ↦
      if v.val x ^ (σ - 1) ≤ m then
        ((2 * σ - 1) * v.val x ^ (2 * σ - 2)) • v.grad x
      else (m ^ 2) • v.grad x := by
  have h0 := grad_moserAux_ae v hv hσ (by linarith : 1 < 2 * σ - 1) hm (moserCut_rpow_two_sub hσ hm)
  change (v.moserV hσ hm).grad =ᵐ[volume] _
  rw [moserV]; refine h0.mono fun x hx ↦ ?_; rw [hx, show (2 * σ - 1) - 1 = 2 * σ - 2 by ring]

/-- Pointwise a.e. algebraic identity `v * v_m = w_m²`. -/
theorem moser_prod_eq_sq_ae {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    (fun x ↦ v.val x * (v.moserV hσ hm).val x) =ᵐ[volume]
      fun x ↦ ((v.moserW hσ hm).val x) ^ 2 := by
  filter_upwards [hv, v.val_moserV_ae hv hσ hm, v.val_moserW_ae hv hσ hm] with x hx hv_eq hw_eq
  rw [hv_eq, hw_eq]
  by_cases hxc : v.val x ^ (σ - 1) ≤ m
  · simp only [hxc, ↓reduceIte]
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_mul, Real.zero_rpow (zero_lt_one.trans hσ).ne', zero_pow two_ne_zero]
    · rw [← Real.rpow_one_add' hx0.le (by linarith : (1 : ℝ) + (2 * σ - 1) ≠ 0),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx0.le]; congr 1; ring
  · simp only [hxc, ↓reduceIte]; ring

/-- Pointwise a.e. gradient estimate `‖∇ w_m‖² ≤ (σ² / (2σ - 1)) ⟪∇v, ∇v_m⟫`. -/
theorem moser_inner_grad_nonneg_and_le_ae {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    ∀ᵐ x, ‖(v.moserW hσ hm).grad x‖ ^ 2 ≤
      (σ ^ 2 / (2 * σ - 1)) * ⟪v.grad x, (v.moserV hσ hm).grad x⟫_ℝ := by
  have h2σ : 0 < 2 * σ - 1 := by linarith
  filter_upwards [hv, v.grad_moserW_ae hv hσ hm, v.grad_moserV_ae hv hσ hm] with x hx hw_g hv_g
  rw [hw_g, hv_g]
  by_cases hxc : v.val x ^ (σ - 1) ≤ m
  · simp only [hxc, ↓reduceIte, norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hx _)), inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    rw [show (v.val x ^ (σ - 1)) ^ (2 : ℕ) = v.val x ^ (2 * σ - 2) by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; congr 1; norm_num; ring]
    have hmul : (2 * σ - 1) * (σ ^ 2 / (2 * σ - 1)) = σ ^ 2 := mul_div_cancel₀ _ h2σ.ne'
    have heq : σ ^ 2 * v.val x ^ (2 * σ - 2) * ‖v.grad x‖ ^ 2 =
        σ ^ 2 / (2 * σ - 1) * ((2 * σ - 1) * v.val x ^ (2 * σ - 2) * ‖v.grad x‖ ^ 2) := by
      calc σ ^ 2 * v.val x ^ (2 * σ - 2) * ‖v.grad x‖ ^ 2
          = ((2 * σ - 1) * (σ ^ 2 / (2 * σ - 1))) * v.val x ^ (2 * σ - 2) * ‖v.grad x‖ ^ 2 := by
            rw [hmul]
        _ = _ := by ring
    exact heq.le
  · simp only [hxc, ↓reduceIte, norm_smul, Real.norm_of_nonneg hm,
      inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    have hcoeff : (1 : ℝ) ≤ σ ^ 2 / (2 * σ - 1) := by
      rw [one_le_div h2σ]; nlinarith [sq_nonneg (σ - 1)]
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖v.grad x‖)]

/-- **Equation**: `∫ ‖∇ w_m‖² ≤ (σ² / (2σ - 1)) * ∫ ⟪∇v, ∇v_m⟫`. -/
theorem moser_integral_grad_le {v : WeightedD12 N V hV} (hv : ∀ᵐ x, 0 ≤ v.val x)
    {σ m : ℝ} (hσ : 1 < σ) (hm : 0 ≤ m) :
    ∫ x, ‖(v.moserW hσ hm).grad x‖ ^ 2 ≤
      (σ ^ 2 / (2 * σ - 1)) * ∫ x, ⟪v.grad x, (v.moserV hσ hm).grad x⟫_ℝ := by
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_norm_grad_sq _)
    (((memLp_d12Grad _).integrable_inner (memLp_d12Grad _)).const_mul _)
    (moser_inner_grad_nonneg_and_le_ae hv hσ hm)

end WeightedD12

end Papers.arxiv_2212_13300

end
