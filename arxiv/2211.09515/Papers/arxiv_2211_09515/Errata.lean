module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2211_09515.AppendixAnalysis
public import Papers.arxiv_2211_09515.AppendixLinearAlgebra
public import Papers.arxiv_2211_09515.LinearGS
public import Papers.arxiv_2211_09515.NonlinearGS
public import Papers.arxiv_2211_09515.RandomNetworkCLT

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Errata Counterexamples for `arXiv:2211.09515`
Standard-Lean-axiom counterexamples for the 7 discrepancies (`elsarticle-template-num.tex`). -/

namespace Papers.arxiv_2211_09515
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Bundle InnerProductSpace Manifold Matrix NNReal Real Topology

/-! ### 1. Sign Typo in `eig_lemma` (`L1181-1187`) -/
/-- **Appendix `eig_lemma` (`L1181-1187`) sign counterexample**: on `N = 1`, `A = 1`, `t = 1 ≥ 0`,
`maxEigenvalue (exp (-1 • A)) = exp (-1) ≠ exp (1 * minEigenvalue A)`. -/
theorem erratum_eig_lemma_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ hA : A.PosDef, (0 : ℝ) ≤ 1 ∧ hA.isHermitian.minEigenvalue = 1 ∧
      (posDef_exp_neg_smul hA.isHermitian 1).isHermitian.maxEigenvalue = Real.exp (-1) ∧
      (posDef_exp_neg_smul hA.isHermitian 1).isHermitian.maxEigenvalue ≠
        Real.exp (1 * hA.isHermitian.minEigenvalue) := by
  intro A; have hA : A.PosDef := Matrix.PosDef.one
  have hAmin : hA.isHermitian.minEigenvalue = 1 := by
    obtain ⟨i, hi⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let v := hA.isHermitian.eigenvectorBasis 0
    rw [← hi, Subsingleton.elim i 0, hA.isHermitian.eigenvalues_eq 0,
      show star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ‖v‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [A, dotProduct, sq],
      hA.isHermitian.eigenvectorBasis.orthonormal.1 0, one_pow, RCLike.re_to_real]
  have hmax := eig_lemma_maxEigenvalue hA.isHermitian zero_le_one; rw [hAmin, neg_one_mul] at hmax
  exact ⟨hA, zero_le_one, hAmin, hmax,
    by rw [hmax, hAmin, mul_one]; exact (Real.exp_lt_exp.mpr (by norm_num)).ne⟩

/-! ### 2. `GS_iff_as`: Necessity of `IsClosed V` and `V.Nonempty` (`L316-332`) -/
/-- **Section 2 (`GS_iff_as`, `L316-332`) necessity of `IsClosed V`**: on `N = 1`, `M = ℝ`,
`φ = id`, `ω = 0`, `F x z = -x`, `V = {x | x.ofLp 0 ∈ Ioo 0 1}`, no `f` solves `IsUniformVGS`. -/
theorem erratum_gs_iff_as_not_isClosed_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun x _ ↦ -x
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1}
    let φ : Flow ℝ ℝ := Flow.id ℝ ℝ; let ω : ℝ → ℝ := 0
    V.Nonempty ∧ ¬ IsClosed V ∧ ContDiff ℝ 1 (Function.uncurry F) ∧
      (∀ d x y, ‖F x d - F y d‖ ≤ 1 * ‖x - y‖) ∧ Continuous ω ∧
      (∀ m, IsVInvariant F (fun s ↦ ω (φ s m)) V) ∧
      IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V ∧
      ¬ ∃ f : ℝ → EuclideanSpace ℝ (Fin 1), IsUniformVGS F φ ω V f := by
  intro F V φ ω
  have hF_lip d x y : ‖F x d - F y d‖ ≤ 1 * ‖x - y‖ := by
    simp only [F, one_mul, sub_neg_eq_add]; rw [neg_add_eq_sub, norm_sub_rev]
  have hVne : V.Nonempty := ⟨WithLp.toLp 2 ![1 / 2], by simp [V]; norm_num⟩
  have hsol x₀ t : reservoirSol F (fun _ ↦ (0 : ℝ)) x₀ t = Real.exp (-t) • x₀ :=
    (eq_reservoirSol_of_hasDerivAt continuous_fst.neg hF_lip (z := fun _ ↦ (0 : ℝ))
      continuous_const (γ := fun s ↦ Real.exp (-s) • x₀) (by simp) (fun s ↦ by simpa only
        [F, mul_neg, mul_one, neg_smul] using ((hasDerivAt_neg s).exp).smul_const x₀) t).symm
  refine ⟨hVne, fun hcl ↦ ?_, contDiff_fst.neg, hF_lip, continuous_zero, fun _ ↦ ?_, ?_,
    fun ⟨f, hf⟩ ↦ ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ • e₀) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ))))).smul_const e₀
    simpa [V] using hcl.mem_of_tendsto h2 (.of_forall fun n ↦ by
      simp only [V, e₀, mem_ofPred_eq, mem_Ioo, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_fin_one, mul_one]
      exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)
  · rw [isVInvariant_def]; intro x₀ hx₀ t ht
    change reservoirSol F (fun _ ↦ (0 : ℝ)) x₀ t ∈ V; rw [hsol]
    simp only [V, mem_ofPred_eq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mem_Ioo] at hx₀ ⊢
    exact ⟨mul_pos (Real.exp_pos _) hx₀.1, (mul_le_of_le_one_left hx₀.1.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans_lt hx₀.2⟩
  · rw [isUniformVAsymptoticallyStable_def]
    refine ⟨fun t ↦ Real.exp (-t), fun _ _ ↦ Real.exp_pos _, Real.tendsto_exp_atBot.comp
      tendsto_neg_atTop_atBot, fun _ x₀ y₀ hx₀ hy₀ t _ ↦ ?_⟩
    change ‖reservoirSol F (fun _ ↦ (0 : ℝ)) x₀ t - reservoirSol F (fun _ ↦ (0 : ℝ)) y₀ t‖ ≤ _
    rw [hsol, hsol, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      EuclideanSpace.norm_eq, Fin.sum_univ_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (by
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        using (abs_lt.mpr ⟨by linarith [hx₀.1, hy₀.2], by linarith [hx₀.2, hy₀.1]⟩).le)
  · rw [isUniformVGS_def] at hf; obtain ⟨_, hfV, ψ, _, hψ0, hbound⟩ := hf; obtain ⟨r, hr⟩ := hVne
    have ht0 : Tendsto (fun t ↦ ψ t + Real.exp (-t) * ‖r‖) atTop (𝓝 0) := by
      simpa using hψ0.add ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖r‖)
    have hlim : ‖f 0‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht0
      ((eventually_ge_atTop 0).mono fun t ht ↦ by
        have hb := hbound r hr 0 t ht
        change ‖f 0 - reservoirSol F (fun _ ↦ (0 : ℝ)) r t‖ ≤ ψ t at hb; rw [hsol] at hb
        have ht1 := norm_add_le (f 0 - Real.exp (-t) • r) (Real.exp (-t) • r)
        rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at ht1; linarith)
    simpa [V, norm_le_zero_iff.mp hlim] using hfV 0

/-- **Section 2 (`GS_iff_as`, `L316-332`) necessity of `V.Nonempty`**: on `N = 1`, `M = ℝ`,
`φ = id`, `ω = 0`, `F x z = ![1]`, `V = ∅`, `IsUniformVGSAmbient` holds, yet PDE fails. -/
theorem erratum_gs_iff_as_empty_V_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 ![1]
    let V : Set (EuclideanSpace ℝ (Fin 1)) := ∅; let φ : Flow ℝ ℝ := Flow.id ℝ ℝ
    let ω : ℝ → ℝ := 0
    ContDiff ℝ 1 (Function.uncurry F) ∧ (∀ d x y, ‖F x d - F y d‖ ≤ 0 * ‖x - y‖) ∧
      Continuous ω ∧ (∀ m, IsVInvariant F (fun s ↦ ω (φ s m)) V) ∧
      IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V ∧
      IsUniformVGSAmbient F φ ω V (fun _ ↦ 0) ∧
      (¬ ∃ f : ℝ → EuclideanSpace ℝ (Fin 1), IsUniformVGS F φ ω V f) ∧
      ¬ ∃ f : ℝ → EuclideanSpace ℝ (Fin 1), ∀ m : ℝ, lieDeriv φ f m = F (f m) (ω m) := by
  intro F V φ ω; simp_rw [isVInvariant_def, isUniformVAsymptoticallyStable_def,
    isUniformVGSAmbient_def]
  refine ⟨contDiff_const, fun _ _ _ ↦ by simp [F], continuous_zero, fun _ _ h ↦ h.elim,
    ⟨fun t ↦ Real.exp (-t), fun _ _ ↦ Real.exp_pos _, Real.tendsto_exp_atBot.comp
      tendsto_neg_atTop_atBot, fun _ _ _ h ↦ h.elim⟩,
    ⟨continuous_const, fun t ↦ Real.exp (-t), fun _ _ ↦ Real.exp_pos _,
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot, fun _ h ↦ h.elim⟩,
    fun ⟨f, hf⟩ ↦ by rw [isUniformVGS_def] at hf; exact hf.2.1 0, fun ⟨f, hf⟩ ↦ ?_⟩
  have h0 := hf 0; rw [lieDeriv_def, show (fun t : ℝ ↦ f (φ t 0)) = fun _ ↦ f 0 from rfl,
    deriv_const] at h0; simpa [F] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0

/-! ### 3. `GS_condition`: Failure When `v` Is Restricted to `V` (`L401-411`) -/
private abbrev coordProj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i

private def gsCondF (x : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10 - x.ofLp 0, Real.sin (Real.pi * x.ofLp 1) / Real.pi]

private lemma gsCondF_eq (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    gsCondF x z = (10 - x.ofLp 0) • WithLp.toLp 2 ![1, (0 : ℝ)] +
      (Real.sin (Real.pi * x.ofLp 1) / Real.pi) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp [gsCondF]

private lemma gsCond_c1 : ContDiff ℝ 1 (Function.uncurry gsCondF) := by
  rw [show Function.uncurry gsCondF = fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (10 - coordProj2 0 p.1) • WithLp.toLp 2 ![1, (0 : ℝ)] + (Real.sin (Real.pi *
      coordProj2 1 p.1) / Real.pi) • WithLp.toLp 2 ![(0 : ℝ), 1] from
    funext fun ⟨x, z⟩ ↦ gsCondF_eq x z]
  exact ((contDiff_const.sub ((coordProj2 0).contDiff.comp contDiff_fst)).smul
    contDiff_const).add (((Real.contDiff_sin.comp (contDiff_const.mul
      ((coordProj2 1).contDiff.comp contDiff_fst))).div_const Real.pi).smul contDiff_const)

private lemma gsCond_lip (d : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gsCondF x d - gsCondF y d‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (x - y))]
  refine Real.sqrt_le_sqrt ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, gsCondF,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hs := Real.lipschitzWith_sin.dist_le_mul (Real.pi * x.ofLp 1) (Real.pi * y.ofLp 1)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
    abs_of_pos Real.pi_pos] at hs
  have hd : (Real.sin (Real.pi * x.ofLp 1) / Real.pi -
      Real.sin (Real.pi * y.ofLp 1) / Real.pi) ^ 2 ≤ (x.ofLp 1 - y.ofLp 1) ^ 2 := sq_le_sq.mpr
    (by rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]; linarith)
  linarith [show (10 - x.ofLp 0 - (10 - y.ofLp 0)) ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 by ring]

private lemma gsCond_hit {z : ℝ → ℝ} (hz : Continuous z) {x₀ : EuclideanSpace ℝ (Fin 2)} {b : ℝ}
    (hb : Real.sin (Real.pi * b) = 0) {t₀ : ℝ} (ht₀ : (reservoirSol gsCondF z x₀ t₀).ofLp 1 = b)
    (t : ℝ) : (reservoirSol gsCondF z x₀ t).ofLp 1 = b := by
  let x := reservoirSol gsCondF z x₀
  let u : ℝ → ℝ := fun s ↦ 10 + ((x t₀).ofLp 0 - 10) * Real.exp (-s)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![u s, b]
  have hγ_d s : HasDerivAt γ (gsCondF (γ s) (z (s + t₀))) s := by
    have hu : HasDerivAt u (10 - u s) s := by
      simpa [u] using ((hasDerivAt_neg s).exp.const_mul ((x t₀).ofLp 0 - 10)).const_add 10
    rw [show gsCondF (γ s) (z (s + t₀)) = (10 - u s) • WithLp.toLp 2 ![1, (0 : ℝ)] by
      ext i; fin_cases i <;> simp [gsCondF, γ, hb]]
    exact ((hu.smul_const (WithLp.toLp 2 ![1, (0 : ℝ)])).add_const (WithLp.toLp 2 ![(0 : ℝ),
      b])).congr_of_eventuallyEq (.of_forall fun r ↦ by ext i; fin_cases i <;> simp [γ])
  have hz' : Continuous fun s ↦ z (s + t₀) := hz.comp (continuous_id.add continuous_const)
  have heq := (eq_reservoirSol_of_hasDerivAt gsCond_c1.continuous gsCond_lip hz'
    (γ := fun r ↦ x (r + t₀)) (x₀ := γ 0) (by ext i; fin_cases i <;> simp [γ, u, x, ht₀])
    (fun s ↦ ((hasDerivAt_reservoirSol gsCond_c1.continuous gsCond_lip hz x₀ (s + t₀)).scomp
      s (by simpa using (hasDerivAt_id s).add_const t₀)).congr_deriv (one_smul _ _))
    (t - t₀)).trans (eq_reservoirSol_of_hasDerivAt gsCond_c1.continuous gsCond_lip hz'
      (γ := γ) rfl hγ_d (t - t₀)).symm
  simpa [γ, sub_add_cancel] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq

/-- **Section 2 (`GS_condition`, `L401-411`) necessity of quantifying `v` over `ℝ^N \ {0}`**:
on `N = 2`, `V = [9, 11] × [-1, 1]`, `F x z = ![10 - x₀, sin (π x₁) / π]`, `w, v ∈ V` fails AS. -/
theorem erratum_gs_condition_v_in_V_counterexample :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun x _ ↦
      WithLp.toLp 2 ![10 - x.ofLp 0, Real.sin (Real.pi * x.ofLp 1) / Real.pi]
    let V : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x.ofLp 0 ∈ Set.Icc 9 11 ∧ x.ofLp 1 ∈ Set.Icc (-1) 1}
    let δ : ℝ := 1 / 2
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧ Bornology.IsBounded V ∧ (0 : ℝ) < δ ∧
      ContDiff ℝ 1 (Function.uncurry F) ∧ (∀ d x y, ‖F x d - F y d‖ ≤ 1 * ‖x - y‖) ∧
      (∀ z : ℝ → ℝ, Continuous z → IsVInvariant F z V) ∧ (∀ w ∈ V, ∀ v ∈ V, ∀ z : ℝ,
        v ≠ 0 ∧ inner ℝ v (fderiv ℝ (fun x ↦ F x z) w v) / ‖v‖ ^ 2 < -δ) ∧
      ¬ IsUniformVAsymptoticallyStable F (fun (_ : ℝ) (_ : ℝ) ↦ (0 : ℝ)) V := by
  intro F V δ; have hFeq : F = gsCondF := rfl
  refine ⟨⟨WithLp.toLp 2 ![10, 0], by simp [V]; norm_num⟩,
    (isClosed_Icc.preimage (coordProj2 0).continuous).inter (isClosed_Icc.preimage
      (coordProj2 1).continuous), ((convex_Icc (9 : ℝ) 11).linear_preimage
      (coordProj2 0).toLinearMap).inter ((convex_Icc (-1 : ℝ) 1).linear_preimage
      (coordProj2 1).toLinearMap), isBounded_iff_forall_norm_le.mpr ⟨12, fun x hx ↦ by
      have hsq : ‖x‖ ^ 2 ≤ 12 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
      simpa only [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
        using Real.sqrt_le_sqrt hsq⟩, by norm_num, hFeq ▸ gsCond_c1, hFeq ▸ gsCond_lip, ?_, ?_,
    fun hAS ↦ ?_⟩
  · rw [hFeq]; intro z hz; rw [isVInvariant_def]; intro x₀ hx₀ t ht
    let u : ℝ → ℝ := fun s ↦ 10 + (x₀.ofLp 0 - 10) * Real.exp (-s)
    let x := reservoirSol gsCondF z x₀
    have hx_d := hasDerivAt_reservoirSol gsCond_c1.continuous gsCond_lip hz x₀
    have hx0_d r : HasDerivAt (fun τ ↦ (x τ).ofLp 0) (10 - (x r).ofLp 0) r := by
      convert (coordProj2 0).hasFDerivAt.comp_hasDerivAt r (hx_d r) using 1
      · rfl
      · dsimp only [x]; simp [gsCondF]
    have hg_d r : HasDerivAt (fun r ↦ Real.exp r * ((x r).ofLp 0 - u r)) 0 r :=
      ((Real.hasDerivAt_exp r).mul ((hx0_d r).sub (by simpa [u] using
        ((hasDerivAt_neg r).exp.const_mul (x₀.ofLp 0 - 10)).const_add 10))).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    have hx0_eq : (x t).ofLp 0 = u t := sub_eq_zero.mp ((mul_eq_zero.mp (by
      simpa [x, u] using is_const_of_deriv_eq_zero (fun r ↦ (hg_d r).differentiableAt)
        (fun r ↦ (hg_d r).deriv) t 0)).resolve_left (Real.exp_pos t).ne')
    have hcont : ContinuousOn (fun s ↦ (x s).ofLp 1) (Set.Icc 0 t) :=
      ((coordProj2 1).continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
        (hx_d s).continuousAt)).continuousOn
    refine ⟨by rw [hx0_eq]; constructor <;> dsimp only [u] <;> nlinarith [hx₀.1.1, hx₀.1.2,
        Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)],
      by by_contra hlt; push Not at hlt
         obtain ⟨_, _, h⟩ := intermediate_value_Icc' ht hcont ⟨hlt.le, by simpa [x] using hx₀.2.1⟩
         linarith [gsCond_hit hz (by simp [Real.sin_pi]) h t],
      by by_contra hgt; push Not at hgt
         obtain ⟨_, _, h⟩ := intermediate_value_Icc ht hcont ⟨by simpa [x] using hx₀.2.2, hgt.le⟩
         linarith [gsCond_hit hz (by simp [Real.sin_pi]) h t]⟩
  · rw [hFeq]; intro w _ v hv z
    have hnsq : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    have hv_pos : 0 < ‖v‖ ^ 2 := by rw [hnsq]; nlinarith [hv.1.1]
    refine ⟨fun h ↦ by simp [h] at hv_pos, (div_lt_iff₀ hv_pos).mpr ?_⟩
    have hsc : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u) / Real.pi) (Real.cos
        (Real.pi * w.ofLp 1)) (w.ofLp 1) := (((Real.hasDerivAt_sin _).comp _ ((hasDerivAt_id
      _).const_mul Real.pi)).div_const Real.pi).congr_deriv (by simp [Real.pi_ne_zero])
    have hd := ((((hasFDerivAt_const 10 w).sub (coordProj2 0).hasFDerivAt).smul_const _).add
      ((hsc.comp_hasFDerivAt w (coordProj2 1).hasFDerivAt).smul_const _)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simpa using gsCondF_eq x z)
    have hinner : inner ℝ v (fderiv ℝ (fun x ↦ gsCondF x z) w v) =
        -(v.ofLp 0) ^ 2 + Real.cos (Real.pi * w.ofLp 1) * (v.ofLp 1) ^ 2 := by
      rw [hd.fderiv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [coordProj2]; ring
    rw [hinner, hnsq]; dsimp only [δ]; nlinarith [mul_le_of_le_one_left (sq_nonneg (v.ofLp 1))
      (Real.cos_le_one (Real.pi * w.ofLp 1)), hv.1.1, hv.2.1, hv.2.2]
  · rw [isUniformVAsymptoticallyStable_def] at hAS; obtain ⟨ψ, _, hψ0, hbound⟩ := hAS
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 1]
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, -1]
    have hconst p (hp : F p 0 = 0) t : reservoirSol F (fun _ ↦ 0) p t = p :=
      (eq_reservoirSol_of_hasDerivAt (hFeq ▸ gsCond_c1.continuous) (hFeq ▸ gsCond_lip)
        continuous_const rfl (fun s ↦ by rw [hp]; exact hasDerivAt_const s p) t).symm
    have hnorm : ‖x₀ - y₀‖ = 2 := by
      rw [show x₀ - y₀ = WithLp.toLp 2 ![(0 : ℝ), 2] by ext i; fin_cases i <;> norm_num [x₀, y₀],
        EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq zero_le_two]
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hψ0 ((eventually_ge_atTop 0).mono
      fun t ht ↦ by
        have hb := hbound 0 x₀ y₀ (by simp [V, x₀]; norm_num) (by simp [V, y₀]; norm_num) t ht
        rwa [hconst x₀ (by ext i; fin_cases i <;> simp [F, x₀]) t,
          hconst y₀ (by ext i; fin_cases i <;> simp [F, y₀, Real.sin_pi]) t, hnorm] at hb)
    norm_num at hle

/-! ### 4. `conditions_hold_as`: Failure When `q > N` (`L1109-1116`) -/
/-- **Appendix `conditions_hold_as` (`L1109-1116`) necessity of `q ≤ N`**: for `N = 1`, `q = 2`,
and injective `lam = ![0, 1] : Fin 2 → ℂ`, `(A + lam j • 1)⁻¹ *ᵥ C` are linearly dependent. -/
theorem erratum_conditions_hold_as_q_gt_N :
    let lam : Fin 2 → ℂ := ![0, 1]
    Function.Injective lam ∧ (∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (C : Fin 1 → ℝ),
        ¬ LinearIndependent ℂ (fun j : Fin 2 ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C k : ℂ)))) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : Ω → Matrix (Fin 1) (Fin 1) ℝ) (C : Ω → Fin 1 → ℝ), ¬ ∀ᵐ ω ∂P, LinearIndependent ℂ
          (fun j : Fin 2 ↦ ((A ω).map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C ω k : ℂ)))) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A : Ω → Matrix (Fin 1) (Fin 1) ℝ) (C : Ω → Fin 1 → ℝ), (∀ ω, (A ω).IsSymm) ∧
        (∀ᵐ ω ∂P, (A ω).PosDef) ∧ iIndepFun (Sum.elim (fun (_ : Unit) ω ↦ A ω 0 0)
          (fun (_ : Unit) ω ↦ C ω 0)) P ∧ (∀ x : ℝ, P {ω | A ω 0 0 = x} = 0) ∧
        (∀ x : ℝ, P {ω | C ω 0 = x} = 0) ∧ ¬ ∀ᵐ ω ∂P, LinearIndependent ℂ (fun j : Fin 2 ↦
          ((A ω).map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C ω k : ℂ))) := by
  intro lam
  have hnot (A : Matrix (Fin 1) (Fin 1) ℝ) (C : Fin 1 → ℝ) : ¬ LinearIndependent ℂ
      (fun j : Fin 2 ↦ (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C k : ℂ))) :=
    fun hli ↦ by have hcard := hli.fintype_card_le_finrank; simp at hcard
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam], hnot,
    fun P _ A C hae ↦ let ⟨ω, hω⟩ := hae.exists; hnot (A ω) (C ω) hω, ?_⟩
  let Ω := Fin 2 → ℝ
  let μ : Fin 2 → Measure ℝ := ![volume.restrict (Icc 1 2), volume.restrict (Icc 0 1)]
  have : ∀ i : Fin 2, IsProbabilityMeasure (μ i) :=
    fun i ↦ ⟨by fin_cases i <;> simp [μ]; norm_num⟩
  let P : Measure Ω := Measure.pi μ; let C : Ω → Fin 1 → ℝ := fun ω _ ↦ ω 1
  let A : Ω → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦ Matrix.of fun _ _ ↦ ω 0
  have hns (i : Fin 2) (x : ℝ) : P {ω : Ω | ω i = x} = 0 := by
    rw [show {ω : Ω | ω i = x} = (fun ω : Ω ↦ ω i) ⁻¹' {x} from rfl, ← Measure.map_apply
      (measurable_pi_apply i) (measurableSet_singleton x), (measurePreserving_eval μ i).map_eq]
    fin_cases i <;> exact Measure.restrict_le_self.absolutelyContinuous (measure_singleton x)
  have hind : iIndepFun (Sum.elim (fun (_ : Unit) ω ↦ A ω 0 0) (fun (_ : Unit) ω ↦ C ω 0)) P := by
    rw [show Sum.elim (fun (_ : Unit) ω ↦ A ω 0 0) (fun (_ : Unit) ω ↦ C ω 0) =
        fun i ω ↦ ω (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) i) by ext (i | i) ω <;> rfl]
    exact (iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable).precomp
      fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;> simp_all
  have hpd : ∀ᵐ ω ∂P, (A ω).PosDef := by
    filter_upwards [show ∀ᵐ ω ∂P, ω 0 ∈ Icc (1 : ℝ) 2 by
      rw [ae_iff, show {ω : Ω | ¬ω 0 ∈ Icc (1 : ℝ) 2} = (fun ω : Ω ↦ ω 0) ⁻¹' (Icc 1 2)ᶜ from rfl,
        (measurePreserving_eval μ 0).measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
      simp [μ, Measure.restrict_apply measurableSet_Icc.compl]] with ω hω
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext; rfl) fun v hv ↦ ?_
    rw [show star v ⬝ᵥ (A ω *ᵥ v) = ω 0 * (v 0) ^ 2 by simp [dotProduct, Matrix.mulVec, A]; ring]
    exact mul_pos (by linarith [hω.1]) (sq_pos_of_ne_zero fun h ↦
      hv (funext fun i ↦ by rw [Subsingleton.elim i 0, h]; rfl))
  exact ⟨Ω, inferInstance, P, inferInstance, A, C, fun _ ↦ rfl, hpd, hind, hns 0, hns 1,
    fun hae ↦ let ⟨ω, hω⟩ := hae.exists; hnot (A ω) (C ω) hω⟩

/-! ### 5. `embedding_thm`: Edge Case `q = 0, C = 0` (`L694-712`) -/
/-- **Section 4.2 (`embedding_thm`, `L694-712`) edge case `q = 0, C = 0`**: on `M = Bool`,
`A = 1`, `C = 0`, `φ = id`, every bounded `C¹` `ω` gives `linearGS A 0 φ ω = 0`. -/
theorem erratum_embedding_thm_q_zero_C_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : EuclideanSpace ℝ (Fin 1) := 0
    let φ : Flow ℝ Bool := Flow.id ℝ Bool
    ∃ (cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Bool) (rb : Bundle.RiemannianBundle
        (fun x : Bool ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x)) (hA : A.PosDef),
      let _ := cs; let _ := rb
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ⊤ Bool ∧ BoundarylessManifold
        𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) Bool ∧ Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 ∧
      0 ≤ (1 : ℕ) ∧ (∀ t : ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 1 (φ t)) ∧ (∀ t ≥ 0, ∀ m : Bool,
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (φ (-t)) m‖ ≤
          1 * Real.exp (t * ((1 / 2 : ℝ) * hA.isHermitian.minEigenvalue))) ∧
      {m : Bool | ∀ t : ℝ, φ t m = m} = Set.univ ∧ {m : Bool | ∀ t : ℝ, φ t m = m}.Finite ∧
      Nat.card Bool = 2 ∧ (∀ (_m : Bool) (lam : Fin 0 → ℂ), Function.Injective lam ∧
        LinearIndependent ℂ (fun j : Fin 0 ↦
          (A.map Complex.ofReal + lam j • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ)))) ∧
      ∀ ω : Bool → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ) 1 ω ∧
        (∃ B₀ : ℝ, ∀ m : Bool, |ω m| ≤ B₀) ∧ (∃ B₁ : ℝ, ∀ m : Bool,
          ‖mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ω m‖ ≤ B₁) ∧
        linearGS A C φ ω = 0 ∧ ¬ Set.InjOn (linearGS A C φ ω) Set.univ := by
  intro A C φ
  let cs := ChartedSpace.ofDiscreteTopology (M := Bool) (H := EuclideanSpace ℝ (Fin 0))
  let _ := cs
  have hSub (b : Bool) : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) b) :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) b).injective.subsingleton
  let rb : Bundle.RiemannianBundle
      (fun x : Bool ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x) := ⟨⟨fun _ ↦ 0,
    fun _ _ _ ↦ rfl, fun b v hv ↦ False.elim (hv ((hSub b).elim v 0)), fun _ ↦ continuousAt_const,
    fun b ↦ (Bornology.isVonNBounded_singleton 0).subset fun v _ ↦ (hSub b).elim v 0⟩⟩
  let _ := rb; have hA : A.PosDef := Matrix.PosDef.one
  refine ⟨cs, rb, hA, IsManifold.of_discreteTopology ⊤, inferInstance, by simp, Nat.zero_le 1,
    fun _ ↦ contMDiff_id, fun t _ m ↦ by
      rw [show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (φ (-t)) m
        = 0 from by ext v; exact (hSub _).elim _ _]; simp only [norm_zero]; positivity,
    by ext m; simp [φ], Set.toFinite _, by simp,
    fun _ _ ↦ ⟨fun j ↦ j.elim0, linearIndependent_empty_type⟩, fun ω ↦ ?_⟩
  have hgs0 : linearGS A C φ ω = 0 := by ext m i; simp [linearGS_def, C]
  refine ⟨contMDiff_of_discreteTopology, ⟨max |ω true| |ω false|, fun m ↦ by cases m <;> simp⟩,
    ⟨0, fun m ↦ by rw [show mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ω m = 0 from by
      ext v; rw [(hSub m).elim v 0, map_zero, map_zero]]; simp only [norm_zero, le_rfl]⟩, hgs0,
    fun hinj ↦ Bool.noConfusion (hinj (Set.mem_univ true) (Set.mem_univ false) (by simp [hgs0]))⟩

/-! ### 6. Section 5 CLT: Unrescaled `D` Degeneracy and `σ = 0` (`L824-859`) -/
/-- **Section 5 (`L824-859`) unrescaled CLT degeneracy and `σ = 0` singularity**:
without `√D`, `P[0 - D⁻¹ ∑ Y_i ∈ (-1, 1)] → 1`; at `σ = 0`, `gaussianReal 0 0` is not AC. -/
theorem erratum_clt_unrescaled_degenerate :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → ℝ), iIndepFun Y P ∧ (∀ i, IdentDistrib (Y i) (Y 0) P P) ∧ MemLp (Y 0) 2 P ∧
        P[Y 0] = 0 ∧ Var[Y 0; P] = 1 ∧ Tendsto (fun D : ℕ ↦ P.real
          {ω | 0 - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω ∈ Set.Ioo (-1) 1}) atTop (𝓝 1) ∧
        (gaussianReal 0 1).real (Set.Ioo (-1) 1) < 1) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → ℝ), iIndepFun Y P ∧ (∀ i, IdentDistrib (Y i) (Y 0) P P) ∧ MemLp (Y 0) 2 P ∧
        P[Y 0] = 0 ∧ Var[Y 0; P] = 0 ∧ √(2 * Real.pi) * √Var[Y 0; P] = 0 ∧
        ¬ (gaussianReal 0 Var[Y 0; P].toNNReal ≪ (volume : Measure ℝ)) ∧ ∀ D : ℕ,
          P.real {ω | 0 - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω ∈ Set.Ioo (-1) 1} = 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, hP, Y, hindep, hident, hmem, hmean, hvar⟩ :=
      centralLimitTheorem_nonempty_witness
    have hdiff := centralLimitTheorem_unnormalized_diff_tendsto hmem hindep hident (-1) 1
    simp only [hmean, hvar, Real.toNNReal_one] at hdiff
    have hgauss_one : Tendsto
        (fun D : ℕ ↦ (gaussianReal 0 (1 / (D : ℝ≥0))).real (Set.Ioo (-1) 1)) atTop (𝓝 1) := by
      have hbound (D : ℕ) (_ : 1 ≤ D) :
          (gaussianReal 0 (1 / (D : ℝ≥0))).real (Set.Ioo (-1) 1)ᶜ ≤ (D : ℝ)⁻¹ := by
        have hcheb := meas_ge_le_variance_div_sq
          (memLp_id_gaussianReal (μ := 0) (v := 1 / (D : ℝ≥0)) 2) one_pos
        simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero,
          one_pow, div_one, one_div] at hcheb
        have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (by
          rw [ENNReal.toReal_ofReal (by positivity), NNReal.coe_inv, NNReal.coe_natCast])
        rw [one_div]; refine (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans hto
        simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hz
        rcases hz with h | h <;> exact show 1 ≤ |z| by linarith [neg_le_abs z, le_abs_self z]
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          (.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨1, hbound⟩))
      rw [sub_zero] at h1; refine h1.congr fun D ↦ ?_
      have hc := measureReal_compl (μ := gaussianReal 0 (1 / (D : ℝ≥0)))
        (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo; rw [probReal_univ] at hc; linarith
    have htend := (tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using hdiff)).add hgauss_one; rw [zero_add] at htend
    have hlt_one : (gaussianReal 0 1).real (Set.Ioo (-1) 1) < 1 := by
      rw [gaussianReal_real_Ioo_eq_intervalIntegral zero_lt_one (by norm_num : (-1 : ℝ) ≤ 1)]
      simp only [NNReal.coe_one, Real.sqrt_one, mul_one]
      have hint_le : ∫ z in (-1 : ℝ)..1, Real.exp (-z ^ 2 / 2) ≤ 2 :=
        (intervalIntegral.integral_mono_on (by norm_num) ((Real.continuous_exp.comp
          (by fun_prop)).intervalIntegrable _ _) continuousOn_const.intervalIntegrable fun z _ ↦
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])).trans_eq (by norm_num)
      exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_lt
        ((inv_mul_lt_one₀ (by positivity)).mpr (by
          simpa only [Real.sqrt_sq zero_le_two] using Real.sqrt_lt_sqrt (by positivity)
            (by linarith [Real.pi_gt_three] : (2 : ℝ) ^ 2 < 2 * π)))
    exact ⟨Ω, mΩ, P, hP, Y, hindep, hident, hmem, hmean, hvar, by simpa using htend, hlt_one⟩
  · refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ _ ↦ (0 : ℝ), ?_,
      fun _ ↦ IdentDistrib.refl measurable_zero.aemeasurable, MemLp.zero,
      integral_zero _ _, by simp, by simp, fun hac ↦ ?_, fun D ↦ ?_⟩
    · rw [iIndepFun_iff]; intro s f' _; by_cases h0 : ∀ i ∈ s, () ∈ f' i
      · rw [show (⋂ i ∈ s, f' i) = Set.univ by ext ⟨⟩; simpa using h0, measure_univ,
          Finset.prod_eq_one fun i hi ↦ by
            rw [show f' i = Set.univ by ext ⟨⟩; simpa using h0 i hi, measure_univ]]
      · push Not at h0; obtain ⟨i₀, hi₀, hn⟩ := h0
        rw [show (⋂ i ∈ s, f' i) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ h ↦
            hn (mem_iInter₂.mp h i₀ hi₀), measure_empty, Finset.prod_eq_zero hi₀ (by
            rw [show f' i₀ = ∅ by ext ⟨⟩; simp [hn], measure_empty])]
    · simp only [variance_dirac, Real.toNNReal_zero, gaussianReal_zero_var] at hac
      simpa using hac (measure_singleton (0 : ℝ))
    · simp [show (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 by norm_num]

/-! ### 7. Section 7: Oscillating Non-Convergence and OU Stationary Variance (`L998-1069`) -/
private lemma osc_toNNReal_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 * Real.pi * n + c).toNNReal) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 2 * Real.pi)).atTop_add (tendsto_const_nhds (x := c))) (b : ℝ)
    ⟨N, fun n hn ↦ by simpa using Real.toNNReal_mono (hN n hn)⟩

private lemma trig_exp_bound {s : ℝ} (hs : 0 ≤ s) :
    |(Real.cos s + Real.sin s - Real.exp (-s)) / 2| ≤ 3 / 2 ∧
      |(Real.sin s - Real.cos s + Real.exp (-s)) / 2| ≤ 2 := by
  rw [abs_div, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  constructor <;> linarith [Real.abs_cos_le_one s, Real.abs_sin_le_one s,
    (abs_of_pos (Real.exp_pos (-s))).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)),
    abs_sub (Real.cos s + Real.sin s) (Real.exp (-s)), abs_add_le (Real.cos s) (Real.sin s),
    abs_add_le (Real.sin s - Real.cos s) (Real.exp (-s)), abs_sub (Real.sin s) (Real.cos s)]

/-- **Section 7 (`L998-1005`) non-convergence for non-stationary `ω`**: on `N = 1`, `A = 1`,
`C = ![1]`, `φ t m = t + m`, `ω m = sin m`, `σ ≡ 0`, `x(t)` has no pointwise or weak limit. -/
theorem erratum_noisy_oscillating_nonconvergence :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let φ : Flow ℝ ℝ := ⟨fun t m ↦ t + m, continuous_fst.add continuous_snd,
      fun _ _ _ ↦ by ring, fun _ ↦ zero_add _⟩; let ω : ℝ → ℝ := Real.sin
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      WithLp.toLp 2 ![(Real.sin t - Real.cos t + Real.exp (-t)) / 2]
    let Ω := MultiWienerSpace Unit; let P := multiWienerMeasure Unit
    let ℱ := multiWienerFiltration Unit; let W := multiWienerCoord (κ := Unit)
    let hW := fun k : Unit ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Unit) k
    (∀ t : ℝ, reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s 0)) 0 t = x t) ∧
      IsLinearItoSDESolution ℱ W P hW (fun _ ↦ -A) (fun s _ ↦ (ω (φ s 0)) • C) 0 0 0
        (fun t _ ↦ x t) ∧ (¬ ∃ l : EuclideanSpace ℝ (Fin 1), Tendsto x atTop (𝓝 l)) ∧
      ¬ ∃ (ν : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure ν),
        TendstoInDistribution (fun (t : ℝ≥0) (_ : Ω) ↦ x t) atTop id (fun _ ↦ P) ν := by
  intro A C φ ω x Ω P ℱ W hW
  let u : ℝ → ℝ := fun t ↦ (Real.sin t - Real.cos t + Real.exp (-t)) / 2
  let u' : ℝ → ℝ := fun t ↦ (Real.cos t + Real.sin t - Real.exp (-t)) / 2
  have hu_d t : HasDerivAt u (u' t) t := ((((Real.hasDerivAt_sin t).sub
    (Real.hasDerivAt_cos t)).add (hasDerivAt_neg t).exp).div_const 2).congr_deriv (by ring)
  have hx_d t : HasDerivAt x (linearReservoirMap A C (x t) (ω (φ t 0))) t := by
    simpa only [← show x = fun s ↦ u s • C by ext s i; fin_cases i; simp [x, u, C],
      ← show linearReservoirMap A C (x t) (ω (φ t 0)) = u' t • C by
        ext i; fin_cases i; simp [linearReservoirMap_apply, A, C, x, φ, ω, u']; ring]
      using (hu_d t).smul_const C
  have hsol t : reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s 0)) 0 t = x t :=
    (eq_reservoirSol_flow_of_hasDerivAt (continuous_linearReservoirMap A C)
      (norm_linearReservoirMap_sub_le A C) φ Real.continuous_sin 0
      (by ext i; fin_cases i; simp [x]) hx_d t).symm
  have hsde : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ -A) (fun s _ ↦ (ω (φ s 0)) • C)
      0 0 0 (fun t _ ↦ x t) := by
    rw [isLinearItoSDESolution_iff]; intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [isMultiItoProcess_iff]; have hu' : Continuous u' := by dsimp only [u']; fun_prop
    have hX_cont : Continuous (fun t : ℝ≥0 ↦ (x (t : ℝ)).ofLp 0) := by dsimp only [x]; fun_prop
    have ha_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ ((-A) *ᵥ (x (s : ℝ)).ofLp) 0 +
        ((ω (φ (s : ℝ) 0)) • C).ofLp 0) = fun (s : ℝ≥0) _ ↦ u' (s : ℝ) := by
      ext s _; simp only [A, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, x, φ, ω, C, u',
        add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one]; ring
    refine ⟨stronglyMeasurable_zero, MemLp.zero,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ hX_cont), Eventually.of_forall fun _ ↦ hX_cont, fun _ ↦ memLp_const _, ?_,
      fun _ ↦ by simpa using (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)
        (ξ := fun _ ↦ (0 : ℝ))).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩, fun t ↦ ?_⟩
    · rw [ha_eq]; exact ⟨StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hu'.comp NNReal.continuous_coe),
        fun T ↦ MemLp.of_bound
          (hu'.comp (NNReal.continuous_coe.comp continuous_fst)).measurable.aestronglyMeasurable
          (3 / 2) (.of_forall fun p ↦ (trig_exp_bound p.1.coe_nonneg).1)⟩
    · filter_upwards [((hW ()).itoIntegral_zero_indist
        (Eventually.of_forall (continuous_multiWienerCoord ()))).ae_eq_eval t] with w hw
      change (hW ()).itoIntegral (fun _ _ ↦ (0 : ℝ)) t w = 0 at hw
      simp only [Pi.zero_apply, Matrix.zero_mulVec, WithLp.ofLp_zero, add_zero, zero_add, hw]
      have hmap : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc (0 : ℝ) t) := by
        rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
          Measure.restrict_restrict measurableSet_Ici,
          inter_eq_right.mpr fun _ (hs : _ ∈ Set.Ioc (0 : ℝ) t) ↦ mem_Ici.mpr hs.1.le]
      rw [show (x (t : ℝ)).ofLp 0 = u (t : ℝ) from rfl,
        show (fun s : ℝ≥0 ↦ (-A *ᵥ (x (s : ℝ)).ofLp) 0 + (ω (φ (s : ℝ) 0) • C).ofLp 0) =
          fun s : ℝ≥0 ↦ u' (s : ℝ) from funext fun s ↦ congrFun (congrFun ha_eq s) w,
        nnvolume_def, ← timeMeasure_def, ← integral_map
          NNReal.continuous_coe.measurable.aemeasurable hu'.aestronglyMeasurable,
        hmap, ← intervalIntegral.integral_of_le t.coe_nonneg]
      simpa [show u 0 = 0 by simp [u]] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hu_d s) (hu'.intervalIntegrable 0 t)).symm
  have h2pi : Tendsto (fun n : ℕ ↦ 2 * Real.pi * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have h2n (n : ℕ) : Real.sin (2 * Real.pi * n) = 0 ∧ Real.cos (2 * Real.pi * n) = 1 :=
    ⟨by rw [show (2 : ℝ) * Real.pi * n = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * n), by simp [mul_comm (2 * Real.pi)]⟩
  have hbot {l : ℝ} (hc : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun n : ℕ ↦ (x (2 * Real.pi * n + c)).ofLp 0) atTop (𝓝 l)) : False := by
    have ht c s (hcs : ∀ n : ℕ, Real.sin (2 * Real.pi * n + c) - Real.cos (2 * Real.pi * n + c)
        = s) : Tendsto (fun n : ℕ ↦ (x (2 * Real.pi * n + c)).ofLp 0) atTop (𝓝 (s / 2)) := by
      simpa [x, hcs _] using ((tendsto_const_nhds (x := s)).add (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (h2pi.atTop_add tendsto_const_nhds)))).div_const 2
    linarith [tendsto_nhds_unique (hc 0 le_rfl) (ht 0 (-1) fun n ↦ by simp [h2n n]),
      tendsto_nhds_unique (hc Real.pi Real.pi_pos.le)
        (ht Real.pi 1 fun n ↦ by simp [Real.sin_add_pi, Real.cos_add_pi, h2n n])]
  refine ⟨hsol, hsde, fun ⟨l, hl⟩ ↦ hbot fun c _ ↦ (((EuclideanSpace.proj (ι := Fin 1)
    0).continuous.tendsto l).comp hl).comp (h2pi.atTop_add tendsto_const_nhds),
    fun ⟨ν, _, hdist⟩ ↦ ?_⟩
  let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ :=
    ⟨⟨fun v ↦ max (-2) (min 2 (v.ofLp 0)), by fun_prop⟩, 4, fun a b ↦ by
      have hc (v : EuclideanSpace ℝ (Fin 1)) : max (-2 : ℝ) (min 2 (v.ofLp 0)) ∈ Icc (-2) 2 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith [(hc a).1, (hc b).2],
        by linarith [(hc a).2, (hc b).1]⟩⟩
  have hg_tend : Tendsto (fun t : ℝ≥0 ↦ (x (t : ℝ)).ofLp 0) atTop
      (𝓝 (∫ v, g v ∂(Measure.map id ν))) :=
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdist.tendsto) g).congr fun t ↦ by
      rw [ProbabilityMeasure.coe_mk, Measure.map_const, measure_univ, one_smul, integral_dirac]
      have hle := abs_le.mp (trig_exp_bound t.coe_nonneg).2
      simp [g, x, min_eq_right hle.2, max_eq_right hle.1]
  exact hbot fun c hc ↦ (hg_tend.comp (osc_toNNReal_tendsto c)).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [Real.coe_toNNReal _ (by positivity)]

/-- **Section 7 (`L1065-1069`) stationary OU covariance factor `1/2`**: for `N = 1`, `A = 1`,
`C = ![1]`, `σ = 1`, stationary OU variance is `1 / 2 ≠ 1 = σ² A⁻¹` (`A S + S Aᵀ = σ² C Cᵀ`). -/
theorem erratum_ou_stationary_variance_ne_inv :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σ : ℝ := 1; let S : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    A.PosDef ∧ (∫ τ in Set.Ici (0 : ℝ), ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp 0
        ^ 2) = 1 / 2 ∧ (∫ τ in Set.Ici (0 : ℝ), ((NormedSpace.exp ((-τ) • A)).toEuclideanLin
        C).ofLp 0 ^ 2) ≠ σ ^ 2 * (A⁻¹ 0 0) ∧ (∫ τ in Set.Ici (0 : ℝ),
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp 0 ^ 2) ≠ σ * (A⁻¹ 0 0) ∧
      A * S + S * Aᵀ = σ ^ 2 • Matrix.vecMulVec C.ofLp C.ofLp ∧ Var[id;
        ornsteinUhlenbeckStationaryMeasure 1 0 1] = 1 / 2 ∧ Tendsto (fun t : ℝ≥0 ↦
        Var[ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess t; stdWienerInfinitePi])
        atTop (𝓝 (1 / 2 : ℝ)) := by
  intro A C σ S
  have hexp_1 (τ : ℝ) : NormedSpace.exp ((-τ) • A) = Matrix.diagonal (fun _ ↦ Real.exp (-τ)) := by
    rw [show (-τ) • A = Matrix.diagonal (fun _ : Fin 1 ↦ -τ) by
      ext i j; fin_cases i; fin_cases j; simp [A], Matrix.exp_diagonal]
    congr 1; rw [NormedSpace.exp_eq_tsum_rat]
    exact (Pi.hasSum.mpr fun _ ↦ by simpa only [Pi.smul_apply, Pi.pow_apply,
      Real.exp_eq_exp_ℝ] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-τ)).tsum_eq
  have hint_eq : ∫ τ in Set.Ici (0 : ℝ),
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp 0 ^ 2 = 1 / 2 := by
    rw [show (fun τ : ℝ ↦ ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp 0 ^ 2) =
        fun τ : ℝ ↦ Real.exp (-2 * τ) by
      ext τ; rw [hexp_1 τ, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal]
      simp only [C, Matrix.cons_val_fin_one, mul_one, ← Real.exp_nat_mul]
      ring_nf, integral_exp_neg_mul_Ici zero_lt_two]; norm_num
  refine ⟨Matrix.PosDef.one, hint_eq, by rw [hint_eq]; simp [A, σ], by rw [hint_eq]; simp [A, σ],
    by ext i j; fin_cases i; fin_cases j; simp [A, S, σ, C, ← two_mul],
    by rw [ornsteinUhlenbeckStationaryMeasure_def, variance_id_gaussianReal]; norm_num, ?_⟩
  rw [show (fun t : ℝ≥0 ↦ Var[ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess t;
      stdWienerInfinitePi]) = fun t : ℝ≥0 ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * (t : ℝ))) by
    ext t; rw [isBrownianReal_gluedWienerProcess.variance_ornsteinUhlenbeckPathwise
      one_pos 0 1 0 t, coe_ornsteinUhlenbeckVar one_pos t.coe_nonneg 1]; norm_num]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))))).const_mul (1 / 2 : ℝ)

end
end
end Papers.arxiv_2211_09515
