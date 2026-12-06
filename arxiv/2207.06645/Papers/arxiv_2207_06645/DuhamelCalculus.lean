module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v2, https://arxiv.org/abs/2207.06645v2, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.EvolutionSpace
public import Papers.arxiv_2207_06645.HomogeneousWave
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Smoothing Duhamel Calculus and Fréchet Derivative of the Power Nonlinearity

This module establishes the analytical calculus ingredients needed for Section 5 (`\label{sec6}`)
and Theorem 1.4 (`\label{thm22}`) of `arXiv:2207.06645` on a compact Lie group $G$:

1. **Bounded smoothing operator $E_1(\tau) : L^2(G) \to_L[\mathbb{C}] H_{\mathcal{L}}^1(G)$**:
   `wavePropOneSobolev` packages $E_1(\tau)$ ($\tau \ge 0$) as a bounded $\mathbb{C}$-linear
   operator with uniform operator norm bound $\|E_1(\tau)\| \le C_E$ and joint continuity
   $(\tau, g) \mapsto E_1(\max(\tau, 0)) g$ (`continuous_wavePropOneSobolev_pair`).
2. **Real Fréchet derivative of $u \mapsto |u|^p$ in $L^2(G)$**:
   `powerNonlinearityDeriv` defines $DF(f)(w)(x) = p |f(x)|^{p - 2} \mathrm{Re}(f(x)
   \overline{w(x)}) \in L^2(G)$ for $f, w \in H_{\mathcal{L}}^1(G)$ ($1 < p \le \frac{n}{n - 2}$,
   $n \ge 3$), proves $\|DF(f)(w)\|_{L^2} \le C_{\mathrm{DF}} \|f\|_{H_{\mathcal{L}}^1}^{p - 1}
   \|w\|_{H_{\mathcal{L}}^1}$, and proves the chain rule $\frac{d}{dt}(|u(t)|^p) = DF(u(t))(u'(t))$
   with continuous derivative for every $u \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$.
3. **Duhamel integral calculus in $H_{\mathcal{L}}^1(G)$**:
   for $F \in C^1([0, T], L^2(G))$, $I[F](t) = \int_0^t E_1(t - s) F(s)\,ds$ belongs to
   $C^1([0, T], H_{\mathcal{L}}^1(G))$ and satisfies the integration-by-parts derivative formula
   $$\partial_t \int_0^t E_1(t - s) F(s)\,ds = E_1(t) F(0) + \int_0^t E_1(t - s) F'(s)\,ds,$$
   avoiding the unbounded operator $\partial_t (-\mathcal{L})^{1/2} E_1(0)$ (`\eqref{f}`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold

namespace Papers.arxiv_2207_06645

/-! ### 1. Bounded Smoothing Operator $E_1(\tau) : L^2(G) \to_L[\mathbb{C}] H_{\mathcal{L}}^1(G)$ -/

section SmoothingPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- The wave propagator $E_1(\tau)$ ($\tau \ge 0$) as a bounded $\mathbb{C}$-linear operator from
$L^2(G)$ into $H_{\mathcal{L}}^1(G)$. -/
noncomputable def wavePropOneSobolev (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (τ : ℝ) (hτ : 0 ≤ τ) :
    Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] SpectralSobolevH hbi models 1 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨wavePropOne hbi h τ hτ g,
        ((exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.2 τ hτ g).1⟩
      map_add' := fun f g ↦ by
        apply SpectralSobolevH.ext
        exact map_add (wavePropOne hbi h τ hτ) f g
      map_smul' := fun c g ↦ by
        apply SpectralSobolevH.ext
        exact map_smul (wavePropOne hbi h τ hτ) c g }
    (exists_wavePropOne_memSpectralSobolev hbi h).choose
    (fun g ↦ ((exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.2 τ hτ g).2)

@[simp]
lemma wavePropOneSobolev_val (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (τ : ℝ) (hτ : 0 ≤ τ)
    (g : Lp ℂ 2 (TauCeti.haarProb G)) :
    (wavePropOneSobolev hbi h τ hτ g).val = wavePropOne hbi h τ hτ g := rfl

lemma norm_wavePropOneSobolev_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖wavePropOneSobolev hbi h τ hτ‖ ≤
      (exists_wavePropOne_memSpectralSobolev hbi h).choose :=
  LinearMap.mkContinuous_norm_le _
    (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1.le _

/-- Continuity of $\tau \mapsto E_1(\max(\tau, 0)) g$ in $H_{\mathcal{L}}^1(G)$ for fixed
$g \in L^2(G)$. -/
lemma continuous_wavePropOneSobolev_apply (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (g : Lp ℂ 2 (TauCeti.haarProb G)) :
    Continuous fun τ : ℝ ↦ wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) g := by
  classical
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  have hCE_pos : 0 < CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1
  let weight : ι → ℝ := fun i ↦
    64 * (1 + CE ^ 2) * ((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2
  have hweight_sum : Summable weight := by
    have h_eq : weight = fun i : ι ↦
        (64 * (1 + CE ^ 2)) *
          (((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by
      ext i; dsimp only [weight]; ring
    rw [h_eq]
    exact (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h g).mul_left _
  have h_tendsto_zero : Tendsto (fun τ : ℝ ↦
      ∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
        |kernelOne (max τ 0) (laplaceEigenvalue (I := I) (models i)) -
          kernelOne (max τ₀ 0) (laplaceEigenvalue (I := I) (models i))| ^ 2 *
        ((models i).fourierOp g).hilbertSchmidtNorm ^ 2)
      (𝓝 τ₀) (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∑' _ : ι, (0 : ℝ) := tsum_zero.symm
    conv_rhs => rw [h0_eq]
    refine tendsto_tsum_of_dominated_convergence hweight_sum (fun i ↦ ?_) ?_
    · have hpt : Tendsto (fun τ : ℝ ↦
          |kernelOne (max τ 0) (laplaceEigenvalue (I := I) (models i)) -
            kernelOne (max τ₀ 0) (laplaceEigenvalue (I := I) (models i))|)
          (𝓝 τ₀) (𝓝 0) := by
        have hc : Continuous fun τ : ℝ ↦
            kernelOne (max τ 0) (laplaceEigenvalue (I := I) (models i)) :=
          (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_kernelOne s _).continuousAt).comp
            (continuous_id.max continuous_const)
        have hsub : Continuous fun τ : ℝ ↦
            |kernelOne (max τ 0) (laplaceEigenvalue (I := I) (models i)) -
              kernelOne (max τ₀ 0) (laplaceEigenvalue (I := I) (models i))| :=
          (hc.sub continuous_const).abs
        simpa [sub_self] using hsub.tendsto τ₀
      have hsq : Tendsto (fun τ : ℝ ↦
          |kernelOne (max τ 0) (laplaceEigenvalue (I := I) (models i)) -
            kernelOne (max τ₀ 0) (laplaceEigenvalue (I := I) (models i))| ^ 2)
          (𝓝 τ₀) (𝓝 0) := by
        simpa using hpt.pow 2
      simpa using (tendsto_const_nhds.mul hsq).mul tendsto_const_nhds
    · refine Filter.Eventually.of_forall fun τ i ↦ ?_
      rw [Real.norm_of_nonneg (by
        have := laplaceEigenvalue_nonneg hbi (models i)
        positivity)]
      set lam := laplaceEigenvalue (I := I) (models i)
      have hk_le4 : ∀ s : ℝ, 0 ≤ s → |kernelOne s lam| ≤ 4 := fun s hs ↦ by
        have hlam : 0 ≤ lam := laplaceEigenvalue_nonneg hbi (models i)
        by_cases hle : lam ≤ 1 / 2
        · have h2 := abs_kernelOne_regionTwo_le hs (le_rfl : lam ≤ lam) hle
            (by norm_num : (1 / 2 : ℝ) < 1)
          have hexp : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          calc |kernelOne s lam|
              ≤ 2 / (1 - 1 / 2) * Real.exp (-lam * s) := h2
            _ ≤ 2 / (1 - 1 / 2) * 1 := by gcongr
            _ = 4 := by norm_num
        · push Not at hle
          have hk := kernelOne_nonneg_and_le (lamSq := lam) hs
          have hmin : 1 / 2 ≤ min 1 lam := le_min (by norm_num) hle.le
          have hexp1 : Real.exp (-min 1 lam * s) ≤ Real.exp (-(s / 2)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hexp2 : (s / 2) * Real.exp (-(s / 2)) ≤ 1 := by
            have hadd : s / 2 + 1 ≤ Real.exp (s / 2) := by
              linarith [Real.add_one_le_exp (s / 2)]
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            linarith
          rw [abs_of_nonneg hk.1]
          calc kernelOne s lam
              ≤ s * Real.exp (-min 1 lam * s) := hk.2
            _ ≤ s * Real.exp (-(s / 2)) := mul_le_mul_of_nonneg_left hexp1 hs
            _ = 2 * ((s / 2) * Real.exp (-(s / 2))) := by ring
            _ ≤ 2 * 1 := by gcongr
            _ ≤ 4 := by norm_num
      have hdiff_sq : |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2 ≤ 64 := by
        have htri : |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ≤ 8 := by
          calc |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam|
              ≤ |kernelOne (max τ 0) lam| + |kernelOne (max τ₀ 0) lam| := abs_sub _ _
            _ ≤ 4 + 4 := add_le_add (hk_le4 _ (le_max_right τ 0)) (hk_le4 _ (le_max_right τ₀ 0))
            _ = 8 := by norm_num
        nlinarith [abs_nonneg (kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam)]
      have hlam_k_le : ∀ s : ℝ, (hs : 0 ≤ s) →
          lam * |kernelOne s lam| ^ 2 ≤ CE ^ 2 := by
        intro s hs
        let T₀ : EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
            EuclideanSpace ℂ (Fin (models i).dim) :=
          ContinuousLinearMap.id ℂ _
        let F₀ : (j : ι) → EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ]
            EuclideanSpace ℂ (Fin (models j).dim) :=
          fun j ↦ if hj : j = i then by subst hj; exact T₀ else 0
        let g₀ := (SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h {i} F₀).val
        have hT₀_pos : 0 < T₀.hilbertSchmidtNorm := by
          have h1 : (1 : ℝ) ≤ T₀.hilbertSchmidtNorm := by
            have hle : ‖T₀ ((models i).basis ⟨0, (models i).dim_pos⟩)‖ ≤
                T₀.hilbertSchmidtNorm := by
              calc ‖T₀ ((models i).basis ⟨0, (models i).dim_pos⟩)‖
                  ≤ ‖T₀‖ * ‖(models i).basis ⟨0, (models i).dim_pos⟩‖ := T₀.le_opNorm _
                _ = ‖T₀‖ := by simp [OrthonormalBasis.norm_eq_one]
                _ ≤ T₀.hilbertSchmidtNorm :=
                    ContinuousLinearMap.norm_le_hilbertSchmidtNorm T₀
                      (models i).basis.toHilbertBasis
                      (by
                        rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
                        exact ENNReal.ofReal_ne_top)
            simpa [T₀, OrthonormalBasis.norm_eq_one] using hle
          linarith
        have hbound := ((exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.2 s hs g₀).2
        have hg₀_four : ∀ j : ι, (models j).fourierOp g₀ =
            if j ∈ ({i} : Finset ι) then F₀ j else 0 := fun j ↦ by
          dsimp only [g₀]
          rw [SpectralSobolevH.val_ofFourierSynthesis]
          exact ((models j).fourierOp_congr_ae
            (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _)).trans
            (TauCeti.fourierOp_fourierSynthesis h {i} F₀ j)
        have hg₀_norm : ‖g₀‖ ^ 2 =
            ((models i).dim : ℝ) * T₀.hilbertSchmidtNorm ^ 2 := by
          rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h g₀, tsum_eq_single i]
          · simp [hg₀_four, F₀, T₀]
          · intro j hj
            simp [hg₀_four, hj]
        have hhom_le : spectralHomogeneousNorm hbi models 1 (wavePropOne hbi h s hs g₀) ≤
            CE * ‖g₀‖ := by
          rw [spectralSobolevNorm_def] at hbound
          linarith [norm_nonneg (wavePropOne hbi h s hs g₀)]
        have hsq := pow_le_pow_left₀ (spectralHomogeneousNorm_nonneg hbi models 1 _) hhom_le 2
        rw [spectralHomogeneousNorm_sq, tsum_eq_single i] at hsq
        · rw [Real.rpow_one, fourierOp_wavePropOne, ContinuousLinearMap.hilbertSchmidtNorm_smul,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, hg₀_norm] at hsq
          have hfour_g₀ : ((models i).fourierOp g₀).hilbertSchmidtNorm =
              T₀.hilbertSchmidtNorm := by
            simp [hg₀_four, F₀, T₀]
          rw [hfour_g₀] at hsq
          have hcoeff_pos : 0 < ((models i).dim : ℝ) * T₀.hilbertSchmidtNorm ^ 2 :=
            mul_pos (Nat.cast_pos.mpr (models i).dim_pos) (sq_pos_of_pos hT₀_pos)
          nlinarith
        · intro j hj
          rw [fourierOp_wavePropOne]
          have hfour_j : (models j).fourierOp g₀ = 0 := by
            simp [hg₀_four, hj]
          rw [hfour_j, smul_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
          ring
      have hlam_diff_sq : lam * |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2 ≤
          64 * CE ^ 2 := by
        have htri : |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2 ≤
            2 * (|kernelOne (max τ 0) lam| ^ 2 + |kernelOne (max τ₀ 0) lam| ^ 2) := by
          have hab := abs_sub (kernelOne (max τ 0) lam) (kernelOne (max τ₀ 0) lam)
          nlinarith [sq_nonneg (|kernelOne (max τ 0) lam| - |kernelOne (max τ₀ 0) lam|),
            abs_nonneg (kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam)]
        calc lam * |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2
            ≤ lam * (2 * (|kernelOne (max τ 0) lam| ^ 2 + |kernelOne (max τ₀ 0) lam| ^ 2)) :=
              mul_le_mul_of_nonneg_left htri (laplaceEigenvalue_nonneg hbi _)
          _ = 2 * (lam * |kernelOne (max τ 0) lam| ^ 2 +
                lam * |kernelOne (max τ₀ 0) lam| ^ 2) := by ring
          _ ≤ 2 * (CE ^ 2 + CE ^ 2) := by
              gcongr
              · exact hlam_k_le _ (le_max_right τ 0)
              · exact hlam_k_le _ (le_max_right τ₀ 0)
          _ = 4 * CE ^ 2 := by ring
          _ ≤ 64 * CE ^ 2 := by nlinarith [sq_nonneg CE]
      dsimp only [weight]
      have h_factor : (1 + lam) * |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2 ≤
          64 * (1 + CE ^ 2) := by
        nlinarith [hdiff_sq, hlam_diff_sq]
      calc ((models i).dim : ℝ) * (1 + lam) *
              |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2 *
              ((models i).fourierOp g).hilbertSchmidtNorm ^ 2
          = ((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 *
              ((1 + lam) * |kernelOne (max τ 0) lam - kernelOne (max τ₀ 0) lam| ^ 2) := by ring
        _ ≤ ((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 *
              (64 * (1 + CE ^ 2)) := by gcongr
        _ = 64 * (1 + CE ^ 2) * ((models i).dim : ℝ) *
              ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 := by ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp h_tendsto_zero) (ε ^ 2 / 2) (by positivity))
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  rw [dist_eq_norm, SpectralSobolevH.norm_def, spectralSobolevNorm_def]
  set u := wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) g -
    wavePropOneSobolev hbi h (max τ₀ 0) (le_max_right τ₀ 0) g
  have hsum_eq : ‖u.val‖ ^ 2 + spectralHomogeneousNorm hbi models 1 u.val ^ 2 =
      ∑' i : ι, ((models i).dim : ℝ) * (1 + laplaceEigenvalue (I := I) (models i)) *
        |kernelOne (max τ 0) (laplaceEigenvalue (I := I) (models i)) -
          kernelOne (max τ₀ 0) (laplaceEigenvalue (I := I) (models i))| ^ 2 *
        ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 := by
    rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u.val,
      spectralHomogeneousNorm_sq,
      ← Summable.tsum_add (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val) u.prop]
    refine tsum_congr fun i ↦ ?_
    have hu_val : u.val = wavePropOne hbi h (max τ 0) (le_max_right τ 0) g -
        wavePropOne hbi h (max τ₀ 0) (le_max_right τ₀ 0) g := rfl
    rw [Real.rpow_one, hu_val,
      (models i).fourierOp_congr_ae (Lp.coeFn_sub _ _),
      (models i).fourierOp_sub ((Lp.memLp _).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two),
      fourierOp_wavePropOne, fourierOp_wavePropOne, ← sub_smul,
      ContinuousLinearMap.hilbertSchmidtNorm_smul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, mul_pow]
    ring
  have hbound_sq : (‖u.val‖ + spectralHomogeneousNorm hbi models 1 u.val) ^ 2 < ε ^ 2 := by
    have hlt := hδ hτ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun i ↦ by
      have := laplaceEigenvalue_nonneg hbi (models i); positivity)] at hlt
    nlinarith [sq_nonneg (‖u.val‖ - spectralHomogeneousNorm hbi models 1 u.val), hsum_eq]
  exact (sq_lt_sq₀ (add_nonneg (norm_nonneg _) (spectralHomogeneousNorm_nonneg hbi models 1 _))
    hε.le).mp hbound_sq

/-- Joint continuity of $(\tau, g) \mapsto E_1(\max(\tau, 0)) g$ into $H_{\mathcal{L}}^1(G)$. -/
lemma continuous_wavePropOneSobolev_pair (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    Continuous fun p : ℝ × Lp ℂ 2 (TauCeti.haarProb G) ↦
      wavePropOneSobolev hbi h (max p.1 0) (le_max_right p.1 0) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, g₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  have hCE_pos : 0 < CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousAt_iff.mp
    ((continuous_wavePropOneSobolev_apply hbi h g₀).continuousAt (x := τ₀)))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / (2 * CE)), lt_min hδ₁_pos (by positivity), ?_⟩
  rintro ⟨τ, g⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hdist
  rw [dist_eq_norm]
  have hsplit : wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) g -
      wavePropOneSobolev hbi h (max τ₀ 0) (le_max_right τ₀ 0) g₀ =
      wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) (g - g₀) +
      (wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) g₀ -
       wavePropOneSobolev hbi h (max τ₀ 0) (le_max_right τ₀ 0) g₀) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) (g - g₀)‖ < ε / 2 := by
    calc ‖wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) (g - g₀)‖
        ≤ ‖wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0)‖ * ‖g - g₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ CE * ‖g - g₀‖ :=
          mul_le_mul_of_nonneg_right (norm_wavePropOneSobolev_le hbi h _ _) (norm_nonneg _)
      _ < CE * (ε / (2 * CE)) :=
          mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact hdist.2.2) hCE_pos
      _ = ε / 2 := by field_simp [hCE_pos.ne']
  have h2 : ‖wavePropOneSobolev hbi h (max τ 0) (le_max_right τ 0) g₀ -
      wavePropOneSobolev hbi h (max τ₀ 0) (le_max_right τ₀ 0) g₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hδ₁ hdist.1.1
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### 2. Real Fréchet Derivative of $u \mapsto |u|^p$ in $L^2(G)$ -/

/-- Real-linear Fréchet derivative $D(|z|^p)(h) = p |z|^{p - 2} \mathrm{Re}(z \overline{h})$
of $z \mapsto (|z|^p : \mathbb{C})$ for $p > 1$. -/
noncomputable def powerComplexDeriv (p : ℝ) (z h : ℂ) : ℂ :=
  ((p * ‖z‖ ^ (p - 2) * (z.re * h.re + z.im * h.im) : ℝ) : ℂ)

theorem powerComplexDeriv_def (p : ℝ) (z h : ℂ) :
    powerComplexDeriv p z h =
      ((p * ‖z‖ ^ (p - 2) * (z.re * h.re + z.im * h.im) : ℝ) : ℂ) := rfl

/-- Bounded $\mathbb{R}$-linear map $h \mapsto D(|z|^p)(h)$ on $\mathbb{C}$. -/
noncomputable def powerComplexDerivCLM (p : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := powerComplexDeriv p z
      map_add' := fun h₁ h₂ ↦ by
        dsimp only [powerComplexDeriv]
        rw [← Complex.ofReal_add]
        congr 1
        simp only [Complex.add_re, Complex.add_im]
        ring
      map_smul' := fun c h ↦ by
        dsimp only [powerComplexDeriv, RingHom.id_apply]
        simp only [Complex.real_smul, ← Complex.ofReal_mul]
        congr 1
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
        ring }
    (|p| * ‖z‖ ^ (p - 1))
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, powerComplexDeriv]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      by_cases hz : z = 0
      · subst hz
        simp only [Complex.zero_re, Complex.zero_im, zero_mul, add_zero, abs_zero, mul_zero,
          norm_zero]
        positivity
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hcs : |z.re * h.re + z.im * h.im| ≤ ‖z‖ * ‖h‖ := by
          have hsq : (z.re * h.re + z.im * h.im) ^ 2 ≤ (‖z‖ * ‖h‖) ^ 2 := by
            rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.normSq_apply]
            nlinarith [sq_nonneg (z.re * h.im - z.im * h.re)]
          rw [← sq_abs] at hsq
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg z) (norm_nonneg h))).mp hsq
        have hrpow_eq : ‖z‖ ^ (p - 2) * ‖z‖ = ‖z‖ ^ (p - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one ‖z‖]
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
        calc |p| * ‖z‖ ^ (p - 2) * |z.re * h.re + z.im * h.im|
            ≤ |p| * ‖z‖ ^ (p - 2) * (‖z‖ * ‖h‖) := by gcongr
          _ = |p| * (‖z‖ ^ (p - 2) * ‖z‖) * ‖h‖ := by ring
          _ = |p| * ‖z‖ ^ (p - 1) * ‖h‖ := by rw [hrpow_eq])

lemma norm_powerComplexDeriv_le {p : ℝ} (hp : 0 ≤ p) (z h : ℂ) :
    ‖powerComplexDeriv p z h‖ ≤ p * ‖z‖ ^ (p - 1) * ‖h‖ := by
  have h1 := (powerComplexDerivCLM p z).le_opNorm h
  have h2 : ‖powerComplexDerivCLM p z‖ ≤ |p| * ‖z‖ ^ (p - 1) :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  rw [abs_of_nonneg hp] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))

/-- Fréchet differentiability of $z \mapsto (|z|^p : \mathbb{C})$ everywhere on $\mathbb{C}$ for
$p > 1$. -/
lemma hasFDerivAt_ofReal_norm_rpow {p : ℝ} (hp1 : 1 < p) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ((‖w‖ ^ p : ℝ) : ℂ)) (powerComplexDerivCLM p z) z := by
  have hp_pos : 0 < p := by linarith
  by_cases hz : z = 0
  · subst hz
    have hclm0 : powerComplexDerivCLM p 0 = 0 := by
      ext h
      simp [powerComplexDerivCLM, powerComplexDeriv]
    rw [hclm0, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [norm_zero, Real.zero_rpow hp_pos.ne', Complex.ofReal_zero, sub_zero,
      zero_apply, zero_add]
    rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards with x hx; simp [hx, hp_pos.ne']),
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_div]
    have h_eq : (fun h : ℂ ↦ ‖((‖h‖ ^ p : ℝ) : ℂ)‖ / ‖h‖) = fun h : ℂ ↦ ‖h‖ ^ (p - 1) := by
      ext h
      by_cases hh : h = 0
      · subst hh
        simp [sub_ne_zero.mpr hp1.ne']
      · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hh_pos.le _), Real.rpow_sub hh_pos,
          Real.rpow_one]
    rw [h_eq]
    have h0_eq : (0 : ℝ) = (0 : ℝ) ^ (p - 1) := (Real.zero_rpow (sub_ne_zero.mpr hp1.ne')).symm
    rw [h0_eq]
    simpa [Function.comp_def] using
      (Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).continuousAt.tendsto.comp
        (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnormSq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
    have h_fn_eq : (fun w : ℂ ↦ ((‖w‖ ^ p : ℝ) : ℂ)) =
        fun w : ℂ ↦ (((w.re ^ 2 + w.im ^ 2) ^ (p / 2) : ℝ) : ℂ) := by
      ext w
      simp only [sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [← sq, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
      congr 2; norm_num; ring
    rw [h_fn_eq]
    have hd_sq : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2)
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
      have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
        convert Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt using 1
        · ext w; simp [sq]
        · ext h; simp; ring
      have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
        convert Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt using 1
        · ext w; simp [sq]
        · ext h; simp; ring
      exact hre.add him
    have hd_rpow : HasDerivAt (fun r : ℝ ↦ r ^ (p / 2))
        ((p / 2) * (z.re ^ 2 + z.im ^ 2) ^ (p / 2 - 1)) (z.re ^ 2 + z.im ^ 2) := by
      refine Real.hasDerivAt_rpow_const (Or.inl ?_)
      simp only [sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [← sq]
      exact hnormSq_pos.ne'
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z (hd_rpow.comp_hasFDerivAt z hd_sq)
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      powerComplexDerivCLM, smul_eq_mul, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [← sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    have hexp : (2 : ℕ) * (p / 2 - 1) = p - 2 := by norm_num; ring
    rw [hexp]
    congr 1
    ring

/-- Directional derivative $DF(f)(w) \in L^2(G)$ of $f \mapsto |f|^p$ for
$f, w \in H_{\mathcal{L}}^1(G)$. -/
noncomputable def powerNonlinearityDeriv {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f w : SpectralSobolevH hbi models 1) :
    Lp ℂ 2 (TauCeti.haarProb G) := by
  have hn3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have h2p_ge : 2 ≤ 2 * p := by linarith
  have h2p_top : 2 * p ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by
    calc 2 * p ≤ 2 * ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hp_top zero_le_two
      _ = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by ring
  have hf_2p := ((gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top).choose_spec.2 f).1
  have hw_2p := ((gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top).choose_spec.2 w).1
  have hp_pos : 0 < p := by linarith
  have h_conj : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    field_simp [sub_ne_zero.mpr hp1.ne']; ring
  have h_mem_w2 : MemLp (fun x : G ↦ ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ))
      (ENNReal.ofReal p) (TauCeti.haarProb G) := by
    have hmeas : AEStronglyMeasurable
        (fun x : G ↦ ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ)) (TauCeti.haarProb G) :=
      (Real.continuous_rpow_const zero_le_two).comp_aestronglyMeasurable
        hw_2p.aestronglyMeasurable.norm
    have hint := hw_2p.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at hint
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hp_pos).ne'
      ENNReal.ofReal_ne_top).mp (hint.congr (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  have h_mem_f2 : MemLp (fun x : G ↦ ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)))
      (ENNReal.ofReal (p / (p - 1))) (TauCeti.haarProb G) := by
    have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp1)
    have hmeas : AEStronglyMeasurable
        (fun x : G ↦ ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1))) (TauCeti.haarProb G) :=
      (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        hf_2p.aestronglyMeasurable.norm
    have hint := hf_2p.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at hint
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top).mp (hint.congr (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [ENNReal.toReal_ofReal hq_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
    congr 1; field_simp [sub_ne_zero.mpr hp1.ne']
  have hmem2 : MemLp (fun x : G ↦ powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x))
      2 (TauCeti.haarProb G) := by
    have hmeas : AEStronglyMeasurable
        (fun x : G ↦ powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x))
        (TauCeti.haarProb G) := by
      dsimp only [powerComplexDeriv]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((aestronglyMeasurable_const.mul
          ((measurable_id.pow_const (p - 2)).comp_aemeasurable
            hf_2p.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable).mul
          (((Complex.continuous_re.comp_aestronglyMeasurable hf_2p.aestronglyMeasurable).mul
            (Complex.continuous_re.comp_aestronglyMeasurable hw_2p.aestronglyMeasurable)).add
            ((Complex.continuous_im.comp_aestronglyMeasurable hf_2p.aestronglyMeasurable).mul
              (Complex.continuous_im.comp_aestronglyMeasurable hw_2p.aestronglyMeasurable)))))
    have : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal (p / (p - 1))) 1 := by
      have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp1)
      refine ⟨?_⟩
      rw [inv_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
        h_conj.inv_add_inv_eq_one]
    have hint := (h_mem_w2.integrable_mul h_mem_f2).const_mul (p ^ 2)
    refine (integrable_norm_rpow_iff hmeas (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
      (hint.mono'
        ((measurable_id.pow_const (2 : ℝ)).comp_aemeasurable
          hmeas.norm.aemeasurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_))
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_powerComplexDeriv_le hp_pos.le ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)) 2
    have h2 : (‖(f.val : G → ℂ) x‖ ^ (p - 1)) ^ (2 : ℕ) =
        ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast; rw [mul_comm (p - 1) 2]
    calc ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ^ (2 : ℝ)
        = ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ^ (2 : ℕ) :=
          Real.rpow_natCast _ 2
      _ ≤ (p * ‖(f.val : G → ℂ) x‖ ^ (p - 1) * ‖(w.val : G → ℂ) x‖) ^ (2 : ℕ) := h1
      _ = p ^ 2 * (‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1)) ^ (2 : ℕ)) := by
          rw [Real.rpow_two]; ring
      _ = p ^ 2 * (‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
            ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1))) := by rw [h2]
  exact hmem2.toLp (fun x : G ↦ powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x))

lemma powerNonlinearityDeriv_coeFn {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f w : SpectralSobolevH hbi models 1) :
    (powerNonlinearityDeriv h hn hp1 hp_top f w : G → ℂ) =ᵐ[TauCeti.haarProb G]
      fun x : G ↦ powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x) := by
  dsimp only [powerNonlinearityDeriv]
  exact MemLp.coeFn_toLp _

lemma powerNonlinearityDeriv_sub_right {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f w₁ w₂ : SpectralSobolevH hbi models 1) :
    powerNonlinearityDeriv h hn hp1 hp_top f w₁ - powerNonlinearityDeriv h hn hp1 hp_top f w₂ =
      powerNonlinearityDeriv h hn hp1 hp_top f (w₁ - w₂) := by
  ext
  filter_upwards [Lp.coeFn_sub (powerNonlinearityDeriv h hn hp1 hp_top f w₁)
      (powerNonlinearityDeriv h hn hp1 hp_top f w₂),
    powerNonlinearityDeriv_coeFn h hn hp1 hp_top f w₁,
    powerNonlinearityDeriv_coeFn h hn hp1 hp_top f w₂,
    powerNonlinearityDeriv_coeFn h hn hp1 hp_top f (w₁ - w₂),
    Lp.coeFn_sub w₁.val w₂.val] with y h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  have hv : ((w₁ - w₂).val : G → ℂ) y = (w₁.val : G → ℂ) y - (w₂.val : G → ℂ) y := by
    have : (w₁ - w₂).val = w₁.val - w₂.val := rfl
    rw [this, h5, Pi.sub_apply]
  rw [hv]
  dsimp only [powerComplexDeriv]
  rw [← Complex.ofReal_sub]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Convergence of directional difference quotients $t_k^{-1} (|f + t_k w|^p - |f|^p) \to DF(f)(w)$
in $L^2(G)$ for any null sequence $t_k \to 0$ with $0 < |t_k| \le 1$. -/
lemma tendsto_slope_powerNonlinearity {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f w : SpectralSobolevH hbi models 1) {t : ℕ → ℝ}
    (ht_ne : ∀ k, t k ≠ 0) (ht_le : ∀ k, |t k| ≤ 1) (ht_lim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦
        (t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f))
      atTop (𝓝 (powerNonlinearityDeriv h hn hp1 hp_top f w)) := by
  have hp_pos : 0 < p := by linarith
  have hn3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have h2p_ge : 2 ≤ 2 * p := by linarith
  have h2p_top : 2 * p ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by
    calc 2 * p ≤ 2 * ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hp_top zero_le_two
      _ = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by ring
  have hf_2p := ((gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top).choose_spec.2 f).1
  have hw_2p := ((gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top).choose_spec.2 w).1
  let dom : G → ℝ := fun x ↦
    2 * (4 * p * 2 ^ p) ^ 2 * (‖(f.val : G → ℂ) x‖ ^ (2 * p) + ‖(w.val : G → ℂ) x‖ ^ (2 * p))
  have hdom_int : Integrable dom (TauCeti.haarProb G) := by
    have h1 := hf_2p.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top
    have h2 := hw_2p.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * p)] at h1 h2
    exact (h1.add h2).const_mul _
  have h_ae_k : ∀ k : ℕ, ∀ᵐ x ∂TauCeti.haarProb G,
      ‖((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : G → ℂ) x‖ ^ (2 : ℝ) =
      ‖(t k)⁻¹ • (((‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ p : ℝ) : ℂ) -
        ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ)) -
        powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ^ (2 : ℝ) := by
    intro k
    filter_upwards [powerNonlinearity_coeFn h hn hp1 hp_top (f + t k • w),
      powerNonlinearity_coeFn h hn hp1 hp_top f,
      powerNonlinearityDeriv_coeFn h hn hp1 hp_top f w,
      Lp.coeFn_add f.val (t k • w).val,
      Lp.coeFn_smul (t k) w.val] with x h4 h5 h6 h7 h8
    simp only [h4, h5, h6, Pi.sub_apply, Pi.smul_apply]
    have hftw : ((f + t k • w).val : G → ℂ) x =
        (f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x := by
      have hv : ((f + t k • w).val : G → ℂ) x =
          ((f.val + (t k • w).val : Lp ℂ 2 (TauCeti.haarProb G)) : G → ℂ) x := rfl
      have hv2 : ((t k • w).val : G → ℂ) x =
          ((t k • w.val : Lp ℂ 2 (TauCeti.haarProb G)) : G → ℂ) x := rfl
      rw [hv, h7, Pi.add_apply, hv2, h8, Pi.smul_apply, Complex.real_smul]
    rw [hftw]
  have h_lhs_eq : (fun k : ℕ ↦
      ∫ x, ‖((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : G → ℂ) x‖ ^ (2 : ℝ)
        ∂TauCeti.haarProb G) =
      fun k : ℕ ↦
        ∫ x, ‖(((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
            powerNonlinearity h hn hp1 hp_top f) -
          powerNonlinearityDeriv h hn hp1 hp_top f w : Lp ℂ 2 (TauCeti.haarProb G)) :
            G → ℂ) x‖ ^ (ENNReal.toReal 2)
          ∂TauCeti.haarProb G := by
    ext k
    rw [ENNReal.toReal_ofNat]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        ((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f))
        (powerNonlinearityDeriv h hn hp1 hp_top f w),
      Lp.coeFn_smul (t k)⁻¹
        (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f),
      Lp.coeFn_sub (powerNonlinearity h hn hp1 hp_top (f + t k • w))
        (powerNonlinearity h hn hp1 hp_top f)] with x h1 h2 h3
    simp only [h1, h2, h3, Pi.sub_apply, Pi.smul_apply]
  have h_ae_k' : ∀ k : ℕ, ∀ᵐ x ∂TauCeti.haarProb G,
      ‖(((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : Lp ℂ 2 (TauCeti.haarProb G)) :
          G → ℂ) x‖ ^ (ENNReal.toReal 2) =
      ‖(t k)⁻¹ • (((‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ p : ℝ) : ℂ) -
        ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ)) -
        powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ^ (2 : ℝ) := by
    intro k
    rw [ENNReal.toReal_ofNat]
    filter_upwards [h_ae_k k,
      Lp.coeFn_sub
        ((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f))
        (powerNonlinearityDeriv h hn hp1 hp_top f w),
      Lp.coeFn_smul (t k)⁻¹
        (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f),
      Lp.coeFn_sub (powerNonlinearity h hn hp1 hp_top (f + t k • w))
        (powerNonlinearity h hn hp1 hp_top f)] with x hxk h1 h2 h3
    simp only [h1, h2, h3, Pi.sub_apply, Pi.smul_apply] at hxk ⊢
    exact hxk
  have h_sq_tendsto : Tendsto (fun k : ℕ ↦
      ∫ x, ‖((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : G → ℂ) x‖ ^ (2 : ℝ)
        ∂TauCeti.haarProb G) atTop (𝓝 0) := by
    have h0_int : (0 : ℝ) = ∫ _ : G, (0 : ℝ) ∂TauCeti.haarProb G := by simp
    rw [h_lhs_eq, h0_int]
    refine tendsto_integral_filter_of_dominated_convergence (l := atTop) dom
      (Filter.Eventually.of_forall fun k ↦
        ((Lp.memLp ((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
            powerNonlinearity h hn hp1 hp_top f) -
          powerNonlinearityDeriv h hn hp1 hp_top f w)).integrable_norm_rpow (by norm_num)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k ↦ ?_) hdom_int ?_
    · filter_upwards [h_ae_k' k] with x hxk
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hxk, Real.rpow_two]
      have htk_pos : 0 < |t k| := abs_pos.mpr (ht_ne k)
      have h_mvt := abs_rpow_sub_rpow_le hp1.le
        (norm_nonneg ((f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x))
        (norm_nonneg ((f.val : G → ℂ) x))
      have hdiff_le : |‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ -
          ‖(f.val : G → ℂ) x‖| ≤ |t k| * ‖(w.val : G → ℂ) x‖ := by
        calc |‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ - ‖(f.val : G → ℂ) x‖|
            ≤ ‖((f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x) -
                (f.val : G → ℂ) x‖ := abs_norm_sub_norm_le _ _
          _ = |t k| * ‖(w.val : G → ℂ) x‖ := by
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_le : ‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ≤
          ‖(f.val : G → ℂ) x‖ + ‖(w.val : G → ℂ) x‖ := by
        calc ‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖
            ≤ ‖(f.val : G → ℂ) x‖ + ‖(t k : ℂ) * (w.val : G → ℂ) x‖ := norm_add_le _ _
          _ = ‖(f.val : G → ℂ) x‖ + |t k| * ‖(w.val : G → ℂ) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖(f.val : G → ℂ) x‖ + 1 * ‖(w.val : G → ℂ) x‖ := by gcongr; exact ht_le k
          _ = ‖(f.val : G → ℂ) x‖ + ‖(w.val : G → ℂ) x‖ := by ring
      have h_2p_eq : (2 : ℝ) * 2 ^ (p - 1) = 2 ^ p := by
        conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have hrpow_le : ‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ (p - 1) +
          ‖(f.val : G → ℂ) x‖ ^ (p - 1) ≤
          2 ^ p * (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)) := by
        set a := ‖(f.val : G → ℂ) x‖
        set b := ‖(w.val : G → ℂ) x‖
        have ha : 0 ≤ a := norm_nonneg _
        have hb : 0 ≤ b := norm_nonneg _
        have hq : 0 ≤ p - 1 := sub_nonneg.mpr hp1.le
        have h1' : ‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ (p - 1) ≤
            (a + b) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) hsum_le hq
        have hab_max : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
        have hmax_pow : (max a b) ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) := by
          rcases le_total a b with hle | hle
          · rw [max_eq_right hle]
            exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
          · rw [max_eq_left hle]
            exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
        have h2' : (a + b) ^ (p - 1) ≤ 2 ^ (p - 1) * (a ^ (p - 1) + b ^ (p - 1)) := by
          calc (a + b) ^ (p - 1)
              ≤ (2 * max a b) ^ (p - 1) := Real.rpow_le_rpow (add_nonneg ha hb) hab_max hq
            _ = 2 ^ (p - 1) * (max a b) ^ (p - 1) :=
                Real.mul_rpow zero_le_two (le_max_of_le_left ha)
            _ ≤ 2 ^ (p - 1) * (a ^ (p - 1) + b ^ (p - 1)) := by gcongr
        have h2ge1 : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow one_le_two hq
        have h_sum_ab : a ^ (p - 1) + b ^ (p - 1) ≤ 2 ^ (p - 1) * (a ^ (p - 1) + b ^ (p - 1)) := by
          calc a ^ (p - 1) + b ^ (p - 1)
              = 1 * (a ^ (p - 1) + b ^ (p - 1)) := (one_mul _).symm
            _ ≤ 2 ^ (p - 1) * (a ^ (p - 1) + b ^ (p - 1)) := by gcongr
        calc ‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ (p - 1) + a ^ (p - 1)
            ≤ (a + b) ^ (p - 1) + (a ^ (p - 1) + b ^ (p - 1)) :=
              add_le_add h1' (le_add_of_nonneg_right (Real.rpow_nonneg hb _))
          _ ≤ 2 ^ (p - 1) * (a ^ (p - 1) + b ^ (p - 1)) +
                2 ^ (p - 1) * (a ^ (p - 1) + b ^ (p - 1)) := add_le_add h2' h_sum_ab
          _ = ((2 : ℝ) * 2 ^ (p - 1)) * (a ^ (p - 1) + b ^ (p - 1)) := by ring
          _ = 2 ^ p * (a ^ (p - 1) + b ^ (p - 1)) := by rw [h_2p_eq]
      have h_lin_term : ‖(t k)⁻¹ • (((‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ p :
          ℝ) : ℂ) - ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ))‖ ≤
          p * ‖(w.val : G → ℂ) x‖ * (2 ^ p *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have h_prod_le : p * |‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ -
            ‖(f.val : G → ℂ) x‖| *
            (‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ (p - 1) +
              ‖(f.val : G → ℂ) x‖ ^ (p - 1)) ≤
            p * (|t k| * ‖(w.val : G → ℂ) x‖) *
            (2 ^ p * (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) := by
          have hstep1 : p * |‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ -
              ‖(f.val : G → ℂ) x‖| ≤ p * (|t k| * ‖(w.val : G → ℂ) x‖) :=
            mul_le_mul_of_nonneg_left hdiff_le hp_pos.le
          exact mul_le_mul hstep1 hrpow_le (by positivity) (by positivity)
        calc |t k|⁻¹ * |‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ p -
              ‖(f.val : G → ℂ) x‖ ^ p|
            ≤ |t k|⁻¹ * (p * (|t k| * ‖(w.val : G → ℂ) x‖) *
                (2 ^ p * (‖(f.val : G → ℂ) x‖ ^ (p - 1) +
                  ‖(w.val : G → ℂ) x‖ ^ (p - 1)))) :=
              mul_le_mul_of_nonneg_left (h_mvt.trans h_prod_le) (by positivity)
          _ = (|t k|⁻¹ * |t k|) * (p * ‖(w.val : G → ℂ) x‖ * (2 ^ p *
                (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)))) := by ring
          _ = p * ‖(w.val : G → ℂ) x‖ * (2 ^ p *
                (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) := by
              rw [inv_mul_cancel₀ htk_pos.ne', one_mul]
      have h_deriv_term : ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ≤
          p * ‖(w.val : G → ℂ) x‖ * (2 ^ p *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) := by
        have h2ge1 : 1 ≤ (2 : ℝ) ^ p := Real.one_le_rpow one_le_two hp_pos.le
        have h1'' : ‖(f.val : G → ℂ) x‖ ^ (p - 1) ≤
            2 ^ p * (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)) := by
          nlinarith [Real.rpow_nonneg (norm_nonneg ((f.val : G → ℂ) x)) (p - 1),
            Real.rpow_nonneg (norm_nonneg ((w.val : G → ℂ) x)) (p - 1)]
        calc ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖
            ≤ p * ‖(f.val : G → ℂ) x‖ ^ (p - 1) * ‖(w.val : G → ℂ) x‖ :=
              norm_powerComplexDeriv_le hp_pos.le _ _
          _ = (p * ‖(w.val : G → ℂ) x‖) * ‖(f.val : G → ℂ) x‖ ^ (p - 1) := by ring
          _ ≤ (p * ‖(w.val : G → ℂ) x‖) * (2 ^ p *
                (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) :=
              mul_le_mul_of_nonneg_left h1'' (by positivity)
      have h_total : ‖(t k)⁻¹ • (((‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ p :
          ℝ) : ℂ) - ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ)) -
          powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ≤
          2 * p * 2 ^ p * ‖(w.val : G → ℂ) x‖ *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)) := by
        calc ‖_ - _‖ ≤ ‖(t k)⁻¹ • (((‖(f.val : G → ℂ) x + (t k : ℂ) * (w.val : G → ℂ) x‖ ^ p :
              ℝ) : ℂ) - ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ))‖ +
              ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ := norm_sub_le _ _
          _ ≤ 2 * p * 2 ^ p * ‖(w.val : G → ℂ) x‖ *
                (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)) := by
              linarith [h_lin_term, h_deriv_term]
      have h_young : ‖(w.val : G → ℂ) x‖ * ‖(f.val : G → ℂ) x‖ ^ (p - 1) ≤
          ‖(w.val : G → ℂ) x‖ ^ p + ‖(f.val : G → ℂ) x‖ ^ p := by
        rcases le_total ‖(w.val : G → ℂ) x‖ ‖(f.val : G → ℂ) x‖ with hwf | hfw
        · calc ‖(w.val : G → ℂ) x‖ * ‖(f.val : G → ℂ) x‖ ^ (p - 1)
              ≤ ‖(f.val : G → ℂ) x‖ * ‖(f.val : G → ℂ) x‖ ^ (p - 1) := by gcongr
            _ = ‖(f.val : G → ℂ) x‖ ^ p := by
                conv_lhs => lhs; rw [← Real.rpow_one ‖(f.val : G → ℂ) x‖]
                rw [← Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by linarith)]
                congr 1; ring
            _ ≤ ‖(w.val : G → ℂ) x‖ ^ p + ‖(f.val : G → ℂ) x‖ ^ p :=
                le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
        · calc ‖(w.val : G → ℂ) x‖ * ‖(f.val : G → ℂ) x‖ ^ (p - 1)
              ≤ ‖(w.val : G → ℂ) x‖ * ‖(w.val : G → ℂ) x‖ ^ (p - 1) := by gcongr
            _ = ‖(w.val : G → ℂ) x‖ ^ p := by
                conv_lhs => lhs; rw [← Real.rpow_one ‖(w.val : G → ℂ) x‖]
                rw [← Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by linarith)]
                congr 1; ring
            _ ≤ ‖(w.val : G → ℂ) x‖ ^ p + ‖(f.val : G → ℂ) x‖ ^ p :=
                le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
      have h_ww : ‖(w.val : G → ℂ) x‖ * ‖(w.val : G → ℂ) x‖ ^ (p - 1) =
          ‖(w.val : G → ℂ) x‖ ^ p := by
        conv_lhs => lhs; rw [← Real.rpow_one ‖(w.val : G → ℂ) x‖]
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by linarith)]
        congr 1; ring
      have h_inner2 : 2 * p * 2 ^ p * ‖(w.val : G → ℂ) x‖ *
          (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)) ≤
          4 * p * 2 ^ p * (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p) := by
        have hprod : ‖(w.val : G → ℂ) x‖ *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1)) ≤
            2 * (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p) := by
          linarith [h_young, h_ww,
            Real.rpow_nonneg (norm_nonneg ((f.val : G → ℂ) x)) p,
            Real.rpow_nonneg (norm_nonneg ((w.val : G → ℂ) x)) p]
        calc 2 * p * 2 ^ p * ‖(w.val : G → ℂ) x‖ *
              (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))
            = 2 * p * 2 ^ p * (‖(w.val : G → ℂ) x‖ *
                (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) := by ring
          _ ≤ 2 * p * 2 ^ p *
                (2 * (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p)) := by gcongr
          _ = 4 * p * 2 ^ p * (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p) := by ring
      have hf2p : (‖(f.val : G → ℂ) x‖ ^ p) ^ 2 = ‖(f.val : G → ℂ) x‖ ^ (2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast; rw [mul_comm p 2]
      have hw2p : (‖(w.val : G → ℂ) x‖ ^ p) ^ 2 = ‖(w.val : G → ℂ) x‖ ^ (2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast; rw [mul_comm p 2]
      have h_dom_le : (2 * p * 2 ^ p * ‖(w.val : G → ℂ) x‖ *
          (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) ^ 2 ≤ dom x := by
        dsimp only [dom]
        calc (2 * p * 2 ^ p * ‖(w.val : G → ℂ) x‖ *
              (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(w.val : G → ℂ) x‖ ^ (p - 1))) ^ 2
            ≤ (4 * p * 2 ^ p * (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h_inner2 2
          _ = (4 * p * 2 ^ p) ^ 2 *
                (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p) ^ 2 := by ring
          _ ≤ (4 * p * 2 ^ p) ^ 2 *
                (2 * ((‖(f.val : G → ℂ) x‖ ^ p) ^ 2 + (‖(w.val : G → ℂ) x‖ ^ p) ^ 2)) := by
              have hsq_s : (‖(f.val : G → ℂ) x‖ ^ p + ‖(w.val : G → ℂ) x‖ ^ p) ^ 2 ≤
                  2 * ((‖(f.val : G → ℂ) x‖ ^ p) ^ 2 + (‖(w.val : G → ℂ) x‖ ^ p) ^ 2) := by
                nlinarith [sq_nonneg (‖(f.val : G → ℂ) x‖ ^ p - ‖(w.val : G → ℂ) x‖ ^ p)]
              exact mul_le_mul_of_nonneg_left hsq_s (by positivity)
          _ = 2 * (4 * p * 2 ^ p) ^ 2 *
                (‖(f.val : G → ℂ) x‖ ^ (2 * p) + ‖(w.val : G → ℂ) x‖ ^ (2 * p)) := by
              rw [hf2p, hw2p]; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) h_total 2).trans h_dom_le
    · filter_upwards [ae_all_iff.mpr h_ae_k'] with x hx
      simp_rw [hx]
      have hline : HasDerivAt (fun τ : ℝ ↦ ((‖(f.val : G → ℂ) x + (τ : ℂ) * (w.val : G → ℂ) x‖ ^
          p : ℝ) : ℂ)) (powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)) 0 := by
        have hγ : HasDerivAt (fun τ : ℝ ↦ (f.val : G → ℂ) x + (τ : ℂ) * (w.val : G → ℂ) x)
            ((w.val : G → ℂ) x) 0 := by
          simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
            ((w.val : G → ℂ) x)).const_add ((f.val : G → ℂ) x)
        have hf0 : (f.val : G → ℂ) x + ((0 : ℝ) : ℂ) * (w.val : G → ℂ) x =
            (f.val : G → ℂ) x := by simp
        have hcomp :=
          (hf0 ▸ hasFDerivAt_ofReal_norm_rpow hp1 ((f.val : G → ℂ) x)).comp_hasDerivAt 0 hγ
        rw [hf0] at hcomp
        exact hcomp
      rw [hasDerivAt_iff_tendsto_slope] at hline
      have hseq_t : Tendsto t atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Filter.Eventually.of_forall ht_ne⟩
      have hslope := hline.comp hseq_t
      have h0' : (0 : ℝ) = ‖(0 : ℂ)‖ ^ (2 : ℝ) := by simp
      rw [h0']
      refine ((Real.continuous_rpow_const zero_le_two).continuousAt.tendsto.comp
        continuous_norm.continuousAt).comp ?_
      have hsub_lim : Tendsto (fun k : ℕ ↦
          slope (fun τ : ℝ ↦ ((‖(f.val : G → ℂ) x + (τ : ℂ) * (w.val : G → ℂ) x‖ ^ p : ℝ) : ℂ))
            0 (t k) - powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x))
          atTop (𝓝 0) := by
        simpa [sub_self] using hslope.sub
          (tendsto_const_nhds (x := powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x)))
      refine hsub_lim.congr fun k ↦ ?_
      simp [slope_def_module]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_norm_sq : ∀ k : ℕ,
      ‖(t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w‖ ^ 2 =
      ∫ x, ‖(((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : Lp ℂ 2 (TauCeti.haarProb G)) :
          G → ℂ) x‖ ^ (ENNReal.toReal 2)
        ∂TauCeti.haarProb G := by
    intro k
    rw [Lp.norm_def,
      (Lp.memLp _).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    norm_num
  have h_sq_tendsto' : Tendsto (fun k : ℕ ↦
      ∫ x, ‖(((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : Lp ℂ 2 (TauCeti.haarProb G)) :
          G → ℂ) x‖ ^ (ENNReal.toReal 2)
        ∂TauCeti.haarProb G) atTop (𝓝 0) := by
    rwa [← h_lhs_eq]
  have h_sqrt : Tendsto (fun k : ℕ ↦
      Real.sqrt (∫ x, ‖(((t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
          powerNonlinearity h hn hp1 hp_top f) -
        powerNonlinearityDeriv h hn hp1 hp_top f w : Lp ℂ 2 (TauCeti.haarProb G)) :
          G → ℂ) x‖ ^ (ENNReal.toReal 2)
        ∂TauCeti.haarProb G)) atTop (𝓝 0) := by
    have h0_sqrt : (0 : ℝ) = Real.sqrt 0 := Real.sqrt_zero.symm
    rw [h0_sqrt]
    exact (Real.continuous_sqrt.tendsto 0).comp h_sq_tendsto'
  refine h_sqrt.congr fun k ↦ ?_
  rw [← h_norm_sq k, Real.sqrt_sq (norm_nonneg _)]

/-- $L^2(G)$ bound $\|DF(f)(w)\|_{L^2(G)} \le C_{\mathrm{DF}} \|f\|_{H_{\mathcal{L}}^1(G)}^{p - 1}
\|w\|_{H_{\mathcal{L}}^1(G)}$. -/
theorem exists_norm_powerNonlinearityDeriv_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ CDF : ℝ, 0 < CDF ∧
      ∀ f w : SpectralSobolevH hbi models 1,
        ‖powerNonlinearityDeriv h hn hp1 hp_top f w‖ ≤ CDF * ‖f‖ ^ (p - 1) * ‖w‖ := by
  obtain ⟨CLip, hCLip_pos, hLip⟩ := exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top
  refine ⟨2 * CLip, by positivity, fun f w ↦ ?_⟩
  let t : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℝ))
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_ne : ∀ k, t k ≠ 0 := fun k ↦ (ht_pos k).ne'
  have ht_le : ∀ k, |t k| ≤ 1 := fun k ↦ by
    rw [abs_of_pos (ht_pos k)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h_lhs : Tendsto (fun k : ℕ ↦
      ‖(t k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (f + t k • w) -
        powerNonlinearity h hn hp1 hp_top f)‖)
      atTop (𝓝 ‖powerNonlinearityDeriv h hn hp1 hp_top f w‖) :=
    (tendsto_slope_powerNonlinearity h hn hp1 hp_top f w ht_ne ht_le ht_lim).norm
  have h_rhs : Tendsto (fun k : ℕ ↦
      CLip * ‖w‖ * (‖f + t k • w‖ ^ (p - 1) + ‖f‖ ^ (p - 1)))
      atTop (𝓝 (2 * CLip * ‖f‖ ^ (p - 1) * ‖w‖)) := by
    have hfw : Tendsto (fun k : ℕ ↦ ‖f + t k • w‖ ^ (p - 1)) atTop (𝓝 (‖f‖ ^ (p - 1))) := by
      have h1 : Tendsto (fun k : ℕ ↦ f + t k • w) atTop (𝓝 f) := by
        simpa using (tendsto_const_nhds (x := f)).add (ht_lim.smul (tendsto_const_nhds (x := w)))
      exact ((Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).tendsto _).comp h1.norm
    have hlim_eq : CLip * ‖w‖ * (‖f‖ ^ (p - 1) + ‖f‖ ^ (p - 1)) =
        2 * CLip * ‖f‖ ^ (p - 1) * ‖w‖ := by ring
    rw [← hlim_eq]
    exact tendsto_const_nhds.mul (hfw.add tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto h_lhs h_rhs (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
  have h1 := hLip (f + t k • w) f
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le] at h1
  calc (t k)⁻¹ * ‖powerNonlinearity h hn hp1 hp_top (f + t k • w) -
        powerNonlinearity h hn hp1 hp_top f‖
      ≤ (t k)⁻¹ * (CLip * (t k * ‖w‖) * (‖f + t k • w‖ ^ (p - 1) + ‖f‖ ^ (p - 1))) := by gcongr
    _ = ((t k)⁻¹ * t k) * (CLip * ‖w‖ * (‖f + t k • w‖ ^ (p - 1) + ‖f‖ ^ (p - 1))) := by ring
    _ = CLip * ‖w‖ * (‖f + t k • w‖ ^ (p - 1) + ‖f‖ ^ (p - 1)) := by
        rw [inv_mul_cancel₀ (ht_ne k), one_mul]

/-- Chain rule in $L^2(G)$: for $u \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$, the map
$t \mapsto |u(t)|^p \in L^2(G)$ has derivative $DF(u(t))(\partial_t u(t))$ within $[0, T]$. -/
theorem hasDerivWithinAt_powerNonlinearity {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun s ↦ powerNonlinearity h hn hp1 hp_top (u.val s))
      (powerNonlinearityDeriv h hn hp1 hp_top (u.val t) (u.deriv t))
      (Set.Icc 0 T) t := by
  obtain ⟨CLip, hCLip_pos, hLip⟩ := exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro x hx
  rw [tendsto_nhdsWithin_iff] at hx
  obtain ⟨hx_lim, hx_ev⟩ := hx
  have hτ_lim : Tendsto (fun k : ℕ ↦ x k - t) atTop (𝓝 0) := by
    simpa [sub_self] using hx_lim.sub (tendsto_const_nhds (x := t))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hx_ev
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hτ_lim) 1 zero_lt_one)
  let K := max K₁ K₂
  let τ : ℕ → ℝ := fun k ↦ if k < K then 1 else x k - t
  have hτ_ne : ∀ k, τ k ≠ 0 := by
    intro k
    dsimp only [τ]
    split_ifs with hk
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (hK₁ k ((le_max_left K₁ K₂).trans (Nat.not_lt.mp hk))).2
  have hτ_le : ∀ k, |τ k| ≤ 1 := by
    intro k
    dsimp only [τ]
    split_ifs with hk
    · norm_num
    · have hlt := hK₂ k ((le_max_right K₁ K₂).trans (Nat.not_lt.mp hk))
      rw [Real.dist_eq, sub_zero] at hlt
      exact hlt.le
  have hτ_tendsto : Tendsto τ atTop (𝓝 0) := by
    refine hτ_lim.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    dsimp only [τ]
    split_ifs with hlt
    · exact absurd hlt (Nat.not_lt.mpr hk)
    · rfl
  have h_dir := tendsto_slope_powerNonlinearity h hn hp1 hp_top (u.val t) (u.deriv t)
    hτ_ne hτ_le hτ_tendsto
  have h_u_slope : Tendsto (fun k : ℕ ↦ slope u.val t (x k)) atTop (𝓝 (u.deriv t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (u.hasDerivWithinAt_val t ht)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, hx_ev⟩)
  have h_u_val : Tendsto (fun k : ℕ ↦ u.val (x k)) atTop (𝓝 (u.val t)) :=
    (u.continuous_val.continuousWithinAt ht).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, hx_ev.mono fun _ hk ↦ hk.1⟩)
  let a : ℕ → ℝ := fun k ↦
    ‖(τ k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (u.val t + τ k • u.deriv t) -
        powerNonlinearity h hn hp1 hp_top (u.val t)) -
      powerNonlinearityDeriv h hn hp1 hp_top (u.val t) (u.deriv t)‖
  let b : ℕ → ℝ := fun k ↦
    CLip * ‖slope u.val t (x k) - u.deriv t‖ *
      (‖u.val (x k)‖ ^ (p - 1) + ‖u.val t + τ k • u.deriv t‖ ^ (p - 1))
  have ha_lim : Tendsto a atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp h_dir
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖slope u.val t (x k) - u.deriv t‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h_u_slope
    have h2 : Tendsto (fun k ↦ ‖u.val (x k)‖ ^ (p - 1)) atTop (𝓝 (‖u.val t‖ ^ (p - 1))) :=
      ((Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).tendsto _).comp h_u_val.norm
    have h3 : Tendsto (fun k ↦ ‖u.val t + τ k • u.deriv t‖ ^ (p - 1)) atTop
        (𝓝 (‖u.val t‖ ^ (p - 1))) := by
      have h3' : Tendsto (fun k ↦ u.val t + τ k • u.deriv t) atTop (𝓝 (u.val t)) := by
        simpa using (tendsto_const_nhds (x := u.val t)).add
          (hτ_tendsto.smul (tendsto_const_nhds (x := u.deriv t)))
      exact ((Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).tendsto _).comp h3'.norm
    have h0 : CLip * 0 * (‖u.val t‖ ^ (p - 1) + ‖u.val t‖ ^ (p - 1)) = 0 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.mul h1).mul (h2.add h3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩) (by simpa using ha_lim.add hb_lim)
  have hτk : τ k = x k - t := by
    dsimp only [τ]
    split_ifs with hlt
    · exact absurd hlt (Nat.not_lt.mpr hk)
    · rfl
  have hxk_ne : x k - t ≠ 0 := sub_ne_zero.mpr (hK₁ k ((le_max_left K₁ K₂).trans hk)).2
  dsimp only [Function.comp_apply, a, b]
  rw [slope_def_module, ← hτk]
  have hsplit :
      (τ k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (u.val (x k)) -
          powerNonlinearity h hn hp1 hp_top (u.val t)) -
        powerNonlinearityDeriv h hn hp1 hp_top (u.val t) (u.deriv t) =
      ((τ k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (u.val t + τ k • u.deriv t) -
          powerNonlinearity h hn hp1 hp_top (u.val t)) -
        powerNonlinearityDeriv h hn hp1 hp_top (u.val t) (u.deriv t)) +
      (τ k)⁻¹ • (powerNonlinearity h hn hp1 hp_top (u.val (x k)) -
        powerNonlinearity h hn hp1 hp_top (u.val t + τ k • u.deriv t)) := by
    simp only [smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have h_rem : |τ k|⁻¹ * ‖u.val (x k) - (u.val t + τ k • u.deriv t)‖ =
      ‖slope u.val t (x k) - u.deriv t‖ := by
    rw [slope_def_module, ← hτk, ← sub_sub, ← abs_inv, ← Real.norm_eq_abs, ← norm_smul]
    congr 1
    simp only [smul_sub, inv_smul_smul₀ (hτk ▸ hxk_ne)]
  calc |τ k|⁻¹ * ‖powerNonlinearity h hn hp1 hp_top (u.val (x k)) -
          powerNonlinearity h hn hp1 hp_top (u.val t + τ k • u.deriv t)‖
      ≤ |τ k|⁻¹ * (CLip * ‖u.val (x k) - (u.val t + τ k • u.deriv t)‖ *
          (‖u.val (x k)‖ ^ (p - 1) + ‖u.val t + τ k • u.deriv t‖ ^ (p - 1))) := by
        gcongr
        exact hLip _ _
    _ = CLip * (|τ k|⁻¹ * ‖u.val (x k) - (u.val t + τ k • u.deriv t)‖) *
          (‖u.val (x k)‖ ^ (p - 1) + ‖u.val t + τ k • u.deriv t‖ ^ (p - 1)) := by ring
    _ = CLip * ‖slope u.val t (x k) - u.deriv t‖ *
          (‖u.val (x k)‖ ^ (p - 1) + ‖u.val t + τ k • u.deriv t‖ ^ (p - 1)) := by rw [h_rem]

end SmoothingPropagator

end Papers.arxiv_2207_06645
