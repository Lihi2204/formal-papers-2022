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


public import Papers.arxiv_2207_06645.DuhamelIntegral

/-!
# Local Well-Posedness for the Nonlinear Viscoelastic Damped Wave Equation

This module formalizes Section 5 (`\label{sec6}`) and Theorem 1.4 (`\label{thm22}`) of
`arXiv:2207.06645`:

1. `homogeneousWaveCurve`: the homogeneous evolution curve $u^\sharp(t) = E_0(t) u_0 + E_1(t) u_1$
   in $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$ with uniform bound `norm_homogeneousWaveCurve_le`
   (`\eqref{f3}`).
2. `duhamelNonlinearOp` and `IsMildSolution` (**Definition 5.1**, `\label{f2}`, `\eqref{f2}`): the
   Duhamel fixed-point operator $N : X(T) \to X(T)$ and mild solutions $N u = u$.
3. `exists_norm_duhamelNonlinearOp_le` (`\eqref{1}`): a priori $X(T)$ energy estimate for $N u$.
4. `local_existence_viscoelastic_wave` (**Theorem 1.4**, `\label{thm22}`, `main.tex:258–260`):
   local existence and uniqueness of mild solutions in $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$
   for $n = \dim G \ge 3$ and $1 < p \le \frac{n}{n-2}$, covering both the superquadratic regime
   $p \ge 2$ (direct contraction on a closed invariant ball) and the subquadratic regime
   $1 < p < 2$ (Picard iteration via $(p - 1)$-Hölder continuity of $DF(u)$ in $H_{\mathcal{L}}^1$).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold

namespace Papers.arxiv_2207_06645

section LocalWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma norm_liftScalarMultiplierSobolev_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (s : ℝ)
    {w : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i : ι, |w i| ≤ B)
    (u : SpectralSobolevH hbi models s) :
    ‖liftScalarMultiplierSobolev hbi h s hw u‖ ≤ B * ‖u‖ := by
  rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def, SpectralSobolevH.norm_def,
    spectralSobolevNorm_def, mul_add]
  refine add_le_add ?_ ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp ?_
    rw [mul_pow, ← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h,
      ← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h, ← Summable.tsum_mul_left]
    · refine Summable.tsum_le_tsum (fun i ↦ ?_)
        (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h _)
        ((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val).mul_left _)
      rw [val_liftScalarMultiplierSobolev,
        TauCeti.fourierOp_peterWeylMultiplier]
      have hsmul : scalarSymbol models w i ∘L (models i).fourierOp u.val =
          (w i : ℂ) • (models i).fourierOp u.val := rfl
      rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_eq_abs]
      have hsq : |w i| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      calc ((models i).dim : ℝ) * (|w i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
          = |w i| ^ 2 * (((models i).dim : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by ring
        _ ≤ B ^ 2 * (((models i).dim : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
            mul_le_mul_of_nonneg_right hsq
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · exact TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val
  · refine (sq_le_sq₀ (spectralHomogeneousNorm_nonneg hbi models s _)
      (mul_nonneg hB (spectralHomogeneousNorm_nonneg hbi models s _))).mp ?_
    rw [mul_pow, spectralHomogeneousNorm_sq, spectralHomogeneousNorm_sq,
      ← Summable.tsum_mul_left]
    · refine Summable.tsum_le_tsum (fun i ↦ ?_)
        (liftScalarMultiplierSobolev hbi h s hw u).prop (u.prop.mul_left _)
      rw [val_liftScalarMultiplierSobolev,
        TauCeti.fourierOp_peterWeylMultiplier]
      have hsmul : scalarSymbol models w i ∘L (models i).fourierOp u.val =
          (w i : ℂ) • (models i).fourierOp u.val := rfl
      rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_eq_abs]
      have hsq : |w i| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      calc ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
            (|w i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
          = |w i| ^ 2 * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by ring
        _ ≤ B ^ 2 * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))
    · exact u.prop

private lemma norm_homogeneousWaveSol_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖homogeneousWaveSol hbi h u₀ u₁ t ht‖ ≤ ‖u₀‖ + t * ‖u₁‖ := by
  rw [homogeneousWaveSol_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using norm_liftScalarMultiplierSobolev_le hbi h 1 zero_le_one
      (fun i ↦ abs_kernelZero_le_one ht (laplaceEigenvalue_nonneg hbi (models i))) u₀
  · exact norm_liftScalarMultiplierSobolev_le hbi h 1 ht
      (fun i ↦ by
        have hk := kernelOne_nonneg_and_le (lamSq := laplaceEigenvalue (I := I) (models i)) ht
        have hmin : 0 ≤ min 1 (laplaceEigenvalue (I := I) (models i)) :=
          le_min zero_le_one (laplaceEigenvalue_nonneg hbi (models i))
        have hexp : Real.exp (-min 1 (laplaceEigenvalue (I := I) (models i)) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        rw [abs_of_nonneg hk.1]
        nlinarith [hk.2]) u₁

private lemma norm_homogeneousWaveDeriv_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖homogeneousWaveDeriv hbi h u₀ u₁ t ht‖ ≤ 2 * (‖u₀‖ + ‖u₁‖) := by
  rw [homogeneousWaveDeriv_def]
  have h1 := norm_liftScalarMultiplierSobolev_le hbi h 1 (by norm_num)
    (fun i ↦ abs_derivKernelZero_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₀
  have h2 := norm_liftScalarMultiplierSobolev_le hbi h 1 (by norm_num)
    (fun i ↦ abs_derivKernelOne_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₁
  linarith [norm_add_le
    (liftScalarMultiplierSobolev hbi h 1
      (fun i ↦ abs_derivKernelZero_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₀)
    (liftScalarMultiplierSobolev hbi h 1
      (fun i ↦ abs_derivKernelOne_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₁)]

/-- Homogeneous evolution curve $u^\sharp(t) = E_0(t) u_0 + E_1(t) u_1$ in the energy evolution
space $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$ (`\eqref{f3}`). -/
noncomputable def homogeneousWaveCurve (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (_hT : 0 ≤ T)
    (u₀ u₁ : SpectralSobolevH hbi models 1) :
    EvolutionC1Space hbi models T where
  val := fun t ↦ if t ∈ Set.Icc 0 T then
    homogeneousWaveSol hbi h u₀ u₁ (max t 0) (le_max_right t 0) else 0
  deriv := fun t ↦ if t ∈ Set.Icc 0 T then
    homogeneousWaveDeriv hbi h u₀ u₁ (max t 0) (le_max_right t 0) else 0
  continuous_val := by
    intro t ht
    have hc : ContinuousWithinAt
        (fun s : ℝ ↦ homogeneousWaveSol hbi h u₀ u₁ (max s 0) (le_max_right s 0))
        (Set.Icc 0 T) t :=
      ((hasDerivWithinAt_homogeneousWaveSol hbi h u₀ u₁ t ht.1).continuousWithinAt).mono
        Set.Icc_subset_Ici_self
    refine hc.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [hs, ↓reduceIte]
  continuous_deriv := by
    intro t ht
    have hc : ContinuousWithinAt
        (fun s : ℝ ↦ homogeneousWaveDeriv hbi h u₀ u₁ (max s 0) (le_max_right s 0))
        (Set.Icc 0 T) t :=
      (continuousWithinAt_homogeneousWaveDeriv hbi h u₀ u₁ t ht.1).mono Set.Icc_subset_Ici_self
    refine hc.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [hs, ↓reduceIte]
  hasDerivWithinAt_val := by
    intro t ht
    have hd : HasDerivWithinAt
        (fun s : ℝ ↦ homogeneousWaveSol hbi h u₀ u₁ (max s 0) (le_max_right s 0))
        (homogeneousWaveDeriv hbi h u₀ u₁ t ht.1) (Set.Icc 0 T) t :=
      (hasDerivWithinAt_homogeneousWaveSol hbi h u₀ u₁ t ht.1).mono Set.Icc_subset_Ici_self
    have hderiv_eq : homogeneousWaveDeriv hbi h u₀ u₁ t ht.1 =
        if t ∈ Set.Icc 0 T then
          homogeneousWaveDeriv hbi h u₀ u₁ (max t 0) (le_max_right t 0) else 0 := by
      simp only [ht, ↓reduceIte]
      apply SpectralSobolevH.ext
      refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
      simp [fourierOp_homogeneousWaveDeriv, max_eq_left ht.1]
    rw [← hderiv_eq]
    refine hd.congr (fun s hs ↦ by simp only [hs, ↓reduceIte])
      (by simp only [ht, ↓reduceIte])
  val_eq_zero_of_notMem := fun _ ht ↦ by simp only [ht, ↓reduceIte]
  deriv_eq_zero_of_notMem := fun _ ht ↦ by simp only [ht, ↓reduceIte]

@[simp]
lemma homogeneousWaveCurve_val_of_mem (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T) (u₀ u₁ : SpectralSobolevH hbi models 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (homogeneousWaveCurve hbi h hT u₀ u₁).val t =
      homogeneousWaveSol hbi h u₀ u₁ t ht.1 := by
  dsimp only [homogeneousWaveCurve]
  simp only [ht, ↓reduceIte]
  apply SpectralSobolevH.ext
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  simp [fourierOp_homogeneousWaveSol, max_eq_left ht.1]

@[simp]
lemma homogeneousWaveCurve_deriv_of_mem (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T) (u₀ u₁ : SpectralSobolevH hbi models 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (homogeneousWaveCurve hbi h hT u₀ u₁).deriv t =
      homogeneousWaveDeriv hbi h u₀ u₁ t ht.1 := by
  dsimp only [homogeneousWaveCurve]
  simp only [ht, ↓reduceIte]
  apply SpectralSobolevH.ext
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  simp [fourierOp_homogeneousWaveDeriv, max_eq_left ht.1]

lemma homogeneousWaveCurve_val_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    (homogeneousWaveCurve hbi h hT u₀ u₁).val 0 = u₀ := by
  rw [homogeneousWaveCurve_val_of_mem hbi h hT u₀ u₁ ⟨le_rfl, hT⟩, homogeneousWaveSol_zero]

lemma homogeneousWaveCurve_deriv_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    (homogeneousWaveCurve hbi h hT u₀ u₁).deriv 0 = u₁ := by
  rw [homogeneousWaveCurve_deriv_of_mem hbi h hT u₀ u₁ ⟨le_rfl, hT⟩, homogeneousWaveDeriv_zero]

/-- Uniform $X(T)$ bound (`\eqref{f3}`) on the homogeneous evolution curve $u^\sharp$. -/
theorem norm_homogeneousWaveCurve_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
    ‖homogeneousWaveCurve hbi h hT u₀ u₁‖ ≤ (3 + T) * (‖u₀‖ + ‖u₁‖) := by
  dsimp only
  let := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
  rw [EvolutionC1Space.norm_def_of_normedAddCommGroup]
  refine EvolutionC1Space.normOfSkeleton_le_of_forall h hT fun t ht ↦ ?_
  rw [homogeneousWaveCurve_val_of_mem hbi h hT u₀ u₁ ht,
    homogeneousWaveCurve_deriv_of_mem hbi h hT u₀ u₁ ht]
  have h1 := norm_homogeneousWaveSol_le hbi h u₀ u₁ ht.1
  have h2 := norm_homogeneousWaveDeriv_le hbi h u₀ u₁ ht.1
  have ht_mul : t * ‖u₁‖ ≤ T * (‖u₀‖ + ‖u₁‖) := by
    calc t * ‖u₁‖ ≤ T * ‖u₁‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ T * (‖u₀‖ + ‖u₁‖) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hT
  linarith [norm_nonneg u₀, norm_nonneg u₁, mul_nonneg hT (norm_nonneg u₀)]

/-- The nonlinear Duhamel integral curve $I[|u|^p] \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$. -/
noncomputable def duhamelTermCurve (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (u : EvolutionC1Space hbi models T) :
    EvolutionC1Space hbi models T :=
  let F : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦ powerNonlinearity h hn hp1 hp_top (u.val s)
  let F' : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
    powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (u.deriv s)
  have hF'_cont : ContinuousOn F' (Set.Icc 0 T) :=
    continuousOn_powerNonlinearityDeriv h hn hp1 hp_top u
  have hF_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F (F' t) (Set.Icc 0 T) t := fun t ht ↦
    hasDerivWithinAt_powerNonlinearity h hn hp1 hp_top u ht
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := fun t ht ↦
    (hF_deriv t ht).continuousWithinAt
  { val := fun t ↦ if t ∈ Set.Icc 0 T then duhamelIntegral hbi h F t else 0
    deriv := fun t ↦ if t ∈ Set.Icc 0 T then
      wavePropOneSobolev hbi h (max t 0) (le_max_right t 0) (F 0) +
        duhamelIntegral hbi h F' t else 0
    continuous_val :=
      (continuousOn_duhamelIntegral hbi h hT hF_cont).congr fun _ ht ↦
        by simp only [ht, ↓reduceIte]
    continuous_deriv :=
      ((continuous_wavePropOneSobolev_apply hbi h (F 0)).continuousOn.add
        (continuousOn_duhamelIntegral hbi h hT hF'_cont)).congr fun _ ht ↦ by
          simp only [ht, ↓reduceIte]
          rfl
    hasDerivWithinAt_val := fun t ht ↦
      ((hasDerivWithinAt_duhamelIntegral h hT hF_cont hF'_cont hF_deriv ht).congr
        (fun _ hs ↦ by simp only [hs, ↓reduceIte])
        (by simp only [ht, ↓reduceIte])).congr_deriv
        (by simp only [ht, ↓reduceIte])
    val_eq_zero_of_notMem := fun _ ht ↦ by simp only [ht, ↓reduceIte]
    deriv_eq_zero_of_notMem := fun _ ht ↦ by simp only [ht, ↓reduceIte] }

/-- The Duhamel fixed-point operator (`\eqref{f2}`) on $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$:
$$N u(t) = \varepsilon E_0(t) u_0 + \varepsilon E_1(t) u_1 +
\int_0^t E_1(t - s) |u(s)|^p\,ds.$$ -/
noncomputable def duhamelNonlinearOp (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (ε : ℝ)
    (u₀ u₁ : SpectralSobolevH hbi models 1)
    (u : EvolutionC1Space hbi models T) :
    EvolutionC1Space hbi models T :=
  ε • homogeneousWaveCurve hbi h hT u₀ u₁ +
    duhamelTermCurve hbi h hn hp1 hp_top hT u

@[simp]
lemma duhamelNonlinearOp_val_of_mem (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (ε : ℝ)
    (u₀ u₁ : SpectralSobolevH hbi models 1)
    (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u).val t =
      ε • homogeneousWaveSol hbi h u₀ u₁ t ht.1 +
        duhamelIntegral hbi h (fun s ↦ powerNonlinearity h hn hp1 hp_top (u.val s)) t := by
  dsimp only [duhamelNonlinearOp, duhamelTermCurve, EvolutionC1Space.add_val,
    EvolutionC1Space.smul_val]
  rw [homogeneousWaveCurve_val_of_mem hbi h hT u₀ u₁ ht]
  simp only [ht, ↓reduceIte]

@[simp]
lemma duhamelNonlinearOp_deriv_of_mem (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (ε : ℝ)
    (u₀ u₁ : SpectralSobolevH hbi models 1)
    (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u).deriv t =
      ε • homogeneousWaveDeriv hbi h u₀ u₁ t ht.1 +
        wavePropOneSobolev hbi h (max t 0) (le_max_right t 0)
          (powerNonlinearity h hn hp1 hp_top (u.val 0)) +
        duhamelIntegral hbi h
          (fun s ↦ powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (u.deriv s)) t := by
  dsimp only [duhamelNonlinearOp, duhamelTermCurve, EvolutionC1Space.add_deriv,
    EvolutionC1Space.smul_deriv]
  rw [homogeneousWaveCurve_deriv_of_mem hbi h hT u₀ u₁ ht, add_assoc]
  simp only [ht, ↓reduceIte]

lemma duhamelNonlinearOp_val_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (ε : ℝ)
    (u₀ u₁ : SpectralSobolevH hbi models 1)
    (u : EvolutionC1Space hbi models T) :
    (duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u).val 0 = ε • u₀ := by
  rw [duhamelNonlinearOp_val_of_mem hbi h hn hp1 hp_top hT ε u₀ u₁ u ⟨le_rfl, hT⟩,
    homogeneousWaveSol_zero, duhamelIntegral_zero, add_zero]

/-- **Definition 5.1 (`\label{f2}`, `\eqref{f2}`)**:
$u \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$ is a mild solution to the nonlinear viscoelastic
damped wave Cauchy problem on $[0, T]$ if $u$ is a fixed point of the Duhamel integral operator
$N$. -/
def IsMildSolution (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (ε : ℝ)
    (u₀ u₁ : SpectralSobolevH hbi models 1)
    (u : EvolutionC1Space hbi models T) : Prop :=
  duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u = u

lemma isMildSolution_val_zero {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    {h : TauCeti.IsIrrepSkeleton models}
    {hn : 3 ≤ Module.finrank ℝ E} {p : ℝ} {hp1 : 1 < p}
    {hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)}
    {T : ℝ} {hT : 0 ≤ T} {ε : ℝ}
    {u₀ u₁ : SpectralSobolevH hbi models 1}
    {u : EvolutionC1Space hbi models T}
    (hu : IsMildSolution hbi h hn hp1 hp_top hT ε u₀ u₁ u) :
    u.val 0 = ε • u₀ := by
  rw [← hu, duhamelNonlinearOp_val_zero]

/-- A priori $X(T)$ energy bound (`\eqref{1}`) for the Duhamel operator $N u$. -/
theorem exists_norm_duhamelNonlinearOp_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {T : ℝ} (hT : 0 ≤ T) (ε : ℝ)
        (u₀ u₁ : SpectralSobolevH hbi models 1)
        (u : EvolutionC1Space hbi models T),
        let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
        ‖duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u‖ ≤
          D * (1 + T) * |ε| * (‖u₀‖ + ‖u₁‖) +
            D * T * ‖u‖ ^ p + D * ‖u.val 0‖ ^ p := by
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  have hCE_pos : 0 < CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1
  obtain ⟨CF, hCF_pos, hF_le⟩ := exists_norm_powerNonlinearity_le hbi h hn hp1 hp_top
  obtain ⟨CDF, hCDF_pos, hDF_le⟩ := exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top
  have hp_pos : 0 < p := by linarith
  let D₀ := max 3 (max (CE * CF) (CE * CDF))
  refine ⟨2 * D₀, by positivity, fun {T} hT ε u₀ u₁ u ↦ ?_⟩
  let := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
  let := EvolutionC1Space.normedSpace (hbi := hbi) h hT
  have hD3 : 3 ≤ D₀ := le_max_left _ _
  have hD_cf : CE * CF ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hD_cdf : CE * CDF ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  let F : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦ powerNonlinearity h hn hp1 hp_top (u.val s)
  let F' : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
    powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (u.deriv s)
  have hF'_cont : ContinuousOn F' (Set.Icc 0 T) :=
    continuousOn_powerNonlinearityDeriv h hn hp1 hp_top u
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := fun t ht ↦
    (hasDerivWithinAt_powerNonlinearity h hn hp1 hp_top u ht).continuousWithinAt
  have h_hom_le : ‖ε • homogeneousWaveCurve hbi h hT u₀ u₁‖ ≤
      (2 * D₀) * (1 + T) * |ε| * (‖u₀‖ + ‖u₁‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_homogeneousWaveCurve_le hbi h hT u₀ u₁
    have h3T : 3 + T ≤ (2 * D₀) * (1 + T) := by nlinarith
    calc |ε| * ‖homogeneousWaveCurve hbi h hT u₀ u₁‖
        ≤ |ε| * ((3 + T) * (‖u₀‖ + ‖u₁‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |ε| * (((2 * D₀) * (1 + T)) * (‖u₀‖ + ‖u₁‖)) := by gcongr
      _ = (2 * D₀) * (1 + T) * |ε| * (‖u₀‖ + ‖u₁‖) := by ring
  have h_term_le : ‖duhamelTermCurve hbi h hn hp1 hp_top hT u‖ ≤
      (2 * D₀) * T * ‖u‖ ^ p + (2 * D₀) * ‖u.val 0‖ ^ p := by
    rw [EvolutionC1Space.norm_def_of_normedAddCommGroup]
    refine EvolutionC1Space.normOfSkeleton_le_of_forall h hT fun t ht ↦ ?_
    dsimp only [duhamelTermCurve]
    simp only [ht, ↓reduceIte]
    have h_bF : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖‖F s‖‖ ≤ CF * ‖u‖ ^ p := by
      intro s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖F s‖ ≤ CF * ‖u.val s‖ ^ p := hF_le (u.val s)
        _ ≤ CF * ‖u‖ ^ p := by
            gcongr
            exact EvolutionC1Space.norm_val_le_normOfSkeleton h u hs_mem
    have h_int_F : ∫ s in (0 : ℝ)..t, ‖F s‖ ≤ T * (CF * ‖u‖ ^ p) := by
      calc ∫ s in (0 : ℝ)..t, ‖F s‖
          ≤ ‖∫ s in (0 : ℝ)..t, ‖F s‖‖ := le_abs_self _
        _ ≤ (CF * ‖u‖ ^ p) * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const h_bF
        _ ≤ (CF * ‖u‖ ^ p) * T := by
            rw [sub_zero, abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = T * (CF * ‖u‖ ^ p) := by ring
    have h_bF' : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖‖F' s‖‖ ≤ CDF * ‖u‖ ^ p := by
      intro s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖F' s‖ ≤ CDF * ‖u.val s‖ ^ (p - 1) * ‖u.deriv s‖ :=
            hDF_le (u.val s) (u.deriv s)
        _ ≤ CDF * ‖u‖ ^ (p - 1) * ‖u‖ := by
            gcongr
            · exact EvolutionC1Space.norm_val_le_normOfSkeleton h u hs_mem
            · exact EvolutionC1Space.norm_deriv_le_normOfSkeleton h u hs_mem
        _ = CDF * (‖u‖ ^ (p - 1) * ‖u‖) := by ring
        _ = CDF * ‖u‖ ^ p := by
            congr 1
            conv_lhs => rhs; rw [← Real.rpow_one ‖u‖]
            rw [← Real.rpow_add_of_nonneg (norm_nonneg u) (by linarith) zero_le_one]
            ring_nf
    have h_int_F' : ∫ s in (0 : ℝ)..t, ‖F' s‖ ≤ T * (CDF * ‖u‖ ^ p) := by
      calc ∫ s in (0 : ℝ)..t, ‖F' s‖
          ≤ ‖∫ s in (0 : ℝ)..t, ‖F' s‖‖ := le_abs_self _
        _ ≤ (CDF * ‖u‖ ^ p) * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const h_bF'
        _ ≤ (CDF * ‖u‖ ^ p) * T := by
            rw [sub_zero, abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = T * (CDF * ‖u‖ ^ p) := by ring
    have h1 := norm_duhamelIntegral_le hbi h hF_cont ht
    have h2 := norm_duhamelIntegral_le hbi h hF'_cont ht
    have h3 : ‖wavePropOneSobolev hbi h (max t 0) (le_max_right t 0) (F 0)‖ ≤
        CE * (CF * ‖u.val 0‖ ^ p) := by
      calc ‖wavePropOneSobolev hbi h (max t 0) (le_max_right t 0) (F 0)‖
          ≤ ‖wavePropOneSobolev hbi h (max t 0) (le_max_right t 0)‖ * ‖F 0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ CE * (CF * ‖u.val 0‖ ^ p) :=
            mul_le_mul (norm_wavePropOneSobolev_le hbi h _ _) (hF_le (u.val 0))
              (norm_nonneg _) hCE_pos.le
    calc ‖duhamelIntegral hbi h F t‖ +
          ‖wavePropOneSobolev hbi h (max t 0) (le_max_right t 0) (F 0) +
            duhamelIntegral hbi h F' t‖
        ≤ CE * (T * (CF * ‖u‖ ^ p)) +
            (CE * (CF * ‖u.val 0‖ ^ p) + CE * (T * (CDF * ‖u‖ ^ p))) := by
          have htri := norm_add_le
            (wavePropOneSobolev hbi h (max t 0) (le_max_right t 0) (F 0))
            (duhamelIntegral hbi h F' t)
          nlinarith [h1, h2, h3, h_int_F, h_int_F']
      _ = (CE * CF) * (T * ‖u‖ ^ p) + (CE * CDF) * (T * ‖u‖ ^ p) +
            (CE * CF) * ‖u.val 0‖ ^ p := by ring
      _ ≤ D₀ * (T * ‖u‖ ^ p) + D₀ * (T * ‖u‖ ^ p) + (2 * D₀) * ‖u.val 0‖ ^ p := by
            have : CE * CF ≤ 2 * D₀ := by linarith
            gcongr
      _ = (2 * D₀) * T * ‖u‖ ^ p + (2 * D₀) * ‖u.val 0‖ ^ p := by ring
  exact (norm_add_le _ _).trans (by linarith)

private lemma real_inner_two_abs_le (a b c d : ℝ) :
    |a * c + b * d| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  have hsq : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h1

private lemma norm_powerComplexDeriv_sub_segment {p : ℝ} (hp1 : 1 < p)
    {z₁ z₂ : ℂ} (w : ℂ) {M : ℝ} (_hM_pos : 0 < M)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      z₂ + (s : ℂ) * (z₁ - z₂) ≠ 0 ∧ ‖z₂ + (s : ℂ) * (z₁ - z₂)‖ ^ (p - 2) ≤ M) :
    ‖powerComplexDeriv p z₁ w - powerComplexDeriv p z₂ w‖ ≤
      p * (|p - 2| + 1) * M * ‖z₁ - z₂‖ * ‖w‖ := by
  have hp_pos : 0 < p := by linarith
  let h := z₁ - z₂
  let γ : ℝ → ℂ := fun s ↦ z₂ + (s : ℂ) * h
  let φ : ℝ → ℝ := fun s ↦
    p * ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2) * ((γ s).re * w.re + (γ s).im * w.im)
  have hφ_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, powerComplexDeriv p (γ s) w = (φ s : ℂ) := by
    intro s _
    dsimp only [φ]
    rw [powerComplexDeriv_def]
    congr 2
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      ← Real.rpow_natCast ‖γ s‖ 2, ← Real.rpow_mul (norm_nonneg (γ s))]
    push_cast; ring_nf
  have hγ_re : ∀ s : ℝ, (γ s).re = z₂.re + s * h.re := fun s ↦ by
    simp [γ]
  have hγ_im : ∀ s : ℝ, (γ s).im = z₂.im + s * h.im := fun s ↦ by
    simp [γ]
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : ℝ, HasDerivAt φ d s ∧ |d| ≤ p * (|p - 2| + 1) * M * ‖z₁ - z₂‖ * ‖w‖ := by
    intro s hs
    have hγ_nz : (γ s).re ^ 2 + (γ s).im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact (sq_pos_of_pos (norm_pos_iff.mpr (hseg s hs).1)).ne'
    have h_norm_sq : (γ s).re ^ 2 + (γ s).im ^ 2 = ‖γ s‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have h_w_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have h_h_sq : h.re ^ 2 + h.im ^ 2 = ‖h‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have hd_re : HasDerivAt (fun t ↦ (γ t).re) h.re s := by
      have : (fun t : ℝ ↦ (γ t).re) = fun t ↦ z₂.re + t * h.re := funext hγ_re
      rw [this]
      simpa using ((hasDerivAt_id s).mul_const h.re).const_add z₂.re
    have hd_im : HasDerivAt (fun t ↦ (γ t).im) h.im s := by
      have : (fun t : ℝ ↦ (γ t).im) = fun t ↦ z₂.im + t * h.im := funext hγ_im
      rw [this]
      simpa using ((hasDerivAt_id s).mul_const h.im).const_add z₂.im
    have hd_sq : HasDerivAt (fun t ↦ (γ t).re ^ 2 + (γ t).im ^ 2)
        (2 * ((γ s).re * h.re + (γ s).im * h.im)) s := by
      convert (hd_re.pow 2).add (hd_im.pow 2) using 1
      ring
    have hd_rpow : HasDerivAt (fun t ↦ ((γ t).re ^ 2 + (γ t).im ^ 2) ^ ((p - 2) / 2))
        (((p - 2) / 2) * ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2 - 1) *
          (2 * ((γ s).re * h.re + (γ s).im * h.im))) s := by
      convert hd_sq.rpow_const (Or.inl hγ_nz) using 1
      ring
    have hd_lin : HasDerivAt (fun t ↦ (γ t).re * w.re + (γ t).im * w.im)
        (h.re * w.re + h.im * w.im) s := by
      convert (hd_re.mul_const w.re).add (hd_im.mul_const w.im) using 1
    let d := p * ((((p - 2) / 2) * ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2 - 1) *
      (2 * ((γ s).re * h.re + (γ s).im * h.im))) * ((γ s).re * w.re + (γ s).im * w.im) +
      ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2) * (h.re * w.re + h.im * w.im))
    refine ⟨d, ?_, ?_⟩
    · convert ((hd_rpow.mul hd_lin).const_mul p) using 1
      ext y
      simp [φ, mul_assoc]
    · have h_cs1 : |(γ s).re * h.re + (γ s).im * h.im| ≤ ‖γ s‖ * ‖h‖ := by
        have := real_inner_two_abs_le (γ s).re (γ s).im h.re h.im
        rwa [h_norm_sq, h_h_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
      have h_cs2 : |(γ s).re * w.re + (γ s).im * w.im| ≤ ‖γ s‖ * ‖w‖ := by
        have := real_inner_two_abs_le (γ s).re (γ s).im w.re w.im
        rwa [h_norm_sq, h_w_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
      have h_cs3 : |h.re * w.re + h.im * w.im| ≤ ‖h‖ * ‖w‖ := by
        have := real_inner_two_abs_le h.re h.im w.re w.im
        rwa [h_h_sq, h_w_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
      have h_pow1 : ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2) = ‖γ s‖ ^ (p - 2) := by
        rw [h_norm_sq, ← Real.rpow_natCast ‖γ s‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        push_cast; ring_nf
      have h_pow2 : ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2 - 1) = ‖γ s‖ ^ (p - 4) := by
        rw [h_norm_sq, ← Real.rpow_natCast ‖γ s‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        push_cast; ring_nf
      have h_pow_id : ‖γ s‖ ^ (p - 4) * (‖γ s‖ * ‖h‖) * (‖γ s‖ * ‖w‖) =
          ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by
        have hγ_pos : 0 < ‖γ s‖ := norm_pos_iff.mpr (hseg s hs).1
        have hsplit : ‖γ s‖ ^ (p - 4) * ‖γ s‖ * ‖γ s‖ = ‖γ s‖ ^ (p - 2) := by
          conv_lhs => lhs; rhs; rw [← Real.rpow_one ‖γ s‖]
          conv_lhs => rhs; rw [← Real.rpow_one ‖γ s‖]
          rw [← Real.rpow_add hγ_pos, ← Real.rpow_add hγ_pos]
          ring_nf
        calc ‖γ s‖ ^ (p - 4) * (‖γ s‖ * ‖h‖) * (‖γ s‖ * ‖w‖)
            = (‖γ s‖ ^ (p - 4) * ‖γ s‖ * ‖γ s‖) * ‖h‖ * ‖w‖ := by ring
          _ = ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by rw [hsplit]
      have hd_rew : d = p * ((p - 2) * ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2 - 1) *
          ((γ s).re * h.re + (γ s).im * h.im) * ((γ s).re * w.re + (γ s).im * w.im) +
          ((γ s).re ^ 2 + (γ s).im ^ 2) ^ ((p - 2) / 2) * (h.re * w.re + h.im * w.im)) := by
        dsimp only [d]; ring
      rw [hd_rew, abs_mul, abs_of_pos hp_pos, h_pow1, h_pow2]
      have h_term1 : |(p - 2) * ‖γ s‖ ^ (p - 4) *
          ((γ s).re * h.re + (γ s).im * h.im) * ((γ s).re * w.re + (γ s).im * w.im)| ≤
          |p - 2| * ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        calc |p - 2| * ‖γ s‖ ^ (p - 4) * |(γ s).re * h.re + (γ s).im * h.im| *
              |(γ s).re * w.re + (γ s).im * w.im|
            ≤ |p - 2| * ‖γ s‖ ^ (p - 4) * (‖γ s‖ * ‖h‖) * (‖γ s‖ * ‖w‖) := by gcongr
          _ = |p - 2| * (‖γ s‖ ^ (p - 4) * (‖γ s‖ * ‖h‖) * (‖γ s‖ * ‖w‖)) := by ring
          _ = |p - 2| * ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by rw [h_pow_id]; ring
      have h_term2 : |‖γ s‖ ^ (p - 2) * (h.re * w.re + h.im * w.im)| ≤
          ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        calc ‖γ s‖ ^ (p - 2) * |h.re * w.re + h.im * w.im|
            ≤ ‖γ s‖ ^ (p - 2) * (‖h‖ * ‖w‖) := by gcongr
          _ = ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by ring
      have h_sum_le : |(p - 2) * ‖γ s‖ ^ (p - 4) *
            ((γ s).re * h.re + (γ s).im * h.im) * ((γ s).re * w.re + (γ s).im * w.im) +
            ‖γ s‖ ^ (p - 2) * (h.re * w.re + h.im * w.im)| ≤
          (|p - 2| + 1) * M * ‖h‖ * ‖w‖ := by
        have hM_s := (hseg s hs).2
        calc |(p - 2) * ‖γ s‖ ^ (p - 4) *
              ((γ s).re * h.re + (γ s).im * h.im) * ((γ s).re * w.re + (γ s).im * w.im) +
              ‖γ s‖ ^ (p - 2) * (h.re * w.re + h.im * w.im)|
            ≤ |(p - 2) * ‖γ s‖ ^ (p - 4) *
                ((γ s).re * h.re + (γ s).im * h.im) * ((γ s).re * w.re + (γ s).im * w.im)| +
              |‖γ s‖ ^ (p - 2) * (h.re * w.re + h.im * w.im)| := abs_add_le _ _
          _ ≤ |p - 2| * ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ + ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ :=
              add_le_add h_term1 h_term2
          _ = (|p - 2| + 1) * ‖γ s‖ ^ (p - 2) * ‖h‖ * ‖w‖ := by ring
          _ ≤ (|p - 2| + 1) * M * ‖h‖ * ‖w‖ := by gcongr
      calc p * |(p - 2) * ‖γ s‖ ^ (p - 4) *
            ((γ s).re * h.re + (γ s).im * h.im) * ((γ s).re * w.re + (γ s).im * w.im) +
            ‖γ s‖ ^ (p - 2) * (h.re * w.re + h.im * w.im)|
          ≤ p * ((|p - 2| + 1) * M * ‖h‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left h_sum_le hp_pos.le
        _ = p * (|p - 2| + 1) * M * ‖z₁ - z₂‖ * ‖w‖ := by dsimp only [h]; ring
  choose φ' hφ'_deriv hφ'_bound using fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ hφ_deriv s hs
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun s hs ↦
    (hφ'_deriv s hs).continuousAt.continuousWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f := φ) (f' := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then φ' s hs else 0)
    (C := p * (|p - 2| + 1) * M * ‖z₁ - z₂‖ * ‖w‖)
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte]
      exact (hφ'_deriv s hs).hasDerivWithinAt)
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte, Real.norm_eq_abs]
      exact hφ'_bound s hs)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = z₁ := by simp [γ, h]
  have hγ0 : γ 0 = z₂ := by simp [γ]
  calc ‖powerComplexDeriv p z₁ w - powerComplexDeriv p z₂ w‖
      = ‖powerComplexDeriv p (γ 1) w - powerComplexDeriv p (γ 0) w‖ := by rw [hγ1, hγ0]
    _ = ‖(φ 1 : ℂ) - (φ 0 : ℂ)‖ := by
        rw [hφ_eq 1 ⟨zero_le_one, le_rfl⟩, hφ_eq 0 ⟨le_rfl, zero_le_one⟩]
    _ = |φ 1 - φ 0| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ p * (|p - 2| + 1) * M * ‖z₁ - z₂‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using hmvt

private lemma norm_powerComplexDeriv_sub_left_subquad {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (z₁ z₂ w : ℂ) :
    ‖powerComplexDeriv p z₁ w - powerComplexDeriv p z₂ w‖ ≤
      p * 2 ^ p * ‖z₁ - z₂‖ ^ (p - 1) * ‖w‖ := by
  by_cases h_eq : z₁ = z₂
  · subst h_eq
    simp only [sub_self, norm_zero]
    positivity
  have hp_pos : 0 < p := by linarith
  have h_symm : ∀ a b : ℂ, a ≠ b → ‖b‖ ≤ ‖a‖ →
      ‖powerComplexDeriv p a w - powerComplexDeriv p b w‖ ≤
        p * 2 ^ p * ‖a - b‖ ^ (p - 1) * ‖w‖ := by
    intro a b hab_ne hba
    by_cases hfar : (1 / 2 : ℝ) * ‖a‖ ≤ ‖a - b‖
    · have ha_le : ‖a‖ ≤ 2 * ‖a - b‖ := by linarith
      have hb_le : ‖b‖ ≤ 2 * ‖a - b‖ := by linarith
      have ha_pow : ‖a‖ ^ (p - 1) ≤ (2 * ‖a - b‖) ^ (p - 1) :=
        Real.rpow_le_rpow (norm_nonneg a) ha_le (by linarith)
      have hb_pow : ‖b‖ ^ (p - 1) ≤ (2 * ‖a - b‖) ^ (p - 1) :=
        Real.rpow_le_rpow (norm_nonneg b) hb_le (by linarith)
      have h2p_eq : 2 * (2 : ℝ) ^ (p - 1) = 2 ^ p := by
        conv_lhs => lhs; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add two_pos]; ring_nf
      calc ‖powerComplexDeriv p a w - powerComplexDeriv p b w‖
          ≤ ‖powerComplexDeriv p a w‖ + ‖powerComplexDeriv p b w‖ := norm_sub_le _ _
        _ ≤ p * ‖a‖ ^ (p - 1) * ‖w‖ + p * ‖b‖ ^ (p - 1) * ‖w‖ :=
            add_le_add (norm_powerComplexDeriv_le hp_pos.le a w)
              (norm_powerComplexDeriv_le hp_pos.le b w)
        _ ≤ p * (2 * ‖a - b‖) ^ (p - 1) * ‖w‖ + p * (2 * ‖a - b‖) ^ (p - 1) * ‖w‖ := by
            gcongr
        _ = p * (2 * 2 ^ (p - 1)) * ‖a - b‖ ^ (p - 1) * ‖w‖ := by
            rw [Real.mul_rpow zero_le_two (norm_nonneg _)]; ring
        _ = p * 2 ^ p * ‖a - b‖ ^ (p - 1) * ‖w‖ := by rw [h2p_eq]
    · push Not at hfar
      have hab_pos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab_ne
      have ha_pos : 0 < ‖a‖ := by linarith
      have hseg := norm_powerComplexDeriv_sub_segment hp1 (z₁ := a) (z₂ := b) w
        (M := ((1 / 2 : ℝ) * ‖a‖) ^ (p - 2)) (by positivity) (fun s hs ↦ by
          have hrew : b + (s : ℂ) * (a - b) = a - ((1 - s : ℝ) : ℂ) * (a - b) := by
            push_cast; ring
          have hnorm_ge : (1 / 2 : ℝ) * ‖a‖ < ‖b + (s : ℂ) * (a - b)‖ := by
            rw [hrew]
            have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
            have hle1 : ‖((1 - s : ℝ) : ℂ) * (a - b)‖ ≤ ‖a - b‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1s]
              nlinarith [hs.1, norm_nonneg (a - b)]
            have htri := norm_sub_norm_le a (((1 - s : ℝ) : ℂ) * (a - b))
            linarith
          refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge.le (by linarith))
      have hM_le : ((1 / 2 : ℝ) * ‖a‖) ^ (p - 2) * ‖a - b‖ ≤ ‖a - b‖ ^ (p - 1) := by
        calc ((1 / 2 : ℝ) * ‖a‖) ^ (p - 2) * ‖a - b‖
            ≤ ‖a - b‖ ^ (p - 2) * ‖a - b‖ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hab_pos hfar.le (by linarith)) hab_pos.le
          _ = ‖a - b‖ ^ (p - 1) := by
              conv_lhs => rhs; rw [← Real.rpow_one ‖a - b‖]
              rw [← Real.rpow_add hab_pos]; ring_nf
      have h_const : |p - 2| + 1 ≤ 2 ^ p := by
        have h1 : |p - 2| + 1 = 3 - p := by rw [abs_of_neg (by linarith)]; ring
        have h2 : (2 : ℝ) ≤ 2 ^ p := by
          conv_lhs => rw [← Real.rpow_one 2]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two hp1.le
        linarith
      calc ‖powerComplexDeriv p a w - powerComplexDeriv p b w‖
          ≤ p * (|p - 2| + 1) * ((1 / 2 : ℝ) * ‖a‖) ^ (p - 2) * ‖a - b‖ * ‖w‖ := hseg
        _ = p * (|p - 2| + 1) * (((1 / 2 : ℝ) * ‖a‖) ^ (p - 2) * ‖a - b‖) * ‖w‖ := by ring
        _ ≤ p * 2 ^ p * ‖a - b‖ ^ (p - 1) * ‖w‖ := by gcongr
  rcases le_total ‖z₂‖ ‖z₁‖ with hle | hle
  · exact h_symm z₁ z₂ h_eq hle
  · rw [norm_sub_rev, norm_sub_rev z₁ z₂]
    exact h_symm z₂ z₁ (Ne.symm h_eq) hle

private lemma norm_powerComplexDeriv_sub_left_superquad {p : ℝ} (hp2 : 2 ≤ p)
    (z₁ z₂ w : ℂ) :
    ‖powerComplexDeriv p z₁ w - powerComplexDeriv p z₂ w‖ ≤
      p * (p - 1) * 2 ^ (p - 2) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2)) * ‖z₁ - z₂‖ * ‖w‖ := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have h2p2 : (1 : ℝ) ≤ 2 ^ (p - 2) := Real.one_le_rpow one_le_two (by linarith)
  have hp1_ge1 : (1 : ℝ) ≤ p - 1 := by linarith
  by_cases h0 : ∃ s ∈ Set.Icc (0 : ℝ) 1, z₂ + (s : ℂ) * (z₁ - z₂) = 0
  · obtain ⟨s, hs, hs0⟩ := h0
    have hz2_eq : z₂ = -((s : ℝ) : ℂ) * (z₁ - z₂) := by
      have : z₂ + (s : ℂ) * (z₁ - z₂) - (s : ℂ) * (z₁ - z₂) = 0 - (s : ℂ) * (z₁ - z₂) :=
        congrArg (· - (s : ℂ) * (z₁ - z₂)) hs0
      simpa [sub_eq_add_neg, neg_mul] using this
    have hz1_eq : z₁ = ((1 - s : ℝ) : ℂ) * (z₁ - z₂) := by
      have : z₁ = (z₂ + (s : ℂ) * (z₁ - z₂)) + ((1 - s : ℝ) : ℂ) * (z₁ - z₂) := by
        push_cast; ring
      rw [hs0, zero_add] at this
      exact this
    have hz1_le : ‖z₁‖ ≤ ‖z₁ - z₂‖ := by
      conv_lhs => rw [hz1_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      nlinarith [hs.1, norm_nonneg (z₁ - z₂)]
    have hz2_le : ‖z₂‖ ≤ ‖z₁ - z₂‖ := by
      conv_lhs => rw [hz2_eq]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [hs.2, norm_nonneg (z₁ - z₂)]
    have hz1_pow : ‖z₁‖ ^ (p - 1) ≤ ‖z₁‖ ^ (p - 2) * ‖z₁ - z₂‖ := by
      calc ‖z₁‖ ^ (p - 1) = ‖z₁‖ ^ (p - 2) * ‖z₁‖ := by
            conv_rhs => rhs; rw [← Real.rpow_one ‖z₁‖]
            rw [← Real.rpow_add_of_nonneg (norm_nonneg z₁) (by linarith) zero_le_one]
            ring_nf
        _ ≤ ‖z₁‖ ^ (p - 2) * ‖z₁ - z₂‖ := by gcongr
    have hz2_pow : ‖z₂‖ ^ (p - 1) ≤ ‖z₂‖ ^ (p - 2) * ‖z₁ - z₂‖ := by
      calc ‖z₂‖ ^ (p - 1) = ‖z₂‖ ^ (p - 2) * ‖z₂‖ := by
            conv_rhs => rhs; rw [← Real.rpow_one ‖z₂‖]
            rw [← Real.rpow_add_of_nonneg (norm_nonneg z₂) (by linarith) zero_le_one]
            ring_nf
        _ ≤ ‖z₂‖ ^ (p - 2) * ‖z₁ - z₂‖ := by gcongr
    have h1_le : (1 : ℝ) ≤ (p - 1) * 2 ^ (p - 2) := by nlinarith
    calc ‖powerComplexDeriv p z₁ w - powerComplexDeriv p z₂ w‖
        ≤ ‖powerComplexDeriv p z₁ w‖ + ‖powerComplexDeriv p z₂ w‖ := norm_sub_le _ _
      _ ≤ p * ‖z₁‖ ^ (p - 1) * ‖w‖ + p * ‖z₂‖ ^ (p - 1) * ‖w‖ :=
          add_le_add (norm_powerComplexDeriv_le hp_pos.le z₁ w)
            (norm_powerComplexDeriv_le hp_pos.le z₂ w)
      _ ≤ p * (‖z₁‖ ^ (p - 2) * ‖z₁ - z₂‖) * ‖w‖ +
            p * (‖z₂‖ ^ (p - 2) * ‖z₁ - z₂‖) * ‖w‖ := by gcongr
      _ = p * 1 * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2)) * ‖z₁ - z₂‖ * ‖w‖ := by ring
      _ ≤ p * ((p - 1) * 2 ^ (p - 2)) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2)) * ‖z₁ - z₂‖ * ‖w‖ := by
          gcongr
      _ = p * (p - 1) * 2 ^ (p - 2) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2)) * ‖z₁ - z₂‖ * ‖w‖ := by ring
  · push Not at h0
    let M := 2 ^ (p - 2) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2))
    have hM_pos : 0 < M := by
      have hz_pos : 0 < ‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2) := by
        rcases eq_or_lt_of_le hp2 with rfl | hp_gt2
        · simp
        · by_cases hz1 : z₁ = 0
          · have hz2_ne : z₂ ≠ 0 := by
              intro hz2
              exact h0 0 ⟨le_rfl, zero_le_one⟩ (by simp [hz2])
            have : 0 < ‖z₂‖ ^ (p - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz2_ne) _
            linarith [Real.rpow_nonneg (norm_nonneg z₁) (p - 2)]
          · have : 0 < ‖z₁‖ ^ (p - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz1) _
            linarith [Real.rpow_nonneg (norm_nonneg z₂) (p - 2)]
      positivity
    have hseg := norm_powerComplexDeriv_sub_segment hp1 (z₁ := z₁) (z₂ := z₂) w hM_pos
      (fun s hs ↦ by
        refine ⟨h0 s hs, ?_⟩
        have hrew : z₂ + (s : ℂ) * (z₁ - z₂) =
            ((1 - s : ℝ) : ℂ) * z₂ + (s : ℂ) * z₁ := by
          push_cast; ring
        have hnorm_le : ‖z₂ + (s : ℂ) * (z₁ - z₂)‖ ≤ ‖z₁‖ + ‖z₂‖ := by
          rw [hrew]
          calc ‖((1 - s : ℝ) : ℂ) * z₂ + (s : ℂ) * z₁‖
              ≤ ‖((1 - s : ℝ) : ℂ) * z₂‖ + ‖(s : ℂ) * z₁‖ := norm_add_le _ _
            _ = (1 - s) * ‖z₂‖ + s * ‖z₁‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (sub_nonneg.mpr hs.2), Real.norm_of_nonneg hs.1]
            _ ≤ 1 * ‖z₂‖ + 1 * ‖z₁‖ := by
                gcongr
                · linarith [hs.1]
                · exact hs.2
            _ = ‖z₁‖ + ‖z₂‖ := by ring
        calc ‖z₂ + (s : ℂ) * (z₁ - z₂)‖ ^ (p - 2)
            ≤ (‖z₁‖ + ‖z₂‖) ^ (p - 2) :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)
          _ ≤ (2 * max ‖z₁‖ ‖z₂‖) ^ (p - 2) := by
              gcongr
              linarith [le_max_left ‖z₁‖ ‖z₂‖, le_max_right ‖z₁‖ ‖z₂‖]
          _ = 2 ^ (p - 2) * (max ‖z₁‖ ‖z₂‖) ^ (p - 2) :=
              Real.mul_rpow zero_le_two (le_trans (norm_nonneg z₁) (le_max_left _ _))
          _ ≤ 2 ^ (p - 2) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2)) := by
              gcongr
              rcases le_total ‖z₁‖ ‖z₂‖ with h12 | h12
              · rw [max_eq_right h12]
                linarith [Real.rpow_nonneg (norm_nonneg z₁) (p - 2)]
              · rw [max_eq_left h12]
                linarith [Real.rpow_nonneg (norm_nonneg z₂) (p - 2)])
    have habs : |p - 2| + 1 = p - 1 := by rw [abs_of_nonneg (by linarith)]; ring
    rw [habs] at hseg
    dsimp only [M] at hseg
    calc ‖powerComplexDeriv p z₁ w - powerComplexDeriv p z₂ w‖
        ≤ p * (p - 1) * (2 ^ (p - 2) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2))) * ‖z₁ - z₂‖ * ‖w‖ :=
          hseg
      _ = p * (p - 1) * 2 ^ (p - 2) * (‖z₁‖ ^ (p - 2) + ‖z₂‖ ^ (p - 2)) * ‖z₁ - z₂‖ * ‖w‖ := by
          ring

private lemma memLp_norm_rpow_of_memLp_two_mul {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {w : G → ℂ} (hw : MemLp w (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)) :
    MemLp (fun x : G ↦ ‖w x‖ ^ r) (ENNReal.ofReal (2 * p / r)) (TauCeti.haarProb G) := by
  have hq_pos : 0 < 2 * p / r := by positivity
  have hmeas : AEStronglyMeasurable (fun x : G ↦ ‖w x‖ ^ r) (TauCeti.haarProb G) :=
    (Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable hw.aestronglyMeasurable.norm
  have hint := hw.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by positivity)] at hint
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hq_pos).ne'
    ENNReal.ofReal_ne_top).mp (hint.congr (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal hq_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  congr 1; field_simp [hr.ne']

theorem exists_norm_powerNonlinearityDeriv_sub_left_subquad
    (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ CD1 : ℝ, 0 < CD1 ∧
      ∀ f g w : SpectralSobolevH hbi models 1,
        ‖powerNonlinearityDeriv h hn hp1 hp_top f w -
          powerNonlinearityDeriv h hn hp1 hp_top g w‖ ≤
          CD1 * ‖f - g‖ ^ (p - 1) * ‖w‖ := by
  have hp_pos : 0 < p := by linarith
  have h2p_ge : 2 ≤ 2 * p := by linarith
  have h2p_top : 2 * p ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by
    calc 2 * p ≤ 2 * ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hp_top zero_le_two
      _ = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by ring
  obtain ⟨CGN, hCGN_pos, hGN⟩ := gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top
  obtain ⟨hθ0, hθ1⟩ := gagliardoExponent_mem_Icc hn h2p_ge h2p_top
  have h_2p_le : ∀ u : SpectralSobolevH hbi models 1,
      MemLp (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G) ∧
      ∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G ≤ (CGN * ‖u‖) ^ (2 * p) := by
    intro u
    obtain ⟨hmem, h_lq⟩ := hGN u
    have h_l2_le : ‖u.val‖ ≤ ‖u‖ := by
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      linarith [spectralHomogeneousNorm_nonneg hbi models 1 u.val]
    have h_rhs :
        (eLpNorm (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal ≤
          CGN * ‖u‖ := by
      calc (eLpNorm (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal
          ≤ CGN * ‖u‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
              ‖u.val‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := h_lq
        _ ≤ CGN * ‖u‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
              ‖u‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := by gcongr
        _ = CGN * ‖u‖ := by
            rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg u) hθ0 (by linarith),
              add_sub_cancel, Real.rpow_one]
    have hnorm_eq :
        (eLpNorm (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal =
          (∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p)) := by
      rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _),
        ENNReal.toReal_ofReal (by positivity), one_div]
    rw [hnorm_eq] at h_rhs
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _) h_rhs (by positivity : (0 : ℝ) ≤ 2 * p)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel (by positivity), Real.rpow_one] at hrpow
    exact ⟨hmem, hrpow⟩
  refine ⟨p * 2 ^ p * CGN ^ p, by positivity, fun f g w ↦ ?_⟩
  obtain ⟨hfg_mem, hfg_2p⟩ := h_2p_le (f - g)
  obtain ⟨hw_mem, hw_2p⟩ := h_2p_le w
  let q := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp1)
  have h_conj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [q]
    field_simp [sub_ne_zero.mpr hp1.ne']; ring
  have h_mem_w2 : MemLp (fun x : G ↦ ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ))
      (ENNReal.ofReal p) (TauCeti.haarProb G) := by
    have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos zero_lt_two hw_mem
    rwa [show 2 * p / 2 = p by ring] at h1
  have h_mem_fg2 : MemLp (fun x : G ↦ ‖((f - g).val : G → ℂ) x‖ ^ (2 * (p - 1)))
      (ENNReal.ofReal q) (TauCeti.haarProb G) := by
    have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos (by positivity : 0 < 2 * (p - 1)) hfg_mem
    have hq_eq : 2 * p / (2 * (p - 1)) = q := by
      dsimp only [q]; field_simp [sub_ne_zero.mpr hp1.ne']
    rwa [hq_eq] at h1
  have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h_conj
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    h_mem_w2 h_mem_fg2
  have h_int_w2 : ∫ x, (‖(w.val : G → ℂ) x‖ ^ (2 : ℝ)) ^ p ∂TauCeti.haarProb G =
      ∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (norm_nonneg _)]
  have h_int_fg2 : ∫ x, (‖((f - g).val : G → ℂ) x‖ ^ (2 * (p - 1))) ^ q ∂TauCeti.haarProb G =
      ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; dsimp only [q]; field_simp [sub_ne_zero.mpr hp1.ne']
  rw [h_int_w2, h_int_fg2] at h_holder
  let d := powerNonlinearityDeriv h hn hp1 hp_top f w -
    powerNonlinearityDeriv h hn hp1 hp_top g w
  have hnorm_sq : ‖d‖ ^ 2 = ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G := by
    rw [Lp.norm_def, (Lp.memLp d).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    norm_num
  have h_pt : ∀ᵐ x ∂TauCeti.haarProb G,
      ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ≤
        (p * 2 ^ p) ^ 2 * (‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
          ‖((f - g).val : G → ℂ) x‖ ^ (2 * (p - 1))) := by
    filter_upwards [Lp.coeFn_sub (powerNonlinearityDeriv h hn hp1 hp_top f w)
        (powerNonlinearityDeriv h hn hp1 hp_top g w),
      powerNonlinearityDeriv_coeFn h hn hp1 hp_top f w,
      powerNonlinearityDeriv_coeFn h hn hp1 hp_top g w,
      Lp.coeFn_sub f.val g.val] with x h1 h2 h3 h4
    dsimp only [d]
    rw [h1, Pi.sub_apply, h2, h3, Real.rpow_two, Real.rpow_two]
    have hv : ((f - g).val : G → ℂ) x = (f.val : G → ℂ) x - (g.val : G → ℂ) x := by
      have : (f - g).val = f.val - g.val := rfl
      rw [this, h4, Pi.sub_apply]
    rw [hv]
    have hpt1 := norm_powerComplexDeriv_sub_left_subquad hp1 hp2
      ((f.val : G → ℂ) x) ((g.val : G → ℂ) x) ((w.val : G → ℂ) x)
    have hpt2 := pow_le_pow_left₀ (norm_nonneg _) hpt1 2
    have hrpow_sq : (‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ (p - 1)) ^ 2 =
        ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ (2 * (p - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      push_cast; rw [mul_comm (p - 1) 2]
    calc ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x) -
          powerComplexDeriv p ((g.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ^ 2
        ≤ (p * 2 ^ p * ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ (p - 1) *
            ‖(w.val : G → ℂ) x‖) ^ 2 := hpt2
      _ = (p * 2 ^ p) ^ 2 * (‖(w.val : G → ℂ) x‖ ^ 2 *
            (‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ (p - 1)) ^ 2) := by ring
      _ = (p * 2 ^ p) ^ 2 * (‖(w.val : G → ℂ) x‖ ^ 2 *
            ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ (2 * (p - 1))) := by rw [hrpow_sq]
  have h_lhs_int : Integrable (fun x : G ↦ ‖(d : G → ℂ) x‖ ^ (2 : ℝ)) (TauCeti.haarProb G) := by
    simpa [ENNReal.toReal_ofNat] using
      (Lp.memLp d).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h_rhs_int : Integrable (fun x : G ↦
      (p * 2 ^ p) ^ 2 * (‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
        ‖((f - g).val : G → ℂ) x‖ ^ (2 * (p - 1)))) (TauCeti.haarProb G) := by
    have : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 := by
      refine ⟨?_⟩
      rw [inv_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
        h_conj.inv_add_inv_eq_one]
    exact (h_mem_w2.integrable_mul h_mem_fg2).const_mul _
  have h_int_mono : ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G ≤
      (p * 2 ^ p) ^ 2 * ∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
        ‖((f - g).val : G → ℂ) x‖ ^ (2 * (p - 1)) ∂TauCeti.haarProb G := by
    rw [← integral_const_mul]
    exact integral_mono_ae h_lhs_int h_rhs_int h_pt
  have h_w_term : (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / p) ≤
      (CGN * ‖w‖) ^ 2 := by
    calc (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / p)
        ≤ ((CGN * ‖w‖) ^ (2 * p)) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hw_2p (one_div_nonneg.mpr hp_pos.le)
      _ = (CGN * ‖w‖) ^ 2 := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast (CGN * ‖w‖) 2]
          congr 1; push_cast; field_simp [hp_pos.ne']
  have h_fg_term : (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / q) ≤
      (CGN * ‖f - g‖) ^ (2 * (p - 1)) := by
    calc (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / q)
        ≤ ((CGN * ‖f - g‖) ^ (2 * p)) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hfg_2p (one_div_nonneg.mpr hq_pos.le)
      _ = (CGN * ‖f - g‖) ^ (2 * (p - 1)) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1; dsimp only [q]; field_simp [hp_pos.ne', sub_ne_zero.mpr hp1.ne']
  have h_cgn_p : CGN ^ 2 * CGN ^ (2 * (p - 1)) = (CGN ^ p) ^ 2 := by
    rw [← Real.rpow_natCast CGN 2, ← Real.rpow_add hCGN_pos, ← Real.rpow_natCast (CGN ^ p) 2,
      ← Real.rpow_mul hCGN_pos.le]
    push_cast; congr 1; ring
  have h_sq_le : ‖d‖ ^ 2 ≤ (p * 2 ^ p * CGN ^ p * ‖f - g‖ ^ (p - 1) * ‖w‖) ^ 2 := by
    rw [hnorm_sq]
    calc ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G
        ≤ (p * 2 ^ p) ^ 2 * ∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
            ‖((f - g).val : G → ℂ) x‖ ^ (2 * (p - 1)) ∂TauCeti.haarProb G := h_int_mono
      _ ≤ (p * 2 ^ p) ^ 2 *
            ((∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / p) *
             (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left h_holder (by positivity)
      _ ≤ (p * 2 ^ p) ^ 2 * ((CGN * ‖w‖) ^ 2 * (CGN * ‖f - g‖) ^ (2 * (p - 1))) := by
          gcongr
      _ = (p * 2 ^ p) ^ 2 * (CGN ^ 2 * CGN ^ (2 * (p - 1))) *
            (‖f - g‖ ^ (p - 1)) ^ 2 * ‖w‖ ^ 2 := by
          rw [Real.mul_rpow hCGN_pos.le (norm_nonneg (f - g)),
            ← Real.rpow_natCast (‖f - g‖ ^ (p - 1)) 2,
            ← Real.rpow_mul (norm_nonneg (f - g))]
          push_cast; rw [mul_comm (p - 1) 2]; ring
      _ = (p * 2 ^ p * CGN ^ p * ‖f - g‖ ^ (p - 1) * ‖w‖) ^ 2 := by
          rw [h_cgn_p]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h_sq_le

theorem exists_norm_powerNonlinearityDeriv_sub_left_superquad
    (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp2 : 2 ≤ p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ CD2 : ℝ, 0 < CD2 ∧
      ∀ f g w : SpectralSobolevH hbi models 1,
        ‖powerNonlinearityDeriv h hn (by linarith) hp_top f w -
          powerNonlinearityDeriv h hn (by linarith) hp_top g w‖ ≤
          CD2 * ‖f - g‖ * (‖f‖ ^ (p - 2) + ‖g‖ ^ (p - 2)) * ‖w‖ := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have h2p_ge : 2 ≤ 2 * p := by linarith
  have h2p_top : 2 * p ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by
    calc 2 * p ≤ 2 * ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hp_top zero_le_two
      _ = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by ring
  obtain ⟨CGN, hCGN_pos, hGN⟩ := gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top
  obtain ⟨hθ0, hθ1⟩ := gagliardoExponent_mem_Icc hn h2p_ge h2p_top
  have h_2p_le : ∀ u : SpectralSobolevH hbi models 1,
      MemLp (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G) ∧
      ∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G ≤ (CGN * ‖u‖) ^ (2 * p) := by
    intro u
    obtain ⟨hmem, h_lq⟩ := hGN u
    have h_l2_le : ‖u.val‖ ≤ ‖u‖ := by
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      linarith [spectralHomogeneousNorm_nonneg hbi models 1 u.val]
    have h_rhs :
        (eLpNorm (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal ≤
          CGN * ‖u‖ := by
      calc (eLpNorm (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal
          ≤ CGN * ‖u‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
              ‖u.val‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := h_lq
        _ ≤ CGN * ‖u‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
              ‖u‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := by gcongr
        _ = CGN * ‖u‖ := by
            rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg u) hθ0 (by linarith),
              add_sub_cancel, Real.rpow_one]
    have hnorm_eq :
        (eLpNorm (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal =
          (∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p)) := by
      rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _),
        ENNReal.toReal_ofReal (by positivity), one_div]
    rw [hnorm_eq] at h_rhs
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _) h_rhs (by positivity : (0 : ℝ) ≤ 2 * p)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel (by positivity), Real.rpow_one] at hrpow
    exact ⟨hmem, hrpow⟩
  let K₀ := p * (p - 1) * 2 ^ (p - 2)
  refine ⟨2 * K₀ * CGN ^ p, by positivity, fun f g w ↦ ?_⟩
  obtain ⟨hfg_mem, hfg_2p⟩ := h_2p_le (f - g)
  obtain ⟨hf_mem, hf_2p⟩ := h_2p_le f
  obtain ⟨hg_mem, hg_2p⟩ := h_2p_le g
  obtain ⟨hw_mem, hw_2p⟩ := h_2p_le w
  have h_triple : ∀ u : SpectralSobolevH hbi models 1,
      MemLp (u.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G) →
      ∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G ≤ (CGN * ‖u‖) ^ (2 * p) →
      Integrable (fun x : G ↦
        ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
          ‖(u.val : G → ℂ) x‖ ^ (2 * (p - 2))) (TauCeti.haarProb G) ∧
      ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
          ‖(u.val : G → ℂ) x‖ ^ (2 * (p - 2)) ∂TauCeti.haarProb G ≤
        (CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 * (CGN * ‖u‖) ^ (2 * (p - 2)) := by
    intro u hu_mem hu_2p
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt2
    · simp only [sub_self, mul_zero, Real.rpow_zero, mul_one]
      have h_conj2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
      have h_m1 : MemLp (fun x : G ↦ ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ))
          (ENNReal.ofReal 2) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul zero_lt_two zero_lt_two hfg_mem
        rwa [show 2 * (2 : ℝ) / 2 = 2 by norm_num] at h1
      have h_m2 : MemLp (fun x : G ↦ ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ))
          (ENNReal.ofReal 2) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul zero_lt_two zero_lt_two hw_mem
        rwa [show 2 * (2 : ℝ) / 2 = 2 by norm_num] at h1
      have : (ENNReal.ofReal 2).HolderTriple (ENNReal.ofReal 2) 1 := by
        refine ⟨?_⟩
        rw [inv_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_inv_of_pos zero_lt_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num
      refine ⟨h_m1.integrable_mul h_m2, ?_⟩
      have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h_conj2
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        h_m1 h_m2
      have hi1 : ∫ x, (‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ)) ^ (2 : ℝ) ∂TauCeti.haarProb G =
          ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * (2 : ℝ)) ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _)]
      have hi2 : ∫ x, (‖(w.val : G → ℂ) x‖ ^ (2 : ℝ)) ^ (2 : ℝ) ∂TauCeti.haarProb G =
          ∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * (2 : ℝ)) ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _)]
      rw [hi1, hi2] at hh
      have hb1 : (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * (2 : ℝ)) ∂TauCeti.haarProb G) ^
          (1 / (2 : ℝ)) ≤ (CGN * ‖f - g‖) ^ 2 := by
        calc (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * (2 : ℝ)) ∂TauCeti.haarProb G) ^ (1 / (2 : ℝ))
            ≤ ((CGN * ‖f - g‖) ^ (2 * (2 : ℝ))) ^ (1 / (2 : ℝ)) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                hfg_2p (by positivity)
          _ = (CGN * ‖f - g‖) ^ 2 := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
      have hb2 : (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * (2 : ℝ)) ∂TauCeti.haarProb G) ^
          (1 / (2 : ℝ)) ≤ (CGN * ‖w‖) ^ 2 := by
        calc (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * (2 : ℝ)) ∂TauCeti.haarProb G) ^ (1 / (2 : ℝ))
            ≤ ((CGN * ‖w‖) ^ (2 * (2 : ℝ))) ^ (1 / (2 : ℝ)) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                hw_2p (by positivity)
          _ = (CGN * ‖w‖) ^ 2 := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
      exact hh.trans (mul_le_mul hb1 hb2 (by positivity) (by positivity))
    · let r₁ := p / 2
      let r₂ := p / (p - 2)
      have hr₁_gt1 : 1 < r₁ := by dsimp only [r₁]; linarith
      have hr₂_pos : 0 < r₂ := div_pos hp_pos (sub_pos.mpr hp_gt2)
      have h_conj_r : r₁.HolderConjugate r₂ := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr₁_gt1, ?_⟩
        dsimp only [r₁, r₂]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt2).ne']; ring
      have h_m_fg_p : MemLp (fun x : G ↦ ‖((f - g).val : G → ℂ) x‖ ^ p)
          (ENNReal.ofReal 2) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos hp_pos hfg_mem
        rwa [show 2 * p / p = 2 by (field_simp [hp_pos.ne'])] at h1
      have h_m_w_p : MemLp (fun x : G ↦ ‖(w.val : G → ℂ) x‖ ^ p)
          (ENNReal.ofReal 2) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos hp_pos hw_mem
        rwa [show 2 * p / p = 2 by (field_simp [hp_pos.ne'])] at h1
      have h_cs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        h_m_fg_p h_m_w_p
      have hcs1 : ∫ x, (‖((f - g).val : G → ℂ) x‖ ^ p) ^ (2 : ℝ) ∂TauCeti.haarProb G =
          ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _), mul_comm p 2]
      have hcs2 : ∫ x, (‖(w.val : G → ℂ) x‖ ^ p) ^ (2 : ℝ) ∂TauCeti.haarProb G =
          ∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _), mul_comm p 2]
      rw [hcs1, hcs2] at h_cs
      have h_m_fg_2 : MemLp (fun x : G ↦ ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ))
          (ENNReal.ofReal p) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos zero_lt_two hfg_mem
        rwa [show 2 * p / 2 = p by ring] at h1
      have h_m_w_2 : MemLp (fun x : G ↦ ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ))
          (ENNReal.ofReal p) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos zero_lt_two hw_mem
        rwa [show 2 * p / 2 = p by ring] at h1
      have h_m_prod : MemLp (fun x : G ↦
          ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ))
          (ENNReal.ofReal r₁) (TauCeti.haarProb G) := by
        have : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r₁) := by
          refine ⟨?_⟩
          dsimp only [r₁]
          rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hp_pos.le)]
          congr 1; field_simp [hp_pos.ne']; ring
        exact h_m_fg_2.mul h_m_w_2
      have h_m_u : MemLp (fun x : G ↦ ‖(u.val : G → ℂ) x‖ ^ (2 * (p - 2)))
          (ENNReal.ofReal r₂) (TauCeti.haarProb G) := by
        have h1 := memLp_norm_rpow_of_memLp_two_mul hp_pos (by positivity : 0 < 2 * (p - 2)) hu_mem
        have hr2_eq : 2 * p / (2 * (p - 2)) = r₂ := by
          dsimp only [r₂]; field_simp [(sub_pos.mpr hp_gt2).ne']
        rwa [hr2_eq] at h1
      have : (ENNReal.ofReal r₁).HolderTriple (ENNReal.ofReal r₂) 1 := by
        refine ⟨?_⟩
        rw [inv_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_inv_of_pos hr₂_pos,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          h_conj_r.inv_add_inv_eq_one]
      refine ⟨h_m_prod.integrable_mul h_m_u, ?_⟩
      have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h_conj_r
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        h_m_prod h_m_u
      have hi_prod : ∫ x, (‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
          ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ)) ^ r₁ ∂TauCeti.haarProb G =
          ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ p * ‖(w.val : G → ℂ) x‖ ^ p ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
        congr 1 <;> (dsimp only [r₁]; ring_nf)
      have hi_u : ∫ x, (‖(u.val : G → ℂ) x‖ ^ (2 * (p - 2))) ^ r₂ ∂TauCeti.haarProb G =
          ∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _)]
        congr 1; dsimp only [r₂]; field_simp [(sub_pos.mpr hp_gt2).ne']
      rw [hi_prod, hi_u] at hh
      have hb_prod : (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ p * ‖(w.val : G → ℂ) x‖ ^ p
          ∂TauCeti.haarProb G) ^ (1 / r₁) ≤ (CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 := by
        have hcs_b : ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ p * ‖(w.val : G → ℂ) x‖ ^ p
            ∂TauCeti.haarProb G ≤ (CGN * ‖f - g‖) ^ p * (CGN * ‖w‖) ^ p := by
          have hb1 : (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^
              (1 / (2 : ℝ)) ≤ (CGN * ‖f - g‖) ^ p := by
            calc (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 : ℝ))
                ≤ ((CGN * ‖f - g‖) ^ (2 * p)) ^ (1 / (2 : ℝ)) :=
                  Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                    hfg_2p (by positivity)
              _ = (CGN * ‖f - g‖) ^ p := by
                  rw [← Real.rpow_mul (by positivity)]; congr 1; ring
          have hb2 : (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^
              (1 / (2 : ℝ)) ≤ (CGN * ‖w‖) ^ p := by
            calc (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 : ℝ))
                ≤ ((CGN * ‖w‖) ^ (2 * p)) ^ (1 / (2 : ℝ)) :=
                  Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                    hw_2p (by positivity)
              _ = (CGN * ‖w‖) ^ p := by
                  rw [← Real.rpow_mul (by positivity)]; congr 1; ring
          exact h_cs.trans (mul_le_mul hb1 hb2 (by positivity) (by positivity))
        calc (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ p * ‖(w.val : G → ℂ) x‖ ^ p
              ∂TauCeti.haarProb G) ^ (1 / r₁)
            ≤ ((CGN * ‖f - g‖) ^ p * (CGN * ‖w‖) ^ p) ^ (1 / r₁) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hcs_b (by positivity)
          _ = ((CGN * ‖f - g‖) ^ p) ^ (1 / r₁) * ((CGN * ‖w‖) ^ p) ^ (1 / r₁) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 := by
              rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast (CGN * ‖f - g‖) 2, ← Real.rpow_natCast (CGN * ‖w‖) 2]
              congr 1 <;> (congr 1; push_cast; dsimp only [r₁]; field_simp [hp_pos.ne'])
      have hb_u : (∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / r₂) ≤
          (CGN * ‖u‖) ^ (2 * (p - 2)) := by
        calc (∫ x, ‖(u.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / r₂)
            ≤ ((CGN * ‖u‖) ^ (2 * p)) ^ (1 / r₂) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                hu_2p (one_div_nonneg.mpr hr₂_pos.le)
          _ = (CGN * ‖u‖) ^ (2 * (p - 2)) := by
              rw [← Real.rpow_mul (by positivity)]
              congr 1; dsimp only [r₂]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt2).ne']
      exact hh.trans (mul_le_mul hb_prod hb_u (by positivity) (by positivity))
  obtain ⟨hint_f, hbound_f⟩ := h_triple f hf_mem hf_2p
  obtain ⟨hint_g, hbound_g⟩ := h_triple g hg_mem hg_2p
  let d := powerNonlinearityDeriv h hn hp1 hp_top f w -
    powerNonlinearityDeriv h hn hp1 hp_top g w
  have hnorm_sq : ‖d‖ ^ 2 = ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G := by
    rw [Lp.norm_def, (Lp.memLp d).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    norm_num
  have h_pt : ∀ᵐ x ∂TauCeti.haarProb G,
      ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ≤
        (2 * K₀ ^ 2) *
          (‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
            ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2)) +
           ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
            ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2))) := by
    filter_upwards [Lp.coeFn_sub (powerNonlinearityDeriv h hn hp1 hp_top f w)
        (powerNonlinearityDeriv h hn hp1 hp_top g w),
      powerNonlinearityDeriv_coeFn h hn hp1 hp_top f w,
      powerNonlinearityDeriv_coeFn h hn hp1 hp_top g w,
      Lp.coeFn_sub f.val g.val] with x h1 h2 h3 h4
    dsimp only [d]
    rw [h1, Pi.sub_apply, h2, h3, Real.rpow_two, Real.rpow_two, Real.rpow_two]
    have hv : ((f - g).val : G → ℂ) x = (f.val : G → ℂ) x - (g.val : G → ℂ) x := by
      have : (f - g).val = f.val - g.val := rfl
      rw [this, h4, Pi.sub_apply]
    rw [hv]
    have hpt1 := norm_powerComplexDeriv_sub_left_superquad hp2
      ((f.val : G → ℂ) x) ((g.val : G → ℂ) x) ((w.val : G → ℂ) x)
    have hpt2 := pow_le_pow_left₀ (norm_nonneg _) hpt1 2
    have ha2 : (‖(f.val : G → ℂ) x‖ ^ (p - 2)) ^ 2 = ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      push_cast; rw [mul_comm (p - 2) 2]
    have hb2 : (‖(g.val : G → ℂ) x‖ ^ (p - 2)) ^ 2 = ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      push_cast; rw [mul_comm (p - 2) 2]
    have hsq_ab : (‖(f.val : G → ℂ) x‖ ^ (p - 2) + ‖(g.val : G → ℂ) x‖ ^ (p - 2)) ^ 2 ≤
        2 * (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2))) := by
      nlinarith [sq_nonneg (‖(f.val : G → ℂ) x‖ ^ (p - 2) - ‖(g.val : G → ℂ) x‖ ^ (p - 2)),
        ha2, hb2]
    calc ‖powerComplexDeriv p ((f.val : G → ℂ) x) ((w.val : G → ℂ) x) -
          powerComplexDeriv p ((g.val : G → ℂ) x) ((w.val : G → ℂ) x)‖ ^ 2
        ≤ (K₀ * (‖(f.val : G → ℂ) x‖ ^ (p - 2) + ‖(g.val : G → ℂ) x‖ ^ (p - 2)) *
            ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ * ‖(w.val : G → ℂ) x‖) ^ 2 := hpt2
      _ = K₀ ^ 2 * ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ 2 * ‖(w.val : G → ℂ) x‖ ^ 2 *
            (‖(f.val : G → ℂ) x‖ ^ (p - 2) + ‖(g.val : G → ℂ) x‖ ^ (p - 2)) ^ 2 := by ring
      _ ≤ K₀ ^ 2 * ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ 2 * ‖(w.val : G → ℂ) x‖ ^ 2 *
            (2 * (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2)))) :=
          mul_le_mul_of_nonneg_left hsq_ab (by positivity)
      _ = (2 * K₀ ^ 2) *
            (‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ 2 * ‖(w.val : G → ℂ) x‖ ^ 2 *
              ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2)) +
             ‖(f.val : G → ℂ) x - (g.val : G → ℂ) x‖ ^ 2 * ‖(w.val : G → ℂ) x‖ ^ 2 *
              ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2))) := by ring
  have h_lhs_int : Integrable (fun x : G ↦ ‖(d : G → ℂ) x‖ ^ (2 : ℝ)) (TauCeti.haarProb G) := by
    simpa [ENNReal.toReal_ofNat] using
      (Lp.memLp d).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h_int_mono : ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G ≤
      (2 * K₀ ^ 2) * ((CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 *
        ((CGN * ‖f‖) ^ (2 * (p - 2)) + (CGN * ‖g‖) ^ (2 * (p - 2)))) := by
    calc ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G
        ≤ ∫ x, (2 * K₀ ^ 2) *
            (‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
              ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2)) +
             ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) *
              ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2))) ∂TauCeti.haarProb G :=
          integral_mono_ae h_lhs_int ((hint_f.add hint_g).const_mul _) h_pt
      _ = (2 * K₀ ^ 2) * ((∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
            ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 2))
            ∂TauCeti.haarProb G) +
          (∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
            ‖(w.val : G → ℂ) x‖ ^ (2 : ℝ) * ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 2))
            ∂TauCeti.haarProb G)) := by
          rw [integral_const_mul, integral_add hint_f hint_g]
      _ ≤ (2 * K₀ ^ 2) * ((CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 * (CGN * ‖f‖) ^ (2 * (p - 2)) +
            (CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 * (CGN * ‖g‖) ^ (2 * (p - 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add hbound_f hbound_g) (by positivity)
      _ = (2 * K₀ ^ 2) * ((CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 *
            ((CGN * ‖f‖) ^ (2 * (p - 2)) + (CGN * ‖g‖) ^ (2 * (p - 2)))) := by ring
  have hf_pow : (CGN * ‖f‖) ^ (2 * (p - 2)) = (CGN ^ (p - 2)) ^ 2 * (‖f‖ ^ (p - 2)) ^ 2 := by
    rw [Real.mul_rpow hCGN_pos.le (norm_nonneg f), ← Real.rpow_natCast (CGN ^ (p - 2)) 2,
      ← Real.rpow_natCast (‖f‖ ^ (p - 2)) 2, ← Real.rpow_mul hCGN_pos.le,
      ← Real.rpow_mul (norm_nonneg f)]
    push_cast; rw [mul_comm (p - 2) 2]
  have hg_pow : (CGN * ‖g‖) ^ (2 * (p - 2)) = (CGN ^ (p - 2)) ^ 2 * (‖g‖ ^ (p - 2)) ^ 2 := by
    rw [Real.mul_rpow hCGN_pos.le (norm_nonneg g), ← Real.rpow_natCast (CGN ^ (p - 2)) 2,
      ← Real.rpow_natCast (‖g‖ ^ (p - 2)) 2, ← Real.rpow_mul hCGN_pos.le,
      ← Real.rpow_mul (norm_nonneg g)]
    push_cast; rw [mul_comm (p - 2) 2]
  have h_sum_sq : (‖f‖ ^ (p - 2)) ^ 2 + (‖g‖ ^ (p - 2)) ^ 2 ≤
      (‖f‖ ^ (p - 2) + ‖g‖ ^ (p - 2)) ^ 2 := by
    nlinarith [Real.rpow_nonneg (norm_nonneg f) (p - 2), Real.rpow_nonneg (norm_nonneg g) (p - 2)]
  have h_cgn_p : CGN ^ 2 * CGN ^ 2 * (CGN ^ (p - 2)) ^ 2 = (CGN ^ p) ^ 2 := by
    rw [← Real.rpow_natCast CGN 2, ← Real.rpow_natCast (CGN ^ (p - 2)) 2,
      ← Real.rpow_mul hCGN_pos.le, ← Real.rpow_add hCGN_pos, ← Real.rpow_add hCGN_pos,
      ← Real.rpow_natCast (CGN ^ p) 2, ← Real.rpow_mul hCGN_pos.le]
    push_cast; congr 1; ring
  have h24 : (2 : ℝ) ≤ 4 := by norm_num
  have h_sq_le : ‖d‖ ^ 2 ≤
      (2 * K₀ * CGN ^ p * ‖f - g‖ * (‖f‖ ^ (p - 2) + ‖g‖ ^ (p - 2)) * ‖w‖) ^ 2 := by
    rw [hnorm_sq]
    calc ∫ x, ‖(d : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G
        ≤ (2 * K₀ ^ 2) * ((CGN * ‖f - g‖) ^ 2 * (CGN * ‖w‖) ^ 2 *
            ((CGN * ‖f‖) ^ (2 * (p - 2)) + (CGN * ‖g‖) ^ (2 * (p - 2)))) := h_int_mono
      _ = 2 * K₀ ^ 2 * (CGN ^ 2 * CGN ^ 2 * (CGN ^ (p - 2)) ^ 2) *
            ‖f - g‖ ^ 2 * ‖w‖ ^ 2 * ((‖f‖ ^ (p - 2)) ^ 2 + (‖g‖ ^ (p - 2)) ^ 2) := by
          rw [hf_pow, hg_pow]; ring
      _ ≤ 4 * K₀ ^ 2 * (CGN ^ p) ^ 2 * ‖f - g‖ ^ 2 * ‖w‖ ^ 2 *
            (‖f‖ ^ (p - 2) + ‖g‖ ^ (p - 2)) ^ 2 := by
          rw [h_cgn_p]
          gcongr
      _ = (2 * K₀ * CGN ^ p * ‖f - g‖ * (‖f‖ ^ (p - 2) + ‖g‖ ^ (p - 2)) * ‖w‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h_sq_le

end LocalWellPosedness

end Papers.arxiv_2207_06645
