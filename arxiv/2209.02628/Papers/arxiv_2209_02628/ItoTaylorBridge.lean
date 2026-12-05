module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
public import Papers.arxiv_2209_02628.ItoWeakForm
public import Papers.arxiv_2209_02628.FokkerPlanckIBP
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Itô-Taylor Partition Bridge and Generator Riemann-Sum Convergence

Product-measure measurability, $L^2$ drift and stochastic increment bounds, Itô isometry and
linear-drift partition identities, bilinear Cauchy-Schwarz aggregation, and dominated convergence of
time-grid generator Riemann sums supporting the multivariate Itô/Dynkin weak form in
`Papers.arxiv_2209_02628.FokkerPlanck`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.itoDiffusionIntegrand`: diffusion integrand
  $(\nabla\psi(X_s) \cdot \boldsymbol{\sigma}(X_s, s))_k$.
- `Papers.arxiv_2209_02628.measurable_coord`,
  `Papers.arxiv_2209_02628.measurable_coord_filtration`,
  `Papers.arxiv_2209_02628.abs_sum_integral_bilinear_le`: path measurability and bilinear
  Cauchy-Schwarz partition bound.
- `Papers.arxiv_2209_02628.integrable_generatorAction_prod`,
  `Papers.arxiv_2209_02628.memLp_driftIncrement`,
  `Papers.arxiv_2209_02628.sum_integral_sq_driftIncrement_le`,
  `Papers.arxiv_2209_02628.ae_sub_eq_drift_add_stoch`,
  `Papers.arxiv_2209_02628.sum_integral_sq_stochIncrement_le`,
  `Papers.arxiv_2209_02628.integral_quad_stochastic_eq`,
  `Papers.arxiv_2209_02628.integral_linear_drift_eq`, and
  `Papers.arxiv_2209_02628.tendsto_generator_riemann_sum`: SDE increment decomposition, Itô
  isometry evaluation, and convergence of generator Riemann sums.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped BigOperators NNReal ENNReal Matrix Topology InnerProductSpace

/-- Diffusion integrand $(\nabla\psi(X_s) \cdot \boldsymbol{\sigma}(X_s, s))_k =
\sum_{i=1}^d \partial_{x_i}\psi(X_s)\,\sigma_{ik}(X_s, s)$ for the $k$-th Brownian driver. -/
noncomputable def itoDiffusionIntegrand {d w : ℕ} {Ω : Type*}
    (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (X : Fin d → ℝ≥0 → Ω → ℝ)
    (k : Fin w) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin d, coordPartial i ψ (fun r ↦ X r s ω) * σ (fun r ↦ X r s ω) (s : ℝ) i k

lemma itoDiffusionIntegrand_def {d w : ℕ} {Ω : Type*}
    (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (X : Fin d → ℝ≥0 → Ω → ℝ) (k : Fin w) :
    itoDiffusionIntegrand σ ψ X k = fun s ω ↦
      ∑ i : Fin d, coordPartial i ψ (fun r ↦ X r s ω) * σ (fun r ↦ X r s ω) (s : ℝ) i k := by
  rfl

@[simp]
lemma itoDiffusionIntegrand_apply {d w : ℕ} {Ω : Type*}
    (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (X : Fin d → ℝ≥0 → Ω → ℝ) (k : Fin w) (s : ℝ≥0) (ω : Ω) :
    itoDiffusionIntegrand σ ψ X k s ω =
      ∑ i : Fin d, coordPartial i ψ (fun r ↦ X r s ω) * σ (fun r ↦ X r s ω) (s : ℝ) i k := by
  rfl

/-! ### 1. Product-Measure Integrability and Bilinear Partition Bounds -/

lemma measurable_coord {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {X : Fin d → ℝ≥0 → Ω → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i)) (t : ℝ≥0) :
    Measurable (fun ω i ↦ X i t ω) :=
  measurable_pi_iff.mpr fun i ↦ ((hX_adapt i).stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl

lemma measurable_coord_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {X : Fin d → ℝ≥0 → Ω → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i)) (t : ℝ≥0) :
    @Measurable Ω (Fin d → ℝ) (ℱ t) _ (fun ω i ↦ X i t ω) :=
  @measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) (ℱ t) _ _ |>.mpr fun i ↦
    ((hX_adapt i).stronglyAdapted t).measurable

private lemma memLp_real_of_comap_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {d w : ℕ} {X : Fin d → ℝ≥0 → Ω → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ} (i : Fin d) (k : Fin w) (u : ℝ≥0)
    (hσ : BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k)) :
    MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ σ (fun r ↦ X r s.toNNReal ω) s i k) 2
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P) := by
  have hcoe : MeasurePreserving ((↑) : ℝ≥0 → ℝ)
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).comap ((↑) : ℝ≥0 → ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) :=
    { measurable := NNReal.continuous_coe.measurable
      map_eq := by
        rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap]
        refine Measure.restrict_eq_self_of_ae_mem ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact ⟨⟨r, hr.1.le⟩, rfl⟩ }
  have htoNN : MeasurePreserving Real.toNNReal (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ)))
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    { measurable := measurable_real_toNNReal
      map_eq := by
        nth_rw 1 [← hcoe.map_eq]
        rw [Measure.map_map measurable_real_toNNReal NNReal.continuous_coe.measurable]
        simp only [Function.comp_def, Real.toNNReal_coe]
        exact Measure.map_id' }
  have hm := (hσ.memLp u).comp_measurePreserving (htoNN.prod (MeasurePreserving.id P))
  refine hm.ae_eq ?_
  have hae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P),
      q.1 ∈ Set.Ioc (0 : ℝ) (u : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine hae.mono fun ⟨r, ω⟩ hr ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, Function.uncurry_apply_pair,
    Real.coe_toNNReal r hr.1.le]

private lemma exists_unique_Ioc_partition {N : ℕ} (hN : 0 < N) {τ : ℕ → ℝ} (hτ : Monotone τ)
    {r : ℝ} (hr : r ∈ Set.Ioc (τ 0) (τ N)) :
    ∃ m ∈ Finset.range N, r ∈ Set.Ioc (τ m) (τ (m + 1)) ∧
      ∀ j ∈ Finset.range N, r ∈ Set.Ioc (τ j) (τ (j + 1)) → j = m := by
  have hex : ∃ m ∈ Finset.range N, r ∈ Set.Ioc (τ m) (τ (m + 1)) := by
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases hle : r ≤ τ n
      · rcases eq_or_ne n 0 with rfl | hn0
        · exact absurd hle (not_le_of_gt hr.1)
        · obtain ⟨m, hm, hrm⟩ := ih (Nat.pos_of_ne_zero hn0) ⟨hr.1, hle⟩
          exact ⟨m, Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans (Nat.lt_succ_self n)), hrm⟩
      · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ⟨lt_of_not_ge hle, hr.2⟩⟩
  obtain ⟨m, hm, hrm⟩ := hex
  refine ⟨m, hm, hrm, fun j _ hrj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hrj.2.trans (hτ (Nat.succ_le_of_lt hlt))).not_gt hrm.1
  · exact (hrm.2.trans (hτ (Nat.succ_le_of_lt hgt))).not_gt hrj.1

private lemma sum_indicator_Ioc_partition {N : ℕ} (hN : 0 < N) {τ : ℕ → ℝ} (hτ : Monotone τ)
    (f : ℝ → ℝ) (r : ℝ) :
    ∑ m ∈ Finset.range N, (Set.Ioc (τ m) (τ (m + 1))).indicator f r =
      (Set.Ioc (τ 0) (τ N)).indicator f r := by
  by_cases hr : r ∈ Set.Ioc (τ 0) (τ N)
  · obtain ⟨m₀, hm₀, hrm₀, huniq⟩ := exists_unique_Ioc_partition hN hτ hr
    rw [Set.indicator_of_mem hr, Finset.sum_eq_single m₀]
    · exact Set.indicator_of_mem hrm₀ f
    · intro j hj hne
      exact Set.indicator_of_notMem (fun h ↦ hne (huniq j hj h)) _
    · intro habs; exact absurd hm₀ habs
  · rw [Set.indicator_of_notMem hr]
    refine Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (fun hrm ↦ hr ?_) _
    exact ⟨(hτ (Nat.zero_le m)).trans_lt hrm.1,
      hrm.2.trans (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))⟩

private lemma integral_abs_mul_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω * g ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let fLp : Lp ℝ 2 P := hf.abs.toLp |f|
  let gLp : Lp ℝ 2 P := hg.abs.toLp |g|
  have hinner : ∫ ω, |f ω * g ω| ∂P = ⟪fLp, gLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.abs.coeFn_toLp, hg.abs.coeFn_toLp] with ω h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, Pi.abs_apply, Pi.abs_apply, abs_mul]; ring
  have hnf : ∫ ω, f ω ^ 2 ∂P = ‖fLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.abs.coeFn_toLp.mono fun ω h1 ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, Pi.abs_apply, ← sq, sq_abs]
  have hng : ∫ ω, g ω ^ 2 ∂P = ‖gLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hg.abs.coeFn_toLp.mono fun ω h1 ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, Pi.abs_apply, ← sq, sq_abs]
  rw [hinner, hnf, hng, Real.sqrt_sq (norm_nonneg fLp), Real.sqrt_sq (norm_nonneg gLp)]
  exact real_inner_le_norm fLp gLp

lemma abs_sum_integral_bilinear_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (N : ℕ)
    (c : ℕ → Fin d → Fin d → Ω → ℝ)
    (hc_sm : ∀ m ∈ Finset.range N, ∀ i j, AEStronglyMeasurable (c m i j) P)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m ∈ Finset.range N, ∀ i j ω, |c m i j ω| ≤ M)
    (A B : ℕ → Fin d → Ω → ℝ)
    (hA : ∀ m ∈ Finset.range N, ∀ i, MemLp (A m i) 2 P)
    (hB : ∀ m ∈ Finset.range N, ∀ j, MemLp (B m j) 2 P)
    {CA CB : Fin d → ℝ}
    (hCA : ∀ i, ∑ m ∈ Finset.range N, ∫ ω, A m i ω ^ 2 ∂P ≤ CA i)
    (hCB : ∀ j, ∑ m ∈ Finset.range N, ∫ ω, B m j ω ^ 2 ∂P ≤ CB j) :
    |∑ m ∈ Finset.range N, ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
        c m i j ω * (A m i ω * B m j ω) ∂P| ≤
      M * (∑ i : Fin d, Real.sqrt (CA i)) * (∑ j : Fin d, Real.sqrt (CB j)) := by
  have hint : ∀ m ∈ Finset.range N, ∀ i j : Fin d,
      Integrable (fun ω ↦ c m i j ω * (A m i ω * B m j ω)) P := fun m hm i j ↦ by
    have hp := (hA m hm i).integrable_mul (hB m hm j)
    exact (hp.const_mul M).mono ((hc_sm m hm i j).mul hp.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hM0]
        exact mul_le_mul_of_nonneg_right (hM m hm i j ω) (by positivity))
  have hterm : ∀ m ∈ Finset.range N, ∀ i j : Fin d,
      |∫ ω, c m i j ω * (A m i ω * B m j ω) ∂P| ≤
        M * (Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B m j ω ^ 2 ∂P)) :=
    fun m hm i j ↦ by
      have hp := (hA m hm i).integrable_mul (hB m hm j)
      calc |∫ ω, c m i j ω * (A m i ω * B m j ω) ∂P|
          ≤ ∫ ω, |c m i j ω * (A m i ω * B m j ω)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, M * |A m i ω * B m j ω| ∂P := by
            refine integral_mono (hint m hm i j).abs (hp.abs.const_mul M) fun ω ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hM m hm i j ω) (abs_nonneg _)
        _ = M * ∫ ω, |A m i ω * B m j ω| ∂P := integral_const_mul _ _
        _ ≤ M * (Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B m j ω ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left
              (integral_abs_mul_le_sqrt_mul_sqrt (hA m hm i) (hB m hm j)) hM0
  have hcs_m : ∀ i j : Fin d,
      ∑ m ∈ Finset.range N, Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) *
        Real.sqrt (∫ ω, B m j ω ^ 2 ∂P) ≤ Real.sqrt (CA i) * Real.sqrt (CB j) := fun i j ↦ by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun m ↦ Real.sqrt (∫ ω, A m i ω ^ 2 ∂P)) (fun m ↦ Real.sqrt (∫ ω, B m j ω ^ 2 ∂P))
    have hA_sq : (∑ m ∈ Finset.range N, (Real.sqrt (∫ ω, A m i ω ^ 2 ∂P)) ^ 2) ≤ CA i := by
      refine (Finset.sum_le_sum fun m _ ↦
        (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).le).trans (hCA i)
    have hB_sq : (∑ m ∈ Finset.range N, (Real.sqrt (∫ ω, B m j ω ^ 2 ∂P)) ^ 2) ≤ CB j := by
      refine (Finset.sum_le_sum fun m _ ↦
        (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).le).trans (hCB j)
    have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N,
        Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B m j ω ^ 2 ∂P) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hA_nn : 0 ≤ CA i := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hA_sq
    calc ∑ m ∈ Finset.range N, Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B m j ω ^ 2 ∂P)
        = Real.sqrt ((∑ m ∈ Finset.range N,
            Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B m j ω ^ 2 ∂P)) ^ 2) :=
          (Real.sqrt_sq hsum_nonneg).symm
      _ ≤ Real.sqrt (CA i * CB j) := Real.sqrt_le_sqrt
          (hsq.trans (mul_le_mul hA_sq hB_sq
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA_nn))
      _ = Real.sqrt (CA i) * Real.sqrt (CB j) := Real.sqrt_mul hA_nn _
  calc |∑ m ∈ Finset.range N, ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
          c m i j ω * (A m i ω * B m j ω) ∂P|
      = |∑ i : Fin d, ∑ j : Fin d, ∑ m ∈ Finset.range N,
          ∫ ω, c m i j ω * (A m i ω * B m j ω) ∂P| := by
        congr 1
        have hswap : ∀ m ∈ Finset.range N,
            (∫ ω, ∑ i : Fin d, ∑ j : Fin d, c m i j ω * (A m i ω * B m j ω) ∂P) =
            ∑ i : Fin d, ∑ j : Fin d, ∫ ω, c m i j ω * (A m i ω * B m j ω) ∂P := fun m hm ↦ by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint m hm i j]
          exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint m hm i j
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ m ∈ Finset.range N,
          |∫ ω, c m i j ω * (A m i ω * B m j ω) ∂P| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ m ∈ Finset.range N,
          M * (Real.sqrt (∫ ω, A m i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B m j ω ^ 2 ∂P)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun m hm ↦ hterm m hm i j
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, M * (Real.sqrt (CA i) * Real.sqrt (CB j)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcs_m i j) hM0
    _ = M * (∑ i : Fin d, Real.sqrt (CA i)) * (∑ j : Fin d, Real.sqrt (CB j)) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, mul_assoc]

/-! ### 2. SDE Increment Decomposition and Generator Riemann Sums -/

section ItoHelpers

variable {d w : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin w → ℝ≥0 → Ω → ℝ}
  {X : Fin d → ℝ≥0 → Ω → ℝ} {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
  {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ} {ψ : (Fin d → ℝ) → ℝ}

private lemma integrable_generator_weighted
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hψ : ContDiff ℝ 2 ψ)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    (u : ℝ≥0) {Y : ℝ × Ω → Fin d → ℝ}
    (hY : AEStronglyMeasurable Y ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P)) :
    Integrable (fun q : ℝ × Ω ↦ ∑ i : Fin d,
      coordPartial i ψ (Y q) * μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i)
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P) ∧
    Integrable (fun q : ℝ × Ω ↦ ∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j ψ) (Y q) *
        diffusionOfSigma σ (fun a ↦ X a q.1.toNNReal q.2) q.1 j i)
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P) := by
  let ν := (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P
  choose C₁ hC₁ using hψ1_bdd
  choose C₂ hC₂ using hψ2_bdd
  have hψ1_c : ∀ i : Fin d, Continuous (coordPartial i ψ) := fun i ↦
    (contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)).continuous
  have hψ2_c : ∀ i j : Fin d, Continuous (coordPartial i (coordPartial j ψ)) := fun i j ↦
    (contDiff_coordPartial_of_le (m := 0) i
      (contDiff_coordPartial_of_le (m := 1) j hψ (by norm_num)) (by simp)).continuous
  refine ⟨integrable_finsetSum _ fun i _ ↦ ?_,
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_⟩
  · have hm := (hμ_l2 u i).integrable one_le_two
    exact (hm.const_mul (max (C₁ i) 0)).mono
      (((hψ1_c i).comp_aestronglyMeasurable hY).mul hm.aestronglyMeasurable)
      (ae_of_all ν fun q ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (C₁ i) 0)]
        exact mul_le_mul_of_nonneg_right ((hC₁ i _).trans (le_max_left _ _)) (by positivity))
  · have hD : Integrable (fun q : ℝ × Ω ↦
        (1 / 2 : ℝ) * ∑ k : Fin w, σ (fun a ↦ X a q.1.toNNReal q.2) q.1 j k *
          σ (fun a ↦ X a q.1.toNNReal q.2) q.1 i k) ν :=
      (integrable_finsetSum _ fun k _ ↦
        (memLp_real_of_comap_nnreal j k u (hσ_int j k)).integrable_mul
          (memLp_real_of_comap_nnreal i k u (hσ_int i k))).const_mul (1 / 2 : ℝ)
    simp_rw [diffusionOfSigma_apply]
    exact (hD.const_mul (max (C₂ i j) 0)).mono
      (((hψ2_c i j).comp_aestronglyMeasurable hY).mul hD.aestronglyMeasurable)
      (ae_of_all ν fun q ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (C₂ i j) 0)]
        exact mul_le_mul_of_nonneg_right ((hC₂ i j _).trans (le_max_left _ _)) (by positivity))

lemma integrable_generatorAction_prod
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hψ : ContDiff ℝ 2 ψ)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    (u : ℝ≥0) :
    Integrable
      (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
        generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s)
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P) := by
  have hp := integrable_generator_weighted hμ_l2 hσ_int hψ hψ1_bdd hψ2_bdd u
    (ae_stronglyMeasurable_X_prod hX_adapt hX_cont u)
  have hEq : (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
      generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s) =
      fun q : ℝ × Ω ↦ (∑ i : Fin d, coordPartial i ψ (fun r ↦ X r q.1.toNNReal q.2) *
        μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) +
      ∑ i : Fin d, ∑ j : Fin d, coordPartial i (coordPartial j ψ) (fun r ↦ X r q.1.toNNReal q.2) *
        diffusionOfSigma σ (fun a ↦ X a q.1.toNNReal q.2) q.1 j i := by
    funext ⟨s, ω⟩
    simp only [Function.uncurry_apply_pair, generatorAction_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact hEq ▸ hp.1.add hp.2

lemma memLp_driftIncrement {f : ℝ → Ω → ℝ} {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P)) :
    MemLp (fun ω ↦ ∫ r in (s : ℝ)..(t : ℝ), f r ω) 2 P ∧
      ∫ ω, (∫ r in (s : ℝ)..(t : ℝ), f r ω) ^ 2 ∂P ≤
        ((t : ℝ) - s) * ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, f r ω ^ 2 ∂P := by
  have hsub : (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod P ≤
      (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P :=
    Measure.prod_mono (Measure.restrict_mono_set _
      (Set.Ioc_subset_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr htu))) le_rfl
  have hf_st := hf.mono_measure hsub
  have hf_swap := Measure.measurePreserving_swap.integrable_comp_of_integrable
    (hf_st.integrable one_le_two)
  have hsq_swap := Measure.measurePreserving_swap.integrable_comp_of_integrable hf_st.integrable_sq
  have hae_sq : ∀ᵐ ω ∂P, Integrable (fun r ↦ f r ω ^ 2)
      (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) :=
    (integrable_prod_iff hsq_swap.aestronglyMeasurable).mp hsq_swap |>.1
  have hA_int : Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω) P :=
    hf_swap.integral_prod_left
  have hA_eq : (fun ω ↦ ∫ r in (s : ℝ)..(t : ℝ), f r ω) =
      fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω := funext fun ω ↦
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)
  have hB_int : Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω ^ 2) P :=
    hsq_swap.integral_prod_left
  have hae_le : ∀ᵐ ω ∂P, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω) ^ 2 ≤
      ((t : ℝ) - s) * ∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω ^ 2 := by
    filter_upwards [hae_sq] with ω hω
    have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (fun r ↦ f r ω) (Set.Ioc (s : ℝ) (t : ℝ)) (measure_Ioc_lt_top.ne) hω
    rwa [Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr hst)] at hcs
  have hmem_set : MemLp (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω) 2 P :=
    (memLp_two_iff_integrable_sq hA_int.aestronglyMeasurable).mpr
      ((hB_int.const_mul ((t : ℝ) - s)).mono' (hA_int.aestronglyMeasurable.pow 2)
        (hae_le.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω))
  refine ⟨hA_eq ▸ hmem_set, ?_⟩
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  calc ∫ ω, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω) ^ 2 ∂P
      ≤ ∫ ω, ((t : ℝ) - s) * (∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω ^ 2) ∂P :=
        integral_mono_ae hmem_set.integrable_sq (hB_int.const_mul _) hae_le
    _ = ((t : ℝ) - s) * ∫ ω, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), f r ω ^ 2) ∂P :=
        integral_const_mul _ _
    _ = ((t : ℝ) - s) * ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, f r ω ^ 2 ∂P := by
        rw [(integral_integral_swap (f := fun r ω ↦ f r ω ^ 2) hf_st.integrable_sq).symm]

lemma sum_integral_sq_driftIncrement_le
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    {u : ℝ≥0} (τ : ℕ → ℕ → ℝ≥0) (hτ0 : ∀ N, τ N 0 = 0) (hτ_mono : ∀ N, Monotone (τ N))
    (hτN : ∀ N ≥ 1, τ N N = u)
    (hτ_step : ∀ N ≥ 1, ∀ m < N, (τ N (m + 1) : ℝ) - (τ N m : ℝ) = (u : ℝ) / (N : ℝ))
    (i : Fin d) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, ∫ ω,
      (∫ r in (τ N m : ℝ)..(τ N (m + 1) : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P ≤
      ((u : ℝ) / (N : ℝ)) *
        ∫ q, (μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ^ 2
          ∂((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P) := by
  let ν := (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P
  have hsq_int : Integrable (fun q : ℝ × Ω ↦
      (μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ^ 2) ν := (hμ_l2 u i).integrable_sq
  have hr_int := hsq_int.integral_prod_left
  have hsum_int : ∑ m ∈ Finset.range N, ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ),
      ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P =
      ∫ q, (μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ^ 2 ∂ν := by
    have hm_eq : ∀ m ∈ Finset.range N,
        ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ),
          ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P =
        ∫ r in Set.Ioc (0 : ℝ) (u : ℝ),
          (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator
            (fun r ↦ ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P) r := fun m hm ↦ by
      have hm_le : τ N (m + 1) ≤ u := by
        rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
        (Set.Ioc_subset_Ioc (τ N m).coe_nonneg (NNReal.coe_le_coe.mpr hm_le))]
    rw [Finset.sum_congr rfl hm_eq,
      ← integral_finsetSum _ fun m _ ↦ hr_int.indicator measurableSet_Ioc]
    have hpart : (fun r ↦ ∑ m ∈ Finset.range N,
        (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator
          (fun r ↦ ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P) r) =
        (Set.Ioc (0 : ℝ) (u : ℝ)).indicator
          (fun r ↦ ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P) := funext fun r ↦ by
      simpa only [hτ0 N, hτN N hN, NNReal.coe_zero] using sum_indicator_Ioc_partition hN
        (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
        (fun r ↦ ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P) r
    rw [hpart, setIntegral_indicator measurableSet_Ioc, Set.inter_self, ← integral_prod _ hsq_int]
  calc ∑ m ∈ Finset.range N, ∫ ω,
        (∫ r in (τ N m : ℝ)..(τ N (m + 1) : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P
      ≤ ∑ m ∈ Finset.range N, ((τ N (m + 1) : ℝ) - (τ N m : ℝ)) *
          ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ),
            ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P :=
        Finset.sum_le_sum fun m hm ↦ (memLp_driftIncrement (hτ_mono N (Nat.le_succ m))
          (by rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
          (hμ_l2 u i)).2
    _ = ((u : ℝ) / (N : ℝ)) * ∑ m ∈ Finset.range N,
          ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ),
            ∫ ω, (μ (fun a ↦ X a r.toNNReal ω) r i) ^ 2 ∂P := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm ↦ by rw [hτ_step N hN m (Finset.mem_range.mp hm)]
    _ = ((u : ℝ) / (N : ℝ)) *
          ∫ q, (μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ^ 2 ∂ν := by rw [hsum_int]

lemma ae_sub_eq_drift_add_stoch
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) (i : Fin d) :
    ∀ᵐ ω ∂P, X i t ω - X i s ω =
      (∫ r in (s : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) +
      ∑ k : Fin w, ((hW k).l2Integral u (itoIocPred (hσ_int i k) s t u)) ω := by
  have hint_prod := (hμ_l2 u i).integrable one_le_two
  have hint_swap := Measure.measurePreserving_swap.integrable_comp_of_integrable hint_prod
  have hae_int : ∀ᵐ ω ∂P, Integrable (fun r : ℝ ↦ μ (fun a ↦ X a r.toNNReal ω) r i)
      (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) :=
    (integrable_prod_iff hint_swap.aestronglyMeasurable).mp hint_swap |>.1
  have hstoch : ∀ k : Fin w, ∀ᵐ ω ∂P,
      ((hW k).l2Integral t (itoIntegrandLp (hσ_int i k) t)) ω -
      ((hW k).l2Integral s (itoIntegrandLp (hσ_int i k) s)) ω =
      ((hW k).l2Integral u (itoIocPred (hσ_int i k) s t u)) ω := fun k ↦ by
    have hsub := l2Integral_itoIocPred_eq_sub (hW k) (hσ_int i k) hst htu
    filter_upwards [Lp.coeFn_sub ((hW k).l2Integral t (itoIntegrandLp (hσ_int i k) t))
      ((hW k).l2Integral s (itoIntegrandLp (hσ_int i k) s))] with ω hω
    simpa [hsub, Pi.sub_apply] using hω.symm
  rw [← ae_all_iff] at hstoch
  filter_upwards [hX_sde t i, hX_sde s i, hae_int, hstoch] with ω hxt hxs hintω hst_k
  have hii : IntervalIntegrable (fun r : ℝ ↦ μ (fun a ↦ X a r.toNNReal ω) r i) volume 0 (u : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u.coe_nonneg).mpr hintω
  have h0s := hii.mono_set (by
    rw [Set.uIcc_of_le s.coe_nonneg, Set.uIcc_of_le u.coe_nonneg]
    exact Set.Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr (hst.trans htu)))
  have hst_int := hii.mono_set (by
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst), Set.uIcc_of_le u.coe_nonneg]
    exact Set.Icc_subset_Icc s.coe_nonneg (NNReal.coe_le_coe.mpr htu))
  have hadj := intervalIntegral.integral_add_adjacent_intervals h0s hst_int
  calc X i t ω - X i s ω
      = (X i t ω - X i 0 ω) - (X i s ω - X i 0 ω) := by ring
    _ = ((∫ r in (0 : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) -
          (∫ r in (0 : ℝ)..(s : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i)) +
          ∑ k : Fin w, (((hW k).l2Integral t (itoIntegrandLp (hσ_int i k) t)) ω -
            ((hW k).l2Integral s (itoIntegrandLp (hσ_int i k) s)) ω) := by
          rw [hxt, hxs, Finset.sum_sub_distrib]; ring
    _ = (∫ r in (s : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) +
          ∑ k : Fin w, ((hW k).l2Integral u (itoIocPred (hσ_int i k) s t u)) ω := by
          rw [show (∫ r in (0 : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) -
              (∫ r in (0 : ℝ)..(s : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) =
              ∫ r in (s : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i by linarith]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ hst_k k

omit [IsProbabilityMeasure P] in
lemma sum_integral_sq_stochIncrement_le
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (u : ℝ≥0) (N : ℕ) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (i : Fin d) :
    ∑ m ∈ Finset.range N, ∫ ω,
      (∑ k : Fin w, ((hW k).l2Integral u (itoIocPred (hσ_int i k) (τ m) (τ (m + 1)) u)) ω) ^ 2
        ∂P ≤
      (w : ℝ) * ∑ k : Fin w, ‖itoIntegrandLp (hσ_int i k) u‖ ^ 2 := by
  let I : ℕ → Fin w → Ω → ℝ := fun m k ω ↦
    ((hW k).l2Integral u (itoIocPred (hσ_int i k) (τ m) (τ (m + 1)) u)) ω
  have hI_sq : ∀ m k, Integrable (fun ω ↦ I m k ω ^ 2) P := fun m k ↦ (Lp.memLp _).integrable_sq
  have hS_sq : ∀ m, Integrable (fun ω ↦ (∑ k : Fin w, I m k ω) ^ 2) P := fun m ↦
    (memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _).integrable_sq
  calc ∑ m ∈ Finset.range N, ∫ ω, (∑ k : Fin w, I m k ω) ^ 2 ∂P
      ≤ ∑ m ∈ Finset.range N, ∫ ω, (w : ℝ) * ∑ k : Fin w, I m k ω ^ 2 ∂P :=
        Finset.sum_le_sum fun m _ ↦ integral_mono (hS_sq m)
          ((integrable_finsetSum _ fun k _ ↦ hI_sq m k).const_mul (w : ℝ)) fun ω ↦ by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin w ↦ I m k ω)
    _ = (w : ℝ) * ∑ k : Fin w, ∑ m ∈ Finset.range N, ∫ ω, I m k ω ^ 2 ∂P := by
        have hswap : ∀ m, (∫ ω, (w : ℝ) * ∑ k : Fin w, I m k ω ^ 2 ∂P) =
            (w : ℝ) * ∑ k : Fin w, ∫ ω, I m k ω ^ 2 ∂P := fun m ↦ by
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hI_sq m k]
        simp_rw [hswap, ← Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ (w : ℝ) * ∑ k : Fin w, ‖itoIntegrandLp (hσ_int i k) u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          sum_integral_sq_l2Integral_itoIocPred_le (hW k) (hσ_int i k) u N hτ) (Nat.cast_nonneg w)

lemma integral_quad_stochastic_eq
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hψ : ContDiff ℝ 2 ψ)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    {s t u : ℝ≥0} (htu : t ≤ u) :
    (1 / 2 : ℝ) * ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j ψ) (fun a ↦ X a s ω) *
          ((∑ k : Fin w, ((hW k).l2Integral u (itoIocPred (hσ_int i k) s t u)) ω) *
            (∑ k : Fin w, ((hW k).l2Integral u (itoIocPred (hσ_int j k) s t u)) ω)) ∂P =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j ψ) (fun a ↦ X a s ω) *
          diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i ∂P := by
  let g₂ : Fin d → Fin d → Ω → ℝ := fun i j ω ↦
    coordPartial i (coordPartial j ψ) (fun a ↦ X a s ω)
  have hg₂_sm : ∀ i j, StronglyMeasurable[ℱ s] (g₂ i j) := fun i j ↦
    ((contDiff_coordPartial_of_le (m := 0) i
      (contDiff_coordPartial_of_le (m := 1) j hψ (by norm_num))
      (by simp)).continuous.measurable.comp
      (measurable_coord_filtration hX_adapt s)).stronglyMeasurable
  choose C₂ hC₂ using hψ2_bdd
  have hC₂' : ∀ i j ω, |g₂ i j ω| ≤ max (C₂ i j) 0 := fun i j ω ↦
    (hC₂ i j _).trans (le_max_left _ _)
  let I : Fin d → Fin w → Ω → ℝ := fun i k ω ↦
    ((hW k).l2Integral u (itoIocPred (hσ_int i k) s t u)) ω
  have hterm_int : ∀ i j k₁ k₂,
      Integrable (fun ω ↦ g₂ i j ω * I i k₁ ω * I j k₂ ω) P := fun i j k₁ k₂ ↦ by
    have hm1 : MemLp (fun ω ↦ g₂ i j ω * I i k₁ ω) 2 P :=
      ((Lp.memLp _).const_mul (max (C₂ i j) 0)).of_le
        (((hg₂_sm i j).mono (ℱ.le s)).aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable)
        (ae_of_all P fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (C₂ i j) 0)]
          exact mul_le_mul_of_nonneg_right (hC₂' i j ω) (by positivity))
    exact hm1.integrable_mul (Lp.memLp _)
  have hterm_eq : ∀ i j k, ∫ ω, g₂ i j ω * I i k ω * I j k ω ∂P =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, g₂ i j ω *
        (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P :=
    fun i j k ↦ by
      rw [integral_mul_l2Integral_mul_l2Integral_eq (hW k) (hσ_int i k) (hσ_int j k) htu
        (hg₂_sm i j) (le_max_right _ _) (hC₂' i j)]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      simp only [Real.coe_toNNReal r (le_trans s.coe_nonneg hr.1.le)]
  have hterm_ne : ∀ i j k₁ k₂, k₁ ≠ k₂ → ∫ ω, g₂ i j ω * I i k₁ ω * I j k₂ ω ∂P = 0 :=
    fun i j k₁ k₂ hne ↦
      integral_mul_l2Integral_mul_l2Integral_ne_eq_zero hW hW_indep hne (hσ_int i k₁) (hσ_int j k₂)
        htu (hg₂_sm i j) (le_max_right _ _) (hC₂' i j)
  have hL_expand : (∫ ω, ∑ i : Fin d, ∑ j : Fin d,
        g₂ i j ω * ((∑ k : Fin w, I i k ω) * (∑ k : Fin w, I j k ω)) ∂P) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin w, ∫ ω, g₂ i j ω * I i k ω * I j k ω ∂P := by
    have hEq : (fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
          g₂ i j ω * ((∑ k : Fin w, I i k ω) * (∑ k : Fin w, I j k ω))) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k₁ : Fin w, ∑ k₂ : Fin w,
          g₂ i j ω * I i k₁ ω * I j k₂ ω := funext fun ω ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hEq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hterm_int i j k₁ k₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hterm_int i j k₁ k₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hterm_int i j k₁ k₂]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ hterm_int i j k₁ k₂]
    exact Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ hterm_ne i j k₁ k₂ hne.symm)
      (fun habs ↦ absurd (Finset.mem_univ k₁) habs)
  have hsub : (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod P ≤
      (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P :=
    Measure.prod_mono (Measure.restrict_mono_set _
      (Set.Ioc_subset_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr htu))) le_rfl
  have hprod_int : ∀ i j k, Integrable (Function.uncurry fun (r : ℝ) (ω : Ω) ↦
      g₂ i j ω * (σ (fun a ↦ X a r.toNNReal ω) r i k *
        σ (fun a ↦ X a r.toNNReal ω) r j k))
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod P) := fun i j k ↦ by
    have hprod := ((memLp_real_of_comap_nnreal i k u (hσ_int i k)).mono_measure hsub).integrable_mul
      ((memLp_real_of_comap_nnreal j k u (hσ_int j k)).mono_measure hsub)
    exact (hprod.const_mul (max (C₂ i j) 0)).mono
      (((((hg₂_sm i j).mono (ℱ.le s)).measurable.comp measurable_snd).aestronglyMeasurable).mul
        hprod.aestronglyMeasurable)
      (ae_of_all _ fun ⟨r, ω⟩ ↦ by
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, Pi.mul_apply, abs_mul,
          abs_of_nonneg (le_max_right (C₂ i j) 0)]
        exact mul_le_mul_of_nonneg_right (hC₂' i j ω) (by positivity))
  have hr_int : ∀ i j k, IntegrableOn (fun r ↦ ∫ ω, g₂ i j ω *
      (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P)
      (Set.Ioc (s : ℝ) (t : ℝ)) volume := fun i j k ↦ (hprod_int i j k).integral_prod_left
  have hae_slice : ∀ᵐ r ∂(volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))), ∀ i j k,
      Integrable (fun ω ↦ g₂ i j ω *
        (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k)) P := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
    exact (integrable_prod_iff (hprod_int i j k).aestronglyMeasurable).mp (hprod_int i j k) |>.1
  have hsum_k : ∀ i j, (∑ k : Fin w, ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, g₂ i j ω *
      (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P) =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∑ k : Fin w, ∫ ω, g₂ i j ω *
        (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P :=
    fun i j ↦ (integral_finsetSum _ fun k _ ↦ hr_int i j k).symm
  have hsum_j : ∀ i, (∑ j : Fin d, ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∑ k : Fin w, ∫ ω, g₂ i j ω *
      (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P) =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∑ j : Fin d, ∑ k : Fin w, ∫ ω, g₂ i j ω *
        (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P :=
    fun i ↦ (integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hr_int i j k).symm
  change (1 / 2 : ℝ) * (∫ ω, ∑ i : Fin d, ∑ j : Fin d,
      g₂ i j ω * ((∑ k : Fin w, I i k ω) * (∑ k : Fin w, I j k ω)) ∂P) = _
  rw [hL_expand]
  simp_rw [hterm_eq, hsum_k, hsum_j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hr_int i j k, ← integral_const_mul]
  refine setIntegral_congr_ae measurableSet_Ioc
    (((ae_restrict_iff' measurableSet_Ioc).mp hae_slice).mono fun r hr hr_mem ↦ ?_)
  have hsum_k' : ∀ i j, (∑ k : Fin w, ∫ ω, g₂ i j ω *
      (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P) =
      ∫ ω, ∑ k : Fin w, g₂ i j ω *
        (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P :=
    fun i j ↦ (integral_finsetSum _ fun k _ ↦ hr hr_mem i j k).symm
  have hsum_j' : ∀ i, (∑ j : Fin d, ∫ ω, ∑ k : Fin w, g₂ i j ω *
      (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P) =
      ∫ ω, ∑ j : Fin d, ∑ k : Fin w, g₂ i j ω *
        (σ (fun a ↦ X a r.toNNReal ω) r i k * σ (fun a ↦ X a r.toNNReal ω) r j k) ∂P :=
    fun i ↦ (integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hr hr_mem i j k).symm
  simp_rw [hsum_k', hsum_j']
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hr hr_mem i j k, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diffusionOfSigma_apply, ← Finset.mul_sum]
  have hcomm : (∑ k : Fin w, σ (fun a ↦ X a r.toNNReal ω) r i k *
      σ (fun a ↦ X a r.toNNReal ω) r j k) =
      ∑ k : Fin w, σ (fun a ↦ X a r.toNNReal ω) r j k *
        σ (fun a ↦ X a r.toNNReal ω) r i k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm]; ring

lemma integral_linear_drift_eq
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hψ : ContDiff ℝ 2 ψ)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) :
    ∫ ω, ∑ i : Fin d, coordPartial i ψ (fun a ↦ X a s ω) *
        (∫ r in (s : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) ∂P =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, ∑ i : Fin d,
        coordPartial i ψ (fun a ↦ X a s ω) * μ (fun a ↦ X a r.toNNReal ω) r i ∂P := by
  let g₁ : Fin d → Ω → ℝ := fun i ω ↦ coordPartial i ψ (fun a ↦ X a s ω)
  have hg₁_m : ∀ i, Measurable (g₁ i) := fun i ↦
    (contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)).continuous.measurable.comp
      (measurable_coord hX_adapt s)
  choose C₁ hC₁ using hψ1_bdd
  have hsub : (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod P ≤
      (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P :=
    Measure.prod_mono (Measure.restrict_mono_set _
      (Set.Ioc_subset_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr htu))) le_rfl
  have hprod_int : ∀ i, Integrable (Function.uncurry fun (r : ℝ) (ω : Ω) ↦
      g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod P) := fun i ↦ by
    have hint := ((hμ_l2 u i).mono_measure hsub).integrable one_le_two
    exact (hint.const_mul (max (C₁ i) 0)).mono
      (((hg₁_m i).comp measurable_snd).aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (ae_of_all _ fun ⟨r, ω⟩ ↦ by
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (le_max_right (C₁ i) 0)]
        exact mul_le_mul_of_nonneg_right ((hC₁ i _).trans (le_max_left _ _)) (by positivity))
  have hterm_int : ∀ i, Integrable (fun ω ↦
      g₁ i ω * (∫ r in (s : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i)) P := fun i ↦ by
    have hm := (memLp_driftIncrement hst htu (hμ_l2 u i)).1
    exact ((hm.const_mul (max (C₁ i) 0)).integrable one_le_two).mono
      ((hg₁_m i).aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (C₁ i) 0)]
        exact mul_le_mul_of_nonneg_right ((hC₁ i _).trans (le_max_left _ _)) (by positivity))
  have hterm_eq : ∀ i, (∫ ω, g₁ i ω * (∫ r in (s : ℝ)..(t : ℝ),
        μ (fun a ↦ X a r.toNNReal ω) r i) ∂P) =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i ∂P :=
    fun i ↦ by
      have hint_swap := Measure.measurePreserving_swap.integrable_comp_of_integrable
        (((hμ_l2 u i).mono_measure hsub).integrable one_le_two)
      have hae_ω : ∀ᵐ ω ∂P, Integrable (fun r ↦ μ (fun a ↦ X a r.toNNReal ω) r i)
          (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) :=
        (integrable_prod_iff hint_swap.aestronglyMeasurable).mp hint_swap |>.1
      calc (∫ ω, g₁ i ω * (∫ r in (s : ℝ)..(t : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i) ∂P)
          = ∫ ω, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
              g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i) ∂P :=
            integral_congr_ae (hae_ω.mono fun ω _ ↦ by
              dsimp only
              rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst), integral_const_mul])
        _ = ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i ∂P :=
            (integral_integral_swap (f := fun r ω ↦ g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i)
              (hprod_int i)).symm
  have hr_int : ∀ i : Fin d, IntegrableOn
      (fun r ↦ ∫ ω, g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i ∂P)
      (Set.Ioc (s : ℝ) (t : ℝ)) volume := fun i ↦ (hprod_int i).integral_prod_left
  rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
  simp_rw [hterm_eq]
  rw [← integral_finsetSum _ fun i _ ↦ hr_int i]
  have hae_r : ∀ᵐ r ∂(volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))), ∀ i,
      Integrable (fun ω ↦ g₁ i ω * μ (fun a ↦ X a r.toNNReal ω) r i) P := by
    rw [ae_all_iff]; intro i
    exact (integrable_prod_iff (hprod_int i).aestronglyMeasurable).mp (hprod_int i) |>.1
  exact setIntegral_congr_ae measurableSet_Ioc
    (((ae_restrict_iff' measurableSet_Ioc).mp hae_r).mono fun r hr hr_mem ↦
      (integral_finsetSum _ fun i _ ↦ hr hr_mem i).symm)

lemma tendsto_generator_riemann_sum
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hψ : ContDiff ℝ 2 ψ)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    {u : ℝ≥0} (τ : ℕ → ℕ → ℝ≥0) (hτ0 : ∀ N, τ N 0 = 0)
    (hτ_mono : ∀ N, Monotone (τ N)) (hτN : ∀ N ≥ 1, τ N N = u)
    (hτ_step : ∀ N ≥ 1, ∀ m < N, (τ N (m + 1) : ℝ) - (τ N m : ℝ) = (u : ℝ) / (N : ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      ((∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d,
        coordPartial i ψ (fun a ↦ X a (τ N m) ω) * μ (fun a ↦ X a r.toNNReal ω) r i ∂P) +
      ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
          diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i ∂P)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(u : ℝ),
        ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P)) := by
  let ν := (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P
  have hC₁_ex := hψ1_bdd
  have hC₂_ex := hψ2_bdd
  choose C₁ hC₁ using hC₁_ex
  choose C₂ hC₂ using hC₂_ex
  have hψ1_c : ∀ i : Fin d, Continuous (coordPartial i ψ) := fun i ↦
    (contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)).continuous
  have hψ2_c : ∀ i j : Fin d, Continuous (coordPartial i (coordPartial j ψ)) := fun i j ↦
    (contDiff_coordPartial_of_le (m := 0) i
      (contDiff_coordPartial_of_le (m := 1) j hψ (by norm_num)) (by simp)).continuous
  let H : ℝ≥0 → ℝ → Ω → ℝ := fun s r ω ↦
    (∑ i : Fin d, coordPartial i ψ (fun a ↦ X a s ω) * μ (fun a ↦ X a r.toNNReal ω) r i) +
    ∑ i : Fin d, ∑ j : Fin d, coordPartial i (coordPartial j ψ) (fun a ↦ X a s ω) *
      diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i
  have hH_pair : ∀ s : ℝ≥0,
      Integrable (fun q : ℝ × Ω ↦ ∑ i : Fin d, coordPartial i ψ (fun a ↦ X a s q.2) *
        μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ν ∧
      Integrable (fun q : ℝ × Ω ↦ ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j ψ) (fun a ↦ X a s q.2) *
          diffusionOfSigma σ (fun a ↦ X a q.1.toNNReal q.2) q.1 j i) ν := fun s ↦
    integrable_generator_weighted hμ_l2 hσ_int hψ hψ1_bdd hψ2_bdd u
      ((measurable_coord hX_adapt s).comp measurable_snd).aestronglyMeasurable
  have hH_int : ∀ s : ℝ≥0, Integrable (fun q : ℝ × Ω ↦ H s q.1 q.2) ν := fun s ↦
    (hH_pair s).1.add (hH_pair s).2
  let G : ℕ → ℝ × Ω → ℝ := fun N q ↦ ∑ m ∈ Finset.range N,
    (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator (fun r ↦ H (τ N m) r q.2) q.1
  have hInd_eq : ∀ (s : ℝ≥0) (a b : ℝ),
      (fun q : ℝ × Ω ↦ (Set.Ioc a b).indicator (fun r ↦ H s r q.2) q.1) =
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ H s q.1 q.2) := fun s a b ↦ by
    ext ⟨r, ω⟩; by_cases hr : r ∈ Set.Ioc a b <;> simp [hr]
  have hsum_int : ∀ N m, Integrable (fun q : ℝ × Ω ↦
      (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator (fun r ↦ H (τ N m) r q.2) q.1) ν :=
    fun N m ↦ by
      rw [hInd_eq]
      exact (hH_int (τ N m)).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hG_eq : ∀ N ≥ 1, (∑ m ∈ Finset.range N,
      ((∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d,
        coordPartial i ψ (fun a ↦ X a (τ N m) ω) * μ (fun a ↦ X a r.toNNReal ω) r i ∂P) +
      ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
          diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i ∂P)) =
      ∫ q, G N q ∂ν := fun N hN ↦ by
    have hsplit_m : ∀ m ∈ Finset.range N,
        (∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d,
          coordPartial i ψ (fun a ↦ X a (τ N m) ω) * μ (fun a ↦ X a r.toNNReal ω) r i ∂P) +
        (∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
            diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i ∂P) =
        ∫ q, (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator
          (fun r ↦ H (τ N m) r q.2) q.1 ∂ν := fun m hm ↦ by
      have hm_le : τ N (m + 1) ≤ u := by
        rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      have hI_sub : Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ) ⊆ Set.Ioc (0 : ℝ) (u : ℝ) :=
        Set.Ioc_subset_Ioc (τ N m).coe_nonneg (NNReal.coe_le_coe.mpr hm_le)
      have hsub_ν : (volume.restrict (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ))).prod P ≤ ν :=
        Measure.prod_mono (Measure.restrict_mono_set _ hI_sub) le_rfl
      have hD_int := (hH_pair (τ N m)).1.mono_measure hsub_ν
      have hS_int := (hH_pair (τ N m)).2.mono_measure hsub_ν
      have hae_r : ∀ᵐ r ∂(volume.restrict (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ))),
          Integrable (fun ω ↦ ∑ i : Fin d, coordPartial i ψ (fun a ↦ X a (τ N m) ω) *
            μ (fun a ↦ X a r.toNNReal ω) r i) P ∧
          Integrable (fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
            coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
              diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i) P :=
        ((integrable_prod_iff hD_int.aestronglyMeasurable).mp hD_int |>.1).and
          ((integrable_prod_iff hS_int.aestronglyMeasurable).mp hS_int |>.1)
      calc _ = ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, H (τ N m) r ω ∂P := by
            rw [← integral_add hD_int.integral_prod_left hS_int.integral_prod_left]
            exact setIntegral_congr_ae measurableSet_Ioc
              (((ae_restrict_iff' measurableSet_Ioc).mp hae_r).mono fun r hr hr_mem ↦
                (integral_add (hr hr_mem).1 (hr hr_mem).2).symm)
        _ = ∫ r in Set.Ioc (0 : ℝ) (u : ℝ),
              (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator
                (fun r ↦ ∫ ω, H (τ N m) r ω ∂P) r := by
            rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hI_sub]
        _ = ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), ∫ ω,
              (Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ)).indicator (fun r ↦ H (τ N m) r ω) r ∂P := by
            refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
            by_cases hr : r ∈ Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ) <;> simp [hr]
        _ = _ := (integral_prod _ (hsum_int N m)).symm
    rw [Finset.sum_congr rfl hsplit_m, ← integral_finsetSum _ fun m _ ↦ hsum_int N m]
  let bound : ℝ × Ω → ℝ := fun q ↦
    (∑ i : Fin d, max (C₁ i) 0 * |μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i|) +
    ∑ i : Fin d, ∑ j : Fin d,
      max (C₂ i j) 0 * |diffusionOfSigma σ (fun a ↦ X a q.1.toNNReal q.2) q.1 j i|
  have hbound_int : Integrable bound ν := by
    have h1 : ∀ i : Fin d, Integrable (fun q : ℝ × Ω ↦
        max (C₁ i) 0 * |μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i|) ν := fun i ↦
      ((hμ_l2 u i).integrable one_le_two).abs.const_mul (max (C₁ i) 0)
    have h2 : ∀ i j : Fin d, Integrable (fun q : ℝ × Ω ↦
        max (C₂ i j) 0 * |diffusionOfSigma σ (fun a ↦ X a q.1.toNNReal q.2) q.1 j i|) ν :=
      fun i j ↦ by
        simp_rw [diffusionOfSigma_apply]
        exact ((integrable_finsetSum _ fun k _ ↦
          (memLp_real_of_comap_nnreal j k u (hσ_int j k)).integrable_mul
            (memLp_real_of_comap_nnreal i k u (hσ_int i k))).const_mul (1 / 2 : ℝ)).abs.const_mul _
    exact (integrable_finsetSum _ fun i _ ↦ h1 i).add
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h2 i j)
  have hG_meas : ∀ N, AEStronglyMeasurable (G N) ν := fun N ↦
    (integrable_finsetSum _ fun m _ ↦ hsum_int N m).aestronglyMeasurable
  have hH_le : ∀ s q, |H s q.1 q.2| ≤ bound q := fun s ⟨r, ω⟩ ↦
    (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hC₁ i _).trans (le_max_left _ _)) (abs_nonneg _)))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC₂ i j _).trans (le_max_left _ _)) (abs_nonneg _)))))
  have hbound_le : ∀ N, ∀ᵐ q ∂ν, ‖G N q‖ ≤ bound q := fun N ↦ by
    by_cases hN0 : N = 0
    · subst hN0; refine ae_of_all ν fun q ↦ ?_
      simp only [G, Finset.range_zero, Finset.sum_empty, norm_zero]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (le_max_right _ _) (abs_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (le_max_right _ _) (abs_nonneg _))
    · have hN : 0 < N := Nat.pos_of_ne_zero hN0
      refine (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun ⟨r, ω⟩ hr ↦ ?_
      obtain ⟨m₀, hm₀, hrm₀, huniq⟩ := exists_unique_Ioc_partition hN
        (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
        (by rwa [hτ0 N, hτN N hN, NNReal.coe_zero])
      have hGval : G N (r, ω) = H (τ N m₀) r ω := by
        simp only [G]
        rw [Finset.sum_eq_single m₀
            (fun j hj hne ↦ Set.indicator_of_notMem (fun h ↦ hne (huniq j hj h)) _)
            (fun habs ↦ absurd hm₀ habs)]
        exact Set.indicator_of_mem hrm₀ _
      rw [hGval, Real.norm_eq_abs]; exact hH_le (τ N m₀) (r, ω)
  have hlim : ∀ᵐ q ∂ν, Tendsto (fun N ↦ G N q) atTop
      (𝓝 (generatorAction μ (diffusionOfSigma σ) ψ (fun a ↦ X a q.1.toNNReal q.2) q.1)) := by
    have hae_r : ∀ᵐ q : ℝ × Ω ∂ν, q.1 ∈ Set.Ioc (0 : ℝ) (u : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae_c : ∀ᵐ q : ℝ × Ω ∂ν, ∀ i : Fin d, Continuous (fun t : ℝ≥0 ↦ X i t q.2) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hX_cont)
    filter_upwards [hae_r, hae_c] with ⟨r, ω⟩ hr hc
    let idx : ℕ → ℕ := fun N ↦ if hN : 0 < N then Classical.choose (exists_unique_Ioc_partition hN
      (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
      (by rwa [hτ0 N, hτN N hN, NNReal.coe_zero])) else 0
    have hτ_tend : Tendsto (fun N ↦ τ N (idx N)) atTop (𝓝 r.toNNReal) := by
      have hreal : Tendsto (fun N : ℕ ↦ (τ N (idx N) : ℝ)) atTop (𝓝 r) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := (u : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hspec := Classical.choose_spec (exists_unique_Ioc_partition hN
          (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
          (by rwa [hτ0 N, hτN N hN, NNReal.coe_zero]))
        have hidx : idx N = Classical.choose (exists_unique_Ioc_partition hN
          (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
          (by rwa [hτ0 N, hτN N hN, NNReal.coe_zero])) := by
          dsimp [idx]; split_ifs with h0 <;> [rfl; omega]
        rw [hidx, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hspec.2.1.1.le), neg_sub]
        linarith [hspec.2.1.2, hτ_step N hN _ (Finset.mem_range.mp hspec.1)]
      simpa only [Function.comp_def, Real.toNNReal_coe] using
        (continuous_real_toNNReal.tendsto r).comp hreal
    have hG_ev : (fun N ↦ G N (r, ω)) =ᶠ[atTop] fun N ↦ H (τ N (idx N)) r ω := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hspec := Classical.choose_spec (exists_unique_Ioc_partition hN
        (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
        (by rwa [hτ0 N, hτN N hN, NNReal.coe_zero]))
      have hidx : idx N = Classical.choose (exists_unique_Ioc_partition hN
        (fun a b hab ↦ NNReal.coe_le_coe.mpr (hτ_mono N hab))
        (by rwa [hτ0 N, hτN N hN, NNReal.coe_zero])) := by
        dsimp [idx]; split_ifs with h0 <;> [rfl; omega]
      simp only [G, hidx]
      rw [Finset.sum_eq_single _
          (fun j hj hne ↦ Set.indicator_of_notMem (fun h ↦ hne (hspec.2.2 j hj h)) _)
          (fun habs ↦ absurd hspec.1 habs)]
      exact Set.indicator_of_mem hspec.2.1 _
    refine Tendsto.congr' hG_ev.symm ?_
    have hH_cont : Continuous (fun s : ℝ≥0 ↦ H s r ω) :=
      (continuous_finsetSum _ fun i _ ↦
        ((hψ1_c i).comp (continuous_pi hc)).mul continuous_const).add
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          ((hψ2_c i j).comp (continuous_pi hc)).mul continuous_const)
    have hlim_val : H r.toNNReal r ω =
        generatorAction μ (diffusionOfSigma σ) ψ (fun a ↦ X a r.toNNReal ω) r := by
      simp only [H, generatorAction_apply]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [← hlim_val]
    exact (hH_cont.tendsto r.toNNReal).comp hτ_tend
  have htend := tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hbound_le hlim
  have hRHS_eq :
      ∫ q, generatorAction μ (diffusionOfSigma σ) ψ (fun a ↦ X a q.1.toNNReal q.2) q.1 ∂ν =
      ∫ s in (0 : ℝ)..(u : ℝ),
        ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P := by
    change ∫ q, Function.uncurry (fun (s : ℝ) (ω : Ω) ↦
        generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s) q ∂ν = _
    rw [integral_prod _ (integrable_generatorAction_prod hX_adapt hX_cont hμ_l2 hσ_int hψ
      hψ1_bdd hψ2_bdd u), intervalIntegral.integral_of_le u.coe_nonneg]
    rfl
  rw [← hRHS_eq]
  exact htend.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hG_eq N hN).symm)

end ItoHelpers

end Papers.arxiv_2209_02628
