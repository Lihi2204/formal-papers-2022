module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.CoupledBounds
public import Papers.arxiv_2203_14515.CoupledUniqueness
public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.GWassCompactness
public import Papers.arxiv_2203_14515.LatticeApprox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Measure.Support

/-!
# Section 3 Limit Passage for Euler-LAS Approximations (Lemma 3.7)

Formalizes repaired Lemma 3.7 (`lemma_3_7_limit_isODEMDESolution`,
`lemma_3_7_exists_subseq_solution`) from Xiaoqian Gong and Benedetto Piccoli, *A measure model for
the spread of viral infections with mutations* (`arXiv:2203.14515`).

## Main declarations

- `Papers.arxiv_2203_14515.lemma_3_7_limit_isODEMDESolution`:
  Any uniform `stateDist` limit of a subsequence of Euler-LAS curves on `[0, T]` solves the
  coupled ODE-MDE system (`IsODEMDESolution`).
- `Papers.arxiv_2203_14515.lemma_3_7_exists_subseq_solution`:
  Existence of a uniformly convergent subsequence of Euler-LAS curves solving the coupled ODE-MDE
  system.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Private Analytical, Grid, and Discretization Helpers -/

private theorem ae_mem_support_euc {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) : ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.mpr μ.measure_compl_support

private theorem isFiniteMeasure_ofReal_smul_loc {X : Type*} [MeasurableSpace X] (c : ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩

private theorem lipschitzOnWith_of_norm_le_Icc {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hf : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖f a - f b‖ ≤ K * |a - b|) :
    LipschitzOnWith ⟨K, hK⟩ f (uIcc 0 T) := fun a ha b hb ↦ by
  rw [uIcc_of_le hT] at ha hb
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
  exact (ENNReal.ofReal_le_ofReal (hf a ha b hb)).trans_eq
    (by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_eq_coe_nnreal hK]; rfl)

private theorem floor_mul_timeStep_mem_loc {N : ℕ} (hN : 1 ≤ N) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ T ∧
    t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ∈ Icc 0 (timeStep N) ∧
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N +
      (t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N) = t := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ t := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg ht.1 hNr.le)
  have h2 : t < ((Nat.floor (t * (N : ℝ)) : ℝ) + 1) * timeStep N := by
    rw [timeStep_def, mul_one_div, lt_div_iff₀ hNr]; exact Nat.lt_floor_add_one (t * (N : ℝ))
  exact ⟨h1.trans ht.2, ⟨by linarith, by linarith⟩, by ring⟩

private theorem eulerLASStep_fst_eq_sum {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) :
    (eulerLASStep N g V s x₀ μ₀ ℓ).1 =
      x₀ + ∑ j ∈ Finset.range ℓ,
        timeStep N • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 := by
  induction ℓ with
  | zero => simp [eulerLASStep_zero]
  | succ k ih =>
    rw [eulerLASStep_succ, Finset.sum_range_succ, ← add_assoc, ← ih]

private theorem eulerLASInterp_fst_eq_sum {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) :
    (eulerLASInterp N g V s x₀ μ₀ ℓ τ).1 =
      x₀ + (∑ j ∈ Finset.range ℓ,
        timeStep N • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2) +
        τ • g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2 := by
  rw [eulerLASInterp_def]; dsimp only; rw [eulerLASStep_fst_eq_sum]

private theorem intervalIntegral_split_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {T : ℝ} (hF : ContinuousOn F (Icc 0 T)) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ u in (0 : ℝ)..t, F u =
      (∑ j ∈ Finset.range (Nat.floor (t * (N : ℝ))),
        ∫ u in ((j : ℝ) * timeStep N)..(((j + 1 : ℕ) : ℝ) * timeStep N), F u) +
      ∫ u in ((Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N)..t, F u := by
  have hΔ : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
  have hint : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable F volume a b :=
    fun a b ha hb ↦ (hF.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsum : ∀ k : ℕ, (k : ℝ) * timeStep N ≤ T →
      ∫ u in (0 : ℝ)..((k : ℝ) * timeStep N), F u =
        ∑ j ∈ Finset.range k,
          ∫ u in ((j : ℝ) * timeStep N)..(((j + 1 : ℕ) : ℝ) * timeStep N), F u := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hk : (k : ℝ) * timeStep N ≤ T :=
        (by push_cast; nlinarith : (k : ℝ) * timeStep N ≤ ((k + 1 : ℕ) : ℝ) * timeStep N).trans hk1
      have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
      have hkm : (k : ℝ) * timeStep N ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hΔ, hk⟩
      have hk1m : ((k + 1 : ℕ) : ℝ) * timeStep N ∈ Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hΔ, hk1⟩
      rw [Finset.sum_range_succ, ← ih hk,
        intervalIntegral.integral_add_adjacent_intervals (hint _ _ h0 hkm) (hint _ _ hkm hk1m)]
  obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc hN ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hℓm : (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ∈ Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hΔ, hℓ⟩
  rw [← hsum _ hℓ,
    intervalIntegral.integral_add_adjacent_intervals (hint _ _ h0 hℓm) (hint _ _ hℓm ht)]

private theorem smooth_compactSupport_bounds {n : ℕ} {f : Euc n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) :
    ∃ M_f L_f B₁ B₂ : ℝ, 0 ≤ M_f ∧ 0 ≤ L_f ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ y, |f y| ≤ M_f) ∧
      (∀ y₁ y₂, |f y₁ - f y₂| ≤ L_f * dist y₁ y₂) ∧
      (∀ y, ‖fderiv ℝ f y‖ ≤ B₁) ∧
      (∀ y₁ y₂, ‖fderiv ℝ f y₁ - fderiv ℝ f y₂‖ ≤ B₂ * dist y₁ y₂) ∧
      (∀ x v : Euc n, ∀ h ≥ (0 : ℝ),
        |f (x + h • v) - f x - h * fderiv ℝ f x v| ≤ B₂ * h ^ 2 * ‖v‖ ^ 2) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := hf_cont.bounded_above_of_compact_support hsupp
  obtain ⟨M₁, hM₁⟩ := hdf_cont.bounded_above_of_compact_support (hsupp.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ := ((hf2.fderiv_right (by norm_num)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support ((hsupp.fderiv ℝ).fderiv ℝ)
  set M_f : ℝ := max M₀ 0
  set B₁ : ℝ := max M₁ 0
  set B₂ : ℝ := max M₂ 0
  have hMf_nn : 0 ≤ M_f := le_max_right _ _
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  have hMf : ∀ y, |f y| ≤ M_f := fun y ↦ by
    rw [← Real.norm_eq_abs]; exact (hM₀ y).trans (le_max_left M₀ 0)
  have hB₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ B₁ := fun y ↦ (hM₁ y).trans (le_max_left _ _)
  have hLf : ∀ y₁ y₂, |f y₁ - f y₂| ≤ B₁ * dist y₁ y₂ := fun y₁ y₂ ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := univ) (fun z _ ↦ hf1.differentiable one_ne_zero z) (fun z _ ↦ hB₁ z) convex_univ
      (mem_univ y₂) (mem_univ y₁)
  have hB₂ : ∀ y₁ y₂, ‖fderiv ℝ f y₁ - fderiv ℝ f y₂‖ ≤ B₂ * dist y₁ y₂ := fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ ↦ (hf2.fderiv_right (by norm_num)).differentiable one_ne_zero z)
      (fun z _ ↦ (hM₂ z).trans (le_max_left _ _)) convex_univ (mem_univ y₂) (mem_univ y₁)
  refine ⟨M_f, B₁, B₁, B₂, hMf_nn, hB₁_nn, hB₁_nn, hB₂_nn, hMf, hLf, hB₁, hB₂, fun x v h hh ↦ ?_⟩
  let φ : ℝ → ℝ := fun u ↦ f (x + u • v)
  let φ' : ℝ → ℝ := fun u ↦ fderiv ℝ f (x + u • v) v
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) h, HasDerivAt φ (φ' u) u := fun u _ ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v u := by
      simpa using ((hasDerivAt_id u).smul_const v).const_add x
    exact (hf1.differentiable one_ne_zero (x + u • v)).hasFDerivAt.comp_hasDerivAt u hline
  have hcont_φ' : Continuous φ' :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := ℝ)).continuous.comp
      ((hdf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).prodMk
        continuous_const)
  have hftc : ∫ u in (0 : ℝ)..h, φ' u = f (x + h • v) - f x := by
    simpa [φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_φ'.intervalIntegrable 0 h)
  have hconst : ∫ _u in (0 : ℝ)..h, fderiv ℝ f x v = h * fderiv ℝ f x v := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have hdiff : f (x + h • v) - f x - h * fderiv ℝ f x v =
      ∫ u in (0 : ℝ)..h, (φ' u - fderiv ℝ f x v) := by
    rw [intervalIntegral.integral_sub (hcont_φ'.intervalIntegrable 0 h)
      intervalIntegrable_const, hftc, hconst]
  rw [hdiff, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u ↦ φ' u - fderiv ℝ f x v) (a := (0 : ℝ)) (b := h)
    (C := B₂ * h * ‖v‖ ^ 2) fun u hu ↦ by
      rw [uIoc_of_le hh] at hu
      have hsub : φ' u - fderiv ℝ f x v = (fderiv ℝ f (x + u • v) - fderiv ℝ f x) v := by
        simp [φ']
      rw [hsub]
      calc ‖(fderiv ℝ f (x + u • v) - fderiv ℝ f x) v‖
          ≤ ‖fderiv ℝ f (x + u • v) - fderiv ℝ f x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (B₂ * dist (x + u • v) x) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hB₂ _ _) (norm_nonneg v)
        _ = B₂ * u * ‖v‖ ^ 2 := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1.le]; ring
        _ ≤ B₂ * h * ‖v‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu.2 hB₂_nn) (sq_nonneg _)
  simpa [abs_of_nonneg hh, show B₂ * h * ‖v‖ ^ 2 * h = B₂ * h ^ 2 * ‖v‖ ^ 2 by ring] using hbd

private theorem norm_velQuantizer_sub_le_loc {n N : ℕ} (hN : 1 ≤ N) {v : Euc n}
    (hv : v ∈ Metric.ball 0 (N : ℝ)) : ‖velQuantizer N v - v‖ ≤ Real.sqrt n * velStep N := by
  obtain ⟨j, _, hvj⟩ := mem_iUnion₂.mp (ball_subset_biUnion_velCell hN hv)
  rw [velQuantizer_eq_of_mem hN hvj, norm_sub_rev]; exact norm_sub_velGridPoint_le hN hvj

private theorem eulerLASInterp_integral_step_err {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hPVF : IsPVF V) {Rbar M_tot Mv : ℝ} (hRbar_N : Rbar ≤ (N : ℝ))
    (hRbar : ∀ μ x, IsCompactFiniteMeasure μ →
      IsCompactFiniteMeasure (s μ x) ∧ (s μ x).support ⊆ Metric.ball 0 Rbar ∧
        (s μ x).real univ ≤ Rbar)
    {x₀ : Euc m} {μ₀ : Measure (Euc n)} {ℓ : ℕ} {τ : ℝ} (hτ : τ ∈ Icc 0 (timeStep N))
    (hcf : IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ ℓ).2)
    (hgrid : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆
      spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hmass : (eulerLASStep N g V s x₀ μ₀ ℓ).2.real univ ≤ M_tot)
    (hvel_ball : ∀ q ∈ (V (eulerLASStep N g V s x₀ μ₀ ℓ).2).support, q.2 ∈ Metric.ball 0 (N : ℝ))
    (hvel_bd : ∀ q ∈ (V (eulerLASStep N g V s x₀ μ₀ ℓ).2).support, ‖q.2‖ ≤ Mv)
    {f : Euc n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {M_f L_f B₁ B₂ : ℝ}
    (hMf_nn : 0 ≤ M_f) (hLf_nn : 0 ≤ L_f) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (hMf : ∀ y, |f y| ≤ M_f) (hLf : ∀ y₁ y₂, |f y₁ - f y₂| ≤ L_f * dist y₁ y₂)
    (hB₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ B₁)
    (htaylor : ∀ x v : Euc n, ∀ h ≥ (0 : ℝ),
      |f (x + h • v) - f x - h * fderiv ℝ f x v| ≤ B₂ * h ^ 2 * ‖v‖ ^ 2) :
    |∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 -
        ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ ℓ).2 -
        τ * (∫ q, fderiv ℝ f q.1 q.2 ∂(V (eulerLASStep N g V s x₀ μ₀ ℓ).2) +
          ∫ y, f y ∂(s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1))| ≤
      τ * (M_tot * (B₂ * (Mv + Real.sqrt n) ^ 2 + B₁ * Real.sqrt n) +
        max L_f M_f * (Real.sqrt n * Rbar)) / (N : ℝ) := by
  set p := eulerLASStep N g V s x₀ μ₀ ℓ
  obtain ⟨hVp_cf, hVp_fst⟩ := isPVF_iff.mp hPVF p.2 hcf
  obtain ⟨hsp_cf, hsp_supp, hsp_mass⟩ := hRbar p.2 p.1 hcf
  have := hcf.isFiniteMeasure; have := hVp_cf.isFiniteMeasure; have := hsp_cf.isFiniteMeasure
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hf_cont : Continuous f := hf.continuous
  have hf_int : ∀ (ρ : Measure (Euc n)) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
    Integrable.of_bound hf_cont.aestronglyMeasurable M_f
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hMf y)
  let qmap : TangentEuc n → TangentEuc n := fun q ↦ (q.1, velQuantizer N q.2)
  let Φ : TangentEuc n → Euc n := fun q ↦ q.1 + τ • q.2
  let Φq : TangentEuc n → Euc n := fun q ↦ q.1 + τ • velQuantizer N q.2
  have hqmap : Measurable qmap :=
    measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  have hΦ : Measurable Φ := measurable_fst.add (measurable_snd.const_smul τ)
  have hΦq : Measurable Φq := hΦ.comp hqmap
  have hmap : (velApprox N (V p.2)).map Φ = (V p.2).map Φq := by
    rw [velApprox_eq_map_velQuantizer hN (hVp_fst.symm ▸ hgrid)
      fun q hq ↦ Metric.ball_subset_closedBall (hvel_ball q hq), Measure.map_map hΦ hqmap]; rfl
  have := Measure.isFiniteMeasure_map (V p.2) Φq
  have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s p.2 p.1)).isFiniteMeasure
  have := isFiniteMeasure_ofReal_smul_loc τ (spaceApprox N (s p.2 p.1))
  have hint_interp : ∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 =
      ∫ q, f (Φq q) ∂(V p.2) + τ * ∫ y, f y ∂(spaceApprox N (s p.2 p.1)) := by
    rw [eulerLASInterp_snd_eq_map_add, hmap,
      integral_add_measure (hf_int _) (hf_int _),
      integral_map hΦq.aemeasurable hf_cont.aestronglyMeasurable,
      integral_smul_measure, ENNReal.toReal_ofReal hτ.1, smul_eq_mul]
  have hint_p : ∫ y, f y ∂p.2 = ∫ q, f q.1 ∂(V p.2) := by
    conv_lhs => rw [← hVp_fst]
    rw [Measure.fst, integral_map measurable_fst.aemeasurable hf_cont.aestronglyMeasurable]
  have hvel_int1 : Integrable (fun q : TangentEuc n ↦ f (Φq q)) (V p.2) :=
    Integrable.of_bound (hf_cont.measurable.comp hΦq).aestronglyMeasurable M_f
      (Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hMf (Φq q))
  have hvel_int2 : Integrable (fun q : TangentEuc n ↦ f q.1) (V p.2) :=
    Integrable.of_bound (hf_cont.comp continuous_fst).aestronglyMeasurable M_f
      (Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hMf q.1)
  have hcont_df : Continuous (fun q : TangentEuc n ↦ fderiv ℝ f q.1 q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := ℝ)).continuous.comp
      ((((hf.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero).comp continuous_fst).prodMk
        continuous_snd)
  have hvel_int3 : Integrable (fun q : TangentEuc n ↦ fderiv ℝ f q.1 q.2) (V p.2) :=
    Integrable.of_bound hcont_df.aestronglyMeasurable (B₁ * Mv) <|
      (ae_mem_support_euc (V p.2)).mono fun q hq ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hB₁ q.1) (hvel_bd q hq) (norm_nonneg _) hB₁_nn)
  set Cvel : ℝ := B₂ * (Mv + Real.sqrt n) ^ 2 + B₁ * Real.sqrt n
  have hCvel_nn : 0 ≤ Cvel := by positivity
  have hvel_err : |∫ q, f (Φq q) ∂(V p.2) - ∫ q, f q.1 ∂(V p.2) -
      τ * ∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2)| ≤ τ * M_tot * Cvel / (N : ℝ) := by
    have hsub_eq : ∫ q, f (Φq q) ∂(V p.2) - ∫ q, f q.1 ∂(V p.2) -
        τ * ∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2) =
        ∫ q, (f (Φq q) - f q.1 - τ * fderiv ℝ f q.1 q.2) ∂(V p.2) := by
      rw [← integral_const_mul, ← integral_sub hvel_int1 hvel_int2]
      exact (integral_sub (hvel_int1.sub hvel_int2) (hvel_int3.const_mul τ)).symm
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hpt : ∀ᵐ q ∂(V p.2), ‖f (Φq q) - f q.1 - τ * fderiv ℝ f q.1 q.2‖ ≤
        τ * Cvel / (N : ℝ) := (ae_mem_support_euc (V p.2)).mono fun q hq ↦ by
      rw [Real.norm_eq_abs]
      have hdecomp : f (Φq q) - f q.1 - τ * fderiv ℝ f q.1 q.2 =
          (f (q.1 + τ • velQuantizer N q.2) - f q.1 - τ * fderiv ℝ f q.1 (velQuantizer N q.2)) +
          τ * fderiv ℝ f q.1 (velQuantizer N q.2 - q.2) := by
        dsimp only [Φq]; rw [map_sub]; ring
      rw [hdecomp]
      have hq_diff : ‖velQuantizer N q.2 - q.2‖ ≤ Real.sqrt n / (N : ℝ) := by
        simpa [velStep_def, div_eq_mul_inv] using norm_velQuantizer_sub_le_loc hN (hvel_ball q hq)
      have hq_norm : ‖velQuantizer N q.2‖ ≤ Mv + Real.sqrt n := by
        have htri : ‖velQuantizer N q.2‖ ≤ ‖velQuantizer N q.2 - q.2‖ + ‖q.2‖ := by
          simpa [sub_add_cancel] using norm_add_le (velQuantizer N q.2 - q.2) q.2
        linarith [div_le_self (Real.sqrt_nonneg n) hN_ge1, hvel_bd q hq]
      have hτ2 : τ ^ 2 ≤ τ / (N : ℝ) := by
        have hτN : τ ≤ 1 / (N : ℝ) := by simpa [timeStep_def] using hτ.2
        calc τ ^ 2 = τ * τ := sq τ
          _ ≤ τ * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hτN hτ.1
          _ = τ / (N : ℝ) := by ring
      have ht1 : |f (q.1 + τ • velQuantizer N q.2) - f q.1 -
          τ * fderiv ℝ f q.1 (velQuantizer N q.2)| ≤
          τ * (B₂ * (Mv + Real.sqrt n) ^ 2) / (N : ℝ) := by
        have hsq : ‖velQuantizer N q.2‖ ^ 2 ≤ (Mv + Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hq_norm 2
        have h1 := htaylor q.1 (velQuantizer N q.2) τ hτ.1
        have h2 : B₂ * τ ^ 2 * ‖velQuantizer N q.2‖ ^ 2 ≤
            B₂ * (τ / (N : ℝ)) * (Mv + Real.sqrt n) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ2 hB₂_nn) hsq (sq_nonneg _)
            (mul_nonneg hB₂_nn (div_nonneg hτ.1 hNr.le))
        linarith [show B₂ * (τ / (N : ℝ)) * (Mv + Real.sqrt n) ^ 2 =
          τ * (B₂ * (Mv + Real.sqrt n) ^ 2) / (N : ℝ) by ring]
      have ht2 : |τ * fderiv ℝ f q.1 (velQuantizer N q.2 - q.2)| ≤
          τ * (B₁ * Real.sqrt n) / (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg hτ.1, ← Real.norm_eq_abs]
        have h1 : ‖fderiv ℝ f q.1 (velQuantizer N q.2 - q.2)‖ ≤ B₁ * (Real.sqrt n / (N : ℝ)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hB₁ q.1) hq_diff (norm_nonneg _) hB₁_nn)
        have h2 := mul_le_mul_of_nonneg_left h1 hτ.1
        linarith [show τ * (B₁ * (Real.sqrt n / (N : ℝ))) =
          τ * (B₁ * Real.sqrt n) / (N : ℝ) by ring]
      have htri := abs_add_le
        (f (q.1 + τ • velQuantizer N q.2) - f q.1 - τ * fderiv ℝ f q.1 (velQuantizer N q.2))
        (τ * fderiv ℝ f q.1 (velQuantizer N q.2 - q.2))
      have hsum : τ * (B₂ * (Mv + Real.sqrt n) ^ 2) / (N : ℝ) +
          τ * (B₁ * Real.sqrt n) / (N : ℝ) = τ * Cvel / (N : ℝ) := by dsimp only [Cvel]; ring
      linarith
    have hVp_mass : (V p.2).real univ = p.2.real univ := by
      rw [Measure.real, Measure.real,
        (Measure.fst_univ (ρ := V p.2)).symm.trans (congrArg (· univ) hVp_fst)]
    calc ‖∫ q, (f (Φq q) - f q.1 - τ * fderiv ℝ f q.1 q.2) ∂(V p.2)‖
        ≤ ∫ q, ‖f (Φq q) - f q.1 - τ * fderiv ℝ f q.1 q.2‖ ∂(V p.2) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (τ * Cvel / (N : ℝ)) ∂(V p.2) :=
          integral_mono_ae ((hvel_int1.sub hvel_int2).sub (hvel_int3.const_mul τ)).norm
            (integrable_const _) hpt
      _ = (V p.2).real univ * (τ * Cvel / (N : ℝ)) := by rw [integral_const, smul_eq_mul]
      _ ≤ M_tot * (τ * Cvel / (N : ℝ)) := by
          rw [hVp_mass]
          exact mul_le_mul_of_nonneg_right hmass (div_nonneg (mul_nonneg hτ.1 hCvel_nn) hNr.le)
      _ = τ * M_tot * Cvel / (N : ℝ) := by ring
  have hsrc_err : |τ * ∫ y, f y ∂(spaceApprox N (s p.2 p.1)) - τ * ∫ y, f y ∂(s p.2 p.1)| ≤
      τ * (max L_f M_f * (Real.sqrt n * Rbar)) / (N : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1]
    have hgw := abs_integral_sub_le_gWassDist (spaceApprox N (s p.2 p.1)) (s p.2 p.1)
      hLf_nn hMf_nn hMf hLf
    have hsp := gWassDist_spaceApprox_le hN hsp_cf
      (hsp_supp.trans (Metric.ball_subset_ball hRbar_N))
    have hstep_le : spaceStep N ≤ 1 / (N : ℝ) := by
      rw [spaceStep_def]; exact one_div_le_one_div_of_le hNr (by nlinarith)
    have hsp' : Real.sqrt n * spaceStep N * (s p.2 p.1).real univ ≤
        Real.sqrt n * Rbar / (N : ℝ) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hstep_le (Real.sqrt_nonneg n))
        hsp_mass ENNReal.toReal_nonneg (by positivity)
      linarith [show Real.sqrt n * (1 / (N : ℝ)) * Rbar = Real.sqrt n * Rbar / (N : ℝ) by ring]
    have hmax_nn : 0 ≤ max L_f M_f := le_trans hLf_nn (le_max_left _ _)
    have hcomb := mul_le_mul_of_nonneg_left
      (hgw.trans (mul_le_mul_of_nonneg_left (hsp.trans hsp') hmax_nn)) hτ.1
    linarith [show τ * (max L_f M_f * (Real.sqrt n * Rbar / (N : ℝ))) =
      τ * (max L_f M_f * (Real.sqrt n * Rbar)) / (N : ℝ) by ring]
  rw [hint_interp, hint_p]
  have hsplit : (∫ q, f (Φq q) ∂(V p.2) + τ * ∫ y, f y ∂(spaceApprox N (s p.2 p.1))) -
      ∫ q, f q.1 ∂(V p.2) -
      τ * (∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2) + ∫ y, f y ∂(s p.2 p.1)) =
      (∫ q, f (Φq q) ∂(V p.2) - ∫ q, f q.1 ∂(V p.2) - τ * ∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2)) +
      (τ * ∫ y, f y ∂(spaceApprox N (s p.2 p.1)) - τ * ∫ y, f y ∂(s p.2 p.1)) := by ring
  rw [hsplit]
  have htri := abs_add_le
    (∫ q, f (Φq q) ∂(V p.2) - ∫ q, f q.1 ∂(V p.2) - τ * ∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2))
    (τ * ∫ y, f y ∂(spaceApprox N (s p.2 p.1)) - τ * ∫ y, f y ∂(s p.2 p.1))
  have hrhs : τ * M_tot * Cvel / (N : ℝ) +
      τ * (max L_f M_f * (Real.sqrt n * Rbar)) / (N : ℝ) =
      τ * (M_tot * Cvel + max L_f M_f * (Real.sqrt n * Rbar)) / (N : ℝ) := by ring
  linarith

/-! ### 2. Repaired Lemma 3.7: Uniform Limit of Euler-LAS Solves the Coupled ODE-MDE -/

/-- Repaired Lemma 3.7: any uniform `stateDist` limit `(x, μ)` on `[0, T]` of a subsequence of
Euler-LAS curves solves the coupled ODE-MDE system (`IsODEMDESolution`). -/
theorem lemma_3_7_limit_isODEMDESolution {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {T : ℝ} (hT : 0 < T)
    {x₀ : Euc m} {μ₀ : Measure (Euc n)} (hμ₀ : IsCompactFiniteMeasure μ₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {x : ℝ → Euc m} {μ : ℝ → Measure (Euc n)}
    (hμ : ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (μ t))
    (hconv : ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
      stateDist (eulerLASCurve (φ k) g V s x₀ μ₀ t) (x t, μ t) < ε) :
    IsODEMDESolution g V s T x₀ μ₀ x μ := by
  have := hμ₀.isFiniteMeasure
  obtain ⟨Rbar, hRbar_pos, hRbar⟩ := hA.bound_s
  obtain ⟨R, hR_pos, hμ₀_supp⟩ := hμ₀.exists_support_subset_ball
  set M : ℝ := max ‖x₀‖ (μ₀.real univ) + 1
  have hM_pos : 0 < M := by positivity
  have hx₀_le : ‖x₀‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖x₀‖ (μ₀.real univ)]
  have hμ₀_mass : μ₀.real univ ≤ M := by dsimp only [M]; linarith [le_max_right ‖x₀‖ (μ₀.real univ)]
  obtain ⟨C_V, hCV_pos, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N_bd,
    hNbd_1, hRtot_N, hCV_N, hbd⟩ := lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR_pos hM_pos
  obtain ⟨L_t, hLt_pos, N_lip, hNlip_1, hlip_curve⟩ :=
    eulerLASCurve_lipschitz_time hA hT hR_pos hM_pos
  set N₀ : ℕ := max (max N_bd N_lip) (max (Nat.ceil R) (Nat.ceil Rbar))
  have hN₀_bd : N_bd ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hN₀_lip : N_lip ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hN₀_1 : 1 ≤ N₀ := hNbd_1.trans hN₀_bd
  have hR_N₀ : R ≤ (N₀ : ℝ) :=
    (Nat.le_ceil R).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hRbar_N₀ : Rbar ≤ (N₀ : ℝ) :=
    (Nat.le_ceil Rbar).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hφ_ge : ∀ k ≥ N₀, N₀ ≤ φ k := fun k hk ↦ hk.trans (hφ.id_le k)
  -- Helper: pointwise convergence of stateDist and bounds of Euler-LAS curves at `φ k`
  have hbd_cur : ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      IsCompactFiniteMeasure (eulerLASCurve N g V s x₀ μ₀ t).2 ∧
      (eulerLASCurve N g V s x₀ μ₀ t).2.real univ ≤ M_tot ∧
      (eulerLASCurve N g V s x₀ μ₀ t).2.support ⊆ Metric.ball 0 R_tot ∧
      ‖(eulerLASCurve N g V s x₀ μ₀ t).1‖ ≤ X_tot := fun N hN t ht ↦ by
    obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc (hN₀_1.trans hN) ht
    have h := hbd N (hN₀_bd.trans hN) x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass _ hℓ _ hτ
    rw [eulerLASCurve_def]
    exact ⟨h.2.1, h.2.2.2.1.trans h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hstep_eq_cur : ∀ N ≥ N₀, ∀ j : ℕ, (j : ℝ) * timeStep N ≤ T →
      eulerLASCurve N g V s x₀ μ₀ ((j : ℝ) * timeStep N) = eulerLASStep N g V s x₀ μ₀ j := by
    intro N hN j hj
    have hN1 : 1 ≤ N := hN₀_1.trans hN
    have hNr : (0 : ℝ) < (N : ℝ) := by positivity
    have hΔ : 0 < timeStep N := by rw [timeStep_def]; positivity
    have hmul : ((j : ℝ) * timeStep N) * (N : ℝ) = (j : ℝ) := by
      rw [timeStep_def]; field_simp [hNr.ne']
    rw [eulerLASCurve_def, hmul, Nat.floor_natCast, sub_self]
    have h0 := hbd N (hN₀_bd.trans hN) x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass j hj 0 ⟨le_rfl, hΔ.le⟩
    exact eulerLASInterp_zero_eq hN1 hA.isPVF x₀ μ₀ j h0.1 h0.2.2.1 fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [h0.2.2.2.2.2.2.2.1 q hq, hCV_N.trans (Nat.cast_le.mpr (hN₀_bd.trans hN))]
  have htend_pt : ∀ t ∈ Icc 0 T,
      Tendsto (fun k ↦ stateDist (eulerLASCurve (φ k) g V s x₀ μ₀ t) (x t, μ t)) atTop (𝓝 0) :=
    fun t ht ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := hconv ε hε
      exact ⟨K, fun k hk ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (stateDist_nonneg _ _)] using hK k hk t ht⟩
  -- Limit properties of `(x, μ)`: Lipschitz in time, bounded norm, bounded mass, compact support
  have hlim_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      stateDist (x t₁, μ t₁) (x t₂, μ t₂) ≤ L_t * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have := (hμ t₁ ht₁).isFiniteMeasure; have := (hμ t₂ ht₂).isFiniteMeasure
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := hconv (ε / 2) (half_pos hε)
    set k := max K N₀
    have hN : N₀ ≤ φ k := hφ_ge k (le_max_right K N₀)
    have := (hbd_cur (φ k) hN t₁ ht₁).1.isFiniteMeasure
    have := (hbd_cur (φ k) hN t₂ ht₂).1.isFiniteMeasure
    have h1 := stateDist_triangle (x t₁, μ t₁) (eulerLASCurve (φ k) g V s x₀ μ₀ t₁) (x t₂, μ t₂)
    rw [stateDist_comm (x t₁, μ t₁) (eulerLASCurve (φ k) g V s x₀ μ₀ t₁)] at h1
    have h2 := stateDist_triangle (eulerLASCurve (φ k) g V s x₀ μ₀ t₁)
      (eulerLASCurve (φ k) g V s x₀ μ₀ t₂) (x t₂, μ t₂)
    linarith [hK k (le_max_left K N₀) t₁ ht₁, hK k (le_max_left K N₀) t₂ ht₂,
      hlip_curve (φ k) (hN₀_lip.trans hN) x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass t₁ ht₁ t₂ ht₂]
  have hlim_x_bd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ X_tot := fun t ht ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := hconv ε hε; set k := max K N₀; have hN := hφ_ge k (le_max_right K N₀)
    have hdist := hK k (le_max_left K N₀) t ht; rw [stateDist_def] at hdist
    have htri : ‖x t‖ ≤ ‖(eulerLASCurve (φ k) g V s x₀ μ₀ t).1 - x t‖ +
        ‖(eulerLASCurve (φ k) g V s x₀ μ₀ t).1‖ := by
      have := norm_add_le (x t - (eulerLASCurve (φ k) g V s x₀ μ₀ t).1)
        (eulerLASCurve (φ k) g V s x₀ μ₀ t).1
      rw [sub_add_cancel, norm_sub_rev] at this; exact this
    linarith [(hbd_cur (φ k) hN t ht).2.2.2,
      gWassDist_nonneg (eulerLASCurve (φ k) g V s x₀ μ₀ t).2 (μ t)]
  have hlim_mass : ∀ t ∈ Icc 0 T, (μ t).real univ ≤ M_tot := fun t ht ↦ by
    have := (hμ t ht).isFiniteMeasure
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := hconv ε hε; set k := max K N₀; have hN := hφ_ge k (le_max_right K N₀)
    have := (hbd_cur (φ k) hN t ht).1.isFiniteMeasure
    have hdist := hK k (le_max_left K N₀) t ht; rw [stateDist_def] at hdist
    have habs := abs_measureReal_sub_le_gWassDist (eulerLASCurve (φ k) g V s x₀ μ₀ t).2 (μ t)
    linarith [(hbd_cur (φ k) hN t ht).2.1, neg_le_of_abs_le habs,
      norm_nonneg ((eulerLASCurve (φ k) g V s x₀ μ₀ t).1 - x t)]
  have hlim_supp : ∀ t ∈ Icc 0 T, (μ t).support ⊆ Metric.closedBall 0 R_tot := fun t ht ↦ by
    have := (hμ t ht).isFiniteMeasure
    have : ∀ k, IsFiniteMeasure (eulerLASCurve (φ (k + N₀)) g V s x₀ μ₀ t).2 := fun k ↦
      (hbd_cur (φ (k + N₀)) (hφ_ge (k + N₀) (Nat.le_add_left N₀ k)) t ht).1.isFiniteMeasure
    have hWg : Tendsto (fun k ↦ gWassDist (eulerLASCurve (φ (k + N₀)) g V s x₀ μ₀ t).2 (μ t))
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ gWassDist_nonneg _ _)
        (fun k ↦ by
          have hn := norm_nonneg ((eulerLASCurve (φ (k + N₀)) g V s x₀ μ₀ t).1 - x t)
          dsimp only [Function.comp_apply]; rw [stateDist_def]; linarith)
        ((htend_pt t ht).comp (tendsto_add_atTop_nat N₀))
    exact (support_subset_closedBall_of_tendsto_gWassDist (fun k ↦
      (hbd_cur (φ (k + N₀)) (hφ_ge (k + N₀) (Nat.le_add_left N₀ k)) t ht).2.2.1.trans
        Metric.ball_subset_closedBall) hWg).1
  -- Initial condition `μ 0 = μ₀`
  have hμ0_eq : μ 0 = μ₀ := by
    have h0m : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have := (hμ 0 h0m).isFiniteMeasure
    refine (gWassDist_eq_zero_iff (μ 0) μ₀).mp (le_antisymm ?_ (gWassDist_nonneg _ _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := hconv (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (Real.sqrt n * M / (ε / 2))
    set k := max (max K₁ K₂) N₀
    have hN : N₀ ≤ φ k := hφ_ge k (le_max_right _ _)
    have hN1 : 1 ≤ φ k := hN₀_1.trans hN
    have hNr : (0 : ℝ) < (φ k : ℝ) := by positivity
    have hcur0 : eulerLASCurve (φ k) g V s x₀ μ₀ 0 = (x₀, spaceApprox (φ k) μ₀) := by
      have := hstep_eq_cur (φ k) hN 0 (by simp [hT.le])
      simpa [eulerLASStep_zero] using this
    have := (isCompactFiniteMeasure_spaceApprox (N := φ k) (μ := μ₀)).isFiniteMeasure
    have hdist := hK₁ k ((le_max_left K₁ K₂).trans (le_max_left _ _)) 0 h0m
    rw [hcur0, stateDist_def] at hdist
    have hsp := gWassDist_spaceApprox_le hN1 hμ₀
      (hμ₀_supp.trans (Metric.ball_subset_ball (hR_N₀.trans (Nat.cast_le.mpr hN))))
    have hstep_le : spaceStep (φ k) ≤ 1 / (φ k : ℝ) := by
      rw [spaceStep_def]; exact one_div_le_one_div_of_le hNr (by
        have h1 : (1 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hN1
        nlinarith)
    have hk_gt : Real.sqrt n * M / (ε / 2) < (φ k : ℝ) :=
      hK₂.trans_le (Nat.cast_le.mpr (((le_max_right K₁ K₂).trans (le_max_left _ _)).trans
        (hφ.id_le k)))
    have hsp_lt : Real.sqrt n * spaceStep (φ k) * μ₀.real univ < ε / 2 := by
      have h1 : Real.sqrt n * spaceStep (φ k) * μ₀.real univ ≤ Real.sqrt n * M / (φ k : ℝ) := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hstep_le (Real.sqrt_nonneg n))
          hμ₀_mass ENNReal.toReal_nonneg (by positivity)
        linarith [show Real.sqrt n * (1 / (φ k : ℝ)) * M = Real.sqrt n * M / (φ k : ℝ) by ring]
      have h2 : Real.sqrt n * M / (φ k : ℝ) < ε / 2 :=
        (div_lt_iff₀ hNr).mpr (by linarith [(div_lt_iff₀ (half_pos hε)).mp hk_gt])
      linarith
    have htri := gWassDist_triangle continuous_edist.measurable (μ 0) (spaceApprox (φ k) μ₀) μ₀
    rw [gWassDist_comm continuous_edist.measurable (μ 0) (spaceApprox (φ k) μ₀)] at htri
    linarith [norm_nonneg (x₀ - x 0)]
  -- 1. Absolute continuity of `x` on `[0, T]`
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    (lipschitzOnWith_of_norm_le_Icc hT.le hLt_pos.le fun a ha b hb ↦ by
      have h := hlim_lip a ha b hb; rw [stateDist_def] at h
      linarith [gWassDist_nonneg (μ a) (μ b)]).absolutelyContinuousOnInterval
  -- 2. ODE integral identity `x t = x₀ + ∫ τ in 0..t, g (x τ) (μ τ)`
  set R_g : ℝ := max X_tot (R_tot + 1)
  have hRg_pos : 0 < R_g := hXtot_pos.trans_le (le_max_left _ _)
  obtain ⟨L_g, hLg_pos, hLg⟩ := hA.lip_g R_g hRg_pos
  have hg_lip_on : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ‖g (x t₁) (μ t₁) - g (x t₂) (μ t₂)‖ ≤ (L_g * L_t) * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have h1 := hLg (x t₁) (x t₂) (μ t₁) (μ t₂) (hμ t₁ ht₁) (hμ t₂ ht₂)
      ((hlim_x_bd t₁ ht₁).trans (le_max_left _ _)) ((hlim_x_bd t₂ ht₂).trans (le_max_left _ _))
      ((hlim_supp t₁ ht₁).trans ((Metric.closedBall_subset_ball (lt_add_one R_tot)).trans
        (Metric.ball_subset_ball (le_max_right _ _))))
      ((hlim_supp t₂ ht₂).trans ((Metric.closedBall_subset_ball (lt_add_one R_tot)).trans
        (Metric.ball_subset_ball (le_max_right _ _))))
    have h2 := hlim_lip t₁ ht₁ t₂ ht₂; rw [stateDist_def] at h2
    calc ‖g (x t₁) (μ t₁) - g (x t₂) (μ t₂)‖
        ≤ L_g * (‖x t₁ - x t₂‖ + gWassDist (μ t₁) (μ t₂)) := h1
      _ ≤ L_g * (L_t * |t₁ - t₂|) := mul_le_mul_of_nonneg_left h2 hLg_pos.le
      _ = (L_g * L_t) * |t₁ - t₂| := by ring
  have hg_cont : ContinuousOn (fun τ ↦ g (x τ) (μ τ)) (Icc 0 T) := by
    have hlip := lipschitzOnWith_of_norm_le_Icc hT.le (by positivity) hg_lip_on
    rw [uIcc_of_le hT.le] at hlip; exact hlip.continuousOn
  have hx_ode : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, g (x τ) (μ τ) := fun t ht ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_eq_norm]
    let δ : ℝ := ε / (2 * (1 + T * L_g))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨K₁, hK₁⟩ := hconv δ hδ
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (T * L_g * L_t / (ε / 2))
    set k := max (max K₁ K₂) N₀
    set N := φ k
    have hN : N₀ ≤ N := hφ_ge k (le_max_right _ _)
    have hN1 : 1 ≤ N := hN₀_1.trans hN
    have hNr : (0 : ℝ) < (N : ℝ) := by positivity
    have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
    obtain ⟨hℓ, hτ, hsum_t⟩ := floor_mul_timeStep_mem_loc hN1 ht
    set ℓ := Nat.floor (t * (N : ℝ))
    have hcell_err : ∀ (j : ℕ) (a b : ℝ), a = (j : ℝ) * timeStep N →
        a ≤ b → b ≤ a + timeStep N → b ∈ Icc 0 T →
        ‖(b - a) • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 -
          ∫ u in a..b, g (x u) (μ u)‖ ≤
          (b - a) * (L_g * (L_t / (N : ℝ) + δ)) := by
      intro j a b ha hab hba hb
      have ha_mem : a ∈ Icc 0 T := ⟨by rw [ha]; positivity, hab.trans hb.2⟩
      have hconst : (b - a) • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 =
          ∫ _u in a..b, g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 := by
        simp [intervalIntegral.integral_const]
      have hint_g : IntervalIntegrable (fun u ↦ g (x u) (μ u)) volume a b :=
        (hg_cont.mono (uIcc_subset_Icc ha_mem hb)).intervalIntegrable
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint_g]
      have hcur_a : eulerLASCurve N g V s x₀ μ₀ a = eulerLASStep N g V s x₀ μ₀ j :=
        ha ▸ hstep_eq_cur N hN j (ha ▸ ha_mem.2)
      have hbd_a := hbd_cur N hN a ha_mem; rw [hcur_a] at hbd_a
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := L_g * (L_t / (N : ℝ) + δ)) fun u hu ↦ by
          rw [uIoc_of_le hab] at hu
          have hu_mem : u ∈ Icc 0 T := ⟨ha_mem.1.trans hu.1.le, hu.2.trans hb.2⟩
          have := hbd_a.1.isFiniteMeasure
          have := (hbd_cur N hN u hu_mem).1.isFiniteMeasure
          have := (hμ u hu_mem).isFiniteMeasure
          have h1 := hLg (eulerLASStep N g V s x₀ μ₀ j).1 (x u)
            (eulerLASStep N g V s x₀ μ₀ j).2 (μ u) hbd_a.1 (hμ u hu_mem)
            (hbd_a.2.2.2.trans (le_max_left _ _)) ((hlim_x_bd u hu_mem).trans (le_max_left _ _))
            (hbd_a.2.2.1.trans (Metric.ball_subset_ball ((lt_add_one R_tot).le.trans
              (le_max_right _ _))))
            ((hlim_supp u hu_mem).trans ((Metric.closedBall_subset_ball (lt_add_one R_tot)).trans
              (Metric.ball_subset_ball (le_max_right _ _))))
          have htri := stateDist_triangle (eulerLASStep N g V s x₀ μ₀ j)
            (eulerLASCurve N g V s x₀ μ₀ u) (x u, μ u)
          have hlip_u := hlip_curve N (hN₀_lip.trans hN) x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass
            a ha_mem u hu_mem
          have hdist_u := hK₁ k ((le_max_left K₁ K₂).trans (le_max_left _ _)) u hu_mem
          have hau : |a - u| ≤ 1 / (N : ℝ) := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
            have : timeStep N = 1 / (N : ℝ) := timeStep_def N
            linarith [hu.2, hba]
          have hsd_le : stateDist (eulerLASStep N g V s x₀ μ₀ j) (x u, μ u) ≤
              L_t / (N : ℝ) + δ := by
            rw [hcur_a] at hlip_u
            change stateDist (eulerLASCurve N g V s x₀ μ₀ u) (x u, μ u) < δ at hdist_u
            have := mul_le_mul_of_nonneg_left hau hLt_pos.le
            linarith [htri, hlip_u, hdist_u, this,
              show L_t * (1 / (N : ℝ)) = L_t / (N : ℝ) by ring]
          have h1' : ‖g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 -
              g (x u) (μ u)‖ ≤
              L_g * stateDist (eulerLASStep N g V s x₀ μ₀ j) (x u, μ u) := by
            simpa [stateDist_def] using h1
          exact h1'.trans (mul_le_mul_of_nonneg_left hsd_le hLg_pos.le)
      simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hnorm
    have hsplit_int := intervalIntegral_split_grid hg_cont hN1 ht
    have hcur_fst : (eulerLASCurve N g V s x₀ μ₀ t).1 =
        x₀ + (∑ j ∈ Finset.range ℓ,
          timeStep N • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2) +
          (t - (ℓ : ℝ) * timeStep N) •
            g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2 := by
      rw [eulerLASCurve_def]; exact eulerLASInterp_fst_eq_sum N g V s x₀ μ₀ ℓ _
    have hdiff_eq : (eulerLASCurve N g V s x₀ μ₀ t).1 -
        (x₀ + ∫ u in (0 : ℝ)..t, g (x u) (μ u)) =
        (∑ j ∈ Finset.range ℓ,
          (timeStep N • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 -
            ∫ u in ((j : ℝ) * timeStep N)..(((j + 1 : ℕ) : ℝ) * timeStep N), g (x u) (μ u))) +
        ((t - (ℓ : ℝ) * timeStep N) •
            g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2 -
          ∫ u in ((ℓ : ℝ) * timeStep N)..t, g (x u) (μ u)) := by
      rw [hcur_fst, hsplit_int, Finset.sum_sub_distrib]; abel
    have hsum_norm : ‖(eulerLASCurve N g V s x₀ μ₀ t).1 -
        (x₀ + ∫ u in (0 : ℝ)..t, g (x u) (μ u))‖ ≤
        t * (L_g * (L_t / (N : ℝ) + δ)) := by
      rw [hdiff_eq]
      have h1 : ‖∑ j ∈ Finset.range ℓ,
          (timeStep N • g (eulerLASStep N g V s x₀ μ₀ j).1 (eulerLASStep N g V s x₀ μ₀ j).2 -
            ∫ u in ((j : ℝ) * timeStep N)..(((j + 1 : ℕ) : ℝ) * timeStep N), g (x u) (μ u))‖ ≤
          ∑ _j ∈ Finset.range ℓ, timeStep N * (L_g * (L_t / (N : ℝ) + δ)) :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
          have hj1 : ((j + 1 : ℕ) : ℝ) * timeStep N ≤ (ℓ : ℝ) * timeStep N :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj)) hΔ_pos.le
          have hsub : ((j + 1 : ℕ) : ℝ) * timeStep N - (j : ℝ) * timeStep N = timeStep N := by
            push_cast; ring
          have hc := hcell_err j ((j : ℝ) * timeStep N) (((j + 1 : ℕ) : ℝ) * timeStep N)
            rfl (by linarith) (by linarith)
            ⟨mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le, hj1.trans hℓ⟩
          rwa [hsub] at hc
      have h2 := hcell_err ℓ ((ℓ : ℝ) * timeStep N) t rfl (by linarith [hτ.1])
        (by linarith [hτ.2]) ht
      have hsum_c : (∑ _j ∈ Finset.range ℓ, timeStep N * (L_g * (L_t / (N : ℝ) + δ))) =
          ((ℓ : ℝ) * timeStep N) * (L_g * (L_t / (N : ℝ) + δ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      refine (norm_add_le _ _).trans ?_
      linarith only [h1, h2, hsum_c,
        show ((ℓ : ℝ) * timeStep N) * (L_g * (L_t / (N : ℝ) + δ)) +
          (t - (ℓ : ℝ) * timeStep N) * (L_g * (L_t / (N : ℝ) + δ)) =
          t * (L_g * (L_t / (N : ℝ) + δ)) by ring]
    have hxt_cur : ‖x t - (eulerLASCurve N g V s x₀ μ₀ t).1‖ < δ := by
      have h := hK₁ k ((le_max_left K₁ K₂).trans (le_max_left _ _)) t ht
      rw [stateDist_def, norm_sub_rev] at h
      linarith [gWassDist_nonneg (eulerLASCurve N g V s x₀ μ₀ t).2 (μ t)]
    have htri_x : ‖x t - (x₀ + ∫ u in (0 : ℝ)..t, g (x u) (μ u))‖ ≤
        ‖x t - (eulerLASCurve N g V s x₀ μ₀ t).1‖ +
        ‖(eulerLASCurve N g V s x₀ μ₀ t).1 - (x₀ + ∫ u in (0 : ℝ)..t, g (x u) (μ u))‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x t - (eulerLASCurve N g V s x₀ μ₀ t).1)
        ((eulerLASCurve N g V s x₀ μ₀ t).1 - (x₀ + ∫ u in (0 : ℝ)..t, g (x u) (μ u)))
    have hN_gt : T * L_g * L_t / (ε / 2) < (N : ℝ) :=
      hK₂.trans_le (Nat.cast_le.mpr (((le_max_right K₁ K₂).trans (le_max_left _ _)).trans
        (hφ.id_le k)))
    have ht_bd : t * (L_g * (L_t / (N : ℝ) + δ)) ≤ T * (L_g * (L_t / (N : ℝ) + δ)) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hterm1 : T * L_g * L_t / (N : ℝ) < ε / 2 :=
      (div_lt_iff₀ hNr).mpr (by linarith [(div_lt_iff₀ (half_pos hε)).mp hN_gt])
    have hterm2 : (1 + T * L_g) * δ = ε / 2 := by
      dsimp only [δ]; field_simp [show (1 + T * L_g) ≠ 0 by positivity]
    have halg : δ + T * (L_g * (L_t / (N : ℝ) + δ)) =
        T * L_g * L_t / (N : ℝ) + (1 + T * L_g) * δ := by ring
    linarith
  -- 3. Weak MDE identity for every test function `f ∈ C_c^∞(ℝ^n)`
  refine isODEMDESolution_iff.mpr ⟨hx_ac, hx_ode, hμ0_eq,
    ⟨M_tot, hMtot_pos, fun t ht ↦ ⟨hμ t ht, hlim_mass t ht⟩⟩, fun f hf hsupp ↦ ?_⟩
  obtain ⟨M_f, L_f, B₁, B₂, hMf_nn, hLf_nn, hB₁_nn, hB₂_nn, hMf, hLf, hB₁, _, htaylor⟩ :=
    smooth_compactSupport_bounds hf hsupp
  obtain ⟨K_V, hKV_pos, hKV⟩ := hA.lip_V (R_tot + 1) (by positivity)
  obtain ⟨C_f, hCf_pos, hCf⟩ := abs_integral_fderiv_V_sub_le hA.isPVF hA.sublinear_V
    hRtot_pos.le hKV_pos.le hf hsupp
  obtain ⟨M_s, hMs_pos, hMs⟩ := hA.lip_s
  obtain ⟨C_V', hCV'_pos, hCV'⟩ := isSupportSublinear_iff.mp hA.sublinear_V
  have hcont_df : Continuous (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := ℝ)).continuous.comp
      ((((hf.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero).comp continuous_fst).prodMk
        continuous_snd)
  -- (a) Integrability of `∇f · v` against `V(μ t)` for every `t ∈ Icc 0 T`
  have hint_V : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      Integrable (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) (V (μ t)) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      have hVt := (isPVF_iff.mp hA.isPVF (μ t) (hμ t ht)).1
      have := hVt.isFiniteMeasure
      exact Integrable.of_bound hcont_df.aestronglyMeasurable (B₁ * (C_V' * (1 + R_tot))) <|
        (ae_mem_support_euc (V (μ t))).mono fun p hp ↦
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hB₁ p.1) (hCV' (μ t) (hμ t ht) R_tot hRtot_pos.le (hlim_supp t ht) p hp)
              (norm_nonneg _) hB₁_nn)
  -- (b) Continuity & integrability of the source integral and total RHS `F`
  set L_F : ℝ := C_f + max L_f M_f * M_s
  have hLF_pos : 0 < L_F := by positivity
  let F : ℝ → ℝ := fun τ ↦
    ∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ τ)) + ∫ y, f y ∂(s (μ τ) (x τ))
  have hsrc_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |∫ y, f y ∂(s (μ t₁) (x t₁)) - ∫ y, f y ∂(s (μ t₂) (x t₂))| ≤
        (max L_f M_f * M_s * L_t) * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have := (hRbar (μ t₁) (x t₁) (hμ t₁ ht₁)).1.isFiniteMeasure
    have := (hRbar (μ t₂) (x t₂) (hμ t₂ ht₂)).1.isFiniteMeasure
    have h1 := abs_integral_sub_le_gWassDist (s (μ t₁) (x t₁)) (s (μ t₂) (x t₂))
      hLf_nn hMf_nn hMf hLf
    have h2 := hMs (x t₁) (x t₂) (μ t₁) (μ t₂) (hμ t₁ ht₁) (hμ t₂ ht₂)
    have h3 := hlim_lip t₁ ht₁ t₂ ht₂; rw [stateDist_def] at h3
    have hmax_nn : 0 ≤ max L_f M_f := le_trans hLf_nn (le_max_left _ _)
    calc |∫ y, f y ∂(s (μ t₁) (x t₁)) - ∫ y, f y ∂(s (μ t₂) (x t₂))|
        ≤ max L_f M_f * gWassDist (s (μ t₁) (x t₁)) (s (μ t₂) (x t₂)) := h1
      _ ≤ max L_f M_f * (M_s * (L_t * |t₁ - t₂|)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hMs_pos.le)) hmax_nn
      _ = (max L_f M_f * M_s * L_t) * |t₁ - t₂| := by ring
  have hsrc_cont : ContinuousOn (fun τ ↦ ∫ y, f y ∂(s (μ τ) (x τ))) (Icc 0 T) := by
    have hlip := lipschitzOnWith_of_norm_le_Icc hT.le (by positivity : 0 ≤ max L_f M_f * M_s * L_t)
      fun a ha b hb ↦ by
        rw [Real.norm_eq_abs]; exact hsrc_lip a ha b hb
    rw [uIcc_of_le hT.le] at hlip; exact hlip.continuousOn
  have hsrc_int : IntegrableOn (fun τ ↦ ∫ y, f y ∂(s (μ τ) (x τ))) (Icc 0 T) volume :=
    hsrc_cont.integrableOn_Icc
  have hF_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |F t₁ - F t₂| ≤ (L_F * L_t) * |t₁ - t₂| :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      have h1 := hCf (μ t₁) (μ t₂) (hμ t₁ ht₁) (hμ t₂ ht₂) (hlim_supp t₁ ht₁) (hlim_supp t₂ ht₂)
        (hKV (μ t₁) (μ t₂) (hμ t₁ ht₁) (hμ t₂ ht₂)
          ((hlim_supp t₁ ht₁).trans (Metric.closedBall_subset_ball (lt_add_one R_tot)))
          ((hlim_supp t₂ ht₂).trans (Metric.closedBall_subset_ball (lt_add_one R_tot))))
      have h2 := hsrc_lip t₁ ht₁ t₂ ht₂
      have h3 := hlim_lip t₁ ht₁ t₂ ht₂; rw [stateDist_def] at h3
      have hgw : gWassDist (μ t₁) (μ t₂) ≤ L_t * |t₁ - t₂| := by
        linarith [norm_nonneg (x t₁ - x t₂)]
      have htri := abs_add_le
        (∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t₁)) - ∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t₂)))
        (∫ y, f y ∂(s (μ t₁) (x t₁)) - ∫ y, f y ∂(s (μ t₂) (x t₂)))
      have hsplit : F t₁ - F t₂ =
          (∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t₁)) - ∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t₂))) +
          (∫ y, f y ∂(s (μ t₁) (x t₁)) - ∫ y, f y ∂(s (μ t₂) (x t₂))) := by dsimp only [F]; ring
      rw [hsplit]
      have hcf_bd := h1.trans (mul_le_mul_of_nonneg_left hgw hCf_pos.le)
      dsimp only [L_F]; linarith
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hlip := lipschitzOnWith_of_norm_le_Icc hT.le (by positivity : 0 ≤ L_F * L_t)
      fun a ha b hb ↦ by
        rw [Real.norm_eq_abs]; exact hF_lip a ha b hb
    rw [uIcc_of_le hT.le] at hlip; exact hlip.continuousOn
  -- (c) Absolute continuity of `t ↦ ∫ f d(μ t)` on `[0, T]`
  have hμf_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ y, f y ∂(μ t)) 0 T :=
    (lipschitzOnWith_of_norm_le_Icc hT.le (by positivity : 0 ≤ max L_f M_f * L_t)
      fun a ha b hb ↦ by
        have := (hμ a ha).isFiniteMeasure; have := (hμ b hb).isFiniteMeasure
        have h1 := abs_integral_sub_le_gWassDist (μ a) (μ b) hLf_nn hMf_nn hMf hLf
        have h2 := hlim_lip a ha b hb; rw [stateDist_def] at h2
        have hgw : gWassDist (μ a) (μ b) ≤ L_t * |a - b| := by linarith [norm_nonneg (x a - x b)]
        have hmax_nn : 0 ≤ max L_f M_f := le_trans hLf_nn (le_max_left _ _)
        rw [Real.norm_eq_abs]
        exact h1.trans
          ((mul_le_mul_of_nonneg_left hgw hmax_nn).trans_eq (by ring))
      ).absolutelyContinuousOnInterval
  -- (d) Integral identity `∫ f d(μ t) - ∫ f dμ₀ = ∫_0^t F(u) du` for all `t ∈ Icc 0 T`
  set Mv : ℝ := C_V * (1 + R_tot)
  set C_disc : ℝ := M_tot * (B₂ * (Mv + Real.sqrt n) ^ 2 + B₁ * Real.sqrt n) +
    max L_f M_f * (Real.sqrt n * Rbar)
  have hCdisc_nn : 0 ≤ C_disc := by positivity
  have hmax_nn : 0 ≤ max L_f M_f := le_trans hLf_nn (le_max_left _ _)
  have hint_eq : ∀ t ∈ Icc 0 T,
      ∫ y, f y ∂(μ t) - ∫ y, f y ∂μ₀ = ∫ u in (0 : ℝ)..t, F u := fun t ht ↦ by
    have := (hμ t ht).isFiniteMeasure
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    let δ : ℝ := ε / (2 * (max L_f M_f + T * L_F + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨K₁, hK₁⟩ := hconv δ hδ
    let C_N : ℝ := max L_f M_f * Real.sqrt n * M + T * (C_disc + L_F * L_t) + 1
    have hCN_pos : 0 < C_N := by positivity
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C_N / (ε / 2))
    set k := max (max K₁ K₂) N₀
    set N := φ k
    have hN : N₀ ≤ N := hφ_ge k (le_max_right _ _)
    have hN1 : 1 ≤ N := hN₀_1.trans hN
    have hNr : (0 : ℝ) < (N : ℝ) := by positivity
    have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
    obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc hN1 ht
    set ℓ := Nat.floor (t * (N : ℝ))
    have hcell_mde : ∀ (j : ℕ) (h : ℝ), (j : ℝ) * timeStep N ≤ T → h ∈ Icc 0 (timeStep N) →
        (j : ℝ) * timeStep N + h ∈ Icc 0 T →
        |∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ j h).2 -
            ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ j).2 -
            ∫ u in ((j : ℝ) * timeStep N)..((j : ℝ) * timeStep N + h), F u| ≤
          h * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) := by
      intro j h hj hh hjh
      set a := (j : ℝ) * timeStep N
      have ha_mem : a ∈ Icc 0 T := ⟨by positivity, hj⟩
      set p := eulerLASStep N g V s x₀ μ₀ j
      have h0 := hbd N (hN₀_bd.trans hN) x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass j hj 0
        ⟨le_rfl, hΔ_pos.le⟩
      have hvel_ball : ∀ q ∈ (V p.2).support, q.2 ∈ Metric.ball 0 (N : ℝ) := fun q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [h0.2.2.2.2.2.2.2.1 q hq, hCV_N.trans (Nat.cast_le.mpr (hN₀_bd.trans hN))]
      have hz := eulerLASInterp_zero_eq hN1 hA.isPVF x₀ μ₀ j h0.1 h0.2.2.1 hvel_ball
      have hmass_p : p.2.real univ ≤ M_tot := by
        have := h0.2.2.2.1.trans h0.2.2.2.2.1; rwa [hz] at this
      have hsupp_p : p.2.support ⊆ Metric.ball 0 R_tot := by
        have := h0.2.2.2.2.2.2.1; rwa [hz] at this
      have hstep := eulerLASInterp_integral_step_err hN1 hA.isPVF
        (hRbar_N₀.trans (Nat.cast_le.mpr hN)) hRbar hh h0.1 h0.2.2.1 hmass_p hvel_ball
        h0.2.2.2.2.2.2.2.1 hf hMf_nn hLf_nn hB₁_nn hB₂_nn hMf hLf hB₁ htaylor
      set Fa : ℝ := ∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2) + ∫ y, f y ∂(s p.2 p.1)
      have hconst : h * Fa = ∫ _u in a..(a + h), Fa := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      have hint_F : IntervalIntegrable F volume a (a + h) :=
        (hF_cont.mono (uIcc_subset_Icc ha_mem hjh)).intervalIntegrable
      have hcur_a : eulerLASCurve N g V s x₀ μ₀ a = p := hstep_eq_cur N hN j hj
      have htime : |h * Fa - ∫ u in a..(a + h), F u| ≤ h * (L_F * (L_t / (N : ℝ) + δ)) := by
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint_F,
          ← Real.norm_eq_abs]
        have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u ↦ Fa - F u) (a := a) (b := a + h)
          (C := L_F * (L_t / (N : ℝ) + δ)) fun u hu ↦ by
            rw [uIoc_of_le (by linarith [hh.1])] at hu
            have hu_mem : u ∈ Icc 0 T := ⟨ha_mem.1.trans hu.1.le, hu.2.trans hjh.2⟩
            have := h0.1.isFiniteMeasure
            have := (hbd_cur N hN u hu_mem).1.isFiniteMeasure
            have := (hμ u hu_mem).isFiniteMeasure
            have := (hRbar p.2 p.1 h0.1).1.isFiniteMeasure
            have := (hRbar (μ u) (x u) (hμ u hu_mem)).1.isFiniteMeasure
            have htri_sd := stateDist_triangle p
              (eulerLASCurve N g V s x₀ μ₀ u) (x u, μ u)
            have hlip_u := hlip_curve N (hN₀_lip.trans hN) x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass
              a ha_mem u hu_mem
            rw [hcur_a] at hlip_u
            have hdist_u := hK₁ k ((le_max_left K₁ K₂).trans (le_max_left _ _)) u hu_mem
            change stateDist (eulerLASCurve N g V s x₀ μ₀ u) (x u, μ u) < δ at hdist_u
            have hau : |a - u| ≤ 1 / (N : ℝ) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
              have : timeStep N = 1 / (N : ℝ) := timeStep_def N
              linarith only [hu.2, hh.2, this]
            have hsd_le : stateDist p (x u, μ u) ≤ L_t / (N : ℝ) + δ := by
              have hmul := mul_le_mul_of_nonneg_left hau hLt_pos.le
              linarith only [htri_sd, hlip_u, hdist_u, hmul,
                show L_t * (1 / (N : ℝ)) = L_t / (N : ℝ) by ring]
            have hgw_le : gWassDist p.2 (μ u) ≤ L_t / (N : ℝ) + δ := by
              rw [stateDist_def] at hsd_le; linarith only [hsd_le, norm_nonneg (p.1 - x u)]
            have hV_diff := hCf p.2 (μ u) h0.1 (hμ u hu_mem)
              (hsupp_p.trans Metric.ball_subset_closedBall) (hlim_supp u hu_mem)
              (hKV p.2 (μ u) h0.1 (hμ u hu_mem)
                (hsupp_p.trans (Metric.ball_subset_ball (lt_add_one R_tot).le))
                ((hlim_supp u hu_mem).trans (Metric.closedBall_subset_ball (lt_add_one R_tot))))
            have hs_diff : |∫ y, f y ∂(s p.2 p.1) - ∫ y, f y ∂(s (μ u) (x u))| ≤
                max L_f M_f * (M_s * stateDist p (x u, μ u)) := by
              simpa [stateDist_def] using (abs_integral_sub_le_gWassDist (s p.2 p.1)
                (s (μ u) (x u)) hLf_nn hMf_nn hMf hLf).trans (mul_le_mul_of_nonneg_left
                  (hMs p.1 (x u) p.2 (μ u) h0.1 (hμ u hu_mem)) hmax_nn)
            rw [Real.norm_eq_abs]
            have hsp_F : Fa - F u =
                (∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2) - ∫ q, fderiv ℝ f q.1 q.2 ∂(V (μ u))) +
                (∫ y, f y ∂(s p.2 p.1) - ∫ y, f y ∂(s (μ u) (x u))) := by dsimp only [Fa, F]; ring
            rw [hsp_F]
            have htri_F := abs_add_le
              (∫ q, fderiv ℝ f q.1 q.2 ∂(V p.2) - ∫ q, fderiv ℝ f q.1 q.2 ∂(V (μ u)))
              (∫ y, f y ∂(s p.2 p.1) - ∫ y, f y ∂(s (μ u) (x u)))
            have hc1 := hV_diff.trans (mul_le_mul_of_nonneg_left hgw_le hCf_pos.le)
            have hc2 := hs_diff.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsd_le hMs_pos.le) hmax_nn)
            dsimp only [L_F]; linarith only [htri_F, hc1, hc2]
        simpa [abs_of_nonneg hh.1, mul_comm] using hbd_int
      have hdecomp : ∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ j h).2 - ∫ y, f y ∂p.2 -
          ∫ u in a..(a + h), F u =
          (∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ j h).2 - ∫ y, f y ∂p.2 - h * Fa) +
          (h * Fa - ∫ u in a..(a + h), F u) := by ring
      rw [hdecomp]
      have htri := abs_add_le
        (∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ j h).2 - ∫ y, f y ∂p.2 - h * Fa)
        (h * Fa - ∫ u in a..(a + h), F u)
      have hrhs : h * C_disc / (N : ℝ) + h * (L_F * (L_t / (N : ℝ) + δ)) =
          h * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) := by ring
      dsimp only [C_disc] at hrhs ⊢; linarith
    -- Telescope over the `ℓ` full steps plus the fractional step
    have htele : ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ ℓ).2 -
        ∫ y, f y ∂(spaceApprox N μ₀) =
        ∑ j ∈ Finset.range ℓ,
          (∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ (j + 1)).2 -
            ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ j).2) := by
      simpa [eulerLASStep_zero] using
        (Finset.sum_range_sub (fun j ↦ ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ j).2) ℓ).symm
    have hsplit_F := intervalIntegral_split_grid hF_cont hN1 ht
    have hdiff_N : ∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2 -
        ∫ y, f y ∂(spaceApprox N μ₀) - ∫ u in (0 : ℝ)..t, F u =
        (∑ j ∈ Finset.range ℓ,
          (∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ j (timeStep N)).2 -
            ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ j).2 -
            ∫ u in ((j : ℝ) * timeStep N)..(((j + 1 : ℕ) : ℝ) * timeStep N), F u)) +
        (∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ ℓ (t - (ℓ : ℝ) * timeStep N)).2 -
          ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ ℓ).2 -
          ∫ u in ((ℓ : ℝ) * timeStep N)..t, F u) := by
      have hstep_r : ∀ j, (eulerLASStep N g V s x₀ μ₀ (j + 1)).2 =
          (eulerLASInterp N g V s x₀ μ₀ j (timeStep N)).2 := fun j ↦
        congrArg Prod.snd (eulerLASStep_succ_eq_interp N g V s x₀ μ₀ j)
      simp_rw [← hstep_r]
      rw [Finset.sum_sub_distrib, ← htele, hsplit_F, eulerLASCurve_def]; ring
    have hsum_mde : |∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2 -
        ∫ y, f y ∂(spaceApprox N μ₀) - ∫ u in (0 : ℝ)..t, F u| ≤
        t * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) := by
      rw [hdiff_N]
      have h1 : |∑ j ∈ Finset.range ℓ,
          (∫ y, f y ∂(eulerLASInterp N g V s x₀ μ₀ j (timeStep N)).2 -
            ∫ y, f y ∂(eulerLASStep N g V s x₀ μ₀ j).2 -
            ∫ u in ((j : ℝ) * timeStep N)..(((j + 1 : ℕ) : ℝ) * timeStep N), F u)| ≤
          ∑ _j ∈ Finset.range ℓ, timeStep N * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
          have hj1 : ((j + 1 : ℕ) : ℝ) * timeStep N ≤ (ℓ : ℝ) * timeStep N :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj)) hΔ_pos.le
          have hadd : (j : ℝ) * timeStep N + timeStep N = ((j + 1 : ℕ) : ℝ) * timeStep N := by
            push_cast; ring
          have hc := hcell_mde j (timeStep N) (by linarith) ⟨hΔ_pos.le, le_rfl⟩
            ⟨by positivity, by linarith⟩
          rwa [hadd] at hc
      have h2 := hcell_mde ℓ (t - (ℓ : ℝ) * timeStep N) hℓ hτ (by
        rw [add_sub_cancel]; exact ht)
      rw [add_sub_cancel] at h2
      have hsum_c : (∑ _j ∈ Finset.range ℓ,
          timeStep N * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ)) =
          ((ℓ : ℝ) * timeStep N) * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      refine (abs_add_le _ _).trans ?_
      linarith only [h1, h2, hsum_c,
        show ((ℓ : ℝ) * timeStep N) * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) +
          (t - (ℓ : ℝ) * timeStep N) * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) =
          t * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) by ring]
    -- Boundary comparisons at `t` and `0`
    have := (hbd_cur N hN t ht).1.isFiniteMeasure
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := μ₀)).isFiniteMeasure
    have hbd_t : |∫ y, f y ∂(μ t) - ∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2| ≤
        max L_f M_f * δ := by
      have h1 := abs_integral_sub_le_gWassDist (μ t) (eulerLASCurve N g V s x₀ μ₀ t).2
        hLf_nn hMf_nn hMf hLf
      have h2 := hK₁ k ((le_max_left K₁ K₂).trans (le_max_left _ _)) t ht
      rw [stateDist_def, gWassDist_comm continuous_edist.measurable] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [norm_nonneg ((eulerLASCurve N g V s x₀ μ₀ t).1 - x t)]) hmax_nn)
    have hbd_0 : |∫ y, f y ∂(spaceApprox N μ₀) - ∫ y, f y ∂μ₀| ≤
        max L_f M_f * Real.sqrt n * M / (N : ℝ) := by
      have h1 := abs_integral_sub_le_gWassDist (spaceApprox N μ₀) μ₀ hLf_nn hMf_nn hMf hLf
      have hsp := gWassDist_spaceApprox_le hN1 hμ₀
        (hμ₀_supp.trans (Metric.ball_subset_ball (hR_N₀.trans (Nat.cast_le.mpr hN))))
      have hstep_le : spaceStep N ≤ 1 / (N : ℝ) := by
        rw [spaceStep_def]
        exact one_div_le_one_div_of_le hNr (by
          rw [sq]; exact le_mul_of_one_le_right hNr.le (Nat.one_le_cast.mpr hN1))
      have hsp' : Real.sqrt n * spaceStep N * μ₀.real univ ≤ Real.sqrt n * M / (N : ℝ) := by
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hstep_le (Real.sqrt_nonneg n))
          hμ₀_mass ENNReal.toReal_nonneg (by positivity)
        linarith only [hmul,
          show Real.sqrt n * (1 / (N : ℝ)) * M = Real.sqrt n * M / (N : ℝ) by ring]
      exact h1.trans ((mul_le_mul_of_nonneg_left (hsp.trans hsp') hmax_nn).trans_eq (by ring))
    have htot_eq : (∫ y, f y ∂(μ t) - ∫ y, f y ∂μ₀) - ∫ u in (0 : ℝ)..t, F u =
        (∫ y, f y ∂(μ t) - ∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2) +
        ((∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2 - ∫ y, f y ∂(spaceApprox N μ₀) -
            ∫ u in (0 : ℝ)..t, F u) +
          (∫ y, f y ∂(spaceApprox N μ₀) - ∫ y, f y ∂μ₀)) := by ring
    rw [htot_eq]
    have htri1 := abs_add_le
      (∫ y, f y ∂(μ t) - ∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2)
      ((∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2 - ∫ y, f y ∂(spaceApprox N μ₀) -
          ∫ u in (0 : ℝ)..t, F u) +
        (∫ y, f y ∂(spaceApprox N μ₀) - ∫ y, f y ∂μ₀))
    have htri2 := abs_add_le
      (∫ y, f y ∂(eulerLASCurve N g V s x₀ μ₀ t).2 - ∫ y, f y ∂(spaceApprox N μ₀) -
        ∫ u in (0 : ℝ)..t, F u)
      (∫ y, f y ∂(spaceApprox N μ₀) - ∫ y, f y ∂μ₀)
    have ht_bd : t * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) ≤
        T * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hN_gt : C_N / (ε / 2) < (N : ℝ) :=
      hK₂.trans_le (Nat.cast_le.mpr (((le_max_right K₁ K₂).trans (le_max_left _ _)).trans
        (hφ.id_le k)))
    have hCN_lt : C_N / (N : ℝ) < ε / 2 :=
      (div_lt_iff₀ hNr).mpr (by linarith only [(div_lt_iff₀ (half_pos hε)).mp hN_gt])
    have hδ_le : (max L_f M_f + T * L_F) * δ ≤ ε / 2 := by
      have h1 : (max L_f M_f + T * L_F + 1) * δ = ε / 2 := by
        dsimp only [δ]; field_simp [show max L_f M_f + T * L_F + 1 ≠ 0 by positivity]
      linarith only [h1, hδ]
    have hCN_ge : max L_f M_f * Real.sqrt n * M / (N : ℝ) +
        T * ((C_disc + L_F * L_t) / (N : ℝ)) ≤ C_N / (N : ℝ) := by
      rw [show max L_f M_f * Real.sqrt n * M / (N : ℝ) +
          T * ((C_disc + L_F * L_t) / (N : ℝ)) =
          (max L_f M_f * Real.sqrt n * M + T * (C_disc + L_F * L_t)) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by dsimp only [C_N]; linarith only) hNr.le
    linarith only [htri1, htri2, hbd_t, hsum_mde, ht_bd, hbd_0, hCN_ge, hCN_lt, hδ_le,
      show max L_f M_f * δ + T * ((C_disc + L_F * L_t) / (N : ℝ) + L_F * δ) +
        max L_f M_f * Real.sqrt n * M / (N : ℝ) =
        (max L_f M_f * Real.sqrt n * M / (N : ℝ) + T * ((C_disc + L_F * L_t) / (N : ℝ))) +
        (max L_f M_f + T * L_F) * δ by ring]
  -- (e) Differentiability a.e. on `Icc 0 T` (in fact at every `t ∈ Ioo 0 T`) via FTC
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt (fun τ ↦ ∫ y, f y ∂(μ τ)) (F t) t := by
    have hae_ioo : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Ioo 0 T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0T : volume ({(0 : ℝ), T} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr h0T] with t ht_ne ht_icc
      exact ⟨lt_of_le_of_ne ht_icc.1 fun h ↦ ht_ne (Or.inl h.symm),
        lt_of_le_of_ne ht_icc.2 fun h ↦ ht_ne (Or.inr h)⟩
    filter_upwards [hae_ioo] with t ht
    have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hF_at : ContinuousAt F t := hF_cont.continuousAt hnhds
    have hF_meas : StronglyMeasurableAtFilter F (𝓝 t) volume :=
      (hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hF_int_t : IntervalIntegrable F volume 0 t :=
      (hF_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable
    have hftc := (intervalIntegral.integral_hasDerivAt_right hF_int_t hF_meas hF_at).const_add
      (∫ y, f y ∂μ₀)
    refine hftc.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun τ hτ ↦ ?_)
    linarith [hint_eq τ hτ]
  exact ⟨hint_V, hsrc_int, hμf_ac, hderiv_ae⟩

/-- Repaired Lemma 3.7 (existence form): every initial datum `(x₀, μ₀)` admits a strictly
increasing subsequence of Euler-LAS curves converging uniformly in `stateDist` on `[0, T]` to a
weak solution of the coupled ODE-MDE system. -/
theorem lemma_3_7_exists_subseq_solution {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {T : ℝ} (hT : 0 < T)
    {x₀ : Euc m} {μ₀ : Measure (Euc n)} (hμ₀ : IsCompactFiniteMeasure μ₀) :
    ∃ (φ : ℕ → ℕ) (x : ℝ → Euc m) (μ : ℝ → Measure (Euc n)),
      StrictMono φ ∧
      (∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
        stateDist (eulerLASCurve (φ k) g V s x₀ μ₀ t) (x t, μ t) < ε) ∧
      IsODEMDESolution g V s T x₀ μ₀ x μ := by
  obtain ⟨Rbar, hRbar_pos, hRbar⟩ := hA.bound_s
  obtain ⟨R, hR_pos, hμ₀_supp⟩ := hμ₀.exists_support_subset_ball
  set M : ℝ := max ‖x₀‖ (μ₀.real univ) + 1
  have hM_pos : 0 < M := by positivity
  have hx₀_le : ‖x₀‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖x₀‖ (μ₀.real univ)]
  have hμ₀_mass : μ₀.real univ ≤ M := by dsimp only [M]; linarith [le_max_right ‖x₀‖ (μ₀.real univ)]
  obtain ⟨_, _, R_tot, _, M_tot, hMtot_pos, X_tot, hXtot_pos, N₁, _, _, _, hbd⟩ :=
    eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR_pos hM_pos
  obtain ⟨L_t, hLt_pos, N₂, _, hlip⟩ := eulerLASCurve_lipschitz_time hA hT hR_pos hM_pos
  set N₀ := max N₁ N₂
  set M_all := max X_tot M_tot
  obtain ⟨ψ, v, hψ, hv_bd, _, hv_unif⟩ := exists_subseq_tendsto_uniformly_stateDist
    (u := fun k t ↦ eulerLASCurve (k + N₀) g V s x₀ μ₀ t) hT.le (by positivity : 0 ≤ M_all)
    hLt_pos.le
    (fun k t ht ↦ by
      have h := hbd (k + N₀) ((le_max_left N₁ N₂).trans (Nat.le_add_left N₀ k))
        x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass t ht
      exact ⟨h.1, h.2.2.2.2.2.1.trans (le_max_left _ _),
        h.2.2.2.2.1.trans Metric.ball_subset_closedBall,
        (h.2.1.trans h.2.2.1).trans (le_max_right _ _)⟩)
    (fun k t ht u hu ↦ hlip (k + N₀) ((le_max_right N₁ N₂).trans (Nat.le_add_left N₀ k))
      x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hμ₀_mass t ht u hu)
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N₀
  refine ⟨φ, fun t ↦ (v t).1, fun t ↦ (v t).2, hφ, hv_unif,
    lemma_3_7_limit_isODEMDESolution hA hT hμ₀ hφ (fun t ht ↦ (hv_bd t ht).1) hv_unif⟩


end

end

end Papers.arxiv_2203_14515
