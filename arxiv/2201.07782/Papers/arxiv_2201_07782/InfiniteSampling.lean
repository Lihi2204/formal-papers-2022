module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07782.BandEvent

/-!
# Unconditional Infinite Sampling and Strong Consistency of GP-C-OCBA

This module formalizes unconditional infinite sampling and strong consistency for both the
Gaussian-process GP-C-OCBA policy and its uninformative-prior sample-mean specialization from
Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes*
(`arXiv:2201.07782v1`, Section 6.1) in Lean with standard axioms.

## Main declarations

- **GP-prior infinite sampling and strong consistency**:
  `tendsto_gpCOcbaCounts_of_contextCount_of_mem_goodEvent`,
  `ae_tendsto_gpCOcbaCounts_of_contextCount`,
  `tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent`,
  `ae_tendsto_gpCOcbaCounts_atTop`, `ae_tendsto_contextCount_gpCOcbaCounts_atTop`,
  `ae_tendsto_posteriorMean_gpCOcbaCounts`, `eventuallyEq_predictedBest_gpCOcba_of_mem_goodEvent`,
  `ae_eventuallyEq_predictedBest_gpCOcba`.
- **Uninformative-prior infinite sampling and strong consistency**:
  `tendsto_uninfGpCOcbaCounts_of_contextCount_of_mem_goodEvent`,
  `ae_tendsto_uninfGpCOcbaCounts_of_contextCount`,
  `tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent`,
  `ae_tendsto_uninfGpCOcbaCounts_atTop`, `ae_tendsto_uninformativeMean_uninfGpCOcbaCounts`,
  `eventuallyEq_predictedBest_uninfGpCOcba_of_mem_goodEvent`,
  `ae_eventuallyEq_predictedBest_uninfGpCOcba`.

## Source correspondence

- Section 6.1: single-context infinite sampling
  `ae_tendsto_gpCOcbaCounts_of_contextCount` and `ae_tendsto_uninfGpCOcbaCounts_of_contextCount`.
- Section 6.1: global infinite sampling
  `ae_tendsto_gpCOcbaCounts_atTop` and `ae_tendsto_uninfGpCOcbaCounts_atTop`.
- Section 6.1 (line 527): strong consistency `ae_eventuallyEq_predictedBest_gpCOcba` and
  `ae_eventuallyEq_predictedBest_uninfGpCOcba`.

## Formalization Notes

In `arXiv:2201.07782v1`, the contradiction argument in the proof of Lemma 6.4
(Appendix B, lines 970–992) assumes that an infinitely sampled alternative maximizes the sample
mean among `K_inf` for all sufficiently large steps when `F(k₁, c) = F(k₂, c)`, whereas tied
sample means cross infinitely often by the law of the iterated logarithm. Both Lemma 6.4 and
Theorem 6.5 remain true as stated without extra hypotheses; we prove them unconditionally using
the separated fluctuation bands in `Papers.arxiv_2201_07782.BandEvent` and a staggered
threshold hitting time on `K_inf`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### 1. Trajectory Estimator Interface and Band Separation Bounds -/

section EstimatorTrajectory

private lemma tendsto_atTop_of_mono_not_fin {f : ℕ → ℕ} (hm : Monotone f)
    (hfin : ¬ ∃ M : ℕ, ∀ᶠ t in atTop, f t = M) : Tendsto f atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]; intro b; by_contra hb; push Not at hb
  have hub : ∀ t, f t < b := fun t ↦ by obtain ⟨t', ht', hlt⟩ := hb t; exact (hm ht').trans_lt hlt
  let S : Finset ℕ := (Finset.range b).filter fun m ↦ ∃ t, f t = m
  have hS : S.Nonempty := ⟨f 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hub 0), 0, rfl⟩⟩
  obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  exact hfin ⟨S.max' hS, eventually_atTop.mpr ⟨t₀, fun t ht ↦ le_antisymm
    (Finset.le_max' S (f t) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hub t), t, rfl⟩))
    (ht₀ ▸ hm ht)⟩⟩

private lemma gpPosteriorMean_sqrt_bound {K C : Type*} [Fintype C] [DecidableEq C]
    (prior : GPPrior K C) {k : K} (hcov : (prior.cov₀ k).PosDef) (hσ : ∀ c, 0 < prior.σSq k c)
    {F : K → C → ℝ} {ω : ObsSpace K C} (hω : ω ∈ sllnEvent F) :
    ∃ K_res : ℝ, 0 ≤ K_res ∧ ∀ (N : K → C → ℕ) (c : C), 1 ≤ N k c →
      |posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c -
        sampleSum ω N k c / (N k c : ℝ)| ≤
        K_res * Real.sqrt (posteriorVar prior.cov₀ prior.σSq k (N k) c) := by
  choose B hB0 hB using fun b' : C ↦ exists_bound_sampleMean_of_mem_sllnEvent hω k b'
  let M_vec (b : C) : ℝ := ∑ b' : C, |(prior.cov₀ k)⁻¹ b b'| * (|prior.μ₀ k b'| + B b')
  have hM_nn : ∀ b, 0 ≤ M_vec b := fun b ↦ Finset.sum_nonneg fun b' _ ↦
    mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (hB0 b'))
  refine ⟨∑ b : C, Real.sqrt (prior.cov₀ k b b) * M_vec b,
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hM_nn b), fun N c hN1 ↦ ?_⟩
  let yBar (b : C) : ℝ :=
    if N k b = 0 then F k b else (∑ m ∈ Finset.range (N k b), ω m (k, b)) / (N k b : ℝ)
  have hy : ∀ b, (N k b : ℝ) * yBar b = sampleSum ω N k b := fun b ↦ by
    by_cases h0 : N k b = 0 <;> [simp [yBar, h0, sampleSum_def];
      simp [yBar, h0, sampleSum_def, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr h0)]]
  have hmean := congrFun (posteriorMean_eq_add_residual (μ₀ := prior.μ₀)
    hcov hσ (N k) (sampleSum ω N k) yBar hy) c
  have hyc : yBar c = sampleSum ω N k c / (N k c : ℝ) := by
    simp [yBar, (Nat.one_le_iff_ne_zero.mp hN1), sampleSum_def]
  have hsub : posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c -
      sampleSum ω N k c / (N k c : ℝ) = ∑ b : C, posteriorCov prior.cov₀ prior.σSq k (N k) c b *
        (((prior.cov₀ k)⁻¹ *ᵥ (prior.μ₀ k - yBar)) b) := by
    rw [hmean, Pi.add_apply, hyc, add_sub_cancel_left, mulVec, dotProduct]
  rw [hsub, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul, mul_right_comm]
  have hMb : |((prior.cov₀ k)⁻¹ *ᵥ (prior.μ₀ k - yBar)) b| ≤ M_vec b := by
    simp only [mulVec, dotProduct, Pi.sub_apply, M_vec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add le_rfl (hB b' (N k b')))) (abs_nonneg _)
  have hcov_le : |posteriorCov prior.cov₀ prior.σSq k (N k) c b| ≤
      Real.sqrt (prior.cov₀ k b b) * Real.sqrt (posteriorVar prior.cov₀ prior.σSq k (N k) c) := by
    calc |posteriorCov prior.cov₀ prior.σSq k (N k) c b|
        ≤ Real.sqrt (posteriorVar prior.cov₀ prior.σSq k (N k) c *
            posteriorVar prior.cov₀ prior.σSq k (N k) b) :=
          abs_posteriorCov_le_sqrt hcov hσ (N k) c b
      _ ≤ Real.sqrt (posteriorVar prior.cov₀ prior.σSq k (N k) c * prior.cov₀ k b b) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (posteriorVar_le_prior hcov hσ (N k) b) (posteriorVar_pos hcov hσ (N k) c).le)
      _ = Real.sqrt (prior.cov₀ k b b) *
            Real.sqrt (posteriorVar prior.cov₀ prior.σSq k (N k) c) := by
          rw [mul_comm, Real.sqrt_mul hcov.diag_pos.le]
  exact (mul_le_mul hcov_le hMb (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring)

private structure SeqOcbaTrajectory {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (F : K → C → ℝ) (ω : ObsSpace K C) where
  N : ℕ → K → C → ℕ
  (μ v : ℕ → K → C → ℝ)
  (c_v C_v v_floor0 K_res : ℝ)
  hc_v : 0 < c_v
  hcC : c_v ≤ C_v
  hv_floor0 : 0 < v_floor0
  hK_res : 0 ≤ K_res
  hstep : ∀ t, N (t + 1) = incrementCount (N t) (gpCOcbaChoice (μ t) (v t) (N t))
  hv_pos : ∀ t k c, 0 < v t k c
  hv_zero : ∀ t k c, N t k c = 0 → v_floor0 ≤ v t k c
  hv_ge_one : ∀ t k c, 1 ≤ N t k c →
    c_v / (N t k c : ℝ) ≤ v t k c ∧ v t k c ≤ C_v / (N t k c : ℝ)
  hres : ∀ t k c, 1 ≤ N t k c →
    |μ t k c - sampleSum ω (N t) k c / (N t k c : ℝ)| ≤ K_res * Real.sqrt (v t k c)
  hlim_inf : ∀ k c, Tendsto (fun t ↦ N t k c) atTop atTop →
    Tendsto (fun t ↦ μ t k c) atTop (𝓝 (F k c))
  hlim_any : ∀ k c, ∃ μ_lim : ℝ, Tendsto (fun t ↦ μ t k c) atTop (𝓝 μ_lim)

private def gpSeqOcbaTrajectory {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (prior : GPPrior K C)
    (hcov : ∀ k, (prior.cov₀ k).PosDef) (hσ : ∀ k c, 0 < prior.σSq k c) (N₀ : K → C → ℕ)
    {F : K → C → ℝ} {ω : ObsSpace K C} (hω : ω ∈ sllnEvent F) : SeqOcbaTrajectory F ω := by
  choose c_min C_max hc_min hC_max hloew using fun k ↦ posteriorVar_loewner_bounds (hcov k) (hσ k)
  choose K_k hKk0 hKk using fun k ↦ gpPosteriorMean_sqrt_bound prior (hcov k) (hσ k) hω
  let c_pair (p : K × C) : ℝ := prior.σSq p.1 p.2 / (C_max p.1 * prior.σSq p.1 p.2 + 1)
  have hcp_pos : ∀ p, 0 < c_pair p := fun p ↦
    div_pos (hσ p.1 p.2) (add_pos (mul_pos (hC_max p.1) (hσ p.1 p.2)) one_pos)
  let c_v := (Finset.univ : Finset (K × C)).inf' Finset.univ_nonempty c_pair
  have hc_v : 0 < c_v := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hcp_pos p
  let C_v := max c_v ((Finset.univ : Finset (K × C)).sup' Finset.univ_nonempty
    fun p ↦ prior.σSq p.1 p.2)
  let v_floor0 := Finset.univ.inf' Finset.univ_nonempty fun k : K ↦ (C_max k)⁻¹
  let K_res := Finset.univ.sup' Finset.univ_nonempty K_k
  let N := gpCOcbaCounts prior N₀ ω
  exact
    { N := N
      μ := fun t k c ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N t k) (sampleSum ω (N t) k) c
      v := fun t k c ↦ posteriorVar prior.cov₀ prior.σSq k (N t k) c
      c_v := c_v, C_v := C_v, v_floor0 := v_floor0, K_res := K_res
      hc_v := hc_v, hcC := le_max_left _ _
      hv_floor0 := (Finset.lt_inf'_iff _).mpr fun k _ ↦ inv_pos.mpr (hC_max k)
      hK_res := (hKk0 (Classical.arbitrary K)).trans (Finset.le_sup' K_k (Finset.mem_univ _))
      hstep := fun t ↦ gpCOcbaCounts_succ prior N₀ ω t
      hv_pos := fun t k c ↦ posteriorVar_pos (hcov k) (hσ k) (N t k) c
      hv_zero := fun t k c h0 ↦ by
        have hl := (hloew k (N t k) c).1; rw [h0, Nat.cast_zero, zero_div, add_zero] at hl
        exact (Finset.inf'_le _ (Finset.mem_univ k)).trans hl
      hv_ge_one := fun t k c h1 ↦ by
        have hN_pos : (0 : ℝ) < (N t k c : ℝ) := Nat.cast_pos.mpr h1
        have hN1 : (1 : ℝ) ≤ (N t k c : ℝ) := Nat.one_le_cast.mpr h1
        have hσ_pos := hσ k c; have hCm_pos := hC_max k; have hcm_pos := hc_min k
        constructor
        · have hden_le : C_max k + (N t k c : ℝ) / prior.σSq k c ≤
              (N t k c : ℝ) / c_pair (k, c) := by
            dsimp [c_pair]; rw [div_div_eq_mul_div, le_div_iff₀ hσ_pos, add_mul,
              div_mul_cancel₀ _ hσ_pos.ne']; nlinarith [mul_pos hCm_pos hσ_pos]
          have h1' : c_v / (N t k c : ℝ) ≤ c_pair (k, c) / (N t k c : ℝ) :=
            div_le_div_of_nonneg_right (Finset.inf'_le c_pair (Finset.mem_univ (k, c))) hN_pos.le
          have h2' : c_pair (k, c) / (N t k c : ℝ) ≤
              (C_max k + (N t k c : ℝ) / prior.σSq k c)⁻¹ :=
            (inv_div (N t k c : ℝ) (c_pair (k, c))).symm.trans_le
              (inv_anti₀ (by positivity) hden_le)
          exact (h1'.trans h2').trans (hloew k (N t k) c).1
        · have h1' : (c_min k + (N t k c : ℝ) / prior.σSq k c)⁻¹ ≤
              prior.σSq k c / (N t k c : ℝ) :=
            (inv_anti₀ (div_pos hN_pos hσ_pos) (le_add_of_nonneg_left hcm_pos.le)).trans_eq
              (inv_div _ _)
          have h2' : prior.σSq k c / (N t k c : ℝ) ≤ C_v / (N t k c : ℝ) :=
            div_le_div_of_nonneg_right ((Finset.le_sup' (fun p : K × C ↦ prior.σSq p.1 p.2)
              (Finset.mem_univ (k, c))).trans (le_max_right _ _)) hN_pos.le
          exact (hloew k (N t k) c).2.trans (h1'.trans h2')
      hres := fun t k c h1 ↦ (hKk k (N t) c h1).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' K_k (Finset.mem_univ k)) (Real.sqrt_nonneg _))
      hlim_inf := fun k c hNc ↦ tendsto_posteriorMean_of_mem_sllnEvent (hcov k) (hσ k) hω hNc
      hlim_any := fun k c ↦ exists_limit_posteriorMean_of_monotone (F := F) (hcov k) (hσ k) hω
        (fun n c' ↦ gpCOcbaCounts_le_succ prior N₀ ω n k c') c }

private def uninfSeqOcbaTrajectory {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) {F : K → C → ℝ} {ω : ObsSpace K C}
    (hω : ω ∈ sllnEvent F) : SeqOcbaTrajectory F ω := by
  let σ_fn (p : K × C) : ℝ := σSq p.1 p.2
  let c_v := (Finset.univ : Finset (K × C)).inf' Finset.univ_nonempty σ_fn
  let C_v := (Finset.univ : Finset (K × C)).sup' Finset.univ_nonempty σ_fn
  let N := uninfGpCOcbaCounts σSq N₀ ω
  have hN_ge1 : ∀ t k c, 1 ≤ N t k c := fun t k c ↦
    (hN₀ k c).trans_le (uninfGpCOcbaCounts_mono σSq N₀ ω k c (Nat.zero_le t))
  exact
    { N := N
      μ := fun t k c ↦ uninformativeMean (sampleSum ω (N t) k) (N t k) c
      v := fun t k c ↦ uninformativeVar σSq k (N t k) c
      c_v := c_v, C_v := C_v, v_floor0 := 1, K_res := 0
      hc_v := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hσ p.1 p.2
      hcC := (Finset.inf'_le σ_fn (Finset.mem_univ (Classical.arbitrary (K × C)))).trans
        (Finset.le_sup' σ_fn (Finset.mem_univ _))
      hv_floor0 := one_pos, hK_res := le_rfl, hstep := fun t ↦ uninfGpCOcbaCounts_succ σSq N₀ ω t
      hv_pos := fun t k c ↦ by
        rw [uninformativeVar_def]; exact div_pos (hσ k c) (Nat.cast_pos.mpr (hN_ge1 t k c))
      hv_zero := fun t k c h0 ↦ absurd h0 (Nat.one_le_iff_ne_zero.mp (hN_ge1 t k c))
      hv_ge_one := fun t k c _ ↦ by
        have hpos : (0 : ℝ) ≤ (N t k c : ℝ) := Nat.cast_nonneg _
        rw [uninformativeVar_def]
        exact ⟨div_le_div_of_nonneg_right (Finset.inf'_le σ_fn (Finset.mem_univ (k, c))) hpos,
          div_le_div_of_nonneg_right (Finset.le_sup' σ_fn (Finset.mem_univ (k, c))) hpos⟩
      hres := fun t k c _ ↦ by simp [uninformativeMean_def]
      hlim_inf := fun k c hNc ↦ ((hω k c).comp hNc).congr fun t ↦ by
        simp [uninformativeMean_def, sampleSum_def]
      hlim_any := fun k c ↦ by
        by_cases hfin : ∃ M : ℕ, ∀ᶠ t in atTop, N t k c = M
        · obtain ⟨M, hM⟩ := hfin
          exact ⟨(∑ j ∈ Finset.range M, ω j (k, c)) / (M : ℝ), tendsto_const_nhds.congr'
            (by filter_upwards [hM] with t ht; simp [uninformativeMean_def, sampleSum_def, ht])⟩
        · exact ⟨F k c, ((hω k c).comp (tendsto_atTop_of_mono_not_fin
            (uninfGpCOcbaCounts_mono σSq N₀ ω k c) hfin)).congr fun t ↦ by
              simp [uninformativeMean_def, sampleSum_def, N]⟩ }

private lemma SeqOcbaTrajectory.N_le_succ {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) (t : ℕ) (k : K) (c : C) : d.N t k c ≤ d.N (t + 1) k c := by
  rw [d.hstep]; exact le_incrementCount _ _ k c

private lemma SeqOcbaTrajectory.N_mono {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) (k : K) (c : C) : Monotone (fun t ↦ d.N t k c) :=
  monotone_nat_of_le_succ fun t ↦ d.N_le_succ t k c

private lemma SeqOcbaTrajectory.N_le_add_one {K C : Type*} [Fintype K] [Nontrivial K]
    [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) (t : ℕ) (k : K) (c : C) : d.N (t + 1) k c ≤ d.N t k c + 1 := by
  rw [d.hstep]; exact incrementCount_le_add_one _ _ k c

private lemma SeqOcbaTrajectory.totalCount_eq {K C : Type*} [Fintype K] [Nontrivial K]
    [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) (t : ℕ) : totalCount (d.N t) = totalCount (d.N 0) + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [d.hstep, totalCount_incrementCount, ih, Nat.add_assoc]

private lemma SeqOcbaTrajectory.v_lower_fin {K C : Type*} [Fintype K] [Nontrivial K]
    [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) {M : ℕ} {t : ℕ} {k : K} {c : C}
    (hle : d.N t k c ≤ M) : min d.v_floor0 (d.c_v / (M : ℝ)) ≤ d.v t k c := by
  rcases Nat.eq_zero_or_pos (d.N t k c) with h0 | hpos
  · exact (min_le_left _ _).trans (d.hv_zero t k c h0)
  · have hM_pos : (0 : ℝ) < (d.N t k c : ℝ) := Nat.cast_pos.mpr hpos
    exact (min_le_right _ _).trans ((div_le_div_of_nonneg_left d.hc_v.le hM_pos
      (Nat.cast_le.mpr hle)).trans (d.hv_ge_one t k c hpos).1)

private lemma SeqOcbaTrajectory.ratio_upper {K C : Type*} [Fintype K] [Nontrivial K]
    [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) {M : ℕ} {t : ℕ} {k : K} {c : C} (hle : d.N t k c ≤ M) :
    (d.N t k c : ℝ) / d.v t k c ≤ (M : ℝ) ^ 2 / d.c_v := by
  rcases Nat.eq_zero_or_pos (d.N t k c) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_div]; exact div_nonneg (sq_nonneg _) d.hc_v.le
  · have hN_pos : (0 : ℝ) < (d.N t k c : ℝ) := Nat.cast_pos.mpr hpos
    have hcv := d.hc_v
    have hv_lo := (d.hv_ge_one t k c hpos).1
    calc (d.N t k c : ℝ) / d.v t k c
        ≤ (d.N t k c : ℝ) / (d.c_v / (d.N t k c : ℝ)) :=
          div_le_div_of_nonneg_left hN_pos.le (div_pos hcv hN_pos) hv_lo
      _ = (d.N t k c : ℝ) ^ 2 / d.c_v := by field_simp [hcv.ne', hN_pos.ne']
      _ ≤ (M : ℝ) ^ 2 / d.c_v :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hN_pos.le (Nat.cast_le.mpr hle) 2) hcv.le

private lemma SeqOcbaTrajectory.ratio_lower {K C : Type*} [Fintype K] [Nontrivial K]
    [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) {L : ℕ} (hL1 : 1 ≤ L) {t : ℕ} {k : K} {c : C}
    (hge : L ≤ d.N t k c) : (L : ℝ) ^ 2 / d.C_v ≤ (d.N t k c : ℝ) / d.v t k c := by
  have hpos : 1 ≤ d.N t k c := hL1.trans hge
  have hN_pos : (0 : ℝ) < (d.N t k c : ℝ) := Nat.cast_pos.mpr hpos
  have hCv_pos : 0 < d.C_v := d.hc_v.trans_le d.hcC
  have hv_hi := (d.hv_ge_one t k c hpos).2
  calc (L : ℝ) ^ 2 / d.C_v
      ≤ (d.N t k c : ℝ) ^ 2 / d.C_v :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hge) 2) hCv_pos.le
    _ = (d.N t k c : ℝ) / (d.C_v / (d.N t k c : ℝ)) := by field_simp [hCv_pos.ne', hN_pos.ne']
    _ ≤ (d.N t k c : ℝ) / d.v t k c :=
        div_le_div_of_nonneg_left hN_pos.le (d.hv_pos t k c) hv_hi

private lemma band_sep_bounds {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c)
    {c : C} {C_mult : ℕ} (hC : 4 ≤ C_mult) {M_gap r : ℕ} {ω : ObsSpace K C}
    (hband : ω ∈ bandEvent F σSq c C_mult M_gap (Fintype.equivFin K) r)
    (hpref : ∀ k : K, |∑ j ∈ Finset.range (bandStart C_mult r), (ω j (k, c) - F k c)| ≤
      (1 / 2) * (bandStart C_mult r : ℝ))
    (d : SeqOcbaTrajectory F ω) {Z_fin : ℝ} (hZ0 : 0 ≤ Z_fin)
    (hM_gap : 4 * d.K_res * Real.sqrt d.C_v + Real.sqrt (4 * d.C_v * (Z_fin + 1)) ≤ (M_gap : ℝ))
    {t : ℕ} {k₁ k₂ : K} (hF_eq : F k₁ c = F k₂ c)
    (hidx : (Fintype.equivFin K k₁).1 < (Fintype.equivFin K k₂).1)
    (hB₁ : bandMid C_mult r ≤ d.N t k₁ c) (hU₁ : d.N t k₁ c ≤ C_mult * bandMid C_mult r)
    (hB₂ : bandMid C_mult r ≤ d.N t k₂ c) (hU₂ : d.N t k₂ c ≤ C_mult * bandMid C_mult r) :
    d.μ t k₁ c < d.μ t k₂ c ∧
      Z_fin < (d.μ t k₂ c - d.μ t k₁ c) ^ 2 / (d.v t k₂ c + d.v t k₁ c) := by
  have hC1 : 1 ≤ C_mult := by omega
  let A_r := bandStart C_mult r; let B_r := bandMid C_mult r
  have hAr4 : 4 ≤ A_r := four_le_bandStart hC1 r
  have hBr_ge : A_r ^ 2 ≤ B_r := sq_le_bandMid C_mult r
  have hBr_le : B_r ≤ 2 * A_r ^ 2 := bandMid_le_two_sq hC1 r
  have hB1_pos : 1 ≤ B_r := by nlinarith
  have hAr_pos : (0 : ℝ) < (A_r : ℝ) := by positivity
  have hBr_pos : (0 : ℝ) < (B_r : ℝ) := Nat.cast_pos.mpr hB1_pos
  have hC_pos : (0 : ℝ) < (C_mult : ℝ) := by positivity
  have hCv_pos : 0 < d.C_v := d.hc_v.trans_le d.hcC
  let α := bandAlpha σSq c C_mult M_gap; let Δ_max := bandDeltaMax σSq c C_mult
  let R_err := 2 * d.K_res * Real.sqrt d.C_v
  have hsingle : ∀ k : K, B_r ≤ d.N t k c → d.N t k c ≤ C_mult * B_r →
      (((α (Fintype.equivFin K k).1 - Δ_max - 1) / (C_mult : ℝ) - R_err) *
          ((A_r : ℝ) / (B_r : ℝ)) ≤ d.μ t k c - F k c) ∧
        (d.μ t k c - F k c ≤ (α (Fintype.equivFin K k).1 + 3 * Δ_max + 1 + R_err) *
          ((A_r : ℝ) / (B_r : ℝ))) := fun k hBk hUk ↦ by
    have hNk1 : 1 ≤ d.N t k c := hB1_pos.trans hBk
    have hNk_pos : (0 : ℝ) < (d.N t k c : ℝ) := Nat.cast_pos.mpr hNk1
    let g (j : ℕ) : ℝ := ω j (k, c) - F k c
    have hsum_split : sampleSum ω (d.N t) k c - (d.N t k c : ℝ) * F k c =
        (∑ j ∈ Finset.range A_r, g j) + (∑ j ∈ Finset.Ico A_r B_r, g j) +
          (∑ j ∈ Finset.Ico B_r (B_r + (d.N t k c - B_r)), g j) := by
      have h1 := Finset.sum_range_add_sum_Ico g (bandStart_le_bandMid C_mult r)
      have h2 := Finset.sum_range_add_sum_Ico g hBk
      rw [Nat.add_sub_of_le hBk, h1, h2]
      simp [g, sampleSum_def, Finset.sum_sub_distrib, nsmul_eq_mul]
    have htail_len : d.N t k c - B_r ≤ (C_mult - 1) * B_r := by
      have hmul : B_r + (C_mult - 1) * B_r = C_mult * B_r := by
        have : 1 + (C_mult - 1) = C_mult := by omega
        calc B_r + (C_mult - 1) * B_r = (1 + (C_mult - 1)) * B_r := by ring
          _ = C_mult * B_r := by rw [this]
      omega
    have hbd := (mem_bandEvent_iff.mp hband) k
    have hp_abs := abs_le.mp (hpref k)
    have ht_abs := abs_le.mp ((hbd.2 (d.N t k c - B_r) htail_len).trans
      (mul_le_mul_of_nonneg_right (le_bandDeltaMax σSq c C_mult k) hAr_pos.le))
    have hh_lo := hbd.1.1
    have hh_hi := hbd.1.2.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_bandDeltaMax σSq c C_mult k) zero_le_two))
      hAr_pos.le)
    have hnum_lo : (α (Fintype.equivFin K k).1 - Δ_max - 1) * (A_r : ℝ) ≤
        sampleSum ω (d.N t) k c - (d.N t k c : ℝ) * F k c := by
      rw [hsum_split]; dsimp [α, Δ_max] at *; linarith
    have hnum_hi : sampleSum ω (d.N t) k c - (d.N t k c : ℝ) * F k c ≤
        (α (Fintype.equivFin K k).1 + 3 * Δ_max + 1) * (A_r : ℝ) := by
      rw [hsum_split]; dsimp [α, Δ_max] at *; linarith
    have hα_pos : 0 ≤ α (Fintype.equivFin K k).1 - Δ_max - 1 := by
      have := bandAlpha_lower hσ c hC1 M_gap (Fintype.equivFin K k).1
      have := Nat.cast_nonneg (α := ℝ) M_gap; dsimp [α, Δ_max]; linarith
    have hΔ_pos : 0 < Δ_max :=
      (bandDelta_pos hσ c hC1 k).trans_le (le_bandDeltaMax σSq c C_mult k)
    have hybar_eq : sampleSum ω (d.N t) k c / (d.N t k c : ℝ) - F k c =
        (sampleSum ω (d.N t) k c - (d.N t k c : ℝ) * F k c) / (d.N t k c : ℝ) := by
      field_simp [hNk_pos.ne']
    have hy_lo : (α (Fintype.equivFin K k).1 - Δ_max - 1) / (C_mult : ℝ) *
          ((A_r : ℝ) / (B_r : ℝ)) ≤ sampleSum ω (d.N t) k c / (d.N t k c : ℝ) - F k c := by
      rw [hybar_eq]
      calc (α (Fintype.equivFin K k).1 - Δ_max - 1) / (C_mult : ℝ) * ((A_r : ℝ) / (B_r : ℝ))
          = ((α (Fintype.equivFin K k).1 - Δ_max - 1) * (A_r : ℝ)) /
              ((C_mult : ℝ) * (B_r : ℝ)) := by ring
        _ ≤ ((α (Fintype.equivFin K k).1 - Δ_max - 1) * (A_r : ℝ)) / (d.N t k c : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg hα_pos hAr_pos.le) hNk_pos
              (by exact_mod_cast hUk)
        _ ≤ _ := div_le_div_of_nonneg_right hnum_lo hNk_pos.le
    have hy_hi : sampleSum ω (d.N t) k c / (d.N t k c : ℝ) - F k c ≤
        (α (Fintype.equivFin K k).1 + 3 * Δ_max + 1) * ((A_r : ℝ) / (B_r : ℝ)) := by
      rw [hybar_eq]
      have hpos_c : 0 ≤ (α (Fintype.equivFin K k).1 + 3 * Δ_max + 1) * (A_r : ℝ) := by nlinarith
      calc (sampleSum ω (d.N t) k c - (d.N t k c : ℝ) * F k c) / (d.N t k c : ℝ)
          ≤ ((α (Fintype.equivFin K k).1 + 3 * Δ_max + 1) * (A_r : ℝ)) / (d.N t k c : ℝ) :=
            div_le_div_of_nonneg_right hnum_hi hNk_pos.le
        _ ≤ ((α (Fintype.equivFin K k).1 + 3 * Δ_max + 1) * (A_r : ℝ)) / (B_r : ℝ) :=
            div_le_div_of_nonneg_left hpos_c hBr_pos (Nat.cast_le.mpr hBk)
        _ = _ := by ring
    have herr_le : |d.μ t k c - sampleSum ω (d.N t) k c / (d.N t k c : ℝ)| ≤
        R_err * ((A_r : ℝ) / (B_r : ℝ)) := by
      have hv_ub : d.v t k c ≤ d.C_v / (B_r : ℝ) :=
        ((d.hv_ge_one t k c hNk1).2).trans
          (div_le_div_of_nonneg_left hCv_pos.le hBr_pos (Nat.cast_le.mpr hBk))
      have hsqrt_B : (A_r : ℝ) ≤ Real.sqrt (B_r : ℝ) := by
        rw [← Real.sqrt_sq hAr_pos.le]; exact Real.sqrt_le_sqrt (by exact_mod_cast hBr_ge)
      have hinv_B : 1 / Real.sqrt (B_r : ℝ) ≤ 2 * ((A_r : ℝ) / (B_r : ℝ)) := by
        have h1 : 1 / Real.sqrt (B_r : ℝ) ≤ 1 / (A_r : ℝ) :=
          one_div_le_one_div_of_le hAr_pos hsqrt_B
        have h2 : 1 / (A_r : ℝ) ≤ 2 * ((A_r : ℝ) / (B_r : ℝ)) := by
          have hBr_cast : (B_r : ℝ) ≤ 2 * (A_r : ℝ) ^ 2 := by exact_mod_cast hBr_le
          rw [← mul_div_assoc, div_le_div_iff₀ hAr_pos hBr_pos]; nlinarith
        exact h1.trans h2
      calc |d.μ t k c - sampleSum ω (d.N t) k c / (d.N t k c : ℝ)|
          ≤ d.K_res * Real.sqrt (d.v t k c) := d.hres t k c hNk1
        _ ≤ d.K_res * Real.sqrt (d.C_v / (B_r : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_ub) d.hK_res
        _ = d.K_res * Real.sqrt d.C_v * (1 / Real.sqrt (B_r : ℝ)) := by
            rw [Real.sqrt_div hCv_pos.le]; ring
        _ ≤ d.K_res * Real.sqrt d.C_v * (2 * ((A_r : ℝ) / (B_r : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_B (mul_nonneg d.hK_res (Real.sqrt_nonneg _))
        _ = R_err * ((A_r : ℝ) / (B_r : ℝ)) := by dsimp [R_err]; ring
    have herr_abs := abs_le.mp herr_le
    exact ⟨by linarith, by linarith⟩
  obtain ⟨_, h₁_hi⟩ := hsingle k₁ hB₁ hU₁
  obtain ⟨h₂_lo, _⟩ := hsingle k₂ hB₂ hU₂
  have hgap := bandAlpha_gap hσ c hC1 M_gap hidx
  have hdiff_ge : (Real.sqrt (4 * d.C_v * (Z_fin + 1)) + 3) * ((A_r : ℝ) / (B_r : ℝ)) ≤
      d.μ t k₂ c - d.μ t k₁ c := by
    have hsub : d.μ t k₂ c - d.μ t k₁ c = (d.μ t k₂ c - F k₂ c) - (d.μ t k₁ c - F k₁ c) := by
      rw [hF_eq]; ring
    have hc_ge : Real.sqrt (4 * d.C_v * (Z_fin + 1)) + 3 ≤
        (α (Fintype.equivFin K k₂).1 - Δ_max - 1) / (C_mult : ℝ) - R_err -
          (α (Fintype.equivFin K k₁).1 + 3 * Δ_max + 1 + R_err) := by
      dsimp [α, Δ_max, R_err] at *; linarith
    rw [hsub]
    calc (Real.sqrt (4 * d.C_v * (Z_fin + 1)) + 3) * ((A_r : ℝ) / (B_r : ℝ))
        ≤ ((α (Fintype.equivFin K k₂).1 - Δ_max - 1) / (C_mult : ℝ) - R_err -
            (α (Fintype.equivFin K k₁).1 + 3 * Δ_max + 1 + R_err)) * ((A_r : ℝ) / (B_r : ℝ)) :=
          mul_le_mul_of_nonneg_right hc_ge (div_pos hAr_pos hBr_pos).le
      _ ≤ _ := by linarith
  have hrad_nn : 0 ≤ 4 * d.C_v * (Z_fin + 1) := by positivity
  have hlt_μ : d.μ t k₁ c < d.μ t k₂ c := by
    have : 0 < (Real.sqrt (4 * d.C_v * (Z_fin + 1)) + 3) * ((A_r : ℝ) / (B_r : ℝ)) :=
      mul_pos (by positivity) (div_pos hAr_pos hBr_pos)
    linarith
  refine ⟨hlt_μ, ?_⟩
  have hv_sum_pos : 0 < d.v t k₂ c + d.v t k₁ c := add_pos (d.hv_pos t k₂ c) (d.hv_pos t k₁ c)
  have hv_sum_ub : d.v t k₂ c + d.v t k₁ c ≤ 2 * d.C_v / (B_r : ℝ) := by
    have hv1 := ((d.hv_ge_one t k₁ c (hB1_pos.trans hB₁)).2).trans
      (div_le_div_of_nonneg_left hCv_pos.le hBr_pos (Nat.cast_le.mpr hB₁))
    have hv2 := ((d.hv_ge_one t k₂ c (hB1_pos.trans hB₂)).2).trans
      (div_le_div_of_nonneg_left hCv_pos.le hBr_pos (Nat.cast_le.mpr hB₂))
    exact (add_le_add hv2 hv1).trans_eq (by ring)
  have hsq_ge : 4 * d.C_v * (Z_fin + 1) * ((A_r : ℝ) / (B_r : ℝ)) ^ 2 ≤
      (d.μ t k₂ c - d.μ t k₁ c) ^ 2 := by
    have hbase : Real.sqrt (4 * d.C_v * (Z_fin + 1)) * ((A_r : ℝ) / (B_r : ℝ)) ≤
        d.μ t k₂ c - d.μ t k₁ c := by
      have : 0 ≤ 3 * ((A_r : ℝ) / (B_r : ℝ)) := by positivity
      linarith
    calc 4 * d.C_v * (Z_fin + 1) * ((A_r : ℝ) / (B_r : ℝ)) ^ 2
        = (Real.sqrt (4 * d.C_v * (Z_fin + 1)) * ((A_r : ℝ) / (B_r : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
      _ ≤ (d.μ t k₂ c - d.μ t k₁ c) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbase 2
  have hA2_ge : (1 : ℝ) / 2 ≤ (A_r : ℝ) ^ 2 / (B_r : ℝ) := by
    rw [div_le_div_iff₀ zero_lt_two hBr_pos]
    have : (B_r : ℝ) ≤ 2 * (A_r : ℝ) ^ 2 := by exact_mod_cast hBr_le
    linarith
  calc Z_fin < Z_fin + 1 := lt_add_one Z_fin
    _ = 2 * (Z_fin + 1) * (1 / 2) := by ring
    _ ≤ 2 * (Z_fin + 1) * ((A_r : ℝ) ^ 2 / (B_r : ℝ)) :=
        mul_le_mul_of_nonneg_left hA2_ge (by positivity)
    _ = (4 * d.C_v * (Z_fin + 1) * ((A_r : ℝ) / (B_r : ℝ)) ^ 2) / (2 * d.C_v / (B_r : ℝ)) := by
        field_simp [hCv_pos.ne', hBr_pos.ne']; ring
    _ ≤ (d.μ t k₂ c - d.μ t k₁ c) ^ 2 / (2 * d.C_v / (B_r : ℝ)) :=
        div_le_div_of_nonneg_right hsq_ge (by positivity)
    _ ≤ (d.μ t k₂ c - d.μ t k₁ c) ^ 2 / (d.v t k₂ c + d.v t k₁ c) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hv_sum_pos hv_sum_ub

end EstimatorTrajectory

/-! ### 4. Single-Context Infinite Sampling, Global Infinite Sampling, and Strong Consistency -/

section InfiniteSamplingEndgame

private lemma seqOcba_BoundedMu {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {F : K → C → ℝ} {ω : ObsSpace K C}
    (d : SeqOcbaTrajectory F ω) :
    ∃ B_μ : ℝ, 1 ≤ B_μ ∧ ∀ᶠ t in atTop, ∀ (k : K) (c : C), |d.μ t k c| ≤ B_μ := by
  choose μ_lim hlim using fun (p : K × C) ↦ d.hlim_any p.1 p.2
  let B_μ : ℝ := 1 + (Finset.univ : Finset (K × C)).sup' Finset.univ_nonempty
    fun p ↦ |μ_lim p| + 1
  have hB1 : 1 ≤ B_μ := le_add_of_nonneg_right
    ((by positivity : 0 ≤ |μ_lim (Classical.arbitrary (K × C))| + 1).trans
      (Finset.le_sup' (fun p : K × C ↦ |μ_lim p| + 1) (Finset.mem_univ _)))
  have hev : ∀ p : K × C, ∀ᶠ t in atTop, |d.μ t p.1 p.2| ≤ B_μ := fun p ↦ by
    filter_upwards [Metric.tendsto_nhds.mp (hlim p) 1 one_pos] with t ht
    rw [Real.dist_eq] at ht
    have h1 : |d.μ t p.1 p.2| ≤ |μ_lim p| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (d.μ t p.1 p.2) (μ_lim p)]
    have h2 : |μ_lim p| + 1 ≤ B_μ :=
      (Finset.le_sup' (fun q : K × C ↦ |μ_lim q| + 1) (Finset.mem_univ p)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact h1.trans h2
  refine ⟨B_μ, hB1, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hev] with t ht k c
  exact ht (k, c)

private lemma seqOcba_single_context {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c)
    {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F σSq)
    (d : SeqOcbaTrajectory F ω) {c : C}
    (hctx : Tendsto (fun t ↦ contextCount (d.N t) c) atTop atTop) :
    ∀ k : K, Tendsto (fun t ↦ d.N t k c) atTop atTop := by
  classical
  intro k_goal; by_contra hnot_goal
  let K_inf : Finset K := Finset.univ.filter fun k ↦ Tendsto (fun t ↦ d.N t k c) atTop atTop
  let K_fin : Finset K := Finset.univ.filter fun k ↦ ¬ Tendsto (fun t ↦ d.N t k c) atTop atTop
  have hmem_part : ∀ k : K, k ∈ K_inf ∨ k ∈ K_fin := fun k ↦ by
    by_cases h : Tendsto (fun t ↦ d.N t k c) atTop atTop
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hdisj_part : ∀ {k : K}, k ∈ K_inf → k ∈ K_fin → False := fun {k} h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hK_fin_ne : K_fin.Nonempty := ⟨k_goal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_goal⟩⟩
  have hfin_ev : ∀ k ∈ K_fin, ∃ M : ℕ, ∀ᶠ t in atTop, d.N t k c = M := fun k hk ↦ by
    by_contra hno
    exact (Finset.mem_filter.mp hk).2 (tendsto_atTop_of_mono_not_fin (d.N_mono k c) hno)
  choose M_of hM_of using fun k : K_fin ↦ hfin_ev k.1 k.2
  obtain ⟨B_μ, hB_μ1, hB_μ_ev⟩ := seqOcba_BoundedMu d
  have hB_μ_pos : 0 < B_μ := zero_lt_one.trans_le hB_μ1
  obtain ⟨T₁, hT₁_all⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((Filter.eventually_all.mpr hM_of).and hB_μ_ev))
  have hT₁_ge1 : 1 ≤ T₁ := (hT₁_all T₁ le_rfl).1
  have hconst_fin : ∀ {t : ℕ}, T₁ ≤ t → ∀ k ∈ K_fin, d.N t k c = d.N T₁ k c := fun {t} ht k hk ↦
    ((hT₁_all t ht).2.1 ⟨k, hk⟩).trans ((hT₁_all T₁ le_rfl).2.1 ⟨k, hk⟩).symm
  have hμ_bd : ∀ {t : ℕ}, T₁ ≤ t → ∀ k : K, |d.μ t k c| ≤ B_μ :=
    fun {t} ht k ↦ (hT₁_all t ht).2.2 k c
  have htot_pos : ∀ {t : ℕ}, T₁ ≤ t → 0 < totalCount (d.N t) := fun {t} ht ↦ by
    rw [d.totalCount_eq t]; omega
  have hsel_inf : ∀ {t : ℕ}, T₁ ≤ t → (gpCOcbaChoice (d.μ t) (d.v t) (d.N t)).2 = c →
      (gpCOcbaChoice (d.μ t) (d.v t) (d.N t)).1 ∈ K_inf := fun {t} ht hsnd ↦ by
    let p := gpCOcbaChoice (d.μ t) (d.v t) (d.N t)
    rcases hmem_part p.1 with hinf | hfin
    · exact hinf
    · exfalso
      have h1 := hconst_fin (Nat.le_succ_of_le ht) p.1 hfin
      have h2 := hconst_fin ht p.1 hfin
      have hinc : d.N (t + 1) p.1 c = d.N t p.1 c + 1 := by
        rw [d.hstep t, incrementCount_apply]
        exact ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hsnd.symm⟩).elim
      change d.N (t + 1) p.1 c = d.N T₁ p.1 c at h1; omega
  have hK_inf_ne : K_inf.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop T₁).and
      (hctx.eventually_gt_atTop (contextCount (d.N T₁) c))).exists
    have heq_ctx : contextCount (d.N t) c = contextCount (d.N T₁) c := by
      rw [contextCount_def, contextCount_def]
      refine Finset.sum_congr rfl fun k _ ↦ hconst_fin ht1 k ?_
      rcases hmem_part k with hi | hf; · simp [hemp] at hi
      · exact hf
    omega
  let M_fin : ℕ := K_fin.sup' hK_fin_ne (fun k ↦ d.N T₁ k c) + 1
  have hM_fin1 : 1 ≤ M_fin := by omega
  have hN_fin_le : ∀ {t : ℕ}, T₁ ≤ t → ∀ k ∈ K_fin, d.N t k c ≤ M_fin := fun {t} ht k hk ↦ by
    rw [hconst_fin ht k hk]
    exact (Finset.le_sup' (fun k' ↦ d.N T₁ k' c) hk).trans (Nat.le_succ _)
  let v_fmin : ℝ := min d.v_floor0 (d.c_v / (M_fin : ℝ))
  have hv_fmin_pos : 0 < v_fmin := lt_min d.hv_floor0 (div_pos d.hc_v (Nat.cast_pos.mpr hM_fin1))
  let R_fin : ℝ := (M_fin : ℝ) ^ 2 / d.c_v
  have hR_fin_pos : 0 < R_fin := div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hM_fin1)) d.hc_v
  let Z_fin : ℝ := (2 * B_μ) ^ 2 / v_fmin
  have hZ_fin_pos : 0 < Z_fin := div_pos (sq_pos_of_pos (by positivity)) hv_fmin_pos
  have hzeta_fin : ∀ {t : ℕ}, T₁ ≤ t → ∀ k_fin ∈ K_fin,
      gpCOcbaZeta (d.μ t) (d.v t) k_fin c ≤ Z_fin := fun {t} ht k_fin hk_fin ↦ by
    rw [gpCOcbaZeta_def]
    let b := predictedBest (d.μ t) c
    have hv_lo : v_fmin ≤ d.v t b c + d.v t k_fin c := by
      have h1 := (d.hv_pos t b c).le
      have h2 := d.v_lower_fin (hN_fin_le ht k_fin hk_fin)
      linarith
    have hnum_hi : (d.μ t b c - d.μ t k_fin c) ^ 2 ≤ (2 * B_μ) ^ 2 := by
      have h2B : 0 ≤ 2 * B_μ := by positivity
      have habs : |d.μ t b c - d.μ t k_fin c| ≤ 2 * B_μ :=
        (abs_sub _ _).trans (by linarith [hμ_bd ht b, hμ_bd ht k_fin])
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact (div_le_div_of_nonneg_right hnum_hi (by linarith)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hv_fmin_pos hv_lo)
  let F_0 : ℝ := K_inf.sup' hK_inf_ne fun k ↦ F k c
  obtain ⟨k_opt, hk_opt_inf, hk_opt_eq⟩ := Finset.exists_mem_eq_sup' hK_inf_ne fun k ↦ F k c
  have hF_tie : ∀ k ∈ K_inf, F k c = F_0 := by
    intro k_in hk_in; by_contra hne_F
    have hlt_F : F k_in c < F_0 :=
      lt_of_le_of_ne (Finset.le_sup' (fun k ↦ F k c) hk_in) hne_F
    let K_sub := K_inf.filter fun k ↦ F k c < F_0
    have hK_sub_ne : K_sub.Nonempty := ⟨k_in, Finset.mem_filter.mpr ⟨hk_in, hlt_F⟩⟩
    let δ : ℝ := (K_sub.inf' hK_sub_ne fun k ↦ F_0 - F k c) / 3
    have hδ_pos : 0 < δ := div_pos ((Finset.lt_inf'_iff _).mpr fun k hk ↦
      sub_pos.mpr (Finset.mem_filter.mp hk).2) (by norm_num)
    have hCv_pos : 0 < d.C_v := d.hc_v.trans_le d.hcC
    let L_sub : ℕ := max (Nat.ceil (Real.sqrt (d.C_v * R_fin)) + 1)
      (Nat.ceil (2 * d.C_v * (Z_fin + 1) / δ ^ 2) + 1)
    have hL_sub1 : 1 ≤ L_sub := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
    have hL_R : R_fin < (L_sub : ℝ) ^ 2 / d.C_v := by
      have h1 : Real.sqrt (d.C_v * R_fin) < (L_sub : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_succ_self _).trans_le (le_max_left _ _))
      have hsq : d.C_v * R_fin < (L_sub : ℝ) ^ 2 := by
        calc d.C_v * R_fin = (Real.sqrt (d.C_v * R_fin)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ < (L_sub : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      exact (lt_div_iff₀ hCv_pos).mpr (by linarith)
    have hL_Z : Z_fin < δ ^ 2 / (2 * d.C_v / (L_sub : ℝ)) := by
      have h1 : 2 * d.C_v * (Z_fin + 1) / δ ^ 2 < (L_sub : ℝ) := (Nat.le_ceil _).trans_lt
        (by exact_mod_cast (Nat.lt_succ_self _).trans_le (le_max_right _ _))
      have hL_pos : (0 : ℝ) < (L_sub : ℝ) := Nat.cast_pos.mpr hL_sub1
      have hden_pos : 0 < 2 * d.C_v / (L_sub : ℝ) := by positivity
      rw [div_div_eq_mul_div, lt_div_iff₀ (by positivity)]
      rw [div_lt_iff₀ (sq_pos_of_pos hδ_pos)] at h1; nlinarith
    have hev_inf : ∀ k : K_inf, ∀ᶠ t in atTop,
        L_sub ≤ d.N t k.1 c ∧ |d.μ t k.1 c - F k.1 c| < δ := fun k ↦
      ((Finset.mem_filter.mp k.2).2.eventually_ge_atTop L_sub).and
        (by simpa [Real.dist_eq] using
          Metric.tendsto_nhds.mp (d.hlim_inf k.1 c (Finset.mem_filter.mp k.2).2) δ hδ_pos)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((eventually_ge_atTop T₁).and
      (Filter.eventually_all.mpr hev_inf))
    have hT₁_T₂ : T₁ ≤ T₂ := (hT₂ T₂ le_rfl).1
    have hfreeze_sub : ∀ t ≥ T₂, d.N t k_in c = d.N T₂ k_in c := by
      intro t ht; induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        have ht₁ : T₁ ≤ t := hT₁_T₂.trans ht
        have hstep_ne : gpCOcbaChoice (d.μ t) (d.v t) (d.N t) ≠ (k_in, c) := by
          intro hsel
          have hsnd : (gpCOcbaMinPair (d.μ t) (d.v t)).2 = c := by
            rw [← gpCOcbaChoice_snd (d.μ t) (d.v t) (d.N t), hsel]
          let b := predictedBest (d.μ t) c
          have hb_inf : b ∈ K_inf := by
            rcases hmem_part b with hbi | hbf; · exact hbi
            · exfalso
              have hpsi : gpCOcbaPsi1 (empFracGlobal (d.N t)) (d.μ t) (d.v t) c <
                  gpCOcbaPsi2 (empFracGlobal (d.N t)) (d.μ t) (d.v t) c := by
                rw [gpCOcbaPsi_lt_empFracGlobal_iff (htot_pos ht₁)]
                have hne_b : k_opt ≠ b := fun h ↦ hdisj_part hk_opt_inf (h ▸ hbf)
                have hlo_opt : (L_sub : ℝ) ^ 2 / d.C_v ≤ (d.N t k_opt c : ℝ) / d.v t k_opt c :=
                  d.ratio_lower hL_sub1 ((hT₂ t ht).2 ⟨k_opt, hk_opt_inf⟩).1
                have hhi_b : (d.N t b c : ℝ) / d.v t b c ≤ R_fin :=
                  d.ratio_upper (hN_fin_le ht₁ b hbf)
                have hle_sum : (d.N t k_opt c : ℝ) / d.v t k_opt c ≤
                    ∑ k ∈ Finset.univ.erase b, (d.N t k c : ℝ) / d.v t k c :=
                  Finset.single_le_sum
                    (f := fun k ↦ (d.N t k c : ℝ) / d.v t k c)
                    (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (d.hv_pos t k c).le)
                    (Finset.mem_erase.mpr ⟨hne_b, Finset.mem_univ _⟩)
                linarith
              have hch : gpCOcbaChoice (d.μ t) (d.v t) (d.N t) = (b, c) := by
                rw [gpCOcbaChoice_def]; dsimp only
                rw [hsnd, ite_eq_left_iff.mpr fun h ↦ (h hpsi).elim]
              exact hdisj_part (by simpa [hch] using hsel_inf ht₁ (by simp [hch])) hbf
          have hgap_b : δ < d.μ t b c - d.μ t k_in c := by
            have h3δ : 3 * δ ≤ F_0 - F k_in c := by
              have hmem_sub : k_in ∈ K_sub := Finset.mem_filter.mpr ⟨hk_in, hlt_F⟩
              have := Finset.inf'_le (fun k ↦ F_0 - F k c) hmem_sub
              dsimp [δ]; linarith
            have hopt_μ := abs_lt.mp ((hT₂ t ht).2 ⟨k_opt, hk_opt_inf⟩).2
            have hin_μ := abs_lt.mp ((hT₂ t ht).2 ⟨k_in, hk_in⟩).2
            have hb_ge_opt : d.μ t k_opt c ≤ d.μ t b c := le_predictedBest (d.μ t) c k_opt
            linarith [hk_opt_eq]
          have hne_kin_b : k_in ≠ b := fun h ↦ by subst h; linarith
          have hmin_eq : gpCOcbaMinPair (d.μ t) (d.v t) = (k_in, c) := by
            rw [gpCOcbaChoice_def] at hsel; dsimp only at hsel
            split_ifs at hsel with hpsi
            · rw [hsnd] at hsel; exact absurd (Prod.mk.inj hsel).1.symm hne_kin_b
            · exact hsel
          obtain ⟨k_fin, hk_fin⟩ := hK_fin_ne
          have hkfin_ne_b : k_fin ≠ b := fun h ↦ hdisj_part hb_inf (h ▸ hk_fin)
          have hzeta_le : gpCOcbaZeta (d.μ t) (d.v t) k_in c ≤ Z_fin := by
            have h1 := gpCOcbaZeta_gpCOcbaMinPair_le (d.μ t) (d.v t) (c := c) hkfin_ne_b
            rw [hmin_eq] at h1; exact h1.trans (hzeta_fin ht₁ k_fin hk_fin)
          have hv_ub_sub : d.v t b c + d.v t k_in c ≤ 2 * d.C_v / (L_sub : ℝ) := by
            have hL_pos : (0 : ℝ) < (L_sub : ℝ) := Nat.cast_pos.mpr hL_sub1
            have hNb := ((hT₂ t ht).2 ⟨b, hb_inf⟩).1
            have hNin := ((hT₂ t ht).2 ⟨k_in, hk_in⟩).1
            have hv1 := ((d.hv_ge_one t b c (hL_sub1.trans hNb)).2).trans
              (div_le_div_of_nonneg_left hCv_pos.le hL_pos (Nat.cast_le.mpr hNb))
            have hv2 := ((d.hv_ge_one t k_in c (hL_sub1.trans hNin)).2).trans
              (div_le_div_of_nonneg_left hCv_pos.le hL_pos (Nat.cast_le.mpr hNin))
            exact (add_le_add hv1 hv2).trans_eq (by ring)
          have hzeta_gt : Z_fin < gpCOcbaZeta (d.μ t) (d.v t) k_in c := by
            rw [gpCOcbaZeta_def]
            have hv_pos_sum : 0 < d.v t b c + d.v t k_in c :=
              add_pos (d.hv_pos t b c) (d.hv_pos t k_in c)
            calc Z_fin < δ ^ 2 / (2 * d.C_v / (L_sub : ℝ)) := hL_Z
              _ ≤ (d.μ t b c - d.μ t k_in c) ^ 2 / (2 * d.C_v / (L_sub : ℝ)) :=
                  div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hgap_b.le 2)
                    (by positivity)
              _ ≤ (d.μ t b c - d.μ t k_in c) ^ 2 / (d.v t b c + d.v t k_in c) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) hv_pos_sum hv_ub_sub
          linarith
        rw [d.hstep t, incrementCount_of_ne _ hstep_ne.symm, ih]
    obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop T₂).and
      ((Finset.mem_filter.mp hk_in).2.eventually_gt_atTop (d.N T₂ k_in c))).exists
    exact ht2.ne (hfreeze_sub t ht1).symm
  let d_card : ℕ := Fintype.card K
  have hd_card1 : 1 ≤ d_card := Fintype.card_pos
  have hCv_pos : 0 < d.C_v := d.hc_v.trans_le d.hcC
  have hcv_pos : 0 < d.c_v := d.hc_v
  let Λ : ℕ := Nat.ceil (Real.sqrt (2 * (d_card : ℝ) * d.C_v / d.c_v)) + 4
  have hΛ4 : 4 ≤ Λ := by omega
  have hΛ_ineq : 2 * (d_card : ℝ) / d.c_v < ((Λ - 1 : ℕ) : ℝ) ^ 2 / d.C_v := by
    have h1 : Real.sqrt (2 * (d_card : ℝ) * d.C_v / d.c_v) < ((Λ - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans_lt (by
        have : Nat.ceil (Real.sqrt (2 * (d_card : ℝ) * d.C_v / d.c_v)) < Λ - 1 := by
          dsimp [Λ]; omega
        exact_mod_cast this)
    have hsq : 2 * (d_card : ℝ) * d.C_v / d.c_v < ((Λ - 1 : ℕ) : ℝ) ^ 2 := by
      calc 2 * (d_card : ℝ) * d.C_v / d.c_v
          = (Real.sqrt (2 * (d_card : ℝ) * d.C_v / d.c_v)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ < ((Λ - 1 : ℕ) : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rw [lt_div_iff₀ hCv_pos]
    calc 2 * (d_card : ℝ) / d.c_v * d.C_v = 2 * (d_card : ℝ) * d.C_v / d.c_v := by ring
      _ < ((Λ - 1 : ℕ) : ℝ) ^ 2 := hsq
  let C_mult : ℕ := Λ ^ (d_card + 1)
  have hC_mult4 : 4 ≤ C_mult := by
    calc 4 ≤ Λ ^ 1 := by simp [hΛ4]
      _ ≤ Λ ^ (d_card + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC1 : 1 ≤ C_mult := by omega
  let M_gap : ℕ := Nat.ceil (4 * d.K_res * Real.sqrt d.C_v + Real.sqrt (4 * d.C_v * (Z_fin + 1)))
  have hM_gap : 4 * d.K_res * Real.sqrt d.C_v + Real.sqrt (4 * d.C_v * (Z_fin + 1)) ≤ (M_gap : ℝ) :=
    Nat.le_ceil _
  have hev_r : ∀ᶠ r in atTop,
      (∀ k ∈ K_inf, d.N T₁ k c < bandMid C_mult r) ∧
        d.c_v * R_fin < (bandMid C_mult r : ℝ) ^ 2 ∧
        (∀ k : K, |∑ j ∈ Finset.range (bandStart C_mult r), (ω j (k, c) - F k c)| ≤
          (1 / 2) * (bandStart C_mult r : ℝ)) := by
    have hAtend := tendsto_bandStart_atTop hC1
    have h1 : ∀ᶠ r in atTop, ∀ k ∈ K_inf, d.N T₁ k c < bandMid C_mult r := by
      have h1' : ∀ k : K_inf, ∀ᶠ r in atTop, d.N T₁ k.1 c < bandMid C_mult r := fun k ↦
        (tendsto_bandMid_atTop hC1).eventually_gt_atTop (d.N T₁ k.1 c)
      filter_upwards [Filter.eventually_all.mpr h1'] with r hr k hk using hr ⟨k, hk⟩
    have h2 : ∀ᶠ r in atTop, d.c_v * R_fin < (bandMid C_mult r : ℝ) ^ 2 := by
      filter_upwards [(tendsto_bandMid_atTop hC1).eventually_gt_atTop
        (Nat.ceil (Real.sqrt (d.c_v * R_fin)) + 1)] with r hr
      have hlt_real : Real.sqrt (d.c_v * R_fin) < (bandMid C_mult r : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_succ_self _).trans_le hr.le)
      calc d.c_v * R_fin = (Real.sqrt (d.c_v * R_fin)) ^ 2 :=
            (Real.sq_sqrt (mul_nonneg hcv_pos.le hR_fin_pos.le)).symm
        _ < (bandMid C_mult r : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hlt_real (Real.sqrt_nonneg _) two_ne_zero
    have h3 : ∀ᶠ r in atTop, ∀ k : K,
        |∑ j ∈ Finset.range (bandStart C_mult r), (ω j (k, c) - F k c)| ≤
          (1 / 2) * (bandStart C_mult r : ℝ) := by
      refine Filter.eventually_all.mpr fun k ↦ ?_
      have hlim0 : Tendsto (fun m : ℕ ↦
          (∑ j ∈ Finset.range m, ω j (k, c)) / (m : ℝ) - F k c) atTop (𝓝 0) := by
        simpa [sub_self] using
          (mem_sllnEvent_of_mem_gpCOcbaGoodEvent hgood k c).sub (tendsto_const_nhds (x := F k c))
      filter_upwards [Metric.tendsto_nhds.mp (hlim0.comp hAtend) (1 / 2) (by norm_num)] with r hr
      simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hr
      have hA_pos : (0 : ℝ) < (bandStart C_mult r : ℝ) :=
        Nat.cast_pos.mpr (by have := four_le_bandStart hC1 r; omega)
      have hdiv_eq : (∑ j ∈ Finset.range (bandStart C_mult r), ω j (k, c)) /
            (bandStart C_mult r : ℝ) - F k c =
          (∑ j ∈ Finset.range (bandStart C_mult r), (ω j (k, c) - F k c)) /
            (bandStart C_mult r : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hA_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hA_pos, div_lt_iff₀ hA_pos] at hr
      exact hr.le
    exact h1.and (h2.and h3)
  obtain ⟨r, hband, hT₁_lt, hBr_Rfin, hpref⟩ :=
    ((frequently_bandEvent_of_mem_gpCOcbaGoodEvent hgood c hC_mult4 M_gap).and_eventually
      hev_r).exists
  let B_r := bandMid C_mult r
  have hBr4 : 4 ≤ B_r := (four_le_bandStart hC1 r).trans (bandStart_le_bandMid C_mult r)
  let idx := Fintype.equivFin K
  let P_hit (s : ℕ) : Prop :=
    ∃ k ∈ K_inf, Λ ^ ((idx k).1 + 2) * B_r ≤ d.N (T₁ + s) k c
  have hex_P : ∃ s : ℕ, P_hit s := by
    obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop T₁).and
      ((Finset.mem_filter.mp hk_opt_inf).2.eventually_ge_atTop
        (Λ ^ ((idx k_opt).1 + 2) * B_r))).exists
    exact ⟨t - T₁, k_opt, hk_opt_inf, by rwa [Nat.add_sub_of_le ht1]⟩
  let s_star : ℕ := Nat.find hex_P
  have hs_star_pos : 1 ≤ s_star := by
    by_contra hs0
    have h0 : s_star = 0 := by omega
    obtain ⟨k, hk_inf, hge⟩ := (h0 ▸ Nat.find_spec hex_P : P_hit 0)
    have hge' : Λ ^ ((idx k).1 + 2) * B_r ≤ d.N T₁ k c := by simpa using hge
    have hlt : d.N T₁ k c < B_r := hT₁_lt k hk_inf
    have h1 : 1 ≤ Λ ^ ((idx k).1 + 2) := Nat.one_le_pow _ _ (by omega)
    have hle : B_r ≤ Λ ^ ((idx k).1 + 2) * B_r := Nat.le_mul_of_pos_left B_r h1
    omega
  let t : ℕ := T₁ + (s_star - 1)
  have ht_ge_T₁ : T₁ ≤ t := Nat.le_add_right _ _
  have ht_succ : t + 1 = T₁ + s_star := by dsimp [t]; omega
  have hbelow : ∀ k ∈ K_inf, d.N t k c < Λ ^ ((idx k).1 + 2) * B_r := fun k hk ↦ by
    by_contra hnot_lt
    exact Nat.find_min hex_P (Nat.sub_lt hs_star_pos one_pos) ⟨k, hk, not_lt.mp hnot_lt⟩
  have hpow_le_C : ∀ k : K, Λ ^ ((idx k).1 + 2) ≤ C_mult := fun k ↦
    Nat.pow_le_pow_right (by omega) (by have := (idx k).2; change (idx k).1 < d_card at this; omega)
  have hN_le_top : ∀ k ∈ K_inf, d.N t k c ≤ C_mult * B_r := fun k hk ↦
    (hbelow k hk).le.trans (Nat.mul_le_mul_right B_r (hpow_le_C k))
  obtain ⟨k_hit, hk_hit_inf, hk_hit_ge⟩ := (ht_succ ▸ Nat.find_spec hex_P :
    ∃ k ∈ K_inf, Λ ^ ((idx k).1 + 2) * B_r ≤ d.N (t + 1) k c)
  have hk_hit_lt := hbelow k_hit hk_hit_inf
  have hk_hit_le1 := d.N_le_add_one t k_hit c
  have hk_hit_eq : d.N t k_hit c = Λ ^ ((idx k_hit).1 + 2) * B_r - 1 := by omega
  have hchoice_eq : gpCOcbaChoice (d.μ t) (d.v t) (d.N t) = (k_hit, c) := by
    by_contra hne_ch
    have hsame : d.N (t + 1) k_hit c = d.N t k_hit c := by
      rw [d.hstep t, incrementCount_of_ne _ (Ne.symm hne_ch)]
    omega
  have hsnd_eq : (gpCOcbaMinPair (d.μ t) (d.v t)).2 = c := by
    rw [← gpCOcbaChoice_snd (d.μ t) (d.v t) (d.N t), hchoice_eq]
  let i₀ : ℕ := (idx k_hit).1
  let M : ℕ := Λ ^ (i₀ + 1) * B_r
  have hBr_le_M : B_r ≤ M :=
    Nat.le_mul_of_pos_left B_r (Nat.one_le_pow _ _ (by omega))
  have hM1 : 1 ≤ M := by omega
  have hN_hit_ge : (Λ - 1) * M ≤ d.N t k_hit c := by
    have hmul : Λ ^ (i₀ + 2) * B_r = Λ * M := by dsimp [M]; rw [pow_succ']; ring
    have h1 : (Λ - 1) * M + M = Λ * M := by
      have : (Λ - 1) + 1 = Λ := by omega
      calc (Λ - 1) * M + M = ((Λ - 1) + 1) * M := by ring
        _ = Λ * M := by rw [this]
    have h2 : d.N t k_hit c = Λ * M - 1 := by rw [hk_hit_eq]; exact congrArg (· - 1) hmul
    omega
  have hBr_le_hit : B_r ≤ d.N t k_hit c := by
    calc B_r ≤ M := hBr_le_M
      _ ≤ (Λ - 1) * M := Nat.le_mul_of_pos_left M (by omega)
      _ ≤ d.N t k_hit c := hN_hit_ge
  have hsmall_idx : ∀ k ∈ K_inf, (idx k).1 < i₀ → d.N t k c < M := fun k hk hlt_i ↦
    (hbelow k hk).trans_le (Nat.mul_le_mul_right B_r
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hR_lt_M : R_fin < (M : ℝ) ^ 2 / d.c_v := by
    rw [lt_div_iff₀ d.hc_v, mul_comm]
    exact hBr_Rfin.trans_le (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hBr_le_M) 2)
  have hhit_ratio : 2 * (d_card : ℝ) * ((M : ℝ) ^ 2 / d.c_v) <
      (d.N t k_hit c : ℝ) / d.v t k_hit c := by
    have hlo := d.ratio_lower (Nat.mul_pos (by omega : 0 < Λ - 1) hM1) hN_hit_ge
    have hM_pos : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hM1)
    calc 2 * (d_card : ℝ) * ((M : ℝ) ^ 2 / d.c_v)
        = (2 * (d_card : ℝ) / d.c_v) * (M : ℝ) ^ 2 := by ring
      _ < (((Λ - 1 : ℕ) : ℝ) ^ 2 / d.C_v) * (M : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hΛ_ineq hM_pos
      _ = (((Λ - 1) * M : ℕ) : ℝ) ^ 2 / d.C_v := by push_cast; ring
      _ ≤ (d.N t k_hit c : ℝ) / d.v t k_hit c := hlo
  let b := predictedBest (d.μ t) c
  by_cases hhit_b : k_hit = b
  · have hpsi : gpCOcbaPsi1 (empFracGlobal (d.N t)) (d.μ t) (d.v t) c <
        gpCOcbaPsi2 (empFracGlobal (d.N t)) (d.μ t) (d.v t) c := by
      by_contra hnot_psi
      have hmin_eq : gpCOcbaMinPair (d.μ t) (d.v t) = (b, c) := by
        rw [gpCOcbaChoice_def] at hchoice_eq; dsimp only at hchoice_eq
        rw [hsnd_eq, ite_eq_right_iff.mpr fun hp ↦ (hnot_psi hp).elim, hhit_b] at hchoice_eq
        exact hchoice_eq
      exact gpCOcbaMinPair_fst_ne_predictedBest (d.μ t) (d.v t)
        (by rw [hmin_eq])
    rw [gpCOcbaPsi_lt_empFracGlobal_iff (htot_pos ht_ge_T₁)] at hpsi
    have hex_k₂ : ∃ k₂ ∈ Finset.univ.erase b,
        (M : ℝ) ^ 2 / d.c_v < (d.N t k₂ c : ℝ) / d.v t k₂ c := by
      by_contra hall_le; push Not at hall_le
      have hM2_pos : 0 < (M : ℝ) ^ 2 / d.c_v :=
        div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hM1)) hcv_pos
      have hsum_le : (∑ k ∈ Finset.univ.erase b, (d.N t k c : ℝ) / d.v t k c) ≤
          (d_card : ℝ) * ((M : ℝ) ^ 2 / d.c_v) := by
        calc (∑ k ∈ Finset.univ.erase b, (d.N t k c : ℝ) / d.v t k c)
            ≤ ∑ _k ∈ Finset.univ.erase b, (M : ℝ) ^ 2 / d.c_v :=
              Finset.sum_le_sum fun k hk ↦ hall_le k hk
          _ = ((Finset.univ.erase b).card : ℝ) * ((M : ℝ) ^ 2 / d.c_v) := by
              simp [nsmul_eq_mul]
          _ ≤ (d_card : ℝ) * ((M : ℝ) ^ 2 / d.c_v) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_univ _)) hM2_pos.le
      have hd_pos : 0 < (d_card : ℝ) * ((M : ℝ) ^ 2 / d.c_v) :=
        mul_pos (Nat.cast_pos.mpr hd_card1) hM2_pos
      have hpsi_b : (d.N t b c : ℝ) / d.v t b c <
          ∑ k ∈ Finset.univ.erase b, (d.N t k c : ℝ) / d.v t k c := hpsi
      rw [hhit_b] at hhit_ratio; linarith
    obtain ⟨k₂, hk₂_er, hk₂_gt⟩ := hex_k₂
    have hk₂_ne : k₂ ≠ b := (Finset.mem_erase.mp hk₂_er).1
    have hk₂_inf : k₂ ∈ K_inf := by
      rcases hmem_part k₂ with hi | hf; · exact hi
      · exfalso; have := d.ratio_upper (hN_fin_le ht_ge_T₁ k₂ hf); linarith
    have hk₂_M : M < d.N t k₂ c := by
      by_contra hle; have := d.ratio_upper (not_lt.mp hle); linarith
    have hidx_gt : i₀ < (idx k₂).1 := by
      by_contra hle
      have hlt_or_eq : (idx k₂).1 < i₀ ∨ (idx k₂).1 = i₀ := Nat.lt_or_eq_of_le (not_lt.mp hle)
      rcases hlt_or_eq with hlt | heq
      · exact (hsmall_idx k₂ hk₂_inf hlt).not_gt hk₂_M
      · exact hk₂_ne (idx.injective (Fin.ext (heq.trans (hhit_b ▸ rfl))))
    have hsep := band_sep_bounds hσ hC_mult4 hband hpref d hZ_fin_pos.le hM_gap
      ((hF_tie k_hit hk_hit_inf).trans (hF_tie k₂ hk₂_inf).symm) hidx_gt
      hBr_le_hit (hN_le_top k_hit hk_hit_inf)
      (hBr_le_M.trans hk₂_M.le) (hN_le_top k₂ hk₂_inf)
    have hle_pb := le_predictedBest (d.μ t) c k₂
    change d.μ t k₂ c ≤ d.μ t b c at hle_pb
    rw [← hhit_b] at hle_pb; exact hsep.1.not_ge hle_pb
  · have hnot_psi : ¬ (gpCOcbaPsi1 (empFracGlobal (d.N t)) (d.μ t) (d.v t) c <
        gpCOcbaPsi2 (empFracGlobal (d.N t)) (d.μ t) (d.v t) c) := by
      intro hpsi
      rw [gpCOcbaChoice_def] at hchoice_eq; dsimp only at hchoice_eq
      rw [hsnd_eq, ite_eq_left_iff.mpr fun h ↦ (h hpsi).elim] at hchoice_eq
      exact hhit_b (Prod.mk.inj hchoice_eq).1.symm
    have hmin_eq : gpCOcbaMinPair (d.μ t) (d.v t) = (k_hit, c) := by
      rw [gpCOcbaChoice_def] at hchoice_eq; dsimp only at hchoice_eq
      rw [hsnd_eq, ite_eq_right_iff.mpr fun hp ↦ (hnot_psi hp).elim] at hchoice_eq
      exact hchoice_eq
    rw [gpCOcbaPsi_lt_empFracGlobal_iff (htot_pos ht_ge_T₁), not_lt] at hnot_psi
    have hhit_le_sum : (d.N t k_hit c : ℝ) / d.v t k_hit c ≤
        ∑ k ∈ Finset.univ.erase b, (d.N t k c : ℝ) / d.v t k c :=
      Finset.single_le_sum (f := fun k ↦ (d.N t k c : ℝ) / d.v t k c)
        (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (d.hv_pos t k c).le)
        (Finset.mem_erase.mpr ⟨hhit_b, Finset.mem_univ _⟩)
    have hb_gt : (M : ℝ) ^ 2 / d.c_v < (d.N t b c : ℝ) / d.v t b c := by
      have hd1 : (1 : ℝ) ≤ 2 * (d_card : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d_card)
      have : (M : ℝ) ^ 2 / d.c_v ≤ 2 * (d_card : ℝ) * ((M : ℝ) ^ 2 / d.c_v) :=
        le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hcv_pos.le) hd1
      linarith
    have hb_inf : b ∈ K_inf := by
      rcases hmem_part b with hi | hf; · exact hi
      · exfalso; have := d.ratio_upper (hN_fin_le ht_ge_T₁ b hf); linarith
    have hb_M : M < d.N t b c := by
      by_contra hle; have := d.ratio_upper (not_lt.mp hle); linarith
    have hidx_gt : i₀ < (idx b).1 := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
      · exact (hsmall_idx b hb_inf hlt).not_gt hb_M
      · exact hhit_b (idx.injective (Fin.ext heq.symm))
    have hsep := band_sep_bounds hσ hC_mult4 hband hpref d hZ_fin_pos.le hM_gap
      ((hF_tie k_hit hk_hit_inf).trans (hF_tie b hb_inf).symm) hidx_gt
      hBr_le_hit (hN_le_top k_hit hk_hit_inf)
      (hBr_le_M.trans hb_M.le) (hN_le_top b hb_inf)
    obtain ⟨k_fin, hk_fin⟩ := hK_fin_ne
    have hkfin_ne_b : k_fin ≠ b := fun h ↦ hdisj_part hb_inf (h ▸ hk_fin)
    have hzeta_le : gpCOcbaZeta (d.μ t) (d.v t) k_hit c ≤ Z_fin := by
      have h1 := gpCOcbaZeta_gpCOcbaMinPair_le (d.μ t) (d.v t) (c := c) hkfin_ne_b
      rw [hmin_eq] at h1; exact h1.trans (hzeta_fin ht_ge_T₁ k_fin hk_fin)
    rw [gpCOcbaZeta_def] at hzeta_le; exact hsep.2.not_ge hzeta_le

private lemma seqOcba_all_pairs {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c)
    {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F σSq)
    (d : SeqOcbaTrajectory F ω) :
    ∀ (k : K) (c : C), Tendsto (fun t ↦ d.N t k c) atTop atTop := by
  classical
  suffices hctx_all : ∀ c : C, Tendsto (fun t ↦ contextCount (d.N t) c) atTop atTop from
    fun k c ↦ seqOcba_single_context hσ hgood d (hctx_all c) k
  intro c_goal; by_contra hnot_c
  let C_inf : Finset C :=
    Finset.univ.filter fun c ↦ Tendsto (fun t ↦ contextCount (d.N t) c) atTop atTop
  let C_fin : Finset C :=
    Finset.univ.filter fun c ↦ ¬ Tendsto (fun t ↦ contextCount (d.N t) c) atTop atTop
  have hmem_c : ∀ c : C, c ∈ C_inf ∨ c ∈ C_fin := fun c ↦ by
    by_cases h : Tendsto (fun t ↦ contextCount (d.N t) c) atTop atTop
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hdisj_c : ∀ {c : C}, c ∈ C_inf → c ∈ C_fin → False := fun {c} h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hC_fin_ne : C_fin.Nonempty := ⟨c_goal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_c⟩⟩
  have hctx_mono : ∀ c : C, Monotone (fun t ↦ contextCount (d.N t) c) := fun c ↦
    monotone_nat_of_le_succ fun t ↦ by
      rw [contextCount_def, contextCount_def]; exact Finset.sum_le_sum fun k _ ↦ d.N_le_succ t k c
  have hfin_ev : ∀ c ∈ C_fin, ∃ M : ℕ, ∀ᶠ t in atTop, contextCount (d.N t) c = M := fun c hc ↦ by
    by_contra hno
    exact (Finset.mem_filter.mp hc).2 (tendsto_atTop_of_mono_not_fin (hctx_mono c) hno)
  choose M_c hM_c using fun c : C_fin ↦ hfin_ev c.1 c.2
  obtain ⟨B_μ, hB_μ1, hB_μ_ev⟩ := seqOcba_BoundedMu d
  have hB_μ_pos : 0 < B_μ := zero_lt_one.trans_le hB_μ1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((Filter.eventually_all.mpr hM_c).and hB_μ_ev))
  have hconst_c : ∀ {t : ℕ}, T₁ ≤ t → ∀ c ∈ C_fin,
      contextCount (d.N t) c = contextCount (d.N T₁) c := fun {t} ht c hc ↦
    ((hT₁ t ht).2.1 ⟨c, hc⟩).trans ((hT₁ T₁ le_rfl).2.1 ⟨c, hc⟩).symm
  have hmin_in_inf : ∀ {t : ℕ}, T₁ ≤ t → (gpCOcbaMinPair (d.μ t) (d.v t)).2 ∈ C_inf :=
    fun {t} ht ↦ by
      let c_sel := (gpCOcbaMinPair (d.μ t) (d.v t)).2
      rcases hmem_c c_sel with hi | hf; · exact hi
      · exfalso
        have h1 := hconst_c (Nat.le_succ_of_le ht) c_sel hf
        have h2 := hconst_c ht c_sel hf
        have hinc : contextCount (d.N (t + 1)) c_sel = contextCount (d.N t) c_sel + 1 := by
          rw [d.hstep t, contextCount_incrementCount, gpCOcbaChoice_snd]; simp [c_sel]
        change contextCount (d.N (t + 1)) c_sel = contextCount (d.N T₁) c_sel at h1; omega
  have hC_inf_ne : C_inf.Nonempty := ⟨(gpCOcbaMinPair (d.μ T₁) (d.v T₁)).2, hmin_in_inf le_rfl⟩
  obtain ⟨c_fin, hc_fin⟩ := hC_fin_ne
  let M_cfin : ℕ := contextCount (d.N T₁) c_fin + 1
  have hM_cfin1 : 1 ≤ M_cfin := by omega
  let v_cmin : ℝ := min d.v_floor0 (d.c_v / (M_cfin : ℝ))
  have hv_cmin_pos : 0 < v_cmin := lt_min d.hv_floor0 (div_pos d.hc_v (Nat.cast_pos.mpr hM_cfin1))
  let Z_cfin : ℝ := (2 * B_μ) ^ 2 / v_cmin
  have hZ_cfin_pos : 0 < Z_cfin := div_pos (sq_pos_of_pos (by positivity)) hv_cmin_pos
  have hex_fin_zeta : ∀ {t : ℕ}, T₁ ≤ t → ∃ k_fin : K,
      k_fin ≠ predictedBest (d.μ t) c_fin ∧ gpCOcbaZeta (d.μ t) (d.v t) k_fin c_fin ≤ Z_cfin :=
    fun {t} ht ↦ by
      obtain ⟨k_fin, hk_ne⟩ := exists_ne (predictedBest (d.μ t) c_fin)
      refine ⟨k_fin, hk_ne, ?_⟩
      rw [gpCOcbaZeta_def]
      have hNk_le : d.N t k_fin c_fin ≤ M_cfin :=
        (le_contextCount (d.N t) k_fin c_fin).trans
          ((hconst_c ht c_fin hc_fin).le.trans (Nat.le_succ _))
      have hv_lo : v_cmin ≤ d.v t (predictedBest (d.μ t) c_fin) c_fin + d.v t k_fin c_fin := by
        have h1 := (d.hv_pos t (predictedBest (d.μ t) c_fin) c_fin).le
        have h2 := d.v_lower_fin hNk_le
        linarith
      have hnum_hi : (d.μ t (predictedBest (d.μ t) c_fin) c_fin - d.μ t k_fin c_fin) ^ 2 ≤
          (2 * B_μ) ^ 2 := by
        have habs : |d.μ t (predictedBest (d.μ t) c_fin) c_fin - d.μ t k_fin c_fin| ≤ 2 * B_μ :=
          (abs_sub _ _).trans (by
            linarith [(hT₁ t ht).2.2 (predictedBest (d.μ t) c_fin) c_fin,
              (hT₁ t ht).2.2 k_fin c_fin])
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact (div_le_div_of_nonneg_right hnum_hi (by linarith)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hv_cmin_pos hv_lo)
  have hev_cinf : ∀ c : C_inf, ∀ᶠ t in atTop,
      predictedBest (d.μ t) c.1 = πStar c.1 ∧
        ∀ k : K, k ≠ πStar c.1 → Z_cfin < gpCOcbaZeta (d.μ t) (d.v t) k c.1 := fun c ↦ by
    have hN_inf : ∀ k : K, Tendsto (fun t ↦ d.N t k c.1) atTop atTop :=
      seqOcba_single_context hσ hgood d (Finset.mem_filter.mp c.2).2
    have hμ_inf : ∀ k : K, Tendsto (fun t ↦ d.μ t k c.1) atTop (𝓝 (F k c.1)) :=
      fun k ↦ d.hlim_inf k c.1 (hN_inf k)
    have hCv_pos : 0 < d.C_v := d.hc_v.trans_le d.hcC
    have hk_ev : ∀ k : {k : K // k ≠ πStar c.1}, ∀ᶠ t in atTop,
        d.μ t k.1 c.1 < d.μ t (πStar c.1) c.1 ∧
          Z_cfin < (d.μ t (πStar c.1) c.1 - d.μ t k.1 c.1) ^ 2 /
            (d.v t (πStar c.1) c.1 + d.v t k.1 c.1) := fun k ↦ by
      let δ := (F (πStar c.1) c.1 - F k.1 c.1) / 3
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr (hBest c.1 k.1 k.2)) (by norm_num)
      let L_c : ℕ := Nat.ceil (2 * d.C_v * (Z_cfin + 1) / δ ^ 2) + 1
      have hL_c1 : 1 ≤ L_c := Nat.succ_le_succ (Nat.zero_le _)
      have hL_Z : Z_cfin < δ ^ 2 / (2 * d.C_v / (L_c : ℝ)) := by
        have h1 : 2 * d.C_v * (Z_cfin + 1) / δ ^ 2 < (L_c : ℝ) :=
          (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
        rw [div_div_eq_mul_div, lt_div_iff₀ (by positivity)]
        rw [div_lt_iff₀ (sq_pos_of_pos hδ_pos)] at h1; nlinarith
      filter_upwards [(hN_inf (πStar c.1)).eventually_ge_atTop L_c,
        (hN_inf k.1).eventually_ge_atTop L_c,
        Metric.tendsto_nhds.mp (hμ_inf (πStar c.1)) δ hδ_pos,
        Metric.tendsto_nhds.mp (hμ_inf k.1) δ hδ_pos] with t hN1 hN2 hμ1 hμ2
      rw [Real.dist_eq] at hμ1 hμ2
      have h1 := abs_lt.mp hμ1; have h2 := abs_lt.mp hμ2
      have hgap : δ < d.μ t (πStar c.1) c.1 - d.μ t k.1 c.1 := by dsimp [δ] at *; linarith
      have hL_pos : (0 : ℝ) < (L_c : ℝ) := Nat.cast_pos.mpr hL_c1
      have hv_ub : d.v t (πStar c.1) c.1 + d.v t k.1 c.1 ≤ 2 * d.C_v / (L_c : ℝ) := by
        have hv1 := ((d.hv_ge_one t (πStar c.1) c.1 (hL_c1.trans hN1)).2).trans
          (div_le_div_of_nonneg_left hCv_pos.le hL_pos (Nat.cast_le.mpr hN1))
        have hv2 := ((d.hv_ge_one t k.1 c.1 (hL_c1.trans hN2)).2).trans
          (div_le_div_of_nonneg_left hCv_pos.le hL_pos (Nat.cast_le.mpr hN2))
        exact (add_le_add hv1 hv2).trans_eq (by ring)
      refine ⟨by linarith, ?_⟩
      calc Z_cfin < δ ^ 2 / (2 * d.C_v / (L_c : ℝ)) := hL_Z
        _ ≤ (d.μ t (πStar c.1) c.1 - d.μ t k.1 c.1) ^ 2 / (2 * d.C_v / (L_c : ℝ)) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hgap.le 2) (by positivity)
        _ ≤ (d.μ t (πStar c.1) c.1 - d.μ t k.1 c.1) ^ 2 /
              (d.v t (πStar c.1) c.1 + d.v t k.1 c.1) :=
            div_le_div_of_nonneg_left (sq_nonneg _)
              (add_pos (d.hv_pos t _ c.1) (d.hv_pos t k.1 c.1)) hv_ub
    filter_upwards [Filter.eventually_all.mpr hk_ev] with t ht
    have hpb : predictedBest (d.μ t) c.1 = πStar c.1 :=
      predictedBest_eq_of_strict fun k hk ↦ (ht ⟨k, hk⟩).1
    refine ⟨hpb, fun k hk ↦ ?_⟩
    rw [gpCOcbaZeta_def, hpb]; exact (ht ⟨k, hk⟩).2
  obtain ⟨t, ht₁, hinf_all⟩ := ((eventually_ge_atTop T₁).and
    (Filter.eventually_all.mpr hev_cinf)).exists
  let p := gpCOcbaMinPair (d.μ t) (d.v t)
  have hp_cinf : p.2 ∈ C_inf := hmin_in_inf ht₁
  obtain ⟨hpb_p, hzeta_p⟩ := hinf_all ⟨p.2, hp_cinf⟩
  have hp1_ne : p.1 ≠ πStar p.2 := by
    rw [← hpb_p]; exact gpCOcbaMinPair_fst_ne_predictedBest (d.μ t) (d.v t)
  have hgt_z : Z_cfin < gpCOcbaZeta (d.μ t) (d.v t) p.1 p.2 := hzeta_p p.1 hp1_ne
  obtain ⟨k_fin, hk_fin_ne, hk_fin_le⟩ := hex_fin_zeta ht₁
  have hle_z := (gpCOcbaZeta_gpCOcbaMinPair_le (d.μ t) (d.v t) hk_fin_ne).trans hk_fin_le
  exact hgt_z.not_ge hle_z

private lemma eventually_predictedBest_eq_of_tendsto {K C : Type*} [Fintype K] [Nonempty K]
    [LinearOrder K] [Finite C] {F : K → C → ℝ} {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {μ : ℕ → K → C → ℝ} (hμ : ∀ k c, Tendsto (fun t ↦ μ t k c) atTop (𝓝 (F k c))) :
    ∀ᶠ t in atTop, (fun c ↦ predictedBest (μ t) c) = πStar := by
  have hc_ev : ∀ c : C, ∀ᶠ t in atTop, predictedBest (μ t) c = πStar c := fun c ↦ by
    have hk_ev : ∀ k : {k : K // k ≠ πStar c}, ∀ᶠ t in atTop, μ t k.1 c < μ t (πStar c) c :=
      fun k ↦ (hμ k.1 c).eventually_lt (hμ (πStar c) c) (hBest c k.1 k.2)
    filter_upwards [Filter.eventually_all.mpr hk_ev] with t ht
    exact predictedBest_eq_of_strict fun k hk ↦ ht ⟨k, hk⟩
  filter_upwards [Filter.eventually_all.mpr hc_ev] with t ht
  ext c; exact ht c

/-- Pathwise single-context infinite sampling for GP-C-OCBA on `gpCOcbaGoodEvent`: if context `c`
receives infinitely many samples, then every alternative `(k, c)` at context `c` receives
infinitely many samples. -/
theorem tendsto_gpCOcbaCounts_of_contextCount_of_mem_goodEvent {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} (hcov : ∀ k, (prior.cov₀ k).PosDef)
    (hσ : ∀ k c, 0 < prior.σSq k c) (N₀ : K → C → ℕ) {ω : ObsSpace K C}
    (hgood : ω ∈ gpCOcbaGoodEvent F prior.σSq) {c : C}
    (hctx : Tendsto (fun t ↦ contextCount (gpCOcbaCounts prior N₀ ω t) c) atTop atTop) :
    ∀ k : K, Tendsto (fun t ↦ gpCOcbaCounts prior N₀ ω t k c) atTop atTop :=
  seqOcba_single_context hσ hgood (gpSeqOcbaTrajectory prior hcov hσ N₀ hgood.1) hctx

/-- Almost-sure single-context infinite sampling for GP-C-OCBA: on almost every sample path where
context `c` is sampled infinitely often, every alternative at context `c` is sampled infinitely
often. -/
theorem ae_tendsto_gpCOcbaCounts_of_contextCount {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    (F : K → C → ℝ) (prior : GPPrior K C) (hcov : ∀ k, (prior.cov₀ k).PosDef)
    (hσ : ∀ k c, 0 < prior.σSq k c) (N₀ : K → C → ℕ) (c : C) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hσ,
      Tendsto (fun t ↦ contextCount (gpCOcbaCounts prior N₀ ω t) c) atTop atTop →
        ∀ k : K, Tendsto (fun t ↦ gpCOcbaCounts prior N₀ ω t k c) atTop atTop := by
  filter_upwards [ae_gpCOcbaGoodEvent F prior.σSq hσ] with ω hgood hctx
  exact tendsto_gpCOcbaCounts_of_contextCount_of_mem_goodEvent hcov hσ N₀ hgood hctx

/-- Pathwise global infinite sampling for GP-C-OCBA on `gpCOcbaGoodEvent` under
`IsConsistentGPPrior`: every alternative-context pair `(k, c)` receives infinitely many samples as
`t → ∞`. -/
theorem tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (N₀ : K → C → ℕ) {ω : ObsSpace K C}
    (hgood : ω ∈ gpCOcbaGoodEvent F prior.σSq) (k : K) (c : C) :
    Tendsto (fun t ↦ gpCOcbaCounts prior N₀ ω t k c) atTop atTop :=
  seqOcba_all_pairs hcons.noise_pos hcons.unique_best hgood
    (gpSeqOcbaTrajectory prior hcons.prior_posDef hcons.noise_pos N₀ hgood.1) k c

/-- Unconditional global infinite sampling for GP-C-OCBA: under `IsConsistentGPPrior`, almost surely
every alternative-context pair `(k, c)` is sampled infinitely often as the budget `t → ∞`. -/
theorem ae_tendsto_gpCOcbaCounts_atTop {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos,
      ∀ (k : K) (c : C), Tendsto (fun t ↦ gpCOcbaCounts prior N₀ ω t k c) atTop atTop := by
  filter_upwards [ae_gpCOcbaGoodEvent F prior.σSq hcons.noise_pos] with ω hgood k c
  exact tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent hcons N₀ hgood k c

/-- Almost surely under GP-C-OCBA, the context sample count `contextCount (gpCOcbaCounts ...) c`
diverges to `+∞` for every context `c`. -/
theorem ae_tendsto_contextCount_gpCOcbaCounts_atTop {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos,
      ∀ c : C, Tendsto (fun t ↦ contextCount (gpCOcbaCounts prior N₀ ω t) c) atTop atTop := by
  let k₀ : K := Classical.arbitrary K
  filter_upwards [ae_tendsto_gpCOcbaCounts_atTop hcons N₀] with ω hN c
  exact tendsto_atTop_mono (fun t ↦ le_contextCount _ k₀ c) (hN k₀ c)

/-- Under `IsConsistentGPPrior`, the GP posterior mean along the GP-C-OCBA trajectory converges
almost surely to the true mean `F k c` for every `(k, c)`. -/
theorem ae_tendsto_posteriorMean_gpCOcbaCounts {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos, ∀ (k : K) (c : C),
      Tendsto (fun t ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
        (gpCOcbaCounts prior N₀ ω t k) (sampleSum ω (gpCOcbaCounts prior N₀ ω t) k) c)
        atTop (𝓝 (F k c)) := by
  filter_upwards [ae_gpCOcbaGoodEvent F prior.σSq hcons.noise_pos] with ω hgood k c
  exact tendsto_posteriorMean_of_mem_sllnEvent (hcons.prior_posDef k) (hcons.noise_pos k) hgood.1
    (tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent hcons N₀ hgood k c)

/-- Pathwise strong consistency of GP-C-OCBA on `gpCOcbaGoodEvent`: for all sufficiently large
budgets `t`, the empirical plug-in decision rule `predictedBest` equals `πStar`. -/
theorem eventuallyEq_predictedBest_gpCOcba_of_mem_goodEvent {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (N₀ : K → C → ℕ) {ω : ObsSpace K C}
    (hgood : ω ∈ gpCOcbaGoodEvent F prior.σSq) :
    ∀ᶠ t in atTop,
      (fun c ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
        (gpCOcbaCounts prior N₀ ω t k) (sampleSum ω (gpCOcbaCounts prior N₀ ω t) k) c') c) =
        πStar :=
  eventually_predictedBest_eq_of_tendsto hcons.unique_best fun k c ↦
    tendsto_posteriorMean_of_mem_sllnEvent (hcons.prior_posDef k) (hcons.noise_pos k) hgood.1
      (tendsto_gpCOcbaCounts_atTop_of_mem_goodEvent hcons N₀ hgood k c)

/-- Strong consistency of GP-C-OCBA: under `IsConsistentGPPrior`, almost surely the empirical
plug-in decision rule `predictedBest` coincides with the true optimal policy `πStar` for all
sufficiently large budgets `t`. -/
theorem ae_eventuallyEq_predictedBest_gpCOcba {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F : K → C → ℝ} {prior : GPPrior K C} {πStar : C → K}
    (hcons : IsConsistentGPPrior F prior πStar) (N₀ : K → C → ℕ) :
    ∀ᵐ ω ∂obsMeasure F prior.σSq hcons.noise_pos, ∀ᶠ t in atTop,
      (fun c ↦ predictedBest (fun k c' ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k
        (gpCOcbaCounts prior N₀ ω t k) (sampleSum ω (gpCOcbaCounts prior N₀ ω t) k) c') c) =
        πStar := by
  filter_upwards [ae_gpCOcbaGoodEvent F prior.σSq hcons.noise_pos] with ω hgood
  exact eventuallyEq_predictedBest_gpCOcba_of_mem_goodEvent hcons N₀ hgood

/-- Pathwise single-context infinite sampling for the uninformative-prior GP-C-OCBA policy on
`gpCOcbaGoodEvent` from positive initial counts `N₀`. -/
theorem tendsto_uninfGpCOcbaCounts_of_contextCount_of_mem_goodEvent {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c) {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c)
    {ω : ObsSpace K C} (hgood : ω ∈ gpCOcbaGoodEvent F σSq) {c : C}
    (hctx : Tendsto (fun t ↦ contextCount (uninfGpCOcbaCounts σSq N₀ ω t) c) atTop atTop) :
    ∀ k : K, Tendsto (fun t ↦ uninfGpCOcbaCounts σSq N₀ ω t k c) atTop atTop :=
  seqOcba_single_context hσ hgood (uninfSeqOcbaTrajectory hσ hN₀ hgood.1) hctx

/-- Almost-sure single-context infinite sampling for the uninformative-prior GP-C-OCBA policy from
positive initial counts `N₀`. -/
theorem ae_tendsto_uninfGpCOcbaCounts_of_contextCount {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    (F σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c)
    (c : C) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ,
      Tendsto (fun t ↦ contextCount (uninfGpCOcbaCounts σSq N₀ ω t) c) atTop atTop →
        ∀ k : K, Tendsto (fun t ↦ uninfGpCOcbaCounts σSq N₀ ω t k c) atTop atTop := by
  filter_upwards [ae_gpCOcbaGoodEvent F σSq hσ] with ω hgood hctx
  exact tendsto_uninfGpCOcbaCounts_of_contextCount_of_mem_goodEvent hσ hN₀ hgood hctx

/-- Pathwise global infinite sampling for the uninformative-prior GP-C-OCBA policy on
`gpCOcbaGoodEvent` under `IsUniqueBest F πStar` and positive initial counts `N₀`. -/
theorem tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c) {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) {ω : ObsSpace K C}
    (hgood : ω ∈ gpCOcbaGoodEvent F σSq) (k : K) (c : C) :
    Tendsto (fun t ↦ uninfGpCOcbaCounts σSq N₀ ω t k c) atTop atTop :=
  seqOcba_all_pairs hσ hBest hgood (uninfSeqOcbaTrajectory hσ hN₀ hgood.1) k c

/-- Unconditional global infinite sampling for the uninformative-prior GP-C-OCBA policy: under
`IsUniqueBest F πStar` and positive initial counts `N₀`, almost surely every pair `(k, c)` is
sampled infinitely often as `t → ∞`. -/
theorem ae_tendsto_uninfGpCOcbaCounts_atTop {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c) {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ,
      ∀ (k : K) (c : C), Tendsto (fun t ↦ uninfGpCOcbaCounts σSq N₀ ω t k c) atTop atTop := by
  filter_upwards [ae_gpCOcbaGoodEvent F σSq hσ] with ω hgood k c
  exact tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent hσ hBest hN₀ hgood k c

/-- Under `IsUniqueBest F πStar` and positive initial counts `N₀`, the sample mean
`uninformativeMean` along the uninformative GP-C-OCBA trajectory converges almost surely to `F k c`
for every `(k, c)`. -/
theorem ae_tendsto_uninformativeMean_uninfGpCOcbaCounts {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c) {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ, ∀ (k : K) (c : C),
      Tendsto (fun t ↦ uninformativeMean (sampleSum ω (uninfGpCOcbaCounts σSq N₀ ω t) k)
        (uninfGpCOcbaCounts σSq N₀ ω t k) c) atTop (𝓝 (F k c)) := by
  filter_upwards [ae_gpCOcbaGoodEvent F σSq hσ] with ω hgood k c
  exact ((hgood.1 k c).comp
    (tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent hσ hBest hN₀ hgood k c)).congr fun t ↦ by
      simp [uninformativeMean_def, sampleSum_def]

/-- Pathwise strong consistency of the uninformative-prior GP-C-OCBA policy on `gpCOcbaGoodEvent`
from positive initial counts `N₀`. -/
theorem eventuallyEq_predictedBest_uninfGpCOcba_of_mem_goodEvent {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c) {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) {ω : ObsSpace K C}
    (hgood : ω ∈ gpCOcbaGoodEvent F σSq) :
    ∀ᶠ t in atTop,
      (fun c ↦ predictedBest (fun k c' ↦ uninformativeMean
        (sampleSum ω (uninfGpCOcbaCounts σSq N₀ ω t) k)
        (uninfGpCOcbaCounts σSq N₀ ω t k) c') c) = πStar :=
  eventually_predictedBest_eq_of_tendsto hBest fun k c ↦
    ((hgood.1 k c).comp
      (tendsto_uninfGpCOcbaCounts_atTop_of_mem_goodEvent hσ hBest hN₀ hgood k c)).congr fun t ↦ by
        simp [uninformativeMean_def, sampleSum_def]

/-- Strong consistency of the uninformative-prior GP-C-OCBA policy: under `IsUniqueBest F πStar`
and positive initial counts `N₀`, almost surely the empirical sample-mean decision rule
`predictedBest` equals `πStar` for all sufficiently large budgets `t`. -/
theorem ae_eventuallyEq_predictedBest_uninfGpCOcba {K C : Type*}
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {F σSq : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c) {πStar : C → K} (hBest : IsUniqueBest F πStar)
    {N₀ : K → C → ℕ} (hN₀ : ∀ k c, 0 < N₀ k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ, ∀ᶠ t in atTop,
      (fun c ↦ predictedBest (fun k c' ↦ uninformativeMean
        (sampleSum ω (uninfGpCOcbaCounts σSq N₀ ω t) k)
        (uninfGpCOcbaCounts σSq N₀ ω t k) c') c) = πStar := by
  filter_upwards [ae_gpCOcbaGoodEvent F σSq hσ] with ω hgood
  exact eventuallyEq_predictedBest_uninfGpCOcba_of_mem_goodEvent hσ hBest hN₀ hgood

end InfiniteSamplingEndgame

end Papers.arxiv_2201_07782
