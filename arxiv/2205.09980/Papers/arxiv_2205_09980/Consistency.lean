module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Michel Mandjes, Liron
   Ravner, "Input estimation from discrete workload observations in a L\'evy-driven storage
   system", arXiv:2205.09980, https://arxiv.org/abs/2205.09980, DOI:
   https://doi.org/10.1016/j.spl.2024.110250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09980.Defs
public import PaperLib.Probability.LevyProcess.StorageErgodic

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Consistency of the Poisson-Probed and Grid-Rounded Estimators

Formalizes Section 4 (`\ref{sec:cons}`) of Nieman, Mandjes, and Ravner:
- Exponential-horizon ergodic convergence (`ae_tendsto_cesaro_poissonWorkload`) and consistency
  (`consistent_poissonEstimator`) of the Poisson-probed estimator `\eqref{e:PPest}`.
- Discrete PASTA convergence (`ae_tendsto_cesaro_gridWorkload_of_bdd`), establishing
  `\eqref{e:ergodic}` with the rounded observations `V_i^Δ` replacing `V(iΔ)` via renewal bucket
  decomposition, Khinchin–Kolmogorov one-series SLLN, and Kronecker's lemma.
- Theorem `\ref{t:cons}` (`consistent_gridEstimator`): almost-sure pointwise consistency
  `gridEstimator v₀ J T Δ ξ α n → φ(α)` for arbitrary initial content `V(0) ≥ 0` a.s. and any
  `ξ > 0`, `Δ > 0`, `α ≥ 0`.
- A canonical non-vacuity witness on the subcritical gamma storage process `gammaProcess 1 (1 / 2)`
  with non-degenerate initial law `expMeasure 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_09980

/-! ### Deterministic Cesàro, Kronecker, and Renewal Bucket Helpers -/

section DeterministicHelpers

private theorem tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {s : ℝ}
    (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u k) atTop (𝓝 s) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hu (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.range M, |u k - s|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max (max M N₀) 1, fun N hN ↦ ?_⟩
  have hMN : M ≤ N := (le_max_left M N₀).trans ((le_max_left _ 1).trans hN)
  have hN0n : N₀ ≤ N := (le_max_right M N₀).trans ((le_max_left _ 1).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans le_rfl ((le_max_right _ 1).trans hN))
  have hdiff : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u k - s =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (u k - s) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp [hNpos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  have hsum_le : |∑ k ∈ Finset.range N, (u k - s)| ≤ B + (N : ℝ) * (ε / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ hMN]
    refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ico M N, |u k - s|
        ≤ ∑ _k ∈ Finset.Ico M N, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
          simpa [Real.dist_eq] using (hM k (Finset.mem_Ico.mp hk).1).le
      _ = ((N - M : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (ε / 2) := by
          gcongr
          exact Nat.cast_le.mpr (Nat.sub_le N M)
  have hB : (N : ℝ)⁻¹ * B < ε / 2 := by
    have hlt : 2 * B / ε < N := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN0n)
    rw [inv_mul_eq_div, div_lt_div_iff₀ hNpos zero_lt_two]
    nlinarith [(div_lt_iff₀ hε).mp hlt]
  calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, (u k - s)|
      ≤ (N : ℝ)⁻¹ * (B + (N : ℝ) * (ε / 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (N : ℝ)⁻¹ * B + ε / 2 := by field_simp [hNpos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private theorem abel_weighted_sum (x : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, x k =
      (K : ℝ) * (∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ * x j) -
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ * x j := by
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, ((j : ℝ) + 1)⁻¹ * x j
  change ∑ k ∈ Finset.range K, x k = (K : ℝ) * S K - ∑ k ∈ Finset.range K, S k
  induction K with
  | zero => simp [S]
  | succ K ih =>
    have hstep : x K = ((K : ℝ) + 1) * (S (K + 1) - S K) := by
      have hne : (K : ℝ) + 1 ≠ 0 := by positivity
      simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
      field_simp [hne]
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hstep]
    push_cast
    ring

private theorem kronecker_tendsto_zero {x : ℕ → ℝ} {s : ℝ}
    (hx : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ * x k) atTop (𝓝 s)) :
    Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, x k) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun K ↦ ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ * x k
  have hces := tendsto_cesaro_of_tendsto hx
  have hlim : Tendsto (fun K : ℕ ↦ S K - (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S k) atTop (𝓝 0) := by
    simpa only [sub_self] using hx.sub hces
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hK)
  dsimp only
  rw [abel_weighted_sum x K, mul_sub]
  change S K - (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S k =
    (K : ℝ)⁻¹ * ((K : ℝ) * S K) - (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S k
  rw [← mul_assoc, inv_mul_cancel₀ hKpos, one_mul]

private theorem measurableSet_tendsto_nhds {α : Type*} [MeasurableSpace α]
    (u : ℕ → α → ℝ) (hu : ∀ n, Measurable (u n)) (L : ℝ) :
    MeasurableSet {a : α | Tendsto (fun n ↦ u n a) atTop (𝓝 L)} := by
  have heq : {a : α | Tendsto (fun n ↦ u n a) atTop (𝓝 L)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ∈ Ici N, {a : α | |u n a - L| < ((k : ℝ) + 1)⁻¹} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_Ici, Metric.tendsto_atTop, Real.dist_eq]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa only [one_div] using hk)⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.biInter (to_countable (Ici N)) fun n _ ↦ ?_
  exact measurableSet_lt (continuous_abs.measurable.comp ((hu n).sub_const L)) measurable_const

private theorem roundedProbeIndex_eq_zero_iff {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    roundedProbeIndex Δ t = 0 ↔ t < (1 / 2 : ℝ) * Δ := by
  have hnn : 0 ≤ t / Δ + 1 / 2 := by positivity
  have hcast : (roundedProbeIndex Δ t : ℤ) = ⌊t / Δ + 1 / 2⌋ := by
    rw [roundedProbeIndex_apply, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)]
  rw [← Int.ofNat_inj, hcast, Int.floor_eq_iff]
  push_cast
  constructor <;> intro h
  · have hlt : t / Δ + 1 / 2 < 1 := by linarith [h.2]
    nlinarith [(div_lt_iff₀ hΔ).mp (by linarith : t / Δ < 1 / 2)]
  · exact ⟨hnn, by linarith [(div_lt_iff₀ hΔ).mpr (by linarith : t < (1 / 2) * Δ)]⟩

private theorem roundedProbeIndex_eq_succ_iff {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) (m : ℕ) :
    roundedProbeIndex Δ t = m + 1 ↔
      ((m : ℝ) + 1 / 2) * Δ ≤ t ∧ t < (((m + 1 : ℕ) : ℝ) + 1 / 2) * Δ := by
  have hnn : 0 ≤ t / Δ + 1 / 2 := by positivity
  have hcast : (roundedProbeIndex Δ t : ℤ) = ⌊t / Δ + 1 / 2⌋ := by
    rw [roundedProbeIndex_apply, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)]
  rw [← Int.ofNat_inj, hcast, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(le_div_iff₀ hΔ).mp (by linarith), (div_lt_iff₀ hΔ).mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [(le_div_iff₀ hΔ).mpr h1], by linarith [(div_lt_iff₀ hΔ).mpr h2]⟩

private theorem bucket_sum_decomp (w : ℕ → ℝ) (r : ℕ → ℕ) (N : ℕ → ℕ)
    (hr : Monotone r) (hN : Monotone N)
    (hr0 : ∀ i, 1 ≤ i → (r i = 0 ↔ i ≤ N 0))
    (hr_succ : ∀ i m, 1 ≤ i → (r i = m + 1 ↔ N m < i ∧ i ≤ N (m + 1)))
    {n : ℕ} (hn : 1 ≤ n) :
    let K := r n
    let B : ℕ → ℕ := fun m ↦ if m = 0 then N 0 else N m - N (m - 1)
    let rem := ((Finset.Icc 1 n).filter (fun i ↦ r i = K)).card
    (∑ i ∈ Finset.Icc 1 n, w (r i) =
      ∑ m ∈ Finset.range K, (B m : ℝ) * w m + (rem : ℝ) * w K) ∧
    (∑ m ∈ Finset.range K, B m + rem = n) ∧
    (rem ≤ B K) ∧
    (1 ≤ K → N (K - 1) < n ∧ n ≤ N K) := by
  intro K B rem
  have hmaps : ∀ i ∈ Finset.Icc 1 n, r i ∈ Finset.range (K + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hr (Finset.mem_Icc.mp hi).2))
  have hpart : ∑ i ∈ Finset.Icc 1 n, w (r i) =
      ∑ m ∈ Finset.range (K + 1), ∑ _i ∈ (Finset.Icc 1 n).filter (fun i ↦ r i = m), w m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hcard_lt (m : ℕ) (hm : m < K) :
      ((Finset.Icc 1 n).filter (fun i ↦ r i = m)).card = B m := by
    rcases m with _ | k
    · have hlt : N 0 < n := Nat.lt_of_not_ge fun hle ↦ by
        have := (hr0 n hn).mpr hle
        omega
      have hfil : (Finset.Icc 1 n).filter (fun i ↦ r i = 0) = Finset.Icc 1 (N 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨hi1, _⟩, hri⟩ ↦ ⟨hi1, (hr0 i hi1).mp hri⟩,
          fun ⟨hi1, hiN⟩ ↦ ⟨⟨hi1, hiN.trans hlt.le⟩, (hr0 i hi1).mpr hiN⟩⟩
      rw [hfil, Nat.card_Icc]; simp [B]
    · have hKp : 1 ≤ K := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm)
      have hK_lt : N (K - 1) < n := by
        have heq : r n = (K - 1) + 1 := by omega
        exact ((hr_succ n (K - 1) hn).mp heq).1
      have hNk_lt : N (k + 1) < n := (hN (by omega : k + 1 ≤ K - 1)).trans_lt hK_lt
      have hfil : (Finset.Icc 1 n).filter (fun i ↦ r i = k + 1) =
          Finset.Icc (N k + 1) (N (k + 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hi1, _⟩, hri⟩ ↦ ?_, fun ⟨hi1, hi2⟩ ↦ ?_⟩
        · obtain ⟨h1, h2⟩ := (hr_succ i k hi1).mp hri
          exact ⟨h1, h2⟩
        · have hi1' : 1 ≤ i := le_trans (Nat.succ_pos _) hi1
          have hin' : i ≤ n := hi2.trans hNk_lt.le
          exact ⟨⟨hi1', hin'⟩, (hr_succ i k hi1').mpr ⟨hi1, hi2⟩⟩
      rw [hfil, Nat.card_Icc]
      simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; omega
  have hsum_w : ∑ i ∈ Finset.Icc 1 n, w (r i) =
      ∑ m ∈ Finset.range K, (B m : ℝ) * w m + (rem : ℝ) * w K := by
    rw [hpart, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_lt m (Finset.mem_range.mp hm)]
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_one : ∑ m ∈ Finset.range K, B m + rem = n := by
    have h1 : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) =
        ∑ m ∈ Finset.range K, (B m : ℝ) * 1 + (rem : ℝ) * 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hpart1 : ∑ m ∈ Finset.range (K + 1),
          ∑ _i ∈ (Finset.Icc 1 n).filter (fun i ↦ r i = m), (1 : ℝ) =
          ∑ m ∈ Finset.range K, (B m : ℝ) * 1 + (rem : ℝ) * 1 := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hcard_lt m (Finset.mem_range.mp hm)]
        · rw [Finset.sum_const, nsmul_eq_mul]
      simpa using hpart1
    have hnat : ((∑ m ∈ Finset.range K, B m + rem : ℕ) : ℝ) = (n : ℝ) := by
      simpa [Nat.card_Icc, Finset.sum_const, nsmul_eq_mul] using h1.symm
    exact Nat.cast_injective hnat
  have hrem_le : rem ≤ B K := by
    rcases K with _ | k
    · have hfil : (Finset.Icc 1 n).filter (fun i ↦ r i = 0) ⊆ Finset.Icc 1 (N 0) := fun i hi ↦ by
        obtain ⟨hi_icc, hri⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi_icc
        exact Finset.mem_Icc.mpr ⟨hi1, (hr0 i hi1).mp hri⟩
      calc rem ≤ (Finset.Icc 1 (N 0)).card := Finset.card_le_card hfil
        _ = B 0 := by simp [B, Nat.card_Icc]
    · have hfil : (Finset.Icc 1 n).filter (fun i ↦ r i = k + 1) ⊆
          Finset.Icc (N k + 1) (N (k + 1)) := fun i hi ↦ by
        obtain ⟨hi_icc, hri⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi_icc
        obtain ⟨h1, h2⟩ := (hr_succ i k hi1).mp hri
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      calc rem ≤ (Finset.Icc (N k + 1) (N (k + 1))).card := Finset.card_le_card hfil
        _ = B (k + 1) := by
            simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.card_Icc]; omega
  refine ⟨hsum_w, hcard_one, hrem_le, fun hK ↦ ?_⟩
  have heq : r n = (K - 1) + 1 := by omega
  have hnk := (hr_succ n (K - 1) hn).mp heq
  rwa [Nat.sub_add_cancel hK] at hnk

end DeterministicHelpers

/-! ### Poisson Renewal Bucket Independence and Weighted SLLN -/

section PoissonBucketsAndSLLN

private theorem ae_exists_tendsto_sum_range_of_summable_sq_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0) (hsum : Summable (fun k ↦ ∫ ω, (X k ω) ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, X k ω) atTop (𝓝 S) := by
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ e (X k ω)
  have he_norm (r : ℝ) : ‖e r‖ = |r| := by
    have hsq : ‖e r‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, Real.norm_eq_abs, sq_abs]
    have hsq' : ‖e r‖ ^ 2 = |r| ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [norm_nonneg (e r), abs_nonneg r]
  have hindY : ProbabilityTheory.iIndepFun Y μ :=
    hind.comp (fun _ ↦ e) fun _ ↦ e.continuous.measurable
  have hLpY (k : ℕ) : MemLp (Y k) 2 μ :=
    (hLp k).mono (e.continuous.comp_aestronglyMeasurable (hLp k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by simp [Y, he_norm, Real.norm_eq_abs])
  have hmeanY (k : ℕ) : ∫ ω, Y k ω ∂μ = 0 := by
    change ∫ ω, (e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (X k ω) ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ ((hLp k).integrable one_le_two), hmean k, map_zero]
  have hsumY : Summable (fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂μ) :=
    hsum.congr fun k ↦ by simp [Y, he_norm, sq_abs]
  filter_upwards [ProbabilityTheory.ae_exists_tendsto_sum_range_of_summable_norm_sq
    hindY hLpY hmeanY hsumY] with ω ⟨S, hS⟩
  refine ⟨e.symm S, ?_⟩
  have hcont := (e.symm.continuous.tendsto S).comp hS
  refine hcont.congr fun N ↦ ?_
  dsimp only [Function.comp_def, Y]
  rw [map_sum]
  simp

private theorem iIndepFun_of_indepFun_prefix {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ → Ω → E}
    (hind : ∀ k, ProbabilityTheory.IndepFun (B k)
      (fun ω (j : Finset.range k) ↦ B j.1 ω) P) :
    ProbabilityTheory.iIndepFun B P := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  have hbound : ∀ (N : ℕ) (S : Finset ℕ) (sets : ℕ → Set E),
      (∀ i ∈ S, i < N) → (∀ i ∈ S, MeasurableSet (sets i)) →
      P (⋂ i ∈ S, B i ⁻¹' sets i) = ∏ i ∈ S, P (B i ⁻¹' sets i) := by
    intro N
    induction N with
    | zero =>
      intro S sets hS _
      have hSem : S = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero i (hS i hi)
      subst hSem
      simp
    | succ N ih =>
      intro S sets hS hm
      by_cases hNS : N ∈ S
      · let S' := S.erase N
        have hS' : ∀ i ∈ S', i < N := fun i hi ↦ by
          have hii := Finset.mem_of_mem_erase hi
          have hne := Finset.ne_of_mem_erase hi
          have hlt := hS i hii
          omega
        have hm' : ∀ i ∈ S', MeasurableSet (sets i) :=
          fun i hi ↦ hm i (Finset.mem_of_mem_erase hi)
        let pref : Ω → (Finset.range N → E) := fun ω j ↦ B j.1 ω
        let idx : Finset (Finset.range N) := (Finset.range N).attach.filter (fun j ↦ j.1 ∈ S')
        let A : Set (Finset.range N → E) :=
          ⋂ j ∈ idx, (fun x : Finset.range N → E ↦ x j) ⁻¹' sets j.1
        have hA_m : MeasurableSet A :=
          MeasurableSet.biInter idx.finite_toSet.countable fun j hj ↦ by
            have hjS : j.1 ∈ S' := (Finset.mem_filter.mp hj).2
            exact (measurable_pi_apply j) (hm' j.1 hjS)
        have hpre : pref ⁻¹' A = ⋂ i ∈ S', B i ⁻¹' sets i := by
          ext ω
          simp only [mem_preimage, A, mem_iInter, idx, Finset.mem_filter, Finset.mem_attach,
            true_and, pref]
          exact ⟨fun h i hi ↦ h ⟨i, Finset.mem_range.mpr (hS' i hi)⟩ hi,
            fun h j hj ↦ h j.1 hj⟩
        have hSplit : (⋂ i ∈ S, B i ⁻¹' sets i) =
            B N ⁻¹' sets N ∩ (⋂ i ∈ S', B i ⁻¹' sets i) := by
          rw [← Finset.insert_erase hNS, Finset.set_biInter_insert]
        rw [hSplit, ← hpre, (hind N).measure_inter_preimage_eq_mul _ _ (hm N hNS) hA_m, hpre,
          ih S' sets hS' hm', ← Finset.prod_erase_mul S (fun i ↦ P (B i ⁻¹' sets i)) hNS,
          mul_comm]
      · exact ih S sets (fun i hi ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hS i hi))
          (fun heq ↦ hNS (heq ▸ hi))) hm
  intro S sets hm
  exact hbound (S.sup id + 1) S sets (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hm

private noncomputable def gridMidNN (Δ : ℝ) (hΔ : 0 < Δ) (m : ℕ) : ℝ≥0 :=
  ⟨((m : ℝ) + 1 / 2) * Δ, by positivity⟩

private theorem gridMidNN_add {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) :
    gridMidNN Δ hΔ m + ⟨Δ, hΔ.le⟩ = gridMidNN Δ hΔ (m + 1) := by
  apply NNReal.eq
  change (gridMidNN Δ hΔ m : ℝ) + Δ = (gridMidNN Δ hΔ (m + 1) : ℝ)
  rw [show (gridMidNN Δ hΔ m : ℝ) = ((m : ℝ) + 1 / 2) * Δ from rfl,
    show (gridMidNN Δ hΔ (m + 1) : ℝ) = (((m + 1 : ℕ) : ℝ) + 1 / 2) * Δ from rfl]
  push_cast; ring

private theorem gridMidNN_mono {Δ : ℝ} (hΔ : 0 < Δ) : Monotone (gridMidNN Δ hΔ) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp (by dsimp [gridMidNN]; gcongr)

private theorem hasLaw_toNNReal_expMeasure {ΩT : Type*} [MeasurableSpace ΩT] {P_T : Measure ΩT}
    {T : ℕ → ΩT → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T) (j : ℕ) :
    ProbabilityTheory.HasLaw (fun ωT ↦ ((Real.toNNReal (T j ωT) : ℝ≥0) : ℝ))
      (ProbabilityTheory.expMeasure ((⟨ξ, hξ.le⟩ : ℝ≥0) : ℝ)) P_T :=
  (hT j).congr (by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hT j)] with ωT hpos
    exact Real.coe_toNNReal (T j ωT) hpos.le)

private theorem bucket_iIndepFun_and_hasLaw {ΩT : Type*} [MeasurableSpace ΩT]
    {P_T : Measure ΩT} [IsProbabilityMeasure P_T] {T_nn : ℕ → ΩT → ℝ≥0}
    (hT_nn_m : ∀ j, Measurable (T_nn j)) (hind_nn : ProbabilityTheory.iIndepFun T_nn P_T)
    {ξ Δ : ℝ} (hξ : 0 < ξ) (hΔ : 0 < Δ)
    (hT_nn : ∀ j, ProbabilityTheory.HasLaw (fun ωT ↦ (T_nn j ωT : ℝ))
      (ProbabilityTheory.expMeasure ((⟨ξ, hξ.le⟩ : ℝ≥0) : ℝ)) P_T) :
    let B : ℕ → ΩT → ℕ := fun k ωT ↦
      renewalCountNat T_nn (gridMidNN Δ hΔ (k + 1)) ωT -
        renewalCountNat T_nn (gridMidNN Δ hΔ k) ωT
    (∀ k, Measurable (B k)) ∧
    ProbabilityTheory.iIndepFun B P_T ∧
    (∀ k, ProbabilityTheory.HasLaw (B k)
      (ProbabilityTheory.poissonMeasure ⟨ξ * Δ, by positivity⟩) P_T) := by
  intro B
  let ξ_nn : ℝ≥0 := ⟨ξ, hξ.le⟩
  have hB_m : ∀ k, Measurable (B k) := fun k ↦
    (measurable_renewalCountNat hT_nn_m _).sub (measurable_renewalCountNat hT_nn_m _)
  have hB_ind : ProbabilityTheory.iIndepFun B P_T := by
    refine iIndepFun_of_indepFun_prefix fun k ↦ ?_
    have hind_fh := indepFun_renewalCountNat_future_history_of_expMeasure
      (r := ξ_nn) hT_nn_m hind_nn hT_nn (gridMidNN Δ hΔ k)
    let φ : (ℝ≥0 → ℕ) → ℕ := fun f ↦ f ⟨Δ, hΔ.le⟩
    let ψ : (Set.Iic (gridMidNN Δ hΔ k) → ℕ) → (Finset.range k → ℕ) := fun g j ↦
      g ⟨gridMidNN Δ hΔ (j.1 + 1), gridMidNN_mono hΔ (Finset.mem_range.mp j.2)⟩ -
      g ⟨gridMidNN Δ hΔ j.1, gridMidNN_mono hΔ (Nat.le_of_lt (Finset.mem_range.mp j.2))⟩
    have hφ_m : Measurable φ := measurable_pi_apply (⟨Δ, hΔ.le⟩ : ℝ≥0)
    have hψ_m : Measurable ψ := measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hcomp := hind_fh.comp hφ_m hψ_m
    refine hcomp.congr (.of_forall fun ωT ↦ ?_) (.of_forall fun ωT ↦ ?_)
    · simp only [Function.comp_apply, φ, B, gridMidNN_add hΔ k]
    · ext j; simp [ψ, B]
  have hB_law : ∀ k, ProbabilityTheory.HasLaw (B k)
      (ProbabilityTheory.poissonMeasure ⟨ξ * Δ, by positivity⟩) P_T := fun k ↦ by
    have hsub := hasLaw_renewalCountNat_sub_poissonMeasure (r := ξ_nn)
      hT_nn_m hind_nn hT_nn (gridMidNN Δ hΔ k) ⟨Δ, hΔ.le⟩
    have hr_eq : ξ_nn * ⟨Δ, hΔ.le⟩ = ⟨ξ * Δ, by positivity⟩ := rfl
    rw [gridMidNN_add hΔ k, hr_eq] at hsub
    exact hsub
  exact ⟨hB_m, hB_ind, hB_law⟩

private theorem ae_avoid_gridMid {ΩT : Type*} [MeasurableSpace ΩT] {P_T : Measure ΩT}
    {T : ℕ → ΩT → ℝ}
    (hind : ProbabilityTheory.iIndepFun T P_T) {ξ Δ : ℝ}
    (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hΔ : 0 < Δ) :
    ∀ᵐ ωT ∂P_T, ∀ i ≥ 1, ∀ m : ℕ, probeTime T i ωT ≠ (gridMidNN Δ hΔ m : ℝ) := by
  let ξ_nn : ℝ≥0 := ⟨ξ, hξ.le⟩
  let T_nn : ℕ → ΩT → ℝ≥0 := fun j ωT ↦ Real.toNNReal (T j ωT)
  have hind_nn : ProbabilityTheory.iIndepFun T_nn P_T :=
    hind.comp (fun _ ↦ Real.toNNReal) fun _ ↦ measurable_real_toNNReal
  have hT_nn : ∀ j, ProbabilityTheory.HasLaw (fun ωT ↦ (T_nn j ωT : ℝ))
      (ProbabilityTheory.expMeasure (ξ_nn : ℝ)) P_T := hasLaw_toNNReal_expMeasure hξ hT
  have hpos_ae : ∀ᵐ ωT ∂P_T, ∀ j : ℕ, 0 ≤ T j ωT :=
    ae_all_iff.mpr fun j ↦ (ae_pos_of_hasLaw_expMeasure (hT j)).mono fun _ h ↦ h.le
  have hSingle : ∀ i ≥ 1, ∀ m : ℕ,
      ∀ᵐ ωT ∂P_T, (arrival T_nn i ωT : ℝ) ≠ (gridMidNN Δ hΔ m : ℝ) := fun i hi m ↦ by
    have hlaw := hasLaw_arrival_gammaMeasure (r := ξ_nn) hind_nn hT_nn
      (Nat.one_le_iff_ne_zero.mp hi)
    have hzero : P_T ((fun ωT ↦ (arrival T_nn i ωT : ℝ)) ⁻¹' {(gridMidNN Δ hΔ m : ℝ)}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
        hlaw.map_eq]
      exact measure_singleton _
    exact ae_iff.mpr (by simpa [Set.preimage] using hzero)
  have hAll : ∀ᵐ ωT ∂P_T, ∀ i : ℕ, 1 ≤ i → ∀ m : ℕ,
      (arrival T_nn i ωT : ℝ) ≠ (gridMidNN Δ hΔ m : ℝ) := by
    rw [ae_all_iff]; intro i
    by_cases hi : 1 ≤ i
    · filter_upwards [ae_all_iff.mpr fun m ↦ hSingle i hi m] with ωT hm _ m using hm m
    · exact ae_of_all _ fun _ h _ ↦ absurd h hi
  filter_upwards [hpos_ae, hAll] with ωT hTnn ha i hi m
  have hpeq : probeTime T i ωT = (arrival T_nn i ωT : ℝ) := by
    rw [probeTime_apply, arrival_def, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [T_nn, max_eq_left (hTnn j), Real.coe_toNNReal _ (hTnn j)]
  rw [hpeq]
  exact ha i hi m

private theorem ae_pasta_deterministic_seq {ΩT : Type*} [MeasurableSpace ΩT]
    {P_T : Measure ΩT} [IsProbabilityMeasure P_T] {T : ℕ → ΩT → ℝ}
    (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j)) {ξ Δ : ℝ}
    (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hΔ : 0 < Δ) {w : ℕ → ℝ} {M L : ℝ} (hw_bd : ∀ m, |w m| ≤ M)
    (hw_ces : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ m ∈ Finset.range K, w m) atTop (𝓝 L)) :
    ∀ᵐ ωT ∂P_T, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
        w (roundedProbeIndex Δ (probeTime T i ωT))) atTop (𝓝 L) := by
  let ξ_nn : ℝ≥0 := ⟨ξ, hξ.le⟩
  let T_nn : ℕ → ΩT → ℝ≥0 := fun j ωT ↦ Real.toNNReal (T j ωT)
  let B : ℕ → ΩT → ℕ := fun k ωT ↦
    renewalCountNat T_nn (gridMidNN Δ hΔ (k + 1)) ωT -
      renewalCountNat T_nn (gridMidNN Δ hΔ k) ωT
  have hT_nn_m : ∀ j, Measurable (T_nn j) := fun j ↦ (hT_m j).real_toNNReal
  have hind_nn : ProbabilityTheory.iIndepFun T_nn P_T :=
    hind.comp (fun _ ↦ Real.toNNReal) fun _ ↦ measurable_real_toNNReal
  have hT_nn : ∀ j, ProbabilityTheory.HasLaw (fun ωT ↦ (T_nn j ωT : ℝ))
      (ProbabilityTheory.expMeasure (ξ_nn : ℝ)) P_T := hasLaw_toNNReal_expMeasure hξ hT
  obtain ⟨hB_m, hB_ind, hB_law⟩ := bucket_iIndepFun_and_hasLaw hT_nn_m hind_nn hξ hΔ hT_nn
  let r0 : ℝ≥0 := ⟨ξ * Δ, by positivity⟩
  let a : ℕ → ℝ := fun k ↦ w (k + 1) - L
  let X : ℕ → ΩT → ℝ := fun k ωT ↦ ((k : ℝ) + 1)⁻¹ * a k * ((B k ωT : ℝ) - ξ * Δ)
  have hX_ind : ProbabilityTheory.iIndepFun X P_T :=
    hB_ind.comp (fun k (b : ℕ) ↦ ((k : ℝ) + 1)⁻¹ * a k * ((b : ℝ) - ξ * Δ))
      fun _ ↦ measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).sub_const _)
  have hB_lp (k : ℕ) : MemLp (fun ωT ↦ (B k ωT : ℝ)) 2 P_T := by
    have hB_asm : AEStronglyMeasurable (fun ωT ↦ (B k ωT : ℝ)) P_T :=
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hB_m k)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hB_asm]
    have hi : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure r0) := by
      simpa using integrable_natCast_rpow_poissonMeasure r0 (p := 2) zero_le_two
    have hmap : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (P_T.map (B k)) := by
      rw [(hB_law k).map_eq]; exact hi
    have hcomp := (integrable_map_measure
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).pow_const 2).aestronglyMeasurable
      (hB_m k).aemeasurable).mp hmap
    simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using hcomp
  have hX_lp (k : ℕ) : MemLp (X k) 2 P_T :=
    ((hB_lp k).sub (memLp_const (ξ * Δ))).const_mul (((k : ℝ) + 1)⁻¹ * a k)
  have hB_mean (k : ℕ) : ∫ ωT, (B k ωT : ℝ) ∂P_T = ξ * Δ := by
    rw [← integral_map (hB_m k).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      (hB_law k).map_eq, integral_natCast_poissonMeasure r0]
    rfl
  have hX_mean (k : ℕ) : ∫ ωT, X k ωT ∂P_T = 0 := by
    change ∫ ωT, ((k : ℝ) + 1)⁻¹ * a k * ((B k ωT : ℝ) - ξ * Δ) ∂P_T = 0
    rw [integral_const_mul, integral_sub ((hB_lp k).integrable one_le_two) (integrable_const _),
      hB_mean k, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hB_var (k : ℕ) : ∫ ωT, ((B k ωT : ℝ) - ξ * Δ) ^ 2 ∂P_T = ξ * Δ := by
    have hm_sub : AEStronglyMeasurable (fun n : ℕ ↦ ((n : ℝ) - (r0 : ℝ)) ^ 2)
        (ProbabilityTheory.poissonMeasure r0) :=
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).sub_const _).pow_const 2
        |>.aestronglyMeasurable
    have heq : ∫ ωT, ((B k ωT : ℝ) - ξ * Δ) ^ 2 ∂P_T =
        ∫ n : ℕ, ((n : ℝ) - (r0 : ℝ)) ^ 2 ∂ProbabilityTheory.poissonMeasure r0 := by
      rw [← (hB_law k).map_eq]
      exact (integral_map (hB_m k).aemeasurable ((hB_law k).map_eq.symm ▸ hm_sub)).symm
    rw [heq]
    have hexp : ∀ n : ℕ, ((n : ℝ) - (r0 : ℝ)) ^ 2 =
        (n : ℝ) ^ 2 - 2 * (r0 : ℝ) * (n : ℝ) + (r0 : ℝ) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp]
    have hi1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (ProbabilityTheory.poissonMeasure r0) := by
      simpa using integrable_natCast_rpow_poissonMeasure r0 (p := 1) zero_le_one
    have hi2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure r0) := by
      simpa using integrable_natCast_rpow_poissonMeasure r0 (p := 2) zero_le_two
    have hint_sub : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2 - 2 * (r0 : ℝ) * (n : ℝ))
        (ProbabilityTheory.poissonMeasure r0) := hi2.sub (hi1.const_mul (2 * (r0 : ℝ)))
    rw [integral_add hint_sub (integrable_const _),
      integral_sub hi2 (hi1.const_mul (2 * (r0 : ℝ))), integral_const_mul,
      integral_natCast_poissonMeasure r0, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsq : ∫ n : ℕ, (n : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure r0 =
        (r0 : ℝ) ^ 2 + (r0 : ℝ) := by
      have hmap := integral_sq_map_cast_poissonMeasure r0
      have hmap2 : ∫ x, x ^ 2 ∂(ProbabilityTheory.poissonMeasure r0).map (Nat.cast : ℕ → ℝ) =
          ∫ n : ℕ, (n : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure r0 :=
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable
      simpa [hmap2] using hmap
    have hr0 : (r0 : ℝ) = ξ * Δ := rfl
    rw [hsq, hr0]; ring
  have hX_sum : Summable (fun k ↦ ∫ ωT, (X k ωT) ^ 2 ∂P_T) := by
    have ha_bd (k : ℕ) : |a k| ≤ M + |L| := (abs_sub _ _).trans (add_le_add (hw_bd _) le_rfl)
    have hinv : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) := by
      convert (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective using 1
      ext k; simp [Nat.cast_succ, inv_pow]
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hinv.mul_right ((M + |L|) ^ 2 * (ξ * Δ)))
    have hsq : ∫ ωT, (X k ωT) ^ 2 ∂P_T =
        ((k : ℝ) + 1)⁻¹ ^ 2 * (a k) ^ 2 * (ξ * Δ) := by
      simp_rw [X, mul_pow]
      rw [integral_const_mul, hB_var k]
    rw [hsq]
    calc ((k : ℝ) + 1)⁻¹ ^ 2 * (a k) ^ 2 * (ξ * Δ)
        ≤ ((k : ℝ) + 1)⁻¹ ^ 2 * (M + |L|) ^ 2 * (ξ * Δ) := by
          have ha2 : (a k) ^ 2 ≤ (M + |L|) ^ 2 := by
            rw [← sq_abs (a k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd k) 2
          gcongr
      _ = ((k : ℝ) + 1)⁻¹ ^ 2 * ((M + |L|) ^ 2 * (ξ * Δ)) := by ring
  have hk_ae := ae_exists_tendsto_sum_range_of_summable_sq_real hX_ind hX_lp hX_mean hX_sum
  have hT_pos : ∀ᵐ ωT ∂P_T, ∀ j : ℕ, 0 < T j ωT :=
    ae_all_iff.mpr fun j ↦ ae_pos_of_hasLaw_expMeasure (hT j)
  have hS_top := ae_tendsto_arrival_atTop_of_expMeasure (r := ξ_nn) hind_nn hT_nn
  have hN_div := ae_tendsto_renewalCountNat_div_of_expMeasure (r := ξ_nn)
    (fun _ _ hij ↦ hind_nn.indepFun hij) hT_nn
  have hAvoid := ae_avoid_gridMid hind hT hξ hΔ
  filter_upwards [hk_ae, hT_pos, hS_top, hN_div, hAvoid] with ωT ⟨S, hS⟩ hpos htop hdiv hav
  have hKron : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      a k * ((B k ωT : ℝ) - ξ * Δ)) atTop (𝓝 0) :=
    kronecker_tendsto_zero (by simpa only [X, mul_assoc] using hS)
  let N : ℕ → ℕ := fun m ↦ renewalCountNat T_nn (gridMidNN Δ hΔ m) ωT
  let r : ℕ → ℕ := fun i ↦ roundedProbeIndex Δ (probeTime T i ωT)
  have hN_mono : Monotone N := fun _ _ hm ↦
    monotone_renewalCountNat (T := T_nn) ωT (gridMidNN_mono hΔ hm)
  have hr_mono : Monotone r := fun _ _ hi ↦
    monotone_roundedProbeIndex hΔ.le (monotone_probeTime T ωT hi)
  have hprobe_eq (i : ℕ) : probeTime T i ωT = (arrival T_nn i ωT : ℝ) := by
    rw [probeTime_apply, arrival_def, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [T_nn, max_eq_left (hpos j).le, Real.coe_toNNReal _ (hpos j).le]
  have hr0 (i : ℕ) (hi : 1 ≤ i) : r i = 0 ↔ i ≤ N 0 := by
    dsimp only [N]
    rw [show r i = roundedProbeIndex Δ (probeTime T i ωT) from rfl,
      roundedProbeIndex_eq_zero_iff hΔ (probeTime_nonneg T i ωT), le_renewalCountNat_iff htop]
    have hne := hav i hi 0
    have hgm0 : (gridMidNN Δ hΔ 0 : ℝ) = (1 / 2 : ℝ) * Δ := by
      rw [show (gridMidNN Δ hΔ 0 : ℝ) = ((0 : ℕ) + 1 / 2) * Δ from rfl]; norm_num
    constructor <;> intro h
    · exact NNReal.coe_le_coe.mp (by rw [← hprobe_eq i, hgm0]; exact h.le)
    · have hle : probeTime T i ωT ≤ (1 / 2 : ℝ) * Δ := by
        rw [hprobe_eq i, ← hgm0]; exact NNReal.coe_le_coe.mpr h
      exact lt_of_le_of_ne hle (hgm0 ▸ hne)
  have hr_succ (i m : ℕ) (hi : 1 ≤ i) : r i = m + 1 ↔ N m < i ∧ i ≤ N (m + 1) := by
    dsimp only [N]
    rw [show r i = roundedProbeIndex Δ (probeTime T i ωT) from rfl,
      roundedProbeIndex_eq_succ_iff hΔ (probeTime_nonneg T i ωT) m,
      ← not_le (a := i) (b := renewalCountNat T_nn (gridMidNN Δ hΔ m) ωT),
      le_renewalCountNat_iff htop, le_renewalCountNat_iff htop]
    have hne1 := hav i hi m
    have hne2 := hav i hi (m + 1)
    have h1 : (gridMidNN Δ hΔ m : ℝ) ≤ probeTime T i ωT ↔ ¬ arrival T_nn i ωT ≤ gridMidNN Δ hΔ m :=
      ⟨fun h hle ↦ hne1 (le_antisymm (by simpa [hprobe_eq i] using NNReal.coe_le_coe.mpr hle) h),
       fun hlt ↦ (lt_of_not_ge (fun hle ↦ hlt
         (NNReal.coe_le_coe.mp (by simpa [hprobe_eq i] using hle)))).le⟩
    have h2 : probeTime T i ωT < (gridMidNN Δ hΔ (m + 1) : ℝ) ↔
        arrival T_nn i ωT ≤ gridMidNN Δ hΔ (m + 1) :=
      ⟨fun h ↦ NNReal.coe_le_coe.mp (by simpa [hprobe_eq i] using h.le),
       fun hle ↦ lt_of_le_of_ne (by simpa [hprobe_eq i] using NNReal.coe_le_coe.mpr hle) hne2⟩
    exact and_congr h1 h2
  have hmid_top : Tendsto (gridMidNN Δ hΔ) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b : ℝ) / Δ)
      refine eventually_atTop.mpr ⟨M₀, fun m hm ↦ NNReal.coe_le_coe.mp ?_⟩
      have h1 : (b : ℝ) < (M₀ : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hM₀
      have h2 : (M₀ : ℝ) * Δ ≤ ((m : ℝ) + 1 / 2) * Δ :=
        mul_le_mul_of_nonneg_right (by linarith [show (M₀ : ℝ) ≤ m from Nat.cast_le.mpr hm])
          hΔ.le
      exact (h1.trans_le h2).le
  have hN_div_m : Tendsto (fun m : ℕ ↦ (N m : ℝ) / (m : ℝ)) atTop (𝓝 (ξ * Δ)) := by
    have h1 := hdiv.comp hmid_top
    have hhalf : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (2 * (m : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).inv_tendsto_atTop)
    have h2 : Tendsto (fun m : ℕ ↦
        ((N m : ℝ) / (gridMidNN Δ hΔ m : ℝ)) * (Δ * (1 + (2 * (m : ℝ))⁻¹))) atTop (𝓝 (ξ * Δ)) := by
      have hmul := h1.mul ((tendsto_const_nhds (x := Δ)).mul hhalf)
      have heq1 : (ξ_nn : ℝ) * (Δ * 1) = ξ * Δ := by change ξ * (Δ * 1) = ξ * Δ; ring
      rw [heq1] at hmul
      exact hmul.congr fun _ ↦ rfl
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
    have hgm : (gridMidNN Δ hΔ m : ℝ) = ((m : ℝ) + 1 / 2) * Δ := rfl
    rw [hgm]
    field_simp [hm0, hΔ.ne']
  have hN_prev_div_m : Tendsto (fun m : ℕ ↦ (N (m - 1) : ℝ) / (m : ℝ)) atTop (𝓝 (ξ * Δ)) := by
    have hsub1 : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_rfl) (tendsto_sub_atTop_nat 1)
    have hratio : Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
      dsimp only
      rw [Nat.cast_sub hm, Nat.cast_one]
      field_simp [hm0]
    have hmul := (hN_div_m.comp hsub1).mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩)
    have hm1 : (m - 1 : ℕ) ≠ 0 := by omega
    have hm1' : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm1
    dsimp [Function.comp_def]
    field_simp [hm1']
  have hr_top : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun K₀ ↦ ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htop (gridMidNN Δ hΔ K₀))
    refine eventually_atTop.mpr ⟨max n₀ 1, fun n hn ↦ ?_⟩
    have hn0' : n₀ ≤ n := (le_max_left n₀ 1).trans hn
    have hle : ((K₀ : ℝ) + 1 / 2) * Δ ≤ probeTime T n ωT := by
      rw [hprobe_eq n]; exact NNReal.coe_le_coe.mpr (hn₀ n hn0')
    have hlt : (K₀ : ℝ) ≤ probeTime T n ωT / Δ + 1 / 2 := by
      have := (le_div_iff₀ hΔ).mpr hle
      linarith
    have hfl : (K₀ : ℤ) ≤ ⌊probeTime T n ωT / Δ + 1 / 2⌋ := Int.le_floor.mpr (by simpa using hlt)
    change K₀ ≤ roundedProbeIndex Δ (probeTime T n ωT)
    rw [roundedProbeIndex_apply]
    omega
  have hn_div_K : Tendsto (fun n : ℕ ↦ (n : ℝ) / (r n : ℝ)) atTop (𝓝 (ξ * Δ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hN_prev_div_m.comp hr_top)
      (hN_div_m.comp hr_top) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hr_top.eventually_ge_atTop 1] with n hn hrn
      have hdecomp := bucket_sum_decomp w r N hr_mono hN_mono hr0 hr_succ hn
      have hlt := (hdecomp.2.2.2 hrn).1
      dsimp only [Function.comp_def]
      gcongr
    · filter_upwards [eventually_ge_atTop 1, hr_top.eventually_ge_atTop 1] with n hn hrn
      have hdecomp := bucket_sum_decomp w r N hr_mono hN_mono hr0 hr_succ hn
      have hle := (hdecomp.2.2.2 hrn).2
      dsimp only [Function.comp_def]
      gcongr
  have hK_div_n : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (𝓝 ((ξ * Δ)⁻¹)) := by
    have hinv := hn_div_K.inv₀ (mul_pos hξ hΔ).ne'
    refine hinv.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    rw [inv_div]
  have hK1_div_n : Tendsto (fun n : ℕ ↦ ((r n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((ξ * Δ)⁻¹)) := by
    have hsub : Tendsto (fun n : ℕ ↦ ((r n - 1 : ℕ) : ℝ) / (r n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (r n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_natCast_atTop_atTop.comp hr_top).inv_tendsto_atTop)
      refine h1.congr' ((hr_top.eventually_ge_atTop 1).mono fun n hrn ↦ ?_)
      have hr0' : (r n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hrn)
      dsimp only
      rw [Nat.cast_sub hrn, Nat.cast_one]
      field_simp [hr0']
    simpa only [one_mul] using (hsub.mul hK_div_n).congr'
      ((hr_top.eventually_ge_atTop 1).mono fun n hrn ↦ by
        have hr0' : (r n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hrn)
        field_simp [hr0'])
  let B_tot : ℕ → ℕ := fun m ↦ if m = 0 then N 0 else N m - N (m - 1)
  have hBK_div_n : Tendsto (fun n : ℕ ↦ (B_tot (r n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hdiff := ((hN_div_m.comp hr_top).sub (hN_prev_div_m.comp hr_top)).mul hK_div_n
    rw [sub_self, zero_mul] at hdiff
    refine hdiff.congr' (Filter.Eventually.and (eventually_ge_atTop 1)
      (hr_top.eventually_ge_atTop 1) |>.mono fun n ⟨_, hrn⟩ ↦ ?_)
    have hr0' : (r n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hrn)
    have hN_le : N (r n - 1) ≤ N (r n) := hN_mono (Nat.sub_le (r n) 1)
    dsimp only [Function.comp_def, B_tot]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hrn)),
      Nat.cast_sub hN_le]
    field_simp [hr0']
  have hTerm1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((B_tot 0 : ℝ) - ξ * Δ) * (w 0 - L))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        ((B_tot 0 : ℝ) - ξ * Δ)).mul_const (w 0 - L))
  have hTerm2 : Tendsto (fun n : ℕ ↦ (((r n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (((r n - 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (r n - 1), a k * ((B k ωT : ℝ) - ξ * Δ)))
      atTop (𝓝 0) := by
    have hsub1 : Tendsto (fun n : ℕ ↦ r n - 1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_rfl) (tendsto_sub_atTop_nat 1 |>.comp hr_top)
    simpa only [Function.comp_def, mul_zero] using hK1_div_n.mul (hKron.comp hsub1)
  have hTerm3 : Tendsto (fun n : ℕ ↦ (ξ * Δ) * ((r n : ℝ) / (n : ℝ)) *
      ((r n : ℝ)⁻¹ * ∑ m ∈ Finset.range (r n), w m - L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero] using
      ((tendsto_const_nhds (x := ξ * Δ)).mul hK_div_n).mul
        ((hw_ces.comp hr_top).sub_const L)
  have hTerm4 : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) / (n : ℝ) * (w (r n) - L))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hBK_div_n.mul_const (M + |L|))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hdecomp := bucket_sum_decomp w r N hr_mono hN_mono hr0 hr_succ hn
    have hrem : (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) ≤ B_tot (r n) :=
      Nat.cast_le.mpr hdecomp.2.2.1
    have hwa : |w (r n) - L| ≤ M + |L| := (abs_sub _ _).trans (add_le_add (hw_bd _) le_rfl)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (div_le_div_of_nonneg_right hrem (Nat.cast_nonneg _)) hwa (abs_nonneg _)
      (by positivity)
  have hTot : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, w (r i) - L)
      atTop (𝓝 0) := by
    have hall := ((hTerm1.add hTerm2).add hTerm3).add hTerm4
    rw [add_zero, add_zero, add_zero] at hall
    refine hall.congr' (Filter.Eventually.and (eventually_ge_atTop 1)
      (hr_top.eventually_ge_atTop 1) |>.mono fun n ⟨hn, hrn⟩ ↦ ?_)
    have hdecomp := bucket_sum_decomp w r N hr_mono hN_mono hr0 hr_succ hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hK_ne : (r n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hrn)
    have hKm1_ne : ((r n - 1 : ℕ) : ℝ) ≠ 0 ∨ r n - 1 = 0 := by
      rcases Nat.eq_zero_or_pos (r n - 1) with h0 | hpos
      · exact Or.inr h0
      · exact Or.inl (Nat.cast_ne_zero.mpr hpos.ne')
    have hsplit_sum : ∑ m ∈ Finset.range (r n), (B_tot m : ℝ) * (w m - L) =
        (B_tot 0 : ℝ) * (w 0 - L) +
          ∑ k ∈ Finset.range (r n - 1), (B k ωT : ℝ) * a k := by
      have hrew : r n = (r n - 1) + 1 := (Nat.sub_add_cancel hrn).symm
      conv_lhs => rw [hrew, Finset.sum_range_succ']
      rw [add_comm]
      rfl
    have hsplit_a : ∑ k ∈ Finset.range (r n - 1), a k =
        ∑ m ∈ Finset.range (r n), (w m - L) - (w 0 - L) := by
      have hrew : r n = (r n - 1) + 1 := (Nat.sub_add_cancel hrn).symm
      conv_rhs => rw [hrew, Finset.sum_range_succ']
      simp only [a]; ring
    have hsum_L : ∑ m ∈ Finset.range (r n), (B_tot m : ℝ) * L +
        (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) * L = (n : ℝ) * L := by
      have hcast : ∑ m ∈ Finset.range (r n), (B_tot m : ℝ) +
          (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hdecomp.2.1
      rw [← Finset.sum_mul, ← add_mul, hcast]
    have hmain : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, w (r i) - L =
        (n : ℝ)⁻¹ * (∑ m ∈ Finset.range (r n), (B_tot m : ℝ) * (w m - L) +
          (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) * (w (r n) - L)) := by
      rw [hdecomp.1]
      have hsub : ∑ m ∈ Finset.range (r n), (B_tot m : ℝ) * w m +
          (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) * w (r n) - (n : ℝ) * L =
          ∑ m ∈ Finset.range (r n), (B_tot m : ℝ) * (w m - L) +
          (((Finset.Icc 1 n).filter (fun i ↦ r i = r n)).card : ℝ) * (w (r n) - L) := by
        rw [← hsum_L]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [← hsub, mul_sub]
      congr 1
      field_simp [hn_ne]
    dsimp only
    rw [hmain, hsplit_sum]
    have hsum_mid : ∑ k ∈ Finset.range (r n - 1), (B k ωT : ℝ) * a k =
        ∑ k ∈ Finset.range (r n - 1), a k * ((B k ωT : ℝ) - ξ * Δ) +
        (ξ * Δ) * (∑ m ∈ Finset.range (r n), w m - (r n : ℝ) * L - (w 0 - L)) := by
      have h1 : ∀ k, (B k ωT : ℝ) * a k = a k * ((B k ωT : ℝ) - ξ * Δ) + (ξ * Δ) * a k :=
        fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsplit_a, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_mid]
    have hsum_w_eq : (r n : ℝ)⁻¹ * ∑ m ∈ Finset.range (r n), w m - L =
        (r n : ℝ)⁻¹ * (∑ m ∈ Finset.range (r n), w m - (r n : ℝ) * L) := by
      field_simp [hK_ne]
    rw [hsum_w_eq]
    rcases hKm1_ne with hne | heq
    · field_simp [hn_ne, hK_ne, hne]; ring
    · simp only [heq, Nat.cast_zero, zero_div, Finset.range_zero, Finset.sum_empty, mul_zero,
        zero_add, inv_zero] at hsum_mid ⊢
      field_simp [hn_ne, hK_ne]; ring
  simpa using hTot.add_const L

end PoissonBucketsAndSLLN

/-! ### Ergodic PASTA Theorems and Consistency (`t:cons`) -/

section ErgodicityAndConsistency

/-- **Exponential-horizon Cesàro ergodic theorem** for Poisson-probed workloads `V_i` (`i ≥ 1`)
with arbitrary initial law `v₀` (`v₀ ≥ 0` a.s.):
`n⁻¹ ∑_{i=1}^n f(V_i) → ∫ f dπ` a.s. -/
theorem ae_tendsto_cesaro_poissonWorkload {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T)
    {ξ : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) {f : ℝ → ℝ} (hf : Integrable f (ProbabilityTheory.stationaryStorageLaw P J)) :
    ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, f (poissonWorkload v₀ J T i p))
      atTop (𝓝 (∫ v, f v ∂ProbabilityTheory.stationaryStorageLaw P J)) := by
  let μ₀ : Measure ℝ := P₀.map v₀
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hv₀_m.aemeasurable).mpr inferInstance
  have hμ₀ : μ₀ (Iio 0) = 0 := by
    rw [Measure.map_apply hv₀_m measurableSet_Iio]
    exact measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp hv₀_nn)
  have hexp := ProbabilityTheory.ae_tendsto_cesaro_storageWorkload_exp_succ h hmean hlt hμ₀ hind hT
    hξ hf
  let Φ : (Ω₀ × Ω) × ΩT → (ℝ × Ω) × ΩT := fun p ↦ ((v₀ p.1.1, p.1.2), p.2)
  have hΦm : Measurable Φ := ((hv₀_m.prodMap measurable_id).prodMap measurable_id)
  have hmap_Φ : ((P₀.prod P).prod P_T).map Φ = (μ₀.prod P).prod P_T := by
    change ((P₀.prod P).prod P_T).map (Prod.map (Prod.map v₀ id) id) = _
    rw [← Measure.map_prod_map (P₀.prod P) P_T (hv₀_m.prodMap measurable_id) measurable_id,
      ← Measure.map_prod_map P₀ P hv₀_m measurable_id, Measure.map_id, Measure.map_id]
  have hmp : MeasurePreserving Φ ((P₀.prod P).prod P_T) ((μ₀.prod P).prod P_T) :=
    ⟨hΦm, hmap_Φ⟩
  have hcomp := hmp.quasiMeasurePreserving.ae hexp
  have hv0_ae : ∀ᵐ p ∂((P₀.prod P).prod P_T), 0 ≤ v₀ p.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hv₀_nn)
  have hT_pos : ∀ᵐ p ∂((P₀.prod P).prod P_T), ∀ j : ℕ, 0 ≤ T j p.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_all_iff.mpr fun j ↦ (ae_pos_of_hasLaw_expMeasure (hT j)).mono fun _ h ↦ h.le)
  filter_upwards [hcomp, hv0_ae, hT_pos] with p hp hv0 hTp
  refine hp.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) ?_
  symm
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ he ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
    (fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  dsimp only [Φ]
  rw [Nat.sub_add_cancel hi1, poissonWorkload_apply, workload_apply, probeTime_apply,
    max_eq_left hv0]
  congr 1
  exact congrArg (fun t ↦ ProbabilityTheory.storageWorkload (v₀ p.1.1) J t p.1.2)
    (Finset.sum_congr rfl fun j _ ↦ max_eq_left (hTp j))

/-- **Discrete PASTA (`\eqref{e:ergodic}` with `V_i^Δ` replacing `V(iΔ)`)** for any bounded
measurable function `f : ℝ → ℝ` and arbitrary initial law `v₀ ≥ 0` a.s.:
`n⁻¹ ∑_{i=1}^n f(V_i^Δ) → ∫ f dπ` almost surely. -/
theorem ae_tendsto_cesaro_gridWorkload_of_bdd {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ Δ : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hΔ : 0 < Δ) {f : ℝ → ℝ} (hf_m : Measurable f) {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) :
    ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, f (gridWorkload v₀ J T Δ i p))
      atTop (𝓝 (∫ v, f v ∂ProbabilityTheory.stationaryStorageLaw P J)) := by
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let stat := ProbabilityTheory.stationaryStorageLaw P J
  let L := ∫ v, f v ∂stat
  have hf_int : Integrable f stat :=
    Integrable.of_bound hf_m.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
  let u : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun n p ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, f (gridWorkload v₀ J T Δ i p)
  have hu_m (n : ℕ) : Measurable (u n) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hf_m.comp (measurable_gridWorkload h.isLevyProcess hv₀_m hT_m Δ i))
  let Good : Set ((Ω₀ × Ω) × ΩT) := {p | Tendsto (fun n ↦ u n p) atTop (𝓝 L)}
  have hGood_m : MeasurableSet Good := measurableSet_tendsto_nhds u hu_m L
  rw [ae_iff]
  change ((P₀.prod P).prod P_T) Goodᶜ = 0
  rw [Measure.prod_apply hGood_m.compl]
  let μ₀ : Measure ℝ := P₀.map v₀
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hv₀_m.aemeasurable).mpr inferInstance
  have hμ₀ : μ₀ (Iio 0) = 0 := by
    rw [Measure.map_apply hv₀_m measurableSet_Iio]
    exact measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp hv₀_nn)
  have hgrid := ProbabilityTheory.ae_tendsto_cesaro_storageWorkload_grid
    h hmean hlt hΔ hμ₀ hf_int
  let Ψ : Ω₀ × Ω → ℝ × Ω := fun q ↦ (v₀ q.1, q.2)
  have hΨ_m : Measurable Ψ := hv₀_m.prodMap measurable_id
  have hmap_Ψ : (P₀.prod P).map Ψ = μ₀.prod P := by
    change (P₀.prod P).map (Prod.map v₀ id) = _
    rw [← Measure.map_prod_map P₀ P hv₀_m measurable_id, Measure.map_id]
  have hgrid' : ∀ᵐ q ∂(P₀.prod P), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ m ∈ Finset.range N, f (workload (v₀ q.1) J ((m : ℝ) * Δ) q.2)) atTop (𝓝 L) := by
    have hcomp := (⟨hΨ_m, hmap_Ψ⟩ :
      MeasurePreserving Ψ (P₀.prod P) (μ₀.prod P)).quasiMeasurePreserving.ae hgrid
    filter_upwards [hcomp, Measure.quasiMeasurePreserving_fst.ae hv₀_nn] with q hq hvq
    refine hq.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    dsimp only [Ψ]
    rw [workload_apply, max_eq_left hvq]
  have hnull_slice : ∀ᵐ q ∂(P₀.prod P), P_T (Prod.mk q ⁻¹' Goodᶜ) = 0 := by
    filter_upwards [hgrid'] with q hq
    let w : ℕ → ℝ := fun m ↦ f (workload (v₀ q.1) J ((m : ℝ) * Δ) q.2)
    have hw_bd (m : ℕ) : |w m| ≤ M := hf_bd _
    have hpasta := ae_pasta_deterministic_seq hind hT_m hT hξ hΔ hw_bd hq
    have hsub : Prod.mk q ⁻¹' Goodᶜ ⊆ {ωT | ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.Icc 1 n, w (roundedProbeIndex Δ (probeTime T i ωT))) atTop (𝓝 L)} := by
      intro ωT hmem
      simp only [mem_preimage, mem_compl_iff, Good, mem_ofPred_eq] at hmem
      refine fun hlim ↦ hmem (hlim.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun i _ ↦ ?_))
      dsimp only [w]
      rw [gridWorkload_apply, roundedProbeTime_apply, mul_comm Δ]
    exact measure_mono_null hsub (ae_iff.mp hpasta)
  exact lintegral_eq_zero_iff (measurable_measure_prodMk_left hGood_m.compl) |>.mpr hnull_slice

private theorem ae_tendsto_estCore_of_cesaro {αT : Type*} [MeasurableSpace αT] {ρ : Measure αT}
    {W : ℕ → αT → ℝ} {Q : Measure ℝ} {P : Measure ℝ}
    {ξ α : ℝ} (hW_nn : ∀ i p, 0 ≤ W i p)
    (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    (hα : 0 < α)
    (h_stat_exp : ∫ v, Real.exp (-α * v) ∂P =
      α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / levyExponent Q α)
    (h_stat_zero : P.real {0} = 1 - ∫ x in Ioi (0 : ℝ), x ∂Q)
    (h_ces_exp : ∀ᵐ p ∂ρ, Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * W i p)) atTop
      (𝓝 (∫ v, Real.exp (-α * v) ∂P)))
    (h_ces_zero : ∀ᵐ p ∂ρ, Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if W i p = 0 then (1 : ℝ) else 0) atTop
      (𝓝 (P.real {0}))) :
    ∀ᵐ p ∂ρ, Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * ξ * (Real.exp (-α * W n p) - Real.exp (-α * W 0 p)) + α * (n : ℝ)⁻¹ *
          ∑ i ∈ Finset.Icc 1 n, if W i p = 0 then (1 : ℝ) else 0) /
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * W i p))) atTop
      (𝓝 (levyExponent Q α)) := by
  have hφ_pos : 0 < levyExponent Q α := by
    rw [levyExponent_apply]
    exact ProbabilityTheory.subordinatorStorageExponent_pos_of_mean_lt_one hQ hmean hlt hα
  have hden_pos : 0 < ∫ v, Real.exp (-α * v) ∂P := by
    rw [h_stat_exp]
    exact div_pos (mul_pos hα (sub_pos.mpr hlt)) hφ_pos
  filter_upwards [h_ces_exp, h_ces_zero] with p hexp hzero
  have hbd : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ξ * (Real.exp (-α * W n p) - Real.exp (-α * W 0 p))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * |ξ|))
    filter_upwards with n
    have he1 : Real.exp (-α * W n p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (hW_nn n p))
    have he0 : Real.exp (-α * W 0 p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (hW_nn 0 p))
    have hdiff : |Real.exp (-α * W n p) - Real.exp (-α * W 0 p)| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [Real.exp_pos (-α * W n p)], by linarith [Real.exp_pos (-α * W 0 p)]⟩
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹),
      abs_mul]
    calc (n : ℝ)⁻¹ * (|ξ| * |Real.exp (-α * W n p) - Real.exp (-α * W 0 p)|)
        ≤ (n : ℝ)⁻¹ * (|ξ| * 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (by positivity)
      _ = (n : ℝ)⁻¹ * (2 * |ξ|) := by ring
  have hnum : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ξ * (Real.exp (-α * W n p) - Real.exp (-α * W 0 p)) + α * (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.Icc 1 n, if W i p = 0 then (1 : ℝ) else 0) atTop
      (𝓝 (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) := by
    have hz := hzero.const_mul α
    rw [h_stat_zero] at hz
    simpa [zero_add, mul_assoc] using hbd.add hz
  have hdiv := hnum.div hexp hden_pos.ne'
  refine hdiv.congr' (eventually_atTop.mpr ⟨0, fun _ _ ↦ rfl⟩) |>.trans ?_
  rw [h_stat_exp]
  have hne : α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) ≠ 0 :=
    (mul_pos hα (sub_pos.mpr hlt)).ne'
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]

/-- **Consistency of the Poisson-probed estimator** (`\eqref{e:PPest}`):
for arbitrary initial workload `v₀ ≥ 0` a.s. and any `ξ > 0`, `α ≥ 0`,
`poissonEstimator v₀ J T ξ α n → φ(α)` almost surely. -/
theorem consistent_poissonEstimator {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T)
    {ξ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hα : 0 ≤ α) :
    ∀ᵐ p ∂((P₀.prod P).prod P_T),
      Tendsto (fun n : ℕ ↦ poissonEstimator v₀ J T ξ α n p) atTop (𝓝 (levyExponent Q α)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact ae_of_all _ fun p ↦ by simp
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let fExp : ℝ → ℝ := fun v ↦ Real.exp (-α * max v 0)
  let fZero : ℝ → ℝ := fun v ↦ if v = 0 then (1 : ℝ) else 0
  have hfExp_int : Integrable fExp (ProbabilityTheory.stationaryStorageLaw P J) :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_id.max measurable_const))).aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (le_max_right v 0))
  have hfZero_int : Integrable fZero (ProbabilityTheory.stationaryStorageLaw P J) :=
    Integrable.of_bound (Measurable.ite (measurableSet_singleton 0) measurable_const
      measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ by dsimp [fZero]; split_ifs <;> norm_num)
  have hces_exp0 := ae_tendsto_cesaro_poissonWorkload hv₀_m hv₀_nn h hmean hlt hind hT hξ hfExp_int
  have hces_zero0 := ae_tendsto_cesaro_poissonWorkload hv₀_m hv₀_nn h hmean hlt hind hT hξ
    hfZero_int
  have hstat_nn : ∀ᵐ v ∂ProbabilityTheory.stationaryStorageLaw P J, 0 ≤ v := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hI_exp : ∫ v, fExp v ∂ProbabilityTheory.stationaryStorageLaw P J =
      ∫ v, Real.exp (-α * v) ∂ProbabilityTheory.stationaryStorageLaw P J :=
    integral_congr_ae (hstat_nn.mono fun v hv ↦ by simp [fExp, max_eq_left hv])
  have hI_zero : ∫ v, fZero v ∂ProbabilityTheory.stationaryStorageLaw P J =
      (ProbabilityTheory.stationaryStorageLaw P J).real {0} := by
    rw [← mul_one ((ProbabilityTheory.stationaryStorageLaw P J).real {0}), ← smul_eq_mul,
      ← setIntegral_const, ← integral_indicator (measurableSet_singleton 0)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp [fZero, Set.indicator_apply]
  have hces_exp : ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * poissonWorkload v₀ J T i p)) atTop
      (𝓝 (∫ v, Real.exp (-α * v) ∂ProbabilityTheory.stationaryStorageLaw P J)) := by
    filter_upwards [hces_exp0] with p hp
    rw [← hI_exp]
    refine hp.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [fExp, max_eq_left (poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2))]
  have hces_zero : ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 n, if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0) atTop
      (𝓝 ((ProbabilityTheory.stationaryStorageLaw P J).real {0})) := by
    filter_upwards [hces_zero0] with p hp
    rwa [← hI_zero]
  have hcore := ae_tendsto_estCore_of_cesaro (ξ := ξ)
    (fun i p ↦ poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2))
    h.2.1 hmean hlt hα_pos
    (by simpa [levyExponent_apply] using
      h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt hα_pos)
    (h.measureReal_stationaryStorageLaw_singleton_zero hmean hlt)
    hces_exp hces_zero
  filter_upwards [hcore] with p hp
  simpa only [poissonEstimator_apply] using hp

/-- **Theorem `\ref{t:cons}`** (`Input_estimation_arxiv.tex:206–221`):
for any `ξ, Δ > 0`, `α ≥ 0`, and arbitrary initial workload `v₀` (`v₀ ≥ 0` a.s.), the grid-rounded
estimator `gridEstimator v₀ J T Δ ξ α n` converges almost surely to `levyExponent Q α` as `n → ∞`.
-/
theorem consistent_gridEstimator {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ Δ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hΔ : 0 < Δ) (hα : 0 ≤ α) :
    ∀ᵐ p ∂((P₀.prod P).prod P_T),
      Tendsto (fun n : ℕ ↦ gridEstimator v₀ J T Δ ξ α n p) atTop (𝓝 (levyExponent Q α)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact ae_of_all _ fun p ↦ by simp
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let fExp : ℝ → ℝ := fun v ↦ Real.exp (-α * max v 0)
  let fZero : ℝ → ℝ := fun v ↦ if v = 0 then (1 : ℝ) else 0
  have hfExp_m : Measurable fExp := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_id.max measurable_const))
  have hfExp_bd (v : ℝ) : |fExp v| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (le_max_right v 0)
  have hfZero_m : Measurable fZero :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hfZero_bd (v : ℝ) : |fZero v| ≤ 1 := by dsimp [fZero]; split_ifs <;> norm_num
  have hces_exp0 := ae_tendsto_cesaro_gridWorkload_of_bdd hv₀_m hv₀_nn h hmean hlt hind hT_m hT
    hξ hΔ hfExp_m hfExp_bd
  have hces_zero0 := ae_tendsto_cesaro_gridWorkload_of_bdd hv₀_m hv₀_nn h hmean hlt hind hT_m hT
    hξ hΔ hfZero_m hfZero_bd
  have hstat_nn : ∀ᵐ v ∂ProbabilityTheory.stationaryStorageLaw P J, 0 ≤ v := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hI_exp : ∫ v, fExp v ∂ProbabilityTheory.stationaryStorageLaw P J =
      ∫ v, Real.exp (-α * v) ∂ProbabilityTheory.stationaryStorageLaw P J :=
    integral_congr_ae (hstat_nn.mono fun v hv ↦ by simp [fExp, max_eq_left hv])
  have hI_zero : ∫ v, fZero v ∂ProbabilityTheory.stationaryStorageLaw P J =
      (ProbabilityTheory.stationaryStorageLaw P J).real {0} := by
    rw [← mul_one ((ProbabilityTheory.stationaryStorageLaw P J).real {0}), ← smul_eq_mul,
      ← setIntegral_const, ← integral_indicator (measurableSet_singleton 0)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp [fZero, Set.indicator_apply]
  have hces_exp : ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * gridWorkload v₀ J T Δ i p)) atTop
      (𝓝 (∫ v, Real.exp (-α * v) ∂ProbabilityTheory.stationaryStorageLaw P J)) := by
    filter_upwards [hces_exp0] with p hp
    rw [← hI_exp]
    refine hp.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [fExp, max_eq_left (gridWorkload_nonneg v₀ T Δ i (h.isLevyProcess.isCadlag p.1.2))]
  have hces_zero : ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 n, if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) atTop
      (𝓝 ((ProbabilityTheory.stationaryStorageLaw P J).real {0})) := by
    filter_upwards [hces_zero0] with p hp
    rwa [← hI_zero]
  have hcore := ae_tendsto_estCore_of_cesaro (ξ := ξ)
    (fun i p ↦ gridWorkload_nonneg v₀ T Δ i (h.isLevyProcess.isCadlag p.1.2))
    h.2.1 hmean hlt hα_pos
    (by simpa [levyExponent_apply] using
      h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt hα_pos)
    (h.measureReal_stationaryStorageLaw_singleton_zero hmean hlt)
    hces_exp hces_zero
  filter_upwards [hcore] with p hp
  simpa only [gridEstimator_apply] using hp

end ErgodicityAndConsistency

/-! ### Canonical Non-Vacuity Witness -/

section Witnesses

/-- **Joint non-vacuity witness** for Theorem `\ref{t:cons}` on the subcritical gamma storage
system `gammaProcess 1 (1 / 2)` (`E[J(1)] = 1 / 2 < 1`), with non-degenerate exponential initial
law `P₀ = expMeasure 1`, probing rate `ξ = 1`, grid width `Δ = 1 / 2`, and `α = 1`. -/
theorem consistency_gamma_witness :
    let Q := ProbabilityTheory.gammaLevyMeasure 1 (1 / 2)
    let J := ProbabilityTheory.gammaProcess 1 (1 / 2)
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
    let P₀ : Measure ℝ := ProbabilityTheory.expMeasure 1
    let v₀ : ℝ → ℝ := id
    let P_T : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
    let T : ℕ → (ℕ → ℝ) → ℝ := fun j ω_T ↦ ω_T j
    (∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦
        gridEstimator v₀ J T (1 / 2) 1 1 n p) atTop (𝓝 (levyExponent Q 1))) ∧
    (∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun n : ℕ ↦
        poissonEstimator v₀ J T 1 1 n p) atTop (𝓝 (levyExponent Q 1))) ∧
    levyExponent Q 1 = 1 - Real.log (3 / 2) := by
  intro Q J P P₀ v₀ P_T T
  have hlaw0 := ProbabilityTheory.hasZeroDriftSubordinatorLaw_gammaProcess
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hlaw : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q := by simpa [Q, J, P] using hlaw0
  have : IsProbabilityMeasure P := hlaw.isLevyProcess.isProbabilityMeasure
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have hmean := ProbabilityTheory.integrableOn_id_gammaLevyMeasure
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1 := by
    rw [show Q = ProbabilityTheory.gammaLevyMeasure 1 (1 / 2) from rfl,
      ProbabilityTheory.integral_Ioi_id_gammaLevyMeasure one_pos (by norm_num)]
    norm_num
  have hv₀_m : Measurable v₀ := measurable_id
  have hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀ := (ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have hind : ProbabilityTheory.iIndepFun T P_T :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hT_m : ∀ j, Measurable (T j) := fun j ↦ measurable_pi_apply j
  have hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure 1) P_T :=
    fun j ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) j).hasLaw
  have hφ1 : levyExponent Q 1 = 1 - Real.log (3 / 2) := by
    rw [levyExponent_apply, ProbabilityTheory.subordinatorStorageExponent_def,
      ProbabilityTheory.integral_Ioi_one_sub_exp_gammaLevyMeasure one_pos (by norm_num) zero_le_one]
    norm_num
  exact ⟨consistent_gridEstimator hv₀_m hv₀_nn hlaw hmean hlt hind hT_m hT
      one_pos (by norm_num) zero_le_one,
    consistent_poissonEstimator hv₀_m hv₀_nn hlaw hmean hlt hind hT one_pos zero_le_one,
    hφ1⟩

end Witnesses

end Papers.arxiv_2205_09980
