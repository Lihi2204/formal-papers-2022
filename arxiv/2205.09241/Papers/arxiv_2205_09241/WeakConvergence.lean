module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09241.Defs

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Weak Convergence of Piecewise Constant and Oscillating Controls

This module formalizes the two time-averaging and high-frequency oscillation weak convergence
lemmas from Elamvazhuthi, Gharesifard, Bertozzi, and Osher (`arXiv:2205.09241v1`), proved under
standard Lean axioms:

* **Appendix Lemma A.1 (`\label{lem:wkcon}`):** `piecewiseTimeAvg`,
  `isPiecewiseConstantOn_piecewiseTimeAvg`, `norm_piecewiseTimeAvg_le`,
  `tendsto_integral_norm_piecewiseTimeAvg_sub`, and `tendsto_weak_piecewiseTimeAvg` establish that
  piecewise constant local time averages of a bounded measurable curve
  $f : [0, T] \to \mathbb{R}^d$ converge strongly and weakly in $L^1(0, T; \mathbb{R}^d)$ to $f$,
  via the Lebesgue differentiation theorem and the dominated convergence theorem.
* **Lemma 4.7 (`\label{thm:weaapp}`):** `oscillatingControls`, `norm_oscillatingControlField_le`,
  and `tendsto_weak_oscillatingControlField` construct piecewise constant neural ODE controls on
  subintervals of length $T / (m N)$ with scaled output matrices $m A_i$ and prove that for every
  $x \in \mathbb{R}^d$ the induced vector fields converge weakly in $L^1(0, T; \mathbb{R}^d)$ to
  the finite superposition $\sum_{i=1}^m A_i \Sigma(W_i x + \theta_i)$.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Matrix NNReal

namespace Papers.arxiv_2205_09241

/-! ### Uniform partition helpers on `[0, T]` -/

/-- Endpoint `k * T / M` of a uniform `M`-subdivision of `[0, T]`. -/
noncomputable def uniformGrid (T : ℝ) (M k : ℕ) : ℝ :=
  (k : ℝ) * T / (M : ℝ)

/-- Subinterval index in `{0, ..., M - 1}` assigned to `t ∈ [0, T]` on a uniform `M`-grid. -/
noncomputable def uniformGridIndex (T : ℝ) (M : ℕ) (t : ℝ) : ℕ :=
  if t < T then min (M - 1) ⌊(M : ℝ) * t / T⌋₊ else M - 1

private lemma uniformGrid_zero (T : ℝ) (M : ℕ) : uniformGrid T M 0 = 0 := by
  simp [uniformGrid]

private lemma uniformGrid_self {T : ℝ} {M : ℕ} (hM : 0 < M) : uniformGrid T M M = T := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  simp [uniformGrid, hM0]

private lemma uniformGrid_nonneg {T : ℝ} (hT : 0 ≤ T) (M k : ℕ) : 0 ≤ uniformGrid T M k := by
  unfold uniformGrid
  positivity

private lemma uniformGrid_le_self {T : ℝ} (hT : 0 ≤ T) {M k : ℕ} (hk : k ≤ M) :
    uniformGrid T M k ≤ T := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [uniformGrid, hT]
  · calc uniformGrid T M k
        = ((k : ℝ) / (M : ℝ)) * T := by unfold uniformGrid; ring
      _ ≤ 1 * T := by
          gcongr
          rw [div_le_one (by positivity)]
          exact_mod_cast hk
      _ = T := one_mul T

private lemma uniformGrid_mono {T : ℝ} (hT : 0 ≤ T) (M : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    uniformGrid T M j ≤ uniformGrid T M k := by
  unfold uniformGrid
  gcongr

private lemma uniformGrid_strictMono {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) :
    StrictMono (fun k : Fin (M + 1) ↦ uniformGrid T M k.1) := by
  intro i j hij
  dsimp only [uniformGrid]
  have hM0 : (0 : ℝ) < M := by positivity
  have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.2 hij
  gcongr

private lemma uniformGrid_succ_sub {T : ℝ} {M : ℕ} (k : ℕ) :
    uniformGrid T M (k + 1) - uniformGrid T M k = T / (M : ℝ) := by
  unfold uniformGrid
  push_cast
  ring

private lemma uniformGridIndex_lt {M : ℕ} (hM : 0 < M) (T t : ℝ) :
    uniformGridIndex T M t < M := by
  unfold uniformGridIndex
  split_ifs
  · exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)
  · exact Nat.sub_lt hM zero_lt_one

private lemma uniformGrid_index_le {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    uniformGrid T M (uniformGridIndex T M t) ≤ t := by
  unfold uniformGridIndex
  split_ifs with hlt
  · have hfl : ((min (M - 1) ⌊(M : ℝ) * t / T⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) * t / T := by
      have h1 : (min (M - 1) ⌊(M : ℝ) * t / T⌋₊ : ℕ) ≤ ⌊(M : ℝ) * t / T⌋₊ := min_le_right _ _
      exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
    calc uniformGrid T M (min (M - 1) ⌊(M : ℝ) * t / T⌋₊)
        = ((min (M - 1) ⌊(M : ℝ) * t / T⌋₊ : ℕ) : ℝ) * (T / (M : ℝ)) := by
            unfold uniformGrid; ring
      _ ≤ ((M : ℝ) * t / T) * (T / (M : ℝ)) := by gcongr
      _ = t := by
            have hM0 : (M : ℝ) ≠ 0 := by positivity
            have hT0 : T ≠ 0 := hT.ne'
            field_simp
  · have ht_eq : t = T := le_antisymm htT (not_lt.1 hlt)
    rw [ht_eq]
    exact uniformGrid_le_self hT.le (Nat.sub_le M 1)

private lemma le_uniformGrid_index_succ {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (htT : t ≤ T) :
    t ≤ uniformGrid T M (uniformGridIndex T M t + 1) := by
  unfold uniformGridIndex
  split_ifs with hlt
  · by_cases hcap : ⌊(M : ℝ) * t / T⌋₊ ≤ M - 1
    · rw [min_eq_right hcap]
      have hfl : (M : ℝ) * t / T ≤ ((⌊(M : ℝ) * t / T⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one _).le
      calc t = ((M : ℝ) * t / T) * (T / (M : ℝ)) := by
              have hM0 : (M : ℝ) ≠ 0 := by positivity
              have hT0 : T ≠ 0 := hT.ne'
              field_simp
        _ ≤ ((⌊(M : ℝ) * t / T⌋₊ + 1 : ℕ) : ℝ) * (T / (M : ℝ)) := by gcongr
        _ = uniformGrid T M (⌊(M : ℝ) * t / T⌋₊ + 1) := by unfold uniformGrid; ring
    · rw [min_eq_left (le_of_not_ge hcap), Nat.sub_add_cancel hM, uniformGrid_self hM]
      exact htT
  · rw [Nat.sub_add_cancel hM, uniformGrid_self hM]
    exact htT

private lemma uniformGridIndex_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M)
    {k : ℕ} (hk : k < M) {t : ℝ}
    (ht : t ∈ Ico (uniformGrid T M k) (uniformGrid T M (k + 1))) :
    uniformGridIndex T M t = k := by
  have htT : t < T := lt_of_lt_of_le ht.2 (uniformGrid_le_self hT.le (Nat.succ_le_of_lt hk))
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hT0 : T ≠ 0 := hT.ne'
  have hlo : (k : ℝ) ≤ (M : ℝ) * t / T := by
    have h1 : (k : ℝ) * T / (M : ℝ) ≤ t := ht.1
    rw [div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hT]
    linarith
  have hhi : (M : ℝ) * t / T < ((k + 1 : ℕ) : ℝ) := by
    have h1 : t < ((k + 1 : ℕ) : ℝ) * T / (M : ℝ) := ht.2
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ hT]
    linarith
  have hfl : ⌊(M : ℝ) * t / T⌋₊ = k :=
    Nat.le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt' (by omega)).2 hhi)) (Nat.le_floor hlo)
  simp only [uniformGridIndex, hfl]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd htT h)]
  exact min_eq_right (Nat.le_sub_one_of_lt hk)

private lemma uniformGridIndex_eq_of_mem_Icc_last {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M)
    {k : ℕ} (hk : k + 1 = M) {t : ℝ}
    (ht : t ∈ Icc (uniformGrid T M k) (uniformGrid T M (k + 1))) :
    uniformGridIndex T M t = k := by
  by_cases hlt : t < T
  · refine uniformGridIndex_eq_of_mem_Ico hT hM (by omega) ⟨ht.1, ?_⟩
    rw [hk, uniformGrid_self hM]
    exact hlt
  · simp only [uniformGridIndex, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    omega

private lemma measurable_uniformGridIndex (T : ℝ) (M : ℕ) : Measurable (uniformGridIndex T M) := by
  unfold uniformGridIndex
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact measurable_const.min
    (Nat.measurable_floor.comp ((measurable_const.mul measurable_id).div_const T))

/-- Any function on `[0, T]` constant on each cell of a uniform `M`-grid is piecewise constant
on `[0, T]`. -/
theorem isPiecewiseConstantOn_uniformGrid {α : Type*} [Zero α] (val : ℕ → α)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) :
    IsPiecewiseConstantOn
      (fun t ↦ if t ∈ Icc (0 : ℝ) T then val (uniformGridIndex T M t) else 0) T := by
  refine ⟨M, fun j ↦ uniformGrid T M j.1, fun k ↦ val k.1,
    hM, uniformGrid_zero T M, uniformGrid_self hM, uniformGrid_strictMono hT hM, fun k s ↦ ?_⟩
  refine ⟨fun hk hs ↦ ?_, fun hk hs ↦ ?_⟩
  · have hs_mem : s ∈ Icc (0 : ℝ) T :=
      ⟨(uniformGrid_nonneg hT.le M k.1).trans hs.1,
        hs.2.le.trans (uniformGrid_le_self hT.le (Nat.succ_le_of_lt k.2))⟩
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs_mem h),
      uniformGridIndex_eq_of_mem_Ico hT hM k.2 hs]
  · have hs_mem : s ∈ Icc (0 : ℝ) T :=
      ⟨(uniformGrid_nonneg hT.le M k.1).trans hs.1,
        hs.2.trans (uniformGrid_le_self hT.le (Nat.succ_le_of_lt k.2))⟩
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs_mem h),
      uniformGridIndex_eq_of_mem_Icc_last hT hM hk hs]

/-! ### Appendix Lemma A.1 (`\label{lem:wkcon}`): Piecewise constant time averages -/

/-- Piecewise constant time-average approximation of `f : ℝ → ℝ^d` on `[0, T]` with `N` uniform
subintervals: on `[n T / N, (n + 1) T / N)` (and `[((N - 1) T) / N, T]` for `n = N - 1`),
`piecewiseTimeAvg f T N t = (N / T) • ∫ τ in (n T / N)..((n + 1) T / N), f τ`, and `0` outside
`[0, T]` or when `N = 0`. -/
noncomputable def piecewiseTimeAvg {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ N ∧ t ∈ Icc (0 : ℝ) T then
    let n := uniformGridIndex T N t
    ((N : ℝ) / T) • ∫ τ in (uniformGrid T N n)..(uniformGrid T N (n + 1)), f τ
  else
    0

theorem piecewiseTimeAvg_def {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (t : ℝ) :
    piecewiseTimeAvg f T N t =
      if 1 ≤ N ∧ t ∈ Icc (0 : ℝ) T then
        let n := if t < T then min (N - 1) ⌊(N : ℝ) * t / T⌋₊ else N - 1
        ((N : ℝ) / T) •
          ∫ τ in ((n : ℝ) * T / (N : ℝ))..(((n + 1 : ℕ) : ℝ) * T / (N : ℝ)), f τ
      else
        0 :=
  rfl

/-- For `0 < T` and `1 ≤ N`, `piecewiseTimeAvg f T N` is piecewise constant on `[0, T]`. -/
theorem isPiecewiseConstantOn_piecewiseTimeAvg {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    IsPiecewiseConstantOn (piecewiseTimeAvg f T N) T := by
  have h_eq : piecewiseTimeAvg f T N = fun t ↦
      if t ∈ Icc (0 : ℝ) T then
        ((N : ℝ) / T) • ∫ τ in (uniformGrid T N (uniformGridIndex T N t))..
          (uniformGrid T N (uniformGridIndex T N t + 1)), f τ
      else 0 := by
    ext t
    simp only [piecewiseTimeAvg]
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · have h1 : 1 ≤ N ∧ t ∈ Icc (0 : ℝ) T := ⟨hN, ht⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    · have h1 : ¬ (1 ≤ N ∧ t ∈ Icc (0 : ℝ) T) := fun h ↦ ht h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
  rw [h_eq]
  exact isPiecewiseConstantOn_uniformGrid
    (fun k ↦ ((N : ℝ) / T) • ∫ τ in (uniformGrid T N k)..(uniformGrid T N (k + 1)), f τ)
    hT hN

/-- Uniform $L^\infty$ bound for `piecewiseTimeAvg f T N` inherited from an a.e. bound on `f`. -/
theorem norm_piecewiseTimeAvg_le {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {T C : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (hf : IntervalIntegrable f volume 0 T)
    (hfC : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), ‖f τ‖ ≤ C) (hC : 0 ≤ C) (t : ℝ) :
    ‖piecewiseTimeAvg f T N t‖ ≤ C := by
  unfold piecewiseTimeAvg
  split_ifs with h
  · set n := uniformGridIndex T N t
    set a := uniformGrid T N n
    set b := uniformGrid T N (n + 1)
    have hn_lt : n < N := uniformGridIndex_lt hN T t
    have ha0 : 0 ≤ a := uniformGrid_nonneg hT.le N n
    have hab : a ≤ b := uniformGrid_mono hT.le N (Nat.le_succ n)
    have hbT : b ≤ T := uniformGrid_le_self hT.le (Nat.succ_le_of_lt hn_lt)
    have hsub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha0 hbT
    have hfC_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), ‖f τ‖ ≤ C := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hfC_ab : ∀ᵐ τ ∂volume.restrict (Ioc a b), ‖f τ‖ ≤ C :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hfC_ioc
    have hf_ab : IntegrableOn f (Ioc a b) volume := hf.1.mono_set hsub
    have hnorm_int : ‖∫ τ in a..b, f τ‖ ≤ C * (b - a) := by
      rw [intervalIntegral.integral_of_le hab]
      calc ‖∫ τ in Ioc a b, f τ‖
          ≤ ∫ _τ in Ioc a b, C :=
            norm_integral_le_of_norm_le (integrableOn_const (by simp)) hfC_ab
        _ = volume.real (Ioc a b) * C := by simp [Measure.real]
        _ = C * (b - a) := by
            rw [Real.volume_real_Ioc_of_le hab]
            ring
    have hba : b - a = T / (N : ℝ) := uniformGrid_succ_sub n
    have hNT_pos : 0 ≤ (N : ℝ) / T := by positivity
    rw [norm_smul, Real.norm_of_nonneg hNT_pos]
    calc ((N : ℝ) / T) * ‖∫ τ in a..b, f τ‖
        ≤ ((N : ℝ) / T) * (C * (b - a)) := by gcongr
      _ = ((N : ℝ) / T) * (C * (T / (N : ℝ))) := by rw [hba]
      _ = C := by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          have hT0 : T ≠ 0 := hT.ne'
          field_simp
  · simpa using hC

private lemma measurable_piecewiseTimeAvg {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (T : ℝ) (N : ℕ) : Measurable (piecewiseTimeAvg f T N) := by
  unfold piecewiseTimeAvg
  refine Measurable.ite ((MeasurableSet.const (p := 1 ≤ N)).inter measurableSet_Icc) ?_
    measurable_const
  let val : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ ((N : ℝ) / T) • ∫ τ in (uniformGrid T N n)..(uniformGrid T N (n + 1)), f τ
  exact (measurable_of_countable val).comp (measurable_uniformGridIndex T N)

private lemma tendsto_piecewiseTimeAvg_of_hasDerivAt {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 < T)
    (hf : IntervalIntegrable f volume 0 T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hd : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, f τ) (f t) t) :
    Tendsto (fun N ↦ piecewiseTimeAvg f T (N + 1) t) atTop (𝓝 (f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, h_ball⟩ :=
    Metric.eventually_nhds_iff.1 ((Asymptotics.isLittleO_iff.1 hd.isLittleO) (half_pos hε))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / r)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set M := N + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le N)
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hT0 : T ≠ 0 := hT.ne'
  have ht_mem : 1 ≤ M ∧ t ∈ Icc (0 : ℝ) T := ⟨hM, Ioo_subset_Icc_self ht⟩
  set n := uniformGridIndex T M t
  set a := uniformGrid T M n
  set b := uniformGrid T M (n + 1)
  have hn_lt : n < M := uniformGridIndex_lt hM T t
  have ha0 : 0 ≤ a := uniformGrid_nonneg hT.le M n
  have hat : a ≤ t := uniformGrid_index_le hT hM ht.1.le ht.2.le
  have htb : t ≤ b := le_uniformGrid_index_succ hT hM ht.2.le
  have hbT : b ≤ T := uniformGrid_le_self hT.le (Nat.succ_le_of_lt hn_lt)
  have hba : b - a = T / (M : ℝ) := uniformGrid_succ_sub n
  have hba_pos : 0 < b - a := by rw [hba]; positivity
  have h_step : T / (M : ℝ) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have hM_gt : T / r < (M : ℝ) := by
      have h1 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hN
      have h2 : (N : ℝ) < (M : ℝ) := by simp only [M, Nat.cast_add, Nat.cast_one]; linarith
      linarith
    rw [div_lt_iff₀ hr] at hM_gt
    linarith
  have h_int_split : (∫ τ in a..b, f τ) =
      (∫ τ in (0 : ℝ)..b, f τ) - (∫ τ in (0 : ℝ)..a, f τ) := by
    have h1 : IntervalIntegrable f volume 0 a :=
      hf.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le ha0]
        exact Icc_subset_Icc_right (hat.trans (htb.trans hbT)))
    have h2 : IntervalIntegrable f volume a b :=
      hf.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le (hat.trans htb)]
        exact Icc_subset_Icc ha0 hbT)
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
  have hb_dist : dist b t < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htb)]
    linarith
  have ha_dist : dist a t < r := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hat)]
    linarith
  have hb_est := h_ball hb_dist
  have ha_est := h_ball ha_dist
  simp only [Real.norm_eq_abs] at hb_est ha_est
  have h_diff_id : (∫ τ in a..b, f τ) - (b - a) • f t =
      ((∫ τ in (0 : ℝ)..b, f τ) - (∫ τ in (0 : ℝ)..t, f τ) - (b - t) • f t) -
      ((∫ τ in (0 : ℝ)..a, f τ) - (∫ τ in (0 : ℝ)..t, f τ) - (a - t) • f t) := by
    have h_lin : (b - a) • f t = (b - t) • f t - (a - t) • f t := by
      rw [← sub_smul]
      congr 1
      ring
    rw [h_int_split, h_lin]
    abel
  have h_diff_norm : ‖(∫ τ in a..b, f τ) - (b - a) • f t‖ ≤ (ε / 2) * (b - a) := by
    rw [h_diff_id]
    calc ‖((∫ τ in (0 : ℝ)..b, f τ) - (∫ τ in (0 : ℝ)..t, f τ) - (b - t) • f t) -
            ((∫ τ in (0 : ℝ)..a, f τ) - (∫ τ in (0 : ℝ)..t, f τ) - (a - t) • f t)‖
        ≤ ‖(∫ τ in (0 : ℝ)..b, f τ) - (∫ τ in (0 : ℝ)..t, f τ) - (b - t) • f t‖ +
          ‖(∫ τ in (0 : ℝ)..a, f τ) - (∫ τ in (0 : ℝ)..t, f τ) - (a - t) • f t‖ :=
            norm_sub_le _ _
      _ ≤ (ε / 2) * |b - t| + (ε / 2) * |a - t| := add_le_add hb_est ha_est
      _ = (ε / 2) * (b - t) + (ε / 2) * (t - a) := by
            rw [abs_of_nonneg (sub_nonneg.2 htb), abs_of_nonpos (sub_nonpos.2 hat), neg_sub]
      _ = (ε / 2) * (b - a) := by ring
  have h_avg_eq : piecewiseTimeAvg f T M t - f t =
      (b - a)⁻¹ • ((∫ τ in a..b, f τ) - (b - a) • f t) := by
    have h_inv : (b - a)⁻¹ = (M : ℝ) / T := by rw [hba, inv_div]
    simp only [piecewiseTimeAvg, ite_eq_left_iff.mpr (fun h ↦ absurd ht_mem h)]
    change ((M : ℝ) / T) • (∫ τ in a..b, f τ) - f t = _
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hba_pos.ne', one_smul, h_inv]
  rw [dist_eq_norm, h_avg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hba_pos.le)]
  calc (b - a)⁻¹ * ‖(∫ τ in a..b, f τ) - (b - a) • f t‖
      ≤ (b - a)⁻¹ * ((ε / 2) * (b - a)) := by gcongr
    _ = ε / 2 := by field_simp [hba_pos.ne']
    _ < ε := half_lt_self hε

/-- **Appendix Lemma A.1 (`\label{lem:wkcon}`), strong $L^1$ convergence:** for a bounded
measurable curve `f : ℝ → ℝ^d`, the piecewise constant time averages converge to `f` in
$L^1(0, T; \mathbb{R}^d)$. -/
theorem tendsto_integral_norm_piecewiseTimeAvg_sub {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {T C : ℝ} (hT : 0 < T)
    (hf : Measurable f) (hfC : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, ‖f t - piecewiseTimeAvg f T (N + 1) t‖)
      atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    have h_ne : (ae (volume.restrict (Ioo (0 : ℝ) T))).NeBot := by
      rw [Filter.neBot_iff, ne_eq, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp [hT]
    obtain ⟨t₀, ht₀⟩ := hfC.exists
    exact (norm_nonneg _).trans ht₀
  have hfC_ioc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖f t‖ ≤ C := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hf_int : IntervalIntegrable f volume 0 T := by
    refine ⟨?_, ?_⟩
    · exact IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable C hfC_ioc
    · simp [Ioc_eq_empty (not_lt.2 hT.le)]
  have h_ldt := hf_int.ae_hasDerivAt_integral
  have h_ne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have h_neT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  have h_ae_lim : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Tendsto (fun N ↦ ‖f t - piecewiseTimeAvg f T (N + 1) t‖) atTop (𝓝 0) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ldt, h_ne0, h_neT] with t ht_d ht0 htT ht_ioc
    have ht_ioo : t ∈ Ioo 0 T := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htT⟩
    have hd : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, f τ) (f t) t :=
      ht_d (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht_ioo) 0
        (by rw [uIcc_of_le hT.le]; exact left_mem_Icc.2 hT.le)
    have h_lim := tendsto_piecewiseTimeAvg_of_hasDerivAt hT hf_int ht_ioo hd
    have h_sub : Tendsto (fun N ↦ f t - piecewiseTimeAvg f T (N + 1) t) atTop (𝓝 (f t - f t)) :=
      tendsto_const_nhds.sub h_lim
    rw [sub_self] at h_sub
    simpa only [norm_zero] using h_sub.norm
  have h_ae_bound : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ‖‖f t - piecewiseTimeAvg f T (N + 1) t‖‖ ≤ 2 * C := by
    intro N
    filter_upwards [hfC_ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖f t - piecewiseTimeAvg f T (N + 1) t‖
        ≤ ‖f t‖ + ‖piecewiseTimeAvg f T (N + 1) t‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add ht (norm_piecewiseTimeAvg_le hT (Nat.succ_pos N) hf_int hfC hC t)
      _ = 2 * C := by ring
  have h_meas : ∀ N : ℕ,
      AEStronglyMeasurable (fun t ↦ ‖f t - piecewiseTimeAvg f T (N + 1) t‖)
        (volume.restrict (Ioc 0 T)) :=
    fun N ↦ (hf.sub (measurable_piecewiseTimeAvg T (N + 1))).norm.aestronglyMeasurable
  have h_dom := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C) h_meas
    (integrableOn_const (by simp)) h_ae_bound h_ae_lim
  simp only [integral_zero] at h_dom
  simpa only [intervalIntegral.integral_of_le hT.le] using h_dom

/-- **Appendix Lemma A.1 (`\label{lem:wkcon}`), weak $L^1$ convergence:** for every bounded
measurable test function `φ : ℝ → ℝ^d`, the pairing against `piecewiseTimeAvg f T (N + 1)`
converges to the pairing against `f`. -/
theorem tendsto_weak_piecewiseTimeAvg {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {T C : ℝ} (hT : 0 < T)
    (hf : Measurable f) (hfC : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C)
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ_meas : Measurable φ)
    (hφ_bd : ∃ M, ∀ t, ‖φ t‖ ≤ M) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t))
      atTop (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (f t))) := by
  obtain ⟨M, hM⟩ := hφ_bd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hC : 0 ≤ C := by
    have h_ne : (ae (volume.restrict (Ioo (0 : ℝ) T))).NeBot := by
      rw [Filter.neBot_iff, ne_eq, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp [hT]
    obtain ⟨t₀, ht₀⟩ := hfC.exists
    exact (norm_nonneg _).trans ht₀
  have hfC_ioc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖f t‖ ≤ C := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hf_int : IntervalIntegrable f volume 0 T := by
    refine ⟨IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable C hfC_ioc, ?_⟩
    simp [Ioc_eq_empty (not_lt.2 hT.le)]
  have h_meas_inner {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
      Measurable fun t ↦ inner ℝ (φ t) (g t) :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp (hφ_meas.prodMk hg)
  have h_int_f : IntervalIntegrable (fun t ↦ inner ℝ (φ t) (f t)) volume 0 T := by
    refine ⟨IntegrableOn.of_bound (by simp)
      (h_meas_inner hf).aestronglyMeasurable (M * C) ?_, ?_⟩
    · filter_upwards [hfC_ioc] with t ht
      rw [Real.norm_eq_abs]
      calc |inner ℝ (φ t) (f t)|
          ≤ ‖φ t‖ * ‖f t‖ := abs_real_inner_le_norm _ _
        _ ≤ M * C := mul_le_mul (hM t) ht (norm_nonneg _) hM0
    · simp [Ioc_eq_empty (not_lt.2 hT.le)]
  have h_int_avg (N : ℕ) :
      IntervalIntegrable (fun t ↦ inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t)) volume 0 T := by
    refine ⟨IntegrableOn.of_bound (by simp)
      (h_meas_inner (measurable_piecewiseTimeAvg T (N + 1))).aestronglyMeasurable
      (M * C) ?_, ?_⟩
    · filter_upwards with t
      rw [Real.norm_eq_abs]
      calc |inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t)|
          ≤ ‖φ t‖ * ‖piecewiseTimeAvg f T (N + 1) t‖ := abs_real_inner_le_norm _ _
        _ ≤ M * C := mul_le_mul (hM t)
            (norm_piecewiseTimeAvg_le hT (Nat.succ_pos N) hf_int hfC hC t) (norm_nonneg _) hM0
    · simp [Ioc_eq_empty (not_lt.2 hT.le)]
  have h_upper : Tendsto (fun N ↦ M * ∫ t in (0 : ℝ)..T, ‖f t - piecewiseTimeAvg f T (N + 1) t‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_integral_norm_piecewiseTimeAvg_sub hT hf hfC).const_mul M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h_upper
  rw [← intervalIntegral.integral_sub (h_int_avg N) h_int_f, Real.norm_eq_abs]
  simp_rw [← inner_sub_right]
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    ← integral_const_mul]
  have h_diff_int : Integrable (fun t ↦ inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t - f t))
      (volume.restrict (Ioc 0 T)) := by
    have h1 : Integrable (fun t ↦ inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t) -
        inner ℝ (φ t) (f t)) (volume.restrict (Ioc 0 T)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 ((h_int_avg N).sub h_int_f)
    exact h1.congr (ae_of_all _ fun t ↦ (inner_sub_right _ _ _).symm)
  have h_dom_int : Integrable (fun t ↦ M * ‖f t - piecewiseTimeAvg f T (N + 1) t‖)
      (volume.restrict (Ioc 0 T)) :=
    IntegrableOn.of_bound (by simp)
      (measurable_const.mul
        (hf.sub (measurable_piecewiseTimeAvg T (N + 1))).norm).aestronglyMeasurable
      (M * (2 * C)) (by
        filter_upwards [hfC_ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _))]
        gcongr
        calc ‖f t - piecewiseTimeAvg f T (N + 1) t‖
            ≤ ‖f t‖ + ‖piecewiseTimeAvg f T (N + 1) t‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add ht
              (norm_piecewiseTimeAvg_le hT (Nat.succ_pos N) hf_int hfC hC t)
          _ = 2 * C := by ring)
  calc |∫ t in Ioc 0 T, inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t - f t)|
      = ‖∫ t in Ioc 0 T, inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t - f t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc 0 T, ‖inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t - f t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc 0 T, M * ‖f t - piecewiseTimeAvg f T (N + 1) t‖ := by
        refine integral_mono h_diff_int.norm h_dom_int fun t ↦ ?_
        rw [Real.norm_eq_abs]
        calc |inner ℝ (φ t) (piecewiseTimeAvg f T (N + 1) t - f t)|
            ≤ ‖φ t‖ * ‖piecewiseTimeAvg f T (N + 1) t - f t‖ := abs_real_inner_le_norm _ _
          _ = ‖φ t‖ * ‖f t - piecewiseTimeAvg f T (N + 1) t‖ := by rw [norm_sub_rev]
          _ ≤ M * ‖f t - piecewiseTimeAvg f T (N + 1) t‖ :=
              mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)

/-! ### Lemma 4.7 (`\label{thm:weaapp}`): Rapidly oscillating neural ODE controls -/

/-- Scaling the output weight matrix `A` scales `neuralODEField` linearly for every activation
function `σ`. -/
theorem neuralODEField_smul_left {d : ℕ} (c : ℝ) (σ : ℝ → ℝ)
    (A W : Matrix (Fin d) (Fin d) ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    neuralODEField σ (c • A) W θ x = c • neuralODEField σ A W θ x := by
  ext j
  simp [neuralODEField_def, mulVecEuclidean_apply, Matrix.smul_mulVec, smul_eq_mul]

/-- Rapidly oscillating piecewise constant neural ODE controls on `[0, T]` cycling `N` times
through `(m • A i, W i, θ i)` (`i : Fin m`) on subintervals of length `T / (m * N)`. -/
noncomputable def oscillatingControls {d m : ℕ} (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) : PiecewiseConstantControls d T where
  A t := if t ∈ Icc (0 : ℝ) T then
    (m : ℝ) • A ⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩ else 0
  W t := if t ∈ Icc (0 : ℝ) T then
    W ⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩ else 0
  θ t := if t ∈ Icc (0 : ℝ) T then
    θ ⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩ else 0
  piecewise_A := isPiecewiseConstantOn_uniformGrid
    (fun k ↦ (m : ℝ) • A ⟨k % m, Nat.mod_lt _ hm⟩) hT (Nat.mul_pos hm hN)
  piecewise_W := isPiecewiseConstantOn_uniformGrid
    (fun k ↦ W ⟨k % m, Nat.mod_lt _ hm⟩) hT (Nat.mul_pos hm hN)
  piecewise_θ := isPiecewiseConstantOn_uniformGrid
    (fun k ↦ θ ⟨k % m, Nat.mod_lt _ hm⟩) hT (Nat.mul_pos hm hN)

theorem controlVectorField_oscillatingControls_apply {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let c := oscillatingControls hm A W θ hT N hN
    controlVectorField σ c.A c.W c.θ t x =
      if t ∈ Icc (0 : ℝ) T then
        let i : Fin m := ⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩
        neuralODEField σ ((m : ℝ) • A i) (W i) (θ i) x
      else 0 := by
  dsimp only [controlVectorField_apply, oscillatingControls]
  split_ifs with ht
  · rfl
  · simp

/-- On the `(n * m + i)`-th subinterval `[(n * m + i) * T / (m * N), (n * m + i + 1) * T / (m * N))`
(`n < N`, `i : Fin m`), the vector field induced by `oscillatingControls` equals
`(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x`. -/
theorem controlVectorField_oscillatingControls_eq {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {n : ℕ} (hn : n < N) (i : Fin m) {t : ℝ}
    (ht : t ∈ Ico (((n * m + i.1 : ℕ) : ℝ) * T / ((m * N : ℕ) : ℝ))
      (((n * m + i.1 + 1 : ℕ) : ℝ) * T / ((m * N : ℕ) : ℝ)))
    (x : EuclideanSpace ℝ (Fin d)) :
    let c := oscillatingControls hm A W θ hT N hN
    controlVectorField σ c.A c.W c.θ t x =
      (m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x := by
  have hk_lt : n * m + i.1 < m * N := by
    calc n * m + i.1 < n * m + m := Nat.add_lt_add_left i.2 _
      _ = (n + 1) * m := by ring
      _ ≤ N * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
      _ = m * N := Nat.mul_comm N m
  have ht_mem : t ∈ Icc (0 : ℝ) T :=
    ⟨(uniformGrid_nonneg hT.le (m * N) (n * m + i.1)).trans ht.1,
      ht.2.le.trans (uniformGrid_le_self hT.le (Nat.succ_le_of_lt hk_lt))⟩
  have h_idx : uniformGridIndex T (m * N) t = n * m + i.1 :=
    uniformGridIndex_eq_of_mem_Ico hT (Nat.mul_pos hm hN) hk_lt ht
  have h_fin : (⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩ : Fin m) = i := by
    ext
    simp [h_idx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
  simp only [controlVectorField_apply, oscillatingControls,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht_mem h), h_fin]
  exact neuralODEField_smul_left (m : ℝ) σ (A i) (W i) (θ i) x

/-- Uniform norm bound on `[0, T] × closedBall 0 R` for the oscillating neural ODE vector fields,
independent of `N`. -/
theorem norm_oscillatingControlField_le {d m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hm : 0 < m) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (hN : 0 < N),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        let c := oscillatingControls hm A W θ hT N hN
        ‖controlVectorField σ c.A c.W c.θ t x‖ ≤ B := by
  have h_cont_mul (M : Matrix (Fin d) (Fin d) ℝ) :
      Continuous (mulVecEuclidean M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (M *ᵥ x.ofLp))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert l S hl ih =>
      simp_rw [Finset.sum_insert hl]
      exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l)).add ih
  have h_cont_coord :
      Continuous (coordMap σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun j ↦ σ (x.ofLp j)))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    exact hσ.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
  have h_cont_field (i : Fin m) :
      Continuous fun x ↦ (m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x := by
    have h1 : Continuous fun x ↦ mulVecEuclidean (W i) x + θ i :=
      (h_cont_mul (W i)).add continuous_const
    have h2 : Continuous fun x ↦ neuralODEField σ (A i) (W i) (θ i) x :=
      (h_cont_mul (A i)).comp (h_cont_coord.comp h1)
    exact h2.const_smul (m : ℝ)
  have h_piece_bound (i : Fin m) :
      ∃ Bi : ℝ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖ ≤ Bi := by
    obtain ⟨Bi, hBi⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
        (h_cont_field i).norm.continuousOn
    refine ⟨Bi, fun x hx ↦ ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hBi x hx
  choose Bi hBi using h_piece_bound
  refine ⟨∑ i : Fin m, |Bi i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun N hN t ht x hx ↦ ?_⟩
  set i : Fin m := ⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩
  simp only [controlVectorField_apply, oscillatingControls,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  rw [neuralODEField_smul_left]
  calc ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖
      ≤ Bi i := hBi i x hx
    _ ≤ |Bi i| := le_abs_self _
    _ ≤ ∑ j : Fin m, |Bi j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (Bi j)) (Finset.mem_univ i)

private noncomputable def oscField {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let c := oscillatingControls hm A W θ hT N hN
  controlVectorField σ c.A c.W c.θ t x

private lemma measurable_oscField {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun t ↦ oscField σ hm A W θ hT N hN t x := by
  let modFin : ℕ → Fin m := fun k ↦ ⟨k % m, Nat.mod_lt _ hm⟩
  let val : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ neuralODEField σ ((m : ℝ) • A i) (W i) (θ i) x
  have h_eq : (fun t ↦ oscField σ hm A W θ hT N hN t x) = fun t ↦
      if t ∈ Icc (0 : ℝ) T then val (modFin (uniformGridIndex T (m * N) t))
      else neuralODEField σ 0 0 0 x := by
    ext t
    simp only [oscField, controlVectorField_apply, oscillatingControls, val, modFin]
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
  rw [h_eq]
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact ((measurable_of_countable val).comp (measurable_of_countable modFin)).comp
    (measurable_uniformGridIndex T (m * N))

private lemma norm_oscField_le_const {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖oscField σ hm A W θ hT N hN t x‖ ≤
      ∑ i : Fin m, ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖ := by
  set i : Fin m := ⟨uniformGridIndex T (m * N) t % m, Nat.mod_lt _ hm⟩
  have h_eq : oscField σ hm A W θ hT N hN t x =
      (m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x := by
    simp only [oscField, controlVectorField_apply, oscillatingControls,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    exact neuralODEField_smul_left (m : ℝ) σ (A i) (W i) (θ i) x
  rw [h_eq]
  exact Finset.single_le_sum
    (fun j _ ↦ norm_nonneg ((m : ℝ) • neuralODEField σ (A j) (W j) (θ j) x))
    (Finset.mem_univ i)

private lemma intervalIntegrable_oscField {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ oscField σ hm A W θ hT N hN t x) volume a b := by
  set B := ∑ i : Fin m, ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖
  refine ⟨IntegrableOn.of_bound (by simp)
    (measurable_oscField σ hm A W θ hT N hN x).aestronglyMeasurable B ?_, ?_⟩
  · filter_upwards with t
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · exact norm_oscField_le_const σ hm A W θ hT N hN ht x
    · have h0 : oscField σ hm A W θ hT N hN t x = neuralODEField σ 0 0 0 x := by
        simp only [oscField, controlVectorField_apply, oscillatingControls]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
      have h0' : neuralODEField σ 0 0 0 x = 0 := by
        simp
      rw [h0, h0', norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  · simp [Ioc_eq_empty (not_lt.2 hab)]

private lemma integral_oscField_period {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : n < N)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ t in (uniformGrid T N n)..(uniformGrid T N (n + 1)),
      oscField σ hm A W θ hT N hN t x) =
      (T / (N : ℝ)) • ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x := by
  set g : ℕ → ℝ := fun k ↦ uniformGrid T (m * N) (n * m + k)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hg0 : g 0 = uniformGrid T N n := by
    simp only [g, add_zero, uniformGrid]
    push_cast
    field_simp
  have hgm : g m = uniformGrid T N (n + 1) := by
    simp only [g, uniformGrid]
    push_cast
    field_simp
  have hg_mono (k : ℕ) : g k ≤ g (k + 1) :=
    uniformGrid_mono hT.le (m * N) (Nat.le_succ _)
  have h_sum := intervalIntegral.sum_integral_adjacent_intervals (a := g) (n := m)
    (f := fun t ↦ oscField σ hm A W θ hT N hN t x)
    (fun k _ ↦ intervalIntegrable_oscField σ hm A W θ hT N hN x (hg_mono k))
  rw [hg0, hgm] at h_sum
  rw [← h_sum, ← Fin.sum_univ_eq_sum_range]
  have h_piece (i : Fin m) :
      (∫ t in (g i.1)..(g (i.1 + 1)), oscField σ hm A W θ hT N hN t x) =
        (T / (N : ℝ)) • neuralODEField σ (A i) (W i) (θ i) x := by
    have h_ae : ∀ᵐ t ∂volume.restrict (Ioc (g i.1) (g (i.1 + 1))),
        oscField σ hm A W θ hT N hN t x =
          (m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x := by
      have h_ioo : ∀ᵐ t ∂volume.restrict (Ioo (g i.1) (g (i.1 + 1))),
          oscField σ hm A W θ hT N hN t x =
            (m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with t ht
        exact controlVectorField_oscillatingControls_eq σ hm A W θ hT hN hn i
          ⟨ht.1.le, ht.2⟩ x
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [intervalIntegral.integral_of_le (hg_mono i.1), integral_congr_ae h_ae, integral_const,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hg_mono i.1))]
    have h_len : g (i.1 + 1) - g i.1 = T / ((m * N : ℕ) : ℝ) := by
      simpa [g, Nat.add_assoc] using uniformGrid_succ_sub (T := T) (M := m * N) (n * m + i.1)
    rw [h_len, smul_smul]
    congr 1
    push_cast
    field_simp
  simp_rw [h_piece, ← Finset.smul_sum]

private lemma tendsto_integral_oscField_subinterval {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Tendsto (fun N ↦ ∫ t in a..b, oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x)
      atTop (𝓝 ((b - a) • ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x)) := by
  set Q_inf := ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x
  set B := ∑ i : Fin m, ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖
  have hQ_inf_le : ‖Q_inf‖ ≤ B := by
    calc ‖Q_inf‖ ≤ ∑ i : Fin m, ‖neuralODEField σ (A i) (W i) (θ i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (m : ℝ) * ‖neuralODEField σ (A i) (W i) (θ i) x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [norm_nonneg (neuralODEField σ (A i) (W i) (θ i) x)]
      _ = B := by
          simp_rw [B, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))]
  have h_short (M : ℕ) (hM : 0 < M) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T)
      (h_len : v - u ≤ T / (M : ℝ)) :
      ‖(∫ t in u..v, oscField σ hm A W θ hT M hM t x) - (v - u) • Q_inf‖ ≤
        2 * B * (T / (M : ℝ)) := by
    have h_int_uv : ‖∫ t in u..v, oscField σ hm A W θ hT M hM t x‖ ≤ B * (v - u) := by
      rw [intervalIntegral.integral_of_le huv]
      calc ‖∫ t in Ioc u v, oscField σ hm A W θ hT M hM t x‖
          ≤ ∫ _t in Ioc u v, B := by
            refine norm_integral_le_of_norm_le (integrableOn_const (by simp)) ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            filter_upwards with t ht
            exact norm_oscField_le_const σ hm A W θ hT M hM ⟨hu.trans ht.1.le, ht.2.trans hv⟩ x
        _ = B * (v - u) := by
            rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.2 huv), smul_eq_mul, mul_comm]
    calc ‖(∫ t in u..v, oscField σ hm A W θ hT M hM t x) - (v - u) • Q_inf‖
        ≤ ‖∫ t in u..v, oscField σ hm A W θ hT M hM t x‖ + ‖(v - u) • Q_inf‖ := norm_sub_le _ _
      _ ≤ B * (v - u) + (v - u) * B := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 huv)]
          exact mul_le_mul_of_nonneg_left hQ_inf_le (sub_nonneg.2 huv)
      _ = 2 * B * (v - u) := by ring
      _ ≤ 2 * B * (T / (M : ℝ)) := by
          have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          gcongr
  have h_bound (N : ℕ) :
      ‖(∫ t in a..b, oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x) - (b - a) • Q_inf‖ ≤
        4 * B * (T / ((N + 1 : ℕ) : ℝ)) := by
    set M := N + 1
    have hM : 0 < M := Nat.succ_pos N
    set p := uniformGridIndex T M a
    set q := uniformGridIndex T M b
    have hp_lt : p < M := uniformGridIndex_lt hM T a
    have hq_lt : q < M := uniformGridIndex_lt hM T b
    have hpa : uniformGrid T M p ≤ a := uniformGrid_index_le hT hM ha (hab.trans hb)
    have hap1 : a ≤ uniformGrid T M (p + 1) := le_uniformGrid_index_succ hT hM (hab.trans hb)
    have hqb : uniformGrid T M q ≤ b := uniformGrid_index_le hT hM (ha.trans hab) hb
    have hbq1 : b ≤ uniformGrid T M (q + 1) := le_uniformGrid_index_succ hT hM hb
    have hpq : p ≤ q := by
      by_contra h_not
      have hqp : q + 1 ≤ p := Nat.succ_le_of_lt (not_le.1 h_not)
      have h1 : b ≤ uniformGrid T M p :=
        hbq1.trans (uniformGrid_mono hT.le M hqp)
      rcases lt_or_eq_of_le (h1.trans hpa) with hlt | heq
      · exact not_lt.2 hab hlt
      · have hab_eq : a = b := le_antisymm hab (heq ▸ le_rfl)
        have hp_eq_q : p = q := by simp [p, q, hab_eq]
        omega
    rcases eq_or_lt_of_le hpq with hp_eq | hp_lt_q
    · have h_len : b - a ≤ T / (M : ℝ) := by
        calc b - a ≤ uniformGrid T M (p + 1) - uniformGrid T M p := by
              have : b ≤ uniformGrid T M (p + 1) := by simpa [hp_eq] using hbq1
              linarith
          _ = T / (M : ℝ) := uniformGrid_succ_sub p
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hTM0 : 0 ≤ T / (M : ℝ) := by positivity
      calc ‖(∫ t in a..b, oscField σ hm A W θ hT M hM t x) - (b - a) • Q_inf‖
          ≤ 2 * B * (T / (M : ℝ)) := h_short M hM ha hab hb h_len
        _ ≤ 4 * B * (T / (M : ℝ)) := by nlinarith
    · have hp1_le_q : p + 1 ≤ q := Nat.succ_le_of_lt hp_lt_q
      set u := uniformGrid T M (p + 1)
      set v := uniformGrid T M q
      have huv : u ≤ v := uniformGrid_mono hT.le M hp1_le_q
      have huT : u ≤ T := uniformGrid_le_self hT.le (Nat.succ_le_of_lt hp_lt)
      have hvT : v ≤ T := uniformGrid_le_self hT.le hq_lt.le
      have h_split1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_oscField σ hm A W θ hT M hM x hap1)
        (intervalIntegrable_oscField σ hm A W θ hT M hM x huv)
      have h_split2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_oscField σ hm A W θ hT M hM x (hap1.trans huv))
        (intervalIntegrable_oscField σ hm A W θ hT M hM x hqb)
      have h_mid : (∫ t in u..v, oscField σ hm A W θ hT M hM t x) = (v - u) • Q_inf := by
        have h_adj := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := uniformGrid T M)
          (f := fun t ↦ oscField σ hm A W θ hT M hM t x) hp1_le_q
          (fun k _ ↦ intervalIntegrable_oscField σ hm A W θ hT M hM x
            (uniformGrid_mono hT.le M (Nat.le_succ k)))
        rw [← h_adj]
        have h_term (k : ℕ) (hk : k ∈ Finset.Ico (p + 1) q) :
            (∫ t in (uniformGrid T M k)..(uniformGrid T M (k + 1)),
              oscField σ hm A W θ hT M hM t x) = (T / (M : ℝ)) • Q_inf :=
          integral_oscField_period σ hm A W θ hT hM
            (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 hq_lt.le) x
        rw [Finset.sum_congr rfl h_term, Finset.sum_const, Nat.card_Ico,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        congr 1
        simp only [u, v, uniformGrid, Nat.cast_sub hp1_le_q]
        push_cast
        ring
      have h_decomp : (∫ t in a..b, oscField σ hm A W θ hT M hM t x) - (b - a) • Q_inf =
          ((∫ t in a..u, oscField σ hm A W θ hT M hM t x) - (u - a) • Q_inf) +
          ((∫ t in v..b, oscField σ hm A W θ hT M hM t x) - (b - v) • Q_inf) := by
        rw [← h_split2, ← h_split1, h_mid]
        have h_ba_eq : (b - a) • Q_inf =
            (u - a) • Q_inf + (v - u) • Q_inf + (b - v) • Q_inf := by
          rw [← add_smul, ← add_smul]
          congr 1
          ring
        rw [h_ba_eq]
        abel
      have h_len1 : u - a ≤ T / (M : ℝ) := by
        calc u - a ≤ uniformGrid T M (p + 1) - uniformGrid T M p := by linarith
          _ = T / (M : ℝ) := uniformGrid_succ_sub p
      have h_len2 : b - v ≤ T / (M : ℝ) := by
        calc b - v ≤ uniformGrid T M (q + 1) - uniformGrid T M q := by linarith
          _ = T / (M : ℝ) := uniformGrid_succ_sub q
      rw [h_decomp]
      calc ‖((∫ t in a..u, oscField σ hm A W θ hT M hM t x) - (u - a) • Q_inf) +
              ((∫ t in v..b, oscField σ hm A W θ hT M hM t x) - (b - v) • Q_inf)‖
          ≤ ‖(∫ t in a..u, oscField σ hm A W θ hT M hM t x) - (u - a) • Q_inf‖ +
            ‖(∫ t in v..b, oscField σ hm A W θ hT M hM t x) - (b - v) • Q_inf‖ :=
              norm_add_le _ _
        _ ≤ 2 * B * (T / (M : ℝ)) + 2 * B * (T / (M : ℝ)) :=
            add_le_add (h_short M hM ha hap1 huT h_len1)
              (h_short M hM (ha.trans (hap1.trans huv)) hqb hb h_len2)
        _ = 4 * B * (T / (M : ℝ)) := by ring
  have h_lim_zero : Tendsto (fun N : ℕ ↦ 4 * B * (T / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ ↦ T / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using h2.const_mul (4 * B)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) h_bound h_lim_zero

private lemma tendsto_weak_oscField_indicator {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T,
      inner ℝ (Set.indicator (Ico a b) (fun _ ↦ v) t)
        (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        inner ℝ (Set.indicator (Ico a b) (fun _ ↦ v) t)
          (∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x))) := by
  set Q_inf := ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x
  have h_id (g : ℝ → EuclideanSpace ℝ (Fin d)) (hg : IntervalIntegrable g volume a b) :
      (∫ t in (0 : ℝ)..T, inner ℝ (Set.indicator (Ico a b) (fun _ ↦ v) t) (g t)) =
        inner ℝ v (∫ t in a..b, g t) := by
    have h_ind : (fun t ↦ inner ℝ (Set.indicator (Ico a b) (fun _ ↦ v) t) (g t)) =
        Set.indicator (Ico a b) (fun t ↦ inner ℝ v (g t)) := by
      ext t
      by_cases ht : t ∈ Ico a b <;> simp [ht]
    rw [h_ind, intervalIntegral.integral_of_le hT.le]
    have h_ae_ind : Set.indicator (Ico a b) (fun t ↦ inner ℝ v (g t)) =ᵐ[volume.restrict (Ioc 0 T)]
        Set.indicator (Ioc a b) (fun t ↦ inner ℝ v (g t)) :=
      ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc)
    rw [integral_congr_ae h_ae_ind, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hb),
      ← intervalIntegral.integral_of_le hab]
    exact (innerSL ℝ v).intervalIntegral_comp_comm hg
  have h_lhs (N : ℕ) :
      (∫ t in (0 : ℝ)..T, inner ℝ (Set.indicator (Ico a b) (fun _ ↦ v) t)
        (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x)) =
      inner ℝ v (∫ t in a..b, oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x) :=
    h_id _ (intervalIntegrable_oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) x hab)
  have h_rhs :
      (∫ t in (0 : ℝ)..T, inner ℝ (Set.indicator (Ico a b) (fun _ ↦ v) t) Q_inf) =
      inner ℝ v ((b - a) • Q_inf) := by
    rw [h_id (fun _ ↦ Q_inf) intervalIntegrable_const]
    simp [intervalIntegral.integral_const]
  simp_rw [h_lhs]
  rw [h_rhs]
  exact ((innerSL ℝ v).continuous.tendsto _).comp
    (tendsto_integral_oscField_subinterval σ hm A W θ hT x ha hab hb)

/-- Uniform grid step function on `[0, T]` taking value `v k` on `[k T / K, (k + 1) T / K)`. -/
private noncomputable def uniformStepFunc {d : ℕ} (T : ℝ) (K : ℕ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin K, Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
    (fun _ ↦ v k) t

private lemma measurable_uniformStepFunc {d : ℕ} (T : ℝ) (K : ℕ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    Measurable (uniformStepFunc T K v) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

private lemma tendsto_weak_oscField_stepFunc {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d))
    (K : ℕ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T,
      inner ℝ (uniformStepFunc T K v t)
        (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        inner ℝ (uniformStepFunc T K v t)
          (∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x))) := by
  set Q_inf := ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x
  have h_meas_ind (k : Fin K) :
      Measurable (Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
        (fun _ ↦ v k)) :=
    measurable_const.indicator measurableSet_Ico
  have h_int_sum (F : Fin K → ℝ → ℝ)
      (hF : ∀ k : Fin K, Integrable (F k) (volume.restrict (Ioc 0 T))) :
      (∫ t in Ioc 0 T, ∑ k : Fin K, F k t) = ∑ k : Fin K, ∫ t in Ioc 0 T, F k t := by
    suffices h_gen : ∀ S : Finset (Fin K),
        Integrable (fun t ↦ ∑ k ∈ S, F k t) (volume.restrict (Ioc 0 T)) ∧
        (∫ t in Ioc 0 T, ∑ k ∈ S, F k t) = ∑ k ∈ S, ∫ t in Ioc 0 T, F k t from
      (h_gen Finset.univ).2
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S' hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact ⟨(hF k).add ih.1, by rw [integral_add (hF k) ih.1, ih.2]⟩
  have h_lhs (N : ℕ) :
      (∫ t in (0 : ℝ)..T, inner ℝ (uniformStepFunc T K v t)
        (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x)) =
      ∑ k : Fin K, ∫ t in (0 : ℝ)..T,
        inner ℝ (Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
          (fun _ ↦ v k) t) (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x) := by
    simp_rw [uniformStepFunc, sum_inner, intervalIntegral.integral_of_le hT.le]
    refine h_int_sum _ fun k ↦ ?_
    refine IntegrableOn.of_bound (by simp)
      (((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((h_meas_ind k).prodMk (measurable_oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) x))
        ).aestronglyMeasurable)
      (‖v k‖ * ∑ i : Fin m, ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    calc |inner ℝ (Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
            (fun _ ↦ v k) t) (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x)|
        ≤ ‖Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
            (fun _ ↦ v k) t‖ *
          ‖oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v k‖ * ∑ i : Fin m, ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖ := by
          gcongr
          · exact norm_indicator_le_norm_self _ _
          · exact norm_oscField_le_const σ hm A W θ hT (N + 1) (Nat.succ_pos N)
              (Ioc_subset_Icc_self ht) x
  have h_rhs :
      (∫ t in (0 : ℝ)..T, inner ℝ (uniformStepFunc T K v t) Q_inf) =
      ∑ k : Fin K, ∫ t in (0 : ℝ)..T,
        inner ℝ (Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
          (fun _ ↦ v k) t) Q_inf := by
    simp_rw [uniformStepFunc, sum_inner, intervalIntegral.integral_of_le hT.le]
    refine h_int_sum _ fun k ↦ ?_
    refine IntegrableOn.of_bound (by simp)
      (((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((h_meas_ind k).prodMk measurable_const)).aestronglyMeasurable)
      (‖v k‖ * ‖Q_inf‖) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    calc |inner ℝ (Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
            (fun _ ↦ v k) t) Q_inf|
        ≤ ‖Set.indicator (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
            (fun _ ↦ v k) t‖ * ‖Q_inf‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v k‖ * ‖Q_inf‖ := by gcongr; exact norm_indicator_le_norm_self _ _
  simp_rw [h_lhs]
  rw [h_rhs]
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (tendsto_weak_oscField_indicator σ hm A W θ hT x
      (uniformGrid_nonneg hT.le K k.1) (uniformGrid_mono hT.le K (Nat.le_succ k.1))
      (uniformGrid_le_self hT.le (Nat.succ_le_of_lt k.2)) (v k)).add ih

/-- **Lemma 4.7 (`\label{thm:weaapp}`):** for every `x ∈ ℝ^d` and every bounded measurable test
function `φ : ℝ → ℝ^d`, the rapidly oscillating neural ODE vector fields converge weakly in
$L^1(0, T; \mathbb{R}^d)$ to $\sum_{i=1}^m A_i \Sigma(W_i x + \theta_i)$. -/
theorem tendsto_weak_oscillatingControlField {d m : ℕ} (σ : ℝ → ℝ) (hm : 0 < m)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d))
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ_meas : Measurable φ)
    (hφ_bd : ∃ M, ∀ t, ‖φ t‖ ≤ M) :
    Tendsto (fun N ↦
      let c := oscillatingControls hm A W θ hT (N + 1) (Nat.succ_pos N)
      ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (controlVectorField σ c.A c.W c.θ t x))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        inner ℝ (φ t) (∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x))) := by
  obtain ⟨M₀, hM₀⟩ := hφ_bd
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  set Q_inf := ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x
  set B := ∑ i : Fin m, ‖(m : ℝ) • neuralODEField σ (A i) (W i) (θ i) x‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hQ_inf_le : ‖Q_inf‖ ≤ B := by
    calc ‖Q_inf‖ ≤ ∑ i : Fin m, ‖neuralODEField σ (A i) (W i) (θ i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (m : ℝ) * ‖neuralODEField σ (A i) (W i) (θ i) x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [norm_nonneg (neuralODEField σ (A i) (W i) (θ i) x)]
      _ = B := by
          simp_rw [B, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))]
  have hφ_int : IntegrableOn φ (Ioc 0 T) volume :=
    IntegrableOn.of_bound (by simp) hφ_meas.aestronglyMeasurable M₀ (ae_of_all _ hM₀)
  change Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T,
    inner ℝ (φ t) (oscField σ hm A W θ hT (N + 1) (Nat.succ_pos N) t x)) atTop
    (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (φ t) Q_inf))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (4 * (B + 1))
  have hη : 0 < η := by positivity
  obtain ⟨g, _, hg_l1, hg_cont, _⟩ :=
    hφ_int.exists_hasCompactSupport_integral_sub_le (half_pos hη)
  obtain ⟨δ, hδ, hg_uc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hg_cont.continuousOn)
    (η / (2 * T)) (by positivity)
  set K : ℕ := ⌊T / δ⌋₊ + 1
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_step : T / (K : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : T / δ < (K : ℝ) := by push_cast [K]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at h1
    linarith
  set s : ℝ → EuclideanSpace ℝ (Fin d) :=
    uniformStepFunc T K (fun k : Fin K ↦ g (uniformGrid T K k.1))
  have hs_meas : Measurable s := measurable_uniformStepFunc T K _
  have hs_approx : ∀ t ∈ Ioo (0 : ℝ) T, ‖g t - s t‖ ≤ η / (2 * T) := by
    intro t ht
    have htT : t < T := ht.2
    set k : Fin K := ⟨uniformGridIndex T K t, uniformGridIndex_lt hK T t⟩
    have h_eq : s t = g (uniformGrid T K k.1) := by
      simp only [s, uniformStepFunc]
      rw [Finset.sum_eq_single k]
      · have h_lt_succ : t < uniformGrid T K (k.1 + 1) := by
          by_cases h_top : k.1 + 1 = K
          · rw [h_top, uniformGrid_self hK]
            exact ht.2
          · have hk_lt : k.1 < K - 1 := by have := k.2; omega
            have hfl_eq : ⌊(K : ℝ) * t / T⌋₊ = k.1 := by
              have hdef : k.1 = min (K - 1) ⌊(K : ℝ) * t / T⌋₊ := by
                simp only [k, uniformGridIndex, ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]
              omega
            have hfl_lt : (K : ℝ) * t / T < ((k.1 + 1 : ℕ) : ℝ) := by
              rw [← hfl_eq]; push_cast; exact Nat.lt_floor_add_one _
            calc t = ((K : ℝ) * t / T) * (T / (K : ℝ)) := by
                  have hK0 : (K : ℝ) ≠ 0 := by positivity
                  field_simp [hT.ne', hK0]
              _ < ((k.1 + 1 : ℕ) : ℝ) * (T / (K : ℝ)) := by gcongr
              _ = uniformGrid T K (k.1 + 1) := by unfold uniformGrid; ring
        have h_mem : t ∈ Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)) :=
          ⟨uniformGrid_index_le hT hK ht.1.le htT.le, h_lt_succ⟩
        simp [h_mem]
      · intro j _ hjk
        have h_nmem : t ∉ Ico (uniformGrid T K j.1) (uniformGrid T K (j.1 + 1)) := by
          intro hj
          have := uniformGridIndex_eq_of_mem_Ico hT hK j.2 hj
          exact hjk (Fin.ext this.symm)
        simp [h_nmem]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h_eq, ← dist_eq_norm]
    refine (hg_uc t (Ioo_subset_Icc_self ht) (uniformGrid T K k.1)
      ⟨uniformGrid_nonneg hT.le K k.1, uniformGrid_le_self hT.le k.2.le⟩ ?_).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (uniformGrid_index_le hT hK ht.1.le htT.le))]
    calc t - uniformGrid T K k.1
        ≤ uniformGrid T K (k.1 + 1) - uniformGrid T K k.1 := by
          linarith [le_uniformGrid_index_succ hT hK htT.le]
      _ = T / (K : ℝ) := uniformGrid_succ_sub k.1
      _ < δ := hK_step
  have hs_l1 : (∫ t in Ioc 0 T, ‖φ t - s t‖) ≤ η := by
    have h_ae_gs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖g t - s t‖ ≤ η / (2 * T) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ hs_approx
    have h_int2 : Integrable (fun t ↦ ‖g t - s t‖) (volume.restrict (Ioc 0 T)) :=
      IntegrableOn.of_bound (by simp)
        (hg_cont.aestronglyMeasurable.sub hs_meas.aestronglyMeasurable).norm
        (η / (2 * T)) (by
          filter_upwards [h_ae_gs] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact ht)
    have h_gs : (∫ t in Ioc 0 T, ‖g t - s t‖) ≤ η / 2 := by
      calc (∫ t in Ioc 0 T, ‖g t - s t‖)
          ≤ ∫ _t in Ioc 0 T, (η / (2 * T)) :=
            integral_mono_ae h_int2 (integrableOn_const (by simp)) h_ae_gs
        _ = (η / (2 * T)) * T := by
            simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT.le, mul_comm]
        _ = η / 2 := by field_simp [hT.ne']
    have h_int1 : Integrable (fun t ↦ ‖φ t - g t‖) (volume.restrict (Ioc 0 T)) :=
      (hφ_int.sub (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).norm
    have h_int12 : Integrable (fun t ↦ ‖φ t - s t‖) (volume.restrict (Ioc 0 T)) :=
      IntegrableOn.of_bound (by simp)
        (hφ_int.aestronglyMeasurable.sub hs_meas.aestronglyMeasurable).norm
        (M₀ + ∑ k : Fin K, ‖g (uniformGrid T K k.1)‖) (by
          filter_upwards with t
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          calc ‖φ t - s t‖ ≤ ‖φ t‖ + ‖s t‖ := norm_sub_le _ _
            _ ≤ M₀ + ∑ k : Fin K, ‖g (uniformGrid T K k.1)‖ := by
                gcongr
                · exact hM₀ t
                · calc ‖s t‖ ≤ ∑ k : Fin K, ‖Set.indicator
                        (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
                        (fun _ ↦ g (uniformGrid T K k.1)) t‖ := norm_sum_le _ _
                    _ ≤ ∑ k : Fin K, ‖g (uniformGrid T K k.1)‖ :=
                        Finset.sum_le_sum fun k _ ↦ norm_indicator_le_norm_self _ _)
    calc (∫ t in Ioc 0 T, ‖φ t - s t‖)
        ≤ ∫ t in Ioc 0 T, (‖φ t - g t‖ + ‖g t - s t‖) :=
          integral_mono h_int12 (h_int1.add h_int2) fun t ↦
            norm_sub_le_norm_sub_add_norm_sub (φ t) (g t) (s t)
      _ = (∫ t in Ioc 0 T, ‖φ t - g t‖) + (∫ t in Ioc 0 T, ‖g t - s t‖) :=
          integral_add h_int1 h_int2
      _ ≤ η / 2 + η / 2 := add_le_add hg_l1 h_gs
      _ = η := add_halves η
  have h_step_lim := tendsto_weak_oscField_stepFunc σ hm A W θ hT x K
    (fun k : Fin K ↦ g (uniformGrid T K k.1))
  rw [Metric.tendsto_atTop] at h_step_lim
  obtain ⟨N₀, hN₀⟩ := h_step_lim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set M := N + 1
  have hM : 0 < M := Nat.succ_pos N
  have h_int_pair (ψ : ℝ → EuclideanSpace ℝ (Fin d)) (hψ_m : Measurable ψ)
      (hψ_b : ∃ Cψ, ∀ t, ‖ψ t‖ ≤ Cψ) :
      IntervalIntegrable (fun t ↦ inner ℝ (ψ t) (oscField σ hm A W θ hT M hM t x)) volume 0 T ∧
      IntervalIntegrable (fun t ↦ inner ℝ (ψ t) Q_inf) volume 0 T := by
    obtain ⟨Cψ, hCψ⟩ := hψ_b
    have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
    refine ⟨⟨IntegrableOn.of_bound (by simp)
        (((continuous_inner (𝕜 := ℝ)).measurable.comp
          (hψ_m.prodMk (measurable_oscField σ hm A W θ hT M hM x))).aestronglyMeasurable)
        (Cψ * B) ?_,
        by simp [Ioc_eq_empty (not_lt.2 hT.le)]⟩,
      ⟨IntegrableOn.of_bound (by simp)
        (((continuous_inner (𝕜 := ℝ)).measurable.comp
          (hψ_m.prodMk measurable_const)).aestronglyMeasurable)
        (Cψ * B) ?_, by simp [Ioc_eq_empty (not_lt.2 hT.le)]⟩⟩
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ht
      rw [Real.norm_eq_abs]
      calc |inner ℝ (ψ t) (oscField σ hm A W θ hT M hM t x)|
          ≤ ‖ψ t‖ * ‖oscField σ hm A W θ hT M hM t x‖ := abs_real_inner_le_norm _ _
        _ ≤ Cψ * B := mul_le_mul (hCψ t)
            (norm_oscField_le_const σ hm A W θ hT M hM (Ioc_subset_Icc_self ht) x)
            (norm_nonneg _) hCψ0
    · filter_upwards with t
      rw [Real.norm_eq_abs]
      calc |inner ℝ (ψ t) Q_inf| ≤ ‖ψ t‖ * ‖Q_inf‖ := abs_real_inner_le_norm _ _
        _ ≤ Cψ * B := mul_le_mul (hCψ t) hQ_inf_le (norm_nonneg _) hCψ0
  have hs_bd : ∃ Cs, ∀ t, ‖s t‖ ≤ Cs := by
    refine ⟨∑ k : Fin K, ‖g (uniformGrid T K k.1)‖, fun t ↦ ?_⟩
    calc ‖s t‖ ≤ ∑ k : Fin K, ‖Set.indicator
            (Ico (uniformGrid T K k.1) (uniformGrid T K (k.1 + 1)))
            (fun _ ↦ g (uniformGrid T K k.1)) t‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin K, ‖g (uniformGrid T K k.1)‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_indicator_le_norm_self _ _
  obtain ⟨Cs, hCs⟩ := hs_bd
  obtain ⟨hφQ, hφQ0⟩ := h_int_pair φ hφ_meas ⟨M₀, hM₀⟩
  obtain ⟨hsQ, hsQ0⟩ := h_int_pair s hs_meas ⟨Cs, hCs⟩
  have h_err_bound :
      ‖((∫ t in (0 : ℝ)..T, inner ℝ (φ t) (oscField σ hm A W θ hT M hM t x)) -
        (∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x))) -
       ((∫ t in (0 : ℝ)..T, inner ℝ (φ t) Q_inf) -
        (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf))‖ ≤ 2 * B * η := by
    rw [← intervalIntegral.integral_sub hφQ hsQ, ← intervalIntegral.integral_sub hφQ0 hsQ0,
      ← intervalIntegral.integral_sub (hφQ.sub hsQ) (hφQ0.sub hsQ0), Real.norm_eq_abs]
    simp_rw [← inner_sub_left, ← inner_sub_right]
    rw [intervalIntegral.integral_of_le hT.le]
    have h_diff_int :
        Integrable (fun t ↦ inner ℝ (φ t - s t) (oscField σ hm A W θ hT M hM t x - Q_inf))
          (volume.restrict (Ioc 0 T)) := by
      have h1 : Integrable (fun t ↦
          (inner ℝ (φ t) (oscField σ hm A W θ hT M hM t x) -
            inner ℝ (s t) (oscField σ hm A W θ hT M hM t x)) -
          (inner ℝ (φ t) Q_inf - inner ℝ (s t) Q_inf))
          (volume.restrict (Ioc 0 T)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
          ((hφQ.sub hsQ).sub (hφQ0.sub hsQ0))
      simpa only [inner_sub_left, inner_sub_right] using h1
    have h_dom_int : Integrable (fun t ↦ 2 * B * ‖φ t - s t‖) (volume.restrict (Ioc 0 T)) :=
      ((hφ_int.sub (IntegrableOn.of_bound (by simp) hs_meas.aestronglyMeasurable Cs
        (ae_of_all _ hCs))).norm).const_mul (2 * B)
    calc |∫ t in Ioc 0 T, inner ℝ (φ t - s t) (oscField σ hm A W θ hT M hM t x - Q_inf)|
        = ‖∫ t in Ioc 0 T, inner ℝ (φ t - s t) (oscField σ hm A W θ hT M hM t x - Q_inf)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioc 0 T, ‖inner ℝ (φ t - s t) (oscField σ hm A W θ hT M hM t x - Q_inf)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 T, 2 * B * ‖φ t - s t‖ := by
          refine integral_mono h_diff_int.norm h_dom_int fun t ↦ ?_
          rw [Real.norm_eq_abs]
          have h_osc_t : ‖oscField σ hm A W θ hT M hM t x‖ ≤ B := by
            by_cases ht : t ∈ Icc (0 : ℝ) T
            · exact norm_oscField_le_const σ hm A W θ hT M hM ht x
            · have h0 : oscField σ hm A W θ hT M hM t x = neuralODEField σ 0 0 0 x := by
                simp only [oscField, controlVectorField_apply, oscillatingControls]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
              have h0' : neuralODEField σ 0 0 0 x = 0 := by
                simp
              rw [h0, h0', norm_zero]
              exact hB0
          calc |inner ℝ (φ t - s t) (oscField σ hm A W θ hT M hM t x - Q_inf)|
              ≤ ‖φ t - s t‖ * ‖oscField σ hm A W θ hT M hM t x - Q_inf‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖φ t - s t‖ * (2 * B) := by
                gcongr
                calc ‖oscField σ hm A W θ hT M hM t x - Q_inf‖
                    ≤ ‖oscField σ hm A W θ hT M hM t x‖ + ‖Q_inf‖ := norm_sub_le _ _
                  _ ≤ B + B := add_le_add h_osc_t hQ_inf_le
                  _ = 2 * B := by ring
            _ = 2 * B * ‖φ t - s t‖ := mul_comm _ _
      _ = 2 * B * (∫ t in Ioc 0 T, ‖φ t - s t‖) := integral_const_mul _ _
      _ ≤ 2 * B * η := by gcongr
  have h_err_lt : 2 * B * η < ε / 2 := by
    have hB1 : 0 < B + 1 := by linarith
    have h1 : 2 * B / (4 * (B + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc 2 * B * η
        = (2 * B / (4 * (B + 1))) * ε := by simp only [η]; ring
      _ < (1 / 2) * ε := mul_lt_mul_of_pos_right h1 hε
      _ = ε / 2 := by ring
  rw [dist_eq_norm]
  have h_tri :
      (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (oscField σ hm A W θ hT M hM t x)) -
        (∫ t in (0 : ℝ)..T, inner ℝ (φ t) Q_inf) =
      (((∫ t in (0 : ℝ)..T, inner ℝ (φ t) (oscField σ hm A W θ hT M hM t x)) -
        (∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x))) -
       ((∫ t in (0 : ℝ)..T, inner ℝ (φ t) Q_inf) -
        (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf))) +
      ((∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x)) -
        (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf)) := by
    ring
  rw [h_tri]
  calc ‖(((∫ t in (0 : ℝ)..T, inner ℝ (φ t) (oscField σ hm A W θ hT M hM t x)) -
          (∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x))) -
         ((∫ t in (0 : ℝ)..T, inner ℝ (φ t) Q_inf) -
          (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf))) +
        ((∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x)) -
          (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf))‖
      ≤ ‖((∫ t in (0 : ℝ)..T, inner ℝ (φ t) (oscField σ hm A W θ hT M hM t x)) -
          (∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x))) -
         ((∫ t in (0 : ℝ)..T, inner ℝ (φ t) Q_inf) -
          (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf))‖ +
        ‖(∫ t in (0 : ℝ)..T, inner ℝ (s t) (oscField σ hm A W θ hT M hM t x)) -
          (∫ t in (0 : ℝ)..T, inner ℝ (s t) Q_inf)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h_err_bound.trans_lt h_err_lt) (by
        simpa [dist_eq_norm] using hN₀ N hN)
    _ = ε := add_halves ε

end Papers.arxiv_2205_09241

