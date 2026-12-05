module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import Papers.arxiv_2212_01975.Stationary
public import Papers.arxiv_2212_01975.SinglePointLLN
public import Papers.arxiv_2212_01975.BorovkovPechersky
public import Papers.arxiv_2212_01975.SkorokhodPaths

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stationary Law of Large Numbers (`arXiv:2212.01975`, §4.2)

Formalization of Section 4.2 of Pechersky, Presman, and Yambartsev (*"Sojourn times of Markov
symmetric processes in continuous time"*, `arXiv:2212.01975`, `1DCase_v20_2nd_revision.tex`):

* Stationary uniform exit probability convergence (`tendsto_stationary_uniformExit_zero`).
* Finite-dimensional distribution integral convergence (Lemma 4.4, `\label{lemma}`,
  `\label{7.2}`: `tendsto_stationary_fdd_integral`, `tendsto_stationary_fdd_integral_Icc`).
* Stationary Law of Large Numbers (Theorem 4.2, `\label{t4.4}`, `\reff{7.0}`) in both
  integral-functional form (`tendstoInDistribution_stationary_integral`) and path-space
  `SkorokhodSpace ℝ` form (`tendstoInDistribution_stationary_skorokhod`).
* Non-vacuous witness instantiating Theorem 4.2 on `birthDeathJumpProcess` under
  `stationaryMeasure` (`stationary_lln_witness`).

## Source correspondence

* Section 4.2 (`\label{lemma}`, `\label{7.2}`): `tendsto_stationary_fdd_integral`,
  `tendsto_stationary_fdd_integral_Icc`.
* Section 4.2 (Theorem 4.3): `tendstoInDistribution_stationary_integral`,
  `tendstoInDistribution_stationary_skorokhod`, `stationary_lln_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2212_01975

private lemma aestronglyMeasurable_scaledState_of_isMarkovJumpProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {X : ℝ≥0 → Ω → Fin N}
    {ν : Measure (Fin N)} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMarkovJumpProcess P X ν Q) (T : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ scaledState (X p.1.toNNReal p.2))
      ((volume.restrict (Set.Ioc 0 T)).prod P) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let idx (m : ℕ) (t : ℝ) : ℕ := ⌊max t 0 * (2 : ℝ) ^ m⌋₊
  let qfun (m : ℕ) (q : ℕ × Ω) : ℝ :=
    scaledState (X (((q.1 : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m) q.2)
  let pair (m : ℕ) (p : ℝ × Ω) : ℕ × Ω := (idx m p.1, p.2)
  have hidx_meas (m : ℕ) : Measurable (fun p : ℝ × Ω ↦ idx m p.1) :=
    (Nat.measurable_floor.comp
      (((continuous_id.max continuous_const).mul continuous_const).measurable)).comp
      measurable_fst
  have hrow (m k : ℕ) : Measurable (fun ω : Ω ↦
      scaledState (X (((k : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m) ω)) :=
    Measurable.of_discrete.comp (hX.measurable_eval (((k : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m))
  have hg_sub (m : ℕ) : Measurable (qfun m) :=
    measurable_from_prod_countable_right (hrow m)
  have hg_meas (m : ℕ) : Measurable (fun p : ℝ × Ω ↦ qfun m (pair m p)) :=
    (hg_sub m).comp ((hidx_meas m).prodMk measurable_snd)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hg_meas m).aestronglyMeasurable) ?_
  have hrc_prod : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc 0 T)).prod P),
      IsRightConstantPath (X · p.2) :=
    (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Set.Ioc (0 : ℝ) T)) (ν := P)).ae hX.ae_isRightConstantPath
  filter_upwards [hrc_prod] with ⟨t, ω⟩ hrc
  obtain ⟨δ, hδ, hconst⟩ := hrc t.toNNReal
  have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ≥0) / (2 : ℝ≥0) ^ m) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ≥0) < 1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [htend.eventually (gt_mem_nhds hδ)] with m hm
  have h1 : (t.toNNReal : ℝ) = max t 0 := rfl
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmem : (((idx m t : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m) ∈ Set.Ico t.toNNReal (t.toNNReal + δ) := by
    refine ⟨by rw [← NNReal.coe_le_coe]; push_cast; rw [le_div_iff₀ h2m, h1]
               exact (Nat.lt_floor_add_one _).le,
      lt_of_le_of_lt ?_ (add_lt_add_right hm t.toNNReal)⟩
    rw [← NNReal.coe_le_coe]; push_cast; rw [add_div]
    gcongr; rw [div_le_iff₀ h2m, h1]; exact Nat.floor_le (by positivity)
  exact congrArg scaledState (hconst _ hmem).symm

private lemma isMarkovJumpProcess_cond_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMarkovJumpProcess P X ν Q) {m : Fin N} (hm : ν {m} ≠ 0) :
    IsMarkovJumpProcess (P[|{ω | X 0 ω = m}]) X (Measure.dirac m) Q := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hA_meas : MeasurableSet {ω | X 0 ω = m} := (hX.measurable_eval 0) (measurableSet_singleton m)
  have hPA : P {ω | X 0 ω = m} = ν {m} := hX.prob_eval_zero_eq_init m
  have hPA0 : P {ω | X 0 ω = m} ≠ 0 := hPA ▸ hm
  refine ⟨cond_isProbabilityMeasure hPA0, inferInstance, hX.isMarkovGenerator, hX.measurable_eval,
    cond_absolutelyContinuous hX.ae_isRightConstantPath, fun k t ht s ↦ ?_⟩
  let t' := Fin.cons (α := fun _ ↦ ℝ≥0) (0 : ℝ≥0) t
  let s' := Fin.cons (α := fun _ ↦ Fin N) m s
  have ht' : Monotone t' := Fin.monotone_iff_le_succ.mpr
    (Fin.cases (by simp [t']) fun i ↦ by simpa [t'] using ht i.castSucc_le_succ)
  have hinter : {ω | X 0 ω = m} ∩ {ω | ∀ i, X (t i) ω = s i} =
      {ω | ∀ j : Fin (k + 2), X (t' j) ω = s' j} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, t', s']
  rw [cond_apply hA_meas, hinter, hX.prob_cylinder_eq (k + 1) t' ht' s',
    ctmcCylinderMass_zero_head ν Q rfl s']
  simp only [t', s', Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero,
    Fin.cons_succ, NNReal.coe_zero, sub_zero]
  rw [← hPA, ← mul_assoc, ENNReal.inv_mul_cancel hPA0 (measure_ne_top _ _), one_mul,
    ctmcCylinderMass_def]
  have hhead : (∑ i₀ : Fin N, (Measure.dirac m) {i₀} *
      ENNReal.ofReal (NormedSpace.exp ((t 0 : ℝ) • Q) i₀ (s 0))) =
      ENNReal.ofReal (NormedSpace.exp ((t 0 : ℝ) • Q) m (s 0)) := by
    rw [Finset.sum_eq_single m (fun i₀ _ hi₀ ↦ by simp [Measure.dirac_apply' _
      (measurableSet_singleton _), hi₀]) (by simp)]; simp
  rw [hhead]; rfl

/-- Uniform exit probability from `[0, ε)` on `[0, T]` under `stationaryMeasure N` tends to `0`. -/
theorem tendsto_stationary_uniformExit_zero {lam : ℝ} (hlam : 0 ≤ lam) (T : ℝ≥0)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, ℝ≥0 → Ω N → Fin N}
    (hX : ∀ N, 1 ≤ N → IsMarkovJumpProcess (P N) (X N) (stationaryMeasure N) (birthDeathQ N lam))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ scaledState (X N t ω)})
      atTop (𝓝 0) := by
  let a : ℝ := min (ε / 2) (1 / 2)
  have ha : 0 < a := lt_min (half_pos hε) (by norm_num)
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  let h (N : ℕ) : ℕ := ⌊a * (N : ℝ)⌋₊
  have hmem : ∀ᶠ N in atTop, 1 ≤ h N ∧ h N ≤ N := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / a) + 2)] with N hN
    have hNa : 1 ≤ a * (N : ℝ) := (div_le_iff₀' ha).mp
      ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr (by omega : Nat.ceil (1 / a) ≤ N)))
    exact ⟨Nat.floor_pos.mpr hNa, Nat.floor_le_of_le (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith)⟩
  have hdiv : Tendsto (fun N : ℕ ↦ ((h N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 a) := by
    have hlo : Tendsto (fun N : ℕ ↦ a - 1 / (N : ℝ)) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [le_div_iff₀ hNp, sub_mul, div_mul_cancel₀ _ hNp.ne']
      linarith [Nat.lt_floor_add_one (a * (N : ℝ))]
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]; exact Nat.floor_le (by positivity)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (h N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + Real.log (((h N : ℕ) : ℝ) / N) / Real.log N)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (((Real.continuousAt_log ha.ne').tendsto.comp hdiv).div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 2, hmem] with N hN hm
    rw [Real.log_div (Nat.cast_pos.mpr hm.1).ne' (Nat.cast_pos.mpr (by omega)).ne', sub_div,
      div_self (Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)).ne']; ring
  let S (N : ℕ) : ℝ := ∑ m : Fin N, if m.1 + 1 ≤ h N then stationaryProb N m else 0
  have hS : Tendsto S atTop (𝓝 1) := tendsto_stationarySubsetProb_eq_one hmem hlog
  have hinv : Tendsto (fun N : ℕ ↦ 32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * (N : ℝ))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := 32 * lam * (T : ℝ) / (ε / 2) ^ 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) using 1
    · ext N; dsimp only [Function.comp_apply]; ring
    · rw [mul_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (hS.mul hinv).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hS))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hXN := hX N hN; have : IsProbabilityMeasure (P N) := hXN.isProbabilityMeasure
  let E : Set (Ω N) := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ scaledState (X N t ω)}
  have hsub_E : E ⊆ ⋃ m ∈ (Finset.univ : Finset (Fin N)), {ω | X N 0 ω = m} ∩ E :=
    fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨X N 0 ω, Finset.mem_univ _, rfl, hω⟩
  have hmeas_E : (P N) E ≤ ∑ m : Fin N, (P N) ({ω | X N 0 ω = m} ∩ E) :=
    (measure_mono hsub_E).trans (measure_biUnion_finset_le _ _)
  have hterm (m : Fin N) : (P N).real ({ω | X N 0 ω = m} ∩ E) ≤
      stationaryProb N m *
        (if m.1 + 1 ≤ h N then 32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * N) else 1) := by
    have hm_pos := stationaryProb_pos hN m
    have hm_ne : stationaryMeasure N {m} ≠ 0 := by
      rw [stationaryMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr hm_pos).ne'
    have hcond := isMarkovJumpProcess_cond_init hXN hm_ne
    have hPA : (P N) {ω | X N 0 ω = m} = stationaryMeasure N {m} := hXN.prob_eval_zero_eq_init m
    have hmul : (P N) ({ω | X N 0 ω = m} ∩ E) =
        stationaryMeasure N {m} * ((P N)[|{ω | X N 0 ω = m}]) E := by
      rw [cond_apply (s := {ω | X N 0 ω = m}) ((hXN.measurable_eval 0) (measurableSet_singleton m)),
        hPA, ← mul_assoc, ENNReal.mul_inv_cancel hm_ne (by simp [stationaryMeasure_singleton]),
        one_mul]
    rw [measureReal_def, hmul, ENNReal.toReal_mul, stationaryMeasure_singleton,
      ENNReal.toReal_ofReal hm_pos.le, ← measureReal_def]
    refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    by_cases hm : m.1 + 1 ≤ h N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      have hsc : scaledState m ≤ ε / 2 := by
        have h1 : ((m.1 + 1 : ℕ) : ℝ) ≤ a * (N : ℝ) :=
          (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
        rw [scaledState_apply, div_le_iff₀ (Nat.cast_pos.mpr hN)]
        exact h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
      have hsub_m : E ⊆ {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          ε / 2 ≤ |scaledState (X N t ω) - scaledState m|} := fun ω ⟨t, ht, hge⟩ ↦
        ⟨t, ht, (by linarith : ε / 2 ≤ scaledState (X N t ω) - scaledState m).trans (le_abs_self _)⟩
      exact (measureReal_mono hsub_m (measure_ne_top _ _)).trans
        (probReal_uniformDeviation_init_le hN hlam hcond T (half_pos hε))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have : IsProbabilityMeasure ((P N)[|{ω | X N 0 ω = m}]) := hcond.isProbabilityMeasure
      exact measureReal_le_one
  calc (P N).real E = ((P N) E).toReal := measureReal_def _ _
    _ ≤ (∑ m : Fin N, (P N) ({ω | X N 0 ω = m} ∩ E)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne hmeas_E
    _ = ∑ m : Fin N, (P N).real ({ω | X N 0 ω = m} ∩ E) := by
        rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    _ ≤ ∑ m : Fin N, stationaryProb N m *
          (if m.1 + 1 ≤ h N then 32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * N) else 1) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = S N * (32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * N)) + (1 - S N) := by
        have hsub (m : Fin N) : stationaryProb N m *
            (if m.1 + 1 ≤ h N then 32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * N) else 1) =
            (if m.1 + 1 ≤ h N then stationaryProb N m else 0) *
              (32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * N)) +
              (stationaryProb N m - if m.1 + 1 ≤ h N then stationaryProb N m else 0) := by
          split_ifs <;> ring
        simp_rw [hsub, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          sum_stationaryProb_eq_one hN]; rfl

/-- Finite-dimensional distribution integral convergence (Lemma 4.4, `\label{lemma}`). -/
theorem tendsto_stationary_fdd_integral {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T)
    (ℓ : ℕ) {u : Fin ℓ → ℝ} (hu : ∀ i, 0 < u i)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, ℝ≥0 → Ω N → Fin N}
    (hX : ∀ N, 1 ≤ N → IsMarkovJumpProcess (P N) (X N) (stationaryMeasure N) (birthDeathQ N lam)) :
    Tendsto (fun N ↦ ∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
        (P N).real {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i})
      atTop (𝓝 (T ^ ℓ)) := by
  have hvol : volume.real (Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T)) = T ^ ℓ := by
    rw [measureReal_def, MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc, sub_zero, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : IsProbabilityMeasure (P N) := (hX N hN).isProbabilityMeasure
    have huniv (t : Fin 0 → ℝ) :
        {ω : Ω N | ∀ i : Fin 0, scaledState (X N (t i).toNNReal ω) < u i} = Set.univ := by
      ext; simp
    simp_rw [huniv, probReal_univ]
    rw [setIntegral_const, smul_eq_mul, mul_one, hvol, pow_zero]
  · let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
    let umin : ℝ := Finset.univ.inf' Finset.univ_nonempty u
    have humin : 0 < umin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hu i
    let q (N : ℕ) : ℝ := (P N).real
      {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, umin ≤ scaledState (X N s ω)}
    have hq : Tendsto q atTop (𝓝 0) := tendsto_stationary_uniformExit_zero hlam T.toNNReal hX humin
    have h_lo : Tendsto (fun N ↦ (1 - q N) * T ^ ℓ) atTop (𝓝 (T ^ ℓ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).mul_const (T ^ ℓ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hXN := hX N hN; have : IsProbabilityMeasure (P N) := hXN.isProbabilityMeasure
      have hint := (bp_fdd_integral_eq hT ℓ u (ζ := fun t ω ↦ scaledState (X N t.toNNReal ω))
        (aestronglyMeasurable_scaledState_of_isMarkovJumpProcess hXN T)).1
      have hfin : volume (Set.pi Set.univ fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T) ≠ ⊤ := by
        rw [MeasureTheory.volume_pi, Measure.pi_pi]
        exact (ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top).ne
      have hsub (t : Fin ℓ → ℝ) (ht : t ∈ Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T)) :
          1 - q N ≤ (P N).real {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i} := by
        have hmeas : MeasurableSet {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i} := by
          rw [show {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i} =
              ⋂ i, (fun ω ↦ scaledState (X N (t i).toNNReal ω)) ⁻¹' Set.Iio (u i) by ext; simp]
          exact MeasurableSet.iInter fun i ↦
            (Measurable.of_discrete.comp (hXN.measurable_eval _)) measurableSet_Iio
        have hc_sub : {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i}ᶜ ⊆
            {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, umin ≤ scaledState (X N s ω)} := by
          intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
          obtain ⟨i, hi⟩ := hω
          exact ⟨(t i).toNNReal, ⟨zero_le, Real.toNNReal_mono (ht i (Set.mem_univ i)).2⟩,
            (Finset.inf'_le u (Finset.mem_univ i)).trans (not_lt.mp hi)⟩
        have hc_le := measureReal_mono hc_sub (measure_ne_top (P N) _)
        rw [measureReal_compl hmeas, probReal_univ] at hc_le; linarith
      first
      | exact (setIntegral_mono_on (integrableOn_const hfin) hint
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hsub).trans_eq'
          (by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm])
      | exact (setIntegral_mono_on hint (integrableOn_const hfin)
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ measureReal_le_one).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one, hvol])

/-- Variant of Lemma 4.4 (`\label{lemma}`) over `u i ∈ [0, 1]` on `Fin (N + 1)` matching
`borovkovPechersky_integral_tendstoInDistribution`. -/
theorem tendsto_stationary_fdd_integral_Icc {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T)
    (ℓ : ℕ) {u : Fin ℓ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, ℝ≥0 → Ω N → Fin (N + 1)}
    (hX : ∀ N, IsMarkovJumpProcess (P N) (X N) (stationaryMeasure (N + 1))
      (birthDeathQ (N + 1) lam))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] :
    Tendsto (fun N ↦ ∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
        (P N).real {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i})
      atTop (𝓝 (∫ _t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
        P'.real {_ω' | ∀ i, (0 : ℝ) < u i})) := by
  by_cases hpos : ∀ i, 0 < u i
  · have hrhs : ∫ _ in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
        P'.real {ω' : Ω' | ∀ i, (0 : ℝ) < u i} = T ^ ℓ := by
      have hu1 : {ω' : Ω' | ∀ i, (0 : ℝ) < u i} = Set.univ := by ext; simp [hpos]
      rw [hu1, probReal_univ, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, MeasureTheory.volume_pi, Measure.pi_pi]
      simp [Real.volume_Icc, sub_zero, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT]
    rw [hrhs]
    let Ω₀ : ℕ → Type _ := fun N ↦ match N with | 0 => ULift Empty | n + 1 => Ω n
    let mΩ₀ : ∀ N, MeasurableSpace (Ω₀ N) := fun N ↦ match N with | 0 => ⊤ | n + 1 => mΩ n
    let P₀ : ∀ N, Measure (Ω₀ N) := fun N ↦ match N with | 0 => 0 | n + 1 => P n
    let X₀ : ∀ N, ℝ≥0 → Ω₀ N → Fin N := fun N ↦ match N with
      | 0 => fun _ e ↦ e.down.elim
      | n + 1 => X n
    have hX₀ : ∀ N, 1 ≤ N → IsMarkovJumpProcess (P₀ N) (X₀ N) (stationaryMeasure N)
        (birthDeathQ N lam) := fun N hN ↦ by
      cases N with | zero => omega | succ n => exact hX n
    exact (tendsto_stationary_fdd_integral hlam hT ℓ hpos hX₀).comp (tendsto_add_atTop_nat 1)
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hpos
    have hu0 : u i₀ = 0 := le_antisymm (not_lt.mp hi₀) (hu i₀).1
    have hL (N : ℕ) (t : Fin ℓ → ℝ) :
        (P N).real {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i} = 0 := by
      have heq : {ω | ∀ i, scaledState (X N (t i).toNNReal ω) < u i} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; have h1 := hu0 ▸ h i₀
        linarith [scaledState_pos (Nat.succ_pos N) (X N (t i₀).toNNReal ω)]
      rw [heq]; simp
    have hR : {ω' : Ω' | ∀ i, (0 : ℝ) < u i} = ∅ := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; have := hu0 ▸ h i₀; exact lt_irrefl _ this
    simp_rw [hL, hR]; simp

/-- Stationary Law of Large Numbers in integral-functional form (Theorem 4.2, `\label{t4.4}`). -/
theorem tendstoInDistribution_stationary_integral {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, ℝ≥0 → Ω N → Fin (N + 1)}
    (hX : ∀ N, IsMarkovJumpProcess (P N) (X N) (stationaryMeasure (N + 1))
      (birthDeathQ (N + 1) lam))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    TendstoInDistribution (fun N ω ↦ ∫ t in (0 : ℝ)..T, φ ⟨scaledState (X N t.toNNReal ω),
        scaledState_mem_Icc (Nat.succ_pos N) _⟩)
      atTop (fun _ : Ω' ↦ ∫ _t in (0 : ℝ)..T, φ ⟨0, le_rfl, zero_le_one⟩) P P' :=
  borovkovPechersky_integral_tendstoInDistribution hT
    (fun N t ω ↦ scaledState_mem_Icc (Nat.succ_pos N) (X N t.toNNReal ω))
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun N ↦ aestronglyMeasurable_scaledState_of_isMarkovJumpProcess (hX N) T)
    aestronglyMeasurable_const
    (fun ℓ _u hu ↦ tendsto_stationary_fdd_integral_Icc hlam hT ℓ hu hX) φ

/-- Stationary Law of Large Numbers in `SkorokhodSpace ℝ` (Theorem 4.2, `\label{t4.4}`). -/
theorem tendstoInDistribution_stationary_skorokhod {lam : ℝ} (hlam : 0 ≤ lam)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, ℝ≥0 → Ω N → Fin (N + 1)}
    (hX : ∀ N, IsMarkovJumpProcess (P N) (X N) (stationaryMeasure (N + 1))
      (birthDeathQ (N + 1) lam))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun N ↦ toSkorokhodPath (X N)) atTop
      (fun _ : Ω' ↦ (0 : ProbabilityTheory.SkorokhodSpace ℝ)) P P' := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun N ↦ aemeasurable_toSkorokhodPath (Nat.succ_pos N) (hX N))
    aemeasurable_const).mpr fun f ↦ ?_
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul, Metric.tendsto_nhds]
  intro δ hδ
  have hnb : f ⁻¹' Metric.ball (f 0) (δ / 2) ∈ 𝓝 (0 : ProbabilityTheory.SkorokhodSpace ℝ) :=
    f.continuous.continuousAt (Metric.ball_mem_nhds (f 0) (half_pos hδ))
  obtain ⟨T, ε, hε, hsub⟩ := ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mp hnb
  let Ω₀ : ℕ → Type _ := fun N ↦ match N with | 0 => ULift Empty | n + 1 => Ω n
  let mΩ₀ : ∀ N, MeasurableSpace (Ω₀ N) := fun N ↦ match N with | 0 => ⊤ | n + 1 => mΩ n
  let P₀ : ∀ N, Measure (Ω₀ N) := fun N ↦ match N with | 0 => 0 | n + 1 => P n
  let X₀ : ∀ N, ℝ≥0 → Ω₀ N → Fin N := fun N ↦ match N with
    | 0 => fun _ e ↦ e.down.elim | n + 1 => X n
  have hX₀ : ∀ N, 1 ≤ N → IsMarkovJumpProcess (P₀ N) (X₀ N) (stationaryMeasure N)
      (birthDeathQ N lam) := fun N hN ↦ by
    cases N with | zero => omega | succ n => exact hX n
  have hexit : Tendsto (fun N ↦ (P N).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      ε / 2 ≤ scaledState (X N t ω)}) atTop (𝓝 0) :=
    (tendsto_stationary_uniformExit_zero hlam T hX₀ (half_pos hε)).comp (tendsto_add_atTop_nat 1)
  let C : ℝ := 2 * ‖f‖ + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hexit ((δ / 2) / C) (div_pos (half_pos hδ) hC)] with N hN
  let E : Set (Ω N) := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε / 2 ≤ scaledState (X N t ω)}
  let G : Set (Ω N) := {ω | IsCadlag (X N · ω)}
  have hGc : (P N) Gᶜ = 0 := by
    rw [show Gᶜ = {ω | ¬ IsCadlag (X N · ω)} from rfl, ← ae_iff]
    exact ae_isCadlag_of_isMarkovJumpProcess (Nat.succ_pos N) (hX N)
  let A : Set (Ω N) := toMeasurable (P N) E ∪ toMeasurable (P N) Gᶜ
  have hA_meas : MeasurableSet A :=
    (measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)
  have hPA : (P N) A ≤ (P N) E :=
    (measure_union_le _ _).trans_eq
      (by rw [measure_toMeasurable, measure_toMeasurable, hGc, add_zero])
  have hAre : (P N).real A ≤ (P N).real E := ENNReal.toReal_mono (measure_ne_top _ _) hPA
  have hf0_int : Integrable (fun ω ↦ f (toSkorokhodPath (X N) ω)) (P N) :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable
      (aemeasurable_toSkorokhodPath (Nat.succ_pos N) (hX N))).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
  have hbound : ∀ ω, |f (toSkorokhodPath (X N) ω) - f 0| ≤ δ / 2 + A.indicator (fun _ ↦ C) ω := by
    intro ω
    have hnorm : |f (toSkorokhodPath (X N) ω) - f 0| ≤ C := by
      have h1 := norm_sub_le (f (toSkorokhodPath (X N) ω)) (f 0)
      have h2 := f.norm_coe_le_norm (toSkorokhodPath (X N) ω)
      have h3 := f.norm_coe_le_norm 0
      simp only [Real.norm_eq_abs] at h1 h2 h3; dsimp only [C]; linarith
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; linarith [hδ]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hnotE : ω ∉ E := fun h ↦ hω (Or.inl (subset_toMeasurable _ _ h))
      have hG : IsCadlag (X N · ω) := by
        by_contra hc; exact hω (Or.inr (subset_toMeasurable _ _ hc))
      have hcost : ProbabilityTheory.SkorokhodSpace.skorokhodCostAt
          (0 : ProbabilityTheory.SkorokhodSpace ℝ) (toSkorokhodPath (X N) ω) T
          (OrderIso.refl ℝ≥0) < ε := by
        refine max_lt (by simpa using hε) ?_
        refine (ProbabilityTheory.SkorokhodSpace.distSupAt_le
          fun t ht ↦ ?_).trans_lt (half_lt_self hε)
        rw [OrderIso.refl_apply, ProbabilityTheory.SkorokhodSpace.zero_apply, toSkorokhodPath_def,
          dite_eq_left hG]
        have hlt : scaledState (X N t ω) < ε / 2 :=
          not_le.mp fun hle ↦ hnotE ⟨t, ⟨zero_le, ht⟩, hle⟩
        rw [Real.dist_eq, zero_sub, abs_neg]
        change |scaledState (X N t ω)| ≤ ε / 2
        rw [abs_of_nonneg (scaledState_pos (Nat.succ_pos N) _).le]
        exact hlt.le
      have hmem : toSkorokhodPath (X N) ω ∈ f ⁻¹' Metric.ball (f 0) (δ / 2) :=
        hsub ⟨OrderIso.refl ℝ≥0, hcost⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem
      exact hmem.le
  have hint_rhs : Integrable (fun ω ↦ δ / 2 + A.indicator (fun _ ↦ C) ω) (P N) :=
    (integrable_const _).add ((integrable_const C).indicator hA_meas)
  have hdiff_le : |∫ ω, f (toSkorokhodPath (X N) ω) ∂(P N) - f 0| ≤ δ / 2 + C * (P N).real A := by
    have heq : ∫ ω, f (toSkorokhodPath (X N) ω) ∂(P N) - f 0 =
        ∫ ω, (f (toSkorokhodPath (X N) ω) - f 0) ∂(P N) := by
      rw [integral_sub hf0_int (integrable_const _), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    rw [heq]
    have h1 : ‖∫ ω, (f (toSkorokhodPath (X N) ω) - f 0) ∂(P N)‖ ≤
        ∫ ω, ‖f (toSkorokhodPath (X N) ω) - f 0‖ ∂(P N) := norm_integral_le_integral_norm _
    have h2 : ∫ ω, ‖f (toSkorokhodPath (X N) ω) - f 0‖ ∂(P N) ≤
        ∫ ω, (δ / 2 + A.indicator (fun _ ↦ C) ω) ∂(P N) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_rhs
        (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hbound ω)
    have h3 : ∫ ω, (δ / 2 + A.indicator (fun _ ↦ C) ω) ∂(P N) = δ / 2 + C * (P N).real A := by
      rw [integral_add (integrable_const _) ((integrable_const C).indicator hA_meas),
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm]
    exact (h1.trans h2).trans_eq h3
  rw [Real.dist_eq] at hN ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hN
  have hCE : C * (P N).real E < δ / 2 :=
    (mul_lt_mul_of_pos_left hN hC).trans_eq (mul_div_cancel₀ _ hC.ne')
  nlinarith

/-- Non-vacuous witness instantiating Theorem 4.2 (`\label{t4.4}`) on the canonical stationary
uniformized birth-death Markov jump process. -/
theorem stationary_lln_witness {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T)
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ (P : ∀ N, Measure ((ℕ → ℝ) × (ℕ → Fin (N + 1))))
      (_ : ∀ N, IsProbabilityMeasure (P N))
      (X : ∀ N, ℝ≥0 → (ℕ → ℝ) × (ℕ → Fin (N + 1)) → Fin (N + 1)),
      (∀ N, IsMarkovJumpProcess (P N) (X N) (stationaryMeasure (N + 1))
        (birthDeathQ (N + 1) lam)) ∧
      TendstoInDistribution (fun N ω ↦ ∫ t in (0 : ℝ)..T, φ ⟨scaledState (X N t.toNNReal ω),
          scaledState_mem_Icc (Nat.succ_pos N) _⟩)
        atTop (fun _ : Unit ↦ ∫ _t in (0 : ℝ)..T, φ ⟨0, le_rfl, zero_le_one⟩)
        P (Measure.dirac ()) ∧
      TendstoInDistribution (fun N ↦ toSkorokhodPath (X N)) atTop
        (fun _ : Unit ↦ (0 : ProbabilityTheory.SkorokhodSpace ℝ)) P (Measure.dirac ()) := by
  let P : ∀ N, Measure ((ℕ → ℝ) × (ℕ → Fin (N + 1))) :=
    fun N ↦ birthDeathJumpMeasure (N + 1) hlam (stationaryMeasure (N + 1))
  have hX : ∀ N, IsMarkovJumpProcess (P N) birthDeathJumpProcess (stationaryMeasure (N + 1))
      (birthDeathQ (N + 1) lam) := fun N ↦
    have : IsProbabilityMeasure (stationaryMeasure (N + 1)) :=
      isProbabilityMeasure_stationaryMeasure (Nat.succ_pos N)
    isMarkovJumpProcess_birthDeathJumpProcess (Nat.succ_pos N) hlam (stationaryMeasure (N + 1))
  have hP : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX N).isProbabilityMeasure
  exact ⟨P, hP, fun _ ↦ birthDeathJumpProcess, hX,
    tendstoInDistribution_stationary_integral hlam hT hX φ,
    tendstoInDistribution_stationary_skorokhod hlam hX⟩

end Papers.arxiv_2212_01975

end
