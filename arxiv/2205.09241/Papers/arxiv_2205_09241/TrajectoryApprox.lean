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

public import Papers.arxiv_2205_09241.WeakConvergence
public import Papers.arxiv_2205_09241.CaratheodoryLinearGrowth
public import Papers.arxiv_2205_09241.ContinuityRegularity
public import Papers.arxiv_2205_09241.PartitionConcat

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Piecewise-Constant and Single-Layer Trajectory Approximation

This module formalizes Propositions 4.5 and 4.6 from Section 4 (`\label{sec:ana}`) of
Elamvazhuthi, Gharesifard, Bertozzi, and Osher (`arXiv:2205.09241v1`), proved under standard
Lean axioms:

* **Proposition 4.5 (`\label{thm:Linfap}`):** `tendsto_piecewiseTimeAvg_wasserstein` and
  `exists_piecewiseConstant_vecField_wasserstein_lt` show that the unique weak solutions $\mu^N$
  associated with the piecewise-constant local time averages `piecewiseTimeAvgVF V T (N + 1)`
  converge uniformly in $W_2$ on $[0, T]$ to the weak solution $\mu$ of $V$.
* **Proposition 4.6 (`\label{thm:apprne}`):**
  `exists_singleLayerVectorSet_piecewiseConstant_wasserstein_lt` and
  `tendsto_singleLayerVectorSet_piecewiseConstant_wasserstein` approximate a piecewise-constant
  Lipschitz vector field $V$ by piecewise-constant vector fields $Q^N$ taking values in
  $\mathcal{F}_d$ (`singleLayerVectorSet σ d`), proving unconditional uniqueness and uniform $W_2$
  convergence of the induced continuity-equation trajectories on $[0, T]$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2205_09241

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := ℝ → Vec d → Vec d
private abbrev W2 (d : ℕ) := TauCeti.WassersteinSpace 2 (Vec d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev Meas (d : ℕ) := Measure (Vec d)

private noncomputable def lipConst {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) : ℝ≥0 := Classical.choose hV.2

private lemma lipConst_spec {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T) :
    ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith (lipConst hV) (V t) := Classical.choose_spec hV.2

private noncomputable def boundConst {d : ℕ} {V : VF d} {T : ℝ}
    (hC : IsUniformlyBoundedOn V T) : ℝ := Classical.choose hC

private lemma boundConst_nonneg {d : ℕ} {V : VF d} {T : ℝ}
    (hC : IsUniformlyBoundedOn V T) : 0 ≤ boundConst hC := (Classical.choose_spec hC).1

private lemma boundConst_spec {d : ℕ} {V : VF d} {T : ℝ}
    (hC : IsUniformlyBoundedOn V T) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ boundConst hC := (Classical.choose_spec hC).2

/-! ### Section 1: Piecewise-constant time-average approximation (Proposition 4.5) -/

section PiecewiseTimeAverage

/-- Piecewise-constant local time average of a time-dependent vector field `V` on `[0, T]` with
`M` uniform subintervals (Proposition 4.5, `\label{thm:Linfap}`). -/
noncomputable def piecewiseTimeAvgVF {d : ℕ}
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ) (M : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  piecewiseTimeAvg (fun τ ↦ V τ x) T M t

/-- For `0 < T` and `1 ≤ M`, `piecewiseTimeAvgVF V T M` is piecewise constant in time on
`[0, T]`. -/
theorem isPiecewiseConstantOn_piecewiseTimeAvgVF {d : ℕ}
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    IsPiecewiseConstantOn (piecewiseTimeAvgVF V T M) T := by
  have heq : piecewiseTimeAvgVF V T M = fun t ↦
      if t ∈ Icc (0 : ℝ) T then
        (fun k (x : Vec d) ↦
          ((M : ℝ) / T) • ∫ τ in (uniformGrid T M k)..(uniformGrid T M (k + 1)), V τ x)
          (uniformGridIndex T M t)
      else 0 := by
    ext t x
    rw [piecewiseTimeAvgVF, piecewiseTimeAvg_def]
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · have h1 : 1 ≤ M ∧ t ∈ Icc (0 : ℝ) T := ⟨hM, ht⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
      rfl
    · have h1 : ¬ (1 ≤ M ∧ t ∈ Icc (0 : ℝ) T) := fun h ↦ ht h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
      rfl
  rw [heq]
  exact isPiecewiseConstantOn_uniformGrid
    (fun k (x : Vec d) ↦
      ((M : ℝ) / T) • ∫ τ in (uniformGrid T M k)..(uniformGrid T M (k + 1)), V τ x)
    hT hM

private lemma isCaratheodoryUniformLip_piecewiseTimeAvgVF {d : ℕ} {V : VF d} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {M : ℕ} (hM : 1 ≤ M) :
    IsCaratheodoryUniformLip (piecewiseTimeAvgVF V T M) T ∧
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith (lipConst hV) (piecewiseTimeAvgVF V T M t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖piecewiseTimeAvgVF V T M t x‖ ≤ boundConst hC) := by
  let L : ℝ≥0 := lipConst hV
  let C : ℝ := boundConst hC
  have hC0 : 0 ≤ C := boundConst_nonneg hC
  have h_int (x : Vec d) : IntervalIntegrable (fun τ ↦ V τ x) volume 0 T := by
    refine ⟨IntegrableOn.of_bound (by simp) (hV.1 x).aestronglyMeasurable C ?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦
        boundConst_spec hC τ (Ioc_subset_Icc_self hτ) x
    · simp [Ioc_eq_empty (not_lt.2 hT.le)]
  have hmeas (x : Vec d) : Measurable fun t ↦ piecewiseTimeAvgVF V T M t x := by
    let g : ℕ → Vec d := fun n ↦ ((M : ℝ) / T) •
      ∫ τ in ((n : ℝ) * T / (M : ℝ))..(((n + 1 : ℕ) : ℝ) * T / (M : ℝ)), V τ x
    have heq : (fun t ↦ piecewiseTimeAvgVF V T M t x) = fun t ↦
        if 1 ≤ M ∧ t ∈ Icc (0 : ℝ) T then
          g (if t < T then min (M - 1) ⌊(M : ℝ) * t / T⌋₊ else M - 1)
        else 0 := by
      ext t : 1
      dsimp only [piecewiseTimeAvgVF, g]
      exact piecewiseTimeAvg_def (fun τ ↦ V τ x) T M t
    rw [heq]
    refine Measurable.ite ((MeasurableSet.const (p := 1 ≤ M)).inter measurableSet_Icc) ?_
      measurable_const
    exact (measurable_of_countable (α := ℕ) g).comp (Measurable.ite measurableSet_Iio
      (measurable_const.min
        (Nat.measurable_floor.comp ((measurable_const.mul measurable_id).div_const T)))
      measurable_const)
  have hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (piecewiseTimeAvgVF V T M t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm, piecewiseTimeAvgVF, piecewiseTimeAvg_def]
    have h1 : 1 ≤ M ∧ t ∈ Icc (0 : ℝ) T := ⟨hM, ht⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    set n : ℕ := if t < T then min (M - 1) ⌊(M : ℝ) * t / T⌋₊ else M - 1
    set a : ℝ := (n : ℝ) * T / (M : ℝ)
    set b : ℝ := ((n + 1 : ℕ) : ℝ) * T / (M : ℝ)
    have hn_lt : n < M := by
      dsimp only [n]
      split_ifs
      · exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)
      · exact Nat.sub_lt hM zero_lt_one
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have hab : a ≤ b := by dsimp only [a, b]; gcongr; exact Nat.le_succ n
    have hbT : b ≤ T := by
      calc ((n + 1 : ℕ) : ℝ) * T / (M : ℝ)
          = (((n + 1 : ℕ) : ℝ) / (M : ℝ)) * T := by ring
        _ ≤ 1 * T := by
            gcongr; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hn_lt
        _ = T := one_mul T
    have hsub_uIcc : uIcc a b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact Icc_subset_Icc ha0 hbT
    have hxa := (h_int x).mono_set hsub_uIcc
    have hya := (h_int y).mono_set hsub_uIcc
    rw [← intervalIntegral.integral_sub hxa hya]
    have h_int_le : ‖∫ τ in a..b, (V τ x - V τ y)‖ ≤ ((L : ℝ) * ‖x - y‖) * (b - a) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      refine (intervalIntegral.integral_mono_on hab (hxa.sub hya).norm
        (intervalIntegrable_const (c := (L : ℝ) * ‖x - y‖))
        fun τ hτ ↦ ?_).trans_eq ?_
      · have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨ha0.trans hτ.1, hτ.2.trans hbT⟩
        simpa [dist_eq_norm] using (lipConst_spec hV τ hτ_Icc).dist_le_mul x y
      · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hba : b - a = T / (M : ℝ) := by dsimp only [a, b]; push_cast; ring
    calc ((M : ℝ) / T) * ‖∫ τ in a..b, (V τ x - V τ y)‖
        ≤ ((M : ℝ) / T) * (((L : ℝ) * ‖x - y‖) * (b - a)) := by gcongr
      _ = ((M : ℝ) / T) * (((L : ℝ) * ‖x - y‖) * (T / (M : ℝ))) := by rw [hba]
      _ = (L : ℝ) * ‖x - y‖ := by
          have hM0 : (M : ℝ) ≠ 0 := by positivity
          have hT0 : T ≠ 0 := hT.ne'
          field_simp
  refine ⟨⟨hmeas, ⟨L, hlip⟩⟩, hlip, fun t _ x ↦ ?_⟩
  exact norm_piecewiseTimeAvg_le hT hM (h_int x)
    ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
      boundConst_spec hC τ (Ioo_subset_Icc_self hτ) x) hC0 t

/-- **Proposition 4.5 (`\label{thm:Linfap}`), sequence convergence:** given a uniformly Lipschitz,
uniformly bounded Carathéodory vector field `V` and a weak solution `μ` on `[0, T]` starting at
`μ₀`, the piecewise-constant local time averages `V_N := piecewiseTimeAvgVF V T (N + 1)` possess
unique weak solutions `μ_N` on `[0, T]` which converge uniformly in $W_2$ on `[0, T]` to `μ`. -/
theorem tendsto_piecewiseTimeAvg_wasserstein {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ) :
    ∃ μ_N : ℕ → ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      (∀ N : ℕ,
        IsPiecewiseConstantOn (piecewiseTimeAvgVF V T (N + 1)) T ∧
        IsCaratheodoryUniformLip (piecewiseTimeAvgVF V T (N + 1)) T ∧
        IsUniformlyBoundedOn (piecewiseTimeAvgVF V T (N + 1)) T ∧
        IsWeakContinuitySolution (piecewiseTimeAvgVF V T (N + 1)) T μ₀ (μ_N N) ∧
        ∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          IsWeakContinuitySolution (piecewiseTimeAvgVF V T (N + 1)) T μ₀ μ' →
            ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t) ∧
      Tendsto (fun N ↦ sSup ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T, dist (μ_N N t) (μ t) < ε := by
  have h_props (N : ℕ) :=
    isCaratheodoryUniformLip_piecewiseTimeAvgVF hT hV hC (Nat.succ_pos N)
  have hC_N (N : ℕ) : IsUniformlyBoundedOn (piecewiseTimeAvgVF V T (N + 1)) T :=
    ⟨boundConst hC, boundConst_nonneg hC, (h_props N).2.2⟩
  let μ_N (N : ℕ) : ℝ → W2 d := caratheodoryMeasureCurve hT.le (h_props N).1 (hC_N N) μ₀
  have h_lim := tendsto_sup_wassersteinDist_of_tendsto_weak_l1
    hT hV hC (fun N ↦ (h_props N).1) hC_N
    (lipConst_spec hV) (fun N ↦ (h_props N).2.1)
    (boundConst_nonneg hC) (boundConst_spec hC) (fun N ↦ (h_props N).2.2)
    (fun x φ hφ_m ⟨B, hB⟩ ↦ by
      let φ' : ℝ → Vec d := (Icc (0 : ℝ) T).indicator φ
      have hφ'_m : Measurable φ' := hφ_m.indicator measurableSet_Icc
      have hφ'_bdd : ∃ B' : ℝ, ∀ t : ℝ, ‖φ' t‖ ≤ B' := by
        refine ⟨max B 0, fun t ↦ ?_⟩
        dsimp only [φ']
        by_cases ht : t ∈ Icc (0 : ℝ) T
        · rw [indicator_of_mem ht]
          exact (hB t ht).trans (le_max_left _ _)
        · rw [indicator_of_notMem ht, norm_zero]
          exact le_max_right _ _
      have heq_int (f : ℝ → Vec d) :
          (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (f t)) =
          ∫ t in (0 : ℝ)..T, inner ℝ (φ' t) (f t) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hT.le]
        exact ae_of_all _ fun t ht ↦ by
          dsimp only [φ']
          rw [indicator_of_mem (Ioc_subset_Icc_self ht)]
      simp_rw [heq_int]
      exact tendsto_weak_piecewiseTimeAvg hT (hV.1 x)
        ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
          boundConst_spec hC τ (Ioo_subset_Icc_self hτ) x)
        hφ'_m hφ'_bdd)
    μ₀
  have heq_μ : ∀ t ∈ Icc (0 : ℝ) T, μ t = caratheodoryMeasureCurve hT.le hV hC μ₀ t :=
    fun t ht ↦ eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution hT hV hC hμ ht
  have himg (N : ℕ) :
      ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T) =
      ((fun t ↦ dist (caratheodoryMeasureCurve hT.le (h_props N).1 (hC_N N) μ₀ t)
        (caratheodoryMeasureCurve hT.le hV hC μ₀ t)) '' Icc (0 : ℝ) T) := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [heq_μ t ht]⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [heq_μ t ht]⟩
  refine ⟨μ_N, fun N ↦ ⟨isPiecewiseConstantOn_piecewiseTimeAvgVF V hT (Nat.succ_pos N),
    (h_props N).1, hC_N N, isWeakContinuitySolution_caratheodoryMeasureCurve hT.le (h_props N).1
      (hC_N N) μ₀, fun μ' hμ' t ht ↦ eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution hT
        (h_props N).1 (hC_N N) hμ' ht⟩, ?_, fun ε hε ↦ (h_lim.2 ε hε).mono fun N hN t ht ↦ ?_⟩
  · simpa only [himg] using h_lim.1
  · rw [heq_μ t ht]; exact hN t ht

/-- **Proposition 4.5 (`\label{thm:Linfap}`), quantitative existence:** given a uniformly Lipschitz,
uniformly bounded Carathéodory vector field `V` and a weak solution `μ` starting at `μ₀`, for
every `ε > 0` there exists a piecewise-constant-in-time, uniformly Lipschitz and uniformly bounded
vector field `V_pc` whose weak solution `μ_pc` satisfies `dist (μ_pc t) (μ t) < ε` for all
`t ∈ [0, T]` (together with uniqueness of `μ_pc`). -/
theorem exists_piecewiseConstant_vecField_wasserstein_lt {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V_pc : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsPiecewiseConstantOn V_pc T ∧
      IsCaratheodoryUniformLip V_pc T ∧
      IsUniformlyBoundedOn V_pc T ∧
      ∃ μ_pc : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution V_pc T μ₀ μ_pc ∧
        (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          IsWeakContinuitySolution V_pc T μ₀ μ' → ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_pc t) ∧
        ∀ t ∈ Icc (0 : ℝ) T, dist (μ_pc t) (μ t) < ε := by
  obtain ⟨μ_N, h_prop, _, h_unif⟩ := tendsto_piecewiseTimeAvg_wasserstein hT hV hC hμ
  obtain ⟨N, hN⟩ := (h_unif ε hε).exists
  obtain ⟨h_pc, h_lip, h_bdd, h_sol, h_uniq⟩ := h_prop N
  exact ⟨piecewiseTimeAvgVF V T (N + 1), h_pc, h_lip, h_bdd, μ_N N, h_sol, h_uniq, hN⟩

end PiecewiseTimeAverage

/-! ### Section 2: Piecewise-constant $\mathcal{F}_d$-approximation (Proposition 4.6) -/

section PiecewiseSingleLayer

lemma lipschitzWith_sum_neuralODEField {d m : ℕ} {σ : ℝ → ℝ} {K_σ : ℝ≥0}
    (hσ : LipschitzWith K_σ σ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x) := by
  let Li (i : Fin m) : ℝ≥0 := Classical.choose (lipschitzWith_neuralODEField hσ (A i) (W i) (θ i))
  have hLi (i : Fin m) : LipschitzWith (Li i) (neuralODEField σ (A i) (W i) (θ i)) :=
    Classical.choose_spec (lipschitzWith_neuralODEField hσ (A i) (W i) (θ i))
  refine ⟨∑ i : Fin m, Li i, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dist_eq_norm, NNReal.coe_sum]
  calc ‖(∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x) -
          (∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) y)‖
      = ‖∑ i : Fin m, (neuralODEField σ (A i) (W i) (θ i) x -
          neuralODEField σ (A i) (W i) (θ i) y)‖ := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin m, ‖neuralODEField σ (A i) (W i) (θ i) x -
          neuralODEField σ (A i) (W i) (θ i) y‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, (Li i : ℝ) * ‖x - y‖ :=
        Finset.sum_le_sum fun i _ ↦ by simpa [dist_eq_norm] using (hLi i).dist_le_mul x y
    _ = (∑ i : Fin m, (Li i : ℝ)) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm

private lemma lipschitzWith_of_mem_singleLayerVectorSet {d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ d) {g : Vec d → Vec d} (hg : g ∈ singleLayerVectorSet σ d) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  obtain ⟨K_σ, hK_σ⟩ := hσ.1
  obtain ⟨m, A, W, θ, rfl⟩ := hg
  exact lipschitzWith_sum_neuralODEField hK_σ A W θ

/-- **Proposition 4.6 (`\label{thm:apprne}`), quantitative existence:** given an admissible
activation `σ` (Assumption 3.2) and a piecewise-constant-in-time, uniformly Lipschitz and
uniformly bounded vector field `V`, for every `ε > 0` there exists a piecewise-constant-in-time
vector field `Q` taking values in $\mathcal{F}_d$ (`singleLayerVectorSet σ d`) whose unique weak
solution `μ_Q` satisfies `dist (μ_Q t) (μ t) < ε` for all `t ∈ [0, T]`. -/
theorem exists_singleLayerVectorSet_piecewiseConstant_wasserstein_lt {d : ℕ} {σ : ℝ → ℝ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hσ : IsAdmissibleActivation σ d)
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (hV_pc : IsPiecewiseConstantOn V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp : HasCompactSupportMeasure μ₀)
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsPiecewiseConstantOn Q T ∧
      (∀ t : ℝ, Q t ∈ singleLayerVectorSet σ d) ∧
      IsCaratheodoryUniformLip Q T ∧
      ∃ μ_Q : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution Q T μ₀ μ_Q ∧
        (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          IsWeakContinuitySolution Q T μ₀ μ' → ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_Q t) ∧
        ∀ t ∈ Icc (0 : ℝ) T, dist (μ_Q t) (μ t) < ε := by
  obtain ⟨K, tk, ck, hK, htk0, htkT, hmono, hpieces⟩ := hV_pc
  let r₀ : ℝ := max (Classical.choose (hsupp.isBounded.subset_closedBall (0 : Vec d))) 0
  have hr₀ : 0 ≤ r₀ := le_max_right _ _
  have hsupp₀ : ((μ₀ : Prob d) : Meas d).support ⊆ closedBall (0 : Vec d) r₀ :=
    (Classical.choose_spec (hsupp.isBounded.subset_closedBall (0 : Vec d))).trans
      (closedBall_subset_closedBall (le_max_left _ _))
  let C : ℝ := boundConst hC
  let B : ℝ := C + 1
  have hB0 : 0 ≤ B := by dsimp [B, C]; linarith [boundConst_nonneg hC]
  let R : ℝ := r₀ + B * T
  have hR0 : 0 ≤ R := by positivity
  let L : ℝ≥0 := lipConst hV
  let δ : ℝ := min 1 (ε / (2 * T * Real.exp ((L : ℝ) * T) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hck_eq (k : Fin K) : ck k = V (tk k.castSucc) := by
    have hcell := left_mem_partitionCell hmono k
    rw [partitionCell_def] at hcell
    split_ifs at hcell with hk1
    · exact ((hpieces k (tk k.castSucc)).1 hk1 hcell).symm
    · exact ((hpieces k (tk k.castSucc)).2 (by omega) hcell).symm
  have hck_cont (k : Fin K) : Continuous (ck k) := by
    rw [hck_eq k]
    exact (lipConst_spec hV (tk k.castSucc)
      (partitionCell_subset_Icc htk0 htkT hmono k (left_mem_partitionCell hmono k))).continuous
  have happrox_k (k : Fin K) :
      ∃ g ∈ singleLayerVectorSet σ d, ∀ x ∈ closedBall (0 : Vec d) R, ‖ck k x - g x‖ < δ :=
    exists_mem_singleLayerVectorSet_norm_lt hσ (ck k) (hck_cont k)
      (closedBall (0 : Vec d) R) (isCompact_closedBall (x := (0 : Vec d)) (r := R)) hδ_pos
  choose qk hqk_mem hqk_err using happrox_k
  let Q : VF d := piecewiseFromPartition hK tk qk
  have hQ_pc : IsPiecewiseConstantOn Q T :=
    isPiecewiseConstantOn_piecewiseFromPartition hK htk0 htkT hmono qk
  have hQ_mem : ∀ t : ℝ, Q t ∈ singleLayerVectorSet σ d := fun t ↦ by
    classical
    by_cases ht : ∃ k : Fin K, t ∈ partitionCell tk k
    · obtain ⟨k, hk⟩ := ht
      dsimp only [Q]
      rw [piecewiseFromPartition_eq_of_mem hK hmono qk hk]
      exact hqk_mem k
    · dsimp only [Q]
      rw [piecewiseFromPartition_eq_default_of_not_exists hK qk ht]
      exact hqk_mem ⟨0, hK⟩
  let lqk : Fin K → ℝ≥0 := fun k ↦
    Classical.choose (lipschitzWith_of_mem_singleLayerVectorSet hσ (hqk_mem k))
  have hqk_lip (k : Fin K) : LipschitzWith (lqk k) (qk k) :=
    Classical.choose_spec (lipschitzWith_of_mem_singleLayerVectorSet hσ (hqk_mem k))
  have hQ_meas : Measurable (uncurry Q) :=
    measurable_uncurry_piecewiseFromPartition hK htk0 htkT hmono fun k ↦ (hqk_lip k).continuous
  let LQ : ℝ≥0 := ∑ k : Fin K, lqk k
  have hQ_lip_all : ∀ t : ℝ, LipschitzWith LQ (Q t) := fun t ↦ by
    classical
    by_cases ht : ∃ k : Fin K, t ∈ partitionCell tk k
    · obtain ⟨k, hk⟩ := ht
      dsimp only [Q]
      rw [piecewiseFromPartition_eq_of_mem hK hmono qk hk]
      exact (hqk_lip k).weaken
        (Finset.single_le_sum (f := lqk) (fun j _ ↦ (lqk j).coe_nonneg) (Finset.mem_univ _))
    · dsimp only [Q]
      rw [piecewiseFromPartition_eq_default_of_not_exists hK qk ht]
      exact (hqk_lip ⟨0, hK⟩).weaken
        (Finset.single_le_sum (f := lqk) (fun j _ ↦ (lqk j).coe_nonneg) (Finset.mem_univ _))
  have hQ_lip : IsCaratheodoryUniformLip Q T :=
    ⟨fun x ↦ hQ_meas.comp (measurable_id.prodMk measurable_const), ⟨LQ, fun t _ ↦ hQ_lip_all t⟩⟩
  let B_lin : ℝ := ∑ k : Fin K, ‖qk k 0‖
  have hB_lin0 : 0 ≤ B_lin := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hQ_lin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖Q t x‖ ≤ (LQ : ℝ) * ‖x‖ + B_lin := by
    intro t _ x
    have hlip : ‖Q t x - Q t 0‖ ≤ (LQ : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using (hQ_lip_all t).dist_le_mul x 0
    have hq0 : ‖Q t 0‖ ≤ B_lin := by
      classical
      by_cases ht_cell : ∃ k : Fin K, t ∈ partitionCell tk k
      · obtain ⟨k, hk⟩ := ht_cell
        dsimp only [Q]
        rw [piecewiseFromPartition_eq_of_mem hK hmono qk hk]
        exact Finset.single_le_sum (f := fun j : Fin K ↦ ‖qk j 0‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
      · dsimp only [Q]
        rw [piecewiseFromPartition_eq_default_of_not_exists hK qk ht_cell]
        exact Finset.single_le_sum (f := fun j : Fin K ↦ ‖qk j 0‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
    have htri : ‖Q t x‖ ≤ ‖Q t x - Q t 0‖ + ‖Q t 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (Q t x - Q t 0) (Q t 0)
    linarith [htri, hlip, hq0]
  have hdiff_R : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖V t x - Q t x‖ ≤ δ := by
    intro t ht x hxR
    obtain ⟨k, hk⟩ := exists_mem_partitionCell_of_mem_Icc hK htk0 htkT ht
    dsimp only [Q]
    rw [piecewiseFromPartition_eq_of_mem hK hmono qk hk]
    have hVt : V t x = ck k x := by
      rw [partitionCell_def] at hk
      split_ifs at hk with hk1
      · exact congrFun ((hpieces k t).1 hk1 hk) x
      · exact congrFun ((hpieces k t).2 (by omega) hk) x
    rw [hVt]
    exact (hqk_err k x hxR).le
  have hBV_R : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖V t x‖ ≤ B :=
    fun t ht x _ ↦ (boundConst_spec hC t ht x).trans (by dsimp [B, C]; linarith)
  have hBQ_R : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖Q t x‖ ≤ B := by
    intro t ht x hxR
    calc ‖Q t x‖ = ‖(Q t x - V t x) + V t x‖ := by rw [sub_add_cancel]
      _ ≤ ‖Q t x - V t x‖ + ‖V t x‖ := norm_add_le _ _
      _ = ‖V t x - Q t x‖ + ‖V t x‖ := by rw [norm_sub_rev]
      _ ≤ δ + C := add_le_add (hdiff_R t ht x hxR) (boundConst_spec hC t ht x)
      _ ≤ B := by dsimp [B]; linarith [min_le_left 1 (ε / (2 * T * Real.exp ((L : ℝ) * T) + 1))]
  let μ_Q := caratheodoryMeasureCurve hT.le
    (isCaratheodoryUniformLip_radiallyClamped hQ_lip hR0)
    (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hBQ_R) μ₀
  have hsol_Q : IsWeakContinuitySolution Q T μ₀ μ_Q :=
    isWeakContinuitySolution_of_radiallyClamped hT hQ_lip hr₀ hsupp₀ hB0 rfl hBQ_R
  have huniq_Q : ∀ μ' : ℝ → W2 d, IsWeakContinuitySolution Q T μ₀ μ' →
      ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_Q t := fun μ' hμ' t ht ↦ by
    have h1 := eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
      hT hQ_lip LQ.coe_nonneg hB_lin0 hQ_lin hμ' ht
    have h2 := eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
      hT hQ_lip LQ.coe_nonneg hB_lin0 hQ_lin hsol_Q ht
    exact h1.trans h2.symm
  have heq_μ : ∀ t ∈ Icc (0 : ℝ) T,
      μ t = caratheodoryMeasureCurve hT.le
        (isCaratheodoryUniformLip_radiallyClamped hV hR0)
        (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hBV_R) μ₀ t := by
    have hμ_Vc : IsWeakContinuitySolution (radiallyClampedVecField R V) T μ₀ μ := by
      have hae : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂((μ t : Prob d) : Meas d),
          radiallyClampedVecField R V t x = V t x := by
        intro t ht
        have heq_t := eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution hT hV hC hμ ht
        rw [heq_t, ae_iff, caratheodoryMeasureCurve_coe]
        simp_rw [radiallyClampedVecField_def]
        change (Measure.map (caratheodoryFlow hT.le hV hC t) ((μ₀ : Prob d) : Meas d))
          {a | V t (projBall R a) = V t a}ᶜ = 0
        rw [Measure.map_apply
            (lipschitzWith_caratheodoryFlow hT.le hV hC (lipConst_spec hV) t).continuous.measurable
            (measurableSet_eq_fun (f := fun a ↦ V t (projBall R a)) (g := fun a ↦ V t a)
              ((lipConst_spec hV t ht).continuous.comp
                (lipschitzWith_projBall (d := d) hR0).continuous).measurable
              (lipConst_spec hV t ht).continuous.measurable).compl]
        have hnull₀ : ((μ₀ : Prob d) : Meas d) (closedBall (0 : Vec d) r₀)ᶜ = 0 :=
          measure_mono_null (compl_subset_compl.mpr hsupp₀)
            ((μ₀ : Prob d) : Meas d).measure_compl_support
        refine measure_mono_null (fun x hx ↦ ?_) hnull₀
        intro hxr₀
        apply hx
        have hflow_le := norm_caratheodoryFlow_sub_le hT.le hV hC (boundConst_spec hC) x ht
        rw [mem_closedBall, dist_zero_right] at hxr₀
        have hxR : ‖caratheodoryFlow hT.le hV hC t x‖ ≤ R := by
          calc ‖caratheodoryFlow hT.le hV hC t x‖
              = ‖(caratheodoryFlow hT.le hV hC t x - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ ‖caratheodoryFlow hT.le hV hC t x - x‖ + ‖x‖ := norm_add_le _ _
            _ ≤ C * t + r₀ := add_le_add hflow_le hxr₀
            _ ≤ B * T + r₀ := by
                have hCB : C ≤ B := by dsimp [B]; linarith
                nlinarith [ht.1, ht.2, boundConst_nonneg hC]
            _ = R := by dsimp [R]; ring
        change V t (projBall R (caratheodoryFlow hT.le hV hC t x)) =
          V t (caratheodoryFlow hT.le hV hC t x)
        rw [projBall_eq_self hxR]
      refine ⟨hμ.1, hμ.2.1.congr (measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip
        (isCaratheodoryUniformLip_radiallyClamped hV hR0)) ?_, hμ.2.2⟩
      refine Eventually.of_forall fun t ht ↦ ?_
      have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      filter_upwards [hae t ht_icc] with x hx
      simp only [ht_icc, ↓reduceIte]
      exact hx.symm
    exact fun t ht ↦ eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution hT
      (isCaratheodoryUniformLip_radiallyClamped hV hR0)
      (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hBV_R) hμ_Vc ht
  refine ⟨Q, hQ_pc, hQ_mem, hQ_lip, μ_Q, hsol_Q, huniq_Q, fun t ht ↦ ?_⟩
  rw [heq_μ t ht, dist_comm]
  have hdist := dist_caratheodoryMeasureCurve_radiallyClamped_le hT hV hQ_lip hr₀ hB0 rfl
    hBV_R hBQ_R (lipConst_spec hV) hδ_pos.le hdiff_R hsupp₀ ht
  have hδ_lt : (δ * T) * Real.exp ((L : ℝ) * T) < ε := by
    have h1 : δ ≤ ε / (2 * T * Real.exp ((L : ℝ) * T) + 1) := min_le_right _ _
    have h2 : δ * (2 * T * Real.exp ((L : ℝ) * T) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp h1
    have hpos : 0 < T * Real.exp ((L : ℝ) * T) := by positivity
    nlinarith
  exact hdist.trans_lt hδ_lt

/-- **Proposition 4.6 (`\label{thm:apprne}`), sequence form:** there exists a sequence of
piecewise-constant vector fields `Q_N` with `Q_N t ∈ singleLayerVectorSet σ d` whose unique weak
solutions `μ_N` converge uniformly in $W_2$ on `[0, T]` to `μ`. -/
theorem tendsto_singleLayerVectorSet_piecewiseConstant_wasserstein {d : ℕ} {σ : ℝ → ℝ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hσ : IsAdmissibleActivation σ d)
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (hV_pc : IsPiecewiseConstantOn V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp : HasCompactSupportMeasure μ₀)
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ) :
    ∃ (Q_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (μ_N : ℕ → ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
      (∀ N : ℕ, IsPiecewiseConstantOn (Q_N N) T ∧
        (∀ t : ℝ, Q_N N t ∈ singleLayerVectorSet σ d) ∧
        IsWeakContinuitySolution (Q_N N) T μ₀ (μ_N N) ∧
        ∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          IsWeakContinuitySolution (Q_N N) T μ₀ μ' → ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t) ∧
      Tendsto (fun N ↦ sSup ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝 0) := by
  have hex (N : ℕ) :=
    exists_singleLayerVectorSet_piecewiseConstant_wasserstein_lt hT hσ hV hC hV_pc hsupp hμ
      (ε := 1 / ((N : ℝ) + 1)) (by positivity)
  choose Q_N hQ_pc hQ_mem _ μ_N hμ_N hμ_uniq hdist using hex
  refine ⟨Q_N, μ_N, fun N ↦ ⟨hQ_pc N, hQ_mem N, hμ_N N, hμ_uniq N⟩, ?_⟩
  refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact (dist_nonneg (x := μ_N N 0) (y := μ 0)).trans
      (le_csSup (isCompact_Icc.image_of_continuousOn
        (continuous_dist.comp_continuousOn ((hμ_N N).1.prodMk hμ.1))).bddAbove
        ⟨0, left_mem_Icc.2 hT.le, rfl⟩)
  · exact csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.2 hT.le⟩)
      (by rintro _ ⟨t, ht, rfl⟩; exact (hdist N t ht).le)

end PiecewiseSingleLayer

end Papers.arxiv_2205_09241
