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

public import Papers.arxiv_2205_09241.TrajectoryApprox
public import Papers.arxiv_2205_09241.SmoothTransport

import PaperLib.Analysis.Approximation.ShallowNetwork.Cybenko
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Oscillating Single-Unit Neural ODE Approximation, Main Theorem, and Controllability

This module completes the formalization of Section 4 (`\label{sec:ana}`) of Elamvazhuthi,
Gharesifard, Bertozzi, and Osher (`arXiv:2205.09241v1`), proved under standard Lean axioms:

* **Proposition 4.8 (`\label{prop:peri}`):** `tendsto_oscillating_neuralODE_wasserstein` and
  `exists_oscillating_neuralODE_wasserstein_lt` approximate any piecewise-constant-in-time
  vector field $Q$ taking values in $\mathcal{F}_d$ (`singleLayerVectorSet σ d`) by concatenating
  high-frequency oscillating single-unit neural ODE controls (`PiecewiseConstantControls d T`),
  establishing unconditional uniqueness and uniform $W_2$ convergence on $[0, T]$.
* **Theorem 4.1 (`\label{thm:MR}`):** `neuralODE_trajectory_approx` combines Propositions 4.5,
  4.6, and 4.8 via the $W_2$ triangle inequality to approximate any weak solution $\mu$ of
  `\eqref{eq:cteq}` within arbitrary
  $\sup_{t \in [0, T]} W_2(\mu^\varepsilon_t, \mu_t) \le \varepsilon$ by piecewise-constant neural
  ODE controls $(A^\varepsilon, W^\varepsilon, \theta^\varepsilon)$ with unique weak solutions
  $\mu^\varepsilon$.
* **Corollary 4.2 (`\label{cor:appctr}`):** `neuralODE_approx_controllable` combines the
  smooth-transport controllability theorem (`exists_smooth_vectorField_transport_wasserstein_le`,
  Duprez–Morancey–Rossi 2019, Prop. 3.1) with `neuralODE_trajectory_approx` to prove
  approximate controllability in $W_2$ between compactly supported Lebesgue-absolutely-continuous
  probability measures on $\mathbb{R}^d$.
* **Unconditional admissibility & non-vacuity witnesses:**
  `isAdmissibleActivation_logisticActivation` establishes Assumption 3.2 unconditionally for
  `logisticActivation` in every dimension `d` via Cybenko's universal approximation theorem;
  `nonvacuity_neuralODE_logistic_2d` and `nonvacuity_neuralODE_approx_controllable_2d` provide
  unconditional concrete 2D joint-hypothesis witnesses for Theorem 4.1 and Corollary 4.2.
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

/-! ### Section 1: Oscillating single-unit approximation (Proposition 4.8) -/

section OscillatingSingleUnit

private lemma intervalIntegral_eq_sum_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    {f : ℝ → E} (hf : ∀ k : Fin K, IntervalIntegrable f volume (tk k.castSucc) (tk k.succ)) :
    ∫ t in (0 : ℝ)..T, f t =
      ∑ k : Fin K, ∫ t in (tk k.castSucc)..(tk k.succ), f t := by
  let g : ℕ → ℝ := fun n ↦ tk ⟨min n K, Nat.lt_succ_of_le (min_le_right n K)⟩
  have hg0 : g 0 = 0 := by
    have h0 : (⟨min 0 K, Nat.lt_succ_of_le (min_le_right 0 K)⟩ : Fin (K + 1)) = 0 :=
      Fin.ext (Nat.zero_min K)
    change tk ⟨min 0 K, Nat.lt_succ_of_le (min_le_right 0 K)⟩ = 0
    rw [h0, htk0]
  have hgK : g K = T :=
    (congrArg tk (Fin.ext (min_self K))).trans htkT
  have hg_cast (k : Fin K) : g k.1 = tk k.castSucc :=
    congrArg tk (Fin.ext (Nat.min_eq_left k.isLt.le))
  have hg_succ (k : Fin K) : g (k.1 + 1) = tk k.succ :=
    congrArg tk (Fin.ext (Nat.min_eq_left k.isLt))
  have hsum : (∑ k ∈ Finset.range K, ∫ t in (g k)..(g (k + 1)), f t) = ∫ t in (0 : ℝ)..T, f t := by
    rw [← hg0, ← hgK]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
    rw [hg_cast ⟨k, hk⟩, hg_succ ⟨k, hk⟩]
    exact hf ⟨k, hk⟩
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hg_cast k, hg_succ k]

private noncomputable def concatOscPiece {d K : ℕ}
    {tk : Fin (K + 1) → ℝ} (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) (N : ℕ) (k : Fin K) :
    PiecewiseConstantControls d (tk k.succ - tk k.castSucc) :=
  oscillatingControls (hmk k) (Ak k) (Wk k) (θk k)
    (sub_pos.2 (hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1)))) (N + 1) (Nat.succ_pos N)

private noncomputable def concatOscControls {d K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) (N : ℕ) :
    PiecewiseConstantControls d T :=
  { A := fun t ↦
      piecewiseFromPartition hK tk
        (fun k s ↦ (concatOscPiece hmono hmk Ak Wk θk N k).A (s - tk k.castSucc)) t t
    W := fun t ↦
      piecewiseFromPartition hK tk
        (fun k s ↦ (concatOscPiece hmono hmk Ak Wk θk N k).W (s - tk k.castSucc)) t t
    θ := fun t ↦
      piecewiseFromPartition hK tk
        (fun k s ↦ (concatOscPiece hmono hmk Ak Wk θk N k).θ (s - tk k.castSucc)) t t
    piecewise_A := isPiecewiseConstantOn_concat hK htk0 htkT hmono _
      (fun k ↦ (concatOscPiece hmono hmk Ak Wk θk N k).piecewise_A)
    piecewise_W := isPiecewiseConstantOn_concat hK htk0 htkT hmono _
      (fun k ↦ (concatOscPiece hmono hmk Ak Wk θk N k).piecewise_W)
    piecewise_θ := isPiecewiseConstantOn_concat hK htk0 htkT hmono _
      (fun k ↦ (concatOscPiece hmono hmk Ak Wk θk N k).piecewise_θ) }

private noncomputable def concatOscVF {d K : ℕ} (σ : ℝ → ℝ) (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) (N : ℕ) : VF d :=
  controlVectorField σ
    (concatOscControls hK htk0 htkT hmono hmk Ak Wk θk N).A
    (concatOscControls hK htk0 htkT hmono hmk Ak Wk θk N).W
    (concatOscControls hK htk0 htkT hmono hmk Ak Wk θk N).θ

private lemma concatOscVF_piece {d K : ℕ} (σ : ℝ → ℝ) (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) (N : ℕ) {k : Fin K} {t : ℝ}
    (ht : t ∈ partitionCell tk k) (x : Vec d) :
    concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t x =
      controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
        (concatOscPiece hmono hmk Ak Wk θk N k).W
        (concatOscPiece hmono hmk Ak Wk θk N k).θ (t - tk k.castSucc) x := by
  simp only [concatOscVF, controlVectorField_apply, concatOscControls,
    piecewiseFromPartition_eq_of_mem hK hmono _ ht]

private lemma concatOscVF_not_mem {d K : ℕ} (σ : ℝ → ℝ) (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) (N : ℕ) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) T) (x : Vec d) :
    concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t x = 0 := by
  have hex_not : ¬ ∃ k : Fin K, t ∈ partitionCell tk k := by
    rintro ⟨k, hk⟩
    exact ht (partitionCell_subset_Icc htk0 htkT hmono k hk)
  have hs_not : t - tk (⟨0, hK⟩ : Fin K).castSucc ∉
      Icc (0 : ℝ) (tk (⟨0, hK⟩ : Fin K).succ - tk (⟨0, hK⟩ : Fin K).castSucc) := by
    intro hs
    have h0 : (⟨0, hK⟩ : Fin K).castSucc = 0 := rfl
    have h1 : tk (⟨0, hK⟩ : Fin K).succ ≤ T := htkT ▸ hmono.monotone (Fin.le_last _)
    simp only [h0, htk0, sub_zero] at hs
    exact ht ⟨hs.1, hs.2.trans h1⟩
  have hbase :
      concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t x =
        controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N ⟨0, hK⟩).A
          (concatOscPiece hmono hmk Ak Wk θk N ⟨0, hK⟩).W
          (concatOscPiece hmono hmk Ak Wk θk N ⟨0, hK⟩).θ
          (t - tk (⟨0, hK⟩ : Fin K).castSucc) x := by
    simp only [concatOscVF, controlVectorField_apply, concatOscControls,
      piecewiseFromPartition_eq_default_of_not_exists hK _ hex_not]
  rw [hbase, concatOscPiece, controlVectorField_oscillatingControls_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hs_not)]

private lemma lipschitzWith_concatOscVF {d K : ℕ} {σ : ℝ → ℝ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) {L_pair : ∀ k, Fin (mk k) → ℝ≥0}
    (hL_pair : ∀ k i,
      LipschitzWith (L_pair k i) (neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i)))
    {L_all : ℝ≥0}
    (hL_all : (∑ k : Fin K, ∑ i : Fin (mk k), L_pair k i) ≤ L_all) (N : ℕ) (t : ℝ) :
    LipschitzWith L_all (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t) := by
  classical
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · obtain ⟨k, hk⟩ := exists_mem_partitionCell_of_mem_Icc hK htk0 htkT ht
    have hk_icc := partitionCell_subset_Icc_pair tk k hk
    have hs_mem : t - tk k.castSucc ∈ Icc (0 : ℝ) (tk k.succ - tk k.castSucc) :=
      ⟨by linarith [hk_icc.1], by linarith [hk_icc.2]⟩
    let idx := uniformGridIndex (tk k.succ - tk k.castSucc) (mk k * (N + 1)) (t - tk k.castSucc)
    let i : Fin (mk k) := ⟨idx % mk k, Nat.mod_lt _ (hmk k)⟩
    have heq_f :
        concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t =
          neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i) := by
      ext x
      rw [concatOscVF_piece σ hK htk0 htkT hmono hmk Ak Wk θk N hk x, concatOscPiece,
        controlVectorField_oscillatingControls_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hs_mem h)]
    rw [heq_f]
    refine (hL_pair k i).weaken ?_
    calc L_pair k i ≤ ∑ j : Fin (mk k), L_pair k j :=
          Finset.single_le_sum (f := fun j : Fin (mk k) ↦ L_pair k j)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      _ ≤ ∑ k' : Fin K, ∑ j : Fin (mk k'), L_pair k' j :=
          Finset.single_le_sum (f := fun k' : Fin K ↦ ∑ j : Fin (mk k'), L_pair k' j)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le) (Finset.mem_univ k)
      _ ≤ L_all := hL_all
  · have heq_0 : concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t = fun _ ↦ 0 := by
      funext x
      exact concatOscVF_not_mem σ hK htk0 htkT hmono hmk Ak Wk θk N ht x
    rw [heq_0]
    exact (LipschitzWith.const (0 : Vec d)).weaken zero_le

private lemma norm_concatOscVF_zero_le {d K : ℕ} (σ : ℝ → ℝ) (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) {B₀ : ℝ}
    (hB₀ : (∑ k : Fin K, ∑ i : Fin (mk k),
      ‖neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i) 0‖) ≤ B₀)
    (hB₀0 : 0 ≤ B₀) (N : ℕ) (t : ℝ) :
    ‖concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t 0‖ ≤ B₀ := by
  classical
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · obtain ⟨k, hk⟩ := exists_mem_partitionCell_of_mem_Icc hK htk0 htkT ht
    have hk_icc := partitionCell_subset_Icc_pair tk k hk
    have hs_mem : t - tk k.castSucc ∈ Icc (0 : ℝ) (tk k.succ - tk k.castSucc) :=
      ⟨by linarith [hk_icc.1], by linarith [hk_icc.2]⟩
    let idx := uniformGridIndex (tk k.succ - tk k.castSucc) (mk k * (N + 1)) (t - tk k.castSucc)
    let i : Fin (mk k) := ⟨idx % mk k, Nat.mod_lt _ (hmk k)⟩
    have heq_f :
        concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t 0 =
          neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i) 0 := by
      rw [concatOscVF_piece σ hK htk0 htkT hmono hmk Ak Wk θk N hk 0, concatOscPiece,
        controlVectorField_oscillatingControls_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hs_mem h)]
    rw [heq_f]
    have h1 :
        ‖neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i) 0‖ ≤
          ∑ j : Fin (mk k), ‖neuralODEField σ ((mk k : ℝ) • Ak k j) (Wk k j) (θk k j) 0‖ :=
      Finset.single_le_sum (f := fun j : Fin (mk k) ↦
        ‖neuralODEField σ ((mk k : ℝ) • Ak k j) (Wk k j) (θk k j) 0‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h2 :
        (∑ j : Fin (mk k), ‖neuralODEField σ ((mk k : ℝ) • Ak k j) (Wk k j) (θk k j) 0‖) ≤
          ∑ k' : Fin K, ∑ j : Fin (mk k'),
            ‖neuralODEField σ ((mk k' : ℝ) • Ak k' j) (Wk k' j) (θk k' j) 0‖ :=
      Finset.single_le_sum
        (f := fun k' : Fin K ↦
          ∑ j : Fin (mk k'), ‖neuralODEField σ ((mk k' : ℝ) • Ak k' j) (Wk k' j) (θk k' j) 0‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    exact (h1.trans h2).trans hB₀
  · rw [concatOscVF_not_mem σ hK htk0 htkT hmono hmk Ak Wk θk N ht 0, norm_zero]
    exact hB₀0

private lemma measurable_uncurry_concatOscVF {d K : ℕ} {σ : ℝ → ℝ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) {L_all : ℝ≥0}
    (hlip : ∀ N t, LipschitzWith L_all (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t))
    (N : ℕ) :
    Measurable (uncurry (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N)) := by
  classical
  have hQN_pc :
      IsPiecewiseConstantOn (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N) T := by
    have heq :
        concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N =
        fun t ↦ piecewiseFromPartition hK tk
          (fun k s ↦ controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
            (concatOscPiece hmono hmk Ak Wk θk N k).W
            (concatOscPiece hmono hmk Ak Wk θk N k).θ (s - tk k.castSucc)) t t := by
      ext t x
      by_cases ht : ∃ k : Fin K, t ∈ partitionCell tk k
      · obtain ⟨k, hk⟩ := ht
        rw [concatOscVF_piece σ hK htk0 htkT hmono hmk Ak Wk θk N hk x,
          piecewiseFromPartition_eq_of_mem hK hmono _ hk]
      · simp only [concatOscVF, controlVectorField_apply, concatOscControls,
          piecewiseFromPartition_eq_default_of_not_exists hK _ ht]
    rw [heq]
    refine isPiecewiseConstantOn_concat hK htk0 htkT hmono
      (fun k ↦ controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
        (concatOscPiece hmono hmk Ak Wk θk N k).W
        (concatOscPiece hmono hmk Ak Wk θk N k).θ) fun k ↦ ?_
    have hΔ : 0 < tk k.succ - tk k.castSucc :=
      sub_pos.2 (hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1)))
    have h_piece_eq :
        controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
          (concatOscPiece hmono hmk Ak Wk θk N k).W
          (concatOscPiece hmono hmk Ak Wk θk N k).θ =
        fun s ↦ if s ∈ Icc (0 : ℝ) (tk k.succ - tk k.castSucc) then
          (fun j (x : Vec d) ↦ neuralODEField σ
            ((mk k : ℝ) • Ak k ⟨j % mk k, Nat.mod_lt _ (hmk k)⟩)
            (Wk k ⟨j % mk k, Nat.mod_lt _ (hmk k)⟩)
            (θk k ⟨j % mk k, Nat.mod_lt _ (hmk k)⟩) x)
            (uniformGridIndex (tk k.succ - tk k.castSucc) (mk k * (N + 1)) s)
        else 0 := by
      funext s x
      rw [concatOscPiece, controlVectorField_oscillatingControls_apply]
      split_ifs <;> rfl
    rw [h_piece_eq]
    exact isPiecewiseConstantOn_uniformGrid
      (fun j (x : Vec d) ↦ neuralODEField σ
        ((mk k : ℝ) • Ak k ⟨j % mk k, Nat.mod_lt _ (hmk k)⟩)
        (Wk k ⟨j % mk k, Nat.mod_lt _ (hmk k)⟩)
        (θk k ⟨j % mk k, Nat.mod_lt _ (hmk k)⟩) x)
      hΔ (Nat.mul_pos (hmk k) (Nat.succ_pos N))
  obtain ⟨M, s_g, c_g, hM, hs0, hsT, hsmono, hgp⟩ := hQN_pc
  let QN_in : VF d := piecewiseFromPartition hM s_g c_g
  have hc_cont (j : Fin M) : Continuous (c_g j) := by
    have hcell := left_mem_partitionCell hsmono j
    have h_eq : c_g j = concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N (s_g j.castSucc) := by
      rw [partitionCell_def] at hcell
      split_ifs at hcell with hj1
      · exact ((hgp j (s_g j.castSucc)).1 hj1 hcell).symm
      · exact ((hgp j (s_g j.castSucc)).2 (by omega) hcell).symm
    rw [h_eq]; exact (hlip N _).continuous
  have heq_all :
      uncurry (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N) =
      fun p : ℝ × Vec d ↦ if p.1 ∈ Icc (0 : ℝ) T then uncurry QN_in p else 0 := by
    funext ⟨t, x⟩
    dsimp only [uncurry]
    split_ifs with ht
    · obtain ⟨j, hj⟩ := exists_mem_partitionCell_of_mem_Icc hM hs0 hsT ht
      dsimp only [QN_in]
      rw [piecewiseFromPartition_eq_of_mem hM hsmono c_g hj]
      rw [partitionCell_def] at hj
      split_ifs at hj with hj1
      · exact congrFun ((hgp j t).1 hj1 hj) x
      · exact congrFun ((hgp j t).2 (by omega) hj) x
    · exact concatOscVF_not_mem σ hK htk0 htkT hmono hmk Ak Wk θk N ht x
  rw [heq_all]
  exact (measurable_uncurry_piecewiseFromPartition hM hs0 hsT hsmono hc_cont).ite
    (measurableSet_Icc.preimage measurable_fst) measurable_const

private lemma tendsto_concatOscVF_weak_l1 {d K : ℕ} (σ : ℝ → ℝ) (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (hT : 0 < T) (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ) (θk : ∀ k, Fin (mk k) → Vec d)
    {ck : Fin K → Vec d → Vec d}
    (hck_eq : ∀ k, ck k = fun x ↦ ∑ i : Fin (mk k), neuralODEField σ (Ak k i) (Wk k i) (θk k i) x)
    {R : ℝ} (hR0 : 0 ≤ R) {B : ℝ}
    (hB_QN : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R,
      ‖concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N t x‖ ≤ B)
    (hB_Q0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R,
      ‖piecewiseFromPartition hK tk ck t x‖ ≤ B)
    (hQN_lip : ∀ N, IsCaratheodoryUniformLip (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N) T)
    (hQ0_lip : IsCaratheodoryUniformLip (piecewiseFromPartition hK tk ck) T)
    (x : Vec d) {φ : ℝ → Vec d} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ M_φ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖φ t‖ ≤ M_φ) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R
        (concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N) t x))
      atTop (𝓝 (∫ t in (0 : ℝ)..T,
        inner ℝ (φ t) (radiallyClampedVecField R (piecewiseFromPartition hK tk ck) t x))) := by
  obtain ⟨M_φ, hφ_bdd⟩ := hφ_bdd
  let z : Vec d := projBall R x
  have hz_ball : z ∈ closedBall (0 : Vec d) R := by
    rw [mem_closedBall, dist_zero_right]; exact norm_projBall_le hR0 x
  let φ' : ℝ → Vec d := Set.indicator (Icc (0 : ℝ) T) φ
  have hφ'_meas : Measurable φ' := hφ_meas.indicator measurableSet_Icc
  have hφ'_bdd : ∀ t : ℝ, ‖φ' t‖ ≤ max M_φ 0 := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · simp only [φ', indicator_of_mem ht]
      exact (hφ_bdd t ht).trans (le_max_left _ _)
    · simp only [φ', indicator_of_notMem ht, norm_zero, le_max_right]
  have hMφ0 : 0 ≤ max M_φ 0 := le_max_right _ _
  have h_int_0T (W : VF d) (hW_lip : IsCaratheodoryUniformLip W T)
      (hW_B : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ closedBall (0 : Vec d) R, ‖W t y‖ ≤ B) :
      IntervalIntegrable (fun t : ℝ ↦ inner ℝ (φ' t) (W t z)) volume 0 T := by
    have hmeas_g : Measurable fun t : ℝ ↦ inner ℝ (φ' t) (W t z) :=
      continuous_inner.measurable.comp (hφ'_meas.prodMk (hW_lip.1 z))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine IntegrableOn.of_bound (by simp) hmeas_g.aestronglyMeasurable (max M_φ 0 * B) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    calc |inner ℝ (φ' t) (W t z)|
        ≤ ‖φ' t‖ * ‖W t z‖ := abs_real_inner_le_norm _ _
      _ ≤ max M_φ 0 * B :=
          mul_le_mul (hφ'_bdd t) (hW_B t (Ioc_subset_Icc_self ht) z hz_ball)
            (norm_nonneg _) hMφ0
  have h_sub_cell (k : Fin K) : uIcc (tk k.castSucc) (tk k.succ) ⊆ uIcc (0 : ℝ) T := by
    have hΔ : 0 < tk k.succ - tk k.castSucc :=
      sub_pos.2 (hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1)))
    have ha0 : 0 ≤ tk k.castSucc := htk0 ▸ hmono.monotone (Fin.zero_le _)
    have hbT : tk k.succ ≤ T := htkT ▸ hmono.monotone (Fin.le_last _)
    rw [uIcc_of_le (sub_nonneg.1 hΔ.le), uIcc_of_le hT.le]
    exact Icc_subset_Icc ha0 hbT
  have h_split_W (W : VF d) (hW_lip : IsCaratheodoryUniformLip W T)
      (hW_B : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ closedBall (0 : Vec d) R, ‖W t y‖ ≤ B) :
      (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R W t x)) =
      ∑ k : Fin K, ∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (W t z) := by
    have hcongr_φ :
        (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R W t x)) =
        ∫ t in (0 : ℝ)..T, inner ℝ (φ' t) (W t z) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le]
      filter_upwards with t ht
      dsimp only [φ']
      rw [radiallyClampedVecField_def, indicator_of_mem (Ioc_subset_Icc_self ht)]
    rw [hcongr_φ]
    exact intervalIntegral_eq_sum_partition htk0 htkT
      fun k ↦ (h_int_0T W hW_lip hW_B).mono_set (h_sub_cell k)
  let QN (N : ℕ) : VF d := concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N
  let Q0 : VF d := piecewiseFromPartition hK tk ck
  have h_lhs :
      (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R (QN N) t x)) =
      fun N ↦ ∑ k : Fin K, ∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (QN N t z) :=
    funext fun N ↦ h_split_W (QN N) (hQN_lip N) (hB_QN N)
  have h_rhs :
      (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R Q0 t x)) =
      ∑ k : Fin K, ∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (Q0 t z) :=
    h_split_W Q0 hQ0_lip hB_Q0
  rw [h_lhs, h_rhs]
  have h_term (k : Fin K) :
      Tendsto (fun N ↦ ∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (QN N t z))
        atTop (𝓝 (∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (Q0 t z))) := by
    have hΔ : 0 < tk k.succ - tk k.castSucc :=
      sub_pos.2 (hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1)))
    have h_le_k : tk k.castSucc ≤ tk k.succ :=
      (hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))).le
    have h_piece_lhs (N : ℕ) :
        (∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (QN N t z)) =
        ∫ s in (0 : ℝ)..(tk k.succ - tk k.castSucc),
          inner ℝ (φ' (s + tk k.castSucc))
            (controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
              (concatOscPiece hmono hmk Ak Wk θk N k).W
              (concatOscPiece hmono hmk Ak Wk θk N k).θ s z) := by
      have h_congr :
          (∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (QN N t z)) =
          ∫ t in (tk k.castSucc)..(tk k.succ),
            inner ℝ (φ' t) (controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
              (concatOscPiece hmono hmk Ak Wk θk N k).W
              (concatOscPiece hmono hmk Ak Wk θk N k).θ (t - tk k.castSucc) z) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le h_le_k]
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (tk k.succ))] with t hne hmem
        have ht_cell : t ∈ partitionCell tk k :=
          Ico_subset_partitionCell tk k ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩
        dsimp only [QN]
        rw [concatOscVF_piece σ hK htk0 htkT hmono hmk Ak Wk θk N ht_cell z]
      have h_shift := intervalIntegral.integral_comp_add_right
        (fun t ↦ inner ℝ (φ' t)
          (controlVectorField σ (concatOscPiece hmono hmk Ak Wk θk N k).A
            (concatOscPiece hmono hmk Ak Wk θk N k).W
            (concatOscPiece hmono hmk Ak Wk θk N k).θ (t - tk k.castSucc) z)) (tk k.castSucc)
        (a := (0 : ℝ)) (b := tk k.succ - tk k.castSucc)
      simp only [zero_add, sub_add_cancel, add_sub_cancel_right] at h_shift
      exact h_congr.trans h_shift.symm
    have h_piece_rhs :
        (∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (Q0 t z)) =
        ∫ s in (0 : ℝ)..(tk k.succ - tk k.castSucc),
          inner ℝ (φ' (s + tk k.castSucc))
            (∑ i : Fin (mk k), neuralODEField σ (Ak k i) (Wk k i) (θk k i) z) := by
      have h_congr :
          (∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (Q0 t z)) =
          ∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (ck k z) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le h_le_k]
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (tk k.succ))] with t hne hmem
        have ht_cell : t ∈ partitionCell tk k :=
          Ico_subset_partitionCell tk k ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩
        dsimp only [Q0]
        rw [piecewiseFromPartition_eq_of_mem hK hmono ck ht_cell]
      have h_shift := intervalIntegral.integral_comp_add_right
        (fun t ↦ inner ℝ (φ' t) (ck k z)) (tk k.castSucc)
        (a := (0 : ℝ)) (b := tk k.succ - tk k.castSucc)
      simp only [zero_add, sub_add_cancel] at h_shift
      rw [h_congr, ← h_shift, hck_eq k]
    have h_rewrite_k :
        (fun N ↦ ∫ t in (tk k.castSucc)..(tk k.succ), inner ℝ (φ' t) (QN N t z)) =
        fun N ↦ ∫ s in (0 : ℝ)..(tk k.succ - tk k.castSucc),
          inner ℝ (φ' (s + tk k.castSucc))
            (controlVectorField σ (oscillatingControls (hmk k) (Ak k) (Wk k) (θk k) hΔ
              (N + 1) (Nat.succ_pos N)).A
              (oscillatingControls (hmk k) (Ak k) (Wk k) (θk k) hΔ
                (N + 1) (Nat.succ_pos N)).W
              (oscillatingControls (hmk k) (Ak k) (Wk k) (θk k) hΔ
                (N + 1) (Nat.succ_pos N)).θ s z) :=
      funext h_piece_lhs
    rw [h_rewrite_k, h_piece_rhs]
    exact tendsto_weak_oscillatingControlField σ (hmk k) (Ak k) (Wk k) (θk k)
      hΔ z (hφ'_meas.comp (measurable_id.add_const _)) ⟨max M_φ 0, fun s ↦ hφ'_bdd _⟩
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (h_term k).add ih

private lemma tendsto_wasserstein_of_approx_vf {d : ℕ} {T : ℝ} (hT : 0 < T)
    {QN : ℕ → VF d} {Q0 : VF d} {L_all : ℝ≥0} {B₀ r₀ R B : ℝ}
    (hB₀0 : 0 ≤ B₀) (hr₀ : 0 ≤ r₀)
    (hR_eq : R = (r₀ + B₀ * T) * Real.exp ((L_all : ℝ) * T) + 1)
    (hR0 : 0 ≤ R) (hB0 : 0 ≤ B)
    (hQN_lip_all : ∀ N t, LipschitzWith L_all (QN N t))
    (hQ0_lip_all : ∀ t, LipschitzWith L_all (Q0 t))
    (hQN_lin : ∀ N t x, ‖QN N t x‖ ≤ (L_all : ℝ) * ‖x‖ + B₀)
    (hQ0_lin : ∀ t x, ‖Q0 t x‖ ≤ (L_all : ℝ) * ‖x‖ + B₀)
    (hB_QN : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖QN N t x‖ ≤ B)
    (hB_Q0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖Q0 t x‖ ≤ B)
    (hQN_lip : ∀ N, IsCaratheodoryUniformLip (QN N) T)
    (hQ0_lip : IsCaratheodoryUniformLip Q0 T)
    {μ₀ : W2 d} (hsupp₀ : ((μ₀ : Prob d) : Meas d).support ⊆ closedBall (0 : Vec d) r₀)
    {μ : ℝ → W2 d} (hsol_Q0 : IsWeakContinuitySolution Q0 T μ₀ μ)
    (hweak : ∀ x : Vec d, ∀ φ : ℝ → Vec d, Measurable φ →
      (∃ M_φ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖φ t‖ ≤ M_φ) →
      Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R (QN N) t x))
        atTop (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (radiallyClampedVecField R Q0 t x)))) :
    ∃ μ_N : ℕ → ℝ → W2 d,
      (∀ N : ℕ, IsWeakContinuitySolution (QN N) T μ₀ (μ_N N) ∧
        ∀ μ' : ℝ → W2 d, IsWeakContinuitySolution (QN N) T μ₀ μ' →
          ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t) ∧
      Tendsto (fun N ↦ sSup ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝 0) := by
  let μ_N (N : ℕ) : ℝ → W2 d :=
    caratheodoryMeasureCurve hT.le
      (isCaratheodoryUniformLip_radiallyClamped (hQN_lip N) hR0)
      (isUniformlyBoundedOn_radiallyClamped hR0 hB0 (hB_QN N)) μ₀
  have hsol_N (N : ℕ) : IsWeakContinuitySolution (QN N) T μ₀ (μ_N N) :=
    isWeakContinuitySolution_of_radiallyClamped_linear hT (hQN_lip N) hr₀ hsupp₀
      L_all.coe_nonneg hB₀0 hR_eq hB0 (hB_QN N) (fun t _ x _ ↦ hQN_lin N t x)
  have huniq_N (N : ℕ) : ∀ μ' : ℝ → W2 d, IsWeakContinuitySolution (QN N) T μ₀ μ' →
      ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t := fun μ' hμ' t ht ↦ by
    have h1 := eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
      hT (hQN_lip N) L_all.coe_nonneg hB₀0 (fun r _ x ↦ hQN_lin N r x) hμ' ht
    have h2 := eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
      hT (hQN_lip N) L_all.coe_nonneg hB₀0 (fun r _ x ↦ hQN_lin N r x) (hsol_N N) ht
    exact h1.trans h2.symm
  let μ_ref : ℝ → W2 d :=
    caratheodoryMeasureCurve hT.le
      (isCaratheodoryUniformLip_radiallyClamped hQ0_lip hR0)
      (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB_Q0) μ₀
  have hsol_ref : IsWeakContinuitySolution Q0 T μ₀ μ_ref :=
    isWeakContinuitySolution_of_radiallyClamped_linear hT hQ0_lip hr₀ hsupp₀
      L_all.coe_nonneg hB₀0 hR_eq hB0 hB_Q0 (fun t _ x _ ↦ hQ0_lin t x)
  have heq_μ : ∀ t ∈ Icc (0 : ℝ) T, μ t = μ_ref t := by
    have h1 : ∀ t ∈ Icc (0 : ℝ) T,
        μ t = caratheodoryLinearGrowthMeasureCurve hT.le hQ0_lip L_all.coe_nonneg hB₀0
          (fun r _ x ↦ hQ0_lin r x) μ₀ t :=
      fun t ht ↦ eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
        hT hQ0_lip L_all.coe_nonneg hB₀0 (fun r _ x ↦ hQ0_lin r x) hsol_Q0 ht
    have h2 : ∀ t ∈ Icc (0 : ℝ) T,
        μ_ref t = caratheodoryLinearGrowthMeasureCurve hT.le hQ0_lip L_all.coe_nonneg hB₀0
          (fun r _ x ↦ hQ0_lin r x) μ₀ t :=
      fun t ht ↦ eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
        hT hQ0_lip L_all.coe_nonneg hB₀0 (fun r _ x ↦ hQ0_lin r x) hsol_ref ht
    exact fun t ht ↦ (h1 t ht).trans (h2 t ht).symm
  have h_lim := tendsto_sup_wassersteinDist_of_tendsto_weak_l1 (L := L_all) (C := B)
    hT
    (isCaratheodoryUniformLip_radiallyClamped hQ0_lip hR0)
    (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB_Q0)
    (fun N ↦ isCaratheodoryUniformLip_radiallyClamped (hQN_lip N) hR0)
    (fun N ↦ isUniformlyBoundedOn_radiallyClamped hR0 hB0 (hB_QN N))
    (fun t _ ↦ ((hQ0_lip_all t).comp (lipschitzWith_projBall (d := d) hR0)).weaken
      (mul_one L_all).le)
    (fun N t _ ↦ ((hQN_lip_all N t).comp (lipschitzWith_projBall (d := d) hR0)).weaken
      (mul_one L_all).le)
    hB0
    (fun t ht x ↦ hB_Q0 t ht (projBall R x)
      (by rw [mem_closedBall, dist_zero_right]; exact norm_projBall_le hR0 x))
    (fun N t ht x ↦ hB_QN N t ht (projBall R x)
      (by rw [mem_closedBall, dist_zero_right]; exact norm_projBall_le hR0 x))
    hweak
    μ₀
  refine ⟨μ_N, fun N ↦ ⟨hsol_N N, huniq_N N⟩, ?_⟩
  have himg (N : ℕ) :
      ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T) =
      ((fun t ↦ dist (μ_N N t) (μ_ref t)) '' Icc (0 : ℝ) T) := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [heq_μ t ht]⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [heq_μ t ht]⟩
  simpa only [himg] using h_lim.1

private lemma concatOscVF_eq {d K : ℕ} (σ : ℝ → ℝ) (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ)
    (θk : ∀ k, Fin (mk k) → Vec d) (N : ℕ) :
    concatOscVF σ hK htk0 htkT hmono hmk Ak Wk θk N =
      controlVectorField σ (concatOscControls hK htk0 htkT hmono hmk Ak Wk θk N).A
        (concatOscControls hK htk0 htkT hmono hmk Ak Wk θk N).W
        (concatOscControls hK htk0 htkT hmono hmk Ak Wk θk N).θ :=
  rfl

private lemma vf_caratheodory_props {d : ℕ} {T : ℝ} {Q : VF d} {L_all : ℝ≥0} {B₀ R B : ℝ}
    (hB_eq : B = (L_all : ℝ) * R + B₀)
    (hQ_lip_all : ∀ t, LipschitzWith L_all (Q t))
    (hQ_zero_le : ∀ t, ‖Q t 0‖ ≤ B₀)
    (hQ_meas : Measurable (uncurry Q)) :
    (∀ t x, ‖Q t x‖ ≤ (L_all : ℝ) * ‖x‖ + B₀) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖Q t x‖ ≤ B) ∧
    IsCaratheodoryUniformLip Q T := by
  have hQ_lin (t : ℝ) (x : Vec d) : ‖Q t x‖ ≤ (L_all : ℝ) * ‖x‖ + B₀ := by
    have hlip : ‖Q t x - Q t 0‖ ≤ (L_all : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using (hQ_lip_all t).dist_le_mul x 0
    have htri : ‖Q t x‖ ≤ ‖Q t x - Q t 0‖ + ‖Q t 0‖ := by
      have h := norm_le_insert' (Q t x) (Q t 0)
      linarith
    linarith [htri, hlip, hQ_zero_le t]
  have hB_Q : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖Q t x‖ ≤ B := by
    intro t _ x hxR
    rw [mem_closedBall, dist_zero_right] at hxR
    calc ‖Q t x‖ ≤ (L_all : ℝ) * ‖x‖ + B₀ := hQ_lin t x
      _ ≤ (L_all : ℝ) * R + B₀ := by gcongr
      _ = B := hB_eq.symm
  have hQ_lip : IsCaratheodoryUniformLip Q T :=
    ⟨fun x ↦ hQ_meas.comp (measurable_id.prodMk measurable_const),
      ⟨L_all, fun t _ ↦ hQ_lip_all t⟩⟩
  exact ⟨hQ_lin, hB_Q, hQ_lip⟩

private lemma lipschitzWith_piecewiseFromPartition {d K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} (hmono : StrictMono tk) {ck : Fin K → Vec d → Vec d}
    {L_ck : Fin K → ℝ≥0} (hL_ck : ∀ k, LipschitzWith (L_ck k) (ck k))
    {L_all : ℝ≥0} (hL_ck_le : ∀ k : Fin K, L_ck k ≤ L_all) (t : ℝ) :
    LipschitzWith L_all (piecewiseFromPartition hK tk ck t) := by
  classical
  by_cases ht : ∃ k : Fin K, t ∈ partitionCell tk k
  · obtain ⟨k, hk⟩ := ht
    rw [piecewiseFromPartition_eq_of_mem hK hmono ck hk]
    exact (hL_ck k).weaken (hL_ck_le k)
  · rw [piecewiseFromPartition_eq_default_of_not_exists hK ck ht]
    exact (hL_ck ⟨0, hK⟩).weaken (hL_ck_le ⟨0, hK⟩)

private lemma norm_piecewiseFromPartition_zero_le {d K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} (hmono : StrictMono tk) {ck : Fin K → Vec d → Vec d}
    {B₀ : ℝ} (hB₀_ck : ∀ k : Fin K, ‖ck k 0‖ ≤ B₀) (t : ℝ) :
    ‖piecewiseFromPartition hK tk ck t 0‖ ≤ B₀ := by
  classical
  by_cases ht : ∃ k : Fin K, t ∈ partitionCell tk k
  · obtain ⟨k, hk⟩ := ht
    rw [piecewiseFromPartition_eq_of_mem hK hmono ck hk]
    exact hB₀_ck k
  · rw [piecewiseFromPartition_eq_default_of_not_exists hK ck ht]
    exact hB₀_ck ⟨0, hK⟩

private lemma tendsto_concatOscVF_wasserstein_aux {d K : ℕ} {σ : ℝ → ℝ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (hT : 0 < T) (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ) (θk : ∀ k, Fin (mk k) → Vec d)
    {ck : Fin K → Vec d → Vec d}
    (hck_eq : ∀ k, ck k = fun x ↦ ∑ i : Fin (mk k), neuralODEField σ (Ak k i) (Wk k i) (θk k i) x)
    {L_pair : ∀ k, Fin (mk k) → ℝ≥0}
    (hL_pair : ∀ k i,
      LipschitzWith (L_pair k i) (neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i)))
    {L_ck : Fin K → ℝ≥0} (hL_ck : ∀ k, LipschitzWith (L_ck k) (ck k))
    {L_all : ℝ≥0} (hL_pair_le : (∑ k : Fin K, ∑ i : Fin (mk k), L_pair k i) ≤ L_all)
    (hL_ck_le : ∀ k : Fin K, L_ck k ≤ L_all)
    {B₀ : ℝ} (hB₀0 : 0 ≤ B₀)
    (hB₀_pair : (∑ k : Fin K, ∑ i : Fin (mk k),
      ‖neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i) 0‖) ≤ B₀)
    (hB₀_ck : ∀ k : Fin K, ‖ck k 0‖ ≤ B₀)
    {r₀ R B : ℝ} (hr₀ : 0 ≤ r₀)
    (hR_eq : R = (r₀ + B₀ * T) * Real.exp ((L_all : ℝ) * T) + 1) (hR0 : 0 ≤ R)
    (hB_eq : B = (L_all : ℝ) * R + B₀) (hB0 : 0 ≤ B)
    {μ₀ : W2 d} (hsupp₀ : ((μ₀ : Prob d) : Meas d).support ⊆ closedBall (0 : Vec d) r₀)
    {μ : ℝ → W2 d} (hsol_Q0 : IsWeakContinuitySolution (piecewiseFromPartition hK tk ck) T μ₀ μ) :
    ∃ (ctrl : ℕ → PiecewiseConstantControls d T) (μ_N : ℕ → ℝ → W2 d),
      (∀ N : ℕ,
        IsWeakContinuitySolution (controlVectorField σ (ctrl N).A (ctrl N).W (ctrl N).θ)
          T μ₀ (μ_N N) ∧
        ∀ μ' : ℝ → W2 d,
          IsWeakContinuitySolution (controlVectorField σ (ctrl N).A (ctrl N).W (ctrl N).θ)
            T μ₀ μ' → ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t) ∧
      Tendsto (fun N ↦ sSup ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝 0) := by
  have hQN_lip_all (N : ℕ) (t : ℝ) :=
    lipschitzWith_concatOscVF hK htk0 htkT hmono hmk Ak Wk θk hL_pair hL_pair_le N t
  have hQN_props (N : ℕ) := vf_caratheodory_props (T := T) hB_eq (hQN_lip_all N)
    (norm_concatOscVF_zero_le σ hK htk0 htkT hmono hmk Ak Wk θk hB₀_pair hB₀0 N)
    (measurable_uncurry_concatOscVF hK htk0 htkT hmono hmk Ak Wk θk hQN_lip_all N)
  have hQ0_lip_all := lipschitzWith_piecewiseFromPartition hK hmono hL_ck hL_ck_le
  have hQ0_props := vf_caratheodory_props (T := T) hB_eq hQ0_lip_all
    (norm_piecewiseFromPartition_zero_le hK hmono hB₀_ck)
    (measurable_uncurry_piecewiseFromPartition hK htk0 htkT hmono fun k ↦ (hL_ck k).continuous)
  obtain ⟨μ_N, hμ_sol, hμ_tend⟩ := tendsto_wasserstein_of_approx_vf hT hB₀0 hr₀ hR_eq hR0 hB0
    hQN_lip_all hQ0_lip_all (fun N ↦ (hQN_props N).1) hQ0_props.1
    (fun N ↦ (hQN_props N).2.1) hQ0_props.2.1 (fun N ↦ (hQN_props N).2.2) hQ0_props.2.2
    hsupp₀ hsol_Q0
    fun x φ hφ_meas hφ_bdd ↦
      tendsto_concatOscVF_weak_l1 σ hK hT htk0 htkT hmono hmk Ak Wk θk hck_eq
        hR0 (fun N ↦ (hQN_props N).2.1) hQ0_props.2.1 (fun N ↦ (hQN_props N).2.2) hQ0_props.2.2
        x hφ_meas hφ_bdd
  refine ⟨concatOscControls hK htk0 htkT hmono hmk Ak Wk θk, μ_N, fun N ↦ ?_, hμ_tend⟩
  rw [← concatOscVF_eq σ hK htk0 htkT hmono hmk Ak Wk θk N]
  exact hμ_sol N

private lemma tendsto_concatOscVF_wasserstein {d K : ℕ} {σ : ℝ → ℝ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (hT : 0 < T) (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) {mk : Fin K → ℕ} (hmk : ∀ k, 0 < mk k)
    (Ak Wk : ∀ k, Fin (mk k) → Matrix (Fin d) (Fin d) ℝ) (θk : ∀ k, Fin (mk k) → Vec d)
    {ck : Fin K → Vec d → Vec d}
    (hck_eq : ∀ k, ck k = fun x ↦ ∑ i : Fin (mk k), neuralODEField σ (Ak k i) (Wk k i) (θk k i) x)
    {L_pair : ∀ k, Fin (mk k) → ℝ≥0}
    (hL_pair : ∀ k i,
      LipschitzWith (L_pair k i) (neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i)))
    {L_ck : Fin K → ℝ≥0} (hL_ck : ∀ k, LipschitzWith (L_ck k) (ck k))
    {μ₀ : W2 d} (hsupp : HasCompactSupportMeasure μ₀)
    {μ : ℝ → W2 d} (hsol_Q0 : IsWeakContinuitySolution (piecewiseFromPartition hK tk ck) T μ₀ μ) :
    ∃ (ctrl : ℕ → PiecewiseConstantControls d T) (μ_N : ℕ → ℝ → W2 d),
      (∀ N : ℕ,
        IsWeakContinuitySolution (controlVectorField σ (ctrl N).A (ctrl N).W (ctrl N).θ)
          T μ₀ (μ_N N) ∧
        ∀ μ' : ℝ → W2 d,
          IsWeakContinuitySolution (controlVectorField σ (ctrl N).A (ctrl N).W (ctrl N).θ)
            T μ₀ μ' → ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t) ∧
      Tendsto (fun N ↦ sSup ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝 0) := by
  let L_all : ℝ≥0 :=
    (∑ k : Fin K, ∑ i : Fin (mk k), L_pair k i) + (∑ k : Fin K, L_ck k)
  let B₀ : ℝ :=
    (∑ k : Fin K, ∑ i : Fin (mk k),
      ‖neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i) 0‖) +
    (∑ k : Fin K, ‖ck k 0‖)
  let r₀ : ℝ := max (Classical.choose (hsupp.isBounded.subset_closedBall (0 : Vec d))) 0
  let R : ℝ := (r₀ + B₀ * T) * Real.exp ((L_all : ℝ) * T) + 1
  let B : ℝ := (L_all : ℝ) * R + B₀
  have hL_ck_le (k : Fin K) : L_ck k ≤ L_all :=
    (Finset.single_le_sum (f := fun k' : Fin K ↦ L_ck k')
      (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans le_add_self
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hB₀_ck (k : Fin K) : ‖ck k 0‖ ≤ B₀ :=
    (Finset.single_le_sum (f := fun k' : Fin K ↦ ‖ck k' 0‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hr₀ : 0 ≤ r₀ := le_max_right _ _
  have hsupp₀ : ((μ₀ : Prob d) : Meas d).support ⊆ closedBall (0 : Vec d) r₀ :=
    (Classical.choose_spec (hsupp.isBounded.subset_closedBall (0 : Vec d))).trans
      (closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := by positivity
  have hB0 : 0 ≤ B := by positivity
  exact tendsto_concatOscVF_wasserstein_aux hK hT htk0 htkT hmono hmk Ak Wk θk hck_eq
    hL_pair hL_ck le_self_add hL_ck_le hB₀0
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hB₀_ck
    hr₀ rfl hR0 rfl hB0 hsupp₀ hsol_Q0

/-- **Proposition 4.8 (`\label{prop:peri}`), sequence convergence:** given a piecewise-constant
in-time vector field `Q` taking values in $\mathcal{F}_d$ (`singleLayerVectorSet σ d`),
concatenating the rapidly oscillating single-unit neural ODE controls (`oscillatingControls`) over
each piece of `Q` produces piecewise-constant controls `ctrl N : PiecewiseConstantControls d T`
whose unique weak solutions `μ_N` converge uniformly in $W_2$ on `[0, T]` to the weak solution
`μ` of `Q`. -/
theorem tendsto_oscillating_neuralODE_wasserstein {d : ℕ} {σ : ℝ → ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hσ : IsAdmissibleActivation σ d)
    (hQ_pc : IsPiecewiseConstantOn Q T)
    (hQ_mem : ∀ t ∈ Icc (0 : ℝ) T, Q t ∈ singleLayerVectorSet σ d)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp : HasCompactSupportMeasure μ₀)
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution Q T μ₀ μ) :
    ∃ (ctrl : ℕ → PiecewiseConstantControls d T)
      (μ_N : ℕ → ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
      (∀ N : ℕ,
        IsWeakContinuitySolution
          (controlVectorField σ (ctrl N).A (ctrl N).W (ctrl N).θ) T μ₀ (μ_N N) ∧
        ∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          IsWeakContinuitySolution
            (controlVectorField σ (ctrl N).A (ctrl N).W (ctrl N).θ) T μ₀ μ' →
            ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_N N t) ∧
      Tendsto (fun N ↦ sSup ((fun t ↦ dist (μ_N N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝 0) := by
  obtain ⟨K_σ, hK_σ⟩ := hσ.1
  obtain ⟨K, tk, ck, hK, htk0, htkT, hmono, hpieces⟩ := hQ_pc
  have hck_mem (k : Fin K) : ck k ∈ singleLayerVectorSet σ d := by
    have hcell := left_mem_partitionCell hmono k
    have h_eq : ck k = Q (tk k.castSucc) := by
      rw [partitionCell_def] at hcell
      split_ifs at hcell with hk1
      · exact ((hpieces k (tk k.castSucc)).1 hk1 hcell).symm
      · exact ((hpieces k (tk k.castSucc)).2 (by omega) hcell).symm
    rw [h_eq]
    exact hQ_mem (tk k.castSucc)
      (partitionCell_subset_Icc htk0 htkT hmono k (left_mem_partitionCell hmono k))
  have hck_rep (k : Fin K) :
      ∃ (m : ℕ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → Vec d),
        0 < m ∧ ck k = fun x ↦ ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x := by
    obtain ⟨m₀, A₀, W₀, θ₀, hck_eq⟩ := hck_mem k
    rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, Nat.zero_lt_one, ?_⟩
      ext x j
      rw [hck_eq]
      simp
    · exact ⟨m₀, A₀, W₀, θ₀, hm₀, hck_eq⟩
  choose mk Ak Wk θk hmk hck_eq using hck_rep
  let L_pair (k : Fin K) (i : Fin (mk k)) : ℝ≥0 :=
    Classical.choose
      (lipschitzWith_neuralODEField hK_σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i))
  have hL_pair (k : Fin K) (i : Fin (mk k)) :
      LipschitzWith (L_pair k i) (neuralODEField σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i)) :=
    Classical.choose_spec
      (lipschitzWith_neuralODEField hK_σ ((mk k : ℝ) • Ak k i) (Wk k i) (θk k i))
  let L_ck (k : Fin K) : ℝ≥0 :=
    Classical.choose (lipschitzWith_sum_neuralODEField hK_σ (Ak k) (Wk k) (θk k))
  have hL_ck (k : Fin K) : LipschitzWith (L_ck k) (ck k) := by
    rw [hck_eq k]
    exact Classical.choose_spec (lipschitzWith_sum_neuralODEField hK_σ (Ak k) (Wk k) (θk k))
  have hQ0_lip_all (t : ℝ) :
      LipschitzWith (∑ k : Fin K, L_ck k) (piecewiseFromPartition hK tk ck t) := by
    classical
    by_cases ht : ∃ k : Fin K, t ∈ partitionCell tk k
    · obtain ⟨k, hk⟩ := ht
      rw [piecewiseFromPartition_eq_of_mem hK hmono ck hk]
      exact (hL_ck k).weaken (Finset.single_le_sum (f := fun k' : Fin K ↦ L_ck k')
        (fun _ _ ↦ zero_le) (Finset.mem_univ k))
    · rw [piecewiseFromPartition_eq_default_of_not_exists hK ck ht]
      exact (hL_ck ⟨0, hK⟩).weaken (Finset.single_le_sum (f := fun k' : Fin K ↦ L_ck k')
        (fun _ _ ↦ zero_le) (Finset.mem_univ (⟨0, hK⟩ : Fin K)))
  have hQ0_meas : Measurable (uncurry (piecewiseFromPartition hK tk ck)) :=
    measurable_uncurry_piecewiseFromPartition hK htk0 htkT hmono fun k ↦ (hL_ck k).continuous
  have hQ0_lip : IsCaratheodoryUniformLip (piecewiseFromPartition hK tk ck) T :=
    ⟨fun x ↦ hQ0_meas.comp (measurable_id.prodMk measurable_const),
      ⟨∑ k : Fin K, L_ck k, fun t _ ↦ hQ0_lip_all t⟩⟩
  have hsol_Q0 : IsWeakContinuitySolution (piecewiseFromPartition hK tk ck) T μ₀ μ := by
    have hae_Q0 : ∀ t ∈ Icc (0 : ℝ) T, piecewiseFromPartition hK tk ck t = Q t := by
      intro t ht
      obtain ⟨k, hk⟩ := exists_mem_partitionCell_of_mem_Icc hK htk0 htkT ht
      rw [piecewiseFromPartition_eq_of_mem hK hmono ck hk]
      rw [partitionCell_def] at hk
      split_ifs at hk with hk1
      · exact ((hpieces k t).1 hk1 hk).symm
      · exact ((hpieces k t).2 (by omega) hk).symm
    refine ⟨hμ.1, hμ.2.1.congr (measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hQ0_lip) ?_,
      hμ.2.2⟩
    refine Eventually.of_forall fun t ht ↦ Eventually.of_forall fun x ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    simp only [ht_icc, ↓reduceIte]
    rw [hae_Q0 t ht_icc]
  exact tendsto_concatOscVF_wasserstein hK hT htk0 htkT hmono hmk Ak Wk θk hck_eq
    hL_pair hL_ck hsupp hsol_Q0

/-- **Proposition 4.8 (`\label{prop:peri}`), quantitative existence:** for every `ε > 0`, there
exists a piecewise-constant neural ODE control tuple `ctrl : PiecewiseConstantControls d T` whose
unique weak solution `μ_ctrl` satisfies `dist (μ_ctrl t) (μ t) < ε` for all `t ∈ [0, T]`. -/
theorem exists_oscillating_neuralODE_wasserstein_lt {d : ℕ} {σ : ℝ → ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hσ : IsAdmissibleActivation σ d)
    (hQ_pc : IsPiecewiseConstantOn Q T)
    (hQ_mem : ∀ t ∈ Icc (0 : ℝ) T, Q t ∈ singleLayerVectorSet σ d)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp : HasCompactSupportMeasure μ₀)
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution Q T μ₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ctrl : PiecewiseConstantControls d T)
      (μ_ctrl : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
      IsWeakContinuitySolution (controlVectorField σ ctrl.A ctrl.W ctrl.θ) T μ₀ μ_ctrl ∧
      (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution (controlVectorField σ ctrl.A ctrl.W ctrl.θ) T μ₀ μ' →
          ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_ctrl t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, dist (μ_ctrl t) (μ t) < ε := by
  obtain ⟨ctrl, μ_N, h_prop, hlim⟩ :=
    tendsto_oscillating_neuralODE_wasserstein hT hσ hQ_pc hQ_mem hsupp hμ
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  rw [Real.dist_eq, sub_zero] at hN
  refine ⟨ctrl N, μ_N N, (h_prop N).1, (h_prop N).2, fun t ht ↦ ?_⟩
  have hle : dist (μ_N N t) (μ t) ≤
      sSup ((fun s ↦ dist (μ_N N s) (μ s)) '' Icc (0 : ℝ) T) :=
    le_csSup (isCompact_Icc.image_of_continuousOn
      (continuous_dist.comp_continuousOn ((h_prop N).1.1.prodMk hμ.1))).bddAbove
      ⟨t, ht, rfl⟩
  exact hle.trans_lt (lt_of_le_of_lt (le_abs_self _) hN)

end OscillatingSingleUnit

/-! ### Section 2: Main trajectory approximation theorem (Theorem 4.1) and Corollary 4.2 -/

section MainResults

/-- **Theorem 4.1 (`\label{thm:MR}`, Main Result):** suppose that Assumptions 3.2 (`hσ`) and
3.1 (`hV`) hold, `μ₀ ∈ 𝒫₂(ℝ^d)` has compact support (`hsupp`), `V` is uniformly bounded in space
and time (`hC`), and `μ` is a weak solution of the continuity equation `\eqref{eq:cteq}` for `V`
starting at `μ₀` (`hμ`). Then for every `ε > 0`, there exist piecewise-constant control inputs
`ctrl : PiecewiseConstantControls d T` (`A^ε(·), W^ε(·), θ^ε(·)`) and a corresponding unique
weak solution `μ^ε` of `\eqref{eq:neurtra}` satisfying
$$\sup_{t \in [0, T]} W_2(\mu^\varepsilon_t, \mu_t) \le \varepsilon.$$ -/
theorem neuralODE_trajectory_approx {d : ℕ} {σ : ℝ → ℝ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hσ : IsAdmissibleActivation σ d)
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp : HasCompactSupportMeasure μ₀)
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ctrl : PiecewiseConstantControls d T)
      (μ_eps : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
      IsWeakContinuitySolution (controlVectorField σ ctrl.A ctrl.W ctrl.θ) T μ₀ μ_eps ∧
      (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution (controlVectorField σ ctrl.A ctrl.W ctrl.θ) T μ₀ μ' →
          ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_eps t) ∧
      sSup ((fun t ↦ dist (μ_eps t) (μ t)) '' Icc (0 : ℝ) T) ≤ ε ∧
      ∀ t ∈ Icc (0 : ℝ) T, dist (μ_eps t) (μ t) < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨V_pc, hV_pc, hV_pc_lip, hV_pc_bdd, μ_pc, hμ_pc, _, hdist1⟩ :=
    exists_piecewiseConstant_vecField_wasserstein_lt hT hV hC hμ hε3
  obtain ⟨Q, hQ_pc, hQ_mem, _, μ_Q, hμ_Q, _, hdist2⟩ :=
    exists_singleLayerVectorSet_piecewiseConstant_wasserstein_lt
      hT hσ hV_pc_lip hV_pc_bdd hV_pc hsupp hμ_pc hε3
  obtain ⟨ctrl, μ_eps, hμ_eps, hμ_uniq, hdist3⟩ :=
    exists_oscillating_neuralODE_wasserstein_lt
      hT hσ hQ_pc (fun t _ ↦ hQ_mem t) hsupp hμ_Q hε3
  have hdist_all : ∀ t ∈ Icc (0 : ℝ) T, dist (μ_eps t) (μ t) < ε := by
    intro t ht
    calc dist (μ_eps t) (μ t)
        ≤ dist (μ_eps t) (μ_Q t) + dist (μ_Q t) (μ_pc t) + dist (μ_pc t) (μ t) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add (hdist3 t ht) (hdist2 t ht)) (hdist1 t ht)
      _ = ε := by ring
  refine ⟨ctrl, μ_eps, hμ_eps, hμ_uniq, ?_, hdist_all⟩
  exact csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.2 hT.le⟩)
    (by rintro _ ⟨t, ht, rfl⟩; exact (hdist_all t ht).le)

/-- **Corollary 4.2 (`\label{cor:appctr}`, Approximate Controllability):** suppose that Assumption
3.2 (`hσ`) holds and `μ₀, μf ∈ 𝒫₂(ℝ^d)` have compact supports and are absolutely continuous with
respect to Lebesgue measure (`volume`). Then for every `ε > 0`, there exist piecewise-constant
control inputs `ctrl : PiecewiseConstantControls d T` (`A^ε(·), W^ε(·), θ^ε(·)`) and a
corresponding unique weak solution `μ^ε` of `\eqref{eq:neurtra}` starting at `μ₀` such that
$$W_2(\mu^\varepsilon_T, \mu^f) \le \varepsilon.$$ -/
theorem neuralODE_approx_controllable {d : ℕ} {σ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hσ : IsAdmissibleActivation σ d)
    (μ₀ μf : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (hμ₀_supp : HasCompactSupportMeasure μ₀) (hμf_supp : HasCompactSupportMeasure μf)
    (hμ₀_ac : (((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume))
    (hμf_ac : (((μf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ctrl : PiecewiseConstantControls d T)
      (μ_eps : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
      IsWeakContinuitySolution (controlVectorField σ ctrl.A ctrl.W ctrl.θ) T μ₀ μ_eps ∧
      (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution (controlVectorField σ ctrl.A ctrl.W ctrl.θ) T μ₀ μ' →
          ∀ t ∈ Icc (0 : ℝ) T, μ' t = μ_eps t) ∧
      dist (μ_eps T) μf ≤ ε := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨V, _, hV_lip, hV_bdd, hV_steer⟩ :=
    exists_smooth_vectorField_transport_wasserstein_le hT hε2 μ₀ μf
      hμ₀_supp hμf_supp hμ₀_ac hμf_ac
  let μ := caratheodoryMeasureCurve hT.le hV_lip hV_bdd μ₀
  have hμ : IsWeakContinuitySolution V T μ₀ μ :=
    isWeakContinuitySolution_caratheodoryMeasureCurve hT.le hV_lip hV_bdd μ₀
  obtain ⟨ctrl, μ_eps, hμ_eps, hμ_uniq, _, hdist_all⟩ :=
    neuralODE_trajectory_approx hT hσ hV_lip hV_bdd hμ₀_supp hμ hε2
  refine ⟨ctrl, μ_eps, hμ_eps, hμ_uniq, ?_⟩
  calc dist (μ_eps T) μf
      ≤ dist (μ_eps T) (μ T) + dist (μ T) μf := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (hdist_all T (right_mem_Icc.2 hT.le)).le (hV_steer μ hμ)
    _ = ε := add_halves ε

/-! ### Section 3: Unconditional admissibility and non-vacuity witnesses on 2D systems -/

/-- Cybenko's universal approximation theorem proves Assumption 3.2 (`IsAdmissibleActivation`)
unconditionally for `logisticActivation` in every dimension `d : ℕ`. -/
theorem isAdmissibleActivation_logisticActivation (d : ℕ) :
    IsAdmissibleActivation logisticActivation d := by
  refine ⟨⟨1, lipschitzWith_logisticActivation⟩, fun f hf Ω hΩ δ hδ ↦ ?_⟩
  obtain ⟨N, P, hP⟩ :=
    ShallowNetwork.exists_eval_sigmoid_sub_lt_of_isCompact hΩ hf.continuousOn hδ
  refine ⟨ShallowNetwork.eval Real.sigmoid P, ⟨N, P.weights, P.dirs, P.biases, ?_⟩,
    fun x hx ↦ ?_⟩
  · funext x
    simp [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def]
  · simpa [abs_sub_comm] using hP x hx

/-- **Non-vacuity witness (`d = 2`, logistic activation, Theorem 4.1):** for `d = 2`, `T = 1`,
the standard logistic activation `σ = logisticActivation`, the time-varying velocity field
$V(t, x) = (\cos t, \sin t)$, and $\mu_0 = \delta_{(1, 0)} \in \mathcal{P}_2(\mathbb{R}^2)$, all
hypotheses of `neuralODE_trajectory_approx` hold unconditionally and produce piecewise-constant
neural ODE controls steering within arbitrary `W₂` tolerance `ε > 0`. -/
theorem nonvacuity_neuralODE_logistic_2d {ε : ℝ} (hε : 0 < ε) :
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t _ ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩
        (TauCeti.hasFiniteMoment_dirac 2 x₀)
    ∃ (ctrl : PiecewiseConstantControls 2 1)
      (μ_eps : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))
      (μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))),
      IsWeakContinuitySolution V 1 μ₀ μ ∧
      IsWeakContinuitySolution
        (controlVectorField logisticActivation ctrl.A ctrl.W ctrl.θ) 1 μ₀ μ_eps ∧
      sSup ((fun t ↦ dist (μ_eps t) (μ t)) '' Icc (0 : ℝ) 1) ≤ ε := by
  intro V x₀ μ₀
  have hσ : IsAdmissibleActivation logisticActivation 2 :=
    isAdmissibleActivation_logisticActivation 2
  have hV_cont : Continuous (uncurry V) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact Real.continuous_cos.comp continuous_fst
        · exact Real.continuous_sin.comp continuous_fst)
  have hV_lip : IsCaratheodoryUniformLip V 1 :=
    ⟨fun x ↦ (hV_cont.comp (continuous_id.prodMk (continuous_const (y := x)))).measurable,
      ⟨0, fun _ _ ↦ LipschitzWith.const _⟩⟩
  have hV_bdd : IsUniformlyBoundedOn V 1 := by
    refine ⟨2, by norm_num, fun t _ _ ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(V t x₀).ofLp i‖ ^ 2 ≤ 2 ^ 2 := by
      simp only [V, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      linarith
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by norm_num))
  have hsupp : HasCompactSupportMeasure μ₀ := by
    refine isCompact_singleton (x := x₀) |>.of_isClosed_subset Measure.isClosed_support ?_
    have hcoe : ((μ₀ : Prob 2) : Meas 2) = Measure.dirac x₀ :=
      congrArg Subtype.val (TauCeti.WassersteinSpace.coe_mk (p := 2) _ _)
    rw [hcoe, Measure.support_dirac x₀, isClosed_singleton.closure_eq]
  let μ := caratheodoryMeasureCurve zero_le_one hV_lip hV_bdd μ₀
  have hμ : IsWeakContinuitySolution V 1 μ₀ μ :=
    isWeakContinuitySolution_caratheodoryMeasureCurve zero_le_one hV_lip hV_bdd μ₀
  obtain ⟨ctrl, μ_eps, hμ_eps, _, hsup, _⟩ :=
    neuralODE_trajectory_approx zero_lt_one hσ hV_lip hV_bdd hsupp hμ hε
  exact ⟨ctrl, μ_eps, μ, hμ, hμ_eps, hsup⟩

private noncomputable def unitBallProbMeas2 (c : Vec 2) : W2 2 :=
  let S : Set (Vec 2) := closedBall c 1
  let ν : Meas 2 := (volume S)⁻¹ • volume.restrict S
  have hpos : 0 < volume S := Metric.measure_closedBall_pos volume c zero_lt_one
  have hlt : volume S < ⊤ := measure_closedBall_lt_top
  have hprob : IsProbabilityMeasure ν :=
    ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne⟩
  let P : Prob 2 := ⟨ν, hprob⟩
  have : IsFiniteMeasure (P : Meas 2) := inferInstance
  have hae : ∀ᵐ y ∂(P : Meas 2), y ∈ S := by
    rw [ae_iff, ← Set.compl_def]
    change ν Sᶜ = 0
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply isClosed_closedBall.measurableSet.compl,
      compl_inter_self, measure_empty, mul_zero]
  TauCeti.WassersteinSpace.mk P
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded c isBounded_closedBall hae)

private lemma unitBallProbMeas2_coe (c : Vec 2) :
    ((unitBallProbMeas2 c : Prob 2) : Meas 2) =
      (volume (closedBall c (1 : ℝ)))⁻¹ • volume.restrict (closedBall c (1 : ℝ)) :=
  congrArg Subtype.val (TauCeti.WassersteinSpace.coe_mk (p := 2) _ _)

private lemma hasCompactSupportMeasure_unitBallProbMeas2 (c : Vec 2) :
    HasCompactSupportMeasure (unitBallProbMeas2 c) := by
  refine (isCompact_closedBall c 1).of_isClosed_subset Measure.isClosed_support ?_
  rw [unitBallProbMeas2_coe]
  intro x hx
  by_contra hnot
  have hopen : IsOpen (closedBall c (1 : ℝ))ᶜ := isClosed_closedBall.isOpen_compl
  have hnull : ((volume (closedBall c (1 : ℝ)))⁻¹ •
      volume.restrict (closedBall c (1 : ℝ))) (closedBall c (1 : ℝ))ᶜ = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hopen.measurableSet,
      compl_inter_self, measure_empty, mul_zero]
  exact (Measure.notMem_support_iff.mpr
    (Filter.eventually_smallSets.mpr ⟨(closedBall c (1 : ℝ))ᶜ, hopen.mem_nhds hnot,
      fun s hs ↦ measure_mono_null hs hnull⟩)) hx

private lemma unitBallProbMeas2_ac (c : Vec 2) :
    ((unitBallProbMeas2 c : Prob 2) : Meas 2) ≪ volume := by
  rw [unitBallProbMeas2_coe]
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [smul_apply, smul_eq_mul,
    le_antisymm ((Measure.restrict_apply_le _ _).trans hs.le) zero_le, mul_zero]

/-- **Non-vacuity witness (`d = 2`, logistic activation, Corollary 4.2):** for `d = 2`, `T = 1`,
`σ = logisticActivation`, there exist two distinct compactly supported
Lebesgue-absolutely-continuous probability measures `μ₀ ≠ μf` (normalized on disjoint unit balls)
satisfying all hypotheses of `neuralODE_approx_controllable` unconditionally. -/
theorem nonvacuity_neuralODE_approx_controllable_2d {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ₀ μf : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))),
      μ₀ ≠ μf ∧
      HasCompactSupportMeasure μ₀ ∧ HasCompactSupportMeasure μf ∧
      (((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) ≪ volume) ∧
      (((μf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) ≪ volume) ∧
      ∃ (ctrl : PiecewiseConstantControls 2 1)
        (μ_eps : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))),
        IsWeakContinuitySolution
          (controlVectorField logisticActivation ctrl.A ctrl.W ctrl.θ) 1 μ₀ μ_eps ∧
        (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)),
          IsWeakContinuitySolution
            (controlVectorField logisticActivation ctrl.A ctrl.W ctrl.θ) 1 μ₀ μ' →
            ∀ t ∈ Icc (0 : ℝ) 1, μ' t = μ_eps t) ∧
        dist (μ_eps 1) μf ≤ ε := by
  let c₀ : Vec 2 := WithLp.toLp 2 ![(0 : ℝ), 0]
  let c₁ : Vec 2 := WithLp.toLp 2 ![(4 : ℝ), 0]
  let μ₀ : W2 2 := unitBallProbMeas2 c₀
  let μf : W2 2 := unitBallProbMeas2 c₁
  have hne : μ₀ ≠ μf := by
    intro heq
    have hdisj : Disjoint (closedBall c₀ (1 : ℝ)) (closedBall c₁ (1 : ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx₀ hx₁
      rw [mem_closedBall, dist_eq_norm] at hx₀ hx₁
      have hdiff : ‖c₁ - c₀‖ ≤ 2 := by
        calc ‖c₁ - c₀‖ = ‖(c₁ - x) + (x - c₀)‖ := by abel_nf
          _ ≤ ‖c₁ - x‖ + ‖x - c₀‖ := norm_add_le _ _
          _ = ‖x - c₁‖ + ‖x - c₀‖ := by rw [norm_sub_rev c₁ x]
          _ ≤ 1 + 1 := add_le_add hx₁ hx₀
          _ = 2 := by norm_num
      have h4 : (4 : ℝ) ≤ ‖c₁ - c₀‖ := by
        have h0 : ‖(c₁ - c₀).ofLp 0‖ ≤ ‖c₁ - c₀‖ := PiLp.norm_apply_le (c₁ - c₀) 0
        simpa [c₀, c₁] using h0
      linarith
    have hm : ((μ₀ : Prob 2) : Meas 2) (closedBall c₀ (1 : ℝ)) =
        ((μf : Prob 2) : Meas 2) (closedBall c₀ (1 : ℝ)) := by rw [heq]
    have hpos : 0 < volume (closedBall c₀ (1 : ℝ)) :=
      Metric.measure_closedBall_pos volume c₀ zero_lt_one
    have hlt : volume (closedBall c₀ (1 : ℝ)) < ⊤ := measure_closedBall_lt_top
    have h1 : ((μ₀ : Prob 2) : Meas 2) (closedBall c₀ (1 : ℝ)) = 1 := by
      rw [unitBallProbMeas2_coe, smul_apply, smul_eq_mul,
        Measure.restrict_apply isClosed_closedBall.measurableSet, Set.inter_self]
      exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne
    have h0 : ((μf : Prob 2) : Meas 2) (closedBall c₀ (1 : ℝ)) = 0 := by
      rw [unitBallProbMeas2_coe, smul_apply, smul_eq_mul,
        Measure.restrict_apply isClosed_closedBall.measurableSet,
        hdisj.inter_eq, measure_empty, mul_zero]
    rw [h1, h0] at hm
    exact one_ne_zero hm
  exact ⟨μ₀, μf, hne, hasCompactSupportMeasure_unitBallProbMeas2 c₀,
    hasCompactSupportMeasure_unitBallProbMeas2 c₁, unitBallProbMeas2_ac c₀,
    unitBallProbMeas2_ac c₁, neuralODE_approx_controllable zero_lt_one
      (isAdmissibleActivation_logisticActivation 2) μ₀ μf
      (hasCompactSupportMeasure_unitBallProbMeas2 c₀)
      (hasCompactSupportMeasure_unitBallProbMeas2 c₁)
      (unitBallProbMeas2_ac c₀) (unitBallProbMeas2_ac c₁) hε⟩

end MainResults

end Papers.arxiv_2205_09241
