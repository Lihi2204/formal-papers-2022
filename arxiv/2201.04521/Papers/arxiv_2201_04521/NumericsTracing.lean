module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.PicardLindelof
public import Papers.arxiv_2201_04521.Uncertainty

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Uncertain Trajectory Tracing & Closed-Loop ODEs

Formalizes Section 4.3 (`numerics.tex:131–145`) of Mallory E. Gaspard and Alexander Vladimirsky,
*"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0):

* `activeGreenStage` and general $n$-outcome `uncertainTracedFeedback`, switching sequentially
  from $w^i$ to $w^{i+1}$ at each surviving threshold $T_i$ and transitioning at yellow onset
  $T_\omega$ to `detTracedFeedback`, with measurability, control-box admissibility, and
  non-anticipativity prior to branching times.
* Global Lipschitz regularity of clamped 1D linear, 2D spatial bilinear (`gridSpatialInterp`), and
  3D space-time trilinear (`gridTrilinearInterp`) grid interpolators.
* Existence, uniqueness, and closed-loop non-anticipativity of trajectory-tracing ODE solutions via
  `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` and
  `ODE_solution_unique_of_mem_Icc_right` for both deterministic and general $n$-outcome uncertain
  feedback laws.

## Main declarations

* `Papers.arxiv_2201_04521.activeGreenStage`, `uncertainTracedFeedback`,
  `uncertainTracedFeedback_nonanticipative`, `uncertainTracedFeedback_admissible`.
* `Papers.arxiv_2201_04521.lipschitzWith_linearGridInterp`, `lipschitzWith_gridSpatialInterp`,
  `lipschitzWith_gridTrilinearInterp_state`, `continuous_gridTrilinearInterp_time`.
* `Papers.arxiv_2201_04521.existsUnique_detTracedTrajectory`,
  `Papers.arxiv_2201_04521.existsUnique_uncertainTracedTrajectory`,
  `Papers.arxiv_2201_04521.uncertainTracedTrajectory_nonanticipative`.

## Source correspondence

* `numerics.tex` lines 131–145.

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric NumericalAnalysis Set Topology
open scoped NNReal

/-! ### General $n$-Outcome Uncertain Trajectory-Tracing Feedback Control -/

section UncertainTracingFeedback

private lemma toNat_min_le_max (N : ℕ) (k : ℤ) : Int.toNat (min k (N : ℤ)) ≤ N := by omega

/-- Active uncertain green-phase stage index $i \in \mathrm{Fin}\, n$ at time `s` for scenario `ω`
and yellow-switch schedule `T`: the smallest `k` with `s < T k` when nonempty, else `ω`. -/
def activeGreenStage {n : ℕ} (T : Fin n → ℝ) (ω : Fin n) (s : ℝ) : Fin n :=
  let S := Finset.univ.filter fun k : Fin n ↦ s < T k
  if h : S.Nonempty then S.min' h else ω

lemma activeGreenStage_def {n : ℕ} (T : Fin n → ℝ) (ω : Fin n) (s : ℝ) :
    activeGreenStage T ω s =
      let S := Finset.univ.filter fun k : Fin n ↦ s < T k
      if h : S.Nonempty then S.min' h else ω := by
  rw [activeGreenStage]

theorem activeGreenStage_le {n : ℕ} (T : Fin n → ℝ) {ω : Fin n} {s : ℝ} (hs : s < T ω) :
    activeGreenStage T ω s ≤ ω := by
  rw [activeGreenStage_def]
  have hne : (Finset.univ.filter fun k : Fin n ↦ s < T k).Nonempty :=
    ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hs⟩⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ ω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hs⟩)

theorem activeGreenStage_eq_of_lt_eq {n : ℕ} (T : Fin n → ℝ) {ω₁ ω₂ k : Fin n} {s : ℝ}
    (hk : s < T k) : activeGreenStage T ω₁ s = activeGreenStage T ω₂ s := by
  rw [activeGreenStage_def, activeGreenStage_def]
  have hne : (Finset.univ.filter fun l : Fin n ↦ s < T l).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  rw [dite_eq_left hne, dite_eq_left hne]

theorem activeGreenStage_eq_of_mem_Ico {n : ℕ} {T : Fin n → ℝ} (hT : StrictMono T)
    (t₀ : ℝ) {i ω : Fin n} {s : ℝ} (hs : s ∈ Set.Ico (phaseStart t₀ T i) (T i)) :
    activeGreenStage T ω s = i := by
  rw [activeGreenStage_def]
  have hi_mem : i ∈ Finset.univ.filter fun k : Fin n ↦ s < T k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs.2⟩
  have hne : (Finset.univ.filter fun k : Fin n ↦ s < T k).Nonempty := ⟨i, hi_mem⟩
  rw [dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ i hi_mem) (Finset.le_min' _ _ _ fun j hj ↦ ?_)
  by_contra hlt
  have hj_lt : j < i := lt_of_not_ge hlt
  have hps : phaseStart t₀ T i = T ⟨i.val - 1, by omega⟩ := by
    convert phaseStart_succ t₀ T (show (i.val - 1) + 1 < n by omega)
    omega
  have hj_le : T j ≤ T ⟨i.val - 1, by omega⟩ :=
    hT.monotone (Fin.le_def.mpr (by dsimp; omega))
  have hs_lt : s < T j := (Finset.mem_filter.mp hj).2
  linarith [hs.1]

private lemma measurable_activeGreenStage {n : ℕ} (T : Fin n → ℝ) (ω : Fin n) :
    Measurable (activeGreenStage T ω) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : activeGreenStage T ω ⁻¹' {i} =
      (Set.Iio (T i) ∩ ⋂ j : {j : Fin n // j < i}, Set.Ici (T j.1)) ∪
        ((⋂ j : Fin n, Set.Ici (T j)) ∩ if ω = i then Set.univ else ∅) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Iio, Set.mem_iInter, Set.mem_Ici, Subtype.forall]
    by_cases hne : (Finset.univ.filter fun k : Fin n ↦ s < T k).Nonempty
    · have ha : activeGreenStage T ω s = (Finset.univ.filter fun k : Fin n ↦ s < T k).min' hne := by
        rw [activeGreenStage_def, dite_eq_left hne]
      rw [ha]
      have ⟨k₀, hk₀⟩ := hne
      have hk₀' : s < T k₀ := (Finset.mem_filter.mp hk₀).2
      constructor
      · intro heq
        left
        have hmem := Finset.min'_mem _ hne
        rw [heq] at hmem
        refine ⟨(Finset.mem_filter.mp hmem).2, fun j hj ↦ not_lt.mp fun hlt ↦ ?_⟩
        have hle := Finset.min'_le (Finset.univ.filter fun k : Fin n ↦ s < T k) j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        rw [heq] at hle
        exact not_le.mpr hj hle
      · rintro (⟨hsi, hge⟩ | ⟨hall, _⟩)
        · refine le_antisymm (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩))
            (Finset.le_min' _ _ _ fun j hj ↦ ?_)
          by_contra hlt
          exact not_le.mpr (Finset.mem_filter.mp hj).2 (hge j (lt_of_not_ge hlt))
        · exact absurd hk₀' (not_lt.mpr (hall k₀))
    · have ha : activeGreenStage T ω s = ω := by
        rw [activeGreenStage_def, dite_eq_right hne]
      have hall : ∀ j : Fin n, T j ≤ s := fun j ↦ not_lt.mp fun hlt ↦
        hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩
      rw [ha]
      constructor
      · intro hω
        right
        exact ⟨hall, by simp [hω]⟩
      · rintro (⟨hsi, _⟩ | ⟨_, hite⟩)
        · exact absurd hsi (not_lt.mpr (hall i))
        · split_ifs at hite with hω
          · exact hω
          · simp at hite
  rw [hpre]
  refine MeasurableSet.union
    (measurableSet_Iio.inter (MeasurableSet.iInter fun _ ↦ measurableSet_Ici))
    ((MeasurableSet.iInter fun _ ↦ measurableSet_Ici).inter ?_)
  split_ifs <;> simp

/-- General $n$-outcome uncertain trajectory-tracing feedback control (`numerics.tex:141–145`):
for $s < T_\omega$, uses the active Stage-3 trilinear interpolant `A_I i` on $[T_{i-1}, T_i)$;
at yellow transition $T_\omega$, switches to deterministic `detTracedFeedback G (T ω) A_YR A_G`. -/
def uncertainTracedFeedback {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (t₀ : ℝ)
    (T : Fin n → ℝ) (A_I : Fin n → ℕ → ℕ → ℕ → ℝ) (A_YR : ℕ → ℕ → ℕ → ℝ)
    (A_G : ℕ → ℕ → ℝ) (ω : Fin n) (y : ℝ → StateVec) (s : ℝ) : ℝ :=
  if s < T ω then
    let i := activeGreenStage T ω s
    gridTrilinearInterp G (phaseStart t₀ T i) (A_I i) (y s) s
  else detTracedFeedback G (T ω) A_YR A_G y s

lemma uncertainTracedFeedback_def {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (t₀ : ℝ)
    (T : Fin n → ℝ) (A_I : Fin n → ℕ → ℕ → ℕ → ℝ) (A_YR : ℕ → ℕ → ℕ → ℝ)
    (A_G : ℕ → ℕ → ℝ) (ω : Fin n) (y : ℝ → StateVec) (s : ℝ) :
    uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y s =
      if s < T ω then
        let i := activeGreenStage T ω s
        gridTrilinearInterp G (phaseStart t₀ T i) (A_I i) (y s) s
      else detTracedFeedback G (T ω) A_YR A_G y s := by
  rw [uncertainTracedFeedback]

theorem uncertainTracedFeedback_eq_green {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (t₀ : ℝ)
    {T : Fin n → ℝ} (hT : StrictMono T) (A_I : Fin n → ℕ → ℕ → ℕ → ℝ)
    (A_YR : ℕ → ℕ → ℕ → ℝ) (A_G : ℕ → ℕ → ℝ) {i ω : Fin n} (hiω : i ≤ ω) (y : ℝ → StateVec)
    {s : ℝ} (hs : s ∈ Set.Ico (phaseStart t₀ T i) (T i)) :
    uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y s =
      gridTrilinearInterp G (phaseStart t₀ T i) (A_I i) (y s) s := by
  have hsω : s < T ω := hs.2.trans_le (hT.monotone hiω)
  rw [uncertainTracedFeedback_def G, ite_eq_left hsω]
  dsimp only
  rw [activeGreenStage_eq_of_mem_Ico hT t₀ hs]

theorem uncertainTracedFeedback_eq_yellowRed {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (t₀ : ℝ)
    (T : Fin n → ℝ) (A_I : Fin n → ℕ → ℕ → ℕ → ℝ) (A_YR : ℕ → ℕ → ℕ → ℝ)
    (A_G : ℕ → ℕ → ℝ) (ω : Fin n) (y : ℝ → StateVec) {s : ℝ}
    (hs1 : T ω ≤ s) (hs2 : s < tG S (T ω)) :
    uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y s =
      gridTrilinearInterp G (T ω) A_YR (y s) s := by
  rw [uncertainTracedFeedback_def G, ite_eq_right (not_lt.mpr hs1), detTracedFeedback_def G,
    ite_eq_left hs2]

theorem uncertainTracedFeedback_eq_phaseG {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (t₀ : ℝ)
    (T : Fin n → ℝ) (A_I : Fin n → ℕ → ℕ → ℕ → ℝ) (A_YR : ℕ → ℕ → ℕ → ℝ)
    (A_G : ℕ → ℕ → ℝ) (ω : Fin n) (y : ℝ → StateVec) {s : ℝ} (hs : tG S (T ω) ≤ s) :
    uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y s = gridSpatialInterp G A_G (y s) := by
  have hTω : T ω ≤ s := (tY_lt_tG S (T ω)).le.trans hs
  rw [uncertainTracedFeedback_def G, ite_eq_right (not_lt.mpr hTω), detTracedFeedback_def G,
    ite_eq_right (not_lt.mpr hs)]

theorem uncertainTracedFeedback_nonanticipative {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (t₀ : ℝ) {T : Fin n → ℝ} (hT : StrictMono T) (A_I : Fin n → ℕ → ℕ → ℕ → ℝ)
    (A_YR : ℕ → ℕ → ℕ → ℝ) (A_G : ℕ → ℕ → ℝ) {k ω₁ ω₂ : Fin n} (hk₁ : k ≤ ω₁)
    (hk₂ : k ≤ ω₂) {y₁ y₂ : ℝ → StateVec} {s : ℝ} (hs : s < T k) (hy : y₁ s = y₂ s) :
    uncertainTracedFeedback G t₀ T A_I A_YR A_G ω₁ y₁ s =
      uncertainTracedFeedback G t₀ T A_I A_YR A_G ω₂ y₂ s := by
  have hs₁ : s < T ω₁ := hs.trans_le (hT.monotone hk₁)
  have hs₂ : s < T ω₂ := hs.trans_le (hT.monotone hk₂)
  rw [uncertainTracedFeedback_def G, uncertainTracedFeedback_def G,
    ite_eq_left hs₁, ite_eq_left hs₂]
  dsimp only
  rw [activeGreenStage_eq_of_lt_eq T hs, hy]

private lemma measurable_gridTrilinearInterp_comp {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) {y : ℝ → StateVec} (hy : Continuous y) :
    Measurable (fun s ↦ gridTrilinearInterp G t₀ A (y s) s) := by
  have hm_idx : Measurable (fun s : ℝ ↦ gridCellIndex G.dt (s - t₀)) := by
    rw [show (fun s : ℝ ↦ gridCellIndex G.dt (s - t₀)) = fun s ↦ Int.floor ((s - t₀) / G.dt) from
      funext fun s ↦ gridCellIndex_apply G.dt (s - t₀)]
    exact Int.floor_mono.measurable.comp ((measurable_id.sub_const t₀).div_const G.dt)
  have hm_loc : Measurable (fun s : ℝ ↦ gridLocalCoord G.dt (s - t₀)) := by
    have h1 : Measurable (fun s : ℝ ↦ ((gridCellIndex G.dt (s - t₀) : ℤ) : ℝ)) :=
      (measurable_of_countable _).comp hm_idx
    rw [show (fun s : ℝ ↦ gridLocalCoord G.dt (s - t₀)) =
      fun s ↦ (s - t₀) / G.dt - ((gridCellIndex G.dt (s - t₀) : ℤ) : ℝ) from
        funext fun s ↦ gridLocalCoord_apply G.dt (s - t₀)]
    exact ((measurable_id.sub_const t₀).div_const G.dt).sub h1
  have hm_slice : ∀ f : ℝ → ℤ, Measurable f →
      Measurable (fun s ↦ gridSpatialInterp G
        (fun i j ↦ A i j (Int.toNat (min (f s) (G.Nt : ℤ)))) (y s)) := by
    intro f hf
    have hF : Measurable (fun p : ℤ × ℝ ↦
        gridSpatialInterp G (fun i j ↦ A i j (Int.toNat (min p.1 (G.Nt : ℤ)))) (y p.2)) :=
      measurable_from_prod_countable_right fun k ↦ by
        simpa only [Function.comp_def] using
          ((continuous_gridSpatialInterp G
            (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ))))).comp hy).measurable
    simpa only [Function.comp_def, id_eq] using hF.comp (hf.prodMk measurable_id)
  rw [show (fun s ↦ gridTrilinearInterp G t₀ A (y s) s) = fun s ↦
    (1 - gridLocalCoord G.dt (s - t₀)) *
      gridSpatialInterp G
        (fun i j ↦ A i j (Int.toNat (min (gridCellIndex G.dt (s - t₀)) (G.Nt : ℤ)))) (y s) +
    gridLocalCoord G.dt (s - t₀) *
      gridSpatialInterp G
        (fun i j ↦ A i j (Int.toNat (min (gridCellIndex G.dt (s - t₀) + 1) (G.Nt : ℤ))))
          (y s) from funext fun s ↦ by rw [gridTrilinearInterp_def, linearGridInterp_apply]]
  exact ((measurable_const.sub hm_loc).mul (hm_slice _ hm_idx)).add
    (hm_loc.mul (hm_slice _ (hm_idx.add_const 1)))

theorem uncertainTracedFeedback_admissible {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (t₀ : ℝ)
    (T : Fin n → ℝ) {A_I : Fin n → ℕ → ℕ → ℕ → ℝ} {A_YR : ℕ → ℕ → ℕ → ℝ}
    {A_G : ℕ → ℕ → ℝ}
    (hI : ∀ m, ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_I m i j k ∈ controlSet S)
    (hYR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_YR i j k ∈ controlSet S)
    (hG : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A_G i j ∈ controlSet S)
    (ω : Fin n) {y : ℝ → StateVec} (hy : Continuous y) :
    Measurable (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y) ∧
      ∀ s, uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y s ∈ controlSet S := by
  have hm_stage := measurable_activeGreenStage T ω
  have hsum : (fun s ↦ gridTrilinearInterp G (phaseStart t₀ T (activeGreenStage T ω s))
      (A_I (activeGreenStage T ω s)) (y s) s) =
      fun s ↦ ∑ m : Fin n, if activeGreenStage T ω s = m then
        gridTrilinearInterp G (phaseStart t₀ T m) (A_I m) (y s) s else 0 := by
    ext s
    simp only [eq_comm (a := activeGreenStage T ω s), Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hm_green : Measurable (fun s ↦
      gridTrilinearInterp G (phaseStart t₀ T (activeGreenStage T ω s))
        (A_I (activeGreenStage T ω s)) (y s) s) := by
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
    exact Measurable.ite (hm_stage (measurableSet_singleton m))
      (measurable_gridTrilinearInterp_comp G (phaseStart t₀ T m) (A_I m) hy) measurable_const
  have hdet := detTracedFeedback_admissible G (T ω) hYR hG hy
  have hm : Measurable (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y) := by
    rw [show uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y = _ from
      funext (uncertainTracedFeedback_def G t₀ T A_I A_YR A_G ω y)]
    exact Measurable.ite (measurableSet_Iio (a := T ω)) hm_green hdet.1
  refine ⟨hm, fun s ↦ ?_⟩
  rw [uncertainTracedFeedback_def]
  split_ifs
  · exact gridTrilinearInterp_mem_controlSet G _ (hI _) (y s) s
  · exact hdet.2 s

end UncertainTracingFeedback

/-! ### Global Lipschitz Regularity of Clamped Grid Interpolators -/

section GridInterpLipschitz

private lemma linearGridInterp_local_lip {dx M : ℝ} (hdx : 0 < dx) (_hM : 0 ≤ M)
    {V : ℤ → ℝ} (hV : ∀ k : ℤ, |V (k + 1) - V k| ≤ M) (i : ℤ)
    {x y : ℝ} (hx : x ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1)))
    (hy : y ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    |linearGridInterp dx V x - linearGridInterp dx V y| ≤ (M / dx) * |x - y| := by
  have eval_cell : ∀ z ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1)),
      linearGridInterp dx V z =
        (1 - (z - uniformGridNode dx i) / dx) * V i +
          ((z - uniformGridNode dx i) / dx) * V (i + 1) := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · have h1 : (uniformGridNode dx (i + 1) - uniformGridNode dx i) / dx = 1 := by
        simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]
        field_simp [hdx.ne']; ring
      rw [isNodalGridInterpolator_linearGridInterp hdx.ne', h1]
      ring
    · have hidx : gridCellIndex dx z = i := by
        rw [gridCellIndex_apply, Int.floor_eq_iff]
        rw [Set.mem_Icc, uniformGridNode_apply] at hz
        rw [uniformGridNode_apply, Int.cast_add, Int.cast_one] at hlt
        exact ⟨(le_div_iff₀ hdx).mpr hz.1, (div_lt_iff₀ hdx).mpr hlt⟩
      have hloc : gridLocalCoord dx z = (z - uniformGridNode dx i) / dx := by
        rw [gridLocalCoord_apply, hidx, uniformGridNode_apply, sub_div,
          mul_div_cancel_right₀ _ hdx.ne']
      rw [linearGridInterp_apply, hidx, hloc]
  rw [eval_cell x hx, eval_cell y hy]
  have hdiff : ((1 - (x - uniformGridNode dx i) / dx) * V i +
        ((x - uniformGridNode dx i) / dx) * V (i + 1)) -
      ((1 - (y - uniformGridNode dx i) / dx) * V i +
        ((y - uniformGridNode dx i) / dx) * V (i + 1)) =
      ((V (i + 1) - V i) / dx) * (x - y) := by
    field_simp [hdx.ne']; ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hdx]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hV i) hdx.le) (abs_nonneg _)

private lemma piecewise_lipschitz_of_cell {dx : ℝ} (hdx : 0 < dx) {K : ℝ≥0} {f : ℝ → ℝ}
    (hlocal : ∀ i : ℤ, ∀ x ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1)),
      ∀ y ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1)),
      |f x - f y| ≤ K * |x - y|) :
    LipschitzWith K f := by
  have hind : ∀ (k : ℕ) (i j : ℤ), j = i + k →
      ∀ x ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1)),
      ∀ y ∈ Set.Icc (uniformGridNode dx j) (uniformGridNode dx (j + 1)),
      x ≤ y → |f x - f y| ≤ K * (y - x) := by
    intro k; induction k with
    | zero =>
      intro i j hij x hx y hy hxy
      have hj : j = i := by omega
      rw [hj] at hy
      have h := hlocal i x hx y hy
      rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    | succ k ih =>
      intro i j hij x hx y hy hxy
      let z := uniformGridNode dx j
      have hx_le_z : x ≤ z := by
        refine hx.2.trans ?_
        change uniformGridNode dx (i + 1) ≤ uniformGridNode dx j
        rw [uniformGridNode_apply, uniformGridNode_apply]
        refine mul_le_mul_of_nonneg_right ?_ hdx.le
        exact_mod_cast (by omega : i + 1 ≤ j)
      have hz_mem_prev : z ∈ Set.Icc (uniformGridNode dx (i + k))
          (uniformGridNode dx ((i + k) + 1)) := by
        have hij' : j = (i + k) + 1 := by omega
        dsimp only [z]
        rw [hij', Set.mem_Icc]
        refine ⟨?_, le_rfl⟩
        change uniformGridNode dx (i + k) ≤ uniformGridNode dx ((i + k) + 1)
        rw [uniformGridNode_apply, uniformGridNode_apply]
        refine mul_le_mul_of_nonneg_right ?_ hdx.le
        exact_mod_cast (by omega : i + (k : ℤ) ≤ i + k + 1)
      have hz_mem_curr : z ∈ Set.Icc (uniformGridNode dx j) (uniformGridNode dx (j + 1)) := by
        refine ⟨le_rfl, ?_⟩
        change uniformGridNode dx j ≤ uniformGridNode dx (j + 1)
        rw [uniformGridNode_apply, uniformGridNode_apply]
        refine mul_le_mul_of_nonneg_right ?_ hdx.le
        exact_mod_cast (by omega : j ≤ j + 1)
      have h1 := ih i (i + k) rfl x hx z hz_mem_prev hx_le_z
      have h2 := hlocal j z hz_mem_curr y hy
      rw [show |z - y| = y - z by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]] at h2
      calc |f x - f y| ≤ |f x - f z| + |f z - f y| := abs_sub_le _ _ _
        _ ≤ K * (z - x) + K * (y - z) := add_le_add h1 h2
        _ = K * (y - x) := by ring
  have hle : ∀ x y : ℝ, x ≤ y → |f x - f y| ≤ K * (y - x) := by
    intro x y hxy
    let i := gridCellIndex dx x
    let j := gridCellIndex dx y
    have hij : i ≤ j := by
      dsimp only [i, j]
      rw [gridCellIndex_apply, gridCellIndex_apply]
      exact Int.floor_mono (div_le_div_of_nonneg_right hxy hdx.le)
    have hmem : ∀ z : ℝ, z ∈ Set.Icc (uniformGridNode dx (gridCellIndex dx z))
        (uniformGridNode dx (gridCellIndex dx z + 1)) := by
      intro z
      have hθ := gridLocalCoord_mem_Ico dx z
      have hz := uniformGridNode_add_localCoord hdx.ne' z
      rw [Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · linarith [mul_nonneg hθ.1 hdx.le]
      · rw [uniformGridNode_apply, Int.cast_add, Int.cast_one]
        rw [uniformGridNode_apply] at hz
        nlinarith [hθ.2]
    exact hind (j - i).toNat i j (by omega) x (hmem x) y (hmem y) hxy
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hxy
  · rw [abs_sub_comm (f x) (f y), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

/-- Any uniform-grid piecewise linear interpolator with bounded adjacent jumps
`|V (k + 1) - V k| ≤ M` is globally `(M / dx)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_linearGridInterp {dx M : ℝ} (hdx : 0 < dx) (hM : 0 ≤ M)
    {V : ℤ → ℝ} (hV : ∀ k : ℤ, |V (k + 1) - V k| ≤ M) :
    LipschitzWith (Real.toNNReal (M / dx)) (linearGridInterp dx V) := by
  refine piecewise_lipschitz_of_cell hdx fun i x hx y hy ↦ ?_
  have hnn : 0 ≤ M / dx := div_nonneg hM hdx.le
  rw [Real.coe_toNNReal _ hnn]
  exact linearGridInterp_local_lip hdx hM hV i hx hy

/-- Clamped 2D bilinear grid interpolator `gridSpatialInterp G U` is globally Lipschitz on
`StateVec` whenever grid values `U` are bounded in `[-B, B]` on `[0..Nd] × [0..Nv]`. -/
theorem lipschitzWith_gridSpatialInterp {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |U i j| ≤ B) :
    LipschitzWith (Real.toNNReal (2 * B / G.dd + 2 * B / G.dv)) (gridSpatialInterp G U) := by
  let V : ℤ × ℤ → ℝ := fun p ↦ U (Int.toNat (min p.1 (G.Nd : ℤ))) (Int.toNat (min p.2 (G.Nv : ℤ)))
  have hVB : ∀ p : ℤ × ℤ, |V p| ≤ B := fun p ↦
    hB _ (toNat_min_le_max G.Nd p.1) _ (toNat_min_le_max G.Nv p.2)
  have hVx_jump : ∀ j k : ℤ, |V (k + 1, j) - V (k, j)| ≤ 2 * B := fun j k ↦
    (abs_sub _ _).trans (by linarith [hVB (k + 1, j), hVB (k, j)])
  have hVy_jump : ∀ d : ℝ, ∀ j : ℤ,
      |linearGridInterp G.dd (fun i ↦ V (i, j + 1)) d -
        linearGridInterp G.dd (fun i ↦ V (i, j)) d| ≤ 2 * B := fun d j ↦ by
    rw [← (isLinearGridInterpolator_linearGridInterp G.dd).sub]
    refine abs_le.mpr (linearGridInterp_mem_Icc G.dd (fun i ↦ abs_le.mp ?_) d)
    simpa only [Pi.sub_apply] using (abs_sub _ _).trans (by linarith [hVB (i, j + 1), hVB (i, j)])
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hL_nn : 0 ≤ 2 * B / G.dd + 2 * B / G.dv := by
    have := G.dd_pos; have := G.dv_pos; positivity
  rw [Real.coe_toNNReal _ hL_nn, Real.dist_eq]
  rw [gridSpatialInterp_def, gridSpatialInterp_def,
    bilinearGridInterp_eq_linearGridInterp_y_x, bilinearGridInterp_eq_linearGridInterp_y_x]
  let fx := fun (j : ℤ) (d : ℝ) ↦ linearGridInterp G.dd (fun i ↦ V (i, j)) d
  have h1 : |linearGridInterp G.dv (fun j ↦ fx j (dCoord x - S.dStar)) (vCoord x) -
      linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord x)| ≤
      (2 * B / G.dd) * |dCoord x - dCoord y| := by
    have hstep : ∀ j : ℤ,
        |fx j (dCoord x - S.dStar) - fx j (dCoord y - S.dStar)| ≤
          (2 * B / G.dd) * |dCoord x - dCoord y| := fun j ↦ by
      dsimp only [fx]
      have hlip := (lipschitzWith_linearGridInterp G.dd_pos (by linarith : 0 ≤ 2 * B)
        (V := fun i ↦ V (i, j)) (hVx_jump j)).dist_le_mul
        (dCoord x - S.dStar) (dCoord y - S.dStar)
      rw [Real.coe_toNNReal _ (div_nonneg (by linarith) G.dd_pos.le), Real.dist_eq,
        Real.dist_eq] at hlip
      simpa only [sub_sub_sub_cancel_right] using hlip
    rw [← (isLinearGridInterpolator_linearGridInterp G.dv).sub]
    refine abs_le.mpr (linearGridInterp_mem_Icc G.dv (fun j ↦ abs_le.mp (hstep j)) (vCoord x))
  have h2 : |linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord x) -
      linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord y)| ≤
      (2 * B / G.dv) * |vCoord x - vCoord y| := by
    dsimp only [fx]
    have hlip := (lipschitzWith_linearGridInterp G.dv_pos (by linarith : 0 ≤ 2 * B)
      (V := fun j ↦ linearGridInterp G.dd (fun i ↦ V (i, j)) (dCoord y - S.dStar))
      (hVy_jump (dCoord y - S.dStar))).dist_le_mul (vCoord x) (vCoord y)
    rwa [Real.coe_toNNReal _ (div_nonneg (by linarith) G.dv_pos.le), Real.dist_eq,
      Real.dist_eq] at hlip
  have hd_dist : |dCoord x - dCoord y| ≤ dist x y := by
    simpa only [dCoord_def, PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
      PiLp.norm_apply_le (x - y) 0
  have hv_dist : |vCoord x - vCoord y| ≤ dist x y := by
    simpa only [vCoord_def, PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
      PiLp.norm_apply_le (x - y) 1
  calc |linearGridInterp G.dv (fun j ↦ fx j (dCoord x - S.dStar)) (vCoord x) -
        linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord y)|
      ≤ |linearGridInterp G.dv (fun j ↦ fx j (dCoord x - S.dStar)) (vCoord x) -
          linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord x)| +
        |linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord x) -
          linearGridInterp G.dv (fun j ↦ fx j (dCoord y - S.dStar)) (vCoord y)| :=
          abs_sub_le _ _ _
    _ ≤ (2 * B / G.dd) * |dCoord x - dCoord y| + (2 * B / G.dv) * |vCoord x - vCoord y| :=
        add_le_add h1 h2
    _ ≤ (2 * B / G.dd) * dist x y + (2 * B / G.dv) * dist x y :=
        add_le_add (mul_le_mul_of_nonneg_left hd_dist (div_nonneg (by linarith) G.dd_pos.le))
          (mul_le_mul_of_nonneg_left hv_dist (div_nonneg (by linarith) G.dv_pos.le))
    _ = (2 * B / G.dd + 2 * B / G.dv) * dist x y := by ring

/-- Clamped 3D trilinear grid interpolator `gridTrilinearInterp G t₀ A` is uniformly globally
Lipschitz in `x : StateVec` (uniform in `t : ℝ`) whenever grid controls satisfy `|A i j k| ≤ B`.
-/
theorem lipschitzWith_gridTrilinearInterp_state {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, |A i j k| ≤ B) (t : ℝ) :
    LipschitzWith (Real.toNNReal (2 * B / G.dd + 2 * B / G.dv))
      (fun x ↦ gridTrilinearInterp G t₀ A x t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, gridTrilinearInterp_def, gridTrilinearInterp_def,
    ← (isLinearGridInterpolator_linearGridInterp G.dt).sub]
  refine abs_le.mpr (linearGridInterp_mem_Icc G.dt (fun k ↦ abs_le.mp ?_) (t - t₀))
  have hlip := (lipschitzWith_gridSpatialInterp G
    (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ)))) hB_nn
    fun i hi j hj ↦ hB i hi j hj _ (toNat_min_le_max G.Nt k)).dist_le_mul x y
  simpa only [Pi.sub_apply, Real.dist_eq] using hlip

/-- Continuity of `t ↦ gridTrilinearInterp G t₀ A x t` for every fixed `x : StateVec`. -/
theorem continuous_gridTrilinearInterp_time {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) (x : StateVec) :
    Continuous (fun t ↦ gridTrilinearInterp G t₀ A x t) := by
  rw [show (fun t ↦ gridTrilinearInterp G t₀ A x t) =
      fun t ↦ linearGridInterp G.dt
        (fun k ↦ gridSpatialInterp G (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ)))) x)
        (t - t₀) from funext fun t ↦ gridTrilinearInterp_def G t₀ A x t]
  exact (continuous_linearGridInterp G.dt_pos _).comp (continuous_id.sub continuous_const)

end GridInterpLipschitz

/-! ### Closed-Loop Trajectory-Tracing ODE Existence, Uniqueness & Non-Anticipativity -/

section ClosedLoopODE

private lemma norm_stateVec_le (d v : ℝ) : ‖stateVec d v‖ ≤ |d| + |v| := by
  have hsplit : stateVec d v = d • stateVec 1 0 + v • stateVec 0 1 := by
    ext i; fin_cases i <;> simp [stateVec_def]
  have hn1 : ‖stateVec 1 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [stateVec_def, Fin.sum_univ_two]
  have hn2 : ‖stateVec 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [stateVec_def, Fin.sum_univ_two]
  calc ‖stateVec d v‖
      ≤ ‖d • stateVec 1 0‖ + ‖v • stateVec 0 1‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = |d| * 1 + |v| * 1 := by
        rw [norm_smul, norm_smul, hn1, hn2, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |d| + |v| := by ring

private def clampVel (Vmax v : ℝ) : ℝ := max (-Vmax) (min v Vmax)

private lemma clampVel_abs_le {Vmax : ℝ} (hV : 0 ≤ Vmax) (v : ℝ) : |clampVel Vmax v| ≤ Vmax := by
  rw [clampVel, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clampVel_eq_self {Vmax v : ℝ} (hv : |v| ≤ Vmax) : clampVel Vmax v = v := by
  rcases abs_le.mp hv with ⟨h1, h2⟩
  rw [clampVel, min_eq_left h2, max_eq_right h1]

private lemma clampVel_lip {Vmax : ℝ} (_hV : 0 ≤ Vmax) (v₁ v₂ : ℝ) :
    |clampVel Vmax v₁ - clampVel Vmax v₂| ≤ |v₁ - v₂| := by
  have hstep : ∀ a b : ℝ, max (-Vmax) (min b Vmax) ≤ max (-Vmax) (min a Vmax) + |a - b| := by
    intro a b
    refine max_le (by linarith [le_max_left (-Vmax) (min a Vmax), abs_nonneg (a - b)]) ?_
    refine le_trans ?_ (add_le_add (le_max_right (-Vmax) (min a Vmax)) le_rfl)
    rcases min_cases a Vmax with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha]; linarith [min_le_left b Vmax, neg_abs_le (a - b)]
    · rw [ha]; linarith [min_le_right b Vmax, abs_nonneg (a - b)]
  rw [clampVel, clampVel, abs_le]
  refine ⟨?_, ?_⟩
  · have := hstep v₁ v₂; linarith
  · have := hstep v₂ v₁; rw [abs_sub_comm] at this; linarith

private lemma continuousOn_fb_comp {fb : ℝ → StateVec → ℝ} {y : ℝ → StateVec} {s : Set ℝ}
    {K : ℝ≥0} (hcont : ∀ x : StateVec, ContinuousOn (fun t ↦ fb t x) s)
    (hlip : ∀ t ∈ s, LipschitzWith K (fb t)) (hy : ContinuousOn y s) :
    ContinuousOn (fun t ↦ fb t (y t)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨t, ht⟩ ↦ ?_
  have hy_pt : ContinuousWithinAt y s t := hy t ht
  have hfb_pt : ContinuousWithinAt (fun r ↦ fb r (y t)) s t := hcont (y t) t ht
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.mp hfb_pt (ε / 2) (half_pos hε)
  have hK_pos : 0 < (K : ℝ) + 1 := by positivity
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousWithinAt_iff.mp hy_pt
    (ε / (2 * ((K : ℝ) + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨r, hr⟩ hdist ↦ ?_⟩
  have hdist' : dist r t < min δ₁ δ₂ := hdist
  have hh1 := h₁ hr (lt_of_lt_of_le hdist' (min_le_left _ _))
  have hh2 := h₂ hr (lt_of_lt_of_le hdist' (min_le_right _ _))
  have hh3 : |fb r (y r) - fb r (y t)| ≤ K * dist (y r) (y t) := by
    simpa only [Real.dist_eq] using (hlip r hr).dist_le_mul (y r) (y t)
  have hh4 : (K : ℝ) * dist (y r) (y t) < ε / 2 := by
    calc (K : ℝ) * dist (y r) (y t) ≤ (K : ℝ) * (ε / (2 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hh2.le K.2
      _ < ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) := by
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hK_pos.ne']
  rw [Real.dist_eq] at hh1 ⊢
  exact (abs_sub_le (fb r (y r)) (fb r (y t)) (fb t (y t))).trans_lt (by linarith)

private lemma lipschitzWith_dynField_of_fb {K : ℝ≥0} {fb : ℝ → StateVec → ℝ}
    {s : Set ℝ} (hfb : ∀ t ∈ s, LipschitzWith K (fb t)) :
    ∀ t ∈ s, LipschitzWith (1 + K) (fun x ↦ dynField x (fb t x)) := by
  intro t ht
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : dynField x (fb t x) - dynField y (fb t y) =
      stateVec (-(vCoord x - vCoord y)) (fb t x - fb t y) := by
    ext i; fin_cases i <;> simp [dynField_apply, vCoord_def, stateVec_def]; ring
  rw [dist_eq_norm, hsub]
  have hv_dist : |vCoord x - vCoord y| ≤ dist x y := by
    simpa only [vCoord_def, PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
      PiLp.norm_apply_le (x - y) 1
  have hfb_dist : |fb t x - fb t y| ≤ K * dist x y := by
    simpa only [Real.dist_eq] using (hfb t ht).dist_le_mul x y
  calc ‖stateVec (-(vCoord x - vCoord y)) (fb t x - fb t y)‖
      ≤ |-(vCoord x - vCoord y)| + |fb t x - fb t y| := norm_stateVec_le _ _
    _ = |vCoord x - vCoord y| + |fb t x - fb t y| := by rw [abs_neg]
    _ ≤ dist x y + K * dist x y := add_le_add hv_dist hfb_dist
    _ = ((1 + K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma closedLoop_piece_exists {S : TrafficSignal} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (x₀ : StateVec)
    (fb : ℝ → StateVec → ℝ) {K : ℝ≥0}
    (hcont : ∀ x : StateVec, ContinuousOn (fun t ↦ fb t x) (Set.Icc t₀ t₁))
    (hlip : ∀ t ∈ Set.Icc t₀ t₁, LipschitzWith K (fb t))
    (hmem : ∀ t ∈ Set.Icc t₀ t₁, ∀ x : StateVec, fb t x ∈ controlSet S) :
    ∃ y : ℝ → StateVec, Continuous y ∧ y t₀ = x₀ ∧
      ∀ r ∈ Set.Icc t₀ t₁, y r = odeTraj t₀ x₀ (fun s ↦ fb s (y s)) r := by
  let M : ℝ := max S.alpha S.beta
  have hM_nn : 0 ≤ M := S.alpha_pos.le.trans (le_max_left S.alpha S.beta)
  let Vmax : ℝ := |vCoord x₀| + M * (t₁ - t₀) + 1
  have hVmax_pos : 0 < Vmax := by
    dsimp [Vmax]
    linarith [abs_nonneg (vCoord x₀), mul_nonneg hM_nn (sub_nonneg.mpr ht)]
  let f : ℝ → StateVec → StateVec := fun t x ↦ stateVec (-clampVel Vmax (vCoord x)) (fb t x)
  let L : ℝ≥0 := Real.toNNReal (Vmax + M)
  let a : ℝ≥0 := L * Real.toNNReal (t₁ - t₀) + 1
  have hL_eq : (L : ℝ) = Vmax + M := Real.coe_toNNReal _ (by linarith)
  have hPL : IsPicardLindelof f (⟨t₀, le_rfl, ht⟩ : Set.Icc t₀ t₁) x₀ a 0 L (1 + K) := by
    refine ⟨fun t ht' ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_,
      fun x _ ↦ ?_, fun t ht' x _ ↦ ?_, ?_⟩
    · have hsub : f t x - f t y =
          stateVec (-(clampVel Vmax (vCoord x) - clampVel Vmax (vCoord y))) (fb t x - fb t y) := by
        ext i; fin_cases i <;> simp [f, stateVec_def]; ring
      rw [dist_eq_norm, hsub]
      have hv_dist : |vCoord x - vCoord y| ≤ dist x y := by
        simpa only [vCoord_def, PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
          PiLp.norm_apply_le (x - y) 1
      have hfb_dist : |fb t x - fb t y| ≤ K * dist x y := by
        simpa only [Real.dist_eq] using (hlip t ht').dist_le_mul x y
      calc ‖stateVec (-(clampVel Vmax (vCoord x) - clampVel Vmax (vCoord y))) (fb t x - fb t y)‖
          ≤ |-(clampVel Vmax (vCoord x) - clampVel Vmax (vCoord y))| + |fb t x - fb t y| :=
            norm_stateVec_le _ _
        _ = |clampVel Vmax (vCoord x) - clampVel Vmax (vCoord y)| + |fb t x - fb t y| := by
            rw [abs_neg]
        _ ≤ |vCoord x - vCoord y| + K * dist x y :=
            add_le_add (clampVel_lip hVmax_pos.le _ _) hfb_dist
        _ ≤ dist x y + K * dist x y := add_le_add hv_dist le_rfl
        _ = ((1 + K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    · rw [show (fun t ↦ f t x) = fun t ↦ stateVec (-clampVel Vmax (vCoord x)) (fb t x) from rfl]
      exact continuous_stateVec.comp_continuousOn (continuousOn_const.prodMk (hcont x))
    · rw [hL_eq]
      have hfb_le : |fb t x| ≤ M := by
        simpa only [Real.norm_eq_abs] using
          control_norm_bound (S := S) (fun _ ↦ hmem t ht' x) 0
      exact (norm_stateVec_le _ _).trans
        (add_le_add (by rw [abs_neg]; exact clampVel_abs_le hVmax_pos.le _) hfb_le)
    · simp only [max_eq_left (sub_nonneg.mpr ht), sub_self]
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_zero,
        Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
      linarith
  obtain ⟨y, hy0, hy_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hv_deriv : ∀ r ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun s ↦ vCoord (y s)) (fb r (y r)) (Set.Icc t₀ t₁) r := by
    intro r hr
    have hcomp :=
      (EuclideanSpace.proj (1 : Fin 2) : StateVec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        r (hy_deriv r hr)
    convert hcomp using 1
    · ext s; rw [vCoord_def]; rfl
    · change fb r (y r) = (f r (y r)) 1; simp [f, stateVec_def]
  have hv_bound : ∀ r ∈ Set.Icc t₀ t₁, |vCoord (y r)| ≤ Vmax := by
    intro r hr
    have hfb_bd : ∀ s ∈ Set.Icc t₀ t₁, ‖fb s (y s)‖ ≤ M := fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using control_norm_bound (S := S) (fun _ ↦ hmem s hs _) 0
    have hdiff := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hv_deriv hfb_bd
      ⟨le_rfl, ht⟩ hr
    rw [hy0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at hdiff
    have hsub : |vCoord (y r)| ≤ |vCoord x₀| + |vCoord (y r) - vCoord x₀| := by
      simpa only [add_sub_cancel] using abs_add_le (vCoord x₀) (vCoord (y r) - vCoord x₀)
    have hm_le : M * (r - t₀) ≤ M * (t₁ - t₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hr.2]) hM_nn
    dsimp [Vmax]
    linarith
  have hd_deriv : ∀ r ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun s ↦ dCoord (y s)) (-vCoord (y r)) (Set.Icc t₀ t₁) r := by
    intro r hr
    have hcomp :=
      (EuclideanSpace.proj (0 : Fin 2) : StateVec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        r (hy_deriv r hr)
    convert hcomp using 1
    · ext s; rw [dCoord_def]; rfl
    · change -vCoord (y r) = (f r (y r)) 0
      simp [f, stateVec_def, clampVel_eq_self (hv_bound r hr)]
  have hy_cont : ContinuousOn y (Set.Icc t₀ t₁) := HasDerivWithinAt.continuousOn hy_deriv
  let u : ℝ → ℝ := fun s ↦ fb s (y s)
  have hu_cont : ContinuousOn u (Set.Icc t₀ t₁) := continuousOn_fb_comp hcont hlip hy_cont
  let yExt : ℝ → StateVec := fun r ↦ y (Set.projIcc t₀ t₁ ht r).1
  have hyExt_cont : Continuous yExt :=
    hy_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc t₀ t₁ ht r).2
  have hyExt_eq : ∀ r ∈ Set.Icc t₀ t₁, yExt r = y r := fun r hr ↦
    congrArg y (congrArg Subtype.val (Set.projIcc_of_mem ht hr))
  refine ⟨yExt, hyExt_cont, by rw [hyExt_eq t₀ ⟨le_rfl, ht⟩, hy0], fun r hr ↦ ?_⟩
  have hu_int : IntervalIntegrable u volume t₀ r :=
    (hu_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hr)).intervalIntegrable
  have hy0' : y t₀ = x₀ := hy0
  have hv_eq : ∀ q ∈ Set.Icc t₀ r, vCoord (y q) = odeVel t₀ (vCoord x₀) u q := by
    intro q hq
    have hq_mem : q ∈ Set.Icc t₀ t₁ := ⟨hq.1, hq.2.trans hr.2⟩
    have hu_int_q : IntervalIntegrable u volume t₀ q :=
      (hu_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hq_mem)).intervalIntegrable
    have hv_cont_q : ContinuousOn (fun s ↦ vCoord (y s)) (Set.uIcc t₀ q) := by
      rw [Set.uIcc_of_le hq.1]
      exact (continuous_vCoord.comp_continuousOn hy_cont).mono
        (Set.Icc_subset_Icc le_rfl (hq.2.trans hr.2))
    have hint_q := intervalIntegral.integral_eq_sub_of_hasDeriv_right hv_cont_q (fun s hs ↦ by
      rw [min_eq_left hq.1, max_eq_right hq.1] at hs
      exact (hv_deriv s ⟨hs.1.le, hs.2.le.trans (hq.2.trans hr.2)⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le (hq.2.trans hr.2))) |>.hasDerivWithinAt) hu_int_q
    rw [odeVel_def, hint_q, hy0']
    ring
  have hd_eq : dCoord (y r) = odePos t₀ (dCoord x₀) (vCoord x₀) u r := by
    have hv_ode_cont : ContinuousOn (odeVel t₀ (vCoord x₀) u) (Set.Icc t₀ r) := by
      have hsub : Set.EqOn (odeVel t₀ (vCoord x₀) u) (fun s ↦ vCoord (y s)) (Set.Icc t₀ r) :=
        fun q hq ↦ (hv_eq q hq).symm
      exact ((continuous_vCoord.comp_continuousOn hy_cont).mono
        (Set.Icc_subset_Icc le_rfl hr.2)).congr hsub
    have hd_cont_r : ContinuousOn (fun s ↦ dCoord (y s)) (Set.uIcc t₀ r) := by
      rw [Set.uIcc_of_le hr.1]
      exact (continuous_dCoord.comp_continuousOn hy_cont).mono (Set.Icc_subset_Icc le_rfl hr.2)
    have hint_d := intervalIntegral.integral_eq_sub_of_hasDeriv_right hd_cont_r (fun s hs ↦ by
      rw [min_eq_left hr.1, max_eq_right hr.1] at hs
      have hs_mem : s ∈ Set.Icc t₀ t₁ := ⟨hs.1.le, hs.2.le.trans hr.2⟩
      have hdv := (hd_deriv s hs_mem).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))
      rw [hv_eq s ⟨hs.1.le, hs.2.le⟩] at hdv
      exact hdv.hasDerivWithinAt)
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1]
        exact (continuous_neg.comp_continuousOn hv_ode_cont).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_neg, hy0'] at hint_d
    rw [odePos_def]
    linarith
  have hy_ode : y r = odeTraj t₀ x₀ u r := by
    rw [← stateVec_eta (y r), hd_eq, hv_eq r ⟨hr.1, le_rfl⟩, odeTraj_def]
  rw [hyExt_eq r hr, hy_ode]
  exact odeTraj_congr_Ico (fun s hs ↦ by simp only [u]; rw [hyExt_eq s ⟨hs.1, hs.2.le.trans hr.2⟩])
    r ⟨hr.1, le_rfl⟩

private lemma closedLoop_piece_unique {S : TrafficSignal} {a b tStart : ℝ} (hab : a ≤ b)
    (_ht : tStart ≤ a) (fb : ℝ → StateVec → ℝ) {K : ℝ≥0}
    (hcont : ∀ x : StateVec, ContinuousOn (fun t ↦ fb t x) (Set.Icc a b))
    (hlip : ∀ t ∈ Set.Ico a b, LipschitzWith K (fb t))
    {y₁ y₂ : ℝ → StateVec} {u₁ u₂ : ℝ → ℝ}
    (hm₁ : Measurable u₁) (hc₁ : ∀ s, u₁ s ∈ controlSet S)
    (hm₂ : Measurable u₂) (hc₂ : ∀ s, u₂ s ∈ controlSet S)
    (hu₁ : ∀ s ∈ Set.Ico a b, u₁ s = fb s (y₁ s))
    (hu₂ : ∀ s ∈ Set.Ico a b, u₂ s = fb s (y₂ s))
    (hx₁ : ∀ r ∈ Set.Icc a b, y₁ r = odeTraj tStart (y₁ tStart) u₁ r)
    (hx₂ : ∀ r ∈ Set.Icc a b, y₂ r = odeTraj tStart (y₂ tStart) u₂ r)
    (hy₁_cont : ContinuousOn y₁ (Set.Icc a b)) (hy₂_cont : ContinuousOn y₂ (Set.Icc a b))
    (ha_eq : y₁ a = y₂ a) :
    Set.EqOn y₁ y₂ (Set.Icc a b) := by
  have hderiv : ∀ (y : ℝ → StateVec) (u : ℝ → ℝ),
      Measurable u → (∀ s, u s ∈ controlSet S) → ContinuousOn y (Set.Icc a b) →
      (∀ s ∈ Set.Ico a b, u s = fb s (y s)) →
      (∀ r ∈ Set.Icc a b, y r = odeTraj tStart (y tStart) u r) →
      ∀ t ∈ Set.Ico a b, HasDerivWithinAt y (dynField (y t) (fb t (y t))) (Set.Ici t) t := by
    intro y u hm hc hy hy_fb hy_ode t ht_mem
    have hfb_cont : ContinuousOn (fun s ↦ fb s (y s)) (Set.Ico a b) :=
      continuousOn_fb_comp (fun x ↦ (hcont x).mono Set.Ico_subset_Icc_self) hlip
        (hy.mono Set.Ico_subset_Icc_self)
    have hmem_Ioi : Set.Ico a b ∈ nhdsWithin t (Set.Ioi t) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT ht_mem.2) fun z hz ↦ ⟨ht_mem.1.trans hz.1.le, hz.2⟩
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ fb s (y s)) (nhdsWithin t (Set.Ioi t))
        volume :=
      (hfb_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ico t).filter_mono
        (nhdsWithin_le_of_mem hmem_Ioi)
    have hc_Ioi : ContinuousWithinAt (fun s ↦ fb s (y s)) (Set.Ioi t) t :=
      (hfb_cont t ht_mem).mono_of_mem_nhdsWithin hmem_Ioi
    have hhint_a : IntervalIntegrable (fun s ↦ fb s (y s)) volume a t :=
      (hfb_cont.mono (by
        rw [Set.uIcc_of_le ht_mem.1]
        exact Set.Icc_subset_Ico_right ht_mem.2)).intervalIntegrable
    have hdv_vel : HasDerivWithinAt (fun r ↦ vCoord (y a) + ∫ s in a..r, fb s (y s))
        (fb t (y t)) (Set.Ici t) t :=
      (intervalIntegral.integral_hasDerivWithinAt_right hhint_a hmeas hc_Ioi).const_add _
    have hy_ode_a : ∀ r ∈ Set.Ico a b, y r = odeTraj a (y a) u r := fun r hr ↦ by
      rw [hy_ode a ⟨le_rfl, hab⟩, odeTraj_concat hm hc, ← hy_ode r ⟨hr.1, hr.2.le⟩]
    have hy_fb_ode : ∀ r ∈ Set.Ico a b,
        y r = stateVec (odePos a (dCoord (y a)) (vCoord (y a)) u r)
          (vCoord (y a) + ∫ s in a..r, fb s (y s)) := by
      intro r hr
      have hint_eq : ∫ s in a..r, u s = ∫ s in a..r, fb s (y s) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
        rw [Set.uIoc_of_le hr.1] at hs
        exact hy_fb s ⟨hs.1.le, hs.2.trans_lt hr.2⟩
      rw [hy_ode_a r hr, odeTraj_def, odeVel_def, hint_eq]
    have hdv_pos : HasDerivWithinAt (odePos a (dCoord (y a)) (vCoord (y a)) u)
        (-odeVel a (vCoord (y a)) u t) (Set.Ici t) t :=
      (hasDerivAt_odePos_of_bounded hm (control_norm_bound hc) t).hasDerivWithinAt
    have hv_t : odeVel a (vCoord (y a)) u t = vCoord (y t) := by
      rw [hy_ode_a t ht_mem, vCoord_odeTraj]
    rw [hv_t] at hdv_pos
    have hdv_comb : HasDerivWithinAt
        (fun r ↦ (odePos a (dCoord (y a)) (vCoord (y a)) u r) • stateVec 1 0 +
          (vCoord (y a) + ∫ s in a..r, fb s (y s)) • stateVec 0 1)
        ((-vCoord (y t)) • stateVec 1 0 + (fb t (y t)) • stateVec 0 1) (Set.Ici t) t :=
      (hdv_pos.smul_const _).add (hdv_vel.smul_const _)
    have hderiv_eq : (-vCoord (y t)) • stateVec 1 0 + (fb t (y t)) • stateVec 0 1 =
        dynField (y t) (fb t (y t)) := by
      ext i; fin_cases i <;> simp [dynField_apply, vCoord_def, stateVec_def]
    rw [hderiv_eq] at hdv_comb
    refine hdv_comb.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE ht_mem.2] with r hr
      have hr_mem : r ∈ Set.Ico a b := ⟨ht_mem.1.trans hr.1, hr.2⟩
      rw [hy_fb_ode r hr_mem]
      ext i; fin_cases i <;> simp [stateVec_def]
    · rw [hy_fb_ode t ht_mem]
      ext i; fin_cases i <;> simp [stateVec_def]
  refine ODE_solution_unique_of_mem_Icc_right (K := 1 + K) (s := fun _ ↦ Set.univ)
    (fun t ht_mem ↦ (lipschitzWith_dynField_of_fb hlip t ht_mem).lipschitzOnWith)
    hy₁_cont (hderiv y₁ u₁ hm₁ hc₁ hy₁_cont hu₁ hx₁) (fun _ _ ↦ trivial)
    hy₂_cont (hderiv y₂ u₂ hm₂ hc₂ hy₂_cont hu₂ hx₂) (fun _ _ ↦ trivial) ha_eq

private lemma splice_closedLoop_solution {S : TrafficSignal} {t₀ t₁ t₂ : ℝ} (h01 : t₀ ≤ t₁)
    (_h12 : t₁ ≤ t₂) {x₀ : StateVec} (fb : (ℝ → StateVec) → ℝ → ℝ)
    (hfb_adm : ∀ y : ℝ → StateVec, Continuous y →
      Measurable (fb y) ∧ ∀ s, fb y s ∈ controlSet S)
    (hfb_local : ∀ y₁ y₂ : ℝ → StateVec, ∀ s, y₁ s = y₂ s → fb y₁ s = fb y₂ s)
    {y₁ y₂ : ℝ → StateVec} (hy₁_cont : Continuous y₁) (hy₂_cont : Continuous y₂)
    (hy₁_0 : y₁ t₀ = x₀) (hy₂_1 : y₂ t₁ = y₁ t₁)
    (hy₁_sol : ∀ r ∈ Set.Icc t₀ t₁, y₁ r = odeTraj t₀ x₀ (fb y₁) r)
    (hy₂_sol : ∀ r ∈ Set.Icc t₁ t₂, y₂ r = odeTraj t₁ (y₁ t₁) (fb y₂) r) :
    let y : ℝ → StateVec := fun r ↦ if r ≤ t₁ then y₁ r else y₂ r
    Continuous y ∧ y t₀ = x₀ ∧ ∀ r ∈ Set.Icc t₀ t₂, y r = odeTraj t₀ x₀ (fb y) r := by
  intro y
  have hy_cont : Continuous y := Continuous.if_le hy₁_cont hy₂_cont continuous_id continuous_const
    fun r hr ↦ by rw [hr, hy₂_1]
  obtain ⟨hm, hc⟩ := hfb_adm y hy_cont
  have hy_0 : y t₀ = x₀ := by dsimp [y]; rw [ite_eq_left h01, hy₁_0]
  have hy_1 : ∀ r ∈ Set.Icc t₀ t₁, y r = y₁ r := fun r hr ↦ by dsimp [y]; rw [ite_eq_left hr.2]
  have hy_2 : ∀ r ∈ Set.Icc t₁ t₂, y r = y₂ r := fun r hr ↦ by
    dsimp [y]; split_ifs with hrt
    · rw [le_antisymm hrt hr.1, hy₂_1]
    · rfl
  refine ⟨hy_cont, hy_0, fun r hr ↦ ?_⟩
  have heq_t1 : odeTraj t₀ x₀ (fb y) t₁ = y₁ t₁ := by
    rw [hy₁_sol t₁ ⟨h01, le_rfl⟩]
    exact odeTraj_congr_Ico (b := t₁) (x := x₀)
      (fun s hs ↦ hfb_local y y₁ s (hy_1 s ⟨hs.1, hs.2.le⟩)) t₁ ⟨h01, le_rfl⟩
  rcases le_total r t₁ with hrt | htr
  · rw [hy_1 r ⟨hr.1, hrt⟩, hy₁_sol r ⟨hr.1, hrt⟩]
    exact odeTraj_congr_Ico (b := r) (x := x₀)
      (fun s hs ↦ (hfb_local y y₁ s (hy_1 s ⟨hs.1, hs.2.le.trans hrt⟩)).symm) r
      ⟨hr.1, le_rfl⟩
  · rw [hy_2 r ⟨htr, hr.2⟩, hy₂_sol r ⟨htr, hr.2⟩, ← odeTraj_concat hm hc (t₁ := t₁), heq_t1]
    exact odeTraj_congr_Ico (b := r) (x := y₁ t₁)
      (fun s hs ↦ (hfb_local y y₂ s (hy_2 s ⟨hs.1, hs.2.le.trans hr.2⟩)).symm) r
      ⟨htr, le_rfl⟩

/-- Global Lipschitz bound `K` for a grid control table `A : ℕ → ℕ → ℝ` in `controlSet S`. -/
private lemma lip_gridSpatialInterp_control {S : TrafficSignal} (G : SLGrid S)
    {A : ℕ → ℕ → ℝ} (hA : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A i j ∈ controlSet S) :
    LipschitzWith (Real.toNNReal (2 * max S.alpha S.beta / G.dd + 2 * max S.alpha S.beta / G.dv))
      (gridSpatialInterp G A) :=
  lipschitzWith_gridSpatialInterp G A (S.alpha_pos.le.trans (le_max_left S.alpha S.beta))
    fun i hi j hj ↦ by
      simpa only [Real.norm_eq_abs] using
        control_norm_bound (S := S) (fun _ ↦ hA i hi j hj) 0

private lemma lip_gridTrilinearInterp_control {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    {A : ℕ → ℕ → ℕ → ℝ} (hA : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A i j k ∈ controlSet S)
    (t : ℝ) :
    LipschitzWith (Real.toNNReal (2 * max S.alpha S.beta / G.dd + 2 * max S.alpha S.beta / G.dv))
      (fun x ↦ gridTrilinearInterp G t₀ A x t) :=
  lipschitzWith_gridTrilinearInterp_state G t₀ A
    (S.alpha_pos.le.trans (le_max_left S.alpha S.beta))
    (fun i hi j hj k hk ↦ by
      simpa only [Real.norm_eq_abs] using
        control_norm_bound (S := S) (fun _ ↦ hA i hi j hj k hk) 0) t

/-- **Deterministic Closed-Loop Trajectory-Tracing Existence & Uniqueness**
(`numerics.tex:137–139`): for any initial time-state `(tStart, x₀)`, horizon `tEnd ≥ tStart`, and
grid controls `A_YR, A_G` valued in `controlSet S`, there exists a continuous closed-loop ODE
trajectory `y` satisfying `y r = odeTraj tStart x₀ (detTracedFeedback G tY A_YR A_G y) r` on
`[tStart, tEnd]`, unique among all continuous-on-`[tStart, tEnd]` solutions. -/
theorem existsUnique_detTracedTrajectory {S : TrafficSignal} (G : SLGrid S) (tY : ℝ)
    {A_YR : ℕ → ℕ → ℕ → ℝ} {A_G : ℕ → ℕ → ℝ}
    (hYR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_YR i j k ∈ controlSet S)
    (hG : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A_G i j ∈ controlSet S)
    {tStart tEnd : ℝ} (ht : tStart ≤ tEnd) (x₀ : StateVec) :
    ∃ y : ℝ → StateVec, Continuous y ∧ y tStart = x₀ ∧
      (∀ r ∈ Set.Icc tStart tEnd,
        y r = odeTraj tStart x₀ (detTracedFeedback G tY A_YR A_G y) r) ∧
      ∀ y₂ : ℝ → StateVec, ContinuousOn y₂ (Set.Icc tStart tEnd) → y₂ tStart = x₀ →
        (∀ r ∈ Set.Icc tStart tEnd,
          y₂ r = odeTraj tStart x₀ (detTracedFeedback G tY A_YR A_G y₂) r) →
        Set.EqOn y y₂ (Set.Icc tStart tEnd) := by
  let K : ℝ≥0 := Real.toNNReal (2 * max S.alpha S.beta / G.dd + 2 * max S.alpha S.beta / G.dv)
  have exist_yr : ∀ a b, a ≤ b → ∀ xₐ,
      ∃ y : ℝ → StateVec, Continuous y ∧ y a = xₐ ∧
        ∀ r ∈ Set.Icc a b, y r = odeTraj a xₐ (fun s ↦ gridTrilinearInterp G tY A_YR (y s) s) r :=
    fun a b hab xₐ ↦ closedLoop_piece_exists hab xₐ
      (fun t x ↦ gridTrilinearInterp G tY A_YR x t)
      (fun x ↦ (continuous_gridTrilinearInterp_time G tY A_YR x).continuousOn)
      (fun t _ ↦ lip_gridTrilinearInterp_control G tY hYR t)
      (fun t _ x ↦ gridTrilinearInterp_mem_controlSet G tY hYR x t)
  have exist_g : ∀ a b, a ≤ b → ∀ xₐ,
      ∃ y : ℝ → StateVec, Continuous y ∧ y a = xₐ ∧
        ∀ r ∈ Set.Icc a b, y r = odeTraj a xₐ (fun s ↦ gridSpatialInterp G A_G (y s)) r :=
    fun a b hab xₐ ↦ closedLoop_piece_exists hab xₐ (fun _ x ↦ gridSpatialInterp G A_G x)
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ lip_gridSpatialInterp_control G hG)
      (fun _ _ x ↦ mem_controlSet_iff.mpr (gridSpatialInterp_mem_Icc G
        (fun i hi j hj ↦ mem_controlSet_iff.mp (hG i hi j hj)) x))
  have uniq_yr : ∀ a b t₀, a ≤ b → t₀ ≤ a → b ≤ tG S tY →
      ∀ y₁ y₂ : ℝ → StateVec, ContinuousOn y₁ (Set.Icc t₀ b) → ContinuousOn y₂ (Set.Icc t₀ b) →
      (∀ r ∈ Set.Icc t₀ b, y₁ r = odeTraj t₀ (y₁ t₀) (detTracedFeedback G tY A_YR A_G y₁) r) →
      (∀ r ∈ Set.Icc t₀ b, y₂ r = odeTraj t₀ (y₂ t₀) (detTracedFeedback G tY A_YR A_G y₂) r) →
      y₁ a = y₂ a → Set.EqOn y₁ y₂ (Set.Icc a b) := by
    intro a b t₀ hab ht₀ hb y₁ y₂ hy₁ hy₂ hs₁ hs₂ ha_eq
    let y₁' := fun r ↦ y₁ (Set.projIcc t₀ b (ht₀.trans hab) r).1
    let y₂' := fun r ↦ y₂ (Set.projIcc t₀ b (ht₀.trans hab) r).1
    obtain ⟨hm₁, hc₁⟩ := detTracedFeedback_admissible G tY hYR hG
      (hy₁.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun r ↦ (Set.projIcc t₀ b (ht₀.trans hab) r).2)
    obtain ⟨hm₂, hc₂⟩ := detTracedFeedback_admissible G tY hYR hG
      (hy₂.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun r ↦ (Set.projIcc t₀ b (ht₀.trans hab) r).2)
    refine closedLoop_piece_unique hab ht₀ (fun t x ↦ gridTrilinearInterp G tY A_YR x t)
      (fun x ↦ (continuous_gridTrilinearInterp_time G tY A_YR x).continuousOn)
      (fun t _ ↦ lip_gridTrilinearInterp_control G tY hYR t) hm₁ hc₁ hm₂ hc₂
      (fun s hs ↦ by
        rw [detTracedFeedback_def, ite_eq_left (hs.2.trans_le hb)]
        exact congrArg (fun x ↦ gridTrilinearInterp G tY A_YR x s)
          (congrArg y₁ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨ht₀.trans hs.1, hs.2.le⟩))))
      (fun s hs ↦ by
        rw [detTracedFeedback_def, ite_eq_left (hs.2.trans_le hb)]
        exact congrArg (fun x ↦ gridTrilinearInterp G tY A_YR x s)
          (congrArg y₂ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨ht₀.trans hs.1, hs.2.le⟩))))
      (fun r hr ↦ by
        rw [hs₁ r ⟨ht₀.trans hr.1, hr.2⟩]
        exact odeTraj_congr_Ico (b := r) (x := y₁ t₀) (fun s hs ↦ by
          have heq : y₁ s = y₁' s := congrArg y₁ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨hs.1, hs.2.le.trans hr.2⟩)).symm
          rw [detTracedFeedback_def, detTracedFeedback_def, heq]; rfl) r ⟨ht₀.trans hr.1, le_rfl⟩)
      (fun r hr ↦ by
        rw [hs₂ r ⟨ht₀.trans hr.1, hr.2⟩]
        exact odeTraj_congr_Ico (b := r) (x := y₂ t₀) (fun s hs ↦ by
          have heq : y₂ s = y₂' s := congrArg y₂ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨hs.1, hs.2.le.trans hr.2⟩)).symm
          rw [detTracedFeedback_def, detTracedFeedback_def, heq]; rfl) r ⟨ht₀.trans hr.1, le_rfl⟩)
      (hy₁.mono (Set.Icc_subset_Icc_left ht₀)) (hy₂.mono (Set.Icc_subset_Icc_left ht₀)) ha_eq
  have uniq_g : ∀ a b t₀, a ≤ b → t₀ ≤ a → tG S tY ≤ a →
      ∀ y₁ y₂ : ℝ → StateVec, ContinuousOn y₁ (Set.Icc t₀ b) → ContinuousOn y₂ (Set.Icc t₀ b) →
      (∀ r ∈ Set.Icc t₀ b, y₁ r = odeTraj t₀ (y₁ t₀) (detTracedFeedback G tY A_YR A_G y₁) r) →
      (∀ r ∈ Set.Icc t₀ b, y₂ r = odeTraj t₀ (y₂ t₀) (detTracedFeedback G tY A_YR A_G y₂) r) →
      y₁ a = y₂ a → Set.EqOn y₁ y₂ (Set.Icc a b) := by
    intro a b t₀ hab ht₀ ha y₁ y₂ hy₁ hy₂ hs₁ hs₂ ha_eq
    let y₁' := fun r ↦ y₁ (Set.projIcc t₀ b (ht₀.trans hab) r).1
    let y₂' := fun r ↦ y₂ (Set.projIcc t₀ b (ht₀.trans hab) r).1
    obtain ⟨hm₁, hc₁⟩ := detTracedFeedback_admissible G tY hYR hG
      (hy₁.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun r ↦ (Set.projIcc t₀ b (ht₀.trans hab) r).2)
    obtain ⟨hm₂, hc₂⟩ := detTracedFeedback_admissible G tY hYR hG
      (hy₂.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun r ↦ (Set.projIcc t₀ b (ht₀.trans hab) r).2)
    refine closedLoop_piece_unique hab ht₀ (fun _ x ↦ gridSpatialInterp G A_G x)
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ lip_gridSpatialInterp_control G hG)
      hm₁ hc₁ hm₂ hc₂
      (fun s hs ↦ by
        rw [detTracedFeedback_def, ite_eq_right (not_lt.mpr (ha.trans hs.1))]
        exact congrArg (gridSpatialInterp G A_G)
          (congrArg y₁ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨ht₀.trans hs.1, hs.2.le⟩))))
      (fun s hs ↦ by
        rw [detTracedFeedback_def, ite_eq_right (not_lt.mpr (ha.trans hs.1))]
        exact congrArg (gridSpatialInterp G A_G)
          (congrArg y₂ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨ht₀.trans hs.1, hs.2.le⟩))))
      (fun r hr ↦ by
        rw [hs₁ r ⟨ht₀.trans hr.1, hr.2⟩]
        exact odeTraj_congr_Ico (b := r) (x := y₁ t₀) (fun s hs ↦ by
          have heq : y₁ s = y₁' s := congrArg y₁ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨hs.1, hs.2.le.trans hr.2⟩)).symm
          rw [detTracedFeedback_def, detTracedFeedback_def, heq]; rfl) r ⟨ht₀.trans hr.1, le_rfl⟩)
      (fun r hr ↦ by
        rw [hs₂ r ⟨ht₀.trans hr.1, hr.2⟩]
        exact odeTraj_congr_Ico (b := r) (x := y₂ t₀) (fun s hs ↦ by
          have heq : y₂ s = y₂' s := congrArg y₂ (congrArg Subtype.val
            (Set.projIcc_of_mem (ht₀.trans hab) ⟨hs.1, hs.2.le.trans hr.2⟩)).symm
          rw [detTracedFeedback_def, detTracedFeedback_def, heq]; rfl) r ⟨ht₀.trans hr.1, le_rfl⟩)
      (hy₁.mono (Set.Icc_subset_Icc_left ht₀)) (hy₂.mono (Set.Icc_subset_Icc_left ht₀)) ha_eq
  by_cases h1 : tEnd ≤ tG S tY
  · obtain ⟨y, hyc, hy0, hysol⟩ := exist_yr tStart tEnd ht x₀
    refine ⟨y, hyc, hy0, fun r hr ↦ ?_, fun y₂ hy₂c hy₂0 hy₂sol ↦ ?_⟩
    · rw [hysol r hr]
      exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦ by
        rw [detTracedFeedback_def, ite_eq_left ((hs.2.trans_le hr.2).trans_le h1)]) r
        ⟨hr.1, le_rfl⟩
    · exact uniq_yr tStart tEnd tStart ht le_rfl h1 y y₂ hyc.continuousOn hy₂c
        (fun q hq ↦ by
          rw [hysol q hq, hy0]
          exact odeTraj_congr_Ico (b := q) (x := x₀) (fun s hs ↦ by
            rw [detTracedFeedback_def, ite_eq_left ((hs.2.trans_le hq.2).trans_le h1)]) q
            ⟨hq.1, le_rfl⟩)
        (fun q hq ↦ by rw [hy₂0]; exact hy₂sol q hq) (hy0.trans hy₂0.symm)
  · have htg_lt : tG S tY < tEnd := lt_of_not_ge h1
    by_cases h2 : tG S tY ≤ tStart
    · obtain ⟨y, hyc, hy0, hysol⟩ := exist_g tStart tEnd ht x₀
      refine ⟨y, hyc, hy0, fun r hr ↦ ?_, fun y₂ hy₂c hy₂0 hy₂sol ↦ ?_⟩
      · rw [hysol r hr]
        exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦ by
          rw [detTracedFeedback_def, ite_eq_right (not_lt.mpr (h2.trans hs.1))]) r
          ⟨hr.1, le_rfl⟩
      · exact uniq_g tStart tEnd tStart ht le_rfl h2 y y₂ hyc.continuousOn hy₂c
          (fun q hq ↦ by
            rw [hysol q hq, hy0]
            exact odeTraj_congr_Ico (b := q) (x := x₀) (fun s hs ↦ by
              rw [detTracedFeedback_def, ite_eq_right (not_lt.mpr (h2.trans hs.1))]) q
              ⟨hq.1, le_rfl⟩)
          (fun q hq ↦ by rw [hy₂0]; exact hy₂sol q hq) (hy0.trans hy₂0.symm)
    · have hst_lt : tStart < tG S tY := lt_of_not_ge h2
      obtain ⟨y₁, hy₁c, hy₁0, hy₁sol⟩ := exist_yr tStart (tG S tY) hst_lt.le x₀
      obtain ⟨y₂, hy₂c, hy₂0, hy₂sol⟩ := exist_g (tG S tY) tEnd htg_lt.le (y₁ (tG S tY))
      have hy₁_det : ∀ r ∈ Set.Icc tStart (tG S tY),
          y₁ r = odeTraj tStart x₀ (detTracedFeedback G tY A_YR A_G y₁) r := fun r hr ↦ by
        rw [hy₁sol r hr]
        exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦ by
          rw [detTracedFeedback_def, ite_eq_left (hs.2.trans_le hr.2)]) r ⟨hr.1, le_rfl⟩
      have hy₂_det : ∀ r ∈ Set.Icc (tG S tY) tEnd,
          y₂ r = odeTraj (tG S tY) (y₁ (tG S tY)) (detTracedFeedback G tY A_YR A_G y₂) r :=
        fun r hr ↦ by
          rw [hy₂sol r hr]
          exact odeTraj_congr_Ico (b := r) (x := y₁ (tG S tY)) (fun s hs ↦ by
            rw [detTracedFeedback_def, ite_eq_right (not_lt.mpr hs.1)]) r ⟨hr.1, le_rfl⟩
      have hsp := splice_closedLoop_solution hst_lt.le htg_lt.le (detTracedFeedback G tY A_YR A_G)
        (fun y hy ↦ detTracedFeedback_admissible G tY hYR hG hy)
        (fun z₁ z₂ s hz ↦ by simp only [detTracedFeedback_def, hz])
        hy₁c hy₂c hy₁0 hy₂0 hy₁_det hy₂_det
      let yDet : ℝ → StateVec := fun r ↦ if r ≤ tG S tY then y₁ r else y₂ r
      change Continuous yDet ∧ yDet tStart = x₀ ∧
        ∀ r ∈ Set.Icc tStart tEnd,
          yDet r = odeTraj tStart x₀ (detTracedFeedback G tY A_YR A_G yDet) r at hsp
      refine ⟨yDet, hsp.1, hsp.2.1, hsp.2.2, fun z hzc hz0 hzsol r hr ↦ ?_⟩
      have heq₁ : Set.EqOn yDet z (Set.Icc tStart (tG S tY)) :=
        uniq_yr tStart (tG S tY) tStart hst_lt.le le_rfl le_rfl yDet z
          (hsp.1.continuousOn.mono (Set.Icc_subset_Icc_right htg_lt.le))
          (hzc.mono (Set.Icc_subset_Icc_right htg_lt.le))
          (fun q hq ↦ by rw [hsp.2.1]; exact hsp.2.2 q ⟨hq.1, hq.2.trans htg_lt.le⟩)
          (fun q hq ↦ by rw [hz0]; exact hzsol q ⟨hq.1, hq.2.trans htg_lt.le⟩)
          (hsp.2.1.trans hz0.symm)
      rcases le_total r (tG S tY) with hr1 | hr2
      · exact heq₁ ⟨hr.1, hr1⟩
      · exact uniq_g (tG S tY) tEnd tStart htg_lt.le hst_lt.le le_rfl yDet z
          hsp.1.continuousOn hzc
          (fun q hq ↦ by rw [hsp.2.1]; exact hsp.2.2 q hq)
          (fun q hq ↦ by rw [hz0]; exact hzsol q hq)
          (heq₁ ⟨hst_lt.le, le_rfl⟩) ⟨hr2, hr.2⟩

private lemma uncertain_green_prefix {S : TrafficSignal} (G : SLGrid S) {n : ℕ} [NeZero n]
    (t₀ : ℝ) {T : Fin n → ℝ} (ht₀ : ∀ i, t₀ < T i) (hT : StrictMono T)
    {A_I : Fin n → ℕ → ℕ → ℕ → ℝ} {A_YR : ℕ → ℕ → ℕ → ℝ} {A_G : ℕ → ℕ → ℝ}
    (hI : ∀ m, ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_I m i j k ∈ controlSet S)
    (hYR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_YR i j k ∈ controlSet S)
    (hG : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A_G i j ∈ controlSet S)
    (ω : Fin n) (x₀ : StateVec) (tCap : ℝ) (htCap : t₀ ≤ tCap) :
    ∀ (m : ℕ) (hm : m ≤ ω.val),
      let im : Fin n := ⟨m, hm.trans_lt ω.isLt⟩
      let b : ℝ := min (T im) tCap
      (∃ y : ℝ → StateVec, Continuous y ∧ y t₀ = x₀ ∧
        ∀ r ∈ Set.Icc t₀ b,
          y r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y) r) ∧
      (∀ y₁ y₂ : ℝ → StateVec, ContinuousOn y₁ (Set.Icc t₀ b) →
        ContinuousOn y₂ (Set.Icc t₀ b) → y₁ t₀ = x₀ → y₂ t₀ = x₀ →
        (∀ r ∈ Set.Icc t₀ b,
          y₁ r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₁) r) →
        (∀ r ∈ Set.Icc t₀ b,
          y₂ r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₂) r) →
        Set.EqOn y₁ y₂ (Set.Icc t₀ b)) := by
  intro m; induction m with
  | zero =>
    intro hm im b
    have him0 : im = 0 := Fin.ext rfl
    have hps : phaseStart t₀ T im = t₀ := him0 ▸ phaseStart_zero t₀ T
    have ht_le : t₀ ≤ b := le_min (ht₀ im).le htCap
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hyc, hy0, hysol⟩ := closedLoop_piece_exists ht_le x₀
        (fun t x ↦ gridTrilinearInterp G (phaseStart t₀ T im) (A_I im) x t)
        (fun x ↦ (continuous_gridTrilinearInterp_time G _ (A_I im) x).continuousOn)
        (fun t _ ↦ lip_gridTrilinearInterp_control G _ (hI im) t)
        (fun t _ x ↦ gridTrilinearInterp_mem_controlSet G _ (hI im) x t)
      refine ⟨y, hyc, hy0, fun r hr ↦ ?_⟩
      rw [hysol r hr]
      exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦ by
        have hs_Ti : s < T im := (hs.2.trans_le hr.2).trans_le (min_le_left _ _)
        rw [uncertainTracedFeedback_eq_green G t₀ hT A_I A_YR A_G
          (Fin.le_def.mpr hm) y ⟨hps.symm ▸ hs.1, hs_Ti⟩]) r ⟨hr.1, le_rfl⟩
    · intro y₁ y₂ hy₁c hy₂c hy₁0 hy₂0 hy₁sol hy₂sol
      let y₁' := fun r ↦ y₁ (Set.projIcc t₀ b ht_le r).1
      let y₂' := fun r ↦ y₂ (Set.projIcc t₀ b ht_le r).1
      obtain ⟨hm₁, hc₁⟩ := uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω
        (hy₁c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun r ↦ (Set.projIcc t₀ b ht_le r).2)
      obtain ⟨hm₂, hc₂⟩ := uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω
        (hy₂c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun r ↦ (Set.projIcc t₀ b ht_le r).2)
      exact closedLoop_piece_unique ht_le le_rfl
        (fun t x ↦ gridTrilinearInterp G (phaseStart t₀ T im) (A_I im) x t)
        (fun x ↦ (continuous_gridTrilinearInterp_time G _ (A_I im) x).continuousOn)
        (fun t _ ↦ lip_gridTrilinearInterp_control G _ (hI im) t) hm₁ hc₁ hm₂ hc₂
        (fun s hs ↦ by
          have hs_Ti : s < T im := hs.2.trans_le (min_le_left _ _)
          change uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₁' s = _
          rw [uncertainTracedFeedback_eq_green G t₀ hT A_I A_YR A_G
            (Fin.le_def.mpr hm) y₁' ⟨hps.symm ▸ hs.1, hs_Ti⟩]
          exact congrArg (fun x ↦ gridTrilinearInterp G (phaseStart t₀ T im) (A_I im) x s)
            (congrArg y₁ (congrArg Subtype.val (Set.projIcc_of_mem ht_le ⟨hs.1, hs.2.le⟩))))
        (fun s hs ↦ by
          have hs_Ti : s < T im := hs.2.trans_le (min_le_left _ _)
          change uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₂' s = _
          rw [uncertainTracedFeedback_eq_green G t₀ hT A_I A_YR A_G
            (Fin.le_def.mpr hm) y₂' ⟨hps.symm ▸ hs.1, hs_Ti⟩]
          exact congrArg (fun x ↦ gridTrilinearInterp G (phaseStart t₀ T im) (A_I im) x s)
            (congrArg y₂ (congrArg Subtype.val (Set.projIcc_of_mem ht_le ⟨hs.1, hs.2.le⟩))))
        (fun r hr ↦ by
          rw [hy₁0, hy₁sol r hr]
          exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦
            uncertainTracedFeedback_nonanticipative G t₀ hT A_I A_YR A_G
              (Fin.le_def.mpr hm) (Fin.le_def.mpr hm)
              ((hs.2.trans_le hr.2).trans_le (min_le_left _ _))
              (congrArg y₁ (congrArg Subtype.val
                (Set.projIcc_of_mem ht_le ⟨hs.1, hs.2.le.trans hr.2⟩))).symm)
            r ⟨hr.1, le_rfl⟩)
        (fun r hr ↦ by
          rw [hy₂0, hy₂sol r hr]
          exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦
            uncertainTracedFeedback_nonanticipative G t₀ hT A_I A_YR A_G
              (Fin.le_def.mpr hm) (Fin.le_def.mpr hm)
              ((hs.2.trans_le hr.2).trans_le (min_le_left _ _))
              (congrArg y₂ (congrArg Subtype.val
                (Set.projIcc_of_mem ht_le ⟨hs.1, hs.2.le.trans hr.2⟩))).symm)
            r ⟨hr.1, le_rfl⟩)
        hy₁c hy₂c (hy₁0.trans hy₂0.symm)
  | succ k ih =>
    intro hkm im1 b1
    let ik : Fin n := ⟨k, (Nat.le_of_succ_le hkm).trans_lt ω.isLt⟩
    have hps : phaseStart t₀ T im1 = T ik := phaseStart_succ t₀ T (Nat.lt_of_le_of_lt hkm ω.isLt)
    have h0k : t₀ ≤ T ik := (ht₀ ik).le
    have hkk1 : T ik ≤ T im1 := (hT (Fin.lt_def.mpr (by dsimp [ik, im1]; omega))).le
    obtain ⟨h_ex_k, huniq_k⟩ := ih (Nat.le_of_succ_le hkm)
    by_cases hcap : tCap ≤ T ik
    · have hb_eq1 : min (T ik) tCap = tCap := min_eq_right hcap
      have hb_eq2 : b1 = tCap := min_eq_right (hcap.trans hkk1)
      rw [hb_eq1] at h_ex_k huniq_k
      rw [hb_eq2]
      exact ⟨h_ex_k, huniq_k⟩
    · have hcap_gt : T ik < tCap := lt_of_not_ge hcap
      have hb_eq1 : min (T ik) tCap = T ik := min_eq_left hcap_gt.le
      have hkk1_b : T ik ≤ b1 := le_min hkk1 hcap_gt.le
      rw [hb_eq1] at h_ex_k huniq_k
      obtain ⟨y₁, hy₁c, hy₁0, hy₁sol⟩ := h_ex_k
      refine ⟨?_, ?_⟩
      · obtain ⟨y₂, hy₂c, hy₂0, hy₂sol⟩ := closedLoop_piece_exists hkk1_b (y₁ (T ik))
          (fun t x ↦ gridTrilinearInterp G (phaseStart t₀ T im1) (A_I im1) x t)
          (fun x ↦ (continuous_gridTrilinearInterp_time G _ (A_I im1) x).continuousOn)
          (fun t _ ↦ lip_gridTrilinearInterp_control G _ (hI im1) t)
          (fun t _ x ↦ gridTrilinearInterp_mem_controlSet G _ (hI im1) x t)
        have hy₂_unc : ∀ r ∈ Set.Icc (T ik) b1,
            y₂ r = odeTraj (T ik) (y₁ (T ik))
              (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₂) r := fun r hr ↦ by
          rw [hy₂sol r hr]
          exact odeTraj_congr_Ico (b := r) (x := y₁ (T ik)) (fun s hs ↦ by
            have hs_Ti : s < T im1 := (hs.2.trans_le hr.2).trans_le (min_le_left _ _)
            rw [uncertainTracedFeedback_eq_green G t₀ hT A_I A_YR A_G
              (Fin.le_def.mpr hkm) y₂ ⟨hps.symm ▸ hs.1, hs_Ti⟩]) r ⟨hr.1, le_rfl⟩
        have hsp := splice_closedLoop_solution h0k hkk1_b
          (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω)
          (fun y hy ↦ uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω hy)
          (fun z₁ z₂ s hz ↦ by
            rw [uncertainTracedFeedback_def, uncertainTracedFeedback_def,
              detTracedFeedback_def, detTracedFeedback_def, hz])
          hy₁c hy₂c hy₁0 hy₂0 hy₁sol hy₂_unc
        exact ⟨_, hsp.1, hsp.2.1, hsp.2.2⟩
      · intro y₁ y₂ hy₁c hy₂c hy₁0 hy₂0 hy₁sol hy₂sol r hr
        have heq_k : Set.EqOn y₁ y₂ (Set.Icc t₀ (T ik)) :=
          huniq_k y₁ y₂ (hy₁c.mono (Set.Icc_subset_Icc_right hkk1_b))
            (hy₂c.mono (Set.Icc_subset_Icc_right hkk1_b)) hy₁0 hy₂0
            (fun q hq ↦ hy₁sol q ⟨hq.1, hq.2.trans hkk1_b⟩)
            (fun q hq ↦ hy₂sol q ⟨hq.1, hq.2.trans hkk1_b⟩)
        rcases le_total r (T ik) with hle | hge
        · exact heq_k ⟨hr.1, hle⟩
        · let y₁' := fun s ↦ y₁ (Set.projIcc t₀ b1 (h0k.trans hkk1_b) s).1
          let y₂' := fun s ↦ y₂ (Set.projIcc t₀ b1 (h0k.trans hkk1_b) s).1
          obtain ⟨hm₁, hc₁⟩ := uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω
            (hy₁c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
              fun s ↦ (Set.projIcc t₀ b1 (h0k.trans hkk1_b) s).2)
          obtain ⟨hm₂, hc₂⟩ := uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω
            (hy₂c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
              fun s ↦ (Set.projIcc t₀ b1 (h0k.trans hkk1_b) s).2)
          exact closedLoop_piece_unique hkk1_b h0k
            (fun t x ↦ gridTrilinearInterp G (phaseStart t₀ T im1) (A_I im1) x t)
            (fun x ↦ (continuous_gridTrilinearInterp_time G _ (A_I im1) x).continuousOn)
            (fun t _ ↦ lip_gridTrilinearInterp_control G _ (hI im1) t) hm₁ hc₁ hm₂ hc₂
            (fun s hs ↦ by
              have hs_Ti : s < T im1 := hs.2.trans_le (min_le_left _ _)
              change uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₁' s = _
              rw [uncertainTracedFeedback_eq_green G t₀ hT A_I A_YR A_G
                (Fin.le_def.mpr hkm) y₁' ⟨hps.symm ▸ hs.1, hs_Ti⟩]
              exact congrArg (fun x ↦ gridTrilinearInterp G (phaseStart t₀ T im1) (A_I im1) x s)
                (congrArg y₁ (congrArg Subtype.val
                  (Set.projIcc_of_mem (h0k.trans hkk1_b) ⟨h0k.trans hs.1, hs.2.le⟩))))
            (fun s hs ↦ by
              have hs_Ti : s < T im1 := hs.2.trans_le (min_le_left _ _)
              change uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₂' s = _
              rw [uncertainTracedFeedback_eq_green G t₀ hT A_I A_YR A_G
                (Fin.le_def.mpr hkm) y₂' ⟨hps.symm ▸ hs.1, hs_Ti⟩]
              exact congrArg (fun x ↦ gridTrilinearInterp G (phaseStart t₀ T im1) (A_I im1) x s)
                (congrArg y₂ (congrArg Subtype.val
                  (Set.projIcc_of_mem (h0k.trans hkk1_b) ⟨h0k.trans hs.1, hs.2.le⟩))))
            (fun q hq ↦ by
              rw [hy₁0, hy₁sol q ⟨h0k.trans hq.1, hq.2⟩]
              exact odeTraj_congr_Ico (b := q) (x := x₀) (fun s hs ↦ by
                have hs_mem : s ∈ Set.Icc t₀ b1 := ⟨hs.1, hs.2.le.trans hq.2⟩
                have heq_s : y₁ s = y₁' s := congrArg y₁ (congrArg Subtype.val
                  (Set.projIcc_of_mem (h0k.trans hkk1_b) hs_mem)).symm
                rw [uncertainTracedFeedback_def, uncertainTracedFeedback_def,
                  detTracedFeedback_def, detTracedFeedback_def, heq_s]; rfl) q
                ⟨h0k.trans hq.1, le_rfl⟩)
            (fun q hq ↦ by
              rw [hy₂0, hy₂sol q ⟨h0k.trans hq.1, hq.2⟩]
              exact odeTraj_congr_Ico (b := q) (x := x₀) (fun s hs ↦ by
                have hs_mem : s ∈ Set.Icc t₀ b1 := ⟨hs.1, hs.2.le.trans hq.2⟩
                have heq_s : y₂ s = y₂' s := congrArg y₂ (congrArg Subtype.val
                  (Set.projIcc_of_mem (h0k.trans hkk1_b) hs_mem)).symm
                rw [uncertainTracedFeedback_def, uncertainTracedFeedback_def,
                  detTracedFeedback_def, detTracedFeedback_def, heq_s]; rfl) q
                ⟨h0k.trans hq.1, le_rfl⟩)
            (hy₁c.mono (Set.Icc_subset_Icc_left h0k)) (hy₂c.mono (Set.Icc_subset_Icc_left h0k))
            (heq_k ⟨h0k, le_rfl⟩) ⟨hge, hr.2⟩

/-- **Uncertain Closed-Loop Trajectory-Tracing Existence & Uniqueness (`numerics.tex:141–145`)**:
for any $n$-outcome strictly increasing switching schedule `T`, initial time `t₀ < T i`, realized
outcome `ω : Fin n`, horizon `tEnd ≥ t₀`, and admissible Stage-3 / Stage-2 / Stage-1 grid controls
`A_I, A_YR, A_G`, there exists a continuous closed-loop trajectory `y` satisfying
`y r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y) r` on `[t₀, tEnd]`,
unique among all continuous-on-`[t₀, tEnd]` solutions. -/
theorem existsUnique_uncertainTracedTrajectory {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    [NeZero n] (t₀ : ℝ) {T : Fin n → ℝ} (ht₀ : ∀ i, t₀ < T i) (hT : StrictMono T)
    {A_I : Fin n → ℕ → ℕ → ℕ → ℝ} {A_YR : ℕ → ℕ → ℕ → ℝ} {A_G : ℕ → ℕ → ℝ}
    (hI : ∀ m, ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_I m i j k ∈ controlSet S)
    (hYR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_YR i j k ∈ controlSet S)
    (hG : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A_G i j ∈ controlSet S)
    (ω : Fin n) {tEnd : ℝ} (ht : t₀ ≤ tEnd) (x₀ : StateVec) :
    ∃ y : ℝ → StateVec, Continuous y ∧ y t₀ = x₀ ∧
      (∀ r ∈ Set.Icc t₀ tEnd,
        y r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y) r) ∧
      ∀ y₂ : ℝ → StateVec, ContinuousOn y₂ (Set.Icc t₀ tEnd) → y₂ t₀ = x₀ →
        (∀ r ∈ Set.Icc t₀ tEnd,
          y₂ r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₂) r) →
        Set.EqOn y y₂ (Set.Icc t₀ tEnd) := by
  obtain ⟨⟨y₁, hy₁c, hy₁0, hy₁sol⟩, huniq_g⟩ :=
    uncertain_green_prefix G t₀ ht₀ hT hI hYR hG ω x₀ tEnd ht ω.val le_rfl
  have hω_eq : (⟨ω.val, ω.isLt⟩ : Fin n) = ω := Fin.ext rfl
  rw [hω_eq] at hy₁sol huniq_g
  by_cases h1 : tEnd ≤ T ω
  · have hmin : min (T ω) tEnd = tEnd := min_eq_right h1
    rw [hmin] at hy₁sol huniq_g
    exact ⟨y₁, hy₁c, hy₁0, hy₁sol, fun y₂ hy₂c hy₂0 hy₂sol ↦
      huniq_g y₁ y₂ hy₁c.continuousOn hy₂c hy₁0 hy₂0 hy₁sol hy₂sol⟩
  · have hT_lt : T ω < tEnd := lt_of_not_ge h1
    have hmin : min (T ω) tEnd = T ω := min_eq_left hT_lt.le
    rw [hmin] at hy₁sol huniq_g
    have h0ω : t₀ ≤ T ω := (ht₀ ω).le
    obtain ⟨y₂, hy₂c, hy₂0, hy₂sol, hy₂uniq⟩ :=
      existsUnique_detTracedTrajectory G (T ω) hYR hG hT_lt.le (y₁ (T ω))
    have hy₂_unc : ∀ r ∈ Set.Icc (T ω) tEnd,
        y₂ r = odeTraj (T ω) (y₁ (T ω)) (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω y₂) r :=
      fun r hr ↦ by
        rw [hy₂sol r hr]
        exact odeTraj_congr_Ico (b := r) (x := y₁ (T ω)) (fun s hs ↦ by
          rw [uncertainTracedFeedback_def, ite_eq_right (not_lt.mpr hs.1)]) r ⟨hr.1, le_rfl⟩
    have hsp := splice_closedLoop_solution h0ω hT_lt.le
      (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω)
      (fun y hy ↦ uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω hy)
      (fun z₁ z₂ s hz ↦ by
        rw [uncertainTracedFeedback_def, uncertainTracedFeedback_def,
          detTracedFeedback_def, detTracedFeedback_def, hz])
      hy₁c hy₂c hy₁0 hy₂0 hy₁sol hy₂_unc
    let yUnc : ℝ → StateVec := fun r ↦ if r ≤ T ω then y₁ r else y₂ r
    change Continuous yUnc ∧ yUnc t₀ = x₀ ∧
      ∀ r ∈ Set.Icc t₀ tEnd,
        yUnc r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω yUnc) r at hsp
    refine ⟨yUnc, hsp.1, hsp.2.1, hsp.2.2, fun z hzc hz0 hzsol r hr ↦ ?_⟩
    have heq₁ : Set.EqOn yUnc z (Set.Icc t₀ (T ω)) :=
      huniq_g yUnc z (hsp.1.continuousOn.mono (Set.Icc_subset_Icc_right hT_lt.le))
        (hzc.mono (Set.Icc_subset_Icc_right hT_lt.le)) hsp.2.1 hz0
        (fun q hq ↦ hsp.2.2 q ⟨hq.1, hq.2.trans hT_lt.le⟩)
        (fun q hq ↦ hzsol q ⟨hq.1, hq.2.trans hT_lt.le⟩)
    rcases le_total r (T ω) with hr1 | hr2
    · exact heq₁ ⟨hr.1, hr1⟩
    · rcases eq_or_lt_of_le hr2 with rfl | hT_r
      · exact heq₁ ⟨h0ω, le_rfl⟩
      · have hcond : yUnc r = y₂ r := by dsimp [yUnc]; exact ite_eq_right (not_le.mpr hT_r)
        rw [hcond]
        let z' : ℝ → StateVec := fun s ↦ z (Set.projIcc t₀ tEnd (h0ω.trans hT_lt.le) s).1
        have hz'_cont : Continuous z' :=
          hzc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
            fun s ↦ (Set.projIcc t₀ tEnd (h0ω.trans hT_lt.le) s).2
        obtain ⟨hm_unc, hc_unc⟩ := uncertainTracedFeedback_admissible G t₀ T hI hYR hG ω hz'_cont
        have hz_eq_z' : ∀ s ∈ Set.Icc t₀ tEnd, z s = z' s := fun s hs ↦
          congrArg z (congrArg Subtype.val (Set.projIcc_of_mem (h0ω.trans hT_lt.le) hs)).symm
        have heq_Tω : z (T ω) = y₁ (T ω) := by
          have := (heq₁ ⟨h0ω, le_rfl⟩).symm
          simpa only [yUnc, le_refl, ↓reduceIte] using this
        refine hy₂uniq z (hzc.mono (Set.Icc_subset_Icc_left h0ω)) heq_Tω (fun q hq ↦ ?_)
          ⟨hr2, hr.2⟩
        have hq0 : odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω z) q =
            odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω z') q :=
          odeTraj_congr_Ico (b := q) (x := x₀) (fun s hs ↦ by
            have hz_s := hz_eq_z' s ⟨hs.1, hs.2.le.trans hq.2⟩
            rw [uncertainTracedFeedback_def, uncertainTracedFeedback_def,
              detTracedFeedback_def, detTracedFeedback_def, hz_s])
            q ⟨h0ω.trans hq.1, le_rfl⟩
        have hT0 : odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω z) (T ω) =
            odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω z') (T ω) :=
          odeTraj_congr_Ico (b := T ω) (x := x₀) (fun s hs ↦ by
            have hz_s := hz_eq_z' s ⟨hs.1, hs.2.le.trans hT_lt.le⟩
            rw [uncertainTracedFeedback_def, uncertainTracedFeedback_def,
              detTracedFeedback_def, detTracedFeedback_def, hz_s])
            (T ω) ⟨h0ω, le_rfl⟩
        rw [hzsol q ⟨h0ω.trans hq.1, hq.2⟩, hq0, ← odeTraj_concat hm_unc hc_unc (t₁ := T ω),
          ← hT0, ← hzsol (T ω) ⟨h0ω, hT_lt.le⟩, heq_Tω]
        exact odeTraj_congr_Ico (b := q) (x := y₁ (T ω)) (fun s hs ↦ by
          rw [uncertainTracedFeedback_def, ite_eq_right (not_lt.mpr hs.1),
            detTracedFeedback_def, detTracedFeedback_def,
            hz_eq_z' s ⟨h0ω.trans hs.1, hs.2.le.trans hq.2⟩]) q ⟨hq.1, le_rfl⟩

/-- **Closed-Loop Non-Anticipativity of Uncertain Traced Trajectories (`numerics.tex:141–145`)**:
for any two closed-loop trajectories `y₁` (realizing scenario `ω₁`) and `y₂` (realizing scenario
`ω₂`) starting at `x₀` at `t₀`, if `k ≤ ω₁` and `k ≤ ω₂`, then `y₁` and `y₂` agree identically on
the entire pre-branching interval `[t₀, T k]`. -/
theorem uncertainTracedTrajectory_nonanticipative {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    [NeZero n] (t₀ : ℝ) {T : Fin n → ℝ} (ht₀ : ∀ i, t₀ < T i) (hT : StrictMono T)
    {A_I : Fin n → ℕ → ℕ → ℕ → ℝ} {A_YR : ℕ → ℕ → ℕ → ℝ} {A_G : ℕ → ℕ → ℝ}
    (hI : ∀ m, ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_I m i j k ∈ controlSet S)
    (hYR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_YR i j k ∈ controlSet S)
    (hG : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A_G i j ∈ controlSet S)
    {k ω₁ ω₂ : Fin n} (hk₁ : k ≤ ω₁) (hk₂ : k ≤ ω₂) (x₀ : StateVec)
    {y₁ y₂ : ℝ → StateVec} (hy₁c : ContinuousOn y₁ (Set.Icc t₀ (T k)))
    (hy₂c : ContinuousOn y₂ (Set.Icc t₀ (T k))) (hy₁0 : y₁ t₀ = x₀) (hy₂0 : y₂ t₀ = x₀)
    (hy₁sol : ∀ r ∈ Set.Icc t₀ (T k),
      y₁ r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω₁ y₁) r)
    (hy₂sol : ∀ r ∈ Set.Icc t₀ (T k),
      y₂ r = odeTraj t₀ x₀ (uncertainTracedFeedback G t₀ T A_I A_YR A_G ω₂ y₂) r) :
    Set.EqOn y₁ y₂ (Set.Icc t₀ (T k)) := by
  obtain ⟨_, huniq_k⟩ :=
    uncertain_green_prefix G t₀ ht₀ hT hI hYR hG ω₁ x₀ (T k) (ht₀ k).le k.val hk₁
  have hk_eq : (⟨k.val, Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hk₁) ω₁.isLt⟩ : Fin n) =
      k := Fin.ext rfl
  rw [hk_eq, min_self] at huniq_k
  refine huniq_k y₁ y₂ hy₁c hy₂c hy₁0 hy₂0 hy₁sol fun r hr ↦ ?_
  rw [hy₂sol r hr]
  exact odeTraj_congr_Ico (b := r) (x := x₀) (fun s hs ↦
    uncertainTracedFeedback_nonanticipative G t₀ hT A_I A_YR A_G hk₂ hk₁ (hs.2.trans_le hr.2) rfl)
    r ⟨hr.1, le_rfl⟩

end ClosedLoopODE

end Papers.arxiv_2201_04521
