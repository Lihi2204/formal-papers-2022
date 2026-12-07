module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2210_01294.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal and Practical Control Parameterizations

Formalizes the standard probability simplex `Simplex M`, the optimal bang-tracking control
parameterization `OptimalParam`, admissibility and exact representation of three-phase
bang-track-bang intervals, and the practical saturated PI tracking parameterization
`PracticalParam` with continuity and closed-loop trajectory existence and uniqueness on compact
intervals for `arXiv:2210.01294v1`.

## Main declarations
- `Papers.arxiv_2210_01294.Simplex`: standard `(M - 1)`-simplex in `Fin M → ℝ`.
- `Papers.arxiv_2210_01294.simplex_convex`, `Papers.arxiv_2210_01294.simplex_isCompact`:
  convexity and compactness of `Simplex M`.
- `Papers.arxiv_2210_01294.OptimalParam`, `Papers.arxiv_2210_01294.optimalParamControl`:
  switching-point, convex-combination, and tracking-duration parameterization (Eq. (11)).
- `Papers.arxiv_2210_01294.optimalParamControl_mem_admissibleControl`: admissibility of the
  optimal parameterized control in `AdmissibleControl T`.
- `Papers.arxiv_2210_01294.optimalParam_represents_three_phase_block`: exact representation of a
  three-phase bang-track-bang interval by two stages of `OptimalParam`.
- `Papers.arxiv_2210_01294.PracticalParam`, `Papers.arxiv_2210_01294.practicalPIControl`:
  saturated PI controller with anti-windup integrator activation (Eqs. (12)–(14)).
- `Papers.arxiv_2210_01294.practicalPIControl_continuousOn`: continuity of the practical
  controller on `[t_start, t_end]`.
- `Papers.arxiv_2210_01294.existsUnique_practical_closedLoop`: existence and uniqueness of the
  closed-loop trajectory under `practicalPIControl` via Banach contraction in a Bielecki norm.

## Source correspondence
- Section IV, Eqs. (11)–(14) (`sections/parametrization.tex:10-40`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set Filter
open scoped Topology NNReal

private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    (f : ι → X → ℝ) {s : Set X} (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    have hadd : ContinuousOn (fun x ↦ f a x + ∑ i ∈ S, f i x) s :=
      (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine hadd.congr fun x _ ↦ ?_
    rw [Finset.sum_insert ha]

/-! ### Standard Simplex -/

/-- Standard `(M - 1)`-simplex `C = { α ∈ [0, 1]^M | ∑_{i=1}^M α_i = 1 }`, realized as the
weight image of Mathlib's canonical `Convexity.StdSimplex ℝ (Fin M)`. -/
abbrev Simplex (M : ℕ) : Set (Fin M → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin M) ↦ (t.weights : Fin M → ℝ))

lemma mem_simplex_iff {M : ℕ} {α : Fin M → ℝ} :
    α ∈ Simplex M ↔ (∀ i, 0 ≤ α i) ∧ ∑ i : Fin M, α i = 1 := by
  rw [Simplex, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

lemma simplex_le_one {M : ℕ} {α : Fin M → ℝ} (hα : α ∈ Simplex M) (i : Fin M) : α i ≤ 1 := by
  rcases hα with ⟨t, rfl⟩
  exact t.weights_apply_le_one i

lemma piSingle_mem_simplex {M : ℕ} (i : Fin M) : (Pi.single i (1 : ℝ)) ∈ Simplex M := by
  refine ⟨Convexity.StdSimplex.single i, ?_⟩
  ext j
  simp [Convexity.StdSimplex.single, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The standard simplex `Simplex M` is convex over `ℝ`. -/
theorem simplex_convex (M : ℕ) : Convex ℝ (Simplex M) := by
  intro x hx y hy a b ha hb hab
  rw [mem_simplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx.2, hy.2]
  linarith

/-- The standard simplex `Simplex M` is compact in `Fin M → ℝ`. -/
theorem simplex_isCompact (M : ℕ) : IsCompact (Simplex M) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin M)).continuous

/-- Convex combinations in `Simplex M` preserve the `ℓ^∞` unit ball bound. -/
theorem simplex_weighted_abs_le {M : ℕ} {α v : Fin M → ℝ}
    (hα : α ∈ Simplex M) (hv : ∀ i, |v i| ≤ 1) :
    |∑ i : Fin M, α i * v i| ≤ 1 := by
  rcases hα with ⟨t, rfl⟩
  calc |∑ i : Fin M, t.weights i * v i|
      ≤ ∑ i : Fin M, |t.weights i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin M, t.weights i * |v i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (t.weights_nonneg i)]
    _ ≤ ∑ i : Fin M, t.weights i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (t.weights_nonneg i)
    _ = 1 := by simp [t.total_of_fintype]

/-! ### Optimal Parameterization -/

/-- Optimal control parameterization with `L` stages and `M` targets (`Section IV`):
switching positions `ψ_ℓ ∈ ℝ`, convex tracking weights `α_ℓ ∈ Simplex M`, and tracking
durations `φ_ℓ ≥ 0`. -/
structure OptimalParam (L M : ℕ) where
  /-- Switching positions `ψ_ℓ ∈ ℝ` at which the agent transitions to velocity tracking. -/
  ψ : Fin L → ℝ
  /-- Convex combination weights `α_ℓ ∈ Simplex M` over target velocities. -/
  α : Fin L → (Fin M → ℝ)
  /-- Tracking durations `φ_ℓ ≥ 0` following arrival at `ψ_ℓ`. -/
  φ : Fin L → ℝ
  alpha_mem : ∀ ℓ, α ℓ ∈ Simplex M
  phi_nonneg : ∀ ℓ, 0 ≤ φ ℓ

/-- Recursive `(t̄_k, s(t̄_k))` state along the stages of `OptimalParam`, initialized at
`(0, s₀)`. -/
@[expose] noncomputable def optState {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) : ℕ → ℝ × ℝ
  | 0 => (0, s₀)
  | k + 1 =>
    if hk : k < L then
      let ℓ : Fin L := ⟨k, hk⟩
      let st := optState s₀ dϑ p k
      let t_check := st.1 + |p.ψ ℓ - st.2|
      let t_end := t_check + p.φ ℓ
      (t_end, p.ψ ℓ + ∫ σ in t_check..t_end, ∑ i : Fin M, p.α ℓ i * dϑ i σ)
    else
      optState s₀ dϑ p k

@[simp]
lemma optState_zero {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ) (p : OptimalParam L M) :
    optState s₀ dϑ p 0 = (0, s₀) :=
  rfl

lemma optState_succ {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ) (p : OptimalParam L M) (k : ℕ) :
    optState s₀ dϑ p (k + 1) =
      if hk : k < L then
        let ℓ : Fin L := ⟨k, hk⟩
        let st := optState s₀ dϑ p k
        let t_check := st.1 + |p.ψ ℓ - st.2|
        let t_end := t_check + p.φ ℓ
        (t_end, p.ψ ℓ + ∫ σ in t_check..t_end, ∑ i : Fin M, p.α ℓ i * dϑ i σ)
      else
        optState s₀ dϑ p k :=
  rfl

/-- Stage start time `t̄_k` (`k = 0, ..., L`), with `t̄_0 = 0`. -/
@[expose] noncomputable def optSwitchStart {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (k : ℕ) : ℝ :=
  (optState s₀ dϑ p k).1

lemma optSwitchStart_def {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (k : ℕ) :
    optSwitchStart s₀ dϑ p k = (optState s₀ dϑ p k).1 :=
  rfl

/-- Target-tracking start time `ť_ℓ = t̄_{ℓ-1} + |ψ_ℓ - s(t̄_{ℓ-1})|` within stage `ℓ`. -/
@[expose] noncomputable def optTrackStart {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) : ℝ :=
  optSwitchStart s₀ dϑ p ℓ.val + |p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2|

lemma optTrackStart_def {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) :
    optTrackStart s₀ dϑ p ℓ =
      optSwitchStart s₀ dϑ p ℓ.val + |p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2| :=
  rfl

/-- Stage end time `t̄_ℓ = ť_ℓ + φ_ℓ`. -/
@[expose] noncomputable def optIntervalEnd {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) : ℝ :=
  optTrackStart s₀ dϑ p ℓ + p.φ ℓ

lemma optIntervalEnd_def {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) :
    optIntervalEnd s₀ dϑ p ℓ = optTrackStart s₀ dϑ p ℓ + p.φ ℓ :=
  rfl

@[simp]
lemma optSwitchStart_zero {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ) (p : OptimalParam L M) :
    optSwitchStart s₀ dϑ p 0 = 0 :=
  rfl

lemma optSwitchStart_succ {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) :
    optSwitchStart s₀ dϑ p (ℓ.val + 1) = optIntervalEnd s₀ dϑ p ℓ := by
  rw [optIntervalEnd_def s₀ dϑ p ℓ, optTrackStart_def s₀ dϑ p ℓ]
  simp [optSwitchStart, optState, ℓ.isLt]

lemma optSwitchStart_le_optTrackStart {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) :
    optSwitchStart s₀ dϑ p ℓ.val ≤ optTrackStart s₀ dϑ p ℓ := by
  rw [optTrackStart_def s₀ dϑ p ℓ]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma optTrackStart_le_optIntervalEnd {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (ℓ : Fin L) :
    optTrackStart s₀ dϑ p ℓ ≤ optIntervalEnd s₀ dϑ p ℓ :=
  le_add_of_nonneg_right (p.phi_nonneg ℓ)

lemma optSwitchStart_mono {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ) (p : OptimalParam L M) :
    Monotone (optSwitchStart s₀ dϑ p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < L
  · let ℓ : Fin L := ⟨k, hk⟩
    have heq : optSwitchStart s₀ dϑ p (k + 1) = optIntervalEnd s₀ dϑ p ℓ :=
      optSwitchStart_succ s₀ dϑ p ℓ
    rw [heq]
    exact le_trans (optSwitchStart_le_optTrackStart s₀ dϑ p ℓ)
      (optTrackStart_le_optIntervalEnd s₀ dϑ p ℓ)
  · simp [optSwitchStart, optState, hk]

/-- Piecewise control `u(t)` induced by `OptimalParam` (Eq. (11)): bang control
`Real.sign (ψ_ℓ - s(t̄_{ℓ-1}))` on `[t̄_{ℓ-1}, ť_ℓ)` followed by convex velocity tracking
`∑ i, α_ℓ i * dϑ i t` on `[ť_ℓ, t̄_ℓ)`. -/
noncomputable def optimalParamControl {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) (t : ℝ) : ℝ :=
  ∑ ℓ : Fin L,
    ((Ico (optSwitchStart s₀ dϑ p ℓ.val) (optTrackStart s₀ dϑ p ℓ)).indicator
        (fun _ ↦ Real.sign (p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2)) t +
      (Ico (optTrackStart s₀ dϑ p ℓ) (optIntervalEnd s₀ dϑ p ℓ)).indicator
        (fun τ ↦ ∑ i : Fin M, p.α ℓ i * dϑ i τ) t)

private lemma opt_stage_disjoint {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) {ℓ₁ ℓ₂ : Fin L} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (Ico (optSwitchStart s₀ dϑ p ℓ₁.val) (optIntervalEnd s₀ dϑ p ℓ₁))
      (Ico (optSwitchStart s₀ dϑ p ℓ₂.val) (optIntervalEnd s₀ dϑ p ℓ₂)) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : optIntervalEnd s₀ dϑ p ℓ₁ ≤ optSwitchStart s₀ dϑ p ℓ₂.val := by
      rw [← optSwitchStart_succ]
      exact optSwitchStart_mono s₀ dϑ p (Nat.succ_le_of_lt hlt)
    exact not_lt_of_ge (le_trans hle ht₂.1) ht₁.2
  · have hle : optIntervalEnd s₀ dϑ p ℓ₂ ≤ optSwitchStart s₀ dϑ p ℓ₁.val := by
      rw [← optSwitchStart_succ]
      exact optSwitchStart_mono s₀ dϑ p (Nat.succ_le_of_lt hgt)
    exact not_lt_of_ge (le_trans hle ht₁.1) ht₂.2

lemma optimalParamControl_eq_sign {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) {ℓ : Fin L} {t : ℝ}
    (ht : t ∈ Ico (optSwitchStart s₀ dϑ p ℓ.val) (optTrackStart s₀ dϑ p ℓ)) :
    optimalParamControl s₀ dϑ p t = Real.sign (p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2) := by
  have ht_stage : t ∈ Ico (optSwitchStart s₀ dϑ p ℓ.val) (optIntervalEnd s₀ dϑ p ℓ) :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (optTrackStart_le_optIntervalEnd s₀ dϑ p ℓ)⟩
  rw [optimalParamControl, Finset.sum_eq_single ℓ]
  · have hnot : t ∉ Ico (optTrackStart s₀ dϑ p ℓ) (optIntervalEnd s₀ dϑ p ℓ) :=
      fun h ↦ not_lt_of_ge h.1 ht.2
    simp [indicator_of_mem ht, indicator_of_notMem hnot]
  · intro ℓ' _ hne
    have hnot : t ∉ Ico (optSwitchStart s₀ dϑ p ℓ'.val) (optIntervalEnd s₀ dϑ p ℓ') :=
      Set.disjoint_left.1 (opt_stage_disjoint s₀ dϑ p hne.symm) ht_stage
    have h1 : t ∉ Ico (optSwitchStart s₀ dϑ p ℓ'.val) (optTrackStart s₀ dϑ p ℓ') :=
      fun h ↦ hnot ⟨h.1, lt_of_lt_of_le h.2 (optTrackStart_le_optIntervalEnd s₀ dϑ p ℓ')⟩
    have h2 : t ∉ Ico (optTrackStart s₀ dϑ p ℓ') (optIntervalEnd s₀ dϑ p ℓ') :=
      fun h ↦ hnot ⟨le_trans (optSwitchStart_le_optTrackStart s₀ dϑ p ℓ') h.1, h.2⟩
    simp [indicator_of_notMem h1, indicator_of_notMem h2]
  · intro habs
    exact absurd (Finset.mem_univ ℓ) habs

lemma optimalParamControl_eq_track {L M : ℕ} (s₀ : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : OptimalParam L M) {ℓ : Fin L} {t : ℝ}
    (ht : t ∈ Ico (optTrackStart s₀ dϑ p ℓ) (optIntervalEnd s₀ dϑ p ℓ)) :
    optimalParamControl s₀ dϑ p t = ∑ i : Fin M, p.α ℓ i * dϑ i t := by
  have ht_stage : t ∈ Ico (optSwitchStart s₀ dϑ p ℓ.val) (optIntervalEnd s₀ dϑ p ℓ) :=
    ⟨le_trans (optSwitchStart_le_optTrackStart s₀ dϑ p ℓ) ht.1, ht.2⟩
  rw [optimalParamControl, Finset.sum_eq_single ℓ]
  · have hnot : t ∉ Ico (optSwitchStart s₀ dϑ p ℓ.val) (optTrackStart s₀ dϑ p ℓ) :=
      fun h ↦ not_lt_of_ge ht.1 h.2
    simp [indicator_of_mem ht, indicator_of_notMem hnot]
  · intro ℓ' _ hne
    have hnot : t ∉ Ico (optSwitchStart s₀ dϑ p ℓ'.val) (optIntervalEnd s₀ dϑ p ℓ') :=
      Set.disjoint_left.1 (opt_stage_disjoint s₀ dϑ p hne.symm) ht_stage
    have h1 : t ∉ Ico (optSwitchStart s₀ dϑ p ℓ'.val) (optTrackStart s₀ dϑ p ℓ') :=
      fun h ↦ hnot ⟨h.1, lt_of_lt_of_le h.2 (optTrackStart_le_optIntervalEnd s₀ dϑ p ℓ')⟩
    have h2 : t ∉ Ico (optTrackStart s₀ dϑ p ℓ') (optIntervalEnd s₀ dϑ p ℓ') :=
      fun h ↦ hnot ⟨le_trans (optSwitchStart_le_optTrackStart s₀ dϑ p ℓ') h.1, h.2⟩
    simp [indicator_of_notMem h1, indicator_of_notMem h2]
  · intro habs
    exact absurd (Finset.mem_univ ℓ) habs

/-- Measurability of `optimalParamControl` whenever target velocities `dϑ i` are measurable. -/
theorem optimalParamControl_measurable {L M : ℕ} (s₀ : ℝ) {dϑ : Fin M → ℝ → ℝ}
    (hdϑ : ∀ i, Measurable (dϑ i)) (p : OptimalParam L M) :
    Measurable (optimalParamControl s₀ dϑ p) := by
  refine Finset.measurable_sum Finset.univ fun ℓ _ ↦ Measurable.add ?_ ?_
  · exact measurable_const.indicator measurableSet_Ico
  · refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).indicator measurableSet_Ico
    exact (hdϑ i).const_mul (p.α ℓ i)

/-- Every optimal parameterized control belongs to `AdmissibleControl T` when target speeds are
measurable and bounded by `1` on `[0, T]`. -/
theorem optimalParamControl_mem_admissibleControl {L M : ℕ} {T : ℝ} (s₀ : ℝ)
    {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (p : OptimalParam L M) :
    optimalParamControl s₀ dϑ p ∈ AdmissibleControl T := by
  refine ⟨optimalParamControl_measurable s₀ hdϑ_meas p, fun t ht ↦ ?_⟩
  rw [mem_Icc, ← abs_le]
  by_cases hex : ∃ ℓ : Fin L,
      t ∈ Ico (optSwitchStart s₀ dϑ p ℓ.val) (optIntervalEnd s₀ dϑ p ℓ)
  · rcases hex with ⟨ℓ, hℓ⟩
    rcases lt_or_ge t (optTrackStart s₀ dϑ p ℓ) with hlt | hge
    · rw [optimalParamControl_eq_sign s₀ dϑ p ⟨hℓ.1, hlt⟩]
      rcases Real.sign_apply_eq (p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2) with hs | hs | hs <;>
        simp [hs]
    · rw [optimalParamControl_eq_track s₀ dϑ p ⟨hge, hℓ.2⟩]
      exact simplex_weighted_abs_le (p.alpha_mem ℓ) (hdϑ_bnd t ht)
  · push Not at hex
    have hzero : optimalParamControl s₀ dϑ p t = 0 := by
      rw [optimalParamControl]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have h1 : t ∉ Ico (optSwitchStart s₀ dϑ p ℓ.val) (optTrackStart s₀ dϑ p ℓ) :=
        fun h ↦ hex ℓ ⟨h.1, lt_of_lt_of_le h.2 (optTrackStart_le_optIntervalEnd s₀ dϑ p ℓ)⟩
      have h2 : t ∉ Ico (optTrackStart s₀ dϑ p ℓ) (optIntervalEnd s₀ dϑ p ℓ) :=
        fun h ↦ hex ℓ ⟨le_trans (optSwitchStart_le_optTrackStart s₀ dϑ p ℓ) h.1, h.2⟩
      simp [indicator_of_notMem h1, indicator_of_notMem h2]
    simp [hzero]

/-- Two-stage optimal parameterization encoding a three-phase bang-track-bang interval
`[a, b)` with switching times `a ≤ t_check ≤ t_hat ≤ b` on target `i`. -/
def threePhaseOptimalParam {M : ℕ} (ϑ : Fin M → ℝ → ℝ) (i : Fin M)
    (t_check t_hat s_end : ℝ) (ht : t_check ≤ t_hat) : OptimalParam 2 M where
  ψ := ![ϑ i t_check, s_end]
  α := fun _ ↦ Pi.single i 1
  φ := ![t_hat - t_check, 0]
  alpha_mem := fun _ ↦ piSingle_mem_simplex i
  phi_nonneg := fun ℓ ↦ by fin_cases ℓ <;> simp [sub_nonneg.2 ht]

/-- Exact realization of a three-phase bang-track-bang interval `[a, b)` with switching times
`a ≤ t_check ≤ t_hat ≤ b` and target `i` by two stages of `OptimalParam`. -/
theorem optimalParam_represents_three_phase_block {M : ℕ} {dϑ ϑ : Fin M → ℝ → ℝ}
    (i : Fin M) {a t_check t_hat b s_a s_end : ℝ}
    (ht : t_check ≤ t_hat)
    (hreach1 : |ϑ i t_check - s_a| = t_check - a)
    (htrack : ∫ τ in t_check..t_hat, dϑ i τ = ϑ i t_hat - ϑ i t_check)
    (hreach2 : |s_end - ϑ i t_hat| = b - t_hat) :
    (∀ t ∈ Ico a t_check,
      optimalParamControl s_a (fun k τ ↦ dϑ k (a + τ))
        (threePhaseOptimalParam ϑ i t_check t_hat s_end ht) (t - a) =
        Real.sign (ϑ i t_check - s_a)) ∧
    (∀ t ∈ Ico t_check t_hat,
      optimalParamControl s_a (fun k τ ↦ dϑ k (a + τ))
        (threePhaseOptimalParam ϑ i t_check t_hat s_end ht) (t - a) = dϑ i t) ∧
    (∀ t ∈ Ico t_hat b,
      optimalParamControl s_a (fun k τ ↦ dϑ k (a + τ))
        (threePhaseOptimalParam ϑ i t_check t_hat s_end ht) (t - a) =
        Real.sign (s_end - ϑ i t_hat)) ∧
    (optState s_a (fun k τ ↦ dϑ k (a + τ))
      (threePhaseOptimalParam ϑ i t_check t_hat s_end ht) 2).2 = s_end := by
  let p := threePhaseOptimalParam ϑ i t_check t_hat s_end ht
  let dϑ_shift : Fin M → ℝ → ℝ := fun k τ ↦ dϑ k (a + τ)
  have hcheck0 : optTrackStart s_a dϑ_shift p 0 = t_check - a := by
    simp [optTrackStart, optSwitchStart, optState, p, threePhaseOptimalParam, hreach1]
  have hend0 : optIntervalEnd s_a dϑ_shift p 0 = t_hat - a := by
    rw [optIntervalEnd, hcheck0]
    simp only [p, threePhaseOptimalParam, Matrix.cons_val_zero]
    ring
  have hstart1 : optSwitchStart s_a dϑ_shift p 1 = t_hat - a := by
    simpa using (optSwitchStart_succ s_a dϑ_shift p 0).trans hend0
  have hstate1 : (optState s_a dϑ_shift p 1).2 = ϑ i t_hat := by
    have htc : (optState s_a dϑ_shift p 0).1 + |p.ψ 0 - (optState s_a dϑ_shift p 0).2| =
        t_check - a := by
      simpa [optTrackStart, optSwitchStart] using hcheck0
    have hte : t_check - a + p.φ 0 = t_hat - a := by
      simp only [p, threePhaseOptimalParam, Matrix.cons_val_zero]
      ring
    have h1 : (optState s_a dϑ_shift p 1).2 =
        p.ψ 0 + ∫ σ in ((optState s_a dϑ_shift p 0).1 +
          |p.ψ 0 - (optState s_a dϑ_shift p 0).2|)..((optState s_a dϑ_shift p 0).1 +
          |p.ψ 0 - (optState s_a dϑ_shift p 0).2| + p.φ 0),
          ∑ k : Fin M, p.α 0 k * dϑ_shift k σ := by
      simp only [optState, Nat.zero_lt_succ, ↓reduceDIte]
      rfl
    rw [h1, htc, hte]
    simp only [p, threePhaseOptimalParam, Matrix.cons_val_zero]
    have hsum : (fun σ ↦ ∑ k : Fin M, (Pi.single i (1 : ℝ) : Fin M → ℝ) k * dϑ_shift k σ) =
        fun σ ↦ dϑ i (a + σ) := by
      ext σ
      rw [Finset.sum_eq_single i]
      · simp [dϑ_shift]
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro habs
        exact absurd (Finset.mem_univ i) habs
    rw [hsum]
    have hshift : ∫ σ in (t_check - a)..(t_hat - a), dϑ i (a + σ) =
        ∫ τ in t_check..t_hat, dϑ i τ := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun τ ↦ dϑ i τ) a (a := t_check - a) (b := t_hat - a)
      simpa only [add_sub_cancel] using hcomp
    rw [hshift, htrack]
    ring
  have hcheck1 : optTrackStart s_a dϑ_shift p 1 = b - a := by
    rw [optTrackStart]
    simp only [Fin.val_one]
    rw [hstart1, hstate1]
    simp only [p, threePhaseOptimalParam, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hreach2]
    ring
  have hend1 : optIntervalEnd s_a dϑ_shift p 1 = b - a := by
    rw [optIntervalEnd, hcheck1]
    simp [p, threePhaseOptimalParam]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t - a ∈ Ico (optSwitchStart s_a dϑ_shift p 0) (optTrackStart s_a dϑ_shift p 0) := by
      rw [optSwitchStart_zero, hcheck0]
      exact ⟨sub_nonneg.2 ht.1, sub_lt_sub_right ht.2 a⟩
    rw [optimalParamControl_eq_sign s_a dϑ_shift p (ℓ := 0) ht0]
    simp [p, threePhaseOptimalParam, optState]
  · intro t ht
    have ht0 : t - a ∈ Ico (optTrackStart s_a dϑ_shift p 0) (optIntervalEnd s_a dϑ_shift p 0) := by
      rw [hcheck0, hend0]
      exact ⟨sub_le_sub_right ht.1 a, sub_lt_sub_right ht.2 a⟩
    rw [optimalParamControl_eq_track s_a dϑ_shift p (ℓ := 0) ht0]
    rw [Finset.sum_eq_single i]
    · simp [p, threePhaseOptimalParam, dϑ_shift, add_sub_cancel]
    · intro k _ hki
      simp [p, threePhaseOptimalParam, Pi.single_eq_of_ne hki]
    · intro habs
      exact absurd (Finset.mem_univ i) habs
  · intro t ht
    have ht1 : t - a ∈ Ico (optSwitchStart s_a dϑ_shift p 1) (optTrackStart s_a dϑ_shift p 1) := by
      rw [hstart1, hcheck1]
      exact ⟨sub_le_sub_right ht.1 a, sub_lt_sub_right ht.2 a⟩
    rw [optimalParamControl_eq_sign s_a dϑ_shift p (ℓ := 1) ht1]
    simp only [Fin.val_one]
    rw [hstate1]
    simp [p, threePhaseOptimalParam]
  · have htc : (optState s_a dϑ_shift p 1).1 + |p.ψ 1 - (optState s_a dϑ_shift p 1).2| = b - a := by
      simpa [optTrackStart, optSwitchStart] using hcheck1
    have hte : b - a + p.φ 1 = b - a := by
      simp [p, threePhaseOptimalParam]
    have hstep2 : (optState s_a dϑ_shift p 2).2 =
        p.ψ 1 + ∫ σ in ((optState s_a dϑ_shift p 1).1 +
          |p.ψ 1 - (optState s_a dϑ_shift p 1).2|)..((optState s_a dϑ_shift p 1).1 +
          |p.ψ 1 - (optState s_a dϑ_shift p 1).2| + p.φ 1),
          ∑ k : Fin M, p.α 1 k * dϑ_shift k σ := by
      simp only [optState, Nat.one_lt_succ_succ, ↓reduceDIte]
      rfl
    rw [hstep2, htc, hte, intervalIntegral.integral_same, add_zero]
    simp [p, threePhaseOptimalParam]

/-! ### Practical Parameterization -/

/-- Practical control parameterization (`Section IV`): tracking durations `φ_ℓ ≥ 0` and convex
target-position weights `α_ℓ ∈ Simplex M`. -/
structure PracticalParam (L M : ℕ) where
  /-- Tracking durations `φ_ℓ ≥ 0` defining switching times `t̄_ℓ = ∑_{m < ℓ} φ_m`. -/
  φ : Fin L → ℝ
  /-- Convex combination weights `α_ℓ ∈ Simplex M` over target positions. -/
  α : Fin L → (Fin M → ℝ)
  phi_nonneg : ∀ ℓ, 0 ≤ φ ℓ
  alpha_mem : ∀ ℓ, α ℓ ∈ Simplex M

/-- Switching time `t̄_ℓ = ∑_{m < ℓ} φ_m` of `PracticalParam`. -/
@[expose] def practicalSwitchTime {L M : ℕ} (p : PracticalParam L M) (ℓ : ℕ) : ℝ :=
  ∑ m : Fin L with m.val < ℓ, p.φ m

lemma practicalSwitchTime_def {L M : ℕ} (p : PracticalParam L M) (ℓ : ℕ) :
    practicalSwitchTime p ℓ = ∑ m : Fin L with m.val < ℓ, p.φ m :=
  rfl

@[simp]
lemma practicalSwitchTime_zero {L M : ℕ} (p : PracticalParam L M) :
    practicalSwitchTime p 0 = 0 := by
  simp [practicalSwitchTime_def p 0]

lemma practicalSwitchTime_mono {L M : ℕ} (p : PracticalParam L M) :
    Monotone (practicalSwitchTime p) := by
  intro a b hab
  simp only [practicalSwitchTime]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦ p.phi_nonneg m
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact lt_of_lt_of_le hm hab

/-- Tracking error `e_ℓ(t) = α_ℓᵀ ϑ(t) - s(t)` between the weighted target reference and agent
position (`Section IV`). -/
@[expose] def practicalTrackingError {M : ℕ} (α_ℓ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ)
    (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin M, α_ℓ i * ϑ i t) - s t

lemma practicalTrackingError_def {M : ℕ} (α_ℓ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    practicalTrackingError α_ℓ ϑ s t = (∑ i : Fin M, α_ℓ i * ϑ i t) - s t :=
  rfl

/-- Anti-windup integrator activation time
`t̃_ℓ = inf { t ∈ [t_start, t_end] | |Kp * e(t)| ≤ ε_tol }`, clamped at `t_end` when the threshold
is never reached on `[t_start, t_end]` (Eq. (14)). -/
noncomputable def integratorStartTime (t_start t_end Kp ε_tol : ℝ) (e : ℝ → ℝ) : ℝ :=
  sInf (insert t_end { t ∈ Icc t_start t_end | |Kp * e t| ≤ ε_tol })

lemma integratorStartTime_mem_Icc {t_start t_end Kp ε_tol : ℝ}
    (ht : t_start ≤ t_end) (e : ℝ → ℝ) :
    integratorStartTime t_start t_end Kp ε_tol e ∈ Icc t_start t_end := by
  refine ⟨?_, ?_⟩
  · refine le_csInf ⟨t_end, mem_insert t_end _⟩ ?_
    rintro t (rfl | ⟨htIcc, _⟩)
    · exact ht
    · exact htIcc.1
  · exact csInf_le ⟨t_start, by
      rintro t (rfl | ⟨htIcc, _⟩)
      · exact ht
      · exact htIcc.1⟩ (mem_insert t_end _)

lemma integratorStartTime_eq_of_eq_on {t_start t_end Kp ε_tol : ℝ} {e₁ e₂ : ℝ → ℝ}
    (heq : ∀ t ∈ Icc t_start t_end, e₁ t = e₂ t) :
    integratorStartTime t_start t_end Kp ε_tol e₁ =
      integratorStartTime t_start t_end Kp ε_tol e₂ := by
  simp only [integratorStartTime]
  congr 2
  ext t
  simp only [mem_ofPred_eq]
  refine and_congr_right fun ht ↦ ?_
  rw [heq t ht]

/-- Unsaturated PI feedback law `f^PI(t) = Kp * e(t) + Ki * ∫_{t̃}^{max(t, t̃)} e(σ) dσ`
(Eq. (13)). -/
@[expose] noncomputable def piControllerRaw (Kp Ki t_tilde : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  Kp * e t + Ki * ∫ σ in t_tilde..(max t t_tilde), e σ

lemma piControllerRaw_def (Kp Ki t_tilde : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    piControllerRaw Kp Ki t_tilde e t =
      Kp * e t + Ki * ∫ σ in t_tilde..(max t t_tilde), e σ :=
  rfl

/-- Saturated practical PI controller `u(t) = min(1, max(-1, f^PI(t)))` (Eq. (12)). -/
@[expose] noncomputable def practicalPIControl (Kp Ki ε_tol t_start t_end : ℝ)
    (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  min 1 (max (-1) (piControllerRaw Kp Ki (integratorStartTime t_start t_end Kp ε_tol e) e t))

lemma practicalPIControl_def (Kp Ki ε_tol t_start t_end : ℝ)
    (e : ℝ → ℝ) (t : ℝ) :
    practicalPIControl Kp Ki ε_tol t_start t_end e t =
      min 1 (max (-1) (piControllerRaw Kp Ki (integratorStartTime t_start t_end Kp ε_tol e) e t)) :=
  rfl

/-- The saturated practical PI controller always takes values in `[-1, 1]`. -/
theorem practicalPIControl_mem_Icc (Kp Ki ε_tol t_start t_end : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    practicalPIControl Kp Ki ε_tol t_start t_end e t ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left (-1) _), min_le_left 1 _⟩

private lemma sat_abs_sub_le (x y : ℝ) :
    |min (1 : ℝ) (max (-1) x) - min 1 (max (-1) y)| ≤ |x - y| := by
  have hmax : |max (-1 : ℝ) x - max (-1) y| ≤ |x - y| := by
    rw [abs_sub_le_iff]
    constructor
    · simp only [max_le_iff, sub_le_iff_le_add]
      refine ⟨by linarith [abs_nonneg (x - y), le_max_left (-1 : ℝ) y], ?_⟩
      linarith [le_max_right (-1 : ℝ) y, le_abs_self (x - y)]
    · simp only [max_le_iff, sub_le_iff_le_add]
      refine ⟨by linarith [abs_nonneg (x - y), le_max_left (-1 : ℝ) x], ?_⟩
      linarith [le_max_right (-1 : ℝ) x, neg_le_abs (x - y)]
  have hmin : |min (1 : ℝ) (max (-1) x) - min 1 (max (-1) y)| ≤
      |max (-1) x - max (-1) y| := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 : min (1 : ℝ) (max (-1) x) - |max (-1) x - max (-1) y| ≤ min 1 (max (-1) y) := by
        refine le_min ?_ ?_
        · calc min (1 : ℝ) (max (-1) x) - |max (-1) x - max (-1) y|
              ≤ min 1 (max (-1) x) - 0 := sub_le_sub_left (abs_nonneg _) _
            _ = min 1 (max (-1) x) := sub_zero _
            _ ≤ 1 := min_le_left 1 _
        · calc min (1 : ℝ) (max (-1) x) - |max (-1) x - max (-1) y|
              ≤ max (-1) x - (max (-1) x - max (-1) y) :=
                sub_le_sub (min_le_right 1 _) (le_abs_self _)
            _ = max (-1) y := by ring
      linarith
    · have h2 : min (1 : ℝ) (max (-1) y) - |max (-1) x - max (-1) y| ≤ min 1 (max (-1) x) := by
        refine le_min ?_ ?_
        · calc min (1 : ℝ) (max (-1) y) - |max (-1) x - max (-1) y|
              ≤ min 1 (max (-1) y) - 0 := sub_le_sub_left (abs_nonneg _) _
            _ = min 1 (max (-1) y) := sub_zero _
            _ ≤ 1 := min_le_left 1 _
        · calc min (1 : ℝ) (max (-1) y) - |max (-1) x - max (-1) y|
              ≤ max (-1) y - -(max (-1) x - max (-1) y) :=
                sub_le_sub (min_le_right 1 _) (neg_le_abs _)
            _ = max (-1) x := by ring
      linarith
  exact le_trans hmin hmax

/-- Continuity of `practicalPIControl` on `[t_start, t_end]` for continuous tracking errors,
guaranteeing no internal switching jumps (`Section IV`). -/
theorem practicalPIControl_continuousOn (Kp Ki ε_tol t_start t_end : ℝ)
    {e : ℝ → ℝ} (he : ContinuousOn e (Icc t_start t_end)) :
    ContinuousOn (practicalPIControl Kp Ki ε_tol t_start t_end e) (Icc t_start t_end) := by
  rcases lt_or_ge t_end t_start with hlt | hle
  · rw [Icc_eq_empty_of_lt hlt]
    exact continuousOn_empty _
  · set t_tilde := integratorStartTime t_start t_end Kp ε_tol e
    have htt : t_tilde ∈ Icc t_start t_end := integratorStartTime_mem_Icc hle e
    have hint_all : IntervalIntegrable e volume t_start t_end :=
      he.intervalIntegrable_of_Icc hle
    have hcomp : IsCompact ((fun t ↦ ‖e t‖) '' Icc t_start t_end) :=
      isCompact_Icc.image_of_continuousOn he.norm
    obtain ⟨B, hB⟩ := hcomp.bddAbove
    have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨t_start, left_mem_Icc.2 hle, rfl⟩)
    have hint_cont : ContinuousOn (fun t ↦ ∫ σ in t_tilde..(max t t_tilde), e σ)
        (Icc t_start t_end) := by
      rw [Metric.continuousOn_iff]
      intro t₁ ht₁ ε hε
      refine ⟨ε / (B + 1), div_pos hε (by linarith), fun t₂ ht₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hm₁ : max t₁ t_tilde ∈ Icc t_start t_end :=
        ⟨le_trans htt.1 (le_max_right _ _), max_le ht₁.2 htt.2⟩
      have hm₂ : max t₂ t_tilde ∈ Icc t_start t_end :=
        ⟨le_trans htt.1 (le_max_right _ _), max_le ht₂.2 htt.2⟩
      have hi₁ : IntervalIntegrable e volume t_tilde (max t₁ t_tilde) :=
        hint_all.mono_set (uIcc_subset_Icc (Icc_subset_uIcc htt) (Icc_subset_uIcc hm₁))
      have hi₂ : IntervalIntegrable e volume t_tilde (max t₂ t_tilde) :=
        hint_all.mono_set (uIcc_subset_Icc (Icc_subset_uIcc htt) (Icc_subset_uIcc hm₂))
      have hdiff : (∫ σ in t_tilde..(max t₂ t_tilde), e σ) -
          (∫ σ in t_tilde..(max t₁ t_tilde), e σ) =
          ∫ σ in (max t₁ t_tilde)..(max t₂ t_tilde), e σ := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ (hi₁.symm.trans hi₂)]
      rw [hdiff]
      have hbnd : ∀ σ ∈ uIoc (max t₁ t_tilde) (max t₂ t_tilde), ‖e σ‖ ≤ B := fun σ hσ ↦
        hB ⟨σ, uIcc_subset_Icc hm₁ hm₂ (uIoc_subset_uIcc hσ), rfl⟩
      have hnorm : |∫ σ in (max t₁ t_tilde)..(max t₂ t_tilde), e σ| ≤
          B * |max t₂ t_tilde - max t₁ t_tilde| := by
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := B) hbnd
      have hmax_lip : |max t₂ t_tilde - max t₁ t_tilde| ≤ |t₂ - t₁| := by
        rw [abs_sub_le_iff]
        constructor
        · simp only [max_le_iff, sub_le_iff_le_add]
          exact ⟨by linarith [le_max_left t₁ t_tilde, le_abs_self (t₂ - t₁)],
            by linarith [le_max_right t₁ t_tilde, abs_nonneg (t₂ - t₁)]⟩
        · simp only [max_le_iff, sub_le_iff_le_add]
          exact ⟨by linarith [le_max_left t₂ t_tilde, neg_le_abs (t₂ - t₁)],
            by linarith [le_max_right t₂ t_tilde, abs_nonneg (t₂ - t₁)]⟩
      have hmul : |t₂ - t₁| * (B + 1) < ε := (lt_div_iff₀ (by linarith)).1 hdist
      calc |∫ σ in (max t₁ t_tilde)..(max t₂ t_tilde), e σ|
          ≤ B * |max t₂ t_tilde - max t₁ t_tilde| := hnorm
        _ ≤ B * |t₂ - t₁| := mul_le_mul_of_nonneg_left hmax_lip hB_nonneg
        _ < ε := by nlinarith [abs_nonneg (t₂ - t₁)]
    have hraw : ContinuousOn (piControllerRaw Kp Ki t_tilde e) (Icc t_start t_end) :=
      (continuousOn_const.mul he).add (continuousOn_const.mul hint_cont)
    exact ContinuousOn.inf continuousOn_const (ContinuousOn.sup continuousOn_const hraw)

/-! #### Bielecki Contraction for Closed-Loop Trajectories -/

private structure BieleckiSpace (a b L : ℝ) where
  val : Icc a b → ℝ
  continuous_val : Continuous val

private noncomputable def bieleckiWeight {b : ℝ} (a L : ℝ) (x : Icc a b) : ℝ :=
  Real.exp (-L * (x.1 - a))

private noncomputable def bieleckiDist {a b L : ℝ} (f g : BieleckiSpace a b L) : ℝ :=
  sSup (range fun x : Icc a b ↦ bieleckiWeight a L x * |f.val x - g.val x|)

private lemma bieleckiWeight_pos {a b L : ℝ} (x : Icc a b) : 0 < bieleckiWeight a L x :=
  Real.exp_pos _

private lemma bieleckiWeight_le_one {a b L : ℝ} (hL : 0 ≤ L) (x : Icc a b) :
    bieleckiWeight a L x ≤ 1 := by
  rw [bieleckiWeight, Real.exp_le_one_iff]
  nlinarith [x.2.1]

private lemma bieleckiWeight_ge_min {a b L : ℝ} (hL : 0 ≤ L) (x : Icc a b) :
    Real.exp (-L * (b - a)) ≤ bieleckiWeight a L x := by
  rw [bieleckiWeight, Real.exp_le_exp]
  nlinarith [x.2.2]

private lemma bielecki_bddAbove {a b L : ℝ} (f g : BieleckiSpace a b L) :
    BddAbove (range fun x : Icc a b ↦ bieleckiWeight a L x * |f.val x - g.val x|) := by
  have hcont : Continuous (fun x : Icc a b ↦ bieleckiWeight a L x * |f.val x - g.val x|) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.sub continuous_const))).mul
      (f.continuous_val.sub g.continuous_val).abs)
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact (isCompact_range hcont).bddAbove

@[instance_reducible]
private noncomputable def bieleckiMetricSpace (a b L : ℝ) (hab : a ≤ b) :
    MetricSpace (BieleckiSpace a b L) where
  dist := bieleckiDist
  dist_self f := by
    have hx₀ : Icc a b := ⟨a, left_mem_Icc.2 hab⟩
    have h0 : (range fun x : Icc a b ↦ bieleckiWeight a L x * |f.val x - f.val x|) = {0} := by
      ext y
      simp only [mem_range, sub_self, abs_zero, mul_zero, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hx₀, h.symm⟩⟩
    simp only [bieleckiDist, h0, csSup_singleton]
  dist_comm f g := by
    simp only [bieleckiDist, abs_sub_comm]
  dist_triangle f g h := by
    have hx₀ : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have h1 : bieleckiWeight a L x * |f.val x - g.val x| ≤ bieleckiDist f g :=
      le_csSup (bielecki_bddAbove f g) ⟨x, rfl⟩
    have h2 : bieleckiWeight a L x * |g.val x - h.val x| ≤ bieleckiDist g h :=
      le_csSup (bielecki_bddAbove g h) ⟨x, rfl⟩
    have hw : 0 ≤ bieleckiWeight a L x := (bieleckiWeight_pos x).le
    have htri : |f.val x - h.val x| ≤ |f.val x - g.val x| + |g.val x - h.val x| :=
      abs_sub_le _ _ _
    nlinarith
  eq_of_dist_eq_zero {f g} hdist := by
    rcases f with ⟨fv, fc⟩
    rcases g with ⟨gv, gc⟩
    congr 1
    ext x
    have hle : bieleckiWeight a L x * |fv x - gv x| ≤ 0 := by
      have hsup := le_csSup (bielecki_bddAbove (L := L) ⟨fv, fc⟩ ⟨gv, gc⟩) ⟨x, rfl⟩
      change bieleckiWeight a L x * |fv x - gv x| ≤ bieleckiDist ⟨fv, fc⟩ ⟨gv, gc⟩ at hsup
      rwa [hdist] at hsup
    have habs : |fv x - gv x| ≤ 0 :=
      nonpos_of_mul_nonpos_right hle (bieleckiWeight_pos x)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 habs)

private lemma bielecki_completeSpace (a b L : ℝ) (hab : a ≤ b) (hL : 0 ≤ L) :
    @CompleteSpace (BieleckiSpace a b L) (bieleckiMetricSpace a b L hab).toUniformSpace := by
  let : MetricSpace (BieleckiSpace a b L) := bieleckiMetricSpace a b L hab
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  set c := Real.exp (-L * (b - a))
  have hc : 0 < c := Real.exp_pos _
  have hpoint : ∀ x : Icc a b, CauchySeq (fun n ↦ (u n).val x) := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : bieleckiDist (u m) (u n) < c * ε := hN m hm n hn
    have hle : c * |(u m).val x - (u n).val x| ≤ bieleckiDist (u m) (u n) :=
      le_trans (mul_le_mul_of_nonneg_right (bieleckiWeight_ge_min hL x) (abs_nonneg _))
        (le_csSup (bielecki_bddAbove (u m) (u n)) ⟨x, rfl⟩)
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hd) hc.le
  let g : Icc a b → ℝ := fun x ↦ limUnder atTop (fun n ↦ (u n).val x)
  have htend : ∀ x : Icc a b, Tendsto (fun n ↦ (u n).val x) atTop (𝓝 (g x)) :=
    fun x ↦ (hpoint x).tendsto_limUnder
  have hunif : TendstoUniformly (fun n ↦ (u n).val) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (c * (ε / 2)) (mul_pos hc (half_pos hε))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hle_lim : |(u n).val x - g x| ≤ ε / 2 := by
      refine le_of_tendsto (tendsto_const_nhds.sub (htend x)).norm ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hd : bieleckiDist (u n) (u m) < c * (ε / 2) := hN n hn m hm
      have hle : c * |(u n).val x - (u m).val x| ≤ bieleckiDist (u n) (u m) :=
        le_trans (mul_le_mul_of_nonneg_right (bieleckiWeight_ge_min hL x) (abs_nonneg _))
          (le_csSup (bielecki_bddAbove (u n) (u m)) ⟨x, rfl⟩)
      rw [Real.norm_eq_abs]
      exact (lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hd) hc.le).le
    rw [dist_comm, Real.dist_eq]
    linarith
  have hg_cont : Continuous g :=
    hunif.continuous (Eventually.of_forall fun n ↦ (u n).continuous_val).frequently
  refine ⟨⟨g, hg_cont⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hx₀ : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  have hsup : bieleckiDist (u n) ⟨g, hg_cont⟩ ≤ ε / 2 := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have hx := hN n hn x
    rw [dist_comm, Real.dist_eq] at hx
    calc bieleckiWeight a L x * |(u n).val x - g x|
        ≤ 1 * (ε / 2) := mul_le_mul (bieleckiWeight_le_one hL x) hx.le (abs_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  exact lt_of_le_of_lt hsup (half_lt_self hε)

private noncomputable def extendIcc {a b : ℝ} (hab : a ≤ b) (f : Icc a b → ℝ) (t : ℝ) : ℝ :=
  f ⟨min b (max a t), ⟨le_min hab (le_max_left a t), min_le_left b _⟩⟩

private lemma extendIcc_eq_of_mem {a b : ℝ} (hab : a ≤ b) (f : Icc a b → ℝ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    extendIcc hab f t = f ⟨t, ht⟩ := by
  simp only [extendIcc, max_eq_right ht.1, min_eq_right ht.2]

private lemma continuous_extendIcc {a b : ℝ} (hab : a ≤ b) {f : Icc a b → ℝ} (hf : Continuous f) :
    Continuous (extendIcc hab f) := by
  refine hf.comp (Continuous.subtype_mk ?_ _)
  exact continuous_const.min (continuous_const.max continuous_id)

private lemma existsUnique_fixed_t_tilde_closedLoop
    {M : ℕ} (Kp Ki t_tilde a b s₀ : ℝ) (hab : a ≤ b) (htt : t_tilde ∈ Icc a b)
    (α_ℓ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ∀ i, ContinuousOn (ϑ i) (Icc a b)) :
    ∃ s : ℝ → ℝ,
      ContinuousOn s (Icc a b) ∧
      (∀ t ∈ Icc a b,
        s t = s₀ + ∫ σ in a..t,
          min 1 (max (-1) (piControllerRaw Kp Ki t_tilde
            (practicalTrackingError α_ℓ ϑ s) σ))) ∧
      ∀ s' : ℝ → ℝ,
        ContinuousOn s' (Icc a b) →
        (∀ t ∈ Icc a b,
          s' t = s₀ + ∫ σ in a..t,
            min 1 (max (-1) (piControllerRaw Kp Ki t_tilde
              (practicalTrackingError α_ℓ ϑ s') σ))) →
        ∀ t ∈ Icc a b, s' t = s t := by
  let L : ℝ := 2 * |Kp| + |Ki| + 2
  have hL_pos : 0 < L := by positivity
  let : MetricSpace (BieleckiSpace a b L) := bieleckiMetricSpace a b L hab
  have : CompleteSpace (BieleckiSpace a b L) := bielecki_completeSpace a b L hab hL_pos.le
  let ctrl : (ℝ → ℝ) → ℝ → ℝ := fun s σ ↦
    min 1 (max (-1) (piControllerRaw Kp Ki t_tilde (practicalTrackingError α_ℓ ϑ s) σ))
  have hctrl_cont : ∀ s : ℝ → ℝ, ContinuousOn s (Icc a b) → ContinuousOn (ctrl s) (Icc a b) := by
    intro s hs
    have herr : ContinuousOn (practicalTrackingError α_ℓ ϑ s) (Icc a b) := by
      refine ContinuousOn.sub ?_ hs
      exact continuousOn_finset_sum_aux Finset.univ (fun i t ↦ α_ℓ i * ϑ i t)
        fun i _ ↦ continuousOn_const.mul (hϑ i)
    have hint_all : IntervalIntegrable (practicalTrackingError α_ℓ ϑ s) volume a b :=
      herr.intervalIntegrable_of_Icc hab
    have hcomp : IsCompact ((fun t ↦ ‖practicalTrackingError α_ℓ ϑ s t‖) '' Icc a b) :=
      isCompact_Icc.image_of_continuousOn herr.norm
    obtain ⟨B, hB⟩ := hcomp.bddAbove
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨a, left_mem_Icc.2 hab, rfl⟩)
    have hint_c : ContinuousOn
        (fun t ↦ ∫ σ in t_tilde..(max t t_tilde), practicalTrackingError α_ℓ ϑ s σ) (Icc a b) := by
      rw [Metric.continuousOn_iff]
      intro t₁ ht₁ ε hε
      refine ⟨ε / (B + 1), div_pos hε (by linarith), fun t₂ ht₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hm₁ : max t₁ t_tilde ∈ Icc a b := ⟨le_trans htt.1 (le_max_right _ _), max_le ht₁.2 htt.2⟩
      have hm₂ : max t₂ t_tilde ∈ Icc a b := ⟨le_trans htt.1 (le_max_right _ _), max_le ht₂.2 htt.2⟩
      have hi₁ := hint_all.mono_set (uIcc_subset_Icc (Icc_subset_uIcc htt) (Icc_subset_uIcc hm₁))
      have hi₂ := hint_all.mono_set (uIcc_subset_Icc (Icc_subset_uIcc htt) (Icc_subset_uIcc hm₂))
      have hdiff : (∫ σ in t_tilde..(max t₂ t_tilde), practicalTrackingError α_ℓ ϑ s σ) -
          (∫ σ in t_tilde..(max t₁ t_tilde), practicalTrackingError α_ℓ ϑ s σ) =
          ∫ σ in (max t₁ t_tilde)..(max t₂ t_tilde), practicalTrackingError α_ℓ ϑ s σ := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ (hi₁.symm.trans hi₂)]
      rw [hdiff]
      have hnorm : |∫ σ in (max t₁ t_tilde)..(max t₂ t_tilde), practicalTrackingError α_ℓ ϑ s σ| ≤
          B * |max t₂ t_tilde - max t₁ t_tilde| := by
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun σ hσ ↦
          hB ⟨σ, uIcc_subset_Icc hm₁ hm₂ (uIoc_subset_uIcc hσ), rfl⟩
      have hmax_lip : |max t₂ t_tilde - max t₁ t_tilde| ≤ |t₂ - t₁| := by
        rw [abs_sub_le_iff]
        constructor
        · simp only [max_le_iff, sub_le_iff_le_add]
          exact ⟨by linarith [le_max_left t₁ t_tilde, le_abs_self (t₂ - t₁)],
            by linarith [le_max_right t₁ t_tilde, abs_nonneg (t₂ - t₁)]⟩
        · simp only [max_le_iff, sub_le_iff_le_add]
          exact ⟨by linarith [le_max_left t₂ t_tilde, neg_le_abs (t₂ - t₁)],
            by linarith [le_max_right t₂ t_tilde, abs_nonneg (t₂ - t₁)]⟩
      have hmul : |t₂ - t₁| * (B + 1) < ε := (lt_div_iff₀ (by linarith)).1 hdist
      calc |∫ σ in (max t₁ t_tilde)..(max t₂ t_tilde), practicalTrackingError α_ℓ ϑ s σ|
          ≤ B * |max t₂ t_tilde - max t₁ t_tilde| := hnorm
        _ ≤ B * |t₂ - t₁| := mul_le_mul_of_nonneg_left hmax_lip hB0
        _ < ε := by nlinarith [abs_nonneg (t₂ - t₁)]
    have hraw : ContinuousOn (piControllerRaw Kp Ki t_tilde (practicalTrackingError α_ℓ ϑ s))
        (Icc a b) :=
      (continuousOn_const.mul herr).add (continuousOn_const.mul hint_c)
    exact ContinuousOn.inf continuousOn_const (ContinuousOn.sup continuousOn_const hraw)
  let Φ : BieleckiSpace a b L → BieleckiSpace a b L := fun f ↦
    { val := fun x ↦ s₀ + ∫ σ in a..x.1, ctrl (extendIcc hab f.val) σ
      continuous_val := by
        have hc := hctrl_cont (extendIcc hab f.val)
          (continuous_extendIcc hab f.continuous_val).continuousOn
        have hint_ab : IntervalIntegrable (ctrl (extendIcc hab f.val)) volume a b :=
          hc.intervalIntegrable_of_Icc hab
        rw [Metric.continuous_iff]
        intro x₁ ε hε
        refine ⟨ε / 2, half_pos hε, fun x₂ hdist ↦ ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq] at hdist
        rw [Real.dist_eq, add_sub_add_left_eq_sub]
        have hi₁ := hint_ab.mono_set
          (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hab)) (Icc_subset_uIcc x₁.2))
        have hi₂ := hint_ab.mono_set
          (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hab)) (Icc_subset_uIcc x₂.2))
        have hdiff : (∫ σ in a..x₂.1, ctrl (extendIcc hab f.val) σ) -
            (∫ σ in a..x₁.1, ctrl (extendIcc hab f.val) σ) =
            ∫ σ in x₁.1..x₂.1, ctrl (extendIcc hab f.val) σ := by
          linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ (hi₁.symm.trans hi₂)]
        rw [hdiff]
        have hbnd : ∀ σ ∈ uIoc x₁.1 x₂.1, ‖ctrl (extendIcc hab f.val) σ‖ ≤ 1 := fun σ _ ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_min (by norm_num) (le_max_left (-1) _), min_le_left 1 _⟩
        have hnorm : |∫ σ in x₁.1..x₂.1, ctrl (extendIcc hab f.val) σ| ≤ |x₂.1 - x₁.1| := by
          simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) hbnd
        linarith }
  let K : ℝ≥0 := ⟨(|Kp| / L + |Ki| / L ^ 2), by positivity⟩
  have hK_lt : K < 1 := by
    change |Kp| / L + |Ki| / L ^ 2 < 1
    have h1 : |Kp| / L < 1 / 2 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      dsimp [L]; nlinarith [abs_nonneg Kp, abs_nonneg Ki]
    have h2 : |Ki| / L ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num)]
      dsimp [L]; nlinarith [abs_nonneg Kp, abs_nonneg Ki]
    linarith
  have hlip : LipschitzWith K Φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    have hx₀ : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    let sf := extendIcc hab f.val
    let sg := extendIcc hab g.val
    have herr_diff : ∀ σ ∈ Icc a b,
        |practicalTrackingError α_ℓ ϑ sf σ - practicalTrackingError α_ℓ ϑ sg σ| ≤
          Real.exp (L * (σ - a)) * dist f g := by
      intro σ hσ
      have heq : practicalTrackingError α_ℓ ϑ sf σ - practicalTrackingError α_ℓ ϑ sg σ =
          g.val ⟨σ, hσ⟩ - f.val ⟨σ, hσ⟩ := by
        simp [practicalTrackingError, sf, sg, extendIcc_eq_of_mem hab _ hσ]
      rw [heq, abs_sub_comm]
      have hw : bieleckiWeight a L ⟨σ, hσ⟩ * |f.val ⟨σ, hσ⟩ - g.val ⟨σ, hσ⟩| ≤ dist f g :=
        le_csSup (bielecki_bddAbove f g) ⟨⟨σ, hσ⟩, rfl⟩
      have hexp : Real.exp (L * (σ - a)) * bieleckiWeight a L ⟨σ, hσ⟩ = 1 := by
        simp only [bieleckiWeight, ← Real.exp_add]
        have hzero : L * (σ - a) + -L * (σ - a) = 0 := by ring
        rw [hzero, Real.exp_zero]
      calc |f.val ⟨σ, hσ⟩ - g.val ⟨σ, hσ⟩|
          = Real.exp (L * (σ - a)) *
              (bieleckiWeight a L ⟨σ, hσ⟩ * |f.val ⟨σ, hσ⟩ - g.val ⟨σ, hσ⟩|) := by
            rw [← mul_assoc, hexp, one_mul]
        _ ≤ Real.exp (L * (σ - a)) * dist f g :=
            mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
    have hctrl_diff : ∀ σ ∈ Icc a x.1,
        |ctrl sf σ - ctrl sg σ| ≤ (|Kp| + |Ki| / L) * Real.exp (L * (σ - a)) * dist f g := by
      intro σ hσ
      have hσ_ab : σ ∈ Icc a b := ⟨hσ.1, le_trans hσ.2 x.2.2⟩
      have hsat := sat_abs_sub_le
        (piControllerRaw Kp Ki t_tilde (practicalTrackingError α_ℓ ϑ sf) σ)
        (piControllerRaw Kp Ki t_tilde (practicalTrackingError α_ℓ ϑ sg) σ)
      have hraw_sub : piControllerRaw Kp Ki t_tilde (practicalTrackingError α_ℓ ϑ sf) σ -
          piControllerRaw Kp Ki t_tilde (practicalTrackingError α_ℓ ϑ sg) σ =
          Kp * (practicalTrackingError α_ℓ ϑ sf σ - practicalTrackingError α_ℓ ϑ sg σ) +
            Ki * ((∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sf τ) -
              (∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sg τ)) := by
        simp only [piControllerRaw]; ring
      have hint_bnd : |(∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sf τ) -
          (∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sg τ)| ≤
          (Real.exp (L * (σ - a)) / L) * dist f g := by
        rcases le_or_gt σ t_tilde with hle_tt | hgt_tt
        · rw [max_eq_right hle_tt]
          simp only [intervalIntegral.integral_same, sub_self, abs_zero]
          positivity
        · rw [max_eq_left hgt_tt.le]
          have hcf : ContinuousOn (practicalTrackingError α_ℓ ϑ sf) (Icc a b) :=
            (continuousOn_finset_sum_aux Finset.univ (fun i t ↦ α_ℓ i * ϑ i t)
              fun i _ ↦ continuousOn_const.mul (hϑ i)).sub
              (continuous_extendIcc hab f.continuous_val).continuousOn
          have hcg : ContinuousOn (practicalTrackingError α_ℓ ϑ sg) (Icc a b) :=
            (continuousOn_finset_sum_aux Finset.univ (fun i t ↦ α_ℓ i * ϑ i t)
              fun i _ ↦ continuousOn_const.mul (hϑ i)).sub
              (continuous_extendIcc hab g.continuous_val).continuousOn
          have hsub_icc : Icc t_tilde σ ⊆ Icc a b := Icc_subset_Icc htt.1 hσ_ab.2
          have hi1 : IntervalIntegrable (practicalTrackingError α_ℓ ϑ sf) volume t_tilde σ :=
            (hcf.mono hsub_icc).intervalIntegrable_of_Icc hgt_tt.le
          have hi2 : IntervalIntegrable (practicalTrackingError α_ℓ ϑ sg) volume t_tilde σ :=
            (hcg.mono hsub_icc).intervalIntegrable_of_Icc hgt_tt.le
          have hi_exp : IntervalIntegrable (fun τ ↦ Real.exp (L * (τ - a)) * dist f g)
              volume t_tilde σ :=
            ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const))).mul
              continuous_const).intervalIntegrable t_tilde σ
          rw [← intervalIntegral.integral_sub hi1 hi2]
          have habs_int : |∫ τ in t_tilde..σ,
              (practicalTrackingError α_ℓ ϑ sf τ - practicalTrackingError α_ℓ ϑ sg τ)| ≤
              ∫ τ in t_tilde..σ, Real.exp (L * (τ - a)) * dist f g := by
            have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun τ ↦
              practicalTrackingError α_ℓ ϑ sf τ - practicalTrackingError α_ℓ ϑ sg τ) hgt_tt.le
            have h2 := intervalIntegral.integral_mono_on hgt_tt.le (hi1.sub hi2).norm hi_exp
              fun τ hτ ↦ herr_diff τ (hsub_icc hτ)
            simpa [Real.norm_eq_abs] using le_trans h1 h2
          have hftc : ∫ τ in t_tilde..σ, Real.exp (L * (τ - a)) * dist f g =
              (Real.exp (L * (σ - a)) / L - Real.exp (L * (t_tilde - a)) / L) * dist f g := by
            rw [intervalIntegral.integral_mul_const]
            congr 1
            simp only [div_eq_mul_inv]
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun τ ↦ Real.exp (L * (τ - a)) * L⁻¹)
              (f' := fun τ ↦ Real.exp (L * (τ - a)))
              (fun τ _ ↦ ?_)
              ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
            have hd1 : HasDerivAt (fun x ↦ x - a) 1 τ := (hasDerivAt_id τ).sub_const a
            have hd2 : HasDerivAt (fun x ↦ L * (x - a)) (L * 1) τ := hd1.const_mul L
            simpa [mul_assoc, mul_inv_cancel₀ hL_pos.ne'] using hd2.exp.mul_const L⁻¹
          have hpos_tt : 0 ≤ Real.exp (L * (t_tilde - a)) / L :=
            div_nonneg (Real.exp_pos _).le hL_pos.le
          calc |∫ τ in t_tilde..σ,
                (practicalTrackingError α_ℓ ϑ sf τ - practicalTrackingError α_ℓ ϑ sg τ)|
              ≤ (Real.exp (L * (σ - a)) / L - Real.exp (L * (t_tilde - a)) / L) * dist f g := by
                rwa [hftc] at habs_int
            _ ≤ (Real.exp (L * (σ - a)) / L) * dist f g :=
                mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      calc |ctrl sf σ - ctrl sg σ|
          ≤ |Kp * (practicalTrackingError α_ℓ ϑ sf σ - practicalTrackingError α_ℓ ϑ sg σ) +
              Ki * ((∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sf τ) -
                (∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sg τ))| := by
            rwa [hraw_sub] at hsat
        _ ≤ |Kp * (practicalTrackingError α_ℓ ϑ sf σ - practicalTrackingError α_ℓ ϑ sg σ)| +
              |Ki * ((∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sf τ) -
                (∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sg τ))| :=
            abs_add_le _ _
        _ = |Kp| * |practicalTrackingError α_ℓ ϑ sf σ - practicalTrackingError α_ℓ ϑ sg σ| +
              |Ki| * |(∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sf τ) -
                (∫ τ in t_tilde..(max σ t_tilde), practicalTrackingError α_ℓ ϑ sg τ)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |Kp| * (Real.exp (L * (σ - a)) * dist f g) +
              |Ki| * ((Real.exp (L * (σ - a)) / L) * dist f g) := by
            gcongr
            exact herr_diff σ hσ_ab
        _ = (|Kp| + |Ki| / L) * Real.exp (L * (σ - a)) * dist f g := by
            ring
    have hif : IntervalIntegrable (ctrl sf) volume a x.1 :=
      ((hctrl_cont sf (continuous_extendIcc hab f.continuous_val).continuousOn).mono
        (Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
    have hig : IntervalIntegrable (ctrl sg) volume a x.1 :=
      ((hctrl_cont sg (continuous_extendIcc hab g.continuous_val).continuousOn).mono
        (Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
    have hi_rhs : IntervalIntegrable
        (fun σ ↦ (|Kp| + |Ki| / L) * Real.exp (L * (σ - a)) * dist f g) volume a x.1 :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).mul
        continuous_const).intervalIntegrable a x.1
    have hphi_diff : |(Φ f).val x - (Φ g).val x| ≤
        ((|Kp| + |Ki| / L) / L) * Real.exp (L * (x.1 - a)) * dist f g := by
      have hsub : (Φ f).val x - (Φ g).val x = ∫ σ in a..x.1, (ctrl sf σ - ctrl sg σ) := by
        dsimp [Φ]
        rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hif hig]
      rw [hsub]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun σ ↦ ctrl sf σ - ctrl sg σ) x.2.1
      have h2 := intervalIntegral.integral_mono_on x.2.1 (hif.sub hig).norm hi_rhs hctrl_diff
      have hftc : ∫ σ in a..x.1, (|Kp| + |Ki| / L) * Real.exp (L * (σ - a)) * dist f g =
          ((|Kp| + |Ki| / L) * dist f g) *
            (Real.exp (L * (x.1 - a)) / L - Real.exp (L * (a - a)) / L) := by
        have hrew : (fun σ ↦ (|Kp| + |Ki| / L) * Real.exp (L * (σ - a)) * dist f g) =
            fun σ ↦ ((|Kp| + |Ki| / L) * dist f g) * Real.exp (L * (σ - a)) := by
          ext σ; ring
        rw [hrew, intervalIntegral.integral_const_mul]
        congr 1
        simp only [div_eq_mul_inv]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun σ ↦ Real.exp (L * (σ - a)) * L⁻¹)
          (f' := fun σ ↦ Real.exp (L * (σ - a)))
          (fun σ _ ↦ ?_)
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
        have hd1 : HasDerivAt (fun y ↦ y - a) 1 σ := (hasDerivAt_id σ).sub_const a
        have hd2 : HasDerivAt (fun y ↦ L * (y - a)) (L * 1) σ := hd1.const_mul L
        simpa [mul_assoc, mul_inv_cancel₀ hL_pos.ne'] using hd2.exp.mul_const L⁻¹
      have hpos_a : 0 ≤ Real.exp (L * (a - a)) / L := div_nonneg (Real.exp_pos _).le hL_pos.le
      have hnonneg_c : 0 ≤ (|Kp| + |Ki| / L) * dist f g := by positivity
      calc |∫ σ in a..x.1, (ctrl sf σ - ctrl sg σ)|
          ≤ ((|Kp| + |Ki| / L) * dist f g) *
              (Real.exp (L * (x.1 - a)) / L - Real.exp (L * (a - a)) / L) := by
            simpa [Real.norm_eq_abs, hftc] using le_trans h1 h2
        _ ≤ ((|Kp| + |Ki| / L) * dist f g) * (Real.exp (L * (x.1 - a)) / L) :=
            mul_le_mul_of_nonneg_left (by linarith) hnonneg_c
        _ = ((|Kp| + |Ki| / L) / L) * Real.exp (L * (x.1 - a)) * dist f g := by ring
    have hexp_w : bieleckiWeight a L x * Real.exp (L * (x.1 - a)) = 1 := by
      simp only [bieleckiWeight, ← Real.exp_add]
      have hz : -L * (x.1 - a) + L * (x.1 - a) = 0 := by ring
      rw [hz, Real.exp_zero]
    calc bieleckiWeight a L x * |(Φ f).val x - (Φ g).val x|
        ≤ bieleckiWeight a L x * (((|Kp| + |Ki| / L) / L) * Real.exp (L * (x.1 - a)) * dist f g) :=
          mul_le_mul_of_nonneg_left hphi_diff (bieleckiWeight_pos x).le
      _ = ((|Kp| + |Ki| / L) / L) *
            (bieleckiWeight a L x * Real.exp (L * (x.1 - a))) * dist f g := by
          ring
      _ = (K : ℝ) * dist f g := by
          rw [hexp_w, mul_one]
          change ((|Kp| + |Ki| / L) / L) * dist f g = (|Kp| / L + |Ki| / L ^ 2) * dist f g
          rw [add_div, div_div, sq]
  have hcontr : ContractingWith K Φ := ⟨hK_lt, hlip⟩
  let f₀ : BieleckiSpace a b L := ⟨fun _ ↦ s₀, continuous_const⟩
  obtain ⟨f_star, hf_fix, _, _⟩ := hcontr.exists_fixedPoint f₀ (edist_ne_top _ _)
  refine ⟨extendIcc hab f_star.val, (continuous_extendIcc hab f_star.continuous_val).continuousOn,
    ?_, ?_⟩
  · intro t ht
    have hfix_t := congrFun (congrArg BieleckiSpace.val hf_fix) ⟨t, ht⟩
    simpa [Φ, extendIcc_eq_of_mem hab _ ht] using hfix_t.symm
  · intro s' hs' heq' t ht
    let g' : BieleckiSpace a b L := ⟨(Icc a b).domRestrict s', hs'.domRestrict⟩
    have hg'_fix : Function.IsFixedPt Φ g' := by
      dsimp [Function.IsFixedPt, Φ, g']
      rw [BieleckiSpace.mk.injEq]
      ext x
      have hint_eq : ∫ σ in a..x.1, ctrl (extendIcc hab ((Icc a b).domRestrict s')) σ =
          ∫ σ in a..x.1, ctrl s' σ := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        have hσ_ab : σ ∈ Icc a b := by
          rw [← uIcc_of_le hab]
          exact uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hab)) (Icc_subset_uIcc x.2) hσ
        have he_eq : practicalTrackingError α_ℓ ϑ (extendIcc hab ((Icc a b).domRestrict s')) σ =
            practicalTrackingError α_ℓ ϑ s' σ := by
          simp [practicalTrackingError, extendIcc_eq_of_mem hab _ hσ_ab]
        simp only [ctrl, piControllerRaw, he_eq]
        congr 4
        apply intervalIntegral.integral_congr
        intro τ hτ
        have hm_ab : max σ t_tilde ∈ Icc a b :=
          ⟨le_trans htt.1 (le_max_right _ _), max_le hσ_ab.2 htt.2⟩
        have hτ_ab : τ ∈ Icc a b := by
          rw [← uIcc_of_le hab]
          exact uIcc_subset_Icc (Icc_subset_uIcc htt) (Icc_subset_uIcc hm_ab) hτ
        simp [practicalTrackingError, extendIcc_eq_of_mem hab _ hτ_ab]
      rw [hint_eq]
      exact (heq' x.1 x.2).symm
    have huniq := hcontr.fixedPoint_unique' hg'_fix hf_fix
    have hval := congrFun (congrArg BieleckiSpace.val huniq) ⟨t, ht⟩
    simpa [g', extendIcc_eq_of_mem hab _ ht] using hval

/-- Existence and uniqueness of the closed-loop trajectory `s` on `[t_start, t_end]` solving
`s(t) = s_init + ∫_{t_start}^t practicalPIControl(Kp, Ki, ε_tol, t_start, t_end, e_s, σ) dσ`,
proved via two-phase concatenation of Banach contractions in a Bielecki weighted supremum norm
before and after the anti-windup integrator activation time `t̃`. -/
theorem existsUnique_practical_closedLoop {M : ℕ}
    (Kp Ki ε_tol t_start t_end s_init : ℝ) (ht : t_start ≤ t_end)
    (α_ℓ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ}
    (hϑ : ∀ i, ContinuousOn (ϑ i) (Icc t_start t_end)) :
    ∃ s : ℝ → ℝ,
      ContinuousOn s (Icc t_start t_end) ∧
      (∀ t ∈ Icc t_start t_end,
        s t = s_init + ∫ σ in t_start..t,
          practicalPIControl Kp Ki ε_tol t_start t_end
            (practicalTrackingError α_ℓ ϑ s) σ) ∧
      ∀ s' : ℝ → ℝ,
        ContinuousOn s' (Icc t_start t_end) →
        (∀ t ∈ Icc t_start t_end,
          s' t = s_init + ∫ σ in t_start..t,
            practicalPIControl Kp Ki ε_tol t_start t_end
              (practicalTrackingError α_ℓ ϑ s') σ) →
        ∀ t ∈ Icc t_start t_end, s' t = s t := by
  obtain ⟨sP, hsP_cont, hsP_eq, hsP_uniq⟩ := existsUnique_fixed_t_tilde_closedLoop
    Kp Ki t_end t_start t_end s_init ht (right_mem_Icc.2 ht) α_ℓ hϑ
  set t_star := integratorStartTime t_start t_end Kp ε_tol (practicalTrackingError α_ℓ ϑ sP)
  have ht_star : t_star ∈ Icc t_start t_end := integratorStartTime_mem_Icc ht _
  obtain ⟨sPI, hsPI_cont, hsPI_eq, hsPI_uniq⟩ := existsUnique_fixed_t_tilde_closedLoop
    Kp Ki t_star t_star t_end (sP t_star) ht_star.2 (left_mem_Icc.2 ht_star.2) α_ℓ
    (fun i ↦ (hϑ i).mono (Icc_subset_Icc_left ht_star.1))
  let s : ℝ → ℝ := fun t ↦ if t ≤ t_star then sP t else sPI t
  have hs_t_star : s t_star = sP t_star := by simp [s]
  have hsPI_t_star : sPI t_star = sP t_star := by
    simpa using hsPI_eq t_star (left_mem_Icc.2 ht_star.2)
  have hs_cont : ContinuousOn s (Icc t_start t_end) := by
    have hunion : Icc t_start t_end = Icc t_start t_star ∪ Icc t_star t_end :=
      (Icc_union_Icc_eq_Icc ht_star.1 ht_star.2).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      ((hsP_cont.mono (Icc_subset_Icc_right ht_star.2)).congr fun t ht1 ↦ by simp [s, ht1.2])
      (hsPI_cont.congr fun t ht2 ↦ ?_)
      isClosed_Icc isClosed_Icc
    rcases eq_or_lt_of_le ht2.1 with rfl | hlt
    · simp [s, hsPI_t_star]
    · simp [s, not_le_of_gt hlt]
  have ht_star_s : integratorStartTime t_start t_end Kp ε_tol (practicalTrackingError α_ℓ ϑ s) =
      t_star := by
    let S_P := insert t_end { τ ∈ Icc t_start t_end |
      |Kp * practicalTrackingError α_ℓ ϑ sP τ| ≤ ε_tol }
    let S_s := insert t_end { τ ∈ Icc t_start t_end |
      |Kp * practicalTrackingError α_ℓ ϑ s τ| ≤ ε_tol }
    have hbnd_P : BddBelow S_P :=
      ⟨t_start, by rintro τ (rfl | ⟨hτ, _⟩) <;> [exact ht; exact hτ.1]⟩
    have hbnd_s : BddBelow S_s :=
      ⟨t_start, by rintro τ (rfl | ⟨hτ, _⟩) <;> [exact ht; exact hτ.1]⟩
    have hcl_P : IsClosed S_P := by
      have hc_err : ContinuousOn (fun τ ↦ |Kp * practicalTrackingError α_ℓ ϑ sP τ|)
          (Icc t_start t_end) :=
        (continuousOn_const.mul ((continuousOn_finset_sum_aux Finset.univ
          (fun i τ ↦ α_ℓ i * ϑ i τ) fun i _ ↦ continuousOn_const.mul (hϑ i)).sub
          hsP_cont)).abs
      exact isClosed_singleton.union (isClosed_Icc.isClosed_le hc_err continuousOn_const)
    have hmem_P : t_star ∈ S_P := hcl_P.csInf_mem ⟨t_end, mem_insert t_end _⟩ hbnd_P
    have hmem_s : t_star ∈ S_s := by
      rcases hmem_P with heq_end | ⟨hτ, hle_P⟩
      · exact Or.inl heq_end
      · exact Or.inr ⟨hτ, by simpa [practicalTrackingError, hs_t_star] using hle_P⟩
    refine le_antisymm (csInf_le hbnd_s hmem_s) (le_csInf ⟨t_end, mem_insert t_end _⟩ ?_)
    rintro τ (rfl | ⟨hτ, hle_τ⟩)
    · exact ht_star.2
    · by_contra hlt_τ
      push Not at hlt_τ
      have heq_τ : s τ = sP τ := by simp [s, hlt_τ.le]
      have hτ_in_P : τ ∈ S_P :=
        Or.inr ⟨hτ, by simpa [practicalTrackingError, heq_τ] using hle_τ⟩
      exact not_lt_of_ge (csInf_le hbnd_P hτ_in_P) hlt_τ
  have hpi_on_first : ∀ σ ∈ Icc t_start t_star,
      practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ =
        min 1 (max (-1) (piControllerRaw Kp Ki t_end (practicalTrackingError α_ℓ ϑ sP) σ)) := by
    intro σ hσ
    have hσ_end : σ ≤ t_end := le_trans hσ.2 ht_star.2
    have heq_σ : practicalTrackingError α_ℓ ϑ s σ = practicalTrackingError α_ℓ ϑ sP σ := by
      simp [practicalTrackingError, s, hσ.2]
    simp [practicalPIControl, ht_star_s, piControllerRaw, heq_σ,
      max_eq_right hσ.2, max_eq_right hσ_end]
  have hpi_on_second : ∀ σ ∈ Icc t_star t_end,
      practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ =
        min 1 (max (-1) (piControllerRaw Kp Ki t_star (practicalTrackingError α_ℓ ϑ sPI) σ)) := by
    intro σ hσ
    have heq_σ : practicalTrackingError α_ℓ ϑ s σ = practicalTrackingError α_ℓ ϑ sPI σ := by
      rcases eq_or_lt_of_le hσ.1 with rfl | hlt
      · simp [practicalTrackingError, hs_t_star, hsPI_t_star]
      · simp [practicalTrackingError, s, not_le_of_gt hlt]
    have hint_eq : (∫ τ in t_star..(max σ t_star), practicalTrackingError α_ℓ ϑ s τ) =
        ∫ τ in t_star..(max σ t_star), practicalTrackingError α_ℓ ϑ sPI τ := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [max_eq_left hσ.1, uIcc_of_le hσ.1] at hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hlt
      · simp [practicalTrackingError, hs_t_star, hsPI_t_star]
      · simp [practicalTrackingError, s, not_le_of_gt hlt]
    simp [practicalPIControl, ht_star_s, piControllerRaw, heq_σ, hint_eq]
  have hs_sol : ∀ t ∈ Icc t_start t_end,
      s t = s_init + ∫ σ in t_start..t,
        practicalPIControl Kp Ki ε_tol t_start t_end
          (practicalTrackingError α_ℓ ϑ s) σ := by
    intro t ht_icc
    have hctrl_all := practicalPIControl_continuousOn Kp Ki ε_tol t_start t_end
      ((continuousOn_finset_sum_aux Finset.univ (fun i τ ↦ α_ℓ i * ϑ i τ)
        fun i _ ↦ continuousOn_const.mul (hϑ i)).sub hs_cont)
    have hint_all : IntervalIntegrable
        (practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s))
        volume t_start t_end :=
      hctrl_all.intervalIntegrable_of_Icc ht
    rcases le_or_gt t t_star with hle | hgt
    · have hint_eq : ∫ σ in t_start..t,
          practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ =
          ∫ σ in t_start..t,
            min 1 (max (-1) (piControllerRaw Kp Ki t_end (practicalTrackingError α_ℓ ϑ sP) σ)) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [uIcc_of_le ht_icc.1] at hσ
        exact hpi_on_first σ ⟨hσ.1, le_trans hσ.2 hle⟩
      simp only [s, hle, ↓reduceIte]
      rw [hint_eq]
      exact hsP_eq t ht_icc
    · have ht2 : t ∈ Icc t_star t_end := ⟨hgt.le, ht_icc.2⟩
      have hi1 := hint_all.mono_set
        (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 ht)) (Icc_subset_uIcc ht_star))
      have hi2 := hint_all.mono_set
        (uIcc_subset_Icc (Icc_subset_uIcc ht_star) (Icc_subset_uIcc ht_icc))
      have hsplit : ∫ σ in t_start..t,
          practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ =
          (∫ σ in t_start..t_star,
            practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ) +
          ∫ σ in t_star..t,
            practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hint1 : ∫ σ in t_start..t_star,
          practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ =
          ∫ σ in t_start..t_star,
            min 1 (max (-1) (piControllerRaw Kp Ki t_end (practicalTrackingError α_ℓ ϑ sP) σ)) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [uIcc_of_le ht_star.1] at hσ
        exact hpi_on_first σ hσ
      have hint2 : ∫ σ in t_star..t,
          practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s) σ =
          ∫ σ in t_star..t,
            min 1
              (max (-1) (piControllerRaw Kp Ki t_star (practicalTrackingError α_ℓ ϑ sPI) σ)) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [uIcc_of_le hgt.le] at hσ
        exact hpi_on_second σ ⟨hσ.1, le_trans hσ.2 ht_icc.2⟩
      simp only [s, not_le_of_gt hgt, ↓reduceIte]
      rw [hsplit, hint1, hint2, ← add_assoc, ← hsP_eq t_star ht_star]
      exact hsPI_eq t ht2
  refine ⟨s, hs_cont, hs_sol, ?_⟩
  intro s' hs'_cont heq' t ht_icc
  set t_prime := integratorStartTime t_start t_end Kp ε_tol (practicalTrackingError α_ℓ ϑ s')
  have ht_prime : t_prime ∈ Icc t_start t_end := integratorStartTime_mem_Icc ht _
  set t_min := min t_star t_prime
  have ht_min : t_min ∈ Icc t_start t_end :=
    ⟨le_min ht_star.1 ht_prime.1, min_le_of_left_le ht_star.2⟩
  obtain ⟨_, _, _, hsP_min_uniq⟩ := existsUnique_fixed_t_tilde_closedLoop
    Kp Ki t_min t_start t_min s_init ht_min.1 (right_mem_Icc.2 ht_min.1) α_ℓ
    (fun i ↦ (hϑ i).mono (Icc_subset_Icc_right ht_min.2))
  have hsP_on_min : ∀ τ ∈ Icc t_start t_min, sP τ = s' τ := by
    have hsP_eq_min : ∀ τ ∈ Icc t_start t_min,
        sP τ = s_init + ∫ σ in t_start..τ,
          min 1 (max (-1) (piControllerRaw Kp Ki t_min (practicalTrackingError α_ℓ ϑ sP) σ)) := by
      intro τ hτ
      have hτ_end : τ ≤ t_end := le_trans hτ.2 ht_min.2
      have hint : ∫ σ in t_start..τ,
          min 1 (max (-1) (piControllerRaw Kp Ki t_min (practicalTrackingError α_ℓ ϑ sP) σ)) =
          ∫ σ in t_start..τ,
            min 1 (max (-1) (piControllerRaw Kp Ki t_end (practicalTrackingError α_ℓ ϑ sP) σ)) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [uIcc_of_le hτ.1] at hσ
        have hσ_min : σ ≤ t_min := le_trans hσ.2 hτ.2
        have hσ_end : σ ≤ t_end := le_trans hσ.2 hτ_end
        simp [piControllerRaw, max_eq_right hσ_min, max_eq_right hσ_end]
      rw [hint]
      exact hsP_eq τ ⟨hτ.1, hτ_end⟩
    have hs'_eq_min : ∀ τ ∈ Icc t_start t_min,
        s' τ = s_init + ∫ σ in t_start..τ,
          min 1 (max (-1) (piControllerRaw Kp Ki t_min (practicalTrackingError α_ℓ ϑ s') σ)) := by
      intro τ hτ
      have hτ_end : τ ≤ t_end := le_trans hτ.2 ht_min.2
      have hτ_prime : τ ≤ t_prime := le_trans hτ.2 (min_le_right _ _)
      have hint : ∫ σ in t_start..τ,
          min 1 (max (-1) (piControllerRaw Kp Ki t_min (practicalTrackingError α_ℓ ϑ s') σ)) =
          ∫ σ in t_start..τ,
            practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s') σ := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [uIcc_of_le hτ.1] at hσ
        have hσ_min : σ ≤ t_min := le_trans hσ.2 hτ.2
        have hσ_prime : σ ≤ t_prime := le_trans hσ.2 hτ_prime
        simp [practicalPIControl, t_prime, piControllerRaw,
          max_eq_right hσ_min, max_eq_right hσ_prime]
      rw [hint]
      exact heq' τ ⟨hτ.1, hτ_end⟩
    intro τ hτ
    exact ((hsP_min_uniq s' (hs'_cont.mono (Icc_subset_Icc_right ht_min.2)) hs'_eq_min τ hτ).trans
      (hsP_min_uniq sP (hsP_cont.mono (Icc_subset_Icc_right ht_min.2)) hsP_eq_min τ hτ).symm).symm
  have ht_prime_eq : t_prime = t_star := by
    have hcl_sP : IsClosed (insert t_end { τ ∈ Icc t_start t_end |
        |Kp * practicalTrackingError α_ℓ ϑ sP τ| ≤ ε_tol }) := by
      have hc_err : ContinuousOn (fun τ ↦ |Kp * practicalTrackingError α_ℓ ϑ sP τ|)
          (Icc t_start t_end) :=
        (continuousOn_const.mul ((continuousOn_finset_sum_aux Finset.univ
          (fun i τ ↦ α_ℓ i * ϑ i τ) fun i _ ↦ continuousOn_const.mul (hϑ i)).sub
          hsP_cont)).abs
      exact isClosed_singleton.union (isClosed_Icc.isClosed_le hc_err continuousOn_const)
    have hcl_s' : IsClosed (insert t_end { τ ∈ Icc t_start t_end |
        |Kp * practicalTrackingError α_ℓ ϑ s' τ| ≤ ε_tol }) := by
      have hc_err : ContinuousOn (fun τ ↦ |Kp * practicalTrackingError α_ℓ ϑ s' τ|)
          (Icc t_start t_end) :=
        (continuousOn_const.mul ((continuousOn_finset_sum_aux Finset.univ
          (fun i τ ↦ α_ℓ i * ϑ i τ) fun i _ ↦ continuousOn_const.mul (hϑ i)).sub
          hs'_cont)).abs
      exact isClosed_singleton.union (isClosed_Icc.isClosed_le hc_err continuousOn_const)
    have hbnd_sP : BddBelow (insert t_end { τ ∈ Icc t_start t_end |
        |Kp * practicalTrackingError α_ℓ ϑ sP τ| ≤ ε_tol }) :=
      ⟨t_start, by rintro τ (rfl | ⟨hτ, _⟩) <;> [exact ht; exact hτ.1]⟩
    have hbnd_s' : BddBelow (insert t_end { τ ∈ Icc t_start t_end |
        |Kp * practicalTrackingError α_ℓ ϑ s' τ| ≤ ε_tol }) :=
      ⟨t_start, by rintro τ (rfl | ⟨hτ, _⟩) <;> [exact ht; exact hτ.1]⟩
    have hmem1 := hcl_sP.csInf_mem ⟨t_end, mem_insert t_end _⟩ hbnd_sP
    have hmem2 := hcl_s'.csInf_mem ⟨t_end, mem_insert t_end _⟩ hbnd_s'
    rcases le_total t_star t_prime with h12 | h21
    · have hmin_eq : t_min = t_star := min_eq_left h12
      have hmem1' : t_star ∈ insert t_end { τ ∈ Icc t_start t_end |
          |Kp * practicalTrackingError α_ℓ ϑ s' τ| ≤ ε_tol } := by
        rcases hmem1 with heq_end | ⟨hτ, hle_sP⟩
        · exact Or.inl heq_end
        · refine Or.inr ⟨hτ, ?_⟩
          have heq_s : sP t_star = s' t_star :=
            hsP_on_min t_star (by rw [hmin_eq]; exact right_mem_Icc.2 ht_star.1)
          have hle_sP' : |Kp * practicalTrackingError α_ℓ ϑ sP t_star| ≤ ε_tol := hle_sP
          simpa [practicalTrackingError, heq_s] using hle_sP'
      exact le_antisymm (csInf_le hbnd_s' hmem1') h12
    · have hmin_eq : t_min = t_prime := min_eq_right h21
      have hmem2' : t_prime ∈ insert t_end { τ ∈ Icc t_start t_end |
          |Kp * practicalTrackingError α_ℓ ϑ sP τ| ≤ ε_tol } := by
        rcases hmem2 with heq_end | ⟨hτ, hle_s'⟩
        · exact Or.inl heq_end
        · refine Or.inr ⟨hτ, ?_⟩
          have heq_s : sP t_prime = s' t_prime :=
            hsP_on_min t_prime (by rw [hmin_eq]; exact right_mem_Icc.2 ht_prime.1)
          have hle_s'_val : |Kp * practicalTrackingError α_ℓ ϑ s' t_prime| ≤ ε_tol := hle_s'
          simpa [practicalTrackingError, heq_s] using hle_s'_val
      exact le_antisymm h21 (csInf_le hbnd_sP hmem2')
  rcases le_or_gt t t_star with hle | hgt
  · have hmin_eq : t_min = t_star := by simp [t_min, ht_prime_eq]
    have ht_min_mem : t ∈ Icc t_start t_min := by rw [hmin_eq]; exact ⟨ht_icc.1, hle⟩
    simp only [s, hle, ↓reduceIte]
    exact (hsP_on_min t ht_min_mem).symm
  · have hmin_eq : t_min = t_star := by simp [t_min, ht_prime_eq]
    have hs'_t_star : s' t_star = sP t_star := by
      have ht_min_mem : t_star ∈ Icc t_start t_min := by
        rw [hmin_eq]; exact right_mem_Icc.2 ht_star.1
      exact (hsP_on_min t_star ht_min_mem).symm
    have hctrl'_all := practicalPIControl_continuousOn Kp Ki ε_tol t_start t_end
      ((continuousOn_finset_sum_aux Finset.univ (fun i τ ↦ α_ℓ i * ϑ i τ)
        fun i _ ↦ continuousOn_const.mul (hϑ i)).sub hs'_cont)
    have hint'_all : IntervalIntegrable
        (practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s'))
        volume t_start t_end :=
      hctrl'_all.intervalIntegrable_of_Icc ht
    have hs'_eq_second : ∀ τ ∈ Icc t_star t_end,
        s' τ = sP t_star + ∫ σ in t_star..τ,
          min 1 (max (-1) (piControllerRaw Kp Ki t_star (practicalTrackingError α_ℓ ϑ s') σ)) := by
      intro τ hτ
      have hi1 := hint'_all.mono_set
        (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 ht)) (Icc_subset_uIcc ht_star))
      have hi2 := hint'_all.mono_set
        (uIcc_subset_Icc (Icc_subset_uIcc ht_star)
          (Icc_subset_uIcc ⟨le_trans ht_star.1 hτ.1, hτ.2⟩))
      have hsplit : ∫ σ in t_start..τ,
          practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s') σ =
          (∫ σ in t_start..t_star,
            practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s') σ) +
          ∫ σ in t_star..τ,
            practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s') σ :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hint2 : ∫ σ in t_star..τ,
          practicalPIControl Kp Ki ε_tol t_start t_end (practicalTrackingError α_ℓ ϑ s') σ =
          ∫ σ in t_star..τ,
            min 1
              (max (-1) (piControllerRaw Kp Ki t_star (practicalTrackingError α_ℓ ϑ s') σ)) := by
        apply intervalIntegral.integral_congr
        intro σ _
        simp [practicalPIControl, t_prime, ht_prime_eq]
      rw [heq' τ ⟨le_trans ht_star.1 hτ.1, hτ.2⟩, hsplit, hint2, ← add_assoc,
        ← heq' t_star ht_star, hs'_t_star]
    simp only [s, not_le_of_gt hgt, ↓reduceIte]
    exact hsPI_uniq s' (hs'_cont.mono (Icc_subset_Icc_left ht_star.1)) hs'_eq_second
      t ⟨hgt.le, ht_icc.2⟩

end Papers.arxiv_2210_01294
