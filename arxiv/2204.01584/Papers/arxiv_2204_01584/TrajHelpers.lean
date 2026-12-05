module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumukha Udupa, Abhishek N. Kulkarni, Shuo
   Han, Nandi O. Leslie, Charles A. Kamhoua, Jie Fu, "Synthesizing Attack-Aware Control and
   Active Sensing Strategies under Reactive Sensor Attacks", arXiv:2204.01584 (v2),
   https://arxiv.org/abs/2204.01584, DOI: https://doi.org/10.1109/LCSYS.2022.3187313. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Discrete Ionescu–Tulcea Trajectory Helpers

Paper-local helper lemmas bridging Mathlib's Ionescu–Tulcea trajectory kernel
`ProbabilityTheory.Kernel.traj` / `trajMeasure` and TauCeti's `ProbabilityTheory.Kernel.ofPMF`
on finite discrete coordinate spaces.

## Main declarations

- `Papers.«arxiv-2204.01584».extendPrefix`: appends one coordinate to an `Iic a`-indexed prefix.
- `Papers.«arxiv-2204.01584».trajMeasure_dirac_eq_traj`: reduces a Dirac-initialized trajectory
  measure to `Kernel.traj`.
- `Papers.«arxiv-2204.01584».traj_ofPMF_apply_eq_sum`: one-step tower expansion of
  `Kernel.traj` for a family of `PMF`-backed kernels.
- `Papers.«arxiv-2204.01584».avoidAfter`, `Papers.«arxiv-2204.01584».avoidFrom`: finite-horizon
  and infinite-horizon target-avoidance events on discrete trajectories.
- `Papers.«arxiv-2204.01584».measure_avoidFrom_eq_iInf`: continuity from above for
  infinite-horizon target avoidance.
- `Papers.«arxiv-2204.01584».traj_avoidFrom_eq_one_of_invariant`: invariance implies avoidance
  with probability one.
- `Papers.«arxiv-2204.01584».traj_avoidFrom_eq_zero_of_uniform_hit`: geometric decay of avoidance
  probability under uniform finite-horizon hitting bounds on an invariant set.
- `Papers.«arxiv-2204.01584».traj_avoidFrom_ge_of_stratum`: double-induction lower bound on
  avoidance probabilities along a stratified state partition.

## Source correspondence

Supporting discrete-time probabilistic play infrastructure for `arXiv:2204.01584v2`
(`main_lcss_2022_revision.tex`), used in Sections II–III.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2204_01584

section DependentTraj

variable {X : ℕ → Type*}

/-- Finite sum of `PMF` probabilities over a `Fintype` equals `1`. -/
lemma sum_pmf_eq_one {α : Type*} [Fintype α] (d : PMF α) : ∑ a : α, d a = 1 := by
  have h := d.tsum_coe
  rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h
  exact h

variable [∀ n, MeasurableSpace (X n)]

/-- Appends `y : X (a + 1)` to a prefix `x : (i : Iic a) → X i` to produce a prefix on
`Iic (a + 1)`. -/
def extendPrefix (a : ℕ) (x : (i : Iic a) → X i) (y : X (a + 1)) :
    (i : Iic (a + 1)) → X i :=
  IicProdIoc a (a + 1) (x, MeasurableEquiv.piSingleton a y)

/-- Definitional unfolding of `extendPrefix`. -/
lemma extendPrefix_def (a : ℕ) (x : (i : Iic a) → X i) (y : X (a + 1)) :
    extendPrefix a x y = IicProdIoc a (a + 1) (x, MeasurableEquiv.piSingleton a y) := rfl

/-- Evaluating `extendPrefix` at the newly appended index `a + 1` returns `y`. -/
@[simp]
lemma extendPrefix_last (a : ℕ) (x : (i : Iic a) → X i) (y : X (a + 1)) :
    extendPrefix a x y ⟨a + 1, mem_Iic.2 le_rfl⟩ = y := by
  simp [extendPrefix, IicProdIoc, MeasurableEquiv.piSingleton]

/-- Evaluating `extendPrefix` at an index `i ≤ a` agrees with the existing prefix `x`. -/
@[simp]
lemma extendPrefix_of_le (a : ℕ) (x : (i : Iic a) → X i) (y : X (a + 1))
    {i : ℕ} (hi : i ≤ a) :
    extendPrefix a x y ⟨i, mem_Iic.2 (hi.trans (Nat.le_succ a))⟩ = x ⟨i, mem_Iic.2 hi⟩ := by
  simp [extendPrefix, IicProdIoc, hi]

/-- Restricting `extendPrefix a x y` back to `Iic a` recovers `x`. -/
@[simp]
lemma frestrictLe₂_extendPrefix (a : ℕ) (x : (i : Iic a) → X i) (y : X (a + 1)) :
    frestrictLe₂ (Nat.le_succ a) (extendPrefix a x y) = x := by
  ext ⟨i, hi⟩
  exact extendPrefix_of_le a x y (mem_Iic.1 hi)

/-- Evaluating the singleton prefix built from `x₀` at coordinate `0` gives `x₀`. -/
@[scoped simp]
lemma piUnique_symm_zero (x₀ : X 0) :
    (MeasurableEquiv.piUnique fun i : Iic 0 ↦ X i).symm x₀ ⟨0, mem_Iic.2 le_rfl⟩ = x₀ := rfl

/-- A Dirac-initialized Ionescu–Tulcea trajectory measure equals `Kernel.traj` at time `0`. -/
lemma trajMeasure_dirac_eq_traj (x₀ : X 0)
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    Kernel.trajMeasure (Measure.dirac x₀) κ =
      Kernel.traj κ 0 ((MeasurableEquiv.piUnique fun i : Iic 0 ↦ X i).symm x₀) := by
  rw [Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable]
  exact Measure.dirac_bind (Kernel.measurable _) _

variable [∀ n, DiscreteMeasurableSpace (X n)]

/-- One-step disintegration of `Kernel.partialTraj` for a `PMF`-backed transition kernel. -/
lemma partialTraj_succ_self_ofPMF [∀ n, Countable (X n)]
    (p : (n : ℕ) → ((i : Iic n) → X i) → PMF (X (n + 1))) (a : ℕ)
    (x : (i : Iic a) → X i) :
    Kernel.partialTraj (fun n ↦ Kernel.ofPMF (p n)) a (a + 1) x =
      (p a x).toMeasure.map (extendPrefix a x) := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ measurable_IicProdIoc,
    Kernel.prod_apply, Kernel.id_apply,
    Kernel.map_apply _ (MeasurableEquiv.piSingleton a).measurable, Kernel.ofPMF_apply]
  rw [Measure.dirac_prod, Measure.map_map measurable_IicProdIoc (by fun_prop),
    Measure.map_map (by fun_prop) (MeasurableEquiv.piSingleton a).measurable]
  rfl

/-- One-step tower expansion of `Kernel.traj` for a family of `PMF`-backed kernels on finite
coordinate spaces. -/
theorem traj_ofPMF_apply_eq_sum [∀ n, Fintype (X n)]
    (p : (n : ℕ) → ((i : Iic n) → X i) → PMF (X (n + 1)))
    (a : ℕ) (x : (i : Iic a) → X i) {E : Set ((n : ℕ) → X n)} (hE : MeasurableSet E) :
    Kernel.traj (fun n ↦ Kernel.ofPMF (p n)) a x E =
      ∑ y : X (a + 1), p a x y *
        Kernel.traj (fun n ↦ Kernel.ofPMF (p n)) (a + 1) (extendPrefix a x y) E := by
  let κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1)) := fun n ↦ Kernel.ofPMF (p n)
  have hcomp := Kernel.traj_comp_partialTraj (κ := κ) (Nat.le_succ a)
  have hstep : Kernel.traj κ a x E =
      ∫⁻ w, Kernel.traj κ (a + 1) w E ∂(Kernel.partialTraj κ a (a + 1) x) := by
    rw [← hcomp, Kernel.comp_apply' _ _ _ hE]
  rw [hstep, partialTraj_succ_self_ofPMF,
    lintegral_map (Kernel.measurable_coe _ hE) (measurable_of_countable _),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), mul_comm]

/-- Under `Kernel.traj κ a x`, every coordinate `i ≤ a` equals `x ⟨i, _⟩` almost surely, so
intersecting an event with `{τ | P (τ i)}` reduces to `Kernel.traj κ a x E` when `P (x ⟨i, _⟩)`
holds. -/
lemma traj_apply_coord_inter_of_pos
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a : ℕ) (x : (i : Iic a) → X i) {i : ℕ} (hi : i ≤ a) (P : X i → Prop)
    (hP : P (x ⟨i, mem_Iic.2 hi⟩)) (E : Set ((n : ℕ) → X n)) :
    Kernel.traj κ a x ({τ | P (τ i)} ∩ E) = Kernel.traj κ a x E := by
  have hmap : (Kernel.traj κ a x).map (fun τ ↦ τ i) = Measure.dirac (x ⟨i, mem_Iic.2 hi⟩) := by
    have hcomp : (fun τ : (n : ℕ) → X n ↦ τ i) =
        (fun w : (j : Iic a) → X j ↦ w ⟨i, mem_Iic.2 hi⟩) ∘ frestrictLe a := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe a),
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' (measurable_pi_apply _)]
  have hae : ∀ᵐ τ ∂Kernel.traj κ a x, τ i = x ⟨i, mem_Iic.2 hi⟩ := by
    have hzero : Kernel.traj κ a x {τ | τ i ≠ x ⟨i, mem_Iic.2 hi⟩} = 0 := by
      have hpre : {τ : (n : ℕ) → X n | τ i ≠ x ⟨i, mem_Iic.2 hi⟩} =
          (fun τ ↦ τ i) ⁻¹' {y | y ≠ x ⟨i, mem_Iic.2 hi⟩} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete, hmap,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
    exact ae_iff.mpr hzero
  refine measure_congr ?_
  filter_upwards [hae] with τ hτ
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by change P (τ i); rw [hτ]; exact hP, h⟩⟩

/-- Under `Kernel.traj κ a x`, intersecting an event with `{τ | P (τ i)}` gives `0` when
`¬ P (x ⟨i, _⟩)`. -/
lemma traj_apply_coord_inter_of_neg
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a : ℕ) (x : (i : Iic a) → X i) {i : ℕ} (hi : i ≤ a) (P : X i → Prop)
    (hP : ¬ P (x ⟨i, mem_Iic.2 hi⟩)) (E : Set ((n : ℕ) → X n)) :
    Kernel.traj κ a x ({τ | P (τ i)} ∩ E) = 0 := by
  have hmap : (Kernel.traj κ a x).map (fun τ ↦ τ i) = Measure.dirac (x ⟨i, mem_Iic.2 hi⟩) := by
    have hcomp : (fun τ : (n : ℕ) → X n ↦ τ i) =
        (fun w : (j : Iic a) → X j ↦ w ⟨i, mem_Iic.2 hi⟩) ∘ frestrictLe a := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe a),
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' (measurable_pi_apply _)]
  have hae : ∀ᵐ τ ∂Kernel.traj κ a x, τ i = x ⟨i, mem_Iic.2 hi⟩ := by
    have hzero : Kernel.traj κ a x {τ | τ i ≠ x ⟨i, mem_Iic.2 hi⟩} = 0 := by
      have hpre : {τ : (n : ℕ) → X n | τ i ≠ x ⟨i, mem_Iic.2 hi⟩} =
          (fun τ ↦ τ i) ⁻¹' {y | y ≠ x ⟨i, mem_Iic.2 hi⟩} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete, hmap,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
    exact ae_iff.mpr hzero
  have hsub : ∀ᵐ τ ∂Kernel.traj κ a x, τ ∉ ({τ | P (τ i)} ∩ E) := by
    filter_upwards [hae] with τ hτ hmem
    exact hP (hτ ▸ hmem.1)
  exact measure_mono_null (fun _ h ↦ not_not.2 h) (ae_iff.mp hsub)

end DependentTraj

section AvoidanceEvents

variable {Q : Type*}

/-- Event that a trajectory avoids target set `T` during times `a, a + 1, ..., a + k`. -/
def avoidAfter (a k : ℕ) (T : Set Q) : Set (ℕ → Q) :=
  {τ | ∀ t, a ≤ t → t ≤ a + k → τ t ∉ T}

/-- Event that a trajectory avoids target set `T` at all times `t ≥ a`. -/
def avoidFrom (a : ℕ) (T : Set Q) : Set (ℕ → Q) :=
  {τ | ∀ t, a ≤ t → τ t ∉ T}

/-- Definitional unfolding of `avoidAfter`. -/
lemma avoidAfter_def (a k : ℕ) (T : Set Q) :
    avoidAfter a k T = {τ | ∀ t, a ≤ t → t ≤ a + k → τ t ∉ T} := rfl

/-- Definitional unfolding of `avoidFrom`. -/
lemma avoidFrom_def (a : ℕ) (T : Set Q) :
    avoidFrom a T = {τ | ∀ t, a ≤ t → τ t ∉ T} := rfl

/-- `avoidAfter a 0 T` checks only coordinate `a`. -/
lemma avoidAfter_zero (a : ℕ) (T : Set Q) :
    avoidAfter a 0 T = {τ | τ a ∉ T} := by
  ext τ
  simp only [avoidAfter, Nat.add_zero, Set.mem_ofPred_eq]
  constructor
  · intro h; exact h a le_rfl le_rfl
  · intro h t h1 h2; rw [le_antisymm h2 h1]; exact h

/-- One-step decomposition of `avoidAfter a (k + 1) T`. -/
lemma avoidAfter_succ (a k : ℕ) (T : Set Q) :
    avoidAfter a (k + 1) T = {τ | τ a ∉ T} ∩ avoidAfter (a + 1) k T := by
  ext τ
  simp only [avoidAfter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨h a le_rfl (Nat.le_add_right a (k + 1)), fun t ht1 ht2 ↦ ?_⟩
    exact h t (Nat.le_of_succ_le ht1) (by omega)
  · rintro ⟨ha, hrest⟩ t ht1 ht2
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exact ha
    · exact hrest t hlt (by omega)

/-- `avoidAfter a k T` is antitone in the horizon `k`. -/
lemma avoidAfter_antitone (a : ℕ) (T : Set Q) : Antitone (fun k ↦ avoidAfter a k T) := by
  intro k₁ k₂ hk τ hτ t ht1 ht2
  exact hτ t ht1 (ht2.trans (Nat.add_le_add_left hk a))

/-- `avoidFrom a T` is the decreasing intersection of `avoidAfter a k T`. -/
lemma avoidFrom_eq_iInter (a : ℕ) (T : Set Q) :
    avoidFrom a T = ⋂ k : ℕ, avoidAfter a k T := by
  ext τ
  simp only [avoidFrom, avoidAfter, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h k t ht _; exact h t ht
  · intro h t ht
    exact h (t - a) t ht (by omega)

end AvoidanceEvents

section AvoidanceMeasure

variable {Q : Type*} [MeasurableSpace Q] [DiscreteMeasurableSpace Q]

/-- `avoidAfter a k T` is measurable in the product σ-algebra. -/
lemma measurableSet_avoidAfter (a k : ℕ) (T : Set Q) :
    MeasurableSet (avoidAfter a k T) := by
  have heq : avoidAfter a k T =
      ⋂ t ∈ Set.Icc a (a + k), (fun τ : ℕ → Q ↦ τ t) ⁻¹' Tᶜ := by
    ext τ
    simp [avoidAfter, Set.mem_Icc]
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
    (measurable_pi_apply t) MeasurableSet.of_discrete

/-- `avoidFrom a T` is measurable in the product σ-algebra. -/
lemma measurableSet_avoidFrom (a : ℕ) (T : Set Q) :
    MeasurableSet (avoidFrom a T) := by
  have heq : avoidFrom a T = ⋂ t ∈ Set.Ici a, (fun τ : ℕ → Q ↦ τ t) ⁻¹' Tᶜ := by
    ext τ
    simp [avoidFrom]
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
    (measurable_pi_apply t) MeasurableSet.of_discrete

/-- Continuity from above for `avoidFrom` under any finite measure on `ℕ → Q`. -/
lemma measure_avoidFrom_eq_iInf (μ : Measure (ℕ → Q)) [IsFiniteMeasure μ] (a : ℕ) (T : Set Q) :
    μ (avoidFrom a T) = ⨅ k : ℕ, μ (avoidAfter a k T) := by
  rw [avoidFrom_eq_iInter]
  exact (avoidAfter_antitone a T).measure_iInter
    (fun k ↦ (measurableSet_avoidAfter a k T).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩

/-- Under a probability measure, eventual reachability from time `0` has probability `1` iff
infinite-horizon avoidance has probability `0`. -/
lemma prob_reach_eq_one_iff_avoidFrom_eq_zero (μ : Measure (ℕ → Q)) [IsProbabilityMeasure μ]
    (T : Set Q) :
    μ {τ | ∃ t, τ t ∈ T} = 1 ↔ μ (avoidFrom 0 T) = 0 := by
  have hcompl : {τ : ℕ → Q | ∃ t, τ t ∈ T} = (avoidFrom 0 T)ᶜ := by
    ext τ
    simp [avoidFrom]
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_avoidFrom 0 T)]
  constructor
  · intro h
    have hle : μ (avoidFrom 0 T) ≤ 1 := prob_le_one
    have hadd : 1 - μ (avoidFrom 0 T) + μ (avoidFrom 0 T) = 1 := tsub_add_cancel_of_le hle
    rw [h] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  · intro h; simp [h]

end AvoidanceMeasure

section HomogeneousAvoidance

variable {Q : Type*} [MeasurableSpace Q]

/-- Homogeneous prefix extension on a constant state type `Q`. -/
def extendHom (a : ℕ) (x : (i : Iic a) → Q) (y : Q) : (i : Iic (a + 1)) → Q :=
  extendPrefix (X := fun _ ↦ Q) a x y

/-- Evaluating `extendHom` at index `a + 1` returns `y`. -/
@[simp]
lemma extendHom_last (a : ℕ) (x : (i : Iic a) → Q) (y : Q) :
    extendHom a x y ⟨a + 1, mem_Iic.2 le_rfl⟩ = y :=
  extendPrefix_last (X := fun _ ↦ Q) a x y

/-- Evaluating `extendHom` at index `i ≤ a` agrees with `x`. -/
@[simp]
lemma extendHom_of_le (a : ℕ) (x : (i : Iic a) → Q) (y : Q) {i : ℕ} (hi : i ≤ a) :
    extendHom a x y ⟨i, mem_Iic.2 (hi.trans (Nat.le_succ a))⟩ = x ⟨i, mem_Iic.2 hi⟩ :=
  extendPrefix_of_le (X := fun _ ↦ Q) a x y hi

variable [DiscreteMeasurableSpace Q]

/-- Zero-horizon avoidance probability is `1` when the current state is outside `T`. -/
lemma traj_avoidAfter_zero_of_notMem [Countable Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (a : ℕ) (x : (i : Iic a) → Q) {T : Set Q}
    (hx : x ⟨a, mem_Iic.2 le_rfl⟩ ∉ T) :
    Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidAfter a 0 T) = 1 := by
  rw [avoidAfter_zero]
  have h := traj_apply_coord_inter_of_pos (X := fun _ ↦ Q)
    (fun n ↦ Kernel.ofPMF (p n)) a x (i := a) le_rfl (fun q ↦ q ∉ T) hx Set.univ
  simpa using h

/-- Zero-horizon avoidance probability is `0` when the current state lies in `T`. -/
lemma traj_avoidAfter_zero_of_mem [Countable Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (a : ℕ) (x : (i : Iic a) → Q) {T : Set Q}
    (hx : x ⟨a, mem_Iic.2 le_rfl⟩ ∈ T) :
    Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidAfter a 0 T) = 0 := by
  rw [avoidAfter_zero]
  have h := traj_apply_coord_inter_of_neg (X := fun _ ↦ Q)
    (fun n ↦ Kernel.ofPMF (p n)) a x (i := a) le_rfl (fun q ↦ q ∉ T) (not_not.2 hx) Set.univ
  simpa using h

/-- Avoidance probability at any horizon `k` is `0` when the current state lies in `T`. -/
lemma traj_avoidAfter_of_mem [Countable Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (a k : ℕ) (x : (i : Iic a) → Q) {T : Set Q}
    (hx : x ⟨a, mem_Iic.2 le_rfl⟩ ∈ T) :
    Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidAfter a k T) = 0 := by
  have hsub : avoidAfter a k T ⊆ avoidAfter a 0 T := avoidAfter_antitone a T (Nat.zero_le k)
  have hle :=
    measure_mono (μ := Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x) hsub
  rw [traj_avoidAfter_zero_of_mem p a x hx] at hle
  exact le_antisymm hle bot_le

/-- One-step recursive formula for `avoidAfter a (k + 1) T` when the current state is outside
`T`. -/
lemma traj_avoidAfter_succ_of_notMem [Fintype Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (a k : ℕ) (x : (i : Iic a) → Q) {T : Set Q}
    (hx : x ⟨a, mem_Iic.2 le_rfl⟩ ∉ T) :
    Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x
        (avoidAfter a (k + 1) T) =
      ∑ y : Q, p a x y *
        Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) (a + 1) (extendHom a x y)
          (avoidAfter (a + 1) k T) := by
  rw [avoidAfter_succ,
    traj_apply_coord_inter_of_pos (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x le_rfl
      (fun q ↦ q ∉ T) hx (avoidAfter (a + 1) k T)]
  exact traj_ofPMF_apply_eq_sum (X := fun _ ↦ Q) p a x
    (measurableSet_avoidAfter (a + 1) k T)

/-- If `U` is disjoint from `T` and closed under the transition supports from time `a` onward,
then starting in `U` avoids `T` forever with probability `1`. -/
theorem traj_avoidFrom_eq_one_of_invariant [Finite Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (T U : Set Q)
    (hdisj : Disjoint U T) (a : ℕ)
    (hinv : ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ U →
      ∀ y, p n h y ≠ 0 → y ∈ U)
    (x : (i : Iic a) → Q) (hx : x ⟨a, mem_Iic.2 le_rfl⟩ ∈ U) :
    Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidFrom a T) = 1 := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfin : ∀ k : ℕ, ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ U →
      Kernel.traj (X := fun _ ↦ Q) (fun m ↦ Kernel.ofPMF (p m)) n h (avoidAfter n k T) = 1 := by
    intro k
    induction k with
    | zero =>
      intro n _ h hh
      exact traj_avoidAfter_zero_of_notMem p n h (Set.disjoint_left.mp hdisj hh)
    | succ k ih =>
      intro n hn h hh
      rw [traj_avoidAfter_succ_of_notMem p n k h (Set.disjoint_left.mp hdisj hh)]
      have hsum : ∀ y : Q, p n h y *
          Kernel.traj (X := fun _ ↦ Q) (fun m ↦ Kernel.ofPMF (p m)) (n + 1) (extendHom n h y)
            (avoidAfter (n + 1) k T) = p n h y := by
        intro y
        by_cases hy : p n h y = 0
        · simp [hy]
        · have hyU : y ∈ U := hinv n hn h hh y hy
          have h1 := ih (n + 1) (hn.trans (Nat.le_succ n)) (extendHom n h y)
            (by rw [extendHom_last]; exact hyU)
          rw [h1, mul_one]
      simp_rw [hsum]
      exact sum_pmf_eq_one (p n h)
  rw [measure_avoidFrom_eq_iInf]
  simp_rw [hfin _ a le_rfl x hx]
  exact ciInf_const

/-- Submultiplicativity of avoidance probability over concatenated horizons `k₁ + k₂` on an
invariant set `Y`. -/
lemma traj_avoidAfter_add_le [Finite Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (T Y : Set Q) (a : ℕ)
    (hinv : ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ Y →
      ∀ y, p n h y ≠ 0 → y ∈ Y)
    (k₁ k₂ : ℕ) (c : ℝ≥0∞)
    (hbound : ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ Y →
      Kernel.traj (X := fun _ ↦ Q) (fun m ↦ Kernel.ofPMF (p m)) n h (avoidAfter n k₂ T) ≤ c) :
    ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ Y →
      Kernel.traj (X := fun _ ↦ Q) (fun m ↦ Kernel.ofPMF (p m)) n h (avoidAfter n (k₁ + k₂) T) ≤
        Kernel.traj (X := fun _ ↦ Q) (fun m ↦ Kernel.ofPMF (p m)) n h (avoidAfter n k₁ T) * c := by
  let _ : Fintype Q := Fintype.ofFinite Q
  induction k₁ with
  | zero =>
    intro n hn h hh
    simp only [Nat.zero_add]
    by_cases hT : h ⟨n, mem_Iic.2 le_rfl⟩ ∈ T
    · rw [traj_avoidAfter_of_mem p n k₂ h hT]; exact bot_le
    · rw [traj_avoidAfter_zero_of_notMem p n h hT, one_mul]
      exact hbound n hn h hh
  | succ k₁ ih =>
    intro n hn h hh
    by_cases hT : h ⟨n, mem_Iic.2 le_rfl⟩ ∈ T
    · rw [traj_avoidAfter_of_mem p n (k₁ + 1 + k₂) h hT]; exact bot_le
    · have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
      rw [hadd, traj_avoidAfter_succ_of_notMem p n (k₁ + k₂) h hT,
        traj_avoidAfter_succ_of_notMem p n k₁ h hT, Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : p n h y = 0
      · simp [hy]
      · have hyY : y ∈ Y := hinv n hn h hh y hy
        have hih := ih (n + 1) (hn.trans (Nat.le_succ n)) (extendHom n h y)
          (by rw [extendHom_last]; exact hyY)
        rw [mul_assoc]
        gcongr

/-- Geometric decay of avoidance probability and almost-sure reachability under uniform
finite-horizon hitting bounds on an invariant set `Y`. -/
theorem traj_avoidFrom_eq_zero_of_uniform_hit [Finite Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (T Y : Set Q) (a : ℕ)
    (hinv : ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ Y →
      ∀ y, p n h y ≠ 0 → y ∈ Y)
    (K : ℕ) (γ : ℝ≥0∞) (hγ0 : 0 < γ)
    (hbound : ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ Y →
      Kernel.traj (X := fun _ ↦ Q) (fun m ↦ Kernel.ofPMF (p m)) n h (avoidAfter n K T) ≤ 1 - γ)
    (x : (i : Iic a) → Q) (hx : x ⟨a, mem_Iic.2 le_rfl⟩ ∈ Y) :
    Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidFrom a T) = 0 := by
  have hpow : ∀ r : ℕ,
      Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidAfter a (r * K) T) ≤
        (1 - γ) ^ r := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.zero_mul, pow_zero]
      exact prob_le_one
    | succ r ih =>
      have hmul : (r + 1) * K = r * K + K := by ring
      rw [hmul, pow_succ]
      have hstep := traj_avoidAfter_add_le p T Y a hinv (r * K) K (1 - γ) hbound a le_rfl x hx
      exact hstep.trans (by gcongr)
  have hle_pow : ∀ r : ℕ,
      Kernel.traj (X := fun _ ↦ Q) (fun n ↦ Kernel.ofPMF (p n)) a x (avoidFrom a T) ≤
        (1 - γ) ^ r := by
    intro r
    rw [measure_avoidFrom_eq_iInf]
    exact (iInf_le _ (r * K)).trans (hpow r)
  have hlt1 : (1 - γ : ℝ≥0∞) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hγ0.ne'
  have htend : Filter.Tendsto (fun r : ℕ ↦ (1 - γ : ℝ≥0∞) ^ r) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)) bot_le

/-- Double-induction lower bound on avoidance probabilities along a decreasing stratification
`Z 0 ⊇ Z 1 ⊇ ... ⊇ Z M ⊇ T`. -/
theorem traj_avoidFrom_ge_of_stratum [Finite Q]
    (p : (n : ℕ) → ((i : Iic n) → Q) → PMF Q) (T : Set Q) (a M : ℕ)
    (Z : ℕ → Set Q) (hZ0 : Z 0 = Set.univ) (hZanti : Antitone Z) (hTZ : T ⊆ Z M)
    (pmin : ℝ≥0∞) (hpmin_le : pmin ≤ 1)
    (hstep : ∀ m < M, ∀ n ≥ a, ∀ (h : (i : Iic n) → Q),
      h ⟨n, mem_Iic.2 le_rfl⟩ ∈ Z m \ Z (m + 1) →
      (∀ y, p n h y ≠ 0 → y ∉ Z (m + 1)) ∨ (∃ y, y ∉ Z m ∧ pmin ≤ p n h y)) :
    ∀ m ≤ M, ∀ n ≥ a, ∀ (h : (i : Iic n) → Q), h ⟨n, mem_Iic.2 le_rfl⟩ ∉ Z m →
      pmin ^ m ≤
        Kernel.traj (X := fun _ ↦ Q) (fun j ↦ Kernel.ofPMF (p j)) n h (avoidFrom n T) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfin : ∀ m ≤ M, ∀ k : ℕ, ∀ n ≥ a, ∀ (h : (i : Iic n) → Q),
      h ⟨n, mem_Iic.2 le_rfl⟩ ∉ Z m →
      pmin ^ m ≤
        Kernel.traj (X := fun _ ↦ Q) (fun j ↦ Kernel.ofPMF (p j)) n h (avoidAfter n k T) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ h hh
      exfalso
      exact hh (hZ0.symm ▸ Set.mem_univ _)
    | succ m ihm =>
      intro hmM k
      induction k with
      | zero =>
        intro n _ h hh
        have hnotT : h ⟨n, mem_Iic.2 le_rfl⟩ ∉ T := fun hT ↦
          hh (hZanti hmM (hTZ hT))
        rw [traj_avoidAfter_zero_of_notMem p n h hnotT]
        exact pow_le_one' hpmin_le (m + 1)
      | succ k ihk =>
        intro n hn h hh
        by_cases hm : h ⟨n, mem_Iic.2 le_rfl⟩ ∉ Z m
        · have hprev := ihm (Nat.le_of_succ_le hmM) (k + 1) n hn h hm
          have hpow_le : pmin ^ (m + 1) ≤ pmin ^ m := by
            rw [pow_succ]
            exact mul_le_of_le_one_right bot_le hpmin_le
          exact hpow_le.trans hprev
        · push Not at hm
          have hnotT : h ⟨n, mem_Iic.2 le_rfl⟩ ∉ T := fun hT ↦
            hh (hZanti hmM (hTZ hT))
          rw [traj_avoidAfter_succ_of_notMem p n k h hnotT]
          rcases hstep m hmM n hn h ⟨hm, hh⟩ with hstay | ⟨y₀, hy₀, hpy₀⟩
          · calc
              pmin ^ (m + 1) = (∑ y : Q, p n h y) * pmin ^ (m + 1) := by
                rw [sum_pmf_eq_one, one_mul]
              _ = ∑ y : Q, p n h y * pmin ^ (m + 1) := Finset.sum_mul ..
              _ ≤ ∑ y : Q, p n h y *
                    Kernel.traj (X := fun _ ↦ Q) (fun j ↦ Kernel.ofPMF (p j))
                      (n + 1) (extendHom n h y) (avoidAfter (n + 1) k T) := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                by_cases hy : p n h y = 0
                · simp [hy]
                · have hih := ihk (n + 1) (hn.trans (Nat.le_succ n)) (extendHom n h y)
                    (by rw [extendHom_last]; exact hstay y hy)
                  gcongr
          · have hrec := ihm (Nat.le_of_succ_le hmM) k (n + 1) (hn.trans (Nat.le_succ n))
              (extendHom n h y₀) (by rw [extendHom_last]; exact hy₀)
            calc
              pmin ^ (m + 1) = pmin * pmin ^ m := by rw [pow_succ, mul_comm]
              _ ≤ p n h y₀ *
                    Kernel.traj (X := fun _ ↦ Q) (fun j ↦ Kernel.ofPMF (p j))
                      (n + 1) (extendHom n h y₀) (avoidAfter (n + 1) k T) := by
                gcongr
              _ ≤ ∑ y : Q, p n h y *
                    Kernel.traj (X := fun _ ↦ Q) (fun j ↦ Kernel.ofPMF (p j))
                      (n + 1) (extendHom n h y) (avoidAfter (n + 1) k T) :=
                Finset.single_le_sum
                  (f := fun y : Q ↦ p n h y *
                    Kernel.traj (X := fun _ ↦ Q) (fun j ↦ Kernel.ofPMF (p j))
                      (n + 1) (extendHom n h y) (avoidAfter (n + 1) k T))
                  (fun _ _ ↦ bot_le) (Finset.mem_univ y₀)
  intro m hmM n hn h hh
  rw [measure_avoidFrom_eq_iInf]
  exact le_iInf fun k ↦ hfin m hmM k n hn h hh

end HomogeneousAvoidance

end Papers.arxiv_2204_01584
