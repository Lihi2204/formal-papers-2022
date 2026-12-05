module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Geometric Approach For
   Majorizing Measures", arXiv:2208.03398, https://arxiv.org/abs/2208.03398. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import PaperLib.Analysis.GromovHyperbolicDomains.GeodesicGeometry
public import PaperLib.Analysis.Convex.AtomicGauge
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shared Definitions for *Geometric Approach For Majorizing Measures*

This module defines the paper-level geometric notions used across the formalization of
Shih-Yu Chang, *Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`,
`GeometricApproach_GC_v2.tex`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `IsCompactPolyhedron`: compact (not necessarily convex) polyhedra in `EuclideanSpace ℝ (Fin n)`
  defined as finite unions of compact convex polyhedra (`TauCeti.IsConvexPolyhedron`).
- `volRatio`: the volume ratio `Vol_n(conv T) / Vol_n(T)` between a set and its convex hull.
- `circumBallVol` and `betaRatio`: the circumscribed Euclidean ball volume (using
  `Metric.minBallRadius`) and the circumscribed volume ratio `β_D = Vol_n(S_D) / Vol_n(D)`.
- `minkowskiSumPow` and `minkowskiAvg`: the `k`-fold Minkowski sum and Minkowski average
  `A(k) = (1 / k) • (A + ⋯ + A)`.
- `IsVolumePreservingLinear`: linear equivalences of `EuclideanSpace ℝ (Fin n)` preserving
  Lebesgue measure, plus compactness of convex hulls (`isCompact_convexHull_euclidean`).

## Source correspondence

- `\label{sec:Polyhedra Case}` (`GeometricApproach_GC_v2.tex:164-204`): polyhedral setup.
- `\label{eq:gamma vol ratio circum}` (`GeometricApproach_GC_v2.tex:220-222`): `betaRatio`.
- `GeometricApproach_GC_v2.tex:258-262`: `minkowskiAvg` (`A(k)`).
- `\label{def:gamma 2}` and covering numbers (`GeometricApproach_GC_v2.tex:124-134, 325-333`):
  reused directly from `PaperLib.Probability.GenericChaining.GammaAlpha`
  (`ProbabilityTheory.ennrealGammaAlpha`, `ProbabilityTheory.gammaAlpha`,
  `ProbabilityTheory.ennrealGamma2`, `ProbabilityTheory.gamma2`) and
  `Mathlib.Topology.MetricSpace.CoveringNumbers` (`Metric.coveringNumber`,
  `Metric.externalCoveringNumber`).

## Mathematical notes

All definitions in this module are well-posed; see `README.md#formalization-notes` for
theorem-level adjustments and counterexamples.
-/

open scoped Pointwise NNReal ENNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2208_03398

public section

/-- A compact (not necessarily convex) polyhedron in `ℝ^n` is a finite union of compact
convex polyhedra (`TauCeti.IsConvexPolyhedron`). -/
def IsCompactPolyhedron {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, TauCeti.IsConvexPolyhedron (P i) ∧ IsCompact (P i)) ∧ T = ⋃ i, P i

lemma isCompactPolyhedron_def {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompactPolyhedron T =
      ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin n))),
        (∀ i, TauCeti.IsConvexPolyhedron (P i) ∧ IsCompact (P i)) ∧ T = ⋃ i, P i := by
  rfl

theorem isCompactPolyhedron_iff {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompactPolyhedron T ↔
      ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin n))),
        (∀ i, TauCeti.IsConvexPolyhedron (P i) ∧ IsCompact (P i)) ∧ T = ⋃ i, P i := by
  rfl

theorem IsCompactPolyhedron.isCompact {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : IsCompactPolyhedron T) : IsCompact T := by
  rcases hT with ⟨m, P, hP, rfl⟩
  exact isCompact_iUnion (fun i ↦ (hP i).2)

/-- The volume ratio `R(T) = Vol_n(conv T) / Vol_n(T)` in `ℝ^n`. -/
noncomputable def volRatio {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  volume.real (convexHull ℝ T) / volume.real T

lemma volRatio_def {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n))) :
    volRatio T = volume.real (convexHull ℝ T) / volume.real T := by
  rfl

/-- The volume of the minimal circumscribed Euclidean closed ball `S_D` of `D ⊆ ℝ^n`,
whose radius is `Metric.minBallRadius D`. -/
noncomputable def circumBallVol {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Metric.minBallRadius D))

lemma circumBallVol_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) :
    circumBallVol D =
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Metric.minBallRadius D)) := by
  rfl

/-- The circumscribed-ball volume ratio `β_D = Vol_n(S_D) / Vol_n(D)`. -/
noncomputable def betaRatio {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  circumBallVol D / volume.real D

lemma betaRatio_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) :
    betaRatio D = circumBallVol D / volume.real D := by
  rfl

/-- A linear equivalence of `ℝ^n` that preserves Lebesgue volume. -/
def IsVolumePreservingLinear {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin n)), volume (ρ '' s) = volume s

lemma isVolumePreservingLinear_def {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsVolumePreservingLinear ρ =
      ∀ s : Set (EuclideanSpace ℝ (Fin n)), volume (ρ '' s) = volume s := by
  rfl

theorem isVolumePreservingLinear_iff {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)} :
    IsVolumePreservingLinear ρ ↔
      ∀ s : Set (EuclideanSpace ℝ (Fin n)), volume (ρ '' s) = volume s := by
  rfl

@[simp]
theorem isVolumePreservingLinear_refl (n : ℕ) :
    IsVolumePreservingLinear (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [isVolumePreservingLinear_iff]
  intro s
  congr 1
  ext x
  simp

/-- The `k`-fold Minkowski sum `A + A + ⋯ + A` (`k` summands, `{0}` for `k = 0`). -/
def minkowskiSumPow {E : Type*} [AddCommMonoid E] (A : Set E) : ℕ → Set E
  | 0 => {0}
  | k + 1 => minkowskiSumPow A k + A

@[simp]
lemma minkowskiSumPow_zero {E : Type*} [AddCommMonoid E] (A : Set E) :
    minkowskiSumPow A 0 = {0} := by
  rfl

@[simp]
lemma minkowskiSumPow_succ {E : Type*} [AddCommMonoid E] (A : Set E) (k : ℕ) :
    minkowskiSumPow A (k + 1) = minkowskiSumPow A k + A := by
  rfl

theorem minkowskiSumPow_one {E : Type*} [AddCommMonoid E] (A : Set E) :
    minkowskiSumPow A 1 = A := by
  simp [minkowskiSumPow]

/-- The `k`-th Minkowski average `A(k) = (1 / k) • (A + ⋯ + A)` (`k` summands). -/
noncomputable def minkowskiAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Set E) (k : ℕ) : Set E :=
  ((k : ℝ)⁻¹) • minkowskiSumPow A k

lemma minkowskiAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (A : Set E) (k : ℕ) :
    minkowskiAvg A k = ((k : ℝ)⁻¹) • minkowskiSumPow A k := by
  rfl

@[simp]
theorem minkowskiAvg_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (A : Set E) :
    minkowskiAvg A 1 = A := by
  simp [minkowskiAvg]

theorem minkowskiAvg_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) {k : ℕ} (hk : 1 ≤ k) :
    minkowskiAvg A (k + 1) =
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) • minkowskiAvg A k +
        (1 / ((k + 1 : ℕ) : ℝ)) • A := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [minkowskiAvg, minkowskiSumPow_succ, smul_add, minkowskiAvg, smul_smul]
  have h1 : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (k : ℝ)⁻¹ = (((k + 1 : ℕ) : ℝ))⁻¹ := by
    field_simp [hk0]
  rw [h1, one_div]

theorem mem_minkowskiSumPow_iff {E : Type*} [AddCommMonoid E] {A : Set E} {k : ℕ} {x : E} :
    x ∈ minkowskiSumPow A k ↔ ∃ f : Fin k → E, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  induction k generalizing x with
  | zero =>
    simp only [minkowskiSumPow_zero, mem_singleton_iff, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · intro hx
      exact ⟨Fin.elim0, fun i ↦ i.elim0, hx.symm⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  | succ k ih =>
    rw [minkowskiSumPow_succ, mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rcases (ih.mp hy) with ⟨f, hf, rfl⟩
      refine ⟨Fin.snoc f z, fun i ↦ ?_, by rw [Fin.sum_univ_castSucc]; simp⟩
      refine Fin.lastCases ?_ ?_ i
      · simpa using hz
      · intro j
        simpa using hf j
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ i : Fin k, f i.castSucc, ih.mpr ⟨fun i ↦ f i.castSucc, fun i ↦ hf _, rfl⟩,
        f (Fin.last k), hf _, ?_⟩
      rw [Fin.sum_univ_castSucc]

theorem minkowskiAvg_subset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) {k : ℕ} (hk : 1 ≤ k) :
    minkowskiAvg A k ⊆ convexHull ℝ A := by
  rintro x ⟨y, hy, rfl⟩
  rcases mem_minkowskiSumPow_iff.mp hy with ⟨f, hf, rfl⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum : ∑ _i : Fin k, ((k : ℝ)⁻¹) = 1 := by
    simp [hk_pos.ne']
  have hmem : (Finset.univ : Finset (Fin k)).centerMass (fun _ ↦ (k : ℝ)⁻¹) f ∈
      convexHull ℝ A := by
    refine Convex.centerMass_mem (convex_convexHull ℝ A) (fun _ _ ↦ by positivity) ?_ ?_
    · rw [hsum]; exact zero_lt_one
    · intro i _
      exact subset_convexHull ℝ A (hf i)
  simpa [Finset.centerMass, hsum, Finset.smul_sum] using hmem

/-- If `A(k_h) = conv(A)` for some `k_h ≥ 1`, then `A(k_h + m) = conv(A)` for every `m : ℕ`. -/
theorem minkowskiAvg_add_eq_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {k : ℕ} (hk : 1 ≤ k) (hkh : minkowskiAvg A k = convexHull ℝ A) :
    ∀ m : ℕ, minkowskiAvg A (k + m) = convexHull ℝ A := by
  intro m
  induction m with
  | zero => simpa using hkh
  | succ m ih =>
    have hkm : 1 ≤ k + m := Nat.le_add_right_of_le hk
    apply Set.Subset.antisymm
    · exact minkowskiAvg_subset_convexHull A (Nat.le_succ_of_le hkm)
    · intro x hx
      set N : ℕ := k + m
      rw [← ih] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases mem_minkowskiSumPow_iff.mp hy with ⟨f, hf, rfl⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hkm
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      let i0 : Fin N := ⟨0, hkm⟩
      let w : Fin N → ℝ := fun i ↦ if i = i0 then (1 : ℝ) / ((N : ℝ) ^ 2)
        else ((N : ℝ) + 1) / ((N : ℝ) ^ 2)
      have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w i := by
        intro i _
        dsimp [w]
        split_ifs <;> positivity
      have hw_sum : ∑ i : Fin N, w i = 1 := by
        have hcard : (Finset.univ.erase i0).card = N - 1 := by
          simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have h1 : w i0 = (1 : ℝ) / ((N : ℝ) ^ 2) := by simp [w]
        have h2 : ∑ i ∈ Finset.univ.erase i0, w i =
            ((N - 1 : ℕ) : ℝ) * (((N : ℝ) + 1) / ((N : ℝ) ^ 2)) := by
          have hcongr : ∑ i ∈ Finset.univ.erase i0, w i =
              ∑ _i ∈ Finset.univ.erase i0, (((N : ℝ) + 1) / ((N : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl (fun i hi ↦ ?_)
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            simp [w, hne]
          rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
        rw [h1, h2, Nat.cast_sub hkm, Nat.cast_one]
        field_simp [hN_pos.ne']
        ring
      have hy'_mem : ∑ i : Fin N, w i • f i ∈ convexHull ℝ A := by
        have hcm : (Finset.univ : Finset (Fin N)).centerMass w f ∈ convexHull ℝ A := by
          refine Convex.centerMass_mem (convex_convexHull ℝ A) hw_nonneg ?_ ?_
          · rw [hw_sum]; exact zero_lt_one
          · intro i _
            exact subset_convexHull ℝ A (hf i)
        simpa [Finset.centerMass, hw_sum] using hcm
      rw [← ih] at hy'_mem
      have hsucc : k + (m + 1) = N + 1 := by omega
      rw [hsucc, minkowskiAvg_succ_eq A hkm]
      refine ⟨((N : ℝ) / ((N + 1 : ℕ) : ℝ)) • (∑ i : Fin N, w i • f i),
        smul_mem_smul_set hy'_mem,
        (1 / ((N + 1 : ℕ) : ℝ)) • f i0,
        smul_mem_smul_set (hf i0), ?_⟩
      change ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) • (∑ i : Fin N, w i • f i) +
        (1 / ((N + 1 : ℕ) : ℝ)) • f i0 = ((N : ℝ)⁻¹) • (∑ i : Fin N, f i)
      rw [Finset.smul_sum, Finset.smul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hterm0 :
          ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) • (w i0 • f i0) +
            (1 / ((N + 1 : ℕ) : ℝ)) • f i0 = ((N : ℝ)⁻¹) • f i0 := by
        rw [smul_smul, ← add_smul]
        congr 1
        simp only [w, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        field_simp [hN_pos.ne', hN1_pos.ne']
        ring
      rw [add_right_comm, hterm0]
      congr 1
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      rw [smul_smul]
      congr 1
      simp only [w, hne, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp [hN_pos.ne', hN1_pos.ne']

theorem isCompact_minkowskiSumPow {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {A : Set E} (hA : IsCompact A) (k : ℕ) :
    IsCompact (minkowskiSumPow A k) := by
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih => exact ih.add hA

theorem isCompact_minkowskiAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : IsCompact A) (k : ℕ) :
    IsCompact (minkowskiAvg A k) :=
  (isCompact_minkowskiSumPow hA k).smul ((k : ℝ)⁻¹)

theorem interior_nonempty_minkowskiAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : (interior A).Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    (interior (minkowskiAvg A k)).Nonempty := by
  rcases hA with ⟨x, hx⟩
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx) with ⟨r, hr, hball⟩
  have hsub : ball x r ⊆ A := hball.trans interior_subset
  refine ⟨x, mem_interior.mpr ⟨ball x r, ?_, isOpen_ball, mem_ball_self hr⟩⟩
  intro y hy
  have hyA : y ∈ A := hsub hy
  have hmem_sum : (k : ℝ) • y ∈ minkowskiSumPow A k := by
    rw [mem_minkowskiSumPow_iff]
    refine ⟨fun _ ↦ y, fun _ ↦ hyA, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  refine ⟨(k : ℝ) • y, hmem_sum, ?_⟩
  change ((k : ℝ)⁻¹) • ((k : ℝ) • y) = y
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [smul_smul, inv_mul_cancel₀ hk0, one_smul]

theorem isCompact_convexHull_euclidean {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : IsCompact T) : IsCompact (convexHull ℝ T) :=
  Convex.isCompact_convexHull_of_isCompact hT

theorem volume_real_pos_of_interior_nonempty {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_comp : IsCompact T) (hT_int : (interior T).Nonempty) :
    0 < volume.real T := by
  have hpos : 0 < volume T :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hT_int) (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hT_comp.measure_lt_top.ne

theorem exists_circumscribed_closedBall {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_comp : IsCompact D) (hD_ne : D.Nonempty) :
    ∃ c : EuclideanSpace ℝ (Fin n), D ⊆ closedBall c (Metric.minBallRadius D) := by
  rcases hD_ne with ⟨x₀, hx₀⟩
  have hD_bdd : Bornology.IsBounded D := hD_comp.isBounded
  have hex : ∀ k : ℕ, ∃ c : EuclideanSpace ℝ (Fin n),
      D ⊆ closedBall c (Metric.minBallRadius D + 1 / ((k : ℝ) + 1)) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rcases Metric.exists_isApproxCenter hD_bdd hε with ⟨c, hc⟩
    exact ⟨c, hc.2⟩
  choose c hc using hex
  have hmem_ball : ∀ k : ℕ, c k ∈ closedBall x₀ (Metric.minBallRadius D + 1) := by
    intro k
    have hdist : dist x₀ (c k) ≤ Metric.minBallRadius D + 1 / ((k : ℝ) + 1) := hc k hx₀
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    rw [mem_closedBall, dist_comm]
    linarith
  have hcomp_ball : IsCompact (closedBall x₀ (Metric.minBallRadius D + 1)) :=
    isCompact_closedBall _ _
  rcases hcomp_ball.tendsto_subseq hmem_ball with ⟨c₀, _, φ, hφ_mono, hφ_lim⟩
  refine ⟨c₀, fun x hx ↦ ?_⟩
  rw [mem_closedBall]
  have hle_seq : ∀ k : ℕ, dist x (c (φ k)) ≤ Metric.minBallRadius D + 1 / ((φ k : ℝ) + 1) :=
    fun k ↦ hc (φ k) hx
  have hlim_lhs : Filter.Tendsto (fun k ↦ dist x (c (φ k))) Filter.atTop (nhds (dist x c₀)) :=
    Filter.Tendsto.dist tendsto_const_nhds hφ_lim
  have hlim_inv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ Metric.minBallRadius D + 1 / ((φ k : ℝ) + 1))
      Filter.atTop (nhds (Metric.minBallRadius D + 0)) :=
    tendsto_const_nhds.add hlim_inv
  rw [add_zero] at hlim_rhs
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hle_seq)

theorem volume_real_le_circumBallVol {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_comp : IsCompact D) (hD_ne : D.Nonempty) :
    volume.real D ≤ circumBallVol D := by
  rcases exists_circumscribed_closedBall hD_comp hD_ne with ⟨c, hc⟩
  rw [circumBallVol]
  have hvol_eq : volume (closedBall c (Metric.minBallRadius D)) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Metric.minBallRadius D)) :=
    Measure.addHaar_closedBall_center volume c (Metric.minBallRadius D)
  have hfin : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Metric.minBallRadius D)) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  rw [Measure.real, Measure.real]
  exact ENNReal.toReal_mono hfin (hvol_eq ▸ measure_mono hc)

theorem one_le_betaRatio {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_comp : IsCompact D) (hD_int : (interior D).Nonempty) :
    1 ≤ betaRatio D := by
  have hpos : 0 < volume.real D := volume_real_pos_of_interior_nonempty hD_comp hD_int
  have hne : D.Nonempty := hD_int.mono interior_subset
  rw [betaRatio, one_le_div hpos]
  exact volume_real_le_circumBallVol hD_comp hne

theorem betaRatio_mul_volume_real {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_comp : IsCompact D) (hD_int : (interior D).Nonempty) :
    betaRatio D * volume.real D = circumBallVol D := by
  have hpos : 0 < volume.real D := volume_real_pos_of_interior_nonempty hD_comp hD_int
  rw [betaRatio, div_mul_cancel₀ _ hpos.ne']

theorem minBallRadius_closedBall {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.minBallRadius (closedBall c r) = r := by
  apply le_antisymm
  · exact Metric.minBallRadius_le_of_subset_closedBall hr Subset.rfl
  · have hne : (closedBall c r).Nonempty := ⟨c, mem_closedBall_self hr⟩
    have hbdd : Bornology.IsBounded (closedBall c r) := isBounded_closedBall
    have hhalf := Metric.half_diam_le_minBallRadius hne hbdd
    have hdiam : 2 * r ≤ diam (closedBall c r) := by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀ : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin n, ‖e₀ i‖ ^ 2 = (1 : ℝ) := by
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [e₀]
          · intro b _ hb
            simp [e₀, hb]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hsum, Real.sqrt_one]
      have hp : c + r • e₀ ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr,
          he₀, mul_one]
      have hm : c - r • e₀ ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hr, he₀, mul_one]
      have hdist : dist (c + r • e₀) (c - r • e₀) = 2 * r := by
        rw [dist_eq_norm]
        have hsub : (c + r • e₀) - (c - r • e₀) = (2 * r) • e₀ := by
          rw [two_mul, add_smul]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
      calc
        2 * r = dist (c + r • e₀) (c - r • e₀) := hdist.symm
        _ ≤ diam (closedBall c r) := Metric.dist_le_diam_of_mem hbdd hp hm
    linarith

theorem betaRatio_closedBall {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    betaRatio (closedBall c r) = 1 := by
  rw [betaRatio, circumBallVol, minBallRadius_closedBall hn c hr.le]
  have hvol_eq : volume (closedBall c r) = volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    Measure.addHaar_closedBall_center volume c r
  have hpos : 0 < volume.real (closedBall c r) := by
    refine volume_real_pos_of_interior_nonempty (isCompact_closedBall c r) ?_
    exact ⟨c, mem_interior.mpr ⟨ball c r, ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩⟩
  rw [Measure.real, ← hvol_eq, ← Measure.real, div_self hpos.ne']

end

end Papers.arxiv_2208_03398
