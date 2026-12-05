module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Regular Level Curves and Filled-Hull Decomposition

This file supplies the planar topological and differential-geometric infrastructure used in the
monotone rearrangement proof for hyperbolic Hardy and Bergman superlevel sets:

1. **Janiszewski filled-hull union identity**: the filled hull of a finite union of pairwise
   disjoint compact subsets of `ℂ` equals the union of their individual filled hulls
   (`filledHull_biUnion_subset_biUnion_filledHull`, `filledHull_biUnion_eq_biUnion_filledHull`).
2. **Unit-speed simple closed curve integrals**: for a `C¹` periodic simple closed curve
   parametrized by arclength on `[0, T]`, integration against the 1-dimensional Euclidean Hausdorff
   measure `μHE[1]` over the trace coincides with integration over `[0, T]`
   (`setLIntegral_image_eq_setLIntegral_Icc_of_unit_speed`,
   `setIntegral_image_eq_intervalIntegral_of_unit_speed`).
3. **Smooth 2D regular level-set decomposition**: any compact regular level set of a smooth real
   function on an open subset of `ℂ` (in particular, globally on `ℂ`) decomposes into finitely many
   pairwise disjoint smooth Jordan curves parametrized by arclength, oriented with outward normal
   `-I * γ'(s) = -∇w / ‖∇w‖`, and summing the arc-length parameter integrals gives the `μHE[1]`
   integral over the level set (`exists_regularLevel_curvesOn`, `exists_regularLevel_curves`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `filledHull_union_eq_of_isCompact_disjoint`, `filledHull_biUnion_subset_biUnion_filledHull`,
  `filledHull_biUnion_eq_biUnion_filledHull`, and `filledHull_iUnion_eq_iUnion_filledHull`:
  Janiszewski filled-hull union lemmas for pairwise disjoint compact sets in `ℂ`.
* `setLIntegral_image_eq_setLIntegral_Icc_of_unit_speed`,
  `integrableOn_image_iff_intervalIntegrable_of_unit_speed`,
  `setIntegral_image_eq_intervalIntegral_of_unit_speed`, and
  `integrableOn_image_of_continuousOn_of_unit_speed`: Hausdorff-to-parameter integral identities
  for unit-speed `C¹` simple closed curves.
* `exists_regularLevel_curvesOn` and `exists_regularLevel_curves`: decomposition of a compact
  regular level set in `ℂ` into finitely many disjoint unit-speed smooth simple closed curves.

## Source correspondence

* `main.tex` (`arXiv:2203.12349`), Section 2 (`\label{monotone}`,
  regular level-set boundary curves and hyperbolic domain decomposition).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Real

namespace Papers.arxiv_2203_12349

/-! ### 1. Janiszewski Filled-Hull Union Lemma -/

private lemma not_isBounded_compl_closedBall (c : ℂ) (r : ℝ) :
    ¬Bornology.IsBounded (Metric.closedBall c r)ᶜ := by
  intro hb
  exact NormedSpace.unbounded_univ ℝ ℂ
    ((Metric.isBounded_closedBall.union hb).subset (by rw [Set.union_compl_self]))

private lemma filledHull_union_subset_of_isPreconnected_inter {K₁ K₂ : Set ℂ}
    (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂)
    (hK₁b : Bornology.IsBounded K₁) (hK₂b : Bornology.IsBounded K₂)
    (hinter : IsPreconnected (K₁ ∩ K₂)) :
    TauCeti.filledHull (K₁ ∪ K₂) ⊆ TauCeti.filledHull K₁ ∪ TauCeti.filledHull K₂ := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  obtain ⟨R₁, hR₁⟩ := hK₁b.subset_closedBall (0 : ℂ)
  obtain ⟨R₂, hR₂⟩ := hK₂b.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₁ R₂
  have hK₁R : K₁ ⊆ closedBall (0 : ℂ) R :=
    hR₁.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hK₂R : K₂ ⊆ closedBall (0 : ℂ) R :=
    hR₂.trans (closedBall_subset_closedBall (le_max_right _ _))
  have hK₁₂R : K₁ ∪ K₂ ⊆ closedBall (0 : ℂ) R := union_subset hK₁R hK₂R
  let p : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hp_norm : R < ‖p‖ := by
    have hnn : 0 ≤ max R 0 + 1 := by positivity
    dsimp [p]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    linarith [le_max_left R 0]
  have hp_ext : p ∈ (closedBall (0 : ℂ) R)ᶜ := by
    simpa [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hp_norm
  have hp_notMem : ∀ K : Set ℂ, K ⊆ closedBall (0 : ℂ) R → p ∉ TauCeti.filledHull K := by
    intro K hKR hpK
    have hconn : IsPreconnected (closedBall (0 : ℂ) R)ᶜ :=
      (TauCeti.isPathConnected_compl_closedBall hrank (0 : ℂ) R).isConnected.isPreconnected
    have hsub : (closedBall (0 : ℂ) R)ᶜ ⊆ connectedComponentIn Kᶜ p :=
      hconn.subset_connectedComponentIn hp_ext (compl_subset_compl.mpr hKR)
    exact not_isBounded_compl_closedBall (0 : ℂ) R
      ((TauCeti.mem_filledHull_iff.mp hpK).subset hsub)
  have hp₁ : p ∉ TauCeti.filledHull K₁ := hp_notMem K₁ hK₁R
  have hp₂ : p ∉ TauCeti.filledHull K₂ := hp_notMem K₂ hK₂R
  have hp₁₂ : p ∉ TauCeti.filledHull (K₁ ∪ K₂) := hp_notMem (K₁ ∪ K₂) hK₁₂R
  intro z hz
  by_contra hz_not
  have hz₁ : z ∉ TauCeti.filledHull K₁ := fun h ↦ hz_not (Or.inl h)
  have hz₂ : z ∉ TauCeti.filledHull K₂ := fun h ↦ hz_not (Or.inr h)
  have hcomp₁ : z ∈ connectedComponentIn K₁ᶜ p := by
    by_contra hnot
    rcases TauCeti.mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn
        hrank hK₁b hnot with h | h
    · exact hp₁ h
    · exact hz₁ h
  have hcomp₂ : z ∈ connectedComponentIn K₂ᶜ p := by
    by_contra hnot
    rcases TauCeti.mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn
        hrank hK₂b hnot with h | h
    · exact hp₂ h
    · exact hz₂ h
  have hcomp₁₂ : z ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ p :=
    TauCeti.janiszewski hK₁c hK₂c hK₁b hK₂b hinter hcomp₁ hcomp₂
  have hmem_iff := TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn
    (K := K₁ ∪ K₂) hcomp₁₂
  exact hp₁₂ (hmem_iff.mp hz)

/-- The filled hull of the union of two disjoint compact subsets of `ℂ` equals the union of their
filled hulls. -/
theorem filledHull_union_eq_of_isCompact_disjoint {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    TauCeti.filledHull (K₁ ∪ K₂) = TauCeti.filledHull K₁ ∪ TauCeti.filledHull K₂ := by
  refine Subset.antisymm ?_ (union_subset
    (TauCeti.filledHull_mono subset_union_left)
    (TauCeti.filledHull_mono subset_union_right))
  refine filledHull_union_subset_of_isPreconnected_inter hK₁.isClosed hK₂.isClosed
    hK₁.isBounded hK₂.isBounded ?_
  rw [hdisj.inter_eq]
  exact isPreconnected_empty

/-- **Janiszewski filled-hull union lemma**: the filled hull of a finite union of pairwise
disjoint compact subsets of `ℂ` is contained in the union of their individual filled hulls. -/
theorem filledHull_biUnion_subset_biUnion_filledHull {ι : Type*} (S : Finset ι)
    {C : ι → Set ℂ} (hdisj : (S : Set ι).PairwiseDisjoint C)
    (hc : ∀ i ∈ S, IsCompact (C i)) :
    TauCeti.filledHull (⋃ i ∈ S, C i) ⊆ ⋃ i ∈ S, TauCeti.filledHull (C i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, TauCeti.filledHull_empty,
      Subset.rfl]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint C :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hc_s : ∀ i ∈ s, IsCompact (C i) := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have ih' := ih hdisj_s hc_s
    have hK₁ : IsCompact (C a) := hc a (Finset.mem_insert_self a s)
    have hK₂ : IsCompact (⋃ i ∈ s, C i) := s.isCompact_biUnion hc_s
    have hdisj_a : Disjoint (C a) (⋃ i ∈ s, C i) := by
      refine disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
      refine hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) ?_
      rintro rfl
      exact ha hi
    rw [Finset.set_biUnion_insert,
      filledHull_union_eq_of_isCompact_disjoint hK₁ hK₂ hdisj_a]
    refine union_subset ?_ (ih'.trans ?_)
    · exact subset_biUnion_of_mem (u := fun i ↦ TauCeti.filledHull (C i))
        (Finset.mem_insert_self a s)
    · exact biUnion_mono (Finset.subset_insert a s) fun _ _ ↦ Subset.rfl

/-- The filled hull of a finite union of pairwise disjoint compact subsets of `ℂ` equals the union
of their individual filled hulls. -/
theorem filledHull_biUnion_eq_biUnion_filledHull {ι : Type*} (S : Finset ι)
    {C : ι → Set ℂ} (hdisj : (S : Set ι).PairwiseDisjoint C)
    (hc : ∀ i ∈ S, IsCompact (C i)) :
    TauCeti.filledHull (⋃ i ∈ S, C i) = ⋃ i ∈ S, TauCeti.filledHull (C i) := by
  refine Subset.antisymm (filledHull_biUnion_subset_biUnion_filledHull S hdisj hc) ?_
  exact iUnion₂_subset fun i hi ↦
    TauCeti.filledHull_mono (subset_biUnion_of_mem (u := C) hi)

/-- Finite-indexed version of `filledHull_biUnion_eq_biUnion_filledHull`. -/
theorem filledHull_iUnion_eq_iUnion_filledHull {ι : Type*} [Finite ι] {C : ι → Set ℂ}
    (hdisj : Pairwise (Disjoint on C)) (hc : ∀ i, IsCompact (C i)) :
    TauCeti.filledHull (⋃ i, C i) = ⋃ i, TauCeti.filledHull (C i) := by
  cases nonempty_fintype ι
  have h := filledHull_biUnion_eq_biUnion_filledHull Finset.univ (C := C)
    (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hc i)
  simpa only [Finset.mem_univ, iUnion_true] using h

/-! ### 2. Unit-Speed Periodic Simple Closed Curve Integrals -/

private lemma image_Ico_eq_image_uIcc_of_closed {α : Type*} {T : ℝ} (hT : 0 < T)
    {γ : ℝ → α} (hclosed : γ 0 = γ T) :
    γ '' Ico 0 T = γ '' uIcc 0 T := by
  rw [uIcc_of_le hT.le]
  refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.2.lt_or_eq with hlt | rfl
  · exact ⟨s, ⟨hs.1, hlt⟩, rfl⟩
  · exact ⟨0, left_mem_Ico.mpr hT, hclosed⟩

private lemma injective_fderiv_of_unit_speed {γ : ℝ → ℂ} {s : ℝ} (hs : ‖deriv γ s‖ = 1) :
    Function.Injective (fderiv ℝ γ s) := by
  have hne : deriv γ s ≠ 0 := by
    rw [← norm_ne_zero_iff, hs]
    exact one_ne_zero
  intro u v huv
  have heval (x : ℝ) : fderiv ℝ γ s x = x • deriv γ s := by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  rw [heval u, heval v] at huv
  exact smul_left_injective ℝ hne huv

private lemma normDet_fderiv_eq_one_of_unit_speed {γ : ℝ → ℂ} {s : ℝ} (hs : ‖deriv γ s‖ = 1) :
    (fderiv ℝ γ s).normDet = 1 := by
  rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe,
    fderiv_apply_one_eq_deriv, hs]

/-- For a `C¹` periodic simple closed curve `γ : ℝ → ℂ` parametrized by arclength on `[0, T]`
(`0 < T`), integration of any weight `ρ : ℂ → ℝ≥0∞` over the trace `γ '' uIcc 0 T` with respect to
the 1-dimensional Euclidean Hausdorff measure `μHE[1]` equals the Lebesgue integral over
`Set.Icc 0 T`. -/
theorem setLIntegral_image_eq_setLIntegral_Icc_of_unit_speed {T : ℝ} (hT : 0 < T)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ T) (hinj : InjOn γ (Ico 0 T))
    (hspeed : ∀ s ∈ Icc 0 T, ‖deriv γ s‖ = 1) (ρ : ℂ → ℝ≥0∞) :
    ∫⁻ z in γ '' uIcc 0 T, ρ z ∂μHE[1] = ∫⁻ s in Icc 0 T, ρ (γ s) := by
  have himg := image_Ico_eq_image_uIcc_of_closed hT hclosed
  have hdiff : ∀ s ∈ Ico 0 T, DifferentiableAt ℝ γ s := fun s _ ↦ hγ.differentiable (by simp) s
  have hinj_fd : ∀ s ∈ Ico 0 T, Function.Injective (fderiv ℝ γ s) := fun s hs ↦
    injective_fderiv_of_unit_speed (hspeed s (Ico_subset_Icc_self hs))
  rw [← himg]
  have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    measurableSet_Ico hdiff hinj_fd hinj ρ
  rw [Module.finrank_self] at harea
  rw [harea]
  have hcongr : ∫⁻ s in Ico 0 T, ENNReal.ofReal (fderiv ℝ γ s).normDet * ρ (γ s) =
      ∫⁻ s in Ico 0 T, ρ (γ s) := by
    refine setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
    rw [normDet_fderiv_eq_one_of_unit_speed (hspeed s (Ico_subset_Icc_self hs)),
      ENNReal.ofReal_one, one_mul]
  rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Icc]

/-- A function `g : ℂ → F` is `μHE[1]`-integrable on the trace of a unit-speed `C¹` periodic
simple closed curve if and only if `s ↦ g (γ s)` is interval integrable on `0..T`. -/
theorem integrableOn_image_iff_intervalIntegrable_of_unit_speed {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ T) (hinj : InjOn γ (Ico 0 T))
    (hspeed : ∀ s ∈ Icc 0 T, ‖deriv γ s‖ = 1) (g : ℂ → F) :
    IntegrableOn g (γ '' uIcc 0 T) μHE[1] ↔ IntervalIntegrable (fun s ↦ g (γ s)) volume 0 T := by
  have himg := image_Ico_eq_image_uIcc_of_closed hT hclosed
  have hdiff : ∀ s ∈ Ico 0 T, DifferentiableAt ℝ γ s := fun s _ ↦ hγ.differentiable (by simp) s
  have hinj_fd : ∀ s ∈ Ico 0 T, Function.Injective (fderiv ℝ γ s) := fun s hs ↦
    injective_fderiv_of_unit_speed (hspeed s (Ico_subset_Icc_self hs))
  rw [← himg]
  have hiff := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    measurableSet_Ico hdiff hinj_fd hinj g
  rw [Module.finrank_self] at hiff
  rw [hiff]
  have hcongr : IntegrableOn (fun s ↦ (fderiv ℝ γ s).normDet • g (γ s)) (Ico 0 T) ↔
      IntegrableOn (fun s ↦ g (γ s)) (Ico 0 T) := by
    refine integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ico
    rw [normDet_fderiv_eq_one_of_unit_speed (hspeed s (Ico_subset_Icc_self hs)), one_smul]
  rw [hcongr]
  change IntegrableOn (fun s ↦ g (γ s)) (Ico 0 T) ↔ IntervalIntegrable (fun s ↦ g (γ s)) volume 0 T
  rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).symm

/-- For a unit-speed `C¹` periodic simple closed curve `γ : ℝ → ℂ` on `[0, T]` (`0 < T`), the
Bochner integral of any `g : ℂ → F` over `γ '' uIcc 0 T` with respect to `μHE[1]` equals the
interval integral `∫ s in (0 : ℝ)..T, g (γ s)`. -/
theorem setIntegral_image_eq_intervalIntegral_of_unit_speed {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ T) (hinj : InjOn γ (Ico 0 T))
    (hspeed : ∀ s ∈ Icc 0 T, ‖deriv γ s‖ = 1) (g : ℂ → F) :
    ∫ z in γ '' uIcc 0 T, g z ∂μHE[1] = ∫ s in (0 : ℝ)..T, g (γ s) := by
  have himg := image_Ico_eq_image_uIcc_of_closed hT hclosed
  have hdiff : ∀ s ∈ Ico 0 T, DifferentiableAt ℝ γ s := fun s _ ↦ hγ.differentiable (by simp) s
  have hinj_fd : ∀ s ∈ Ico 0 T, Function.Injective (fderiv ℝ γ s) := fun s hs ↦
    injective_fderiv_of_unit_speed (hspeed s (Ico_subset_Icc_self hs))
  rw [← himg]
  have hint := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    measurableSet_Ico hdiff hinj_fd hinj g
  rw [Module.finrank_self] at hint
  rw [hint]
  have hcongr : ∫ s in Ico 0 T, (fderiv ℝ γ s).normDet • g (γ s) =
      ∫ s in Ico 0 T, g (γ s) := by
    refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
    rw [normDet_fderiv_eq_one_of_unit_speed (hspeed s (Ico_subset_Icc_self hs)), one_smul]
  rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hT.le]

/-- A function `g : ℂ → F` that is continuous on the trace `γ '' uIcc 0 T` of a unit-speed `C¹`
periodic simple closed curve is `μHE[1]`-integrable on that trace. -/
theorem integrableOn_image_of_continuousOn_of_unit_speed {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ T) (hinj : InjOn γ (Ico 0 T))
    (hspeed : ∀ s ∈ Icc 0 T, ‖deriv γ s‖ = 1) {g : ℂ → F}
    (hg : ContinuousOn g (γ '' uIcc 0 T)) :
    IntegrableOn g (γ '' uIcc 0 T) μHE[1] := by
  rw [integrableOn_image_iff_intervalIntegrable_of_unit_speed hT hγ hclosed hinj hspeed]
  have hcomp : ContinuousOn (fun s ↦ g (γ s)) (uIcc 0 T) :=
    hg.comp hγ.continuous.continuousOn (mapsTo_image γ (uIcc 0 T))
  exact hcomp.intervalIntegrable

/-! ### 3. Smooth 2D Regular Level-Set Decomposition -/

/-- Unit rotated-gradient vector field `-I * (∇w / ‖∇w‖)`. The outward-rotated vector
`-I * rotUnitGrad w z = -∇w / ‖∇w‖` points away from `{w > t}`. -/
private def rotUnitGrad (w : ℂ → ℝ) (z : ℂ) : ℂ :=
  -Complex.I * (‖gradient w z‖⁻¹ • gradient w z)

private lemma norm_rotUnitGrad {w : ℂ → ℝ} {z : ℂ} (hz : fderiv ℝ w z ≠ 0) :
    ‖rotUnitGrad w z‖ = 1 := by
  have hgnz : ‖gradient w z‖ ≠ 0 := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, norm_ne_zero_iff]
    exact hz
  rw [rotUnitGrad, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hgnz]

private lemma fderiv_rotUnitGrad_eq_zero (w : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ w z (rotUnitGrad w z) = 0 := by
  set g := gradient w z
  have hvec : rotUnitGrad w z = ‖g‖⁻¹ • (-Complex.I * g) := by
    rw [rotUnitGrad, Complex.real_smul, Complex.real_smul]
    ring
  rw [hvec, map_smul, ← toDual_gradient, toDual_apply_apply]
  have hperp : ⟪g, -Complex.I * g⟫_ℝ = 0 := by
    simp only [Complex.inner, neg_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  rw [hperp, smul_zero]

private lemma fderiv_neg_I_mul_rotUnitGrad (w : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ w z (-Complex.I * rotUnitGrad w z) = -‖fderiv ℝ w z‖ := by
  set g := gradient w z
  have hvec : -Complex.I * rotUnitGrad w z = -(‖g‖⁻¹ • g) := by
    rw [rotUnitGrad, ← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
  rw [hvec, map_neg, map_smul, smul_eq_mul]
  nth_rw 1 [← toDual_gradient]
  rw [toDual_apply_apply, real_inner_self_eq_norm_sq, TauCeti.norm_gradient_eq_norm_fderiv]
  by_cases hg : ‖fderiv ℝ w z‖ = 0
  · simp [hg]
  · field_simp [hg]

/-- Real-linear isomorphism `ℝ × ℝ ≃L[ℝ] ℂ` sending `(dt, ds) ↦ dt • v + ds • (-I * v)` for any
nonzero complex vector `v ≠ 0`. -/
private def tangentNormalEquiv {v : ℂ} (hv : v ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  let fwd : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Complex.I * v)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let mulInv : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ v⁻¹).restrictScalars ℝ
  let inv : ℂ →L[ℝ] (ℝ × ℝ) := (Complex.reCLM.comp mulInv).prod (-(Complex.imCLM.comp mulInv))
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun ⟨dt, ds⟩ ↦ by
      have hmul : ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v)) * v⁻¹ =
          (dt : ℂ) - (ds : ℂ) * Complex.I := by
        field_simp [hv]
        ring
      have hre : (mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).re = dt := by
        change (((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v)) * v⁻¹).re = dt
        rw [hmul]
        simp
      have him : -(mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).im = ds := by
        change -(((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v)) * v⁻¹).im = ds
        rw [hmul]
        simp
      apply Prod.ext
      · change (mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).re = dt
        exact hre
      · change -(mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).im = ds
        exact him)
    (fun w ↦ by
      have h2 : (((w * v⁻¹).re : ℝ) : ℂ) + (((w * v⁻¹).im : ℝ) : ℂ) * Complex.I = w * v⁻¹ :=
        Complex.re_add_im (w * v⁻¹)
      change (((w * v⁻¹).re : ℝ) : ℂ) * v + (((-(w * v⁻¹).im : ℝ) : ℂ) * (-Complex.I * v)) = w
      calc (((w * v⁻¹).re : ℝ) : ℂ) * v + (((-(w * v⁻¹).im : ℝ) : ℂ) * (-Complex.I * v))
          = ((((w * v⁻¹).re : ℝ) : ℂ) + (((w * v⁻¹).im : ℝ) : ℂ) * Complex.I) * v := by
            push_cast
            ring
        _ = (w * v⁻¹) * v := by rw [h2]
        _ = w := by field_simp [hv])

private lemma exists_flowBox {w : ℂ → ℝ} {U : Set ℂ} {t : ℝ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    {Φ : ℂ → ℝ → ℂ} (hΦ0 : ∀ p, Φ p 0 = p)
    (hΦL : ∀ p, p ∈ U → w p = t → ∀ s, Φ p s ∈ U ∧ w (Φ p s) = t)
    (hΦD : ∀ p, p ∈ U → w p = t → ∀ s, HasDerivAt (Φ p) (rotUnitGrad w (Φ p s)) s)
    (hreg : ∀ z ∈ U, w z = t → fderiv ℝ w z ≠ 0)
    {p : ℂ} (hpU : p ∈ U) (hpt : w p = t) :
    ∃ (δ : ℝ) (V : Set ℂ), 0 < δ ∧ IsOpen V ∧ p ∈ V ∧
      V ∩ {z ∈ U | w z = t} = Φ p '' Ioo (-δ) δ ∧
      InjOn (Φ p) (Ioo (-δ) δ) := by
  let L : Set ℂ := {z ∈ U | w z = t}
  set v₀ : ℂ := rotUnitGrad w p
  set n₀ : ℂ := -Complex.I * v₀
  have hv₀_ne : v₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_rotUnitGrad (hreg p hpU hpt)]
    exact one_ne_zero
  have hΦ_cont : Continuous (Φ p) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hΦD p hpU hpt s).continuousAt
  have hrot_cont : ContinuousAt (rotUnitGrad w) p := by
    have hw_at : ContDiffAt ℝ ∞ w p := (hw p hpU).contDiffAt (hU.mem_nhds hpU)
    have hG_at : ContDiffAt ℝ ∞ (∇ w) p := hw_at.gradient_right le_rfl
    have hGp : ∇ w p ≠ 0 := by
      rw [← norm_ne_zero_iff, TauCeti.norm_gradient_eq_norm_fderiv, norm_ne_zero_iff]
      exact hreg p hpU hpt
    have hrot_at : ContDiffAt ℝ ∞ (rotUnitGrad w) p :=
      contDiffAt_const.mul (((hG_at.norm ℝ hGp).inv (norm_ne_zero_iff.mpr hGp)).smul hG_at)
    exact hrot_at.continuousAt
  have hΦ_strict : HasStrictDerivAt (Φ p) v₀ 0 := by
    have hvel : ContinuousAt (fun s ↦ rotUnitGrad w (Φ p s)) 0 :=
      ContinuousAt.comp (g := rotUnitGrad w) (f := Φ p)
        (by simpa [hΦ0 p] using hrot_cont) hΦ_cont.continuousAt
    simpa [hΦ0 p] using
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall (hΦD p hpU hpt)) hvel
  let Ψ : ℝ × ℝ → ℂ := fun q ↦ Φ p q.1 + (q.2 : ℂ) * n₀
  have hΨ_strict : HasStrictFDerivAt Ψ
      ((tangentNormalEquiv hv₀_ne : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) ((0 : ℝ), (0 : ℝ)) := by
    have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ Φ p q.1)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) :=
      hΦ_strict.hasStrictFDerivAt.comp ((0 : ℝ), (0 : ℝ))
        (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ))))
    have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * n₀)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) n₀).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) := by
      have hlin : (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * n₀) =
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) n₀).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
        ext ⟨s, r⟩
        simp [Complex.real_smul]
      rw [hlin]
      exact ContinuousLinearMap.hasStrictFDerivAt _
    exact h1.add h2
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have he_src : ((0 : ℝ), (0 : ℝ)) ∈ e.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  have hΨ_cont : Continuous Ψ :=
    (hΦ_cont.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hΨ0 : Ψ (0, 0) = p := by simp [Ψ, hΦ0 p]
  have hfd_neg0 : fderiv ℝ w (Ψ (0, 0)) n₀ < 0 := by
    rw [hΨ0, fderiv_neg_I_mul_rotUnitGrad]
    exact neg_lt_zero.mpr (norm_pos_iff.mpr (hreg p hpU hpt))
  have hfd_cont : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ w (Ψ q) n₀) (0, 0) := by
    have hfdC : ContinuousAt (fderiv ℝ w) (Ψ (0, 0)) := by
      rw [hΨ0]
      exact ((hw p hpU).contDiffAt (hU.mem_nhds hpU)).continuousAt_fderiv (by simp)
    exact (hfdC.clm_apply continuousAt_const).comp hΨ_cont.continuousAt
  have hgood_nhds : {q : ℝ × ℝ | q ∈ e.source ∧ Ψ q ∈ U ∧ fderiv ℝ w (Ψ q) n₀ < 0} ∈
      𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hset : {q : ℝ × ℝ | q ∈ e.source ∧ Ψ q ∈ U ∧ fderiv ℝ w (Ψ q) n₀ < 0} =
        e.source ∩ ({q : ℝ × ℝ | Ψ q ∈ U} ∩ {q : ℝ × ℝ | fderiv ℝ w (Ψ q) n₀ < 0}) := rfl
    rw [hset]
    refine Filter.inter_mem (e.open_source.mem_nhds he_src) (Filter.inter_mem ?_ ?_)
    · exact hΨ_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rwa [hΨ0]))
    · exact hfd_cont.eventually (gt_mem_nhds hfd_neg0)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let B : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hB_sub : B ⊆ {q : ℝ × ℝ | q ∈ e.source ∧ Ψ q ∈ U ∧ fderiv ℝ w (Ψ q) n₀ < 0} := by
    rintro ⟨s, r⟩ ⟨hs, hr⟩
    refine hδ_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq, abs_lt] using hs)
      (by simpa [Real.dist_eq, abs_lt] using hr)
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB_src : B ⊆ e.source := fun q hq ↦ (hB_sub hq).1
  let V : Set ℂ := Ψ '' B
  have hV_open : IsOpen V := by
    have heq : V = e '' B := Set.image_congr fun q _ ↦ rfl
    rw [heq]
    exact e.isOpen_image_of_subset_source hB_open hB_src
  have h0B : ((0 : ℝ), (0 : ℝ)) ∈ B := ⟨⟨by linarith, hδ_pos⟩, ⟨by linarith, hδ_pos⟩⟩
  have hp_V : p ∈ V := ⟨(0, 0), h0B, hΨ0⟩
  have hΨ_inj : InjOn Ψ B := e.injOn.mono hB_src
  have hstrict : ∀ s ∈ Ioo (-δ) δ, StrictAntiOn (fun r : ℝ ↦ w (Ψ (s, r))) (Ioo (-δ) δ) := by
    intro s hs
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-δ) δ) ?_ ?_
    · exact (hw.continuousOn.comp
        (hΨ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun r hr ↦ (hB_sub ⟨hs, hr⟩).2.1))
    · intro r hr
      rw [interior_Ioo] at hr
      have hq : (s, r) ∈ B := ⟨hs, hr⟩
      have hw_diff : DifferentiableAt ℝ w (Ψ (s, r)) :=
        ((hw (Ψ (s, r)) (hB_sub hq).2.1).contDiffAt
          (hU.mem_nhds (hB_sub hq).2.1)).differentiableAt (by simp)
      have hline : HasDerivAt (fun u : ℝ ↦ Ψ (s, u)) n₀ r := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * n₀) n₀ r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const n₀
        exact h1.const_add (Φ p s)
      have hcomp : HasDerivAt (fun u : ℝ ↦ w (Ψ (s, u))) (fderiv ℝ w (Ψ (s, r)) n₀) r :=
        hw_diff.hasFDerivAt.comp_hasDerivAt r hline
      rw [hcomp.deriv]
      exact (hB_sub hq).2.2
  have hV_eq : V ∩ L = Φ p '' Ioo (-δ) δ := by
    ext z
    constructor
    · rintro ⟨⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩, _, hwt⟩
      have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
      have hwt0 : w (Ψ (s, 0)) = t := by
        simpa [Ψ] using (hΦL p hpU hpt s).2
      have hr0 : r = 0 := by
        rcases lt_trichotomy r 0 with hlt | rfl | hgt
        · exfalso
          have hgt' := hstrict s hs hr h0 hlt
          linarith
        · rfl
        · exfalso
          have hlt' := hstrict s hs h0 hr hgt
          linarith
      refine ⟨s, hs, ?_⟩
      simp [Ψ, hr0]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨(s, 0), ⟨hs, ⟨by linarith, hδ_pos⟩⟩, by simp [Ψ]⟩, ?_⟩
      exact hΦL p hpU hpt s
  have hΦ_inj : InjOn (Φ p) (Ioo (-δ) δ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have hΨeq : Ψ (s₁, 0) = Ψ (s₂, 0) := by simpa [Ψ] using heq
    exact congrArg Prod.fst (hΨ_inj ⟨hs₁, h0⟩ ⟨hs₂, h0⟩ hΨeq)
  exact ⟨δ, V, hδ_pos, hV_open, hp_V, hV_eq, hΦ_inj⟩

private lemma exists_period_pos_of_flow {Φ : ℂ → ℝ → ℂ} {L : Set ℂ} (hL : IsCompact L)
    (hΦ0 : ∀ p, Φ p 0 = p)
    (hΦadd : ∀ p s u, Φ p (s + u) = Φ (Φ p s) u)
    (hΦL : ∀ p ∈ L, ∀ s, Φ p s ∈ L)
    (hBox : ∀ p ∈ L, ∃ (δ : ℝ) (V : Set ℂ), 0 < δ ∧ IsOpen V ∧ p ∈ V ∧
      V ∩ L = Φ p '' Ioo (-δ) δ ∧ InjOn (Φ p) (Ioo (-δ) δ))
    {p : ℂ} (hp : p ∈ L) :
    ∃ T : ℝ, 0 < T ∧ Φ p T = p ∧ Function.Periodic (Φ p) T ∧
      InjOn (Φ p) (Ico 0 T) ∧ Set.range (Φ p) = Φ p '' Icc 0 T := by
  obtain ⟨q, hqL, φ, hφ_mono, hφ_lim⟩ :=
    hL.tendsto_subseq (x := fun k : ℕ ↦ Φ p (k : ℝ)) fun k ↦ hΦL p hp (k : ℝ)
  obtain ⟨δq, Vq, hδq_pos, hVq_open, hq_Vq, hVq_eq, -⟩ := hBox q hqL
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hφ_lim.eventually (hVq_open.mem_nhds hq_Vq))
  let k₁ : ℕ := K
  let k₂ : ℕ := K + Nat.ceil (2 * δq + 1) + 1
  have hk₁ : Φ p (φ k₁ : ℝ) ∈ Vq ∩ L := ⟨hK k₁ le_rfl, hΦL p hp _⟩
  have hk₂ : Φ p (φ k₂ : ℝ) ∈ Vq ∩ L := ⟨hK k₂ (by omega), hΦL p hp _⟩
  rw [hVq_eq] at hk₁ hk₂
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := hk₁
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := hk₂
  have hinc : ∀ m : ℕ, φ k₁ + m ≤ φ (k₁ + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ_mono (Nat.lt_succ_self _)))
  have hφ_diff : (2 * δq + 1 : ℝ) < (φ k₂ : ℝ) - (φ k₁ : ℝ) := by
    have h1 : k₁ + (Nat.ceil (2 * δq + 1) + 1) = k₂ := by omega
    have h2 : φ k₁ + (Nat.ceil (2 * δq + 1) + 1) ≤ φ k₂ := h1 ▸ hinc (Nat.ceil (2 * δq + 1) + 1)
    have h3 : (Nat.ceil (2 * δq + 1) : ℝ) + 1 ≤ (φ k₂ : ℝ) - (φ k₁ : ℝ) := by
      have : ((φ k₁ + (Nat.ceil (2 * δq + 1) + 1) : ℕ) : ℝ) ≤ (φ k₂ : ℝ) := by
        exact_mod_cast h2
      push_cast at this
      linarith
    have h4 : 2 * δq + 1 ≤ (Nat.ceil (2 * δq + 1) : ℝ) := Nat.le_ceil _
    linarith
  let t₁ : ℝ := (φ k₁ : ℝ) - s₁
  let t₂ : ℝ := (φ k₂ : ℝ) - s₂
  let T₀ : ℝ := t₂ - t₁
  have hT₀_pos : 0 < T₀ := by
    dsimp [T₀, t₂, t₁]
    linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  have hpt₁ : Φ p t₁ = q := by
    dsimp [t₁]
    rw [sub_eq_add_neg, hΦadd, ← hs₁_eq, ← hΦadd, add_neg_cancel, hΦ0]
  have hpt₂ : Φ p t₂ = q := by
    dsimp [t₂]
    rw [sub_eq_add_neg, hΦadd, ← hs₂_eq, ← hΦadd, add_neg_cancel, hΦ0]
  have hΦ_T₀ : Φ p T₀ = p := by
    dsimp [T₀]
    rw [sub_eq_add_neg, hΦadd, hpt₂, ← hpt₁, ← hΦadd, add_neg_cancel, hΦ0]
  let P : Set ℝ := {τ : ℝ | Φ p τ = p}
  have hP0 : (0 : ℝ) ∈ P := hΦ0 p
  have hP_add : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P := fun a ha b hb ↦ by
    dsimp [P] at ha hb ⊢
    rw [hΦadd, ha, hb]
  have hP_neg : ∀ a ∈ P, -a ∈ P := fun a ha ↦ by
    dsimp [P] at ha ⊢
    calc
      Φ p (-a) = Φ (Φ p a) (-a) := by rw [ha]
      _ = Φ p (a + -a) := (hΦadd p a (-a)).symm
      _ = p := by rw [add_neg_cancel, hΦ0]
  have hP_sub : ∀ a ∈ P, ∀ b ∈ P, a - b ∈ P := fun a ha b hb ↦ by
    rw [sub_eq_add_neg]
    exact hP_add a ha (-b) (hP_neg b hb)
  obtain ⟨δp, -, hδp_pos, -, -, -, hΦ_inj⟩ := hBox p hp
  have hP_gap : ∀ τ ∈ P, |τ| < δp → τ = 0 := fun τ hτ hlt ↦ by
    have hτ_mem : τ ∈ Ioo (-δp) δp := abs_lt.mp hlt
    have h0_mem : (0 : ℝ) ∈ Ioo (-δp) δp := ⟨neg_lt_zero.mpr hδp_pos, hδp_pos⟩
    exact hΦ_inj hτ_mem h0_mem (hτ.trans (hΦ0 p).symm)
  let S : Set ℝ := P ∩ Ioi 0
  have hS_ne : S.Nonempty := ⟨T₀, hΦ_T₀, hT₀_pos⟩
  have hS_lb : ∀ τ ∈ S, δp ≤ τ := fun τ ⟨hτP, hτ_pos⟩ ↦ by
    have hτ_gt : 0 < τ := hτ_pos
    by_contra hlt
    push Not at hlt
    have hτ0 : τ = 0 := hP_gap τ hτP (abs_lt.mpr ⟨by linarith, hlt⟩)
    exact hτ_gt.ne' hτ0
  have hS_bdd : BddBelow S := ⟨δp, hS_lb⟩
  let T : ℝ := sInf S
  have hT_ge : δp ≤ T := le_csInf hS_ne hS_lb
  have hT_pos : 0 < T := hδp_pos.trans_le hT_ge
  have hT_mem : T ∈ P := by
    by_contra hnot
    obtain ⟨τ₁, hτ₁S, hτ₁_lt⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right T (half_pos hδp_pos))
    have hτ₁_ne : τ₁ ≠ T := fun heq ↦ hnot (heq ▸ hτ₁S.1)
    have hT_lt_τ₁ : T < τ₁ := lt_of_le_of_ne (csInf_le hS_bdd hτ₁S) hτ₁_ne.symm
    obtain ⟨τ₂, hτ₂S, hτ₂_lt⟩ := exists_lt_of_csInf_lt hS_ne hT_lt_τ₁
    have hdiffS : τ₁ - τ₂ ∈ S := ⟨hP_sub τ₁ hτ₁S.1 τ₂ hτ₂S.1, sub_pos.mpr hτ₂_lt⟩
    have hle := hS_lb (τ₁ - τ₂) hdiffS
    have hT_le_τ₂ : T ≤ τ₂ := csInf_le hS_bdd hτ₂S
    linarith
  have hper : Function.Periodic (Φ p) T := fun s ↦ by
    rw [add_comm s T, hΦadd, hT_mem]
  have hinj_Ico : InjOn (Φ p) (Ico 0 T) := by
    intro s₁ hs₁ s₂ hs₂ heq
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · exact (this hs₂ hs₁ heq.symm (le_of_not_ge hle)).symm
    have hdiffP : s₂ - s₁ ∈ P := by
      dsimp [P]
      rw [sub_eq_add_neg, hΦadd, ← heq, ← hΦadd, add_neg_cancel, hΦ0]
    by_contra hne
    have hpos : 0 < s₂ - s₁ := sub_pos.mpr (lt_of_le_of_ne hle hne)
    have hge := csInf_le hS_bdd ⟨hdiffP, hpos⟩
    linarith [hs₁.1, hs₂.2]
  have hrange : Set.range (Φ p) = Φ p '' Icc 0 T := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    let m : ℤ := ⌊s / T⌋
    let r : ℝ := s - m * T
    have hm_le : (m : ℝ) ≤ s / T := Int.floor_le _
    have hlt_m : s / T < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hr0 : 0 ≤ r := by
      dsimp [r]
      nlinarith [(le_div_iff₀ hT_pos).mp hm_le]
    have hrT : r ≤ T := by
      dsimp [r]
      nlinarith [(div_lt_iff₀ hT_pos).mp hlt_m]
    refine ⟨r, ⟨hr0, hrT⟩, ?_⟩
    have heq : Φ p s = Φ p (r + m * T) := by
      dsimp [r]
      ring_nf
    rw [heq]
    exact (hper.int_mul m r).symm
  exact ⟨T, hT_pos, hT_mem, hper, hinj_Ico, hrange⟩

/-- **Smooth 2D regular level-set decomposition on an open set**: let `w : ℂ → ℝ` be `C^∞` on an
open set `U ⊆ ℂ`, and let `t : ℝ` be a regular value on `U` (`∀ z ∈ U, w z = t → fderiv ℝ w z ≠ 0`)
such that `L := {z ∈ U | w z = t}` is compact. Then `L` decomposes into finitely many pairwise
disjoint smooth Jordan curves parametrized by arclength, oriented so that `-I * γ_i'(s)` points
in the direction `-∇w / ‖∇w‖` (outward from `{w > t}`), and integrating any weight over `L` with
respect to `μHE[1]` equals the sum of the arc-length parameter integrals over `[0, T_i]`. -/
theorem exists_regularLevel_curvesOn {w : ℂ → ℝ} {U : Set ℂ} {t : ℝ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hL : IsCompact {z ∈ U | w z = t})
    (hreg : ∀ z ∈ U, w z = t → fderiv ℝ w z ≠ 0) :
    ∃ (n : ℕ) (T : Fin n → ℝ) (γ : Fin n → ℝ → ℂ),
      (∀ i : Fin n, 0 < T i) ∧
      (∀ i : Fin n, ContDiff ℝ ∞ (γ i)) ∧
      (∀ i : Fin n, γ i 0 = γ i (T i)) ∧
      (∀ i : Fin n, Function.Periodic (γ i) (T i)) ∧
      (∀ i : Fin n, InjOn (γ i) (Ico 0 (T i))) ∧
      (∀ (i : Fin n) (s : ℝ), ‖deriv (γ i) s‖ = 1) ∧
      (∀ (i : Fin n) (s : ℝ), fderiv ℝ w (γ i s) (deriv (γ i) s) = 0) ∧
      (∀ (i : Fin n) (s : ℝ),
        fderiv ℝ w (γ i s) (-Complex.I * deriv (γ i) s) = -‖fderiv ℝ w (γ i s)‖) ∧
      (∀ (i : Fin n) (s : ℝ), γ i s ∈ U ∧ w (γ i s) = t) ∧
      (Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j))) ∧
      {z ∈ U | w z = t} = ⋃ i : Fin n, γ i '' Icc 0 (T i) ∧
      (∀ i : Fin n, TauCeti.IsJordanCurve (γ i '' Icc 0 (T i))) ∧
      (∀ ρ : ℂ → ℝ≥0∞,
        ∫⁻ z in {z ∈ U | w z = t}, ρ z ∂μHE[1] =
          ∑ i : Fin n, ∫⁻ s in Icc 0 (T i), ρ (γ i s)) := by
  classical
  let L : Set ℂ := {z ∈ U | w z = t}
  let V : Set ℂ := {z ∈ U | fderiv ℝ w z ≠ 0}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hz_ne⟩
    have hcont := ((hw z hzU).contDiffAt (hU.mem_nhds hzU)).continuousAt_fderiv (by simp)
    exact Filter.inter_mem (hU.mem_nhds hzU) (hcont.eventually_ne hz_ne)
  have hLV : L ⊆ V := fun z hz ↦ ⟨hz.1, hreg z hz.1 hz.2⟩
  have hrot_cd : ContDiffOn ℝ ∞ (rotUnitGrad w) V := by
    intro z hz
    have hw_at : ContDiffAt ℝ ∞ w z := (hw z hz.1).contDiffAt (hU.mem_nhds hz.1)
    have hG_at : ContDiffAt ℝ ∞ (∇ w) z := hw_at.gradient_right le_rfl
    have hGz : ∇ w z ≠ 0 := by
      rw [← norm_ne_zero_iff, TauCeti.norm_gradient_eq_norm_fderiv, norm_ne_zero_iff]
      exact hz.2
    exact (contDiffAt_const.mul
      (((hG_at.norm ℝ hGz).inv (norm_ne_zero_iff.mpr hGz)).smul hG_at)).contDiffWithinAt
  obtain ⟨X, hX_cd, hX_cpt, -, -, hX_ev⟩ :=
    hrot_cd.exists_contDiff_eventuallyEq_on_isCompact hL hV_open hLV
  obtain ⟨K_lip, hX_lip⟩ := hX_cd.lipschitzWith_of_hasCompactSupport hX_cpt (by simp)
  let W : Set ℂ := V ∩ interior {z : ℂ | X z = rotUnitGrad w z}
  have hW_open : IsOpen W := hV_open.inter isOpen_interior
  have hLW : L ⊆ W := fun z hz ↦ ⟨hLV hz, mem_interior_iff_mem_nhds.mpr (hX_ev z hz)⟩
  have hWU : W ⊆ U := fun _ hz ↦ hz.1.1
  have hWX : ∀ z ∈ W, X z = rotUnitGrad w z := fun _ hz ↦ interior_subset hz.2
  let Φ : ℂ → ℝ → ℂ := ODE.globalSolution X hX_lip
  have hΦ0 : ∀ p, Φ p 0 = p := ODE.globalSolution_zero X hX_lip
  have hΦadd : ∀ p s u, Φ p (s + u) = Φ (Φ p s) u := ODE.globalSolution_add X hX_lip
  have hΦL : ∀ p ∈ L, ∀ s : ℝ, Φ p s ∈ L := by
    intro p hp
    let A : Set ℝ := {s : ℝ | Φ p s ∈ L}
    have hA0 : (0 : ℝ) ∈ A := by simpa [A, Φ] using hp
    have hA_closed : IsClosed A :=
      hL.isClosed.preimage (ODE.continuous_globalSolution_apply X hX_lip p)
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro s hs
      have hpre : (Φ p) ⁻¹' W ∈ 𝓝 s :=
        (ODE.continuous_globalSolution_apply X hX_lip p).continuousAt.preimage_mem_nhds
          (hW_open.mem_nhds (hLW hs))
      obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun u hu ↦ ?_⟩
      have hdiff_on : DifferentiableOn ℝ (w ∘ Φ p) (Metric.ball s r) := by
        intro y hy
        have hyU : Φ p y ∈ U := hWU (hball hy)
        have hw_diff : DifferentiableAt ℝ w (Φ p y) :=
          ((hw (Φ p y) hyU).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
        exact (hw_diff.comp y
          (ODE.hasDerivAt_globalSolution X hX_lip p y).differentiableAt).differentiableWithinAt
      have hderiv_zero : (Metric.ball s r).EqOn (deriv (w ∘ Φ p)) 0 := by
        intro y hy
        have hyW : Φ p y ∈ W := hball hy
        have hyU : Φ p y ∈ U := hWU hyW
        have hw_diff : DifferentiableAt ℝ w (Φ p y) :=
          ((hw (Φ p y) hyU).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
        have hΦ_deriv := ODE.hasDerivAt_globalSolution X hX_lip p y
        have hcomp := hw_diff.hasFDerivAt.comp_hasDerivAt y hΦ_deriv
        rw [hcomp.deriv, hWX _ hyW, fderiv_rotUnitGrad_eq_zero]
        rfl
      have hconst := isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball s r).isPreconnected hdiff_on hderiv_zero hu (Metric.mem_ball_self hr_pos)
      exact ⟨hWU (hball hu), hconst.trans hs.2⟩
    have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨0, hA0⟩
    intro s
    have hs_mem : s ∈ A := hA_univ ▸ Set.mem_univ s
    exact hs_mem
  have hΦD : ∀ p, p ∈ U → w p = t → ∀ s, HasDerivAt (Φ p) (rotUnitGrad w (Φ p s)) s := by
    intro p hpU hpt s
    have hmem : Φ p s ∈ L := hΦL p ⟨hpU, hpt⟩ s
    have hder := ODE.hasDerivAt_globalSolution X hX_lip p s
    change HasDerivAt (Φ p) (X (Φ p s)) s at hder
    rwa [hWX _ (hLW hmem)] at hder
  have hBox : ∀ p ∈ L, ∃ (δ : ℝ) (Vp : Set ℂ), 0 < δ ∧ IsOpen Vp ∧ p ∈ Vp ∧
      Vp ∩ L = Φ p '' Ioo (-δ) δ ∧ InjOn (Φ p) (Ioo (-δ) δ) := fun p hp ↦
    exists_flowBox hU hw hΦ0 (fun q hqU hqt s ↦ hΦL q ⟨hqU, hqt⟩ s) hΦD hreg hp.1 hp.2
  -- Two flow orbits are either equal or disjoint.
  have horbit_disj : ∀ p q : ℂ,
      Set.range (Φ p) = Set.range (Φ q) ∨ Disjoint (Set.range (Φ p)) (Set.range (Φ q)) := by
    intro p q
    by_cases hinter : (Set.range (Φ p) ∩ Set.range (Φ q)).Nonempty
    · left
      obtain ⟨z, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := hinter
      have hshift (u : ℝ) : Φ p (s₁ + u) = Φ q (s₂ + u) := by
        rw [hΦadd, hs₁, ← hs₂, ← hΦadd]
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨s₂ + (a - s₁), ?_⟩
        simpa [add_sub_cancel] using (hshift (a - s₁)).symm
      · rintro ⟨b, rfl⟩
        refine ⟨s₁ + (b - s₂), ?_⟩
        simpa [add_sub_cancel] using hshift (b - s₂)
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
  -- Cover compact `L` by finitely many flow-box charts, hence by finitely many orbits.
  choose δbox Vbox hδbox_pos hVbox_open hVbox_mem hVbox_eq hVbox_inj using hBox
  have hcover : L ⊆ ⋃ p : L, Vbox p.1 p.2 := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, hVbox_mem p hp⟩
  obtain ⟨F₀, hF₀⟩ := hL.elim_finite_subcover (fun p : L ↦ Vbox p.1 p.2)
    (fun p ↦ hVbox_open p.1 p.2) hcover
  -- Deduplicate `F₀` into a list `l : List L` with pairwise disjoint orbits covering `L`.
  have hdedup : ∀ F : Finset L, ∃ l : List L,
      (∀ p ∈ F, ∃ q ∈ l, Set.range (Φ p.1) = Set.range (Φ q.1)) ∧
      l.Pairwise (fun p q ↦ Disjoint (Set.range (Φ p.1)) (Set.range (Φ q.1))) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨[], fun _ hp ↦ (Finset.notMem_empty _ hp).elim, List.Pairwise.nil⟩
    | @insert a s ha ih =>
      obtain ⟨l, hl_cov, hl_pw⟩ := ih
      by_cases hex : ∃ q ∈ l, Set.range (Φ a.1) = Set.range (Φ q.1)
      · refine ⟨l, fun p hp ↦ ?_, hl_pw⟩
        rcases Finset.mem_insert.mp hp with rfl | hp_s
        · exact hex
        · exact hl_cov p hp_s
      · refine ⟨a :: l, fun p hp ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hp_s
          · exact ⟨p, List.mem_cons_self, rfl⟩
          · obtain ⟨q, hq, hreq⟩ := hl_cov p hp_s
            exact ⟨q, List.mem_cons_of_mem _ hq, hreq⟩
        · refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, hl_pw⟩
          exact (horbit_disj a.1 q.1).resolve_left fun hreq ↦ hex ⟨q, hq, hreq⟩
  obtain ⟨l, hl_cov, hl_pw⟩ := hdedup F₀
  let n : ℕ := l.length
  let pts : Fin n → L := fun i ↦ l[i]
  have hpts_disj : Pairwise fun i j ↦
      Disjoint (Set.range (Φ (pts i).1)) (Set.range (Φ (pts j).1)) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hl_pw) i.1 j.1 i.2 j.2 hlt
    · exact ((List.pairwise_iff_getElem.mp hl_pw) j.1 i.1 j.2 i.2 hlt).symm
  have hL_range : L = ⋃ i : Fin n, Set.range (Φ (pts i).1) := by
    refine Subset.antisymm ?_ (iUnion_subset fun i _ ⟨s, hs⟩ ↦ hs ▸ hΦL (pts i).1 (pts i).2 s)
    intro z hzL
    have hz_cov := hF₀ hzL
    simp only [mem_iUnion, exists_prop] at hz_cov
    obtain ⟨p, hpF, hzVp⟩ := hz_cov
    have hz_in : z ∈ Vbox p.1 p.2 ∩ L := ⟨hzVp, hzL⟩
    rw [hVbox_eq p.1 p.2] at hz_in
    obtain ⟨s, -, rfl⟩ := hz_in
    obtain ⟨q, hq_mem, hq_eq⟩ := hl_cov p hpF
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hq_mem
    have hpt_eq : (pts ⟨i, hi⟩).1 = q.1 := congrArg Subtype.val hi_eq
    have hmem : Φ p.1 s ∈ Set.range (Φ (pts ⟨i, hi⟩).1) := by
      rw [hpt_eq, ← hq_eq]
      exact ⟨s, rfl⟩
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩
  -- Construct periods and verify all curve properties.
  have hper_all : ∀ i : Fin n, ∃ T : ℝ, 0 < T ∧ Φ (pts i).1 T = (pts i).1 ∧
      Function.Periodic (Φ (pts i).1) T ∧ InjOn (Φ (pts i).1) (Ico 0 T) ∧
      Set.range (Φ (pts i).1) = Φ (pts i).1 '' Icc 0 T := fun i ↦
    exists_period_pos_of_flow hL hΦ0 hΦadd hΦL
      (fun p hp ↦ ⟨δbox p hp, Vbox p hp, hδbox_pos p hp, hVbox_open p hp,
        hVbox_mem p hp, hVbox_eq p hp, hVbox_inj p hp⟩) (pts i).2
  choose T hT_pos hT_eq hT_per hT_inj hT_range using hper_all
  let γ : Fin n → ℝ → ℂ := fun i ↦ Φ (pts i).1
  have hΦ_joint : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ Φ p.1 p.2) := by
    have hX_cd' : ContDiff ℝ (↑(⊤ : ℕ∞) + 1) X := by simpa using hX_cd
    simpa using ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) X hX_lip hX_cd'
  have hγ_cd : ∀ i : Fin n, ContDiff ℝ ∞ (γ i) := fun i ↦
    hΦ_joint.comp (contDiff_const.prodMk contDiff_id)
  have hγ_closed : ∀ i : Fin n, γ i 0 = γ i (T i) := fun i ↦ by
    dsimp [γ]
    rw [hΦ0, hT_eq i]
  have hγ_deriv : ∀ (i : Fin n) (s : ℝ), deriv (γ i) s = rotUnitGrad w (γ i s) := fun i s ↦
    (hΦD (pts i).1 (pts i).2.1 (pts i).2.2 s).deriv
  have hγ_memL : ∀ (i : Fin n) (s : ℝ), γ i s ∈ U ∧ w (γ i s) = t := fun i s ↦
    hΦL (pts i).1 (pts i).2 s
  have hγ_speed : ∀ (i : Fin n) (s : ℝ), ‖deriv (γ i) s‖ = 1 := fun i s ↦ by
    rw [hγ_deriv i s]
    exact norm_rotUnitGrad (hreg (γ i s) (hγ_memL i s).1 (hγ_memL i s).2)
  have hγ_tan : ∀ (i : Fin n) (s : ℝ), fderiv ℝ w (γ i s) (deriv (γ i) s) = 0 := fun i s ↦ by
    rw [hγ_deriv i s]
    exact fderiv_rotUnitGrad_eq_zero w (γ i s)
  have hγ_norm : ∀ (i : Fin n) (s : ℝ),
      fderiv ℝ w (γ i s) (-Complex.I * deriv (γ i) s) = -‖fderiv ℝ w (γ i s)‖ := fun i s ↦ by
    rw [hγ_deriv i s]
    exact fderiv_neg_I_mul_rotUnitGrad w (γ i s)
  have hγ_disj : Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j)) := by
    intro i j hij
    have hdisj := hpts_disj hij
    dsimp [γ]
    rwa [← hT_range i, ← hT_range j]
  have hL_union : L = ⋃ i : Fin n, γ i '' Icc 0 (T i) := by
    rw [hL_range]
    refine iUnion_congr fun i ↦ hT_range i
  have hγ_jordan : ∀ i : Fin n, TauCeti.IsJordanCurve (γ i '' Icc 0 (T i)) := fun i ↦
    TauCeti.isJordanCurve_image_Icc (hT_pos i) (hγ_cd i).continuous.continuousOn
      (hγ_closed i) (hT_inj i)
  have hγ_int : ∀ ρ : ℂ → ℝ≥0∞,
      ∫⁻ z in L, ρ z ∂μHE[1] = ∑ i : Fin n, ∫⁻ s in Icc 0 (T i), ρ (γ i s) := by
    intro ρ
    have hL_fin : L = ⋃ i ∈ (Finset.univ : Finset (Fin n)), γ i '' Icc 0 (T i) := by
      simpa only [Finset.mem_univ, iUnion_true] using hL_union
    have hm : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (γ i '' Icc 0 (T i)) :=
      fun i _ ↦ (isCompact_Icc.image (hγ_cd i).continuous).measurableSet
    have hdisj_fin : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i ↦ γ i '' Icc 0 (T i)) := fun i _ j _ hij ↦ hγ_disj hij
    rw [hL_fin, lintegral_biUnion_finset hdisj_fin hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hspeed_Icc : ∀ s ∈ Icc 0 (T i), ‖deriv (γ i) s‖ = 1 := fun s _ ↦ hγ_speed i s
    have heq := setLIntegral_image_eq_setLIntegral_Icc_of_unit_speed (hT_pos i)
      ((hγ_cd i).of_le (by simp)) (hγ_closed i) (hT_inj i) hspeed_Icc ρ
    rwa [uIcc_of_le (hT_pos i).le] at heq
  exact ⟨n, T, γ, hT_pos, hγ_cd, hγ_closed, hT_per, hT_inj, hγ_speed, hγ_tan, hγ_norm,
    hγ_memL, hγ_disj, hL_union, hγ_jordan, hγ_int⟩

/-- **Smooth 2D regular level-set decomposition**: global form for a smooth real function `w` on
`ℂ` whose level set `{z : ℂ | w z = t}` is compact and contains no critical points. -/
theorem exists_regularLevel_curves {w : ℂ → ℝ} {t : ℝ} (hw : ContDiff ℝ ∞ w)
    (hL : IsCompact {z : ℂ | w z = t})
    (hreg : ∀ z : ℂ, w z = t → fderiv ℝ w z ≠ 0) :
    ∃ (n : ℕ) (T : Fin n → ℝ) (γ : Fin n → ℝ → ℂ),
      (∀ i : Fin n, 0 < T i) ∧
      (∀ i : Fin n, ContDiff ℝ ∞ (γ i)) ∧
      (∀ i : Fin n, γ i 0 = γ i (T i)) ∧
      (∀ i : Fin n, Function.Periodic (γ i) (T i)) ∧
      (∀ i : Fin n, InjOn (γ i) (Ico 0 (T i))) ∧
      (∀ (i : Fin n) (s : ℝ), ‖deriv (γ i) s‖ = 1) ∧
      (∀ (i : Fin n) (s : ℝ), fderiv ℝ w (γ i s) (deriv (γ i) s) = 0) ∧
      (∀ (i : Fin n) (s : ℝ),
        fderiv ℝ w (γ i s) (-Complex.I * deriv (γ i) s) = -‖fderiv ℝ w (γ i s)‖) ∧
      (∀ (i : Fin n) (s : ℝ), w (γ i s) = t) ∧
      (Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j))) ∧
      {z : ℂ | w z = t} = ⋃ i : Fin n, γ i '' Icc 0 (T i) ∧
      (∀ i : Fin n, TauCeti.IsJordanCurve (γ i '' Icc 0 (T i))) ∧
      (∀ ρ : ℂ → ℝ≥0∞,
        ∫⁻ z in {z : ℂ | w z = t}, ρ z ∂μHE[1] =
          ∑ i : Fin n, ∫⁻ s in Icc 0 (T i), ρ (γ i s)) := by
  have hL' : IsCompact {z ∈ (Set.univ : Set ℂ) | w z = t} := by
    simpa only [mem_univ, true_and] using hL
  obtain ⟨n, T, γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    exists_regularLevel_curvesOn isOpen_univ hw.contDiffOn hL' (fun z _ hz ↦ hreg z hz)
  refine ⟨n, T, γ, h1, h2, h3, h4, h5, h6, h7, h8, fun i s ↦ (h9 i s).2, h10, ?_, h12, ?_⟩
  · simpa only [mem_univ, true_and] using h11
  · intro ρ
    simpa only [mem_univ, true_and] using h13 ρ

end Papers.arxiv_2203_12349

end
