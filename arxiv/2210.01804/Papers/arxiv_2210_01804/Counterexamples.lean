/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov,
   "Mean-field type discrete stochastic linear quadratic optimal control problems",
   arXiv:2210.01804 (v1), https://arxiv.org/abs/2210.01804. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2210_01804.Decoupling

/-!
# Canonical Rademacher Probability Model, Non-Vacuity Witnesses, and Counterexamples

Concrete finite-horizon stochastic realization of Setting 1, multi-step multi-dimensional
non-vacuity witnesses with indefinite mean-field weights, and compiled counterexamples refuting
global optimality of the literal printed formulas in `arXiv:2210.01804v1` on the exact shared
definitions:

- Complete finite product Rademacher probability space `(RademacherGrid N d,
  rademacherGridMeasure N d)` and scaled Rademacher random walk `gridWalk N d h` simultaneously
  satisfying `IsProbabilityMeasure`, `Measure.IsComplete`, `Indep` of $\mathfrak{F}_k$ and
  $\widehat{\mathfrak{F}}_k$, `IsCoordIndepNoise` `(wi)`, `IsMartingaleDiffNoise` `(wii)`, and
  `IsScalarNoiseSequence`.
- Multi-step two-dimensional joint non-vacuity theorem
  `setting1_and_repaired_theorem2_joint_nonvacuity` ($N = 2, n = 2, r = 2, d = 2, h = 1$) with
  indefinite mean-field weights $\overline{Q}_k, \overline{R}_k$ (`¬ (Qbar 0).PosSemidef`,
  `¬ (Rbar 0).PosSemidef`) satisfying `AssumptionJ`, witnessing `IsOptimalControl`,
  `IsExtendedOptimalControl`, `IsHamiltonianStationary`, `IsPredictable`, and positive
  semidefiniteness of `fluctRiccati` and `stdMeanRiccati`.
- Four compiled counterexamples on the shared `costFunctional` and `IsOptimalControl` definitions:
  1. `counterexample_riccati_plus_sign_suboptimal` (`main.tex:145-151`): the `+` sign before
     $H_k^{\intercal} W_k^{-1} H_k$ in `\eqref{ricc}` yields strict suboptimality even when
     $\overline{A}_k = \overline{C}_k = \overline{Q}_k = 0$ and $h = 1$.
  2. `counterexample_omitted_mean_field_drift_diffusion_suboptimal` (`main.tex:138-153`): omitting
     $\overline{A}_k$ and $\overline{C}_k$ from the feedback law yields strict suboptimality at
     $N = 1, h = 1$.
  3. `counterexample_omitted_coupled_riccati_mean_weight_suboptimal` (`main.tex:138-153`): even
     with the corrected `-` sign in $P_k$ and $\overline{A}_k = \overline{C}_k = 0$, omitting the
     coupled mean Riccati recursion $\Pi_k$ when $\overline{Q}_k \neq 0$ yields strict
     suboptimality.
  4. `counterexample_omitted_step_size_variance_suboptimal` (`main.tex:71, 80, 138-151`): omitting
     the step-variance factor $h > 0$ when $h \neq 1$ yields strict suboptimality even when
     $\overline{A}_k = \overline{C}_k = \overline{Q}_k = 0$.

## Main declarations

- `Papers.arxiv_2210_01804.RademacherGrid`,
  `Papers.arxiv_2210_01804.rademacherGridMeasure`,
  `Papers.arxiv_2210_01804.gridWalk`,
  `Papers.arxiv_2210_01804.gridFiltration`.
- `Papers.arxiv_2210_01804.isComplete_rademacherGridMeasure`,
  `Papers.arxiv_2210_01804.isCoordIndepNoise_gridWalk`,
  `Papers.arxiv_2210_01804.isMartingaleDiffNoise_gridWalk`,
  `Papers.arxiv_2210_01804.indep_gridFiltration_futureSigmaField`.
- `Papers.arxiv_2210_01804.setting1_and_repaired_theorem2_joint_nonvacuity`.
- `Papers.arxiv_2210_01804.paperLiteralControl`,
  `Papers.arxiv_2210_01804.singleRiccatiControl`,
  `Papers.arxiv_2210_01804.counterexample_riccati_plus_sign_suboptimal`,
  `Papers.arxiv_2210_01804.counterexample_omitted_mean_field_drift_diffusion_suboptimal`,
  `Papers.arxiv_2210_01804.counterexample_omitted_coupled_riccati_mean_weight_suboptimal`,
  `Papers.arxiv_2210_01804.counterexample_omitted_step_size_variance_suboptimal`.

## Source correspondence

- `\label{set1}` (`main.tex:66-92`): concrete complete probability space and $d$-dimensional
  martingale-difference random walk realizing `(wi)` and `(wii)`.
- Assumption `(J)` (`main.tex:120-121`): indefinite symmetric $\overline{Q}_k, \overline{R}_k$
  examples (`main.tex:116-119`) satisfying $Q_k + \overline{Q}_k \ge 0$ and
  $R_k + \overline{R}_k > 0$.
- `\label{lqp}`, Remark 3 (`main.tex:134-169`): joint non-vacuity and sharp
  counterexamples isolating each discrepancy in `\eqref{ricc}` and the feedback law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2210_01804

/-! ### Complete finite Rademacher grid probability space and random walk -/

/-- Uniform probability measure $\frac{1}{2} \mathrm{count}$ on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.count

private lemma fairCoinMeasure_singleton (b : Bool) :
    fairCoinMeasure ({b} : Set Bool) = 2⁻¹ := by
  simp [fairCoinMeasure]

private lemma fairCoinMeasure_singleton_ne_zero (b : Bool) :
    fairCoinMeasure ({b} : Set Bool) ≠ 0 := by
  rw [fairCoinMeasure_singleton]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

local instance : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by
      ext b
      cases b
      · simp
      · simp
    rw [huniv, measure_union (by simp) MeasurableSet.of_discrete,
      fairCoinMeasure_singleton, fairCoinMeasure_singleton, ENNReal.inv_two_add_inv_two]

/-- Product probability measure on a single $d$-dimensional Rademacher slice `Fin d → Bool`. -/
noncomputable def sliceMeasure (d : ℕ) : Measure (Fin d → Bool) :=
  Measure.pi fun _ ↦ fairCoinMeasure

local instance (d : ℕ) : IsProbabilityMeasure (sliceMeasure d) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma sliceMeasure_singleton_ne_zero {d : ℕ} (s : Fin d → Bool) :
    sliceMeasure d ({s} : Set (Fin d → Bool)) ≠ 0 := by
  have hpi : ({s} : Set (Fin d → Bool)) = Set.univ.pi (fun j ↦ {s j}) := by
    ext x
    simp [funext_iff]
  rw [sliceMeasure, hpi, Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ fairCoinMeasure_singleton_ne_zero (s j)

/-- Sample space of $(N + 1)$ independent $d$-dimensional Rademacher coin slices. -/
abbrev RademacherGrid (N d : ℕ) : Type :=
  Fin (N + 1) → (Fin d → Bool)

/-- Product probability measure on `RademacherGrid N d`. -/
noncomputable def rademacherGridMeasure (N d : ℕ) : Measure (RademacherGrid N d) :=
  Measure.pi fun _ ↦ sliceMeasure d

/-- `rademacherGridMeasure N d` is a probability measure. -/
theorem isProbabilityMeasure_rademacherGridMeasure (N d : ℕ) :
    IsProbabilityMeasure (rademacherGridMeasure N d) :=
  Measure.pi.instIsProbabilityMeasure _

local instance (N d : ℕ) : IsProbabilityMeasure (rademacherGridMeasure N d) :=
  isProbabilityMeasure_rademacherGridMeasure N d

/-- `rademacherGridMeasure N d` is a complete measure (`Measure.IsComplete`), since every subset of
the finite discrete sample space is measurable. -/
theorem isComplete_rademacherGridMeasure (N d : ℕ) :
    (rademacherGridMeasure N d).IsComplete :=
  ⟨fun _ _ ↦ MeasurableSet.of_discrete⟩

local instance (N d : ℕ) : (rademacherGridMeasure N d).IsComplete :=
  isComplete_rademacherGridMeasure N d

/-- Every singleton sample path in `RademacherGrid N d` has strictly positive probability. -/
theorem rademacherGridMeasure_singleton_ne_zero {N d : ℕ} (ω₀ : RademacherGrid N d) :
    rademacherGridMeasure N d ({ω₀} : Set (RademacherGrid N d)) ≠ 0 := by
  have hpi : ({ω₀} : Set (RademacherGrid N d)) = Set.univ.pi (fun i ↦ {ω₀ i}) := by
    ext ω
    simp [funext_iff]
  rw [rademacherGridMeasure, hpi, Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sliceMeasure_singleton_ne_zero (ω₀ i)

/-- On `RademacherGrid N d`, almost-everywhere equality implies pointwise equality at every sample
path $\omega$. -/
theorem eq_of_ae_eq_rademacherGridMeasure {α : Type*} {N d : ℕ}
    {f g : RademacherGrid N d → α}
    (h : f =ᵐ[rademacherGridMeasure N d] g) (ω : RademacherGrid N d) :
    f ω = g ω := by
  by_contra hne
  have hzero : rademacherGridMeasure N d {ω' | f ω' ≠ g ω'} = 0 := ae_iff.mp h
  have hsub : ({ω} : Set (RademacherGrid N d)) ⊆ {ω' | f ω' ≠ g ω'} := by
    intro ω' hω'
    rw [Set.mem_singleton_iff] at hω'
    subst hω'
    exact hne
  have hle := measure_mono_null hsub hzero
  exact rademacherGridMeasure_singleton_ne_zero ω hle

/-- Rademacher sign $\pm 1 \in \mathbb{R}$ associated with a Boolean coin flip. -/
def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
private lemma rademacherSign_sq (b : Bool) : (rademacherSign b) ^ 2 = 1 := by
  cases b
  · norm_num [rademacherSign]
  · norm_num [rademacherSign]

private lemma integral_rademacherSign_fairCoinMeasure :
    ∫ b, rademacherSign b ∂fairCoinMeasure = 0 := by
  rw [integral_fintype Integrable.of_finite]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
  rw [huniv, Finset.sum_pair (by decide : true ≠ false)]
  have ht : fairCoinMeasure.real ({true} : Set Bool) = (2⁻¹ : ℝ) := by
    simp [measureReal_def, fairCoinMeasure_singleton]
  have hf : fairCoinMeasure.real ({false} : Set Bool) = (2⁻¹ : ℝ) := by
    simp [measureReal_def, fairCoinMeasure_singleton]
  rw [ht, hf]
  norm_num [rademacherSign]

/-- Single-step $d$-dimensional Rademacher increment $\sqrt{h} (\pm 1, \ldots, \pm 1)$ at step
$k$. -/
noncomputable def gridIncrement (N d : ℕ) (h : ℝ) (k : ℕ) (ω : RademacherGrid N d) :
    EuclideanSpace ℝ (Fin d) :=
  if hk : k < N + 1 then
    WithLp.toLp 2 (fun j ↦ Real.sqrt h * rademacherSign (ω ⟨k, hk⟩ j))
  else
    0

/-- Cumulative $d$-dimensional scaled Rademacher random walk $w(t_k) = \sum_{i < k} \Delta w_i$ on
`RademacherGrid N d`, starting at $w(t_0) = 0$. -/
noncomputable def gridWalk (N d : ℕ) (h : ℝ) (k : ℕ) (ω : RademacherGrid N d) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.range k, gridIncrement N d h i ω

@[simp]
theorem gridWalk_zero (N d : ℕ) (h : ℝ) :
    gridWalk N d h 0 = fun _ ↦ 0 := by
  ext ω j
  simp [gridWalk]

@[simp]
theorem noiseIncrement_gridWalk (N d : ℕ) (h : ℝ) (k : ℕ) (ω : RademacherGrid N d) :
    noiseIncrement (gridWalk N d h) k ω = gridIncrement N d h k ω := by
  rw [noiseIncrement_def, gridWalk, gridWalk, Finset.sum_range_succ, add_sub_cancel_left]

theorem noiseIncrement_gridWalk_apply {N d : ℕ} (h : ℝ) {k : ℕ} (hk : k ≤ N)
    (ω : RademacherGrid N d) (j : Fin d) :
    noiseIncrement (gridWalk N d h) k ω j =
      Real.sqrt h * rademacherSign (ω ⟨k, Nat.lt_succ_of_le hk⟩ j) := by
  have hk' : k < N + 1 := Nat.lt_succ_of_le hk
  simp [noiseIncrement_gridWalk, gridIncrement, hk']

theorem measurable_gridWalk (N d : ℕ) (h : ℝ) (k : ℕ) :
    Measurable (fun ω ↦ (gridWalk N d h k ω).ofLp) :=
  Measurable.of_discrete

/-- Natural filtration $\mathbb{F}$ generated by `gridWalk N d h` on `RademacherGrid N d`. -/
noncomputable def gridFiltration (N d : ℕ) (h : ℝ) :
    Filtration ℕ (inferInstance : MeasurableSpace (RademacherGrid N d)) :=
  generatedFiltration (gridWalk N d h) (measurable_gridWalk N d h)

private lemma iIndepFun_gridWalk_increments (N d : ℕ) (h : ℝ) :
    iIndepFun (fun (i : Fin (N + 1)) (ω : RademacherGrid N d) ↦
      (noiseIncrement (gridWalk N d h) i.1 ω).ofLp) (rademacherGridMeasure N d) := by
  let X : Fin (N + 1) → (Fin d → Bool) → (Fin d → ℝ) :=
    fun _ slice j ↦ Real.sqrt h * rademacherSign (slice j)
  have hpi : iIndepFun (fun i (ω : RademacherGrid N d) ↦ X i (ω i))
      (rademacherGridMeasure N d) :=
    iIndepFun_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have heq : (fun (i : Fin (N + 1)) (ω : RademacherGrid N d) ↦
      (noiseIncrement (gridWalk N d h) i.1 ω).ofLp) =
      fun i ω ↦ X i (ω i) := by
    ext i ω j
    exact noiseIncrement_gridWalk_apply h (Nat.lt_succ_iff.mp i.2) ω j
  rw [heq]
  exact hpi

/-- Independence of $\mathfrak{F}_k$ and $\widehat{\mathfrak{F}}_k$ for `gridWalk N d h`. -/
theorem indep_gridFiltration_futureSigmaField (N d : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ N) :
    Indep (gridFiltration N d h k) (futureSigmaField N (gridWalk N d h) k)
      (rademacherGridMeasure N d) :=
  indep_generatedFiltration_futureSigmaField (rademacherGridMeasure N d) N (gridWalk N d h)
    (measurable_gridWalk N d h) 0 (gridWalk_zero N d h)
    (iIndepFun_gridWalk_increments N d h) hk

/-- `gridWalk N d h` satisfies the coordinate-independence condition `IsCoordIndepNoise` `(wi)`. -/
theorem isCoordIndepNoise_gridWalk (N d : ℕ) (h : ℝ) :
    IsCoordIndepNoise (rademacherGridMeasure N d) N (gridWalk N d h) := by
  intro k hk
  let idx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let g : Fin d → (Fin d → Bool) → ℝ :=
    fun j slice ↦ Real.sqrt h * rademacherSign (slice j)
  have hg_indep : iIndepFun g (sliceMeasure d) :=
    iIndepFun_pi (X := fun _ b ↦ Real.sqrt h * rademacherSign b)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hmp : MeasurePreserving (Function.eval idx)
      (rademacherGridMeasure N d) (sliceMeasure d) :=
    measurePreserving_eval (fun _ : Fin (N + 1) ↦ sliceMeasure d) idx
  have hf_eq : (fun (j : Fin d) (ω : RademacherGrid N d) ↦
      noiseIncrement (gridWalk N d h) k ω j) =
      fun j ω ↦ g j (ω idx) := by
    ext j ω
    exact noiseIncrement_gridWalk_apply h hk ω j
  rw [hf_eq, iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  have hg_map := (iIndepFun_iff_map_fun_eq_pi_map
    (μ := sliceMeasure d) (f := g) (fun _ ↦ Measurable.of_discrete.aemeasurable)).mp hg_indep
  have hleft : (rademacherGridMeasure N d).map (fun ω j ↦ g j (ω idx)) =
      (sliceMeasure d).map (fun slice j ↦ g j slice) := by
    rw [← hmp.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have hright : (fun j ↦ (rademacherGridMeasure N d).map (fun ω ↦ g j (ω idx))) =
      fun j ↦ (sliceMeasure d).map (g j) := by
    ext j : 1
    rw [← hmp.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hleft, hright, hg_map]

private lemma integral_gridWalk_increment_eq_zero (N d : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ N) :
    ∫ ω, noiseIncrement (gridWalk N d h) k ω ∂(rademacherGridMeasure N d) = 0 := by
  let idx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  apply WithLp.ofLp_injective 2
  ext j
  let evalj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  change evalj (∫ ω, noiseIncrement (gridWalk N d h) k ω ∂(rademacherGridMeasure N d)) = 0
  rw [← evalj.integral_comp_comm Integrable.of_finite]
  have hpt : (fun x ↦ evalj (noiseIncrement (gridWalk N d h) k x)) =
      fun ω ↦ Real.sqrt h * rademacherSign (ω idx j) := by
    ext ω
    exact noiseIncrement_gridWalk_apply h hk ω j
  rw [hpt, integral_const_mul]
  have hmp1 : MeasurePreserving (Function.eval idx)
      (rademacherGridMeasure N d) (sliceMeasure d) :=
    measurePreserving_eval (fun _ : Fin (N + 1) ↦ sliceMeasure d) idx
  have hmp2 : MeasurePreserving (Function.eval j) (sliceMeasure d) fairCoinMeasure :=
    measurePreserving_eval (fun _ : Fin d ↦ fairCoinMeasure) j
  have h1 : (∫ ω, rademacherSign (ω idx j) ∂(rademacherGridMeasure N d)) =
      ∫ slice, rademacherSign (slice j) ∂(sliceMeasure d) := by
    rw [← hmp1.map_eq,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  have h2 : (∫ slice, rademacherSign (slice j) ∂(sliceMeasure d)) =
      ∫ b, rademacherSign b ∂fairCoinMeasure := by
    rw [← hmp2.map_eq,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, h2, integral_rademacherSign_fairCoinMeasure, mul_zero]

private lemma indep_increment_generatedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp))
    (c₀ : EuclideanSpace ℝ (Fin d)) (hw₀ : w 0 = fun _ ↦ c₀)
    (hindep : iIndepFun (fun (i : Fin (N + 1)) (ω : Ω) ↦ (noiseIncrement w i.1 ω).ofLp) P)
    {k : ℕ} (hk : k ≤ N) :
    Indep (MeasurableSpace.comap (fun ω ↦ (noiseIncrement w k ω).ofLp) inferInstance)
      (generatedFiltration w hw k) P := by
  let mInc : Fin (N + 1) → MeasurableSpace Ω :=
    fun i ↦ MeasurableSpace.comap (fun ω ↦ (noiseIncrement w i.1 ω).ofLp) inferInstance
  have hmInc_le : ∀ i : Fin (N + 1), mInc i ≤ mΩ := fun i ↦
    measurable_iff_comap_le.mp ((hw (i.1 + 1)).sub (hw i.1))
  let idx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let S : Set (Fin (N + 1)) := {i | i.1 < k}
  let T : Set (Fin (N + 1)) := {idx}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hiS hiT
    rw [Set.mem_singleton_iff] at hiT
    subst hiT
    change k < k at hiS
    omega
  have hIndepST : Indep (⨆ i ∈ S, mInc i) (⨆ i ∈ T, mInc i) P :=
    indep_iSup_of_disjoint hmInc_le hindep hST
  have htel : ∀ (n : ℕ) (ω : Ω),
      w n ω = w 0 ω + ∑ i ∈ Finset.range n, noiseIncrement w i ω := by
    intro n ω
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, noiseIncrement_def]
      abel
  have hle_filt : generatedFiltration w hw k ≤ ⨆ i ∈ S, mInc i := by
    rw [generatedFiltration_apply]
    by_cases hk0 : k = 0
    · subst hk0
      exact bot_le
    · rw [generatedSigmaField_of_pos w (Nat.pos_of_ne_zero hk0)]
      refine iSup₂_le fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hwm : (fun ω ↦ (w m ω).ofLp) =
          fun ω ↦ c₀.ofLp + ∑ i ∈ Finset.range m, (noiseIncrement w i ω).ofLp := by
        ext ω j
        have hpt := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (htel m ω)
        simpa [hw₀] using hpt
      have hmeas_sum : Measurable[⨆ i ∈ S, mInc i] (fun ω ↦ (w m ω).ofLp) := by
        rw [hwm]
        refine measurable_const.add (Finset.measurable_sum (Finset.range m) fun i hi ↦ ?_)
        rw [Finset.mem_range] at hi
        let iFin : Fin (N + 1) := ⟨i, by omega⟩
        have hiS : iFin ∈ S := by
          change i < k
          omega
        rw [measurable_iff_comap_le]
        exact le_biSup mInc hiS
      exact measurable_iff_comap_le.mp hmeas_sum
  have hle_inc : mInc idx ≤ ⨆ i ∈ T, mInc i :=
    le_biSup mInc (Set.mem_singleton idx)
  exact (indep_of_indep_of_le hIndepST hle_filt hle_inc).symm

private lemma condExp_increment_generatedFiltration_eq_integral {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp))
    (c₀ : EuclideanSpace ℝ (Fin d)) (hw₀ : w 0 = fun _ ↦ c₀)
    (hindep : iIndepFun (fun (i : Fin (N + 1)) (ω : Ω) ↦ (noiseIncrement w i.1 ω).ofLp) P)
    {k : ℕ} (hk : k ≤ N) :
    P[noiseIncrement w k | generatedFiltration w hw k] =ᵐ[P]
      fun _ ↦ ∫ ω, noiseIncrement w k ω ∂P := by
  have hm₁_le :
      MeasurableSpace.comap (fun ω ↦ (noiseIncrement w k ω).ofLp) inferInstance ≤ mΩ :=
    measurable_iff_comap_le.mp ((hw (k + 1)).sub (hw k))
  have hf_m₁ :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (noiseIncrement w k ω).ofLp)
        inferInstance] (noiseIncrement w k) := by
    have hcomap :
        Measurable[MeasurableSpace.comap (fun ω ↦ (noiseIncrement w k ω).ofLp) inferInstance]
          (fun ω ↦ (noiseIncrement w k ω).ofLp) :=
      measurable_iff_comap_le.mpr le_rfl
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      hcomap).stronglyMeasurable
  exact condExp_indep_eq hm₁_le ((generatedFiltration w hw).le k) hf_m₁
    (indep_increment_generatedFiltration P N w hw c₀ hw₀ hindep hk)

/-- `gridWalk N d h` satisfies `IsMartingaleDiffNoise` `(wii)` for every $t_0 \in \mathbb{R}$ and
$h \ge 0$. -/
theorem isMartingaleDiffNoise_gridWalk (N d : ℕ) (t₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    IsMartingaleDiffNoise (rademacherGridMeasure N d) (gridFiltration N d h) t₀ h N
      (gridWalk N d h) := by
  have hwi := isCoordIndepNoise_gridWalk N d h
  have hmeas : ∀ k ≤ N,
      StronglyMeasurable[gridFiltration N d h (k + 1)]
        (noiseIncrement (gridWalk N d h) k) := by
    intro k _
    have hm1 : Measurable[gridFiltration N d h (k + 1)]
        (fun ω ↦ (gridWalk N d h (k + 1) ω).ofLp) :=
      measurable_generatedFiltration_self (gridWalk N d h) (measurable_gridWalk N d h)
        (Nat.le_add_left 1 k)
    have hm0 : Measurable[gridFiltration N d h (k + 1)]
        (fun ω ↦ (gridWalk N d h k ω).ofLp) := by
      by_cases hk0 : k = 0
      · subst hk0
        rw [gridWalk_zero]
        exact measurable_const
      · exact (measurable_generatedFiltration_self (gridWalk N d h) (measurable_gridWalk N d h)
          (Nat.one_le_iff_ne_zero.mpr hk0)).mono
          ((gridFiltration N d h).mono (Nat.le_succ k)) le_rfl
    have hsub : Measurable[gridFiltration N d h (k + 1)]
        (fun ω ↦ (noiseIncrement (gridWalk N d h) k ω).ofLp) := hm1.sub hm0
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      hsub).stronglyMeasurable
  have hmean : ∀ k ≤ N,
      (rademacherGridMeasure N d)[noiseIncrement (gridWalk N d h) k |
        gridFiltration N d h k] =ᵐ[rademacherGridMeasure N d] 0 := by
    intro k hk
    have hce := condExp_increment_generatedFiltration_eq_integral (rademacherGridMeasure N d) N
      (gridWalk N d h) (measurable_gridWalk N d h) 0 (gridWalk_zero N d h)
      (iIndepFun_gridWalk_increments N d h) hk
    rw [integral_gridWalk_increment_eq_zero N d h hk] at hce
    exact hce
  have hvar : ∀ k ≤ N, ∀ j : Fin d,
      (rademacherGridMeasure N d)[fun ω ↦ (noiseIncrement (gridWalk N d h) k ω j) ^ 2 |
        gridFiltration N d h k] =ᵐ[rademacherGridMeasure N d] fun _ ↦ h := by
    intro k hk j
    have hconst : (fun ω ↦ (noiseIncrement (gridWalk N d h) k ω j) ^ 2) = fun _ ↦ h := by
      ext ω
      rw [noiseIncrement_gridWalk_apply h hk ω j, mul_pow, rademacherSign_sq, mul_one,
        Real.sq_sqrt hh]
    rw [hconst, condExp_const ((gridFiltration N d h).le k) h]
  have hlp4 : ∀ k ≤ N, ∀ j : Fin d,
      MemLp (fun ω ↦ noiseIncrement (gridWalk N d h) k ω j) 4 (rademacherGridMeasure N d) := by
    intro k hk j
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (Real.sqrt h) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [noiseIncrement_gridWalk_apply h hk ω j, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg h)]
    have hsign_abs : |rademacherSign (ω ⟨k, Nat.lt_succ_of_le hk⟩ j)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, rademacherSign_sq, Real.sqrt_one]
    rw [hsign_abs, mul_one]
  exact ⟨hmeas, hmean, hvar, hlp4,
    fun k hk m l ↦ covariance_of_coordIndep_and_condMoments (rademacherGridMeasure N d)
      (gridFiltration N d h) t₀ h N (gridWalk N d h) hwi hmean hvar hlp4 hk m l⟩

/-- Canonical one-dimensional scalar noise sequence on `RademacherGrid N 1`. -/
noncomputable def gridScalarNoise (N : ℕ) (h : ℝ) : ℕ → RademacherGrid N 1 → ℝ :=
  scalarDisturbance (gridWalk N 1 h)

/-- `gridScalarNoise N h` satisfies `IsScalarNoiseSequence` for every $h \ge 0$. -/
theorem isScalarNoiseSequence_gridScalarNoise (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    IsScalarNoiseSequence (rademacherGridMeasure N 1) (gridFiltration N 1 h) h N
      (gridScalarNoise N h) :=
  isScalarNoiseSequence_scalarDisturbance (rademacherGridMeasure N 1) (gridFiltration N 1 h)
    0 h N (gridWalk N 1 h) (isMartingaleDiffNoise_gridWalk N 1 0 hh)

/-! ### Multi-step multi-dimensional non-vacuity witness with indefinite mean-field weights -/

/-- Joint non-vacuity witness on a two-step ($N = 2$), two-dimensional ($n = 2, r = 2, d = 2,
h = 1$) mean-field stochastic linear-quadratic system: exhibits a complete probability space,
$2$-dimensional Rademacher noise satisfying `(wi)` and `(wii)`, scalar disturbance satisfying
`IsScalarNoiseSequence`, genuinely indefinite symmetric mean-field weights $\overline{Q}_k,
\overline{R}_k$ (`¬ (Qbar 0).PosSemidef`, `¬ (Rbar 0).PosSemidef`) satisfying `AssumptionJ`, and
closed-loop optimal controls simultaneously witnessing `IsOptimalControl`,
`IsExtendedOptimalControl`, `IsHamiltonianStationary`, `IsPredictable`, and positive
semidefiniteness of `fluctRiccati` and `stdMeanRiccati`. -/
theorem setting1_and_repaired_theorem2_joint_nonvacuity :
    let P := rademacherGridMeasure 2 2
    let ℱ := gridFiltration 2 2 1
    let wVec := gridWalk 2 2 1
    let w : ℕ → RademacherGrid 2 2 → ℝ :=
      fun k ω ↦ if 0 < k then noiseIncrement wVec (k - 1) ω 0 else 0
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 1]
    let Abar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, -1]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 1]
    let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
    let Cbar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![0, 1]
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 1]
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, 2]
    let Qbar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, 3]
    let QN : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    let QbarN : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, 2]
    let Rbar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, 2]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let uhat := stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R 1 w ξ
    let uext := optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar 1 w ξ
    P.IsComplete ∧
    (∀ k ≤ 2, Indep (ℱ k) (futureSigmaField 2 wVec k) P) ∧
    IsCoordIndepNoise P 2 wVec ∧
    IsMartingaleDiffNoise P ℱ 0 1 2 wVec ∧
    IsScalarNoiseSequence P ℱ 1 2 w ∧
    AssumptionJ Q Qbar QN QbarN R Rbar ∧
    ¬ (Qbar 0).PosSemidef ∧
    ¬ (Rbar 0).PosSemidef ∧
    IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ uhat ∧
    IsExtendedOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ uext ∧
    IsHamiltonianStationary P ℱ A Abar B C Cbar D Q Qbar QN R w ξ uhat ∧
    IsPredictable ℱ 2 (stateTrajectory P A Abar B C Cbar D w ξ uhat) ∧
    (∀ k ≤ 2, (fluctRiccati A B C D Q QN R 1 k).PosSemidef ∧
      (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R 1 k).PosSemidef) := by
  intro P ℱ wVec w A Abar B C Cbar D Q Qbar QN QbarN R Rbar ξ uhat uext
  have hh : (0 : ℝ) ≤ 1 := zero_le_one
  have hw_md : IsMartingaleDiffNoise P ℱ 0 1 2 wVec :=
    isMartingaleDiffNoise_gridWalk 2 2 0 hh
  have hw_seq : IsScalarNoiseSequence P ℱ 1 2 w := by
    rcases hw_md with ⟨hmeas, hmean, hvar, hlp4, _⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · let eval0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (0 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
      have heq : w (k + 1) = fun ω ↦ eval0 (noiseIncrement wVec k ω) := by
        ext ω
        simp [w]
        rfl
      rw [heq]
      exact eval0.continuous.comp_stronglyMeasurable (hmeas k hk.le)
    · have heq : w (k + 1) = fun ω ↦ noiseIncrement wVec k ω 0 := by
        ext ω
        simp [w]
      rw [heq]
      exact hlp4 k hk.le 0
    · let eval0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (0 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
      have heq : w (k + 1) = eval0 ∘ noiseIncrement wVec k := by
        ext ω
        simp [w]
        rfl
      rw [heq]
      have hint_inc : Integrable (noiseIncrement wVec k) P := Integrable.of_finite
      have hcomp := eval0.comp_condExp_comm hint_inc (m := ℱ k)
      filter_upwards [hcomp.symm, hmean k hk.le] with ω h₁ h₂
      rw [h₁, Function.comp_apply, h₂, Pi.zero_apply, map_zero, Pi.zero_apply]
    · have heq : (fun ω ↦ (w (k + 1) ω) ^ 2) = fun ω ↦ (noiseIncrement wVec k ω 0) ^ 2 := by
        ext ω
        simp [w]
      rw [heq]
      exact hvar k hk.le 0
  have hJ : AssumptionJ Q Qbar QN QbarN R Rbar := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [QN, Fin.forall_fin_two]
    · dsimp only [QN, QbarN]
      rw [Matrix.diagonal_add, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
      norm_num
    · simp [Q, Fin.forall_fin_two]
    · dsimp only [Q, Qbar]
      rw [Matrix.diagonal_add, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
      norm_num
    · simp [R, Fin.forall_fin_two]
    · dsimp only [R, Rbar]
      rw [Matrix.diagonal_add, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]
      norm_num
  have hQbar_not_psd : ¬ (Qbar 0).PosSemidef := by
    simp [Qbar, Fin.forall_fin_two]
  have hRbar_not_psd : ¬ (Rbar 0).PosSemidef := by
    simp [Rbar, Fin.forall_fin_two]
  have huhat_adm := isAdmissibleControl_stdOptimalFeedbackControl A Abar B C Cbar D Q Qbar QN R
    hw_seq ξ
  exact ⟨isComplete_rademacherGridMeasure 2 2,
    fun _ hk ↦ indep_gridFiltration_futureSigmaField 2 2 1 hk,
    isCoordIndepNoise_gridWalk 2 2 1,
    hw_md,
    hw_seq,
    hJ,
    hQbar_not_psd,
    hRbar_not_psd,
    isOptimalControl_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw_seq ξ,
    isExtendedOptimalControl_optimalFeedbackControl hh A Abar B C Cbar D hJ hw_seq ξ,
    isHamiltonianStationary_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw_seq ξ,
    isPredictable_stateTrajectory P ℱ A Abar B C Cbar D hw_seq ξ huhat_adm,
    fun k _ ↦ ⟨posSemidef_fluctRiccati A B C D hJ hh k,
      posSemidef_stdMeanRiccati A Abar B C Cbar D hJ hh k⟩⟩

/-! ### Closed-loop pure state-feedback controls and strict suboptimality criterion -/

/-- Closed-loop state trajectory driven by a pure linear state-feedback gain sequence
$u_k(\omega) = K_k x_k(\omega)$ (without mean-state correction). -/
noncomputable def stateFeedbackTrajectory {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (K : Fin N → Matrix (Fin r) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0 => fun _ ↦ ξ
  | k + 1 =>
    if hk : k < N then
      let idx : Fin N := ⟨k, hk⟩
      let xk := stateFeedbackTrajectory P A Abar B C Cbar D K w ξ k
      let exk := ∫ ω', xk ω' ∂P
      fun ω ↦
        (A idx).toEuclideanLin (xk ω) +
        (Abar idx).toEuclideanLin exk +
        (B idx).toEuclideanLin ((K idx).toEuclideanLin (xk ω)) +
        w (k + 1) ω •
          ((C idx).toEuclideanLin (xk ω) +
           (Cbar idx).toEuclideanLin exk +
           (D idx).toEuclideanLin ((K idx).toEuclideanLin (xk ω)))
    else
      stateFeedbackTrajectory P A Abar B C Cbar D K w ξ k

/-- Closed-loop pure linear state-feedback control $u_k(\omega) = K_k x_k(\omega)$ generated along
`stateFeedbackTrajectory`. -/
noncomputable def stateFeedbackControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (K : Fin N → Matrix (Fin r) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (k : Fin N) (ω : Ω) : EuclideanSpace ℝ (Fin r) :=
  (K k).toEuclideanLin (stateFeedbackTrajectory P A Abar B C Cbar D K w ξ k.1 ω)

@[simp]
theorem stateFeedbackControl_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ} (hN : 0 < N)
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (K : Fin N → Matrix (Fin r) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    stateFeedbackControl P A Abar B C Cbar D K w ξ ⟨0, hN⟩ ω =
      (K ⟨0, hN⟩).toEuclideanLin ξ :=
  rfl

/-- Every pure linear state-feedback control `stateFeedbackControl` is admissible
(`IsAdmissibleControl`). -/
theorem isAdmissibleControl_stateFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (K : Fin N → Matrix (Fin r) (Fin n) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleControl P ℱ N r (stateFeedbackControl P A Abar B C Cbar D K w ξ) := by
  suffices htraj : ∀ m ≤ N,
      InFilteredL2 P ℱ m (stateFeedbackTrajectory P A Abar B C Cbar D K w ξ m) by
    intro k
    exact (htraj k.1 k.2.le).toEuclideanLin (K k)
  intro m hm
  induction m with
  | zero =>
    exact inFilteredL2_const P ℱ 0 ξ
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have hxm := ih hm_lt.le
    let idx : Fin N := ⟨m, hm_lt⟩
    let xm := stateFeedbackTrajectory P A Abar B C Cbar D K w ξ m
    let exm := ∫ ω', xm ω' ∂P
    have hum : InFilteredL2 P ℱ m (fun ω ↦ (K idx).toEuclideanLin (xm ω)) :=
      hxm.toEuclideanLin (K idx)
    have hdrift_m :=
      ((hxm.toEuclideanLin (A idx)).add
        (inFilteredL2_const P ℱ m ((Abar idx).toEuclideanLin exm))).add
        (hum.toEuclideanLin (B idx))
    have hdrift_succ : InFilteredL2 P ℱ (m + 1) _ :=
      ⟨hdrift_m.1.mono (ℱ.mono (Nat.le_succ m)), hdrift_m.2⟩
    have hdiff_m :=
      ((hxm.toEuclideanLin (C idx)).add
        (inFilteredL2_const P ℱ m ((Cbar idx).toEuclideanLin exm))).add
        (hum.toEuclideanLin (D idx))
    have hdiff_succ := inFilteredL2_smul_scalarNoise hw hm_lt hdiff_m
    have heq : stateFeedbackTrajectory P A Abar B C Cbar D K w ξ (m + 1) =
        fun ω ↦ ((A idx).toEuclideanLin (xm ω) +
          (Abar idx).toEuclideanLin exm +
          (B idx).toEuclideanLin ((K idx).toEuclideanLin (xm ω))) +
          w (m + 1) ω • ((C idx).toEuclideanLin (xm ω) +
            (Cbar idx).toEuclideanLin exm +
            (D idx).toEuclideanLin ((K idx).toEuclideanLin (xm ω))) := by
      funext ω
      simp only [stateFeedbackTrajectory, hm_lt, ↓reduceDIte]
      rfl
    rw [heq]
    exact hdrift_succ.add hdiff_succ

/-- Closed-loop control generated by `paperLiteralFeedbackGain` ($u_k = K_k^{\mathrm{lit}} x_k$). -/
noncomputable def paperLiteralControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Fin N → Ω → EuclideanSpace ℝ (Fin r) :=
  stateFeedbackControl P A Abar B C Cbar D (paperLiteralFeedbackGain A B C D Q QN R) w ξ

/-- Closed-loop control generated by `fluctGain` ($u_k = K_k x_k$, omitting the coupled mean-state
Riccati recursion $\Pi_k$ and mean-state feedback correction). -/
noncomputable def singleRiccatiControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Fin N → Ω → EuclideanSpace ℝ (Fin r) :=
  stateFeedbackControl P A Abar B C Cbar D (fluctGain A B C D Q QN R h) w ξ

/-- At initial step $k = 0$, `stdOptimalFeedbackControl` applies `stdMeanGain` to $\xi$. -/
theorem stdOptimalFeedbackControl_zero_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N n r : ℕ} (hN : 0 < N)
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ ⟨0, hN⟩ ω =
      (stdMeanGain A Abar B C Cbar D Q Qbar QN R h ⟨0, hN⟩).toEuclideanLin ξ := by
  have hx0 : optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h w ξ 0 =
      fun _ ↦ ξ := by
    rw [← stateTrajectory_optimalFeedbackControl, stateTrajectory_zero]
  rw [stdOptimalFeedbackControl_def, optimalFeedbackControl_def, ← stdMeanGain_def]
  change (fluctGain A B C D Q QN R h ⟨0, hN⟩).toEuclideanLin
      (optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h w ξ 0 ω -
        ∫ ω', optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h w ξ 0 ω' ∂P) +
    (stdMeanGain A Abar B C Cbar D Q Qbar QN R h ⟨0, hN⟩).toEuclideanLin
      (∫ ω', optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h w ξ 0 ω' ∂P) =
    (stdMeanGain A Abar B C Cbar D Q Qbar QN R h ⟨0, hN⟩).toEuclideanLin ξ
  rw [hx0]
  simp [integral_const, probReal_univ]

private lemma strict_suboptimal_of_ne_at_zero {N d n r : ℕ} (hN : 0 < N)
    {h : ℝ} (hh : 0 ≤ h)
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → RademacherGrid N d → ℝ}
    (hw : IsScalarNoiseSequence (rademacherGridMeasure N d) (gridFiltration N d h) h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → RademacherGrid N d → EuclideanSpace ℝ (Fin r)}
    (hu : IsAdmissibleControl (rademacherGridMeasure N d) (gridFiltration N d h) N r u)
    (ω₀ : RademacherGrid N d) (j : Fin r)
    (hne : u ⟨0, hN⟩ ω₀ j ≠
      stdOptimalFeedbackControl (rademacherGridMeasure N d) A Abar B C Cbar D Q Qbar QN R
        h w ξ ⟨0, hN⟩ ω₀ j) :
    costFunctional (rademacherGridMeasure N d) A Abar B C Cbar D Q Qbar QN R w ξ
        (stdOptimalFeedbackControl (rademacherGridMeasure N d) A Abar B C Cbar D Q Qbar QN R
          h w ξ) <
      costFunctional (rademacherGridMeasure N d) A Abar B C Cbar D Q Qbar QN R w ξ u ∧
    ¬ IsOptimalControl (rademacherGridMeasure N d) (gridFiltration N d h)
        A Abar B C Cbar D Q Qbar QN R w ξ u := by
  let P := rademacherGridMeasure N d
  let ℱ := gridFiltration N d h
  let uhat := stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ
  have huhat_opt := isOptimalControl_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ
  have hnot_opt : ¬ IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u := by
    intro hopt
    have hae := ((isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ
      hw ξ u).mp hopt).2 ⟨0, hN⟩
    have hpt := eq_of_ae_eq_rademacherGridMeasure hae ω₀
    exact hne (congr_arg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) hpt)
  have hlt : costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ uhat <
      costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u := by
    refine lt_of_le_of_ne (huhat_opt.2 u hu) ?_
    intro heq
    apply hnot_opt
    refine ⟨hu, fun v hv ↦ ?_⟩
    rw [← heq]
    exact huhat_opt.2 v hv
  exact ⟨hlt, hnot_opt⟩

/-! ### Helper algebra for $1 \times 1$ real matrices (`mat1`) -/

/-- $1 \times 1$ real matrix $[c] \in \mathbb{R}^{1 \times 1}$. -/
def mat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ c

private lemma mat1_eq_diagonal (a : ℝ) : mat1 a = Matrix.diagonal (fun _ ↦ a) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_transpose (a : ℝ) : (mat1 a)ᵀ = mat1 a := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_add (a b : ℝ) : mat1 a + mat1 b = mat1 (a + b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_sub (a b : ℝ) : mat1 a - mat1 b = mat1 (a - b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_neg (a : ℝ) : -mat1 a = mat1 (-a) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_smul (c a : ℝ) : c • mat1 a = mat1 (c * a) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_mul (a b : ℝ) : mat1 a * mat1 b = mat1 (a * b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1, Matrix.mul_apply]

@[simp]
private lemma mat1_apply (a : ℝ) (i j : Fin 1) : mat1 a i j = a :=
  rfl

@[simp]
private lemma diagonal_eq_mat1 (f : Fin 1 → ℝ) : Matrix.diagonal f = mat1 (f 0) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma zero_eq_mat1 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = mat1 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat1]

@[simp]
private lemma mat1_posSemidef_iff (a : ℝ) : (mat1 a).PosSemidef ↔ 0 ≤ a := by
  rw [mat1_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

@[simp]
private lemma mat1_posDef_iff (a : ℝ) : (mat1 a).PosDef ↔ 0 < a := by
  rw [mat1_eq_diagonal, Matrix.posDef_diagonal_iff]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

private lemma mat1_toEuclideanLin_apply (a c : ℝ) :
    (mat1 a).toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ c) 0 = a * c := by
  simp [mat1, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

@[simp]
private lemma twoWeightHessian_mat1 (b d u h p pi : ℝ) :
    twoWeightHessian (mat1 b) (mat1 d) (mat1 u) h (mat1 p) (mat1 pi) =
      mat1 (u + b * pi * b + h * (d * p * d)) := by
  rw [twoWeightHessian_def]
  simp

@[simp]
private lemma twoWeightCross_mat1 (m b l d h p pi : ℝ) :
    twoWeightCross (mat1 m) (mat1 b) (mat1 l) (mat1 d) h (mat1 p) (mat1 pi) =
      mat1 (b * pi * m + h * (d * p * l)) := by
  rw [twoWeightCross_def]
  simp

@[simp]
private lemma twoWeightGain_mat1 (m b l d u h p pi : ℝ) :
    twoWeightGain (mat1 m) (mat1 b) (mat1 l) (mat1 d) (mat1 u) h (mat1 p) (mat1 pi) =
      mat1 (-(u + b * pi * b + h * (d * p * d))⁻¹ * (b * pi * m + h * (d * p * l))) := by
  rw [twoWeightGain_def]
  simp

@[simp]
private lemma twoWeightRiccatiStep_mat1 (m b l d s u h p pi : ℝ) :
    twoWeightRiccatiStep (mat1 m) (mat1 b) (mat1 l) (mat1 d) (mat1 s) (mat1 u) h
      (mat1 p) (mat1 pi) =
      mat1 (s + m * pi * m + h * (l * p * l) -
        (b * pi * m + h * (d * p * l)) *
          (u + b * pi * b + h * (d * p * d))⁻¹ *
          (b * pi * m + h * (d * p * l))) := by
  rw [twoWeightRiccatiStep_def]
  simp

/-! ### Four compiled counterexamples on exact shared definitions -/

/-- **Counterexample 1 (`+` sign before $H_k^{\intercal} W_k^{-1} H_k$)**: on the two-step
($N = 2$), scalar ($n = r = d = 1$), unit-step ($h = 1$), classical non-mean-field
($\overline{A}_k = \overline{C}_k = \overline{Q}_k = 0$) system $x_{k+1} = x_k + u_k$ with terminal
cost $x_2^2 + \sum_{k=0}^1 u_k^2$ and initial state $\xi = 1$, `paperLiteralControl` produces
$u_0^{\mathrm{lit}} = -3/5$ instead of the unique optimal control $\widehat{u}_0 = -1/3$, and is
strictly suboptimal (`¬ IsOptimalControl` and `costFunctional ... uhat < costFunctional ...
u_lit`). -/
theorem counterexample_riccati_plus_sign_suboptimal :
    let P := rademacherGridMeasure 2 1
    let ℱ := gridFiltration 2 1 1
    let w := gridScalarNoise 2 1
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 1
    let Z : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 0
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 1
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let u_lit := paperLiteralControl P A Z B Z Z Z Z QN R w ξ
    let uhat := stdOptimalFeedbackControl P A Z B Z Z Z Z Z QN R 1 w ξ
    AssumptionJ Z Z QN (mat1 0) R Z ∧
    IsAdmissibleControl P ℱ 2 1 u_lit ∧
    costFunctional P A Z B Z Z Z Z Z QN R w ξ uhat <
      costFunctional P A Z B Z Z Z Z Z QN R w ξ u_lit ∧
    ¬ IsOptimalControl P ℱ A Z B Z Z Z Z Z QN R w ξ u_lit := by
  intro P ℱ w A Z B QN R ξ u_lit uhat
  have hh : (0 : ℝ) ≤ 1 := zero_le_one
  have hw := isScalarNoiseSequence_gridScalarNoise 2 hh
  have hJ : AssumptionJ Z Z QN (mat1 0) R Z := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [QN]
    · simp [QN]
    · simp [Z]
    · simp [Z]
    · simp [R]
    · simp [R, Z]
  have hu_lit : IsAdmissibleControl P ℱ 2 1 u_lit :=
    isAdmissibleControl_stateFeedbackControl A Z B Z Z Z _ hw ξ
  -- Compute paperLiteralRiccati at k = 1 (= 3/2) and paperLiteralFeedbackGain at k = 0 (= -3/5)
  have hPlit1 : paperLiteralRiccati A B Z Z Z QN R 1 = mat1 (3 / 2) := by
    rw [paperLiteralRiccati_step A B Z Z Z QN R (by norm_num : 1 < 2), paperLiteralRiccati_terminal]
    dsimp only [A, B, Z, QN, R]
    simp
    norm_num
  have hKlit0 : paperLiteralFeedbackGain A B Z Z Z QN R ⟨0, by norm_num⟩ = mat1 (-3 / 5) := by
    rw [paperLiteralFeedbackGain_def, show (⟨0, by norm_num⟩ : Fin 2).1 + 1 = 1 from rfl, hPlit1]
    dsimp only [A, B, Z, R]
    simp
    norm_num
  -- Compute fluctRiccati / stdMeanRiccati at k = 1 (= 1/2) and stdMeanGain at k = 0 (= -1/3)
  have hP1 : fluctRiccati A B Z Z Z QN R 1 1 = mat1 (1 / 2) := by
    rw [fluctRiccati_step A B Z Z Z QN R 1 (by norm_num : 1 < 2), fluctRiccati_terminal]
    dsimp only [A, B, Z, QN, R]
    simp
    norm_num
  have hPi1 : meanRiccati A Z B Z Z Z Z Z QN 0 R (fun _ ↦ 0) 1 1 = mat1 (1 / 2) := by
    rw [meanRiccati_step A Z B Z Z Z Z Z QN 0 R (fun _ ↦ 0) 1 (by norm_num : 1 < 2),
      fluctRiccati_terminal, meanRiccati_terminal]
    dsimp only [A, B, Z, QN, R]
    simp
    norm_num
  have hKopt0 : stdMeanGain A Z B Z Z Z Z Z QN R 1 ⟨0, by norm_num⟩ = mat1 (-1 / 3) := by
    rw [stdMeanGain_def, meanGain_def, show (⟨0, by norm_num⟩ : Fin 2).1 + 1 = 1 from rfl,
      hP1, hPi1]
    dsimp only [A, B, Z, R]
    simp
    norm_num
  let ω₀ : RademacherGrid 2 1 := fun _ _ ↦ true
  have hne : u_lit ⟨0, by norm_num⟩ ω₀ 0 ≠ uhat ⟨0, by norm_num⟩ ω₀ 0 := by
    have h1 : u_lit ⟨0, by norm_num⟩ ω₀ 0 = -3 / 5 := by
      dsimp only [u_lit, paperLiteralControl, ξ]
      rw [stateFeedbackControl_zero P (by norm_num) A Z B Z Z Z _ w, hKlit0,
        mat1_toEuclideanLin_apply]
      norm_num
    have h2 : uhat ⟨0, by norm_num⟩ ω₀ 0 = -1 / 3 := by
      dsimp only [uhat, ξ]
      rw [stdOptimalFeedbackControl_zero_apply P (by norm_num) A Z B Z Z Z Z Z QN R 1 w,
        hKopt0, mat1_toEuclideanLin_apply]
      norm_num
    rw [h1, h2]
    norm_num
  obtain ⟨hlt, hnot⟩ := strict_suboptimal_of_ne_at_zero (by norm_num) hh A Z B Z Z Z hJ hw
    ξ hu_lit ω₀ 0 hne
  exact ⟨hJ, hu_lit, hlt, hnot⟩

/-- **Counterexample 2 (omitted mean-field drift $\overline{A}_k$ and diffusion $\overline{C}_k$)**:
at $N = 1, n = r = d = 1, h = 1$ with $A_0 = \overline{A}_0 = B_0 = \overline{C}_0 = D_0 = Q_1 =
R_0 = [1]$ and $C_0 = Q_0 = \overline{Q}_0 = [0]$, `paperLiteralControl` ignores $\overline{A}_0,
\overline{C}_0$ and chooses $u_0^{\mathrm{lit}} = -1/3$ instead of $\widehat{u}_0 = -1$, resulting
in strict suboptimality. -/
theorem counterexample_omitted_mean_field_drift_diffusion_suboptimal :
    let P := rademacherGridMeasure 1 1
    let ℱ := gridFiltration 1 1 1
    let w := gridScalarNoise 1 1
    let One : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 1
    let Z : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 0
    let QN : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let u_lit := paperLiteralControl P One One One Z One One Z QN One w ξ
    let uhat := stdOptimalFeedbackControl P One One One Z One One Z Z QN One 1 w ξ
    AssumptionJ Z Z QN (mat1 0) One Z ∧
    IsAdmissibleControl P ℱ 1 1 u_lit ∧
    costFunctional P One One One Z One One Z Z QN One w ξ uhat <
      costFunctional P One One One Z One One Z Z QN One w ξ u_lit ∧
    ¬ IsOptimalControl P ℱ One One One Z One One Z Z QN One w ξ u_lit := by
  intro P ℱ w One Z QN ξ u_lit uhat
  have hh : (0 : ℝ) ≤ 1 := zero_le_one
  have hw := isScalarNoiseSequence_gridScalarNoise 1 hh
  have hJ : AssumptionJ Z Z QN (mat1 0) One Z := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [QN]
    · simp [QN]
    · simp [Z]
    · simp [Z]
    · simp [One]
    · simp [One, Z]
  have hu_lit : IsAdmissibleControl P ℱ 1 1 u_lit :=
    isAdmissibleControl_stateFeedbackControl One One One Z One One _ hw ξ
  have hKlit0 : paperLiteralFeedbackGain One One Z One Z QN One ⟨0, by norm_num⟩ =
      mat1 (-1 / 3) := by
    rw [paperLiteralFeedbackGain_def, show (⟨0, by norm_num⟩ : Fin 1).1 + 1 = 1 from rfl,
      paperLiteralRiccati_terminal]
    dsimp only [One, Z, QN]
    simp
    norm_num
  have hKopt0 : stdMeanGain One One One Z One One Z Z QN One 1 ⟨0, by norm_num⟩ = mat1 (-1) := by
    rw [stdMeanGain_def, meanGain_def, show (⟨0, by norm_num⟩ : Fin 1).1 + 1 = 1 from rfl,
      fluctRiccati_terminal, meanRiccati_terminal]
    dsimp only [One, Z, QN]
    simp
    norm_num
  let ω₀ : RademacherGrid 1 1 := fun _ _ ↦ true
  have hne : u_lit ⟨0, by norm_num⟩ ω₀ 0 ≠ uhat ⟨0, by norm_num⟩ ω₀ 0 := by
    have h1 : u_lit ⟨0, by norm_num⟩ ω₀ 0 = -1 / 3 := by
      dsimp only [u_lit, paperLiteralControl, ξ]
      rw [stateFeedbackControl_zero P (by norm_num) One One One Z One One _ w, hKlit0,
        mat1_toEuclideanLin_apply]
      norm_num
    have h2 : uhat ⟨0, by norm_num⟩ ω₀ 0 = -1 := by
      dsimp only [uhat, ξ]
      rw [stdOptimalFeedbackControl_zero_apply P (by norm_num) One One One Z One One Z Z QN One 1 w,
        hKopt0, mat1_toEuclideanLin_apply]
      norm_num
    rw [h1, h2]
    norm_num
  obtain ⟨hlt, hnot⟩ := strict_suboptimal_of_ne_at_zero (by norm_num) hh One One One Z One One
    hJ hw ξ hu_lit ω₀ 0 hne
  exact ⟨hJ, hu_lit, hlt, hnot⟩

/-- **Counterexample 3 (omitted coupled mean Riccati sequence $\Pi_k$ when $\overline{Q}_k \neq
0$)**: at $N = 2, n = r = d = 1, h = 1$ with $\overline{A}_k = \overline{C}_k = 0$ and $A_k = B_k =
Q_k = \overline{Q}_k = R_k = [1], C_k = D_k = Q_2 = [0]$, even with the `-` sign in $P_k$,
`singleRiccatiControl` (driven solely by $P_k$ without $\Pi_k$) chooses $u_0^{\mathrm{single}} =
-1/2$ instead of $\widehat{u}_0 = -2/3$, and is strictly suboptimal. -/
theorem counterexample_omitted_coupled_riccati_mean_weight_suboptimal :
    let P := rademacherGridMeasure 2 1
    let ℱ := gridFiltration 2 1 1
    let w := gridScalarNoise 2 1
    let One : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 1
    let Z : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 0
    let QN : Matrix (Fin 1) (Fin 1) ℝ := mat1 0
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let u_single := singleRiccatiControl P One Z One Z Z Z One QN One 1 w ξ
    let uhat := stdOptimalFeedbackControl P One Z One Z Z Z One One QN One 1 w ξ
    AssumptionJ One One QN (mat1 0) One Z ∧
    IsAdmissibleControl P ℱ 2 1 u_single ∧
    costFunctional P One Z One Z Z Z One One QN One w ξ uhat <
      costFunctional P One Z One Z Z Z One One QN One w ξ u_single ∧
    ¬ IsOptimalControl P ℱ One Z One Z Z Z One One QN One w ξ u_single := by
  intro P ℱ w One Z QN ξ u_single uhat
  have hh : (0 : ℝ) ≤ 1 := zero_le_one
  have hw := isScalarNoiseSequence_gridScalarNoise 2 hh
  have hJ : AssumptionJ One One QN (mat1 0) One Z := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [QN]
    · simp [QN]
    · simp [One]
    · simp [One]
    · simp [One]
    · simp [One, Z]
  have hu_single : IsAdmissibleControl P ℱ 2 1 u_single :=
    isAdmissibleControl_stateFeedbackControl One Z One Z Z Z _ hw ξ
  have hP1 : fluctRiccati One One Z Z One QN One 1 1 = mat1 1 := by
    rw [fluctRiccati_step One One Z Z One QN One 1 (by norm_num : 1 < 2), fluctRiccati_terminal]
    dsimp only [One, Z, QN]
    simp
  have hPi1 : meanRiccati One Z One Z Z Z One One QN 0 One (fun _ ↦ 0) 1 1 = mat1 2 := by
    rw [meanRiccati_step One Z One Z Z Z One One QN 0 One (fun _ ↦ 0) 1 (by norm_num : 1 < 2),
      fluctRiccati_terminal, meanRiccati_terminal]
    dsimp only [One, Z, QN]
    simp
    norm_num
  have hKsingle0 : fluctGain One One Z Z One QN One 1 ⟨0, by norm_num⟩ = mat1 (-1 / 2) := by
    rw [fluctGain_def, show (⟨0, by norm_num⟩ : Fin 2).1 + 1 = 1 from rfl, hP1]
    dsimp only [One, Z]
    simp
    norm_num
  have hKopt0 : stdMeanGain One Z One Z Z Z One One QN One 1 ⟨0, by norm_num⟩ = mat1 (-2 / 3) := by
    rw [stdMeanGain_def, meanGain_def, show (⟨0, by norm_num⟩ : Fin 2).1 + 1 = 1 from rfl,
      hP1, hPi1]
    dsimp only [One, Z]
    simp
    norm_num
  let ω₀ : RademacherGrid 2 1 := fun _ _ ↦ true
  have hne : u_single ⟨0, by norm_num⟩ ω₀ 0 ≠ uhat ⟨0, by norm_num⟩ ω₀ 0 := by
    have h1 : u_single ⟨0, by norm_num⟩ ω₀ 0 = -1 / 2 := by
      dsimp only [u_single, singleRiccatiControl, ξ]
      rw [stateFeedbackControl_zero P (by norm_num) One Z One Z Z Z _ w, hKsingle0,
        mat1_toEuclideanLin_apply]
      norm_num
    have h2 : uhat ⟨0, by norm_num⟩ ω₀ 0 = -2 / 3 := by
      dsimp only [uhat, ξ]
      rw [stdOptimalFeedbackControl_zero_apply P (by norm_num) One Z One Z Z Z One One QN One 1 w,
        hKopt0, mat1_toEuclideanLin_apply]
      norm_num
    rw [h1, h2]
    norm_num
  obtain ⟨hlt, hnot⟩ := strict_suboptimal_of_ne_at_zero (by norm_num) hh One Z One Z Z Z
    hJ hw ξ hu_single ω₀ 0 hne
  exact ⟨hJ, hu_single, hlt, hnot⟩

/-- **Counterexample 4 (omitted step-variance factor $h > 0$ when $h \neq 1$)**: at $N = 1, n = r =
d = 1$ with step variance $h = 2$, $\overline{A}_0 = \overline{C}_0 = \overline{Q}_0 = Q_0 = A_0 =
B_0 = [0]$, and $C_0 = D_0 = Q_1 = R_0 = [1]$, `paperLiteralControl` (omitting $h$) chooses
$u_0^{\mathrm{lit}} = -1/2$ instead of $\widehat{u}_0 = -2/3$, and is strictly suboptimal. -/
theorem counterexample_omitted_step_size_variance_suboptimal :
    let P := rademacherGridMeasure 1 1
    let ℱ := gridFiltration 1 1 2
    let w := gridScalarNoise 1 2
    let One : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 1
    let Z : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 0
    let QN : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let u_lit := paperLiteralControl P Z Z Z One Z One Z QN One w ξ
    let uhat := stdOptimalFeedbackControl P Z Z Z One Z One Z Z QN One 2 w ξ
    AssumptionJ Z Z QN (mat1 0) One Z ∧
    IsAdmissibleControl P ℱ 1 1 u_lit ∧
    costFunctional P Z Z Z One Z One Z Z QN One w ξ uhat <
      costFunctional P Z Z Z One Z One Z Z QN One w ξ u_lit ∧
    ¬ IsOptimalControl P ℱ Z Z Z One Z One Z Z QN One w ξ u_lit := by
  intro P ℱ w One Z QN ξ u_lit uhat
  have hh : (0 : ℝ) ≤ 2 := by norm_num
  have hw := isScalarNoiseSequence_gridScalarNoise 1 hh
  have hJ : AssumptionJ Z Z QN (mat1 0) One Z := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [QN]
    · simp [QN]
    · simp [Z]
    · simp [Z]
    · simp [One]
    · simp [One, Z]
  have hu_lit : IsAdmissibleControl P ℱ 1 1 u_lit :=
    isAdmissibleControl_stateFeedbackControl Z Z Z One Z One _ hw ξ
  have hKlit0 : paperLiteralFeedbackGain Z Z One One Z QN One ⟨0, by norm_num⟩ = mat1 (-1 / 2) := by
    rw [paperLiteralFeedbackGain_def, show (⟨0, by norm_num⟩ : Fin 1).1 + 1 = 1 from rfl,
      paperLiteralRiccati_terminal]
    dsimp only [One, Z, QN]
    simp
    norm_num
  have hKopt0 : stdMeanGain Z Z Z One Z One Z Z QN One 2 ⟨0, by norm_num⟩ = mat1 (-2 / 3) := by
    rw [stdMeanGain_def, meanGain_def, show (⟨0, by norm_num⟩ : Fin 1).1 + 1 = 1 from rfl,
      fluctRiccati_terminal, meanRiccati_terminal]
    dsimp only [One, Z, QN]
    simp
    norm_num
  let ω₀ : RademacherGrid 1 1 := fun _ _ ↦ true
  have hne : u_lit ⟨0, by norm_num⟩ ω₀ 0 ≠ uhat ⟨0, by norm_num⟩ ω₀ 0 := by
    have h1 : u_lit ⟨0, by norm_num⟩ ω₀ 0 = -1 / 2 := by
      dsimp only [u_lit, paperLiteralControl, ξ]
      rw [stateFeedbackControl_zero P (by norm_num) Z Z Z One Z One _ w, hKlit0,
        mat1_toEuclideanLin_apply]
      norm_num
    have h2 : uhat ⟨0, by norm_num⟩ ω₀ 0 = -2 / 3 := by
      dsimp only [uhat, ξ]
      rw [stdOptimalFeedbackControl_zero_apply P (by norm_num) Z Z Z One Z One Z Z QN One 2 w,
        hKopt0, mat1_toEuclideanLin_apply]
      norm_num
    rw [h1, h2]
    norm_num
  obtain ⟨hlt, hnot⟩ := strict_suboptimal_of_ne_at_zero (by norm_num) hh Z Z Z One Z One
    hJ hw ξ hu_lit ω₀ 0 hne
  exact ⟨hJ, hu_lit, hlt, hnot⟩

end Papers.arxiv_2210_01804
