module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.AdjointError
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import PaperLib.NumericalAnalysis.FiniteElement.SobolevDivergence
public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Stationary Advection-Diffusion Application (`arXiv:2206.02905`, §5.5)

This module formalizes the two-dimensional stationary advection-diffusion equation in Section
5.5 of Jehanzeb Chaudhry and Zachary Stevens,
*Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations* (`arXiv:2206.02905`),
verified under standard Lean axioms:

- Rectangular domain `advDiffRect = (0, 3) × (0, 1) ⊆ ℝ²`, advection field `b = (w, 0)^T`,
  compactly supported interior source `f`, and indicator QoI weight `ψ` on
  `(1, 3/2) × (1/3, 2/3)`.
- Weak primal and adjoint formulations on `TauCeti.W1p0 volume advDiffRect 2`, Sobolev product
  integration by parts via test-function density (`advDiff_w1p0_ibp`), weak divergence identity
  (`advDiff_divergence_inner_eq`), derivation of `\eqref{eq:adv_error_rep}`
  (`adv_diff_standard_error_representation`), Lax–Milgram existence and uniqueness for both the
  primal and adjoint problems (`existsUnique_isAdvDiffWeakSolution`,
  `existsUnique_isAdvDiffAdjointWeakSolution`), and non-degenerate witnesses
  (`exists_advDiffRect_nonzero_bubble`, `exists_advDiff_solution_witness`).

## Main declarations

- `Papers.arxiv_2206_02905.advDiffRectSet`, `Papers.arxiv_2206_02905.advDiffRect`,
  `Papers.arxiv_2206_02905.isOpen_advDiffRectSet`,
  `Papers.arxiv_2206_02905.isBounded_advDiffRect`,
  `Papers.arxiv_2206_02905.nonempty_advDiffRect`,
  `Papers.arxiv_2206_02905.advDiffVelocity`, `Papers.arxiv_2206_02905.advDiffSource`,
  `Papers.arxiv_2206_02905.advDiffQoIWeight`, `Papers.arxiv_2206_02905.advDiffSource_memLp`,
  `Papers.arxiv_2206_02905.advDiffQoIWeight_memLp`, `Papers.arxiv_2206_02905.advDiffWeakForm`,
  `Papers.arxiv_2206_02905.IsAdvDiffWeakSolution`,
  `Papers.arxiv_2206_02905.IsAdvDiffAdjointWeakSolution`,
  `Papers.arxiv_2206_02905.advDiff_w1p0_ibp`,
  `Papers.arxiv_2206_02905.advDiff_divergence_inner_eq`,
  `Papers.arxiv_2206_02905.adv_diff_standard_error_representation`,
  `Papers.arxiv_2206_02905.exists_advDiffRect_nonzero_bubble`,
  `Papers.arxiv_2206_02905.isWeakSolutionDirichlet_neg_iff_isAdvDiffWeakSolution`,
  `Papers.arxiv_2206_02905.isWeakSolutionDirichlet_iff_isAdvDiffAdjointWeakSolution`,
  `Papers.arxiv_2206_02905.existsUnique_isAdvDiffWeakSolution`,
  `Papers.arxiv_2206_02905.existsUnique_isAdvDiffAdjointWeakSolution`,
  `Papers.arxiv_2206_02905.exists_advDiff_solution_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 5.5
  (`main.tex:1154-1191`): stationary advection-diffusion problem on
  `(0, 3) × (0, 1)`, Sobolev integration by parts, and error representation.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Set TopologicalSpace Filter TauCeti
open scoped RealInnerProductSpace Topology ContDiff Distributions

/-! ### Section 5.5: Stationary Advection-Diffusion Equation -/

section AdvectionDiffusion

/-- Open rectangular spatial domain `Ω = (0, 3) × (0, 1) ⊆ ℝ²` (`\eqref{eq:adv_diff}`,
`main.tex:1159`). -/
def advDiffRectSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1)}

lemma advDiffRectSet_def :
    advDiffRectSet =
      {x | (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1)} := by
  rfl

@[simp, grind =]
lemma mem_advDiffRectSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ advDiffRectSet ↔ (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1) := by
  rfl

/-- Openness of `advDiffRectSet`. -/
theorem isOpen_advDiffRectSet : IsOpen advDiffRectSet := by
  have heq : advDiffRectSet =
      ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Ioo 0 3) ∩
        ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Ioo 0 1) := by
    ext x; simp
  rw [heq]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Bundled open domain `Ω = (0, 3) × (0, 1)` as `TopologicalSpace.Opens`. -/
def advDiffRect : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨advDiffRectSet, isOpen_advDiffRectSet⟩

lemma advDiffRect_def : advDiffRect = ⟨advDiffRectSet, isOpen_advDiffRectSet⟩ := by rfl

@[simp, grind =]
lemma mem_advDiffRect_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ advDiffRect ↔ (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1) := by
  rfl

/-- Boundedness of `advDiffRect`. -/
theorem isBounded_advDiffRect :
    Bornology.IsBounded (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
    fun x hx ↦ ?_
  change (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1) at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  exact le_of_sq_le_sq hsq (by norm_num)

/-- Nonemptiness of `advDiffRect`. -/
theorem nonempty_advDiffRect : (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1, 1 / 2], ?_⟩
  change (0 < (WithLp.toLp 2 ![1, 1 / 2]).ofLp 0 ∧ (WithLp.toLp 2 ![1, 1 / 2]).ofLp 0 < 3) ∧
    (0 < (WithLp.toLp 2 ![1, 1 / 2]).ofLp 1 ∧ (WithLp.toLp 2 ![1, 1 / 2]).ofLp 1 < 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Constant advection velocity field `b = (w, 0)^T` (`main.tex:1163`). -/
noncomputable def advDiffVelocity (w : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w, 0]

lemma advDiffVelocity_def (w : ℝ) : advDiffVelocity w = WithLp.toLp 2 ![w, 0] := by rfl

@[simp, grind =]
lemma advDiffVelocity_ofLp_zero (w : ℝ) : (advDiffVelocity w).ofLp 0 = w := by
  simp [advDiffVelocity]

@[simp, grind =]
lemma advDiffVelocity_ofLp_one (w : ℝ) : (advDiffVelocity w).ofLp 1 = 0 := by
  simp [advDiffVelocity]

/-- Compactly supported interior source term `f` (`main.tex:1164-1168`):
`10000 (x - 1)(x - 5/2)(y - 1/6)(y - 5/6)` on `[1, 5/2] × [1/6, 5/6]` and `0` elsewhere. -/
noncomputable def advDiffSource (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if (1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 5 / 2) ∧ (1 / 6 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 5 / 6) then
    10000 * (x.ofLp 0 - 1) * (x.ofLp 0 - 5 / 2) * (x.ofLp 1 - 1 / 6) * (x.ofLp 1 - 5 / 6)
  else 0

lemma advDiffSource_def :
    advDiffSource = fun x ↦ by
      classical
      exact if (1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 5 / 2) ∧ (1 / 6 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 5 / 6) then
        10000 * (x.ofLp 0 - 1) * (x.ofLp 0 - 5 / 2) * (x.ofLp 1 - 1 / 6) * (x.ofLp 1 - 5 / 6)
      else 0 := by
  rfl

/-- Indicator QoI weight `ψ` on `(1, 3/2) × (1/3, 2/3)` (`main.tex:1176-1179`). -/
noncomputable def advDiffQoIWeight (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if (1 < x.ofLp 0 ∧ x.ofLp 0 < 3 / 2) ∧ (1 / 3 < x.ofLp 1 ∧ x.ofLp 1 < 2 / 3) then 1 else 0

lemma advDiffQoIWeight_def :
    advDiffQoIWeight = fun x ↦ by
      classical
      exact if (1 < x.ofLp 0 ∧ x.ofLp 0 < 3 / 2) ∧ (1 / 3 < x.ofLp 1 ∧ x.ofLp 1 < 2 / 3) then
        1 else 0 := by
  rfl

/-- Square-integrability (`MemLp · 2`) of `advDiffSource` on `advDiffRect`. -/
theorem advDiffSource_memLp :
    MemLp advDiffSource 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_advDiffRect.measure_lt_top⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 5 / 2) ∧ (1 / 6 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 5 / 6)}
  have hS : MeasurableSet S := by
    have heq : S = ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Icc 1 (5 / 2)) ∩
        ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Icc (1 / 6) (5 / 6)) := by
      ext x; simp [S]
    rw [heq]
    exact (measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    10000 * (x.ofLp 0 - 1) * (x.ofLp 0 - 5 / 2) * (x.ofLp 1 - 1 / 6) * (x.ofLp 1 - 5 / 6)
  have hp_cont : Continuous p := by
    have hp0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hp1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (((continuous_const.mul (hp0.sub continuous_const)).mul (hp0.sub continuous_const)).mul
      (hp1.sub continuous_const)).mul (hp1.sub continuous_const)
  have hmeas : AEStronglyMeasurable advDiffSource
      (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hind : advDiffSource = S.indicator p := by
      funext x
      dsimp only [advDiffSource]
      split_ifs with h
      · exact (Set.indicator_of_mem h p).symm
      · exact (Set.indicator_of_notMem h p).symm
    rw [hind]
    exact hp_cont.aestronglyMeasurable.indicator hS
  refine @MemLp.of_bound _ _ _ _ _ _ hfin _ hmeas 100000
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [advDiffSource]
  split_ifs with hx
  · rw [Real.norm_eq_abs]
    have h1 : |x.ofLp 0 - 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |x.ofLp 0 - 5 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |x.ofLp 1 - 1 / 6| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : |x.ofLp 1 - 5 / 6| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h12 : |x.ofLp 0 - 1| * |x.ofLp 0 - 5 / 2| ≤ 9 / 4 := by
      nlinarith [abs_nonneg (x.ofLp 0 - 1), abs_nonneg (x.ofLp 0 - 5 / 2)]
    have h34 : |x.ofLp 1 - 1 / 6| * |x.ofLp 1 - 5 / 6| ≤ 4 / 9 := by
      nlinarith [abs_nonneg (x.ofLp 1 - 1 / 6), abs_nonneg (x.ofLp 1 - 5 / 6)]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]
    nlinarith [mul_nonneg (abs_nonneg (x.ofLp 0 - 1)) (abs_nonneg (x.ofLp 0 - 5 / 2)),
      mul_nonneg (abs_nonneg (x.ofLp 1 - 1 / 6)) (abs_nonneg (x.ofLp 1 - 5 / 6))]
  · norm_num

/-- Square-integrability (`MemLp · 2`) of `advDiffQoIWeight` on `advDiffRect`. -/
theorem advDiffQoIWeight_memLp :
    MemLp advDiffQoIWeight 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_advDiffRect.measure_lt_top⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (1 < x.ofLp 0 ∧ x.ofLp 0 < 3 / 2) ∧ (1 / 3 < x.ofLp 1 ∧ x.ofLp 1 < 2 / 3)}
  have hS : MeasurableSet S := by
    have heq : S = ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Ioo 1 (3 / 2)) ∩
        ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Ioo (1 / 3) (2 / 3)) := by
      ext x; simp [S]
    rw [heq]
    exact (measurableSet_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  have hmeas : AEStronglyMeasurable advDiffQoIWeight
      (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hind : advDiffQoIWeight = S.indicator (fun _ ↦ (1 : ℝ)) := by
      funext x
      dsimp only [advDiffQoIWeight]
      split_ifs with h
      · exact (Set.indicator_of_mem h (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem h (fun _ ↦ (1 : ℝ))).symm
    rw [hind]
    exact aestronglyMeasurable_const.indicator hS
  refine @MemLp.of_bound _ _ _ _ _ _ hfin _ hmeas 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [advDiffQoIWeight]
  split_ifs <;> norm_num

/-- Primal bilinear form `-(∇u, ∇v) + (b · ∇u, v)` on `W^{1,2}_0(advDiffRect)`
(`\eqref{eq:weak_p}`, `main.tex:1172`). -/
noncomputable def advDiffWeakForm (b : EuclideanSpace ℝ (Fin 2))
    (u v : W1p0 volume advDiffRect 2) : ℝ :=
  -⟪W1p.gradient (u : W1p volume advDiffRect 2), W1p.gradient (v : W1p volume advDiffRect 2)⟫ +
    ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪b, W1p.gradient (u : W1p volume advDiffRect 2) x⟫ *
        W1p.value (v : W1p volume advDiffRect 2) x ∂volume

lemma advDiffWeakForm_def (b : EuclideanSpace ℝ (Fin 2)) :
    advDiffWeakForm b = fun (u v : W1p0 volume advDiffRect 2) ↦
      -⟪W1p.gradient (u : W1p volume advDiffRect 2), W1p.gradient (v : W1p volume advDiffRect 2)⟫ +
        ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, W1p.gradient (u : W1p volume advDiffRect 2) x⟫ *
            W1p.value (v : W1p volume advDiffRect 2) x ∂volume := by
  rfl

@[simp, grind =]
lemma advDiffWeakForm_apply (b : EuclideanSpace ℝ (Fin 2))
    (u v : W1p0 volume advDiffRect 2) :
    advDiffWeakForm b u v =
      -⟪W1p.gradient (u : W1p volume advDiffRect 2), W1p.gradient (v : W1p volume advDiffRect 2)⟫ +
        ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, W1p.gradient (u : W1p volume advDiffRect 2) x⟫ *
            W1p.value (v : W1p volume advDiffRect 2) x ∂volume := by
  rfl

/-- Weak primal solution predicate `u ∈ H₀¹(Ω)` satisfying `-(∇u, ∇v) + (b · ∇u, v) = (f, v)` for
all `v ∈ H₀¹(Ω)` (`\eqref{eq:weak_p}`, `main.tex:1171-1173`). -/
def IsAdvDiffWeakSolution (b : EuclideanSpace ℝ (Fin 2))
    (fLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (u : W1p0 volume advDiffRect 2) : Prop :=
  ∀ v : W1p0 volume advDiffRect 2,
    advDiffWeakForm b u v = ⟪fLp, W1p.value (v : W1p volume advDiffRect 2)⟫

lemma isAdvDiffWeakSolution_def (b : EuclideanSpace ℝ (Fin 2))
    (fLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (u : W1p0 volume advDiffRect 2) :
    IsAdvDiffWeakSolution b fLp u =
      (∀ v : W1p0 volume advDiffRect 2,
        advDiffWeakForm b u v = ⟪fLp, W1p.value (v : W1p volume advDiffRect 2)⟫) := by
  rfl

@[simp, grind =]
lemma isAdvDiffWeakSolution_iff (b : EuclideanSpace ℝ (Fin 2))
    {fLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : W1p0 volume advDiffRect 2} :
    IsAdvDiffWeakSolution b fLp u ↔
      ∀ v : W1p0 volume advDiffRect 2,
        advDiffWeakForm b u v = ⟪fLp, W1p.value (v : W1p volume advDiffRect 2)⟫ := by
  rfl

/-- Weak adjoint solution predicate `φ ∈ H₀¹(Ω)` corresponding to `∇²φ - b · ∇φ + ψ = 0`
(`\eqref{eq:adv_adj}`, `main.tex:1187-1190`):
`-(∇φ, ∇v) - (b · ∇φ, v) + (ψ, v) = 0` for all `v ∈ H₀¹(Ω)`. -/
noncomputable def IsAdvDiffAdjointWeakSolution (b : EuclideanSpace ℝ (Fin 2))
    (ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (φ : W1p0 volume advDiffRect 2) : Prop :=
  ∀ v : W1p0 volume advDiffRect 2,
    -⟪W1p.gradient (φ : W1p volume advDiffRect 2), W1p.gradient (v : W1p volume advDiffRect 2)⟫ -
      (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ *
          W1p.value (v : W1p volume advDiffRect 2) x ∂volume) +
      ⟪ψLp, W1p.value (v : W1p volume advDiffRect 2)⟫ = 0

lemma isAdvDiffAdjointWeakSolution_def (b : EuclideanSpace ℝ (Fin 2))
    (ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (φ : W1p0 volume advDiffRect 2) :
    IsAdvDiffAdjointWeakSolution b ψLp φ =
      (∀ v : W1p0 volume advDiffRect 2,
        -⟪W1p.gradient (φ : W1p volume advDiffRect 2),
            W1p.gradient (v : W1p volume advDiffRect 2)⟫ -
          (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ *
              W1p.value (v : W1p volume advDiffRect 2) x ∂volume) +
          ⟪ψLp, W1p.value (v : W1p volume advDiffRect 2)⟫ = 0) := by
  rfl

@[simp, grind =]
lemma isAdvDiffAdjointWeakSolution_iff (b : EuclideanSpace ℝ (Fin 2))
    {ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))}
    {φ : W1p0 volume advDiffRect 2} :
    IsAdvDiffAdjointWeakSolution b ψLp φ ↔
      ∀ v : W1p0 volume advDiffRect 2,
        -⟪W1p.gradient (φ : W1p volume advDiffRect 2),
            W1p.gradient (v : W1p volume advDiffRect 2)⟫ -
          (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ *
              W1p.value (v : W1p volume advDiffRect 2) x ∂volume) +
          ⟪ψLp, W1p.value (v : W1p volume advDiffRect 2)⟫ = 0 := by
  rfl

private noncomputable def advDiffDirGradL (b : EuclideanSpace ℝ (Fin 2)) :
    W1p volume advDiffRect 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ((innerSL ℝ b).compLpL 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))).comp
    W1p.gradientL

private lemma advDiffDirGradL_apply_ae (b : EuclideanSpace ℝ (Fin 2))
    (u : W1p volume advDiffRect 2) :
    ∀ᵐ x ∂volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      advDiffDirGradL b u x = ⟪b, W1p.gradient u x⟫ := by
  filter_upwards [(innerSL ℝ b).coeFn_compLpL
      (μ := volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) (p := 2)
      (W1p.gradient u)] with x hx
  simpa only [advDiffDirGradL, ContinuousLinearMap.comp_apply, W1p.gradientL_apply,
    innerSL_apply_apply] using hx

private lemma inner_advDiffDirGradL_valueL (b : EuclideanSpace ℝ (Fin 2))
    (u v : W1p volume advDiffRect 2) :
    ⟪advDiffDirGradL b u, W1p.valueL v⟫ =
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, W1p.gradient u x⟫ * W1p.value v x ∂volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [advDiffDirGradL_apply_ae b u] with x hx
  simp only [W1p.valueL_apply, RCLike.inner_apply, conj_trivial, hx, mul_comm]

private lemma advDiff_testFun_ibp (b : EuclideanSpace ℝ (Fin 2))
    (u₀ φ₀ : 𝓓(advDiffRect, ℝ)) :
    ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, gradient (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ *
          (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂volume =
      -∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          ⟪b, gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ ∂volume := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hg_c1 : ContDiff ℝ 1 g :=
    (u₀.contDiff.of_le (by simp)).mul (φ₀.contDiff.of_le (by simp))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact u₀.hasCompactSupport.isCompact
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
  have hint_zero : ∫ x, fderiv ℝ g x b ∂volume = 0 :=
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hg_c1 hg_supp b
  have hout : ∀ x ∉ (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), fderiv ℝ g x b = 0 := by
    intro x hx
    have hgu : fderiv ℝ (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
      have heq : (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (u₀.tsupport_subset h)
      simpa using heq.fderiv_eq
    have hgφ : fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
      have heq : (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (φ₀.tsupport_subset h)
      simpa using heq.fderiv_eq
    have hprod : HasFDerivAt g
        ((u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x • fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x • fderiv ℝ (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        x :=
      ((u₀.contDiff.differentiable (by simp) x).hasFDerivAt).mul
        ((φ₀.contDiff.differentiable (by simp) x).hasFDerivAt)
    rw [hprod.fderiv]
    simp [hgu, hgφ]
  have hset_zero :
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), fderiv ℝ g x b ∂volume = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, hint_zero]
  have hleib : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ g x b =
        ⟪b, gradient (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ *
          (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x +
        (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          ⟪b, gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ := by
    intro x
    have hprod := ((u₀.contDiff.differentiable (by simp) x).hasFDerivAt).mul
      ((φ₀.contDiff.differentiable (by simp) x).hasFDerivAt)
    have hgrad : ∀ (h : EuclideanSpace ℝ (Fin 2) → ℝ),
        fderiv ℝ h x b = ⟪b, gradient h x⟫ := fun h ↦ by
      rw [← inner_gradient_left, real_inner_comm]
    have hg_eq : g = (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) * (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      rfl
    rw [hg_eq, hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hgrad]
    ring
  have hint1 : IntegrableOn
      (fun x ↦ ⟪b, gradient (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ *
        (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have h1 : Integrable (fun x ↦ ⟪b, gradient (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫) volume :=
      (integrable_fderiv_apply_of_hasCompactSupport (u₀.contDiff.of_le (by simp))
        u₀.hasCompactSupport b).congr (.of_forall fun x ↦ by
          dsimp only; rw [← inner_gradient_left, real_inner_comm])
    obtain ⟨C, hC⟩ := φ₀.hasCompactSupport.exists_bound_of_continuous φ₀.continuous
    exact ((h1.bdd_mul φ₀.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)).integrableOn).congr (.of_forall fun x ↦ mul_comm _ _)
  have hint2 : IntegrableOn
      (fun x ↦ (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
        ⟪b, gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫)
      (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have h2 : Integrable (fun x ↦ ⟪b, gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫) volume :=
      (integrable_fderiv_apply_of_hasCompactSupport (φ₀.contDiff.of_le (by simp))
        φ₀.hasCompactSupport b).congr (.of_forall fun x ↦ by
          dsimp only; rw [← inner_gradient_left, real_inner_comm])
    obtain ⟨C, hC⟩ := u₀.hasCompactSupport.exists_bound_of_continuous u₀.continuous
    exact (h2.bdd_mul u₀.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)).integrableOn
  have hsum_int :
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪b, gradient (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ *
          (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x +
        (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          ⟪b, gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫) ∂volume = 0 := by
    rw [← hset_zero]
    exact setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ (hleib x).symm
  rw [integral_add hint1 hint2] at hsum_int
  linarith

/-- **Sobolev Product Integration by Parts (`\S 5.5`, `main.tex:1182-1190`)**:
For any `w, φ ∈ TauCeti.W1p0 volume advDiffRect 2` and constant advection vector `b ∈ ℝ²`,
`∫_Ω ⟪b, ∇w⟫ φ = -∫_Ω w ⟪b, ∇φ⟫`, proved via density of `𝓓(advDiffRect, ℝ)`
(`TauCeti.w1p0Submodule_subset_of_isClosed`). -/
theorem advDiff_w1p0_ibp (b : EuclideanSpace ℝ (Fin 2))
    (w φ : W1p0 volume advDiffRect 2) :
    ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, W1p.gradient (w : W1p volume advDiffRect 2) x⟫ *
          W1p.value (φ : W1p volume advDiffRect 2) x ∂volume =
      -∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.value (w : W1p volume advDiffRect 2) x *
          ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ ∂volume := by
  have htest_grad : ∀ (ψ₀ : 𝓓(advDiffRect, ℝ)),
      (W1p.gradient (W1p.ofTestFunctionₗ volume advDiffRect 2 ψ₀) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ gradient (ψ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x := fun ψ₀ ↦ by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := advDiffRect) 2 ψ₀
  have htest_pair : ∀ (u₀ φ₀ : 𝓓(advDiffRect, ℝ)),
      ⟪advDiffDirGradL b (W1p.ofTestFunctionₗ volume advDiffRect 2 u₀),
        W1p.valueL (W1p.ofTestFunctionₗ volume advDiffRect 2 φ₀)⟫ =
        ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, gradient (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫ *
            (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂volume := by
    intro u₀ φ₀
    rw [inner_advDiffDirGradL_valueL]
    refine integral_congr_ae ?_
    filter_upwards [htest_grad u₀,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := advDiffRect) (p := 2) φ₀] with x h1 h2
    rw [h1, h2]
  have hstep1 : ∀ (φ₀ : 𝓓(advDiffRect, ℝ)),
      ⟪advDiffDirGradL b (w : W1p volume advDiffRect 2),
        W1p.valueL (W1p.ofTestFunctionₗ volume advDiffRect 2 φ₀)⟫ =
        -⟪advDiffDirGradL b (W1p.ofTestFunctionₗ volume advDiffRect 2 φ₀),
          W1p.valueL (w : W1p volume advDiffRect 2)⟫ := fun φ₀ ↦ by
    refine w1p0Submodule_subset_of_isClosed (isClosed_eq
      ((advDiffDirGradL b).continuous.inner continuous_const)
      ((continuous_const.inner W1p.valueL.continuous).neg)) (fun u₀ ↦ ?_) w.2
    change ⟪advDiffDirGradL b (W1p.ofTestFunctionₗ volume advDiffRect 2 u₀),
        W1p.valueL (W1p.ofTestFunctionₗ volume advDiffRect 2 φ₀)⟫ =
      -⟪advDiffDirGradL b (W1p.ofTestFunctionₗ volume advDiffRect 2 φ₀),
        W1p.valueL (W1p.ofTestFunctionₗ volume advDiffRect 2 u₀)⟫
    rw [htest_pair u₀ φ₀, htest_pair φ₀ u₀, advDiff_testFun_ibp b u₀ φ₀]
    congr 1
    refine setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  have hpair : ⟪advDiffDirGradL b (w : W1p volume advDiffRect 2),
      W1p.valueL (φ : W1p volume advDiffRect 2)⟫ =
      -⟪advDiffDirGradL b (φ : W1p volume advDiffRect 2),
        W1p.valueL (w : W1p volume advDiffRect 2)⟫ :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq
      (continuous_const.inner W1p.valueL.continuous)
      (((advDiffDirGradL b).continuous.inner continuous_const).neg)) hstep1 φ.2
  rw [inner_advDiffDirGradL_valueL, inner_advDiffDirGradL_valueL] at hpair
  refine hpair.trans ?_
  congr 1
  refine setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ mul_comm _ _

/-- **Constant-Velocity Divergence Identity (`\eqref{eq:adv_error_rep}`, `main.tex:1183`)**:
For spatially constant velocity `b ∈ ℝ²` and `U, φ ∈ W^{1,2}_0(advDiffRect)`, the weak
divergence `TauCeti.w1pVecDiv (fun i ↦ b_i • U)` of the flux vector `b U` satisfies
`⟪w1pVecDiv (b • U), φ⟫_{L²(Ω)} = ∫_Ω ⟪b, ∇U⟫ φ`. -/
theorem advDiff_divergence_inner_eq (b : EuclideanSpace ℝ (Fin 2))
    (U φ : W1p0 volume advDiffRect 2) :
    ⟪w1pVecDiv (d := 2) (mu := volume) (Ω := advDiffRect)
        (fun i : Fin 2 ↦ ((b.ofLp i) • (U : W1p volume advDiffRect 2) : W1p volume advDiffRect 2)),
        W1p.value (φ : W1p volume advDiffRect 2)⟫ =
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, W1p.gradient (U : W1p volume advDiffRect 2) x⟫ *
          W1p.value (φ : W1p volume advDiffRect 2) x ∂volume := by
  let uW : W1p volume advDiffRect 2 := (U : W1p volume advDiffRect 2)
  let flux : Fin 2 → W1p volume advDiffRect 2 := fun i ↦ (b.ofLp i) • uW
  have hae : ∀ i : Fin 2,
      ∀ᵐ y ∂volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        (W1p.gradient (flux i) y).ofLp i = b.ofLp i * (W1p.gradient uW y).ofLp i := by
    intro i
    have hgi : W1p.gradient (flux i) = (b.ofLp i) • W1p.gradient uW := by
      dsimp only [flux]
      rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul]
    rw [hgi]
    filter_upwards [Lp.coeFn_smul (b.ofLp i) (W1p.gradient uW)] with y hy
    simp [hy]
  change ⟪w1pVecDiv (d := 2) (mu := volume) (Ω := advDiffRect) flux,
      W1p.value (φ : W1p volume advDiffRect 2)⟫ = _
  rw [w1pVecDiv_def, Fin.sum_univ_two, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (w1pPartialL volume advDiffRect 0 (flux 0))
      (w1pPartialL volume advDiffRect 1 (flux 1)),
    w1pPartialL_apply_ae (mu := volume) (Ω := advDiffRect) 0 (flux 0),
    w1pPartialL_apply_ae (mu := volume) (Ω := advDiffRect) 1 (flux 1),
    hae 0, hae 1] with x hadd hp0 hp1 h0 h1
  simp only [Pi.add_apply, hadd, hp0, hp1, h0, h1, RCLike.inner_apply, conj_trivial,
    PiLp.inner_apply, Fin.sum_univ_two]
  ring

private noncomputable def advGrad (u : W1p0 volume advDiffRect 2) :
    Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
  W1p.gradient (u : W1p volume advDiffRect 2)

private noncomputable def advVal (u : W1p0 volume advDiffRect 2) :
    Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
  W1p.value (u : W1p volume advDiffRect 2)

private noncomputable def advDir (b : EuclideanSpace ℝ (Fin 2)) (u : W1p0 volume advDiffRect 2) :
    Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
  advDiffDirGradL b (u : W1p volume advDiffRect 2)

private lemma advGrad_sub (u U : W1p0 volume advDiffRect 2) :
    advGrad (u - U) = advGrad u - advGrad U := by
  dsimp only [advGrad]
  rw [Submodule.coe_sub, ← W1p.gradientL_apply, ← W1p.gradientL_apply, ← W1p.gradientL_apply,
    map_sub]

private lemma advDir_sub (b : EuclideanSpace ℝ (Fin 2)) (u U : W1p0 volume advDiffRect 2) :
    advDir b (u - U) = advDir b u - advDir b U := by
  dsimp only [advDir]
  rw [Submodule.coe_sub, map_sub]

private lemma advDiff_dir_ibp (b : EuclideanSpace ℝ (Fin 2))
    (w φ : W1p0 volume advDiffRect 2) :
    ⟪advDir b φ, advVal w⟫ = -⟪advDir b w, advVal φ⟫ := by
  dsimp only [advDir, advVal]
  have hlhs : ⟪advDiffDirGradL b (φ : W1p volume advDiffRect 2),
        W1p.value (w : W1p volume advDiffRect 2)⟫ =
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ *
          W1p.value (w : W1p volume advDiffRect 2) x ∂volume := by
    refine (congrArg (fun z ↦ ⟪advDiffDirGradL b (φ : W1p volume advDiffRect 2), z⟫)
      (W1p.valueL_apply (mu := volume) (Omega := advDiffRect) (p := 2)
        (w : W1p volume advDiffRect 2)).symm).trans ?_
    exact inner_advDiffDirGradL_valueL b (φ : W1p volume advDiffRect 2)
      (w : W1p volume advDiffRect 2)
  have hrhs : ⟪advDiffDirGradL b (w : W1p volume advDiffRect 2),
        W1p.value (φ : W1p volume advDiffRect 2)⟫ =
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b, W1p.gradient (w : W1p volume advDiffRect 2) x⟫ *
          W1p.value (φ : W1p volume advDiffRect 2) x ∂volume := by
    refine (congrArg (fun z ↦ ⟪advDiffDirGradL b (w : W1p volume advDiffRect 2), z⟫)
      (W1p.valueL_apply (mu := volume) (Omega := advDiffRect) (p := 2)
        (φ : W1p volume advDiffRect 2)).symm).trans ?_
    exact inner_advDiffDirGradL_valueL b (w : W1p volume advDiffRect 2)
      (φ : W1p volume advDiffRect 2)
  rw [hlhs, hrhs]
  have hmul :
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ *
            W1p.value (w : W1p volume advDiffRect 2) x ∂volume =
        ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          W1p.value (w : W1p volume advDiffRect 2) x *
            ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ ∂volume :=
    setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  rw [hmul, advDiff_w1p0_ibp b w φ, neg_neg]

private lemma advDiff_linarith_combine
    {lhs rhs gU dU fφ gu du gφe dφe ψe deφ eψ : ℝ}
    (hlhs : lhs = eψ)
    (hrhs : rhs = -gU + dU - fφ)
    (hprimal : -gu + du = fφ)
    (hadj : -gφe - dφe + ψe = 0)
    (hcomm : dφe = -deφ)
    (hsub_d : deφ = du - dU)
    (hsub_g : gφe = gu - gU)
    (hsymm : ψe = eψ) :
    lhs = rhs := by
  linarith

private lemma advDiff_primal_pair
    {b : EuclideanSpace ℝ (Fin 2)}
    {fLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))}
    {u φ : W1p0 volume advDiffRect 2}
    (hu : IsAdvDiffWeakSolution b fLp u) :
    -⟪advGrad u, advGrad φ⟫ + ⟪advDir b u, advVal φ⟫ = ⟪fLp, advVal φ⟫ := by
  rw [isAdvDiffWeakSolution_iff] at hu
  have hp := hu φ
  rw [advDiffWeakForm_apply, ← inner_advDiffDirGradL_valueL] at hp
  dsimp only [advGrad, advDir, advVal]
  exact (congrArg (fun z ↦ -⟪W1p.gradient (u : W1p volume advDiffRect 2),
      W1p.gradient (φ : W1p volume advDiffRect 2)⟫ +
    ⟪advDiffDirGradL b (u : W1p volume advDiffRect 2), z⟫)
    (W1p.valueL_apply (mu := volume) (Omega := advDiffRect) (p := 2)
      (φ : W1p volume advDiffRect 2)).symm).trans hp

private lemma advDiff_adjoint_pair
    {b : EuclideanSpace ℝ (Fin 2)}
    {ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))}
    {φ v : W1p0 volume advDiffRect 2}
    (hφ : IsAdvDiffAdjointWeakSolution b ψLp φ) :
    -⟪advGrad φ, advGrad v⟫ - ⟪advDir b φ, advVal v⟫ + ⟪ψLp, advVal v⟫ = 0 := by
  rw [isAdvDiffAdjointWeakSolution_iff] at hφ
  have ha := hφ v
  have h1 :
      (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, W1p.gradient (φ : W1p volume advDiffRect 2) x⟫ *
            W1p.value (v : W1p volume advDiffRect 2) x ∂volume) =
        ⟪advDir b φ, advVal v⟫ := by
    refine (inner_advDiffDirGradL_valueL b (φ : W1p volume advDiffRect 2)
      (v : W1p volume advDiffRect 2)).symm.trans ?_
    dsimp only [advDir, advVal]
    congr 1
    exact W1p.valueL_apply (mu := volume) (Omega := advDiffRect) (p := 2)
      (v : W1p volume advDiffRect 2)
  dsimp only [advGrad, advVal] at *
  exact (congrArg (fun z ↦ -⟪W1p.gradient (φ : W1p volume advDiffRect 2),
      W1p.gradient (v : W1p volume advDiffRect 2)⟫ - z +
    ⟪ψLp, W1p.value (v : W1p volume advDiffRect 2)⟫) h1.symm).trans ha

private lemma advDiff_inner_grad_sub (u U φ : W1p0 volume advDiffRect 2) :
    ⟪advGrad φ, advGrad (u - U)⟫ = ⟪advGrad u, advGrad φ⟫ - ⟪advGrad U, advGrad φ⟫ := by
  have h1 : ⟪advGrad φ, advGrad (u - U)⟫ = ⟪advGrad (u - U), advGrad φ⟫ :=
    real_inner_comm (advGrad (u - U)) (advGrad φ)
  rw [h1, advGrad_sub, inner_sub_left]

private lemma advDiff_inner_dir_sub (b : EuclideanSpace ℝ (Fin 2))
    (u U φ : W1p0 volume advDiffRect 2) :
    ⟪advDir b (u - U), advVal φ⟫ =
      ⟪advDir b u, advVal φ⟫ - ⟪advDir b U, advVal φ⟫ := by
  rw [advDir_sub, inner_sub_left]

/-- **Section 5.5 (`\eqref{eq:adv_error_rep}`, `main.tex:1182-1190`)**: Standard QoI
error representation for the stationary advection-diffusion equation on
`TauCeti.W1p0 volume advDiffRect 2`: `(e, ψ) = -(∇U, ∇φ) + (b · ∇U, φ) - (f, φ)`. -/
theorem adv_diff_standard_error_representation
    {b : EuclideanSpace ℝ (Fin 2)}
    {fLp ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))}
    {u U φ : W1p0 volume advDiffRect 2}
    (hu : IsAdvDiffWeakSolution b fLp u)
    (hφ : IsAdvDiffAdjointWeakSolution b ψLp φ) :
    stationaryStandardQoI (W1p.valueL (mu := volume) (Omega := advDiffRect) (p := 2)).toLinearMap
        ψLp ((u : W1p volume advDiffRect 2) - (U : W1p volume advDiffRect 2)) =
      -⟪W1p.gradient (U : W1p volume advDiffRect 2), W1p.gradient (φ : W1p volume advDiffRect 2)⟫ +
        (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, W1p.gradient (U : W1p volume advDiffRect 2) x⟫ *
            W1p.value (φ : W1p volume advDiffRect 2) x ∂volume) -
        ⟪fLp, W1p.value (φ : W1p volume advDiffRect 2)⟫ := by
  let eW : W1p0 volume advDiffRect 2 := u - U
  have heW_val : (eW : W1p volume advDiffRect 2) =
      (u : W1p volume advDiffRect 2) - (U : W1p volume advDiffRect 2) := rfl
  have hgoal_lhs :
      stationaryStandardQoI (W1p.valueL (mu := volume) (Omega := advDiffRect) (p := 2)).toLinearMap
          ψLp ((u : W1p volume advDiffRect 2) - (U : W1p volume advDiffRect 2)) =
        ⟪advVal eW, ψLp⟫ := by
    rw [stationaryStandardQoI_apply, ContinuousLinearMap.coe_coe, ← heW_val, W1p.valueL_apply]
    dsimp only [advVal]
  have hgoal_rhs :
      -⟪W1p.gradient (U : W1p volume advDiffRect 2), W1p.gradient (φ : W1p volume advDiffRect 2)⟫ +
        (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b, W1p.gradient (U : W1p volume advDiffRect 2) x⟫ *
            W1p.value (φ : W1p volume advDiffRect 2) x ∂volume) -
        ⟪fLp, W1p.value (φ : W1p volume advDiffRect 2)⟫ =
      -⟪advGrad U, advGrad φ⟫ + ⟪advDir b U, advVal φ⟫ - ⟪fLp, advVal φ⟫ := by
    rw [← inner_advDiffDirGradL_valueL, W1p.valueL_apply]
    dsimp only [advGrad, advDir, advVal]
  exact advDiff_linarith_combine hgoal_lhs hgoal_rhs (advDiff_primal_pair hu)
    (advDiff_adjoint_pair hφ) (advDiff_dir_ibp b eW φ) (advDiff_inner_dir_sub b u U φ)
    (advDiff_inner_grad_sub u U φ) (real_inner_comm (advVal eW) ψLp)

/-- Non-vacuity witness on `TauCeti.W1p0 volume advDiffRect 2`: the polynomial bubble
`w(x) = x₀ (3 - x₀) x₁ (1 - x₁)` belongs to `H₀¹((0, 3) × (0, 1))` and is nonzero. -/
theorem exists_advDiffRect_nonzero_bubble :
    ∃ w : W1p0 volume advDiffRect 2,
      (W1p.value (w : W1p volume advDiffRect 2) =ᵐ[
        volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ x.ofLp 0 * (3 - x.ofLp 0) * x.ofLp 1 * (1 - x.ofLp 1)) ∧
      w ≠ 0 ∧
      W1p.value (w : W1p volume advDiffRect 2) ≠ 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x.ofLp 0 * (3 - x.ofLp 0) * x.ofLp 1 * (1 - x.ofLp 1)
  have hg_c1 : ContDiff ℝ 1 g := by
    have hp0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := 1)
    have hp1 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := 1)
    exact ((hp0.mul (contDiff_const.sub hp0)).mul hp1).mul (contDiff_const.sub hp1)
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Icc 0 3) ∩
      ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Icc 0 1)
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hsubK : (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := fun x hx ↦
    ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hK_compact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hK_closed
      ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
        fun x hx ↦ ?_)
    simp only [K, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc] at hx
    change (0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 3) ∧ (0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1) at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : x.ofLp 0 ^ 2 ≤ 9 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : x.ofLp 1 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    linarith
  obtain ⟨w0, hw0_val, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := advDiffRect) (p := 2) isOpen_univ hg_c1.contDiffOn hK_compact hsubK
    (subset_univ _)
  have hw0_front : ∀ x ∈ frontier (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), g x = 0 := by
    intro x hx
    rw [advDiffRect.isOpen.frontier_eq] at hx
    have hclos : x ∈ K := hK_closed.closure_subset_iff.mpr hsubK hx.1
    have hnot : ¬ ((0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1)) := hx.2
    have hcases : x.ofLp 0 = 0 ∨ x.ofLp 0 = 3 ∨ x.ofLp 1 = 0 ∨ x.ofLp 1 = 1 := by
      by_contra hne
      push Not at hne
      rcases hne with ⟨h0a, h0b, h1a, h1b⟩
      exact hnot ⟨⟨lt_of_le_of_ne hclos.1.1 (Ne.symm h0a), lt_of_le_of_ne hclos.1.2 h0b⟩,
        ⟨lt_of_le_of_ne hclos.2.1 (Ne.symm h1a), lt_of_le_of_ne hclos.2.2 h1b⟩⟩
    rcases hcases with h | h | h | h <;> simp [g, h]
  have hw0_mem : w0 ∈ w1p0Submodule volume advDiffRect 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) isBounded_advDiffRect
      hg_c1.continuous.continuousOn hw0_front hw0_val
  let w : W1p0 volume advDiffRect 2 := ⟨w0, hw0_mem⟩
  have hval_ne : W1p.value (w : W1p volume advDiffRect 2) ≠ 0 := by
    intro hzero
    have hg_eq : EqOn g 0 (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq
        (hw0_val.symm.trans (by rw [hzero]; exact Lp.coeFn_zero _ _ _))
        advDiffRect.isOpen hg_c1.continuous.continuousOn continuousOn_const
    obtain ⟨x₀, hx₀⟩ := nonempty_advDiffRect
    have hpt' := hg_eq hx₀
    change g x₀ = 0 at hpt'
    change (0 < x₀.ofLp 0 ∧ x₀.ofLp 0 < 3) ∧ (0 < x₀.ofLp 1 ∧ x₀.ofLp 1 < 1) at hx₀
    have hpos : 0 < g x₀ := by
      dsimp only [g]
      exact mul_pos (mul_pos (mul_pos hx₀.1.1 (by linarith)) hx₀.2.1) (by linarith)
    linarith
  have hw_ne : w ≠ 0 := fun hw0 ↦ hval_ne (by
    rw [hw0]
    change W1p.value (0 : W1p volume advDiffRect 2) = 0
    rw [← W1p.valueL_apply, map_zero])
  exact ⟨w, hw0_val, hw_ne, hval_ne⟩

private lemma energyFormH1_advDiff_eq (b₀ : EuclideanSpace ℝ (Fin 2))
    (u v : W1p volume advDiffRect 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ b₀) 0 u v =
      ⟪W1p.gradient u, W1p.gradient v⟫ +
        ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪b₀, W1p.gradient u x⟫ * W1p.value v x ∂volume := by
  rw [TauCeti.PDE.energyFormH1_def]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ) b₀ 0
          (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField v x) =
        ⟪W1p.gradient u x, W1p.gradient v x⟫ + ⟪b₀, W1p.gradient u x⟫ * W1p.value v x := by
    intro x
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
      TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]
    ring
  have hint1 : IntegrableOn (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫)
      (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
  have hint2 : IntegrableOn (fun x ↦ ⟪b₀, W1p.gradient u x⟫ * W1p.value v x)
      (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have hmul : Integrable (fun x ↦ advDiffDirGradL b₀ u x * W1p.value v x)
        (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (L2.integrable_inner (𝕜 := ℝ) (advDiffDirGradL b₀ u) (W1p.value v)).congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    refine hmul.congr ?_
    filter_upwards [advDiffDirGradL_apply_ae b₀ u] with x hx
    rw [hx]
  have heq :
      (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ) b₀ 0
          (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField v x) ∂volume) =
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪W1p.gradient u x, W1p.gradient v x⟫ +
          ⟪b₀, W1p.gradient u x⟫ * W1p.value v x) ∂volume :=
    setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ hpt x
  simp only [Pi.zero_apply]
  rw [heq, integral_add hint1 hint2, L2.inner_def]

private lemma memLp_advDiff_energyIntegrand (b₀ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ b₀) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
      (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := 1) (beta := ‖b₀‖) (gamma := 0)
    zero_le_one aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx eta xi ↦
      (TauCeti.PDE.uniformlyEllipticOn_const_one_one
        (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))).upper_bound hx eta xi)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp)

private lemma advDiff_coercive (b₀ : EuclideanSpace ℝ (Fin 2))
    (w : W1p0 volume advDiffRect 2) :
    (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ b₀) 0
        (w : W1p volume advDiffRect 2) (w : W1p volume advDiffRect 2) := by
  have hibp := advDiff_w1p0_ibp b₀ w w
  have hswap :
      (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.value (w : W1p volume advDiffRect 2) x *
          ⟪b₀, W1p.gradient (w : W1p volume advDiffRect 2) x⟫ ∂volume) =
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b₀, W1p.gradient (w : W1p volume advDiffRect 2) x⟫ *
          W1p.value (w : W1p volume advDiffRect 2) x ∂volume :=
    setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  have hdrift_zero :
      ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪b₀, W1p.gradient (w : W1p volume advDiffRect 2) x⟫ *
          W1p.value (w : W1p volume advDiffRect 2) x ∂volume = 0 := by
    linarith
  have henergy :
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ b₀) 0
          (w : W1p volume advDiffRect 2) (w : W1p volume advDiffRect 2) =
        ‖W1p.gradient (w : W1p volume advDiffRect 2)‖ ^ 2 := by
    rw [energyFormH1_advDiff_eq, hdrift_zero, add_zero, real_inner_self_eq_norm_sq]
  have hslab : ∀ x ∈ (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      x (1 : Fin 2) ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    change (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1) at hx
    exact ⟨hx.2.1.le, hx.2.2.le⟩
  have hpoinc :
      ‖W1p.value (w : W1p volume advDiffRect 2)‖ ≤
        ‖W1p.gradient (w : W1p volume advDiffRect 2)‖ := by
    have h1 := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab w.2
    linarith
  have hval_sq :
      ‖W1p.value (w : W1p volume advDiffRect 2)‖ ^ 2 ≤
        ‖W1p.gradient (w : W1p volume advDiffRect 2)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
  have hnorm_sq :
      ‖w‖ ^ 2 =
        ‖W1p.value (w : W1p volume advDiffRect 2)‖ ^ 2 +
          ‖W1p.gradient (w : W1p volume advDiffRect 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : W1p volume advDiffRect 2)
  linarith

private lemma setIntegral_lp_mul_value_eq_inner
    (g : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (v : W1p0 volume advDiffRect 2) :
    (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      g x * W1p.value (v : W1p volume advDiffRect 2) x ∂volume) =
    ⟪g, W1p.value (v : W1p volume advDiffRect 2)⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma setIntegral_neg_lp_mul_value_eq_neg_inner
    (g : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (v : W1p0 volume advDiffRect 2) :
    (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      (-g : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))) x *
        W1p.value (v : W1p volume advDiffRect 2) x ∂volume) =
    -⟪g, W1p.value (v : W1p volume advDiffRect 2)⟫ :=
  (setIntegral_lp_mul_value_eq_inner (-g) v).trans
    (inner_neg_left g (W1p.value (v : W1p volume advDiffRect 2)))

private lemma setIntegral_neg_drift_eq
    (b : EuclideanSpace ℝ (Fin 2)) (u v : W1p0 volume advDiffRect 2) :
    (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪-b, W1p.gradient (u : W1p volume advDiffRect 2) x⟫ *
        W1p.value (v : W1p volume advDiffRect 2) x ∂volume) =
    -(∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪b, W1p.gradient (u : W1p volume advDiffRect 2) x⟫ *
        W1p.value (v : W1p volume advDiffRect 2) x ∂volume) := by
  rw [← integral_neg]
  refine setIntegral_congr_fun advDiffRect.isOpen.measurableSet fun x _ ↦ ?_
  rw [inner_neg_left, neg_mul]

private lemma eq_iff_neg_add_eq_of_eqs {a a' b b' c c' : ℝ}
    (ha : a = a' + b') (hb : b' = -b) (hc : c' = -c) :
    a = c' ↔ -a' + b = c := by
  subst ha; subst hb; subst hc
  constructor <;> intro h <;> linarith

private lemma add_eq_iff_neg_sub_add_eq_zero {a b c : ℝ} :
    a + b = c ↔ -a - b + c = 0 := by
  constructor <;> intro h <;> linarith

/-- Equivalence between `TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) (fun _ ↦ -b) 0 (-fLp) u`
and the stationary primal advection-diffusion weak formulation `IsAdvDiffWeakSolution b fLp u`. -/
theorem isWeakSolutionDirichlet_neg_iff_isAdvDiffWeakSolution
    (b : EuclideanSpace ℝ (Fin 2))
    (fLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (u : W1p0 volume advDiffRect 2) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) (fun _ ↦ -b) 0 (-fLp) u ↔
      IsAdvDiffWeakSolution b fLp u := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff, isAdvDiffWeakSolution_iff]
  refine forall_congr' fun v ↦ ?_
  rw [advDiffWeakForm_apply]
  exact eq_iff_neg_add_eq_of_eqs
    (energyFormH1_advDiff_eq (-b) (u : W1p volume advDiffRect 2) (v : W1p volume advDiffRect 2))
    (setIntegral_neg_drift_eq b u v)
    (setIntegral_neg_lp_mul_value_eq_neg_inner fLp v)

/-- Equivalence between `TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) (fun _ ↦ b) 0 ψLp φ`
and the stationary adjoint advection-diffusion weak formulation
`IsAdvDiffAdjointWeakSolution b ψLp φ`. -/
theorem isWeakSolutionDirichlet_iff_isAdvDiffAdjointWeakSolution
    (b : EuclideanSpace ℝ (Fin 2))
    (ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (φ : W1p0 volume advDiffRect 2) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) (fun _ ↦ b) 0 ψLp φ ↔
      IsAdvDiffAdjointWeakSolution b ψLp φ := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff, isAdvDiffAdjointWeakSolution_iff]
  refine forall_congr' fun v ↦ ?_
  rw [energyFormH1_advDiff_eq, setIntegral_lp_mul_value_eq_inner ψLp v]
  exact add_eq_iff_neg_sub_add_eq_zero

/-- **Lax–Milgram Well-Posedness of the Primal Advection-Diffusion Problem (`\eqref{eq:weak_p}`,
`main.tex:1171-1173`)**: For every constant advection velocity `b ∈ ℝ²` and every `L²(Ω)` source
`fLp`, there exists a unique weak solution `u ∈ W^{1,2}_0((0, 3) × (0, 1))`. -/
theorem existsUnique_isAdvDiffWeakSolution
    (b : EuclideanSpace ℝ (Fin 2))
    (fLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : W1p0 volume advDiffRect 2, IsAdvDiffWeakSolution b fLp u := by
  have hex := TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_advDiff_energyIntegrand (-b)) (by norm_num : (0 : ℝ) < 1 / 2)
    (advDiff_coercive (-b)) (-fLp)
  simpa only [isWeakSolutionDirichlet_neg_iff_isAdvDiffWeakSolution] using hex

/-- **Lax–Milgram Well-Posedness of the Adjoint Advection-Diffusion Problem (`\eqref{eq:adv_adj}`,
`main.tex:1187-1190`)**: For every constant advection velocity `b ∈ ℝ²` and every `L²(Ω)` QoI
weight `ψLp`, there exists a unique weak adjoint solution `φ ∈ W^{1,2}_0((0, 3) × (0, 1))`. -/
theorem existsUnique_isAdvDiffAdjointWeakSolution
    (b : EuclideanSpace ℝ (Fin 2))
    (ψLp : Lp ℝ 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! φ : W1p0 volume advDiffRect 2, IsAdvDiffAdjointWeakSolution b ψLp φ := by
  have hex := TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_advDiff_energyIntegrand b) (by norm_num : (0 : ℝ) < 1 / 2)
    (advDiff_coercive b) ψLp
  simpa only [isWeakSolutionDirichlet_iff_isAdvDiffAdjointWeakSolution] using hex

private lemma setIntegral_advDiffRect_mul_bubble_pos
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh_mem : MemLp h 2 (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))))
    (hh_nonneg : ∀ x ∈ (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ h x)
    {x₀ x₁ y₀ y₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 3) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 1)
    (hx_lt : x₀ < x₁) (hy_lt : y₀ < y₁)
    (hh_pos : ∀ x : EuclideanSpace ℝ (Fin 2),
      (x₀ < x.ofLp 0 ∧ x.ofLp 0 < x₁) ∧ (y₀ < x.ofLp 1 ∧ x.ofLp 1 < y₁) → 0 < h x) :
    ∀ w : W1p0 volume advDiffRect 2,
      (W1p.value (w : W1p volume advDiffRect 2) =ᵐ[
        volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ x.ofLp 0 * (3 - x.ofLp 0) * x.ofLp 1 * (1 - x.ofLp 1)) →
      ⟪hh_mem.toLp h, W1p.value (w : W1p volume advDiffRect 2)⟫ ≠ 0 := by
  intro w hw_ae
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x.ofLp 0 * (3 - x.ofLp 0) * x.ofLp 1 * (1 - x.ofLp 1)
  have hg_pos : ∀ x ∈ (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), 0 < g x := by
    intro x hx
    change (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1) at hx
    dsimp only [g]
    exact mul_pos (mul_pos (mul_pos hx.1.1 (by linarith)) hx.2.1) (by linarith)
  have hinner_eq :
      ⟪hh_mem.toLp h, W1p.value (w : W1p volume advDiffRect 2)⟫ =
        ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), h x * g x ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp, hw_ae] with x hhx hwx
    simp only [RCLike.inner_apply, conj_trivial, hhx, hwx, g, mul_comm]
  rw [hinner_eq]
  have hint_pos :
      0 < ∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))), h x * g x ∂volume := by
    have hint : IntegrableOn (fun x ↦ h x * g x)
        (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) volume := by
      have hint0 : Integrable (fun x ↦ hh_mem.toLp h x * W1p.value (w : W1p volume advDiffRect 2) x)
          (volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))) :=
        (L2.integrable_inner (𝕜 := ℝ) (hh_mem.toLp h)
          (W1p.value (w : W1p volume advDiffRect 2))).congr
          (Filter.Eventually.of_forall fun x ↦ by
            simp only [RCLike.inner_apply, conj_trivial, mul_comm])
      refine hint0.congr ?_
      filter_upwards [hh_mem.coeFn_toLp, hw_ae] with x hhx hwx
      rw [hhx, hwx]
    have hnonneg :
        0 ≤ᵐ[volume.restrict (advDiffRect : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ h x * g x := by
      refine (ae_restrict_mem advDiffRect.isOpen.measurableSet).mono fun x hx ↦ ?_
      exact mul_nonneg (hh_nonneg x hx) (hg_pos x hx).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (x₀ < x.ofLp 0 ∧ x.ofLp 0 < x₁) ∧ (y₀ < x.ofLp 1 ∧ x.ofLp 1 < y₁)}
    have hB_open : IsOpen B := by
      have heq : B =
          ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Ioo x₀ x₁) ∩
            ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Ioo y₀ y₁) := by
        ext x; simp [B]
      rw [heq]
      exact (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
    have hB_ne : B.Nonempty := by
      refine ⟨WithLp.toLp 2 ![(x₀ + x₁) / 2, (y₀ + y₁) / 2], ?_⟩
      change (x₀ < (WithLp.toLp 2 ![(x₀ + x₁) / 2, (y₀ + y₁) / 2]).ofLp 0 ∧
          (WithLp.toLp 2 ![(x₀ + x₁) / 2, (y₀ + y₁) / 2]).ofLp 0 < x₁) ∧
        (y₀ < (WithLp.toLp 2 ![(x₀ + x₁) / 2, (y₀ + y₁) / 2]).ofLp 1 ∧
          (WithLp.toLp 2 ![(x₀ + x₁) / 2, (y₀ + y₁) / 2]).ofLp 1 < y₁)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hB_sub_rect : B ⊆ (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      change (0 < x.ofLp 0 ∧ x.ofLp 0 < 3) ∧ (0 < x.ofLp 1 ∧ x.ofLp 1 < 1)
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have hB_sub :
        B ⊆ Function.support (fun x ↦ h x * g x) ∩
          (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      refine ⟨?_, hB_sub_rect hx⟩
      rw [Function.mem_support]
      exact (mul_pos (hh_pos x hx) (hg_pos x (hB_sub_rect hx))).ne'
    exact lt_of_lt_of_le (hB_open.measure_pos volume hB_ne) (measure_mono hB_sub)
  exact hint_pos.ne'

private lemma setIntegral_drift_zero (b : EuclideanSpace ℝ (Fin 2))
    (w : W1p0 volume advDiffRect 2) :
    (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪b, W1p.gradient ((0 : W1p0 volume advDiffRect 2) : W1p volume advDiffRect 2) x⟫ *
        W1p.value (w : W1p volume advDiffRect 2) x ∂volume) = 0 := by
  rw [← inner_advDiffDirGradL_valueL b
    ((0 : W1p0 volume advDiffRect 2) : W1p volume advDiffRect 2)
    (w : W1p volume advDiffRect 2)]
  change ⟪advDiffDirGradL b 0, W1p.valueL (w : W1p volume advDiffRect 2)⟫ = 0
  rw [map_zero, inner_zero_left]

private lemma advDiff_primal_ne_zero_of_sol
    {b : EuclideanSpace ℝ (Fin 2)} {u : W1p0 volume advDiffRect 2}
    (hu : IsAdvDiffWeakSolution b (advDiffSource_memLp.toLp advDiffSource) u) :
    u ≠ 0 := by
  obtain ⟨w, hw_ae, _, _⟩ := exists_advDiffRect_nonzero_bubble
  intro hu0
  have h0_sol : IsAdvDiffWeakSolution b (advDiffSource_memLp.toLp advDiffSource) 0 := hu0 ▸ hu
  rw [isAdvDiffWeakSolution_iff] at h0_sol
  have hw_eq := h0_sol w
  have hgrad0 : W1p.gradient ((0 : W1p0 volume advDiffRect 2) : W1p volume advDiffRect 2) = 0 := by
    change W1p.gradient (0 : W1p volume advDiffRect 2) = 0
    rw [← W1p.gradientL_apply, map_zero]
  have hform0 : advDiffWeakForm b 0 w = 0 := by
    rw [advDiffWeakForm_apply, setIntegral_drift_zero b w, hgrad0, inner_zero_left, neg_zero,
      add_zero]
  have hpair0 :
      ⟪advDiffSource_memLp.toLp advDiffSource, W1p.value (w : W1p volume advDiffRect 2)⟫ = 0 :=
    hw_eq.symm.trans hform0
  have hpair_ne := setIntegral_advDiffRect_mul_bubble_pos advDiffSource_memLp
    (x₀ := 1) (x₁ := 5 / 2) (y₀ := 1 / 6) (y₁ := 5 / 6)
    (fun x _ ↦ by
      dsimp only [advDiffSource]
      split_ifs with hx
      · have h1 : 0 ≤ 10000 * (x.ofLp 0 - 1) * (5 / 2 - x.ofLp 0) *
            (x.ofLp 1 - 1 / 6) * (5 / 6 - x.ofLp 1) := by
          have := hx.1.1; have := hx.1.2; have := hx.2.1; have := hx.2.2
          positivity
        linarith
      · exact le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x hx ↦ by
      dsimp only [advDiffSource]
      rw [ite_eq_left_iff.mpr (fun hnot ↦
        (hnot ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩).elim)]
      have h1 : 0 < 10000 * (x.ofLp 0 - 1) * (5 / 2 - x.ofLp 0) *
          (x.ofLp 1 - 1 / 6) * (5 / 6 - x.ofLp 1) := by
        have := hx.1.1; have := hx.1.2; have := hx.2.1; have := hx.2.2
        positivity
      linarith)
    w hw_ae
  exact hpair_ne hpair0

private lemma advDiff_adjoint_ne_zero_of_sol
    {b : EuclideanSpace ℝ (Fin 2)} {φ : W1p0 volume advDiffRect 2}
    (hφ : IsAdvDiffAdjointWeakSolution b (advDiffQoIWeight_memLp.toLp advDiffQoIWeight) φ) :
    φ ≠ 0 := by
  obtain ⟨w, hw_ae, _, _⟩ := exists_advDiffRect_nonzero_bubble
  intro hφ0
  have h0_sol : IsAdvDiffAdjointWeakSolution b (advDiffQoIWeight_memLp.toLp advDiffQoIWeight) 0 :=
    hφ0 ▸ hφ
  rw [isAdvDiffAdjointWeakSolution_iff] at h0_sol
  have hw_eq := h0_sol w
  have hgrad0 : W1p.gradient ((0 : W1p0 volume advDiffRect 2) : W1p volume advDiffRect 2) = 0 := by
    change W1p.gradient (0 : W1p volume advDiffRect 2) = 0
    rw [← W1p.gradientL_apply, map_zero]
  rw [setIntegral_drift_zero b w, hgrad0, inner_zero_left, neg_zero, sub_zero, zero_add] at hw_eq
  have hpair_ne := setIntegral_advDiffRect_mul_bubble_pos advDiffQoIWeight_memLp
    (x₀ := 1) (x₁ := 3 / 2) (y₀ := 1 / 3) (y₁ := 2 / 3)
    (fun x _ ↦ by
      dsimp only [advDiffQoIWeight]
      split_ifs <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x hx ↦ by
      dsimp only [advDiffQoIWeight]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hx).elim)]
      norm_num)
    w hw_ae
  exact hpair_ne hw_eq

/-- **Non-Degenerate Section 5.5 Existence & Nontriviality Witness (`main.tex:1154-1191`)**:
For the Section 5.5 parameters `b = (1400, 0)^T`, `f = advDiffSource`, and `ψ = advDiffQoIWeight`,
there exist unique weak primal and adjoint solutions `u, φ ∈ W^{1,2}_0((0, 3) × (0, 1))`, both
strictly nonzero (verified by pairing against the bubble `exists_advDiffRect_nonzero_bubble`),
satisfying the standard QoI error representation `\eqref{eq:adv_error_rep}`. -/
theorem exists_advDiff_solution_witness :
    ∃ (u φ : W1p0 volume advDiffRect 2),
      IsAdvDiffWeakSolution (advDiffVelocity 1400)
        (advDiffSource_memLp.toLp advDiffSource) u ∧
      (∀ u' : W1p0 volume advDiffRect 2,
        IsAdvDiffWeakSolution (advDiffVelocity 1400)
          (advDiffSource_memLp.toLp advDiffSource) u' → u' = u) ∧
      IsAdvDiffAdjointWeakSolution (advDiffVelocity 1400)
        (advDiffQoIWeight_memLp.toLp advDiffQoIWeight) φ ∧
      (∀ φ' : W1p0 volume advDiffRect 2,
        IsAdvDiffAdjointWeakSolution (advDiffVelocity 1400)
          (advDiffQoIWeight_memLp.toLp advDiffQoIWeight) φ' → φ' = φ) ∧
      u ≠ 0 ∧
      φ ≠ 0 ∧
      ∀ U : W1p0 volume advDiffRect 2,
        stationaryStandardQoI
            (W1p.valueL (mu := volume) (Omega := advDiffRect) (p := 2)).toLinearMap
            (advDiffQoIWeight_memLp.toLp advDiffQoIWeight)
            ((u : W1p volume advDiffRect 2) - (U : W1p volume advDiffRect 2)) =
          -⟪W1p.gradient (U : W1p volume advDiffRect 2),
              W1p.gradient (φ : W1p volume advDiffRect 2)⟫ +
            (∫ x in (advDiffRect : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪advDiffVelocity 1400, W1p.gradient (U : W1p volume advDiffRect 2) x⟫ *
                W1p.value (φ : W1p volume advDiffRect 2) x ∂volume) -
            ⟪advDiffSource_memLp.toLp advDiffSource,
              W1p.value (φ : W1p volume advDiffRect 2)⟫ := by
  have hex_u := existsUnique_isAdvDiffWeakSolution (advDiffVelocity 1400)
    (advDiffSource_memLp.toLp advDiffSource)
  have hex_φ := existsUnique_isAdvDiffAdjointWeakSolution (advDiffVelocity 1400)
    (advDiffQoIWeight_memLp.toLp advDiffQoIWeight)
  rcases hex_u with ⟨u, hu, hu_uniq⟩
  rcases hex_φ with ⟨φ, hφ, hφ_uniq⟩
  exact ⟨u, φ, hu, hu_uniq, hφ, hφ_uniq, advDiff_primal_ne_zero_of_sol hu,
    advDiff_adjoint_ne_zero_of_sol hφ,
    fun U ↦ adv_diff_standard_error_representation hu hφ⟩

end AdvectionDiffusion

end Papers.arxiv_2206_02905
