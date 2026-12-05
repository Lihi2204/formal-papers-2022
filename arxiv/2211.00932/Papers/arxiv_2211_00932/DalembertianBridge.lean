module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "PDM Klein-Gordon particles
   in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform
   magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy
   correlations", arXiv:2211.00932 (v2), https://arxiv.org/abs/2211.00932, DOI:
   https://doi.org/10.1142/S0219887823502213. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00932.KleinGordonOperators

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Det
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.NonsingularInverse
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Manifold d'Alembertian Bridge and Section 2 Operator Discrepancies

Formalization of the pseudo-Riemannian d'Alembertian coordinate bridge and Section 2 operator
discrepancy counterexamples for Omar Mustafa (`arXiv:2211.00932v2`):

1. Exact bridge connecting `(srDislocationMetric hα Ω δ).dalembertian` on `srChartDomain` to the
   coordinate divergence formula `(e5)` in the uncoupled case (`A_φ = 0`, `g = 1`, `m₀ = 0`,
   `S = 0`).
2. Counterexamples distinguishing the literal `(e6)+(e7)` ordering and the literal typeset
   `(e8)` (missing `∂_t` in the second term) from the repaired Klein-Gordon operator
   `kgOperatorE8Repaired`.

## Main declarations

* `Papers.arxiv_2211_00932.srDislocationMetric_dalembertian_eq_coord`,
  `Papers.arxiv_2211_00932.kgOperatorE5_uncoupled_eq_dalembertian`.
* `Papers.arxiv_2211_00932.not_kgOperatorE6_eq_kgOperatorE8Repaired`,
  `Papers.arxiv_2211_00932.not_kgOperatorE8Literal_eq_kgOperatorE8Repaired`.

## Source correspondence

* `GodelPDM1.tex` Section 2 (`arXiv:2211.00932v2`):
  - `e5` (`L118-121`): `srDislocationMetric_dalembertian_eq_coord`,
    `Papers.arxiv_2211_00932.kgOperatorE5_uncoupled_eq_dalembertian`.
  - `e6` (`L124-133`), `e7` (`L137-141`), `e8` (`L143-154`):
    `not_kgOperatorE6_eq_kgOperatorE8Repaired`, `not_kgOperatorE8Literal_eq_kgOperatorE8Repaired`.

## Source notes

* Operator ordering discrepancy (`GodelPDM1.tex:127-128, 138, 146-148`): `(e6)` writes
  `(1/r) \tilde{D}_r r \tilde{D}_r` with `(e7)` defining `\tilde{D}_r = \partial_r + \mathcal{F}_r`
  on both factors, whereas `(e8)` and `(e11)-(e12)` use the symmetric PDM factorization
  `(1/r)(\partial_r + \mathcal{F}_r) r (\partial_r - \mathcal{F}_r)`.
* Typographical discrepancy (`GodelPDM1.tex:145`): `(e8)` omits `\partial_t` in its second term
  `-(2\Omega/\alpha)(\partial_\varphi - i e A_\varphi)`, whereas `(e6)` has
  `\tilde{D}_t \tilde{D}_\varphi` and `(e11)-(e13)` require
  `-(2\Omega/\alpha)\partial_t(\partial_\varphi - i e A_\varphi)`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Matrix Set TauCeti.Manifold Topology TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_00932

/-! ### 0. Local Coordinate Divergence Formula for Smooth Nondegenerate Metrics -/

section ChartDensity

open CovariantDerivative FiberBundle Riemannian.Tensor

private theorem contDiffAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt |t|) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hneg' : -u ≠ 0 := by linarith
    have hd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt (-t)) u :=
      (Real.contDiffAt_sqrt hneg').comp u contDiffAt_id.neg
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [abs_of_neg ht]
  · refine (Real.contDiffAt_sqrt hpos.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    rw [abs_of_pos ht]

private theorem hasDerivAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |t|) (Real.sqrt |u| / (2 * u)) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hneg_pos : 0 < -u := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (1 / (2 * Real.sqrt (-u)) * (-1)) u :=
      (Real.hasDerivAt_sqrt hneg_pos.ne').comp u (hasDerivAt_id u).neg
    have hval : 1 / (2 * Real.sqrt (-u)) * (-1) = Real.sqrt |u| / (2 * u) := by
      rw [abs_of_neg hneg]
      have hs : Real.sqrt (-u) ≠ 0 := (Real.sqrt_pos.2 hneg_pos).ne'
      have hsq : Real.sqrt (-u) ^ 2 = -u := Real.sq_sqrt hneg_pos.le
      field_simp
      nlinarith
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [abs_of_neg ht]
  · have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hpos.ne'
    have hval : 1 / (2 * Real.sqrt u) = Real.sqrt |u| / (2 * u) := by
      rw [abs_of_pos hpos]
      have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hpos.le
      field_simp
      nlinarith
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    rw [abs_of_pos ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private def chartGramMatrix (α x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ g x (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x)

private theorem chartGramMatrix_apply (α x : M) (i j : Fin (Module.finrank ℝ E)) :
    chartGramMatrix g α x i j =
      g x (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x) := rfl

private theorem chartGramMatrix_eq_toMatrix (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartGramMatrix g α x =
      LinearMap.BilinForm.toMatrix
        ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx)
        (g x).toBilinForm := by
  ext i j
  rw [chartGramMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    ContinuousLinearMap.toBilinForm_apply,
    chartLocalFrame_apply_of_mem_chart_source α (by simpa using hx),
    chartLocalFrame_apply_of_mem_chart_source α (by simpa using hx)]

private theorem chartGramMatrix_det_ne_zero (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (chartGramMatrix g α x).det ≠ 0 := by
  rw [chartGramMatrix_eq_toMatrix g α hx]
  exact ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx)).1
    (g.nondegenerate x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffOn_matrix_det_of_entries {n : ℕ∞ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : M → Matrix ι ι ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) n (fun x ↦ A x i j) s) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ (A x).det) s := by
  classical
  have hexp : (fun x : M ↦ (A x).det) =
      fun x : M ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum fun σ _ ↦ ?_
  exact (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).mul
    (contMDiffOn_finsetProd fun i _ ↦ hA (σ i) i)

private theorem contMDiffOn_chartGramMatrix_entry (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (fun x ↦ chartGramMatrix g α x i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x hx
  have hU := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx
  have hi := (contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) α i).contMDiffAt hU
  have hj := (contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) α j).contMDiffAt hU
  have h := ((g.contMDiff.contMDiffAt.clm_bundle_apply hi).clm_bundle_apply hj)
  exact (contMDiffAt_totalSpace_iff.1 h).2.contMDiffWithinAt

private theorem contMDiffOn_chartGramMatrix_det (α : M) :
    ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (fun x ↦ (chartGramMatrix g α x).det)
      (trivializationAt E (TangentSpace I) α).baseSet :=
  contMDiffOn_matrix_det_of_entries (contMDiffOn_chartGramMatrix_entry g α)

private theorem mvfderiv_chartGramMatrix_apply
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I y)
    (i j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (fun z ↦ chartGramMatrix g α z i j) y v =
      g y (cov (chartLocalFrame (I := I) α i) y v) (chartLocalFrame (I := I) α j y) +
        g y (chartLocalFrame (I := I) α i y) (cov (chartLocalFrame (I := I) α j) y v) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hframe (k : Fin (Module.finrank ℝ E)) : MDiffAt (T% (chartLocalFrame (I := I) α k)) y :=
    ((contMDiffOn_chartLocalFrame (I := I) (n := 1) α k).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  simpa only [chartGramMatrix_apply] using hcov.mvfderiv_eq (hframe i) (hframe j) v

private theorem mvfderiv_det_chartGramMatrix
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ (chartGramMatrix g α z).det) y v =
      2 * (chartGramMatrix g α y).det *
        ∑ k, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
          (cov (chartLocalFrame (I := I) α k) y v) := by
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  let G := chartGramMatrix g α y
  let P : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun k i ↦ e.localFrameCoeff I b k y (cov (chartLocalFrame (I := I) α i) y v)
  have hexp (i : Fin (Module.finrank ℝ E)) :
      cov (chartLocalFrame (I := I) α i) y v = ∑ k, P k i • chartLocalFrame (I := I) α k y := by
    simpa [P, chartLocalFrame_def] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
        (s := fun _ ↦ cov (chartLocalFrame (I := I) α i) y v) hy
  have hdG : (Matrix.of fun i j ↦ mvfderiv I (fun z ↦ chartGramMatrix g α z i j) y v) =
      Pᵀ * G + G * P := by
    ext i j
    rw [Matrix.of_apply, mvfderiv_chartGramMatrix_apply g hcov α hy v i j, hexp i, hexp j,
      map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
    simp [Matrix.mul_apply, G, chartGramMatrix_apply, map_smul, smul_eq_mul, mul_comm]
  have hGdet : IsUnit G.det := (chartGramMatrix_det_ne_zero g α hy).isUnit
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt I 𝓘(ℝ) (fun z ↦ chartGramMatrix g α z i j) y :=
    (((contMDiffOn_chartGramMatrix_entry g α i j).of_le (by simp)).contMDiffAt
      (e.open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  rw [TauCeti.mvfderiv_det_apply hentry hGdet, hdG,
    Matrix.trace_nonsing_inv_mul_transpose_mul_add_mul hGdet]
  simp [P, Matrix.trace, e, b, mul_assoc, mul_left_comm]

private def chartVolumeDensity (α x : M) : ℝ :=
  Real.sqrt |(chartGramMatrix g α x).det|

private theorem chartVolumeDensity_def (α x : M) :
    chartVolumeDensity g α x = Real.sqrt |(chartGramMatrix g α x).det| := rfl

private theorem contMDiffOn_chartVolumeDensity (α : M) :
    ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (chartVolumeDensity g α)
      (trivializationAt E (TangentSpace I) α).baseSet := fun x hx ↦
  (contDiffAt_sqrt_abs (chartGramMatrix_det_ne_zero g α hx)).comp_contMDiffWithinAt
    (f := fun y : M ↦ (chartGramMatrix g α y).det)
    (contMDiffOn_chartGramMatrix_det g α x hx)

private theorem mvfderiv_chartVolumeDensity
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I y) :
    mvfderiv I (chartVolumeDensity g α) y v =
      chartVolumeDensity g α y *
        ∑ k, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
          (cov (chartLocalFrame (I := I) α k) y v) := by
  have hdet : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ (chartGramMatrix g α z).det) y :=
    (((contMDiffOn_chartGramMatrix_det g α).of_le (by simp)).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  have hne : (chartGramMatrix g α y).det ≠ 0 := chartGramMatrix_det_ne_zero g α hy
  have hsqrt := hasDerivAt_sqrt_abs hne
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (φ := fun t : ℝ ↦ Real.sqrt |t|)
    (g := fun z ↦ (chartGramMatrix g α z).det) hsqrt.differentiableAt hdet v
  rw [Function.comp_def, hsqrt.hasFDerivAt.fderiv, mvfderiv_det_chartGramMatrix g hcov α hy v,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    show (fun z ↦ Real.sqrt |(chartGramMatrix g α z).det|) = chartVolumeDensity g α from rfl,
    ← chartVolumeDensity_def g α y] at hcomp
  rw [hcomp]
  field_simp [hne]

private theorem mvfderiv_chartVolumeDensity_chartLocalFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (chartVolumeDensity g α) y (chartLocalFrame (I := I) α j y) =
      chartVolumeDensity g α y *
        ∑ k, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
          g.leviCivitaConnection k j k y := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion
  rw [mvfderiv_chartVolumeDensity g
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible α hy]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [christoffelSymbol_comm ht _ α (by simpa using hy) k j k, christoffelSymbol_apply,
    chartLocalFrame_def]

private theorem divVec_eq_sum_christoffelSymbol (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) y) :
    divVec g.leviCivitaConnection X y = ∑ k,
      (mvfderiv I (fun z ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
          (Module.finBasis ℝ E) k z (X z)) y (chartLocalFrame (I := I) α k y) +
        ∑ j, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) j y
            (X y) *
          christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
            g.leviCivitaConnection k j k y) := by
  classical
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  rw [divVec_def, trace_eq_sum_localFrameCoeff I b hy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, covariantDerivative_apply_localFrame_eq_sum b
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) hy hX k, map_sum]
  simp [localFrameCoeff_localFrame b hy, chartLocalFrame_def, e, b]

private theorem chartVolumeDensity_mul_divVec (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) y) :
    chartVolumeDensity g α y * divVec g.leviCivitaConnection X y =
      ∑ k, mvfderiv I (fun z ↦ chartVolumeDensity g α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z (X z))
          y (chartLocalFrame (I := I) α k y) := by
  have hρ : MDiffAt (chartVolumeDensity g α) y :=
    (((contMDiffOn_chartVolumeDensity g α).of_le (by simp)).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  have hprod (k : Fin (Module.finrank ℝ E)) (w : TangentSpace I y) :
      mvfderiv I (fun z ↦ chartVolumeDensity g α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z (X z))
          y w =
        chartVolumeDensity g α y * mvfderiv I (fun z ↦
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z
            (X z)) y w +
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
            (X y) * mvfderiv I (chartVolumeDensity g α) y w :=
    congrArg (fun L ↦ L w)
      (mvfderiv_mul hρ (mdifferentiableAt_localFrameCoeff (Module.finBasis ℝ E) hy hX k))
  simp only [divVec_eq_sum_christoffelSymbol g α hy hX, hprod,
    mvfderiv_chartVolumeDensity_chartLocalFrame g α hy, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end ChartDensity

/-! ### 1. Manifold d'Alembertian Bridge on `srChartDomain` -/

private lemma srChartDomain_coordPartialReal_eq {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : DifferentiableAt ℝ φ x) (μ : Fin 4) :
    coordPartialReal μ φ x = fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 4) ℝ μ) := by
  rw [coordPartialReal_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)
      (EuclideanSpace.basisFun (Fin 4) ℝ μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin 4) ℝ μ)).const_add x
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ x)
      (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ μ) := by
    simpa using hφ.hasFDerivAt
  change deriv (φ ∘ fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) 0 = _
  exact (hφ0.comp_hasDerivAt (0 : ℝ) hline).deriv

private lemma srChartDomain_lorentzGrad_repr {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : srChartDomain) (μ : Fin 4) :
    (srCoordBasis x).repr
        (TauCeti.Manifold.lorentzGrad (srDislocationMetric hα Ω δ)
          (fun y : srChartDomain ↦ φ y.1) x) μ =
      ∑ ν : Fin 4, srDislocationContraMatrix α Ω δ (x.1 1) μ ν *
        coordPartialReal ν φ x.1 := by
  let g := srDislocationMetric hα Ω δ
  let u : srChartDomain → ℝ := fun y ↦ φ y.1
  let B := srCoordBasis x
  let vGrad := TauCeti.Manifold.lorentzGrad g u x
  have hm_deriv (ν : Fin 4) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) u x (B ν) = coordPartialReal ν φ x.1 := by
    have hcomp : u = φ ∘ Subtype.val := rfl
    have hx_diff : DifferentiableAt ℝ φ x.1 := (hφ.differentiable (by norm_num)) x.1
    rw [hcomp, mvfderiv_comp_apply_of_eq x hx_diff.mdifferentiableAt
      ((contMDiff_subtype_val x).mdifferentiableAt one_ne_zero) rfl (B ν)]
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hB_eq : NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x (B ν)) =
        EuclideanSpace.basisFun (Fin 4) ℝ ν := by
      dsimp only [B]
      rw [tangentSpaceOpenEquiv_srCoordBasis, ContinuousLinearEquiv.apply_symm_apply]
    rw [hB_eq, srChartDomain_coordPartialReal_eq hx_diff ν]
  have hcov (ν : Fin 4) :
      ∑ ρ : Fin 4, srDislocationCovMatrix α Ω δ (x.1 1) ν ρ * B.repr vGrad ρ =
        coordPartialReal ν φ x.1 := by
    have hexp : vGrad = ∑ ρ : Fin 4, B.repr vGrad ρ • B ρ := (B.sum_repr vGrad).symm
    have hpair := apply_lorentzGrad_apply g u x (B ν)
    change g x vGrad (B ν) = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) u x (B ν) at hpair
    rw [hm_deriv ν] at hpair
    nth_rw 1 [hexp] at hpair
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
      map_smul, smul_apply, smul_eq_mul] at hpair
    rw [← hpair]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hgram : g x (B ρ) (B ν) = srDislocationCovMatrix α Ω δ (x.1 1) ν ρ := by
      have htm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M ρ ν)
        (toMatrix_srDislocationMetric_srCoordBasis hα Ω δ x)
      rw [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply] at htm
      dsimp only [g, B]
      rw [htm, (isSymm_srDislocationCovMatrix α Ω δ (x.1 1)).apply]
    rw [hgram, mul_comm]
  have hmul := congrArg (fun w : Fin 4 → ℝ ↦
    (srDislocationContraMatrix α Ω δ (x.1 1) *ᵥ w) μ) (funext hcov)
  have hprod : (srDislocationContraMatrix α Ω δ (x.1 1) *ᵥ
      fun ν ↦ ∑ ρ, srDislocationCovMatrix α Ω δ (x.1 1) ν ρ * B.repr vGrad ρ) μ =
      ((srDislocationContraMatrix α Ω δ (x.1 1) *
        srDislocationCovMatrix α Ω δ (x.1 1)) *ᵥ (fun ρ ↦ B.repr vGrad ρ)) μ := by
    change (srDislocationContraMatrix α Ω δ (x.1 1) *ᵥ
      (srDislocationCovMatrix α Ω δ (x.1 1) *ᵥ B.repr vGrad)) μ = _
    rw [← Matrix.mulVec_mulVec]
  have hxpos : x.1 1 ≠ 0 := ((mem_srChartDomain_iff x.1).mp x.2).ne'
  rw [hprod, srDislocationContraMatrix_mul_cov hα hxpos, Matrix.one_mulVec] at hmul
  exact hmul

/-- On the coordinate chart `srChartDomain`, the Lorentzian d'Alembertian
`(srDislocationMetric hα Ω δ).dalembertian` of a smooth scalar field `φ` coincides with the
coordinate divergence formula `(e5)` (`A_φ = 0, g = 1, m₀ = 0, S = 0`). -/
theorem srDislocationMetric_dalembertian_eq_coord {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} (hφ : ContDiff ℝ ∞ φ) (x₀ : srChartDomain) :
    (srDislocationMetric hα Ω δ).dalembertian (fun y : srChartDomain ↦ φ y.1) x₀ =
      (|α| * x₀.1 1)⁻¹ * ∑ μ : Fin 4, coordPartialReal μ
        (fun y ↦ |α| * y 1 * ∑ ν : Fin 4,
          srDislocationContraMatrix α Ω δ (y 1) μ ν * coordPartialReal ν φ y) x₀.1 := by
  let E := EuclideanSpace ℝ (Fin 4)
  let I : ModelWithCorners ℝ E E := 𝓘(ℝ, E)
  let g := srDislocationMetric hα Ω δ
  let u : srChartDomain → ℝ := fun y ↦ φ y.1
  let X : Π y : srChartDomain, TangentSpace I y := TauCeti.Manifold.lorentzGrad g u
  let bStd := EuclideanSpace.basisFun (Fin 4) ℝ
  have hfr : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
  let σ : Fin 4 ≃ Fin (Module.finrank ℝ E) := (Fin.castOrderIso hfr.symm).toEquiv
  let bFin : Module.Basis (Fin 4) ℝ E := (Module.finBasis ℝ E).reindex σ.symm
  have hbFin_eq (k : Fin 4) : Module.finBasis ℝ E (σ k) = bFin k := by
    simp only [bFin, Module.Basis.reindex_apply, Equiv.symm_symm]
  let C : Matrix (Fin 4) (Fin 4) ℝ := bStd.toBasis.toMatrix bFin
  let Cinv : Matrix (Fin 4) (Fin 4) ℝ := bFin.toMatrix bStd.toBasis
  have hC_mul : C * Cinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bStd.toBasis bFin
  have hC_isUnit : IsUnit C.det :=
    isUnit_iff_exists_inv.mpr ⟨Cinv.det, by rw [← Matrix.det_mul, hC_mul, Matrix.det_one]⟩
  have hC_ne : C.det ≠ 0 := hC_isUnit.ne_zero
  have hev_frame : ∀ᶠ y in nhds x₀, ∀ k : Fin 4,
      tangentSpaceOpenEquiv (I := I) y
          (Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ k) y) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm (bFin k) := by
    have hev := TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (𝕜 := ℝ) (I := I) x₀
    filter_upwards [hev] with y hy k
    rw [Riemannian.Tensor.chartLocalFrame_eq_symmL (I := I) x₀ y (σ k)]
    have h1 := hy (Module.finBasis ℝ E (σ k))
    have hsymm_amb : (trivializationAt E (TangentSpace I : E → Type _) x₀.1).symmL ℝ y.1
        (Module.finBasis ℝ E (σ k)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm (bFin k) := by
      rw [TangentBundle.symmL_model_space, ← hbFin_eq k]
      rfl
    exact h1.trans hsymm_amb
  have hev_frame_sr : ∀ᶠ y in nhds x₀, ∀ k : Fin 4,
      Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ k) y =
        ∑ i : Fin 4, C i k • srCoordBasis y i := by
    filter_upwards [hev_frame] with y hy k
    apply (tangentSpaceOpenEquiv (I := I) y).injective
    rw [hy k, map_sum]
    have hb_eq : bFin k = ∑ i : Fin 4, C i k • bStd i := by
      have hsr := (bStd.toBasis.sum_repr (bFin k)).symm
      simpa only [C, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis] using hsr
    calc (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm (bFin k)
        = (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm (∑ i : Fin 4, C i k • bStd i) := by
            rw [hb_eq]
      _ = ∑ i : Fin 4, C i k • (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm (bStd i) := by
            simp only [map_sum, map_smul]
      _ = ∑ i : Fin 4, C i k • tangentSpaceOpenEquiv (I := I) y (srCoordBasis y i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [tangentSpaceOpenEquiv_srCoordBasis y i]
      _ = ∑ i : Fin 4, tangentSpaceOpenEquiv (I := I) y (C i k • srCoordBasis y i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
  have hev_gram : ∀ᶠ y in nhds x₀,
      chartGramMatrix g x₀ y =
        (Cᵀ * srDislocationCovMatrix α Ω δ (y.1 1) * C).submatrix σ.symm σ.symm := by
    filter_upwards [hev_frame_sr] with y hy
    ext k l
    simp only [chartGramMatrix_apply, Matrix.submatrix_apply]
    have hfk := hy (σ.symm k)
    have hfl := hy (σ.symm l)
    simp only [Equiv.apply_symm_apply] at hfk hfl
    rw [hfk, hfl]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
      map_smul, smul_apply, smul_eq_mul]
    have htoM (i j : Fin 4) :
        g y (srCoordBasis y i) (srCoordBasis y j) = srDislocationCovMatrix α Ω δ (y.1 1) i j := by
      have htm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i j)
        (toMatrix_srDislocationMetric_srCoordBasis hα Ω δ y)
      dsimp only [g]
      rwa [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply] at htm
    simp only [htoM, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hev_dens : ∀ᶠ y in nhds x₀,
      chartVolumeDensity g x₀ y = |C.det| * (|α| * y.1 1) := by
    filter_upwards [hev_gram] with y hy
    rw [chartVolumeDensity_def, hy]
    have hdet_sub :
        ((Cᵀ * srDislocationCovMatrix α Ω δ (y.1 1) * C).submatrix σ.symm σ.symm).det =
          (Cᵀ * srDislocationCovMatrix α Ω δ (y.1 1) * C).det := by
      rw [← Matrix.reindex_apply]
      exact Matrix.det_reindex_self σ _
    have hypos : 0 ≤ y.1 1 := le_of_lt ((mem_srChartDomain_iff y.1).mp y.2)
    rw [hdet_sub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      det_srDislocationCovMatrix, show C.det * (-(α ^ 2 * y.1 1 ^ 2)) * C.det =
        -(C.det ^ 2 * (α ^ 2 * y.1 1 ^ 2)) by ring, abs_neg, abs_mul, abs_pow, sq_abs,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs,
      sq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hypos]
  have hev_coeff : ∀ᶠ y in nhds x₀, ∀ k : Fin 4,
      (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I
          (Module.finBasis ℝ E) (σ k) y (X y) =
        ∑ μ : Fin 4, Cinv k μ * ((srCoordBasis y).repr (X y) μ) := by
    filter_upwards [hev_frame_sr,
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with y hy hy_base k
    have hexp : X y = ∑ μ : Fin 4, (srCoordBasis y).repr (X y) μ • srCoordBasis y μ :=
      ((srCoordBasis y).sum_repr (X y)).symm
    have hsr_exp (μ : Fin 4) :
        srCoordBasis y μ = ∑ l : Fin 4, Cinv l μ •
          Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ l) y := by
      have hmat : ∀ j : Fin 4,
          (∑ l : Fin 4, Cinv l μ • C j l) = if j = μ then 1 else 0 := by
        intro j
        have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M j μ) hC_mul
        rw [Matrix.mul_apply, Matrix.one_apply] at hij
        calc ∑ l : Fin 4, Cinv l μ • C j l
            = ∑ l : Fin 4, C j l * Cinv l μ := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [smul_eq_mul, mul_comm]
          _ = if j = μ then 1 else 0 := hij
      calc srCoordBasis y μ
          = ∑ j : Fin 4, (if j = μ then (1 : ℝ) else 0) • srCoordBasis y j := by
              simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
        _ = ∑ j : Fin 4, (∑ l : Fin 4, Cinv l μ • C j l) • srCoordBasis y j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hmat j]
        _ = ∑ l : Fin 4, Cinv l μ • ∑ j : Fin 4, C j l • srCoordBasis y j := by
            simp only [Finset.sum_smul, smul_smul, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [smul_eq_mul, mul_comm]
        _ = ∑ l : Fin 4, Cinv l μ • Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ l) y := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hy l]
    have hx_frame : X y = ∑ l : Fin 4, (∑ μ : Fin 4, Cinv l μ * (srCoordBasis y).repr (X y) μ) •
        Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ l) y := by
      calc X y = ∑ μ : Fin 4, (srCoordBasis y).repr (X y) μ • srCoordBasis y μ := hexp
        _ = ∑ μ : Fin 4, (srCoordBasis y).repr (X y) μ •
              ∑ l : Fin 4, Cinv l μ • Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ l) y := by
            refine Finset.sum_congr rfl fun μ _ ↦ by rw [hsr_exp μ]
        _ = _ := by
            simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
              rw [mul_comm]
    conv_lhs => rw [hx_frame, map_sum]
    simp only [map_smul, smul_eq_mul, Riemannian.Tensor.chartLocalFrame_def,
      localFrameCoeff_localFrame (Module.finBasis ℝ E) hy_base, σ.injective.eq_iff,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hX_smooth : CMDiff ∞ (T% X) :=
    contMDiff_lorentzGrad g ((hφ.contMDiff).comp contMDiff_subtype_val)
  have hdiv := chartVolumeDensity_mul_divVec g x₀
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
    ((hX_smooth x₀).mdifferentiableAt (by simp))
  change chartVolumeDensity g x₀ x₀ * g.dalembertian u x₀ = _ at hdiv
  have hdens_x0 : chartVolumeDensity g x₀ x₀ = |C.det| * (|α| * x₀.1 1) := hev_dens.self_of_nhds
  let F : Fin 4 → E → ℝ := fun μ y ↦ |α| * y 1 * ∑ ν : Fin 4,
    srDislocationContraMatrix α Ω δ (y 1) μ ν * coordPartialReal ν φ y
  have hF_diff (μ : Fin 4) : DifferentiableAt ℝ (F μ) x₀.1 := by
    have hφ2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) φ := by
      simpa [one_add_one_eq_two] using hφ.of_le (by simp)
    have hfderiv_d : Differentiable ℝ (fderiv ℝ φ) :=
      ((contDiff_succ_iff_fderiv.mp hφ2).2.2).differentiable one_ne_zero
    have hcoord (ν : Fin 4) : Differentiable ℝ (coordPartialReal ν φ) := by
      have hEq : coordPartialReal ν φ = fun y ↦ fderiv ℝ φ y (bStd ν) :=
        funext fun y ↦ srChartDomain_coordPartialReal_eq ((hφ.differentiable (by norm_num)) y) ν
      rw [hEq]
      exact hfderiv_d.clm_apply (differentiable_const _)
    have hr : DifferentiableAt ℝ (fun y : E ↦ y 1) x₀.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt
    have hr0 : x₀.1 1 ≠ 0 := ((mem_srChartDomain_iff x₀.1).mp x₀.2).ne'
    have har0 : α ^ 2 * x₀.1 1 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hr0)
    have hinv_den : DifferentiableAt ℝ (fun y : E ↦ α ^ 2 * (y 1) ^ 2) x₀.1 :=
      (differentiableAt_const (α ^ 2)).fun_mul (hr.fun_pow 2)
    have hrecip : DifferentiableAt ℝ (fun y : E ↦ (α ^ 2 * y 1 ^ 2)⁻¹) x₀.1 :=
      hinv_den.inv har0
    have hconst_div (a : ℝ) :
        DifferentiableAt ℝ (fun y : E ↦ a / (α ^ 2 * y 1 ^ 2)) x₀.1 := by
      simpa only [div_eq_mul_inv] using hrecip.const_mul a
    have hinv_entry (ν : Fin 4) :
        DifferentiableAt ℝ (fun y : E ↦ srDislocationContraMatrix α Ω δ (y 1) μ ν) x₀.1 := by
      fin_cases μ <;> fin_cases ν <;> simp only [srDislocationContraMatrix_apply]
      · exact ((differentiableAt_const (Ω ^ 2)).fun_mul (hr.fun_pow 2)).fun_sub
          (differentiableAt_const (1 : ℝ))
      · exact differentiableAt_const (0 : ℝ)
      · exact differentiableAt_const (-Ω / α)
      · exact differentiableAt_const (Ω * δ / α)
      · exact differentiableAt_const (0 : ℝ)
      · exact differentiableAt_const (1 : ℝ)
      · exact differentiableAt_const (0 : ℝ)
      · exact differentiableAt_const (0 : ℝ)
      · exact differentiableAt_const (-Ω / α)
      · exact differentiableAt_const (0 : ℝ)
      · exact hconst_div 1
      · exact hconst_div (-δ)
      · exact differentiableAt_const (Ω * δ / α)
      · exact differentiableAt_const (0 : ℝ)
      · exact hconst_div (-δ)
      · exact (differentiableAt_const (1 : ℝ)).fun_add (hconst_div (δ ^ 2))
    refine ((differentiableAt_const _).fun_mul hr).fun_mul
      (DifferentiableAt.fun_sum fun ν _ ↦ ?_)
    exact (hinv_entry ν).fun_mul ((hcoord ν) x₀.1)
  have hterm_eq (k : Fin 4) :
      mvfderiv I (fun z ↦ chartVolumeDensity g x₀ z *
          (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I
            (Module.finBasis ℝ E) (σ k) z (X z))
          x₀ (Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ k) x₀) =
        |C.det| * ∑ i : Fin 4, C i k * ∑ μ : Fin 4, Cinv k μ * coordPartialReal i (F μ) x₀.1 := by
    have hev_prod :
        (fun z : srChartDomain ↦ chartVolumeDensity g x₀ z *
            (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I
              (Module.finBasis ℝ E) (σ k) z (X z))
          =ᶠ[nhds x₀]
        fun z : srChartDomain ↦ |C.det| * ∑ μ : Fin 4, Cinv k μ * F μ z.1 := by
      filter_upwards [hev_dens, hev_coeff] with z hdz hcz
      rw [hdz, hcz k]
      simp only [F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      dsimp only [X]
      rw [srChartDomain_lorentzGrad_repr hα Ω δ hφ z μ]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      ring
    rw [hev_prod.mvfderiv_eq]
    have hfr0 := hev_frame_sr.self_of_nhds k
    rw [hfr0, map_sum]
    simp only [map_smul, smul_eq_mul]
    have hderiv_i (i : Fin 4) :
        mvfderiv I (fun z : srChartDomain ↦ |C.det| * ∑ μ : Fin 4, Cinv k μ * F μ z.1) x₀
            (srCoordBasis x₀ i) =
          |C.det| * ∑ μ : Fin 4, Cinv k μ * coordPartialReal i (F μ) x₀.1 := by
      have hsum_comp :
          (fun z : srChartDomain ↦ |C.det| * ∑ μ : Fin 4, Cinv k μ * F μ z.1) =
            (fun y : E ↦ |C.det| * ∑ μ : Fin 4, Cinv k μ * F μ y) ∘ Subtype.val := rfl
      have hambient : DifferentiableAt ℝ
          (fun y : E ↦ |C.det| * ∑ μ : Fin 4, Cinv k μ * F μ y) x₀.1 :=
        (DifferentiableAt.fun_sum fun μ _ ↦ (hF_diff μ).const_mul _).const_mul _
      rw [hsum_comp, mvfderiv_comp_apply_of_eq x₀ hambient.mdifferentiableAt
        ((contMDiff_subtype_val x₀).mdifferentiableAt one_ne_zero) rfl (srCoordBasis x₀ i)]
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hbi : NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀.1
          (tangentSpaceOpenEquiv (I := I) x₀ (srCoordBasis x₀ i)) = bStd i := by
        rw [tangentSpaceOpenEquiv_srCoordBasis, ContinuousLinearEquiv.apply_symm_apply]
      rw [hbi]
      have hfderiv_sum : fderiv ℝ (fun y : E ↦ |C.det| * ∑ μ : Fin 4, Cinv k μ * F μ y) x₀.1 =
          |C.det| • ∑ μ : Fin 4, Cinv k μ • fderiv ℝ (F μ) x₀.1 := by
        rw [fderiv_const_mul (DifferentiableAt.fun_sum fun μ _ ↦ (hF_diff μ).const_mul _),
          fderiv_fun_sum fun μ _ ↦ (hF_diff μ).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ fderiv_const_mul (hF_diff μ) (Cinv k μ)
      rw [hfderiv_sum]
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [srChartDomain_coordPartialReal_eq (hF_diff μ) i]
    simp_rw [hderiv_i]
    calc ∑ i : Fin 4, C i k * (|C.det| * ∑ μ : Fin 4, Cinv k μ * coordPartialReal i (F μ) x₀.1)
        = ∑ i : Fin 4, |C.det| *
            (C i k * ∑ μ : Fin 4, Cinv k μ * coordPartialReal i (F μ) x₀.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = |C.det| * ∑ i : Fin 4, C i k * ∑ μ : Fin 4, Cinv k μ * coordPartialReal i (F μ) x₀.1 :=
          (Finset.mul_sum _ _ _).symm
  have hsum_k :
      (∑ k : Fin (Module.finrank ℝ E), mvfderiv I (fun z ↦ chartVolumeDensity g x₀ z *
          (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I
            (Module.finBasis ℝ E) k z (X z)) x₀
          (Riemannian.Tensor.chartLocalFrame (I := I) x₀ k x₀)) =
        |C.det| * ∑ μ : Fin 4, coordPartialReal μ (F μ) x₀.1 := by
    rw [← σ.sum_comp]
    simp_rw [hterm_eq]
    rw [← Finset.mul_sum]
    congr 1
    calc ∑ k : Fin 4, ∑ i : Fin 4, C i k * ∑ μ : Fin 4, Cinv k μ * coordPartialReal i (F μ) x₀.1
        = ∑ i : Fin 4, ∑ μ : Fin 4, (∑ k : Fin 4, C i k * Cinv k μ) *
            coordPartialReal i (F μ) x₀.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin 4, ∑ μ : Fin 4, (if i = μ then (1 : ℝ) else 0) *
            coordPartialReal i (F μ) x₀.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          have hcc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i μ) hC_mul
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congrArg (· * coordPartialReal i (F μ) x₀.1) hcc
      _ = ∑ μ : Fin 4, coordPartialReal μ (F μ) x₀.1 := by
          rw [Finset.sum_comm]
          simp
  rw [hdens_x0, hsum_k] at hdiv
  have hCabs : |C.det| ≠ 0 := abs_ne_zero.mpr hC_ne
  have hx0pos : x₀.1 1 ≠ 0 := ((mem_srChartDomain_iff x₀.1).mp x₀.2).ne'
  have har : |α| * x₀.1 1 ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hα) hx0pos
  have hdiv2 : |α| * x₀.1 1 * g.dalembertian u x₀ =
      ∑ μ : Fin 4, coordPartialReal μ (F μ) x₀.1 :=
    mul_left_cancel₀ hCabs (by linear_combination hdiv)
  rw [eq_inv_mul_iff_mul_eq₀ har]
  exact hdiv2

/-- Explicit identification of the uncoupled divergence-form operator `kgOperatorE5` (`A_φ = 0`,
`g = 1`, `m₀ = 0`, `S = 0`) on `srChartDomain` with `(srDislocationMetric hα Ω δ).dalembertian`. -/
theorem kgOperatorE5_uncoupled_eq_dalembertian {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} (hφ : ContDiff ℝ ∞ φ) (x₀ : srChartDomain) :
    kgOperatorE5 α Ω δ 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun y ↦ (φ y : ℂ)) x₀.1 =
      (((srDislocationMetric hα Ω δ).dalembertian
        (fun y : srChartDomain ↦ φ y.1) x₀ : ℝ) : ℂ) := by
  have hcov_eq : ∀ (μ : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
      (y : EuclideanSpace ℝ (Fin 4)),
      kgCovDeriv (fun _ ↦ 0) (fun _ ↦ 1) 0 μ ψ y = coordPartial μ ψ y := by
    intro μ ψ y
    fin_cases μ <;> simp [kgMassShiftDeriv_apply]
  have hpartial_ofReal : ∀ (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (x : EuclideanSpace ℝ (Fin 4)),
      coordPartial μ (fun y ↦ (f y : ℂ)) x = (coordPartialReal μ f x : ℂ) := by
    intro μ f x
    rw [coordPartial_apply, coordPartialReal_apply]
    set g : ℝ → ℝ := fun t ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)
    by_cases hg : DifferentiableAt ℝ g 0
    · exact hg.hasDerivAt.ofReal_comp.deriv
    · have hgc : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (g t : ℂ)) 0 := fun h ↦
        hg (Complex.reCLM.differentiableAt.comp 0 h)
      rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hgc,
        Complex.ofReal_zero]
  rw [srDislocationMetric_dalembertian_eq_coord hα Ω δ hφ x₀, kgOperatorE5_apply]
  simp_rw [hcov_eq]
  have hinner : ∀ μ : Fin 4,
      (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
        ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) μ ν : ℂ) *
          coordPartial ν (fun y ↦ (φ y : ℂ)) y) =
      fun y ↦ ((|α| * y 1 * ∑ ν : Fin 4,
        srDislocationContraMatrix α Ω δ (y 1) μ ν * coordPartialReal ν φ y : ℝ) : ℂ) := by
    intro μ
    funext y
    simp only [hpartial_ofReal]
    push_cast
    rfl
  simp_rw [hinner, hpartial_ofReal]
  push_cast
  simp

/-! ### 2. Section 2 Operator Discrepancy Counterexamples (`e6` vs `e8` Literal vs `e8` Repaired) -/

/-- Operator ordering discrepancy counterexample (`GodelPDM1.tex:127-128, 138, 146-148`): using
literal `(e6)+(e7)` with `D̃_r = ∂_r + ℱ_r` on both radial factors differs from the symmetric PDM
ordering `(e8)` for non-constant `g(r) = r²` and `Ψ ≡ 1` (`R(r) = √r`). -/
theorem not_kgOperatorE6_eq_kgOperatorE8Repaired :
    let x : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 1, 0, 0]
    kgOperatorE6 1 0 0 1 0 (fun _ ↦ 0) (fun r ↦ r ^ 2) (fun _ ↦ 0) (fun _ ↦ 1) x ≠
      kgOperatorE8Repaired 1 0 0 1 0 (fun _ ↦ 0) (fun r ↦ r ^ 2) (fun _ ↦ 0) (fun _ ↦ 1) x := by
  intro x
  have hx1 : x 1 = 1 := by simp [x]
  have hderiv_sq (r : ℝ) : deriv (fun s : ℝ ↦ s ^ 2) r = 2 * r := by
    simp
  have hF (r : ℝ) (hr : r ≠ 0) : kgMassShiftDeriv (fun s : ℝ ↦ s ^ 2) r = 1 / (2 * r) := by
    rw [kgMassShiftDeriv_apply, hderiv_sq r]
    field_simp [hr]
    norm_num
  have hr_line (t : ℝ) : (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1 = 1 + t := by
    simp [x, EuclideanSpace.basisFun_apply]
  have hc0 : ∀ μ : Fin 4,
      coordPartial μ (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    intro μ
    funext y
    simp [coordPartial_apply]
  have hcov0 : kgCovDeriv (fun _ ↦ 0) (fun r ↦ r ^ 2) 0 0 (fun _ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    funext y; simp
  have hcov2 : kgCovDeriv (fun _ ↦ 0) (fun r ↦ r ^ 2) 0 2 (fun _ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    funext y; simp
  have hcov3 : kgCovDeriv (fun _ ↦ 0) (fun r ↦ r ^ 2) 0 3 (fun _ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    funext y; simp
  have hev_plus :
      (fun t : ℝ ↦
        (((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1 : ℝ) : ℂ) *
          kgCovDeriv (fun _ ↦ 0) (fun r ↦ r ^ 2) 0 1 (fun _ ↦ (1 : ℂ))
            (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ ((1 / 2 : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have ht0 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have ht0_c : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast ht0
    simp only [kgCovDeriv_one, hc0 1, hr_line t, hF (1 + t) ht0]
    push_cast
    field_simp [ht0_c]
    ring
  have hev_minus :
      (fun t : ℝ ↦
        (((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1 : ℝ) : ℂ) *
          kgRadialAdjointDeriv (fun r ↦ r ^ 2) (fun _ ↦ (1 : ℂ))
            (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (-(1 / 2 : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have ht0 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have ht0_c : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast ht0
    simp only [kgRadialAdjointDeriv_apply, hc0 1, hr_line t, hF (1 + t) ht0]
    push_cast
    field_simp [ht0_c]
    ring
  have hderiv_plus :
      coordPartial 1 (fun y ↦ (y 1 : ℂ) *
        kgCovDeriv (fun _ ↦ 0) (fun r ↦ r ^ 2) 0 1 (fun _ ↦ (1 : ℂ)) y) x = 0 := by
    rw [coordPartial_apply]
    exact ((hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) : ℂ)).congr_of_eventuallyEq hev_plus).deriv
  have hderiv_minus :
      coordPartial 1 (fun y ↦ (y 1 : ℂ) *
        kgRadialAdjointDeriv (fun r ↦ r ^ 2) (fun _ ↦ (1 : ℂ)) y) x = 0 := by
    rw [coordPartial_apply]
    exact ((hasDerivAt_const (0 : ℝ) (-(1 / 2 : ℝ) : ℂ)).congr_of_eventuallyEq hev_minus).deriv
  have hE6 :
      kgOperatorE6 1 0 0 1 0 (fun _ ↦ 0) (fun r ↦ r ^ 2) (fun _ ↦ 0) (fun _ ↦ 1) x =
        (-(3 / 4 : ℝ) : ℂ) := by
    simp only [kgOperatorE6_apply, hx1, hcov0, hcov2, hcov3]
    rw [kgCovDeriv_one, hderiv_plus, hx1, hF 1 one_ne_zero]
    simp only [kgCovDeriv_one, hc0 1, hx1, hF 1 one_ne_zero]
    norm_num
  have hE8 :
      kgOperatorE8Repaired 1 0 0 1 0 (fun _ ↦ 0) (fun r ↦ r ^ 2) (fun _ ↦ 0) (fun _ ↦ 1) x =
        (-(5 / 4 : ℝ) : ℂ) := by
    simp only [kgOperatorE8Repaired_apply, hx1, hcov2, hc0 0, hc0 3]
    rw [kgCovDeriv_one, hderiv_minus, hx1, hF 1 one_ne_zero]
    simp only [kgRadialAdjointDeriv_apply, hc0 1, hx1, hF 1 one_ne_zero]
    norm_num
  rw [hE6, hE8]
  norm_num

/-- Typographical discrepancy counterexample (`GodelPDM1.tex:145`): the literal typeset `(e8)` omits
`∂_t` in its second term `-(2Ω/α)(∂_φ - i e A_φ)`, differing from the repaired operator preserving
`(e6)` and yielding `(e11)`–`(e13)`. -/
theorem not_kgOperatorE8Literal_eq_kgOperatorE8Repaired :
    let x : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 1, 0, 0]
    let Ψ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y ↦ (y 2 : ℂ) * (y 0 : ℂ)
    kgOperatorE8Literal 1 1 0 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) Ψ x ≠
      kgOperatorE8Repaired 1 1 0 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) Ψ x := by
  intro x Ψ
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = 1 := by simp [x]
  have hx2 : x 2 = 0 := by simp [x]
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hc0 : coordPartial 0 Ψ = fun y ↦ (y 2 : ℂ) := by
    funext y
    rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ Ψ (y + t • EuclideanSpace.basisFun (Fin 4) ℝ 0)) =
        fun t : ℝ ↦ (y 2 : ℂ) * ((y 0 : ℂ) + (t : ℂ)) := by
      funext t
      simp [Ψ, EuclideanSpace.basisFun_apply]
    rw [heq]
    have hd := (hofReal.const_add (y 0 : ℂ)).const_mul (y 2 : ℂ)
    simpa only [mul_one] using hd.deriv
  have hc2 : coordPartial 2 Ψ = fun y ↦ (y 0 : ℂ) := by
    funext y
    rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ Ψ (y + t • EuclideanSpace.basisFun (Fin 4) ℝ 2)) =
        fun t : ℝ ↦ ((y 2 : ℂ) + (t : ℂ)) * (y 0 : ℂ) := by
      funext t
      simp [Ψ, EuclideanSpace.basisFun_apply]
    rw [heq]
    have hd := (hofReal.const_add (y 2 : ℂ)).mul_const (y 0 : ℂ)
    simpa only [one_mul] using hd.deriv
  have hc1 : coordPartial 1 Ψ = fun _ ↦ 0 := by
    funext y
    rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ Ψ (y + t • EuclideanSpace.basisFun (Fin 4) ℝ 1)) =
        fun _ ↦ Ψ y := by
      funext t
      simp [Ψ, EuclideanSpace.basisFun_apply]
    rw [heq, deriv_const]
  have hc3 : coordPartial 3 Ψ = fun _ ↦ 0 := by
    funext y
    rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ Ψ (y + t • EuclideanSpace.basisFun (Fin 4) ℝ 3)) =
        fun _ ↦ Ψ y := by
      funext t
      simp [Ψ, EuclideanSpace.basisFun_apply]
    rw [heq, deriv_const]
  have hF1 : kgMassShiftDeriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    funext r
    simp [kgMassShiftDeriv_apply]
  have h00 : coordPartial 0 (coordPartial 0 Ψ) x = 0 := by
    rw [hc0, coordPartial_apply]
    have heq : (fun t : ℝ ↦ ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 0) 2 : ℂ)) =
        fun _ ↦ (x 2 : ℂ) := by
      funext t
      simp [EuclideanSpace.basisFun_apply]
    rw [heq, deriv_const]
  have h02 : coordPartial 0 (coordPartial 2 Ψ) x = 1 := by
    rw [hc2, coordPartial_apply]
    have heq : (fun t : ℝ ↦ ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 0) 0 : ℂ)) =
        fun t : ℝ ↦ (x 0 : ℂ) + (t : ℂ) := by
      funext t
      simp [EuclideanSpace.basisFun_apply]
    rw [heq]
    exact (hofReal.const_add (x 0 : ℂ)).deriv
  have hrad : kgCovDeriv (fun _ ↦ 0) (fun _ ↦ 1) 0 1
      (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv (fun _ ↦ 1) Ψ y) x = 0 := by
    have hinner : (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv (fun _ ↦ 1) Ψ y) = fun _ ↦ 0 := by
      funext y
      rw [kgRadialAdjointDeriv_apply, hc1, hF1]
      simp
    rw [hinner, kgCovDeriv_one, coordPartial_apply, hF1]
    simp
  have hcov2_eq :
      kgCovDeriv (fun _ ↦ 0) (fun _ ↦ 1) 0 2 Ψ = coordPartial 2 Ψ := by
    funext y
    rw [kgCovDeriv_two]
    simp
  have hlit :
      kgOperatorE8Literal 1 1 0 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) Ψ x = 0 := by
    simp only [kgOperatorE8Literal_apply, hcov2_eq, h00, hrad, hc2, hc3, hx0, hx1, hx2, Ψ]
    simp [coordPartial_apply]
  have hrep :
      kgOperatorE8Repaired 1 1 0 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) Ψ x = -2 := by
    simp only [kgOperatorE8Repaired_apply, h00, hrad, hc3, hx1]
    rw [hcov2_eq, h02]
    simp [kgCovDeriv_two, coordPartial_apply, Ψ, hx0, hx2]
  rw [hlit, hrep]
  norm_num

end Papers.arxiv_2211_00932
