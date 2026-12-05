module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Distributions.MultivariateStable
public import Papers.arxiv_2206_08065.Defs
public import Papers.arxiv_2206_08065.Initialization
public import Papers.arxiv_2206_08065.NTKSpectral
import PaperLib.Probability.Distributions.StableDensity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Portmanteau
import Papers.arxiv_2206_08065.GradientFlow
import Papers.arxiv_2206_08065.NTKLimitsOne
import Papers.arxiv_2206_08065.NTKLimitsTwo
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Stable.Support

/-!
# NTK Limiting Spectral Subspaces, Absolute Continuity, and Minimum-Eigenvalue Bounds

This module formalizes Section 3.1 Theorem 3 (`\label{th:grad_asy2}`, lines 370–380) and Appendix
B.3 (`\label{proofTh3}`, lines 963–1113) of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v1`):

* `firstLayerSpectralSubspace`: subspace of real `k × k` symmetric matrices vanishing at entries
  `(j, j')` where `⟪X j, X j'⟫_ℝ = 0`.
* `eig_1`: absolute continuity of the limiting first-layer `(α / 2)`-stable NTK law on
  `firstLayerSpectralSubspace X` whenever `X` is linearly independent.
* `eig_2`: almost sure positivity and high-probability uniform lower bound for the minimum
  eigenvalue of the limiting first-layer `(α / 2)`-stable NTK matrix.
* `eig2`: Erratum #4 repaired subspace absolute continuity of the limiting second-layer
  `(α / 2)`-stable NTK law on `Submodule.span ℝ (ntkSpectralMeasureTwo α X).support`.
* `eig_3`: almost sure positivity and high-probability uniform lower bound for the minimum
  eigenvalue of the limiting second-layer `(α / 2)`-stable NTK matrix.
* `th_grad_asy2`: Theorem 3, uniform high-probability positive lower
  bounds on the minimum eigenvalues of `rescaledNTKOne`, `rescaledNTKTwo`, and `rescaledNTK` for
  sufficiently large width `m` under `LinearIndependent ℝ X` (Erratum #3 repaired hypothesis).

## Main declarations

* `Papers.arxiv_2206_08065.firstLayerSpectralSubspace`
* `Papers.arxiv_2206_08065.mem_firstLayerSpectralSubspace_iff`
* `Papers.arxiv_2206_08065.eig_1`
* `Papers.arxiv_2206_08065.eig_2`
* `Papers.arxiv_2206_08065.eig2`
* `Papers.arxiv_2206_08065.eig_3`
* `Papers.arxiv_2206_08065.th_grad_asy2`

## Source correspondence

* Section 3.1 (`\label{th:grad_asy2}`, lines 370–380) and Appendix B.3 (`\label{proofTh3}`,
  lines 963–1113): `firstLayerSpectralSubspace`, `eig_1`, `eig_2`, `eig2`, `eig_3`, `th_grad_asy2`.

## Formalization Notes

* **Erratum #3**: the paper states "Under the assumptions of Theorem
  `\ref{grad_asy}`" instead of "Under the assumptions of Theorem `\ref{teo_ntk}`"; linear
  independence `LinearIndependent ℝ X` is necessary (verified by
  `erratum3_th_grad_asy2_counterexample` in `ErrataCounterexamples.lean`) and is included in
  `th_grad_asy2`.
* **Erratum #4**: `ntkSpectralMeasureTwo α X` is supported on at most `2d` rank-one
  atoms and can concentrate on a proper subspace of symmetric matrices (verified by
  `erratum4_eig2_not_absolutelyContinuous`), so `eig2` establishes absolute continuity on the
  support span `Submodule.span ℝ (ntkSpectralMeasureTwo α X).support`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology Papers.arxiv_2206_08065

/-! ### First-Layer Spectral Subspace and Lemma `eig_1` -/

/-- Subspace of real `k × k` symmetric matrices vanishing at `(j, j')` whenever `⟪X j, X j'⟫_ℝ = 0`,
equipped with the module structure compatible with `Matrix.frobeniusInnerProductSpace`. -/
def firstLayerSpectralSubspace {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    @Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) Real.semiring
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
        ).toNormedSpace.toModule :=
  let _ : AddCommGroup (Matrix (Fin k) (Fin k) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
  let _ : Module ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule
  { carrier := {S : Matrix (Fin k) (Fin k) ℝ |
      Sᵀ = S ∧ ∀ j j', ⟪X j, X j'⟫_ℝ = 0 → S j j' = 0}
    zero_mem' := ⟨Matrix.transpose_zero, fun _ _ _ ↦ rfl⟩
    add_mem' := fun {A B} hA hB ↦
      ⟨by rw [Matrix.transpose_add, hA.1, hB.1],
       fun j j' h0 ↦ by simp [hA.2 j j' h0, hB.2 j j' h0]⟩
    smul_mem' := fun c {A} hA ↦ by
      rw [Set.mem_ofPred_eq, frobeniusInnerProductSpace_smul_eq]
      exact ⟨by rw [Matrix.transpose_smul, hA.1],
        fun j j' h0 ↦ by simp [hA.2 j j' h0]⟩ }

/-- Unapplied carrier definition for `firstLayerSpectralSubspace`. -/
theorem firstLayerSpectralSubspace_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    (firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ)) =
      {S : Matrix (Fin k) (Fin k) ℝ | Sᵀ = S ∧ ∀ j j', ⟪X j, X j'⟫_ℝ = 0 → S j j' = 0} := by
  rw [firstLayerSpectralSubspace]
  rfl

/-- Membership characterization for `firstLayerSpectralSubspace`. -/
@[simp]
theorem mem_firstLayerSpectralSubspace_iff {d k : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin k) (Fin k) ℝ) :
    S ∈ firstLayerSpectralSubspace X ↔
      Sᵀ = S ∧ ∀ j j', ⟪X j, X j'⟫_ℝ = 0 → S j j' = 0 := by
  rw [← SetLike.mem_coe, firstLayerSpectralSubspace_def, Set.mem_ofPred_eq]

private lemma ntkPatternOne_mem_firstLayerSpectralSubspace {d k : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (u : Fin k → Bool) :
    ntkPatternOne X u ∈ firstLayerSpectralSubspace X := by
  rw [mem_firstLayerSpectralSubspace_iff]
  refine ⟨?_, fun j j' h0 ↦ ?_⟩
  · ext j j'
    simp only [Matrix.transpose_apply, ntkPatternOne_apply, Bool.and_comm, real_inner_comm]
  · simp [ntkPatternOne_apply, h0]

private lemma isClosed_frobeniusSubmodule {k : ℕ}
    (V : @Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule) :
    IsClosed (V : Set (Matrix (Fin k) (Fin k) ℝ)) := by
  let V' : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    { carrier := (V : Set (Matrix (Fin k) (Fin k) ℝ))
      zero_mem' := V.zero_mem
      add_mem' := fun hA hB ↦ V.add_mem hA hB
      smul_mem' := fun c _ hA ↦ by
        rw [SetLike.mem_coe, ← frobeniusInnerProductSpace_smul_eq]
        exact V.smul_mem c hA }
  exact Submodule.isClosed_of_finiteDimensional V'

private lemma isClosed_firstLayerSpectralSubspace {d k : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsClosed (firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ)) :=
  isClosed_frobeniusSubmodule (firstLayerSpectralSubspace X)

private lemma ntkSpectralMeasureOne_compl_firstLayerSpectralSubspace_eq_zero {d k : ℕ}
    (α : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ntkSpectralMeasureOne α X
        ((firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ) = 0 := by
  classical
  have hmeas : MeasurableSet
      ((firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ) :=
    (isClosed_firstLayerSpectralSubspace X).measurableSet.compl
  have hunit : ∀ u : Fin k → Bool,
      unitDiracMat (ntkPatternOne X u)
        ((firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ) = 0 := by
    intro u
    by_cases hM : ntkPatternOne X u = 0
    · simp [hM]
    · rw [unitDiracMat_of_ne_zero hM, Measure.dirac_apply' _ hmeas]
      have hmem : ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u ∈ firstLayerSpectralSubspace X := by
        rw [← frobeniusInnerProductSpace_smul_eq]
        exact (firstLayerSpectralSubspace X).smul_mem _
          (ntkPatternOne_mem_firstLayerSpectralSubspace X u)
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
  have hsum_apply : ∀ (s : Finset (Fin k → Bool))
      (μ : (Fin k → Bool) → Measure (Matrix (Fin k) (Fin k) ℝ)),
      (∑ u ∈ s, μ u) ((firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ) =
        ∑ u ∈ s, μ u ((firstLayerSpectralSubspace X : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ) := by
    intro s μ
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [ntkSpectralMeasureOne_def, smul_apply, smul_eq_mul, hsum_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦ ?_)
  rw [smul_apply, smul_eq_mul, hunit u, mul_zero]

private lemma canonicalFirstLayerLaw_activationRegion_pos {d k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {X : Fin k → EuclideanSpace ℝ (Fin d)}
    (hX : LinearIndependent ℝ X) (u : Fin k → Bool) :
    0 < (canonicalFirstLayerLaw α d).real (activationRegion X u) := by
  let _ : IsProbabilityMeasure (canonicalFirstLayerLaw α d) :=
    isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ ⟪v, X j⟫_ℝ)
      map_add' := fun v w ↦ by ext j; simp [inner_add_left]
      map_smul' := fun c v ↦ by ext j; simp [real_inner_smul_left] }
  have hT_orth : (LinearMap.range T)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Submodule.mem_bot]
    have hinner : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, ∑ j : Fin k, c j • X j⟫_ℝ = 0 := by
      intro v
      have h0 : ⟪T v, c⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ c).mp hc (T v) ⟨v, rfl⟩
      rw [PiLp.inner_apply] at h0
      rw [inner_sum]
      calc ∑ j : Fin k, ⟪v, c j • X j⟫_ℝ
          = ∑ j : Fin k, c j * ⟪v, X j⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right v (X j) (c j)
        _ = ∑ j : Fin k, ⟪T v j, c j⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [T, RCLike.inner_apply]
        _ = 0 := h0
    have hsum0 : ∑ j : Fin k, c j • X j = 0 :=
      inner_self_eq_zero.mp (hinner (∑ j : Fin k, c j • X j))
    ext j
    exact Fintype.linearIndependent_iff.mp hX c hsum0 j
  have hT_range : LinearMap.range T = ⊤ := by
    have := congrArg Submodule.orthogonal hT_orth
    simpa [Submodule.orthogonal_orthogonal] using this
  have hT_surj : Function.Surjective T := LinearMap.range_eq_top.mp hT_range
  obtain ⟨v₀, hv₀⟩ := hT_surj (WithLp.toLp 2 (fun j : Fin k ↦ if u j then (1 : ℝ) else -1))
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∀ j : Fin k, if u j then 0 < ⟪v, X j⟫_ℝ else ⟪v, X j⟫_ℝ < 0}
  have hv₀_U : v₀ ∈ U := by
    intro j
    have hj := congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z j) hv₀
    change ⟪v₀, X j⟫_ℝ = (if u j then (1 : ℝ) else -1) at hj
    cases hu : u j
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      linarith
    · simp only [hu, ↓reduceIte] at hj ⊢
      linarith
  have hU_sub : U ⊆ activationRegion X u := by
    intro v hv
    rw [mem_activationRegion_iff]
    intro j
    have hj := hv j
    cases hu : u j
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      exact hj.le
    · simp only [hu, ↓reduceIte] at hj ⊢
      exact hj
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j : Fin k, {v : EuclideanSpace ℝ (Fin d) |
        if u j then 0 < ⟪v, X j⟫_ℝ else ⟪v, X j⟫_ℝ < 0} := by
      ext v; simp [U]
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, X j⟫_ℝ) :=
      continuous_id.inner continuous_const
    cases u j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isOpen_lt hc continuous_const
    · simp only [↓reduceIte]
      exact isOpen_lt continuous_const hc
  let U₀ : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' U
  have hU₀_open : IsOpen U₀ := hU_open.preimage (PiLp.continuous_toLp 2 _)
  have hv₀_U₀ : v₀.ofLp ∈ U₀ := by simpa [U₀] using hv₀_U
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU₀_open v₀.ofLp hv₀_U₀
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ (by norm_num) 1 0
  have hσ_supp : σS.support = Set.univ :=
    TauCeti.Probability.support_stableMeasure_of_abs_lt_one ⟨hα.1, hα.2.le⟩
      (by norm_num) one_pos 0
  have hball_sub : Set.pi Set.univ (fun i : Fin d ↦ Metric.ball (v₀.ofLp i) r) ⊆ U₀ := by
    intro y hy
    apply hr_ball
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro i
    simpa [Metric.mem_ball] using hy i (Set.mem_univ i)
  have hpi_pos :
      0 < Measure.pi (fun _ : Fin d ↦ σS)
        (Set.pi Set.univ (fun i : Fin d ↦ Metric.ball (v₀.ofLp i) r)) := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hmem : v₀.ofLp i ∈ σS.support := by rw [hσ_supp]; exact Set.mem_univ _
    exact ((Measure.mem_support_iff_forall _).mp hmem _
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).ne'
  have hsub_meas :
      Measure.pi (fun _ : Fin d ↦ σS)
          (Set.pi Set.univ (fun i : Fin d ↦ Metric.ball (v₀.ofLp i) r)) ≤
        canonicalFirstLayerLaw α d (activationRegion X u) := by
    rw [canonicalFirstLayerLaw_def,
      Measure.map_apply (WithLp.measurable_toLp 2 _) (measurableSet_activationRegion X u)]
    exact measure_mono (hball_sub.trans (Set.preimage_mono hU_sub))
  exact (lt_of_lt_of_le hpi_pos hsub_meas).ne'

private lemma integral_smul_unitDiracMat_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (w : ℝ) (hw : 0 ≤ w) (f : Matrix (Fin k) (Fin k) ℝ → ℝ) :
    ∫ U, f U ∂(ENNReal.ofReal w • unitDiracMat M) =
      if M = 0 then 0 else w * f (‖M‖⁻¹ • M) := by
  by_cases hM : M = 0
  · simp [hM]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hM), unitDiracMat_of_ne_zero hM,
      integral_smul_measure, ENNReal.toReal_ofReal hw, integral_dirac, smul_eq_mul]

private lemma integrable_abs_inner_rpow_unitDiracMat {k : ℕ} (S M : Matrix (Fin k) (Fin k) ℝ)
    (α : ℝ) (w : ℝ) :
    Integrable (fun U : Matrix (Fin k) (Fin k) ℝ ↦ |⟪S, U⟫_ℝ| ^ (α / 2))
      (ENNReal.ofReal w • unitDiracMat M) := by
  by_cases hM : M = 0
  · simp [hM]
  · rw [unitDiracMat_of_ne_zero hM]
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma integral_abs_inner_ntkSpectralMeasureOne_pos {d k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) {X : Fin k → EuclideanSpace ℝ (Fin d)}
    (hX : LinearIndependent ℝ X) :
    ∀ S ∈ firstLayerSpectralSubspace X, S ≠ 0 →
      0 < ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(ntkSpectralMeasureOne α X) := by
  intro S hS hS0
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hnn : 0 ≤ ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(ntkSpectralMeasureOne α X) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine lt_of_le_of_ne hnn fun heq ↦ hS0 ?_
  let c₀ : ℝ := twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)
  have hc₀_pos : 0 < c₀ :=
    div_pos (twoSidedStableTailConst_pos hα) (twoSidedStableTailConst_pos hα2)
  let wfn : (Fin k → Bool) → ℝ := fun u ↦
    (canonicalFirstLayerLaw α d).real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2)
  have hwfn_nn : ∀ u, 0 ≤ wfn u := fun u ↦
    mul_nonneg measureReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  let μfn : (Fin k → Bool) → Measure (Matrix (Fin k) (Fin k) ℝ) := fun u ↦
    ENNReal.ofReal (wfn u) • unitDiracMat (ntkPatternOne X u)
  have hint_sum : ∀ s : Finset (Fin k → Bool),
      Integrable (fun U ↦ |⟪S, U⟫_ℝ| ^ (α / 2)) (∑ u ∈ s, μfn u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_abs_inner_rpow_unitDiracMat S (ntkPatternOne X a) α (wfn a)).add_measure ih
  have heval_sum : ∀ s : Finset (Fin k → Bool),
      ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(∑ u ∈ s, μfn u) =
        ∑ u ∈ s, ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(μfn u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure
          (integrable_abs_inner_rpow_unitDiracMat S (ntkPatternOne X a) α (wfn a)) (hint_sum s),
        ih]
  have hsum0 : ∑ u : Fin k → Bool, ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(μfn u) = 0 := by
    have h1 := heq.symm
    rw [ntkSpectralMeasureOne_def] at h1
    change ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(ENNReal.ofReal c₀ • ∑ u : Fin k → Bool, μfn u) = 0 at h1
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc₀_pos.le, smul_eq_mul,
      mul_eq_zero, heval_sum Finset.univ] at h1
    exact h1.resolve_left hc₀_pos.ne'
  have hterm_nn : ∀ u : Fin k → Bool, 0 ≤ ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(μfn u) := fun u ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hterm0 : ∀ u : Fin k → Bool, ∫ U, |⟪S, U⟫_ℝ| ^ (α / 2) ∂(μfn u) = 0 :=
    fun u ↦ (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hterm_nn v).mp hsum0 u (Finset.mem_univ u)
  have hpattern_inner : ∀ u : Fin k → Bool, ⟪S, ntkPatternOne X u⟫_ℝ = 0 := by
    intro u
    by_cases hM : ntkPatternOne X u = 0
    · simp [hM]
    · have hu := hterm0 u
      dsimp only [μfn] at hu
      rw [integral_smul_unitDiracMat_nonneg _ _ (hwfn_nn u),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hM), mul_eq_zero] at hu
      have hw_pos : 0 < wfn u := mul_pos (canonicalFirstLayerLaw_activationRegion_pos hα hX u)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hM) _)
      have hrpow0 : |⟪S, ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u⟫_ℝ| ^ (α / 2) = 0 :=
        hu.resolve_left hw_pos.ne'
      have hinner0 : ⟪S, ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u⟫_ℝ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) (α / 2)).ne' hrpow0
      have hsmul : ⟪S, ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u⟫_ℝ =
          ‖ntkPatternOne X u‖⁻¹ * ⟪S, ntkPatternOne X u⟫_ℝ := by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
      rw [hsmul, mul_eq_zero] at hinner0
      exact hinner0.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hM))
  have hdiag : ∀ j₀ : Fin k, S j₀ j₀ = 0 := by
    intro j₀
    let u₀ : Fin k → Bool := fun j ↦ decide (j = j₀)
    have h0 := hpattern_inner u₀
    rw [Matrix.frobenius_real_inner_eq_sum_mul] at h0
    have hsum_eq : (∑ j : Fin k, ∑ j' : Fin k, S j j' * ntkPatternOne X u₀ j j') =
        S j₀ j₀ * ⟪X j₀, X j₀⟫_ℝ := by
      have houter : ∀ j : Fin k,
          (∑ j' : Fin k, S j j' * ntkPatternOne X u₀ j j') =
            if j = j₀ then S j₀ j₀ * ⟪X j₀, X j₀⟫_ℝ else 0 := by
        intro j
        by_cases hj : j = j₀
        · simp only [hj, ↓reduceIte]
          have hdiag_term : S j₀ j₀ * ntkPatternOne X u₀ j₀ j₀ = S j₀ j₀ * ⟪X j₀, X j₀⟫_ℝ := by
            simp [ntkPatternOne_apply, u₀]
          rw [← hdiag_term]
          exact Finset.sum_eq_single j₀ (fun j' _ hne ↦ by simp [ntkPatternOne_apply, u₀, hne])
            (fun h ↦ (h (Finset.mem_univ _)).elim)
        · simp only [hj, ↓reduceIte]
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          simp [ntkPatternOne_apply, u₀, hj]
      simp_rw [houter, Finset.sum_ite_eq']
      simp
    rw [hsum_eq, mul_eq_zero] at h0
    have hXne : ⟪X j₀, X j₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (hX.ne_zero j₀)
    exact h0.resolve_right hXne
  have hoff : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → S j₁ j₂ = 0 := by
    intro j₁ j₂ hne
    by_cases h0_in : ⟪X j₁, X j₂⟫_ℝ = 0
    · exact ((mem_firstLayerSpectralSubspace_iff X S).mp hS).2 j₁ j₂ h0_in
    · let u₁₂ : Fin k → Bool := fun j ↦ decide (j = j₁ ∨ j = j₂)
      have h0 := hpattern_inner u₁₂
      rw [Matrix.frobenius_real_inner_eq_sum_mul] at h0
      have hinner_sum : ∀ j : Fin k,
          (∑ j' : Fin k, S j j' * ntkPatternOne X u₁₂ j j') =
            if j = j₁ ∨ j = j₂ then
              S j j₁ * ⟪X j, X j₁⟫_ℝ + S j j₂ * ⟪X j, X j₂⟫_ℝ else 0 := by
        intro j
        by_cases hj : j = j₁ ∨ j = j₂
        · simp only [hj, ↓reduceIte]
          have hpair : ∑ j' ∈ ({j₁, j₂} : Finset (Fin k)), S j j' * ntkPatternOne X u₁₂ j j' =
              S j j₁ * ⟪X j, X j₁⟫_ℝ + S j j₂ * ⟪X j, X j₂⟫_ℝ := by
            rw [Finset.sum_pair hne]
            simp [ntkPatternOne_apply, u₁₂, hj]
          rw [← hpair]
          refine (Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ ?_).symm
          have hnot : ¬ (j' = j₁ ∨ j' = j₂) := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hj'
          simp [ntkPatternOne_apply, u₁₂, hnot]
        · simp only [hj, ↓reduceIte]
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          simp [ntkPatternOne_apply, u₁₂, hj]
      have hfull : (∑ j : Fin k, ∑ j' : Fin k, S j j' * ntkPatternOne X u₁₂ j j') =
          (S j₁ j₁ * ⟪X j₁, X j₁⟫_ℝ + S j₁ j₂ * ⟪X j₁, X j₂⟫_ℝ) +
            (S j₂ j₁ * ⟪X j₂, X j₁⟫_ℝ + S j₂ j₂ * ⟪X j₂, X j₂⟫_ℝ) := by
        simp_rw [hinner_sum]
        have hpair : ∑ j ∈ ({j₁, j₂} : Finset (Fin k)),
            (if j = j₁ ∨ j = j₂ then
              S j j₁ * ⟪X j, X j₁⟫_ℝ + S j j₂ * ⟪X j, X j₂⟫_ℝ else 0) =
            (S j₁ j₁ * ⟪X j₁, X j₁⟫_ℝ + S j₁ j₂ * ⟪X j₁, X j₂⟫_ℝ) +
              (S j₂ j₁ * ⟪X j₂, X j₁⟫_ℝ + S j₂ j₂ * ⟪X j₂, X j₂⟫_ℝ) := by
          rw [Finset.sum_pair hne]
          simp
        rw [← hpair]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        have hnot : ¬ (j = j₁ ∨ j = j₂) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hj
        simp [hnot]
      have hsymm : S j₂ j₁ = S j₁ j₂ := by
        have := congrFun (congrFun ((mem_firstLayerSpectralSubspace_iff X S).mp hS).1 j₁) j₂
        simpa [Matrix.transpose_apply] using this
      have hcomm : ⟪X j₂, X j₁⟫_ℝ = ⟪X j₁, X j₂⟫_ℝ := real_inner_comm _ _
      rw [hfull, hdiag j₁, hdiag j₂, hsymm, hcomm] at h0
      have hmul : 2 * (S j₁ j₂ * ⟪X j₁, X j₂⟫_ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h2 | hprod
      · norm_num at h2
      · exact (mul_eq_zero.mp hprod).resolve_right h0_in
  ext j₁ j₂
  by_cases h12 : j₁ = j₂
  · subst h12; exact hdiag j₁
  · exact hoff j₁ j₂ h12

/-- **Lemma `eig_1`** (`FFP_ntk.tex`, lines 973–1019): when `X : Fin k → EuclideanSpace ℝ (Fin d)`
is linearly independent, the limiting first-layer `(α / 2)`-stable NTK distribution restricted to
`firstLayerSpectralSubspace X` is absolutely continuous with respect to every additive Haar measure
`μV` on `firstLayerSpectralSubspace X`. -/
theorem eig_1 {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    (μV : Measure ↥(firstLayerSpectralSubspace X)) [μV.IsAddHaarMeasure] :
    (multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)).comap
        (Subtype.val : ↥(firstLayerSpectralSubspace X) → Matrix (Fin k) (Fin k) ℝ) ≪ μV := by
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  exact @ProbabilityTheory.comap_subtype_multivariateStableMeasure_absolutelyContinuous
    (Matrix (Fin k) (Fin k) ℝ) Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace instFiniteMatrixFrobenius inferInstance
    instBorelSpaceMatrixFrobenius (α / 2) hα2 (ntkSpectralMeasureOne α X)
    (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X) (firstLayerSpectralSubspace X)
    (ntkSpectralMeasureOne_compl_firstLayerSpectralSubspace_eq_zero α X)
    (integral_abs_inner_ntkSpectralMeasureOne_pos hα hX) μV ‹_›

/-! ### Symmetrized Minimum Eigenvalue, Determinant Zero-Locus, `eig_2`, `eig2`, and `eig_3` -/

private def symPart {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma isHermitian_symPart {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (symPart M).IsHermitian := by
  ext i j
  simp only [symPart, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.transpose_apply]
  ring

private lemma symPart_eq_self_of_isHermitian {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) : symPart M = M := by
  ext i j
  have hij : M j i = M i j := by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  simp only [symPart, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply, hij]
  ring

private lemma frobeniusNorm_symPart_sub_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusNorm (symPart A - symPart B) ≤ frobeniusNorm (A - B) := by
  have hhalf : symPart A - symPart B = (1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ) := by
    ext i j
    simp [symPart]
    ring
  rw [hhalf]
  have hsq : frobeniusNorm ((1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ)) ^ 2 ≤
      frobeniusNorm (A - B) ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq]
    have hsum_t : ∑ i : Fin k, ∑ j : Fin k, ((A - B) j i) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, ((A - B) i j) ^ 2 := Finset.sum_comm
    have hpt : ∀ i j : Fin k,
        (((1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ)) i j) ^ 2 ≤
          ((A - B) i j ^ 2 + (A - B) j i ^ 2) / 2 := by
      intro i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply]
      nlinarith [sq_nonneg ((A - B) i j - (A - B) j i)]
    calc ∑ i : Fin k, ∑ j : Fin k, (((1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ)) i j) ^ 2
        ≤ ∑ i : Fin k, ∑ j : Fin k, (((A - B) i j) ^ 2 + ((A - B) j i) ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : Fin k, ∑ j : Fin k, ((A - B) i j) ^ 2 +
            ∑ i : Fin k, ∑ j : Fin k, ((A - B) j i) ^ 2) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i : Fin k, ∑ j : Fin k, ((A - B) i j) ^ 2 := by
          rw [hsum_t]; ring
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp hsq

private lemma continuous_minEigenvalue_symPart {k : ℕ} [NeZero k] :
    Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ (isHermitian_symPart M).minEigenvalue) := by
  refine continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {N} hNM ↦ ?_⟩
  have hweyl := abs_minEigenvalue_sub_le_frobeniusNorm
    (isHermitian_symPart N) (isHermitian_symPart M)
  have hsym := frobeniusNorm_symPart_sub_le N M
  have hdist : frobeniusNorm (N - M) = dist N M := by
    rw [frobeniusNorm_eq_sqrt, dist_eq_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [Real.norm_eq_abs]
  rw [Real.dist_eq]
  exact (hweyl.trans hsym).trans_lt (by rwa [hdist])

private lemma setOf_exists_isHermitian_minEigenvalue_eq {k : ℕ} [NeZero k] (lam : ℝ) :
    {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue} =
      {M : Matrix (Fin k) (Fin k) ℝ | M.IsHermitian} ∩
        {M : Matrix (Fin k) (Fin k) ℝ | lam < (isHermitian_symPart M).minEigenvalue} := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hM, hlt⟩
    refine ⟨hM, ?_⟩
    rwa [Matrix.IsHermitian.minEigenvalue_congr (symPart_eq_self_of_isHermitian hM)
      (isHermitian_symPart M) hM]
  · rintro ⟨hM, hlt⟩
    refine ⟨hM, ?_⟩
    rwa [← Matrix.IsHermitian.minEigenvalue_congr (symPart_eq_self_of_isHermitian hM)
      (isHermitian_symPart M) hM]

private lemma measurableSet_exists_isHermitian_minEigenvalue {k : ℕ} [NeZero k] (lam : ℝ) :
    MeasurableSet
      {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue} := by
  rw [setOf_exists_isHermitian_minEigenvalue_eq]
  have hclosed : IsClosed {M : Matrix (Fin k) (Fin k) ℝ | M.IsHermitian} := by
    have hct : Continuous
        (Matrix.transpose : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp (continuous_apply j)
    have heq : {M : Matrix (Fin k) (Fin k) ℝ | M.IsHermitian} =
        {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} := by
      ext M
      simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]
    exact isClosed_eq hct continuous_id
  have hopen : IsOpen
      {M : Matrix (Fin k) (Fin k) ℝ | lam < (isHermitian_symPart M).minEigenvalue} :=
    isOpen_lt continuous_const continuous_minEigenvalue_symPart
  exact hclosed.measurableSet.inter hopen.measurableSet

private lemma isAddHaarMeasure_map_continuousAddEquiv {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    [BorelSpace G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [MeasurableSpace H]
    [BorelSpace H] [T2Space H]
    (μ : Measure G) [μ.IsAddHaarMeasure] (e : G ≃ₜ+ H) :
    (μ.map e).IsAddHaarMeasure := by
  have he_meas : Measurable e := e.continuous.measurable
  have : IsFiniteMeasureOnCompacts (μ.map e) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply he_meas hK.measurableSet]
    have hpre_eq : e ⁻¹' K = e.symm '' K := by
      ext x
      constructor
      · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [hpre_eq]
    exact (hK.image e.continuous_symm).measure_lt_top
  have : Measure.IsAddLeftInvariant (μ.map e) := by
    refine ⟨fun g ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_const_add g).measurable hs,
      Measure.map_apply he_meas (hs.preimage (continuous_const_add g).measurable),
      Measure.map_apply he_meas hs]
    have hpre_eq : e ⁻¹' ((g + ·) ⁻¹' s) = (e.symm g + ·) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp [map_add]
    rw [hpre_eq, measure_preimage_add]
  have : Measure.IsOpenPosMeasure (μ.map e) := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [Measure.map_apply he_meas hU.measurableSet]
    rcases hUne with ⟨y, hy⟩
    exact ((hU.preimage e.continuous).measure_pos μ
      ⟨e.symm y, show (e (e.symm y)) ∈ U by rw [e.apply_symm_apply]; exact hy⟩).ne'
  exact ⟨⟩

private def basisCoordEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    (Fin (Module.finrank ℝ ↥V) → ℝ) ≃ₜ+ ↥V :=
  let b := Module.finBasis ℝ ↥V
  { toFun := fun c ↦ b.equivFunL.symm c
    invFun := fun v ↦ b.equivFunL v
    left_inv := fun c ↦ b.equivFunL.apply_symm_apply c
    right_inv := fun v ↦ b.equivFunL.symm_apply_apply v
    map_add' := fun c₁ c₂ ↦ map_add b.equivFunL.symm c₁ c₂
    continuous_toFun := b.equivFunL.symm.continuous
    continuous_invFun := b.equivFunL.continuous }

private lemma continuous_inner_matrix_det {k : ℕ}
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : Fin k → Fin k → E) {f : X → E} (hf : Continuous f) :
    Continuous (fun x ↦ (Matrix.of fun i j ↦ ⟪e i j, f x⟫_ℝ).det) := by
  simp_rw [Matrix.det_apply, Matrix.of_apply]
  classical
  have hsum : ∀ s : Finset (Equiv.Perm (Fin k)),
      Continuous (fun x ↦ ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin k, ⟪e (σ i) i, f x⟫_ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert σ s hσ ih =>
      simp_rw [Finset.sum_insert hσ]
      have hp : ∀ t : Finset (Fin k),
          Continuous (fun x ↦ ∏ i ∈ t, ⟪e (σ i) i, f x⟫_ℝ) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert i t hi iht =>
          simp_rw [Finset.prod_insert hi]
          exact (continuous_const.inner hf).mul iht
      exact ((hp Finset.univ).const_smul (Equiv.Perm.sign σ)).add ih
  exact hsum Finset.univ

private lemma map_basisCoordEquiv_det_eq_zero {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : Fin k → Fin k → E) (V : Submodule ℝ E)
    (x₀ : E) (hx₀_mem : x₀ ∈ V)
    (hx₀_det : (Matrix.of fun i j ↦ ⟪e i j, x₀⟫_ℝ).det ≠ 0) :
    ((volume : Measure (Fin (Module.finrank ℝ ↥V) → ℝ)).map (basisCoordEquiv V))
      {v : ↥V | (Matrix.of fun i j ↦ ⟪e i j, (v : E)⟫_ℝ).det = 0} = 0 := by
  have _ : BorelSpace ↥V := Subtype.borelSpace (p := (· ∈ V))
  let b := Module.finBasis ℝ ↥V
  let r := Module.finrank ℝ ↥V
  let φ := basisCoordEquiv V
  have hdet_cont : Continuous (fun v : ↥V ↦ (Matrix.of fun i j ↦ ⟪e i j, (v : E)⟫_ℝ).det) :=
    continuous_inner_matrix_det e continuous_subtype_val
  have hz_meas : MeasurableSet {v : ↥V | (Matrix.of fun i j ↦ ⟪e i j, (v : E)⟫_ℝ).det = 0} :=
    (isClosed_eq hdet_cont continuous_const).measurableSet
  have hφ_meas : Measurable (basisCoordEquiv V) := (basisCoordEquiv V).continuous.measurable
  rw [Measure.map_apply hφ_meas hz_meas]
  let P : MvPolynomial (Fin r) ℝ :=
    (Matrix.of fun i j : Fin k ↦
      ∑ s : Fin r, MvPolynomial.X s * MvPolynomial.C ⟪e i j, (b s : E)⟫_ℝ).det
  have heval_P : ∀ c : Fin r → ℝ,
      MvPolynomial.eval c P = (Matrix.of fun i j ↦ ⟪e i j, (φ c : E)⟫_ℝ).det := by
    intro c
    dsimp only [P, φ, basisCoordEquiv]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    have h1 : b.equivFunL.symm c = ∑ s : Fin r, c s • b s := b.equivFun_symm_apply c
    change _ = ⟪e i j, (b.equivFunL.symm c : E)⟫_ℝ
    rw [h1, Submodule.coe_sum, inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, real_inner_smul_right]
  have hP_ne : P ≠ 0 := by
    intro hP0
    let c₀ : Fin r → ℝ := φ.symm ⟨x₀, hx₀_mem⟩
    have hc₀ : φ c₀ = ⟨x₀, hx₀_mem⟩ := φ.apply_symm_apply ⟨x₀, hx₀_mem⟩
    have h0 := heval_P c₀
    rw [hP0, map_zero, hc₀] at h0
    exact hx₀_det h0.symm
  have hpre : (basisCoordEquiv V) ⁻¹'
      {v : ↥V | (Matrix.of fun i j ↦ ⟪e i j, (v : E)⟫_ℝ).det = 0} =
      {c : Fin r → ℝ | MvPolynomial.eval c P = 0} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change (Matrix.of fun i j ↦ ⟪e i j, (φ c : E)⟫_ℝ).det = 0 ↔ MvPolynomial.eval c P = 0
    rw [heval_P c]
  rw [hpre]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP_ne

private lemma ae_minEigenvalue_pos_of_posDef_mem_submodule {k : ℕ} [NeZero k]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : Fin k → Fin k → E)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (V : Submodule ℝ E)
    (h_ac : ∀ (μV : Measure ↥V) [μV.IsAddHaarMeasure],
      (multivariateStableMeasure (α / 2) Γ).comap (Subtype.val : ↥V → E) ≪ μV)
    (h_compl : Γ ((V : Set E)ᶜ) = 0)
    (hae_psd : ∀ᵐ x ∂multivariateStableMeasure (α / 2) Γ,
      (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).PosSemidef)
    (x₀ : E) (hx₀_mem : x₀ ∈ V)
    (hx₀_det : (Matrix.of fun i j ↦ ⟪e i j, x₀⟫_ℝ).det ≠ 0) :
    ∀ᵐ x ∂multivariateStableMeasure (α / 2) Γ,
      ∃ hx : (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).IsHermitian, 0 < hx.minEigenvalue := by
  have _ : BorelSpace ↥V := Subtype.borelSpace (p := (· ∈ V))
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let ν := multivariateStableMeasure (α / 2) Γ
  let μV : Measure ↥V := (volume : Measure (Fin (Module.finrank ℝ ↥V) → ℝ)).map (basisCoordEquiv V)
  have _ : μV.IsAddHaarMeasure := isAddHaarMeasure_map_continuousAddEquiv volume (basisCoordEquiv V)
  have hac_μ : ν.comap (Subtype.val : ↥V → E) ≪ μV := h_ac μV
  have hcomap_det0 : ν.comap (Subtype.val : ↥V → E)
      {v : ↥V | (Matrix.of fun i j ↦ ⟪e i j, (v : E)⟫_ℝ).det = 0} = 0 :=
    hac_μ (map_basisCoordEquiv_det_eq_zero e V x₀ hx₀_mem hx₀_det)
  have hV_closed : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
  have hemb : MeasurableEmbedding (Subtype.val : ↥V → E) :=
    MeasurableEmbedding.subtype_coe hV_closed.measurableSet
  have hae_V : ∀ᵐ x ∂ν, x ∈ V :=
    ProbabilityTheory.ae_mem_submodule_multivariateStableMeasure hα2 hΓ V h_compl
  have hmap_comap : (ν.comap (Subtype.val : ↥V → E)).map Subtype.val = ν := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem hae_V
  have hdet_cont : Continuous (fun x : E ↦ (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).det) :=
    continuous_inner_matrix_det e continuous_id
  have hz_meas : MeasurableSet {x : E | (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).det = 0} :=
    (isClosed_eq hdet_cont continuous_const).measurableSet
  have hν_det0 : ν {x : E | (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).det = 0} = 0 := by
    rw [← hmap_comap, Measure.map_apply hemb.measurable hz_meas]
    exact hcomap_det0
  have hae_det_ne : ∀ᵐ x ∂ν, (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).det ≠ 0 := by
    rwa [ae_iff, show {x : E | ¬ (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).det ≠ 0} =
      {x : E | (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).det = 0} by ext x; simp]
  filter_upwards [hae_psd, hae_det_ne] with x hx_psd hx_det
  have hx_pd : (Matrix.of fun i j ↦ ⟪e i j, x⟫_ℝ).PosDef :=
    hx_psd.posDef_iff_det_ne_zero.mpr hx_det
  exact ⟨hx_pd.isHermitian, hx_pd.minEigenvalue_pos⟩

private lemma frobenius_of_inner_single {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.of fun i j : Fin k ↦
      @inner ℝ (Matrix (Fin k) (Fin k) ℝ) Matrix.frobeniusInnerProductSpace.toInner
        (Matrix.single i j (1 : ℝ)) M) = M := by
  ext i j
  rw [Matrix.of_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  have hrow : ∀ a : Fin k, (∑ b : Fin k, Matrix.single i j (1 : ℝ) a b * M a b) =
      if a = i then M i j else 0 := by
    intro a
    by_cases ha : a = i
    · subst ha
      simp only [↓reduceIte]
      have hdiag : Matrix.single a j (1 : ℝ) a j * M a j = M a j := by simp
      rw [← hdiag]
      exact Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
  simp [hrow]

private lemma exists_pos_lt_minEigenvalue_of_ae {k : ℕ} [NeZero k]
    {ν : Measure (Matrix (Fin k) (Fin k) ℝ)} [IsProbabilityMeasure ν]
    (hae : ∀ᵐ M ∂ν, ∃ hM : M.IsHermitian, 0 < hM.minEigenvalue)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, 0 < lam ∧
      1 - δ ≤ ν.real
        {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue} := by
  let S : ℕ → Set (Matrix (Fin k) (Fin k) ℝ) := fun n ↦
    {M | ∃ hM : M.IsHermitian, (1 / ((n : ℝ) + 1)) < hM.minEigenvalue}
  have hS_mono : Monotone S := by
    intro m n hmn M ⟨hM, hlt⟩
    refine ⟨hM, lt_of_le_of_lt ?_ hlt⟩
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm1 hle
  have hsub : {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, 0 < hM.minEigenvalue} ⊆
      ⋃ n : ℕ, S n := by
    rintro M ⟨hM, hpos⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨n, hM, hn⟩
  have hν_pos_set :
      ν {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, 0 < hM.minEigenvalue} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_exists_isHermitian_minEigenvalue 0)]
    exact ae_iff.mp hae
  have hν_union : ν (⋃ n : ℕ, S n) = 1 :=
    le_antisymm prob_le_one (hν_pos_set.symm.trans_le (measure_mono hsub))
  have htend : Tendsto (fun n : ℕ ↦ ν.real (S n)) atTop (𝓝 1) := by
    have ht_enn : Tendsto (fun n : ℕ ↦ ν (S n)) atTop (𝓝 1) := by
      rw [← hν_union]
      exact tendsto_measure_iUnion_atTop hS_mono
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht_enn
  have hlt1 : 1 - δ < 1 := sub_lt_self 1 hδ
  obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds hlt1)).exists
  exact ⟨1 / ((N : ℝ) + 1), by positivity, hN.le⟩

/-- **Lemma `eig_2`** (`FFP_ntk.tex`, lines 1025–1035): under linear independence of `X`,
`λ_min(H̃_1*(α)) > 0` almost surely, and for every `δ > 0` there exists `λ_1 > 0` with
`P(λ_min(H̃_1*(α)) > λ_1) ≥ 1 - δ`. -/
theorem eig_2 {d k : ℕ} [NeZero k] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, 0 < lam ∧
      1 - δ ≤ (multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)).real
        {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue} := by
  have h1_mem : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ firstLayerSpectralSubspace X := by
    rw [mem_firstLayerSpectralSubspace_iff]
    refine ⟨Matrix.transpose_one, fun j j' h0 ↦ ?_⟩
    by_cases hjj' : j = j'
    · subst hjj'
      exact absurd h0 (inner_self_ne_zero.mpr (hX.ne_zero j))
    · simp [Matrix.one_apply_ne hjj']
  let e : Fin k → Fin k → Matrix (Fin k) (Fin k) ℝ := fun i j ↦ Matrix.single i j (1 : ℝ)
  have hae0 := @ae_minEigenvalue_pos_of_posDef_mem_submodule k ‹_›
    (Matrix (Fin k) (Fin k) ℝ) Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace instFiniteMatrixFrobenius inferInstance
    instBorelSpaceMatrixFrobenius e α hα (ntkSpectralMeasureOne α X)
    (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X) (firstLayerSpectralSubspace X)
    (fun μV _ ↦ @eig_1 d k α hα X hX μV ‹_›)
    (ntkSpectralMeasureOne_compl_firstLayerSpectralSubspace_eq_zero α X)
    (by simpa only [e, frobenius_of_inner_single] using
      ae_posSemidef_multivariateStableMeasure_one hα X)
    1 h1_mem (by rw [frobenius_of_inner_single]; simp [Matrix.det_one])
  have hae : ∀ᵐ M ∂multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X),
      ∃ hM : M.IsHermitian, 0 < hM.minEigenvalue := by
    simpa only [e, frobenius_of_inner_single] using hae0
  exact exists_pos_lt_minEigenvalue_of_ae hae hδ

private lemma span_support_frobenius_eq_default {k : ℕ} (S : Set (Matrix (Fin k) (Fin k) ℝ)) :
    ∀ M : Matrix (Fin k) (Fin k) ℝ,
      M ∈ Submodule.span ℝ S ↔
        M ∈ @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
          (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
            ).toNormedSpace.toModule S := by
  let V₁ := Submodule.span ℝ S
  let V₂ := @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule S
  intro M
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      exact @Submodule.subset_span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
          ).toNormedSpace.toModule S x hx
    | zero => exact V₂.zero_mem
    | add _ _ _ _ ih1 ih2 => exact V₂.add_mem ih1 ih2
    | smul c x _ ih =>
      rw [← frobeniusInnerProductSpace_smul_eq]
      exact V₂.smul_mem c ih
  · intro hM
    induction hM using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact V₁.zero_mem
    | add _ _ _ _ ih1 ih2 => exact V₁.add_mem ih1 ih2
    | smul c x _ ih =>
      rw [frobeniusInnerProductSpace_smul_eq]
      exact V₁.smul_mem c ih

/-- **Lemma `eig2` (Erratum #4 repaired)** (`FFP_ntk.tex`, lines 1040–1078): the limiting
second-layer `(α / 2)`-stable NTK distribution restricted to the linear span of the support of
`ntkSpectralMeasureTwo α X` is absolutely continuous with respect to every additive Haar measure
`μV` on that subspace. -/
theorem eig2 {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    (μV : Measure ↥(Submodule.span ℝ (ntkSpectralMeasureTwo α X).support))
    [μV.IsAddHaarMeasure] :
    (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)).comap
        (Subtype.val :
          ↥(Submodule.span ℝ (ntkSpectralMeasureTwo α X).support) → Matrix (Fin k) (Fin k) ℝ) ≪
      μV := by
  let Γ := ntkSpectralMeasureTwo α X
  let V₁ := @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) Real.semiring Matrix.addCommMonoid
    Matrix.module Γ.support
  let V₂ := @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) Real.semiring
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule Γ.support
  have hiff := span_support_frobenius_eq_default Γ.support
  let e : ↥V₁ ≃ₜ+ ↥V₂ :=
    { toFun := fun x ↦ ⟨x.1, (hiff x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hiff x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have he_meas : Measurable e := e.continuous.measurable
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have h_haar2 : (μV.map e).IsAddHaarMeasure := isAddHaarMeasure_map_continuousAddEquiv μV e
  have hac₂ : (multivariateStableMeasure (α / 2) Γ).comap (Subtype.val : ↥V₂ → _) ≪ μV.map e :=
    @ProbabilityTheory.comap_subtype_span_support_stable_absolutelyContinuous
      (Matrix (Fin k) (Fin k) ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace instFiniteMatrixFrobenius inferInstance
      instBorelSpaceMatrixFrobenius (α / 2) hα2 Γ
        (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X) (μV.map e) h_haar2
  refine Measure.AbsolutelyContinuous.mk fun s hs hμV0 ↦ ?_
  have hs_map : MeasurableSet (e '' s) := by
    have himg : e '' s = e.symm ⁻¹' s := e.toEquiv.image_eq_preimage_symm s
    rw [himg]
    exact hs.preimage e.continuous_symm.measurable
  have hmap0 : (μV.map e) (e '' s) = 0 := by
    rw [Measure.map_apply he_meas hs_map]
    have hpre : e ⁻¹' (e '' s) = s := e.toEquiv.preimage_image s
    rwa [hpre]
  have hcomap₂0 := hac₂ hmap0
  have hpre_sub : (Subtype.val : ↥V₁ → Matrix (Fin k) (Fin k) ℝ) '' s =
      (Subtype.val : ↥V₂ → Matrix (Fin k) (Fin k) ℝ) '' (e '' s) := by
    ext M
    constructor
    · rintro ⟨⟨x, hx⟩, hxs, rfl⟩
      exact ⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, hxs, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, hys, he⟩, rfl⟩
      have hxy : y = x := congrArg Subtype.val he
      subst hxy
      exact ⟨⟨y, hy⟩, hys, rfl⟩
  have hV₂_closed : IsClosed (V₂ : Set (Matrix (Fin k) (Fin k) ℝ)) :=
    isClosed_frobeniusSubmodule V₂
  have hV₁_closed : IsClosed (V₁ : Set (Matrix (Fin k) (Fin k) ℝ)) := by
    have hset : (V₁ : Set (Matrix (Fin k) (Fin k) ℝ)) =
        (V₂ : Set (Matrix (Fin k) (Fin k) ℝ)) := by
      ext M; exact hiff M
    rwa [hset]
  rw [Measure.comap_apply (Subtype.val : ↥V₁ → _) Subtype.val_injective
    (fun t ht ↦ (MeasurableEmbedding.subtype_coe hV₁_closed.measurableSet).measurableSet_image.mpr
      ht) _ hs]
  rw [hpre_sub]
  rw [Measure.comap_apply (Subtype.val : ↥V₂ → _) Subtype.val_injective
    (fun t ht ↦ (MeasurableEmbedding.subtype_coe hV₂_closed.measurableSet).measurableSet_image.mpr
      ht) _ hs_map] at hcomap₂0
  exact hcomap₂0

private lemma reluOuterMat_basis_mem_support_span {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) (b : Bool) :
    let v : EuclideanSpace ℝ (Fin d) :=
      if b then EuclideanSpace.single i (1 : ℝ) else -EuclideanSpace.single i (1 : ℝ)
    reluOuterMat X v ∈
      @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
          ).toNormedSpace.toModule (ntkSpectralMeasureTwo α X).support := by
  let _ : Module ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule
  intro v
  let V₂ := @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule (ntkSpectralMeasureTwo α X).support
  by_cases hA : reluOuterMat X v = 0
  · rw [hA]; exact V₂.zero_mem
  · have hAnorm : 0 < ‖reluOuterMat X v‖ := norm_pos_iff.mpr hA
    let s : Matrix (Fin k) (Fin k) ℝ := ‖reluOuterMat X v‖⁻¹ • reluOuterMat X v
    have hs_supp : s ∈ (ntkSpectralMeasureTwo α X).support := by
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨W, hWU, hW_open, hsW⟩ := mem_nhds_iff.mp hU
      have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
      have hc₀_pos :
          0 < twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2)) :=
        div_pos (twoSidedStableTailConst_pos hα)
          (mul_pos two_pos (twoSidedStableTailConst_pos hα2))
      have hdir : (1 : ℝ≥0∞) ≤ unitDiracMat (reluOuterMat X v) W := by
        rw [unitDiracMat_of_ne_zero hA, Measure.dirac_apply' _ hW_open.measurableSet,
          Set.indicator_of_mem hsW]
        exact le_rfl
      have hterm_pos :
          0 < ENNReal.ofReal
              (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) *
            ENNReal.ofReal (‖reluOuterMat X v‖ ^ (α / 2)) * 1 :=
        ENNReal.mul_pos
          (ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hc₀_pos)
            (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hAnorm _))).ne'
          one_ne_zero
      have hsum_apply : ∀ (s : Finset (Fin d))
          (μ : Fin d → Measure (Matrix (Fin k) (Fin k) ℝ)),
          (∑ i' ∈ s, μ i') W = ∑ i' ∈ s, μ i' W := by
        intro s μ
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hle : ENNReal.ofReal
            (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) *
          ENNReal.ofReal (‖reluOuterMat X v‖ ^ (α / 2)) * 1 ≤ ntkSpectralMeasureTwo α X W := by
        rw [ntkSpectralMeasureTwo_def, smul_apply, smul_eq_mul, hsum_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
        rw [add_apply]
        cases b
        · refine le_add_of_nonneg_of_le zero_le ?_
          rw [smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left hdir zero_le
        · refine le_add_of_le_of_nonneg ?_ zero_le
          rw [smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left hdir zero_le
      exact lt_of_lt_of_le hterm_pos (hle.trans (measure_mono hWU))
    have hs_mem : s ∈ V₂ :=
      @Submodule.subset_span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
          ).toNormedSpace.toModule (ntkSpectralMeasureTwo α X).support s hs_supp
    have hsmul : ‖reluOuterMat X v‖ • s = reluOuterMat X v := by
      dsimp only [s]
      rw [smul_smul, mul_inv_cancel₀ hAnorm.ne', one_smul]
    rw [← hsmul, ← frobeniusInnerProductSpace_smul_eq]
    exact V₂.smul_mem _ hs_mem

private lemma relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  by_cases ht : 0 ≤ t
  · rw [relu_of_nonneg ht, relu_of_nonpos (neg_nonpos.mpr ht), sub_zero]
  · have hlt : t < 0 := lt_of_not_ge ht
    rw [relu_of_nonpos hlt.le, relu_of_nonneg (neg_nonneg.mpr hlt.le)]
    ring

/-- **Lemma `eig_3`** (`FFP_ntk.tex`, lines 1081–1090): under linear independence of `X`,
`λ_min(H̃_2*(α)) > 0` almost surely, and for every `δ > 0` there exists `λ_2 > 0` with
`P(λ_min(H̃_2*(α)) > λ_2) ≥ 1 - δ`. -/
theorem eig_3 {d k : ℕ} [NeZero k] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, 0 < lam ∧
      1 - δ ≤ (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)).real
        {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue} := by
  let _ : Module ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule
  let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    instSecondCountableTopologyMatrixFrobenius
  let V₂ := @Submodule.span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
      ).toNormedSpace.toModule (ntkSpectralMeasureTwo α X).support
  let M₀ : Matrix (Fin k) (Fin k) ℝ := ∑ i : Fin d,
    (reluOuterMat X (EuclideanSpace.single i (1 : ℝ)) +
      reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)))
  have hM₀_mem : M₀ ∈ V₂ := by
    refine V₂.sum_mem fun i _ ↦ V₂.add_mem ?_ ?_
    · simpa using reluOuterMat_basis_mem_support_span hα X i true
    · simpa using reluOuterMat_basis_mem_support_span hα X i false
  have hM₀_symm : M₀.IsHermitian := by
    ext j j'
    simp only [M₀, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.add_apply,
      reluOuterMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hM₀_quad : ∀ v : Fin k → ℝ,
      star v ⬝ᵥ (M₀ *ᵥ v) = ∑ i : Fin d,
        ((∑ j : Fin k, v j * relu (X j i)) ^ 2 +
          (∑ j : Fin k, v j * relu (-X j i)) ^ 2) := by
    intro v
    have he_pos : ∀ i : Fin d, ∀ j : Fin k,
        ⟪EuclideanSpace.single i (1 : ℝ), X j⟫_ℝ = X j i := fun i j ↦ by
      simp [EuclideanSpace.inner_single_left]
    have he_neg : ∀ i : Fin d, ∀ j : Fin k,
        ⟪-EuclideanSpace.single i (1 : ℝ), X j⟫_ℝ = -X j i := fun i j ↦ by
      simp [inner_neg_left, EuclideanSpace.inner_single_left]
    simp only [dotProduct, star_trivial, Matrix.mulVec, M₀, Matrix.sum_apply, Matrix.add_apply,
      reluOuterMat_apply]
    calc ∑ j : Fin k, v j * ∑ j' : Fin k, (∑ i : Fin d,
          (relu ⟪EuclideanSpace.single i (1 : ℝ), X j⟫_ℝ *
              relu ⟪EuclideanSpace.single i (1 : ℝ), X j'⟫_ℝ +
            relu ⟪-EuclideanSpace.single i (1 : ℝ), X j⟫_ℝ *
              relu ⟪-EuclideanSpace.single i (1 : ℝ), X j'⟫_ℝ)) * v j'
        = ∑ j : Fin k, ∑ j' : Fin k, ∑ i : Fin d,
            ((v j * relu (X j i)) * (v j' * relu (X j' i)) +
              (v j * relu (-X j i)) * (v j' * relu (-X j' i))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [he_pos, he_neg]
          ring
      _ = ∑ j : Fin k, ∑ i : Fin d, ∑ j' : Fin k,
            ((v j * relu (X j i)) * (v j' * relu (X j' i)) +
              (v j * relu (-X j i)) * (v j' * relu (-X j' i))) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin k, ∑ j' : Fin k,
            ((v j * relu (X j i)) * (v j' * relu (X j' i)) +
              (v j * relu (-X j i)) * (v j' * relu (-X j' i))) :=
          Finset.sum_comm
      _ = ∑ i : Fin d, ((∑ j : Fin k, v j * relu (X j i)) ^ 2 +
            (∑ j : Fin k, v j * relu (-X j i)) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_add_distrib]
          congr 1 <;> (rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum])
  have hM₀_pd : M₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM₀_symm, fun v hv ↦ ?_⟩
    rw [hM₀_quad]
    have hnn : 0 ≤ ∑ i : Fin d, ((∑ j : Fin k, v j * relu (X j i)) ^ 2 +
        (∑ j : Fin k, v j * relu (-X j i)) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine lt_of_le_of_ne hnn fun heq ↦ hv ?_
    have hterm0 : ∀ i : Fin d, (∑ j : Fin k, v j * relu (X j i)) ^ 2 +
        (∑ j : Fin k, v j * relu (-X j i)) ^ 2 = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _)).mp heq.symm i (Finset.mem_univ i)
    have hlin_zero : ∑ j : Fin k, v j • X j = 0 := by
      ext i
      have hi := hterm0 i
      have hp0 : ∑ j : Fin k, v j * relu (X j i) = 0 := by
        nlinarith [sq_nonneg (∑ j : Fin k, v j * relu (X j i)),
          sq_nonneg (∑ j : Fin k, v j * relu (-X j i))]
      have hn0 : ∑ j : Fin k, v j * relu (-X j i) = 0 := by
        nlinarith [sq_nonneg (∑ j : Fin k, v j * relu (X j i)),
          sq_nonneg (∑ j : Fin k, v j * relu (-X j i))]
      have hdiff : ∑ j : Fin k, v j * X j i = 0 := by
        calc ∑ j : Fin k, v j * X j i
            = ∑ j : Fin k, v j * (relu (X j i) - relu (-X j i)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [relu_sub_relu_neg (X j i)]
          _ = (∑ j : Fin k, v j * relu (X j i)) - ∑ j : Fin k, v j * relu (-X j i) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
          _ = 0 := by rw [hp0, hn0, sub_zero]
      simpa [WithLp.ofLp_sum, Finset.sum_apply] using hdiff
    ext j
    exact Fintype.linearIndependent_iff.mp hX v hlin_zero j
  have h_ac : ∀ (μV : Measure ↥V₂) [μV.IsAddHaarMeasure],
      (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)).comap
        (Subtype.val : ↥V₂ → Matrix (Fin k) (Fin k) ℝ) ≪ μV := fun μV _ ↦
    @ProbabilityTheory.comap_subtype_span_support_stable_absolutelyContinuous
      (Matrix (Fin k) (Fin k) ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace instFiniteMatrixFrobenius inferInstance
      instBorelSpaceMatrixFrobenius (α / 2) ⟨half_pos hα.1, by linarith [hα.2]⟩
      (ntkSpectralMeasureTwo α X) (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X) μV ‹_›
  have h_compl : (ntkSpectralMeasureTwo α X) ((V₂ : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ) = 0 :=
    measure_mono_null
      (Set.compl_subset_compl.mpr fun M hM ↦
        @Submodule.subset_span ℝ (Matrix (Fin k) (Fin k) ℝ) _ _
          (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
            ).toNormedSpace.toModule _ M hM)
      Measure.measure_compl_support
  let e : Fin k → Fin k → Matrix (Fin k) (Fin k) ℝ := fun i j ↦ Matrix.single i j (1 : ℝ)
  have hae0 := @ae_minEigenvalue_pos_of_posDef_mem_submodule k ‹_›
    (Matrix (Fin k) (Fin k) ℝ) Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace instFiniteMatrixFrobenius inferInstance
    instBorelSpaceMatrixFrobenius e α hα (ntkSpectralMeasureTwo α X)
    (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X) V₂ h_ac h_compl
    (by simpa only [e, frobenius_of_inner_single] using
      ae_posSemidef_multivariateStableMeasure_two hα X)
    M₀ hM₀_mem (by rw [frobenius_of_inner_single]; exact hM₀_pd.det_pos.ne')
  have hae : ∀ᵐ M ∂multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X),
      ∃ hM : M.IsHermitian, 0 < hM.minEigenvalue := by
    simpa only [e, frobenius_of_inner_single] using hae0
  exact exists_pos_lt_minEigenvalue_of_ae hae hδ

/-! ### Theorem 3 -/

private lemma eventually_minEigenvalue_gt_of_tendstoInDistribution {k : ℕ} [NeZero k]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y : ∀ m, Ω m → Matrix (Fin k) (Fin k) ℝ}
    (hY_meas : ∀ m, Measurable (Y m)) (hY_psd : ∀ m ω, (Y m ω).PosSemidef)
    {ν : Measure (Matrix (Fin k) (Fin k) ℝ)} [IsProbabilityMeasure ν]
    (htend : TendstoInDistribution Y atTop id P ν)
    {lam δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hν_ge : 1 - δ' / 4 ≤ ν.real
      {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue}) :
    ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ' / 2 ≤ (P m).real {ω | lam < (hY_psd m ω).isHermitian.minEigenvalue} ∧
        MeasurableSet {ω | lam < (hY_psd m ω).isHermitian.minEigenvalue} := by
  let _ : HasOuterApproxClosed (Matrix (Fin k) (Fin k) ℝ) :=
    (inferInstance : HasOuterApproxClosed (Fin k → Fin k → ℝ))
  let U : Set (Matrix (Fin k) (Fin k) ℝ) :=
    {M | lam < (isHermitian_symPart M).minEigenvalue}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_minEigenvalue_symPart
  have hsub_U :
      {M : Matrix (Fin k) (Fin k) ℝ | ∃ hM : M.IsHermitian, lam < hM.minEigenvalue} ⊆ U := by
    intro M hM
    rw [setOf_exists_isHermitian_minEigenvalue_eq] at hM
    exact hM.2
  have hν_U_real : 1 - δ' / 4 ≤ ν.real U :=
    hν_ge.trans (measureReal_mono hsub_U (measure_ne_top ν _))
  have hlt_real : 1 - δ' / 2 < ν.real U := by linarith
  have hpos_half : 0 ≤ 1 - δ' / 2 := by linarith
  have hν_U_lt : ENNReal.ofReal (1 - δ' / 2) < ν U := by
    rw [measureReal_def] at hlt_real
    have h1 := ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hpos_half hlt_real) |>.mpr hlt_real
    rwa [ENNReal.ofReal_toReal (measure_ne_top ν U)] at h1
  let μseq : ℕ → ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) := fun m ↦
    ⟨(P m).map (Y m),
      (Measure.isProbabilityMeasure_map_iff (htend.forall_aemeasurable m)).mpr inferInstance⟩
  let μ₀ : ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) := ⟨ν, inferInstance⟩
  have hlim : Tendsto μseq atTop (𝓝 μ₀) := by
    simpa [μseq, μ₀, Measure.map_id] using htend.tendsto
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU_open
  have hev_enn : ∀ᶠ m : ℕ in Filter.atTop,
      ENNReal.ofReal (1 - δ' / 2) < ((P m).map (Y m)) U :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hν_U_lt hport)
  refine hev_enn.mono fun m hm ↦ ?_
  have hpre_eq : Y m ⁻¹' U = {ω | lam < (hY_psd m ω).isHermitian.minEigenvalue} := by
    ext ω
    simp only [Set.mem_preimage, U, Set.mem_ofPred_eq]
    have hsym := (hY_psd m ω).isHermitian
    rw [(isHermitian_symPart (Y m ω)).minEigenvalue_congr
      (symPart_eq_self_of_isHermitian hsym) hsym]
  have hmap_eq : ((P m).map (Y m)) U =
      (P m) {ω | lam < (hY_psd m ω).isHermitian.minEigenvalue} := by
    rw [Measure.map_apply (hY_meas m) hU_open.measurableSet, hpre_eq]
  have hP_gt : 1 - δ' / 2 ≤ (P m).real {ω | lam < (hY_psd m ω).isHermitian.minEigenvalue} := by
    rw [hmap_eq] at hm
    have hle := ENNReal.toReal_mono (measure_ne_top (P m) _) hm.le
    rwa [ENNReal.toReal_ofReal hpos_half, ← measureReal_def] at hle
  have hmeas_set : MeasurableSet {ω | lam < (hY_psd m ω).isHermitian.minEigenvalue} := by
    rw [← hpre_eq]
    exact hU_open.measurableSet.preimage (hY_meas m)
  exact ⟨hP_gt, hmeas_set⟩

/-- **Theorem 3 (`\label{th:grad_asy2}`, Erratum #3 repaired)** (`FFP_ntk.tex`, lines 370–380):
when `X : Fin k → EuclideanSpace ℝ (Fin d)` is linearly independent and `α ∈ (0, 2)`, for every
`δ > 0` there exist strictly positive `λ₀, λ₁, λ₂ > 0` such that for all sufficiently large width
`m`, each of `λ_min(H̃_m^(1)) > λ₁`, `λ_min(H̃_m^(2)) > λ₂`, and `λ_min(H̃_m) > λ₀` holds with
probability at least `1 - δ`. -/
theorem th_grad_asy2 {d k : ℕ} [NeZero k] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} (init : ∀ m, AlphaStableInit (P m) α d m)
    {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ lam0 lam1 lam2 : ℝ, 0 < lam0 ∧ 0 < lam1 ∧ 0 < lam2 ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        1 - δ ≤ (P m).real {ω | lam1 < (posSemidef_rescaledNTKOne α m X
          ((init m).W0 ω)).isHermitian.minEigenvalue} ∧
        1 - δ ≤ (P m).real {ω | lam2 < (posSemidef_rescaledNTKTwo α m X
          ((init m).W0 ω)).isHermitian.minEigenvalue} ∧
        1 - δ ≤ (P m).real {ω | lam0 < (posSemidef_rescaledNTK α m X
          ((init m).W0 ω)).isHermitian.minEigenvalue} := by
  intro _
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  obtain ⟨lam1, hlam1_pos, hlam1_ge⟩ := eig_2 hα X hX (div_pos hδ' (by norm_num : (0 : ℝ) < 4))
  obtain ⟨lam2, hlam2_pos, hlam2_ge⟩ := eig_3 hα X hX (div_pos hδ' (by norm_num : (0 : ℝ) < 4))
  have hev1 := eventually_minEigenvalue_gt_of_tendstoInDistribution
    (fun m ↦ (measurable_rescaledNTKOne α m X).comp (init m).measurable_W0)
    (fun m ω ↦ posSemidef_rescaledNTKOne α m X ((init m).W0 ω))
    (grad_asy_1 hα X init) hδ' hδ'1 hlam1_ge
  have hev2 := eventually_minEigenvalue_gt_of_tendstoInDistribution
    (fun m ↦ (measurable_rescaledNTKTwo α m X).comp (init m).measurable_W0)
    (fun m ω ↦ posSemidef_rescaledNTKTwo α m X ((init m).W0 ω))
    (grad_asy_2 hα X init) hδ' hδ'1 hlam2_ge
  refine ⟨lam1 + lam2, lam1, lam2, add_pos hlam1_pos hlam2_pos, hlam1_pos, hlam2_pos, ?_⟩
  filter_upwards [hev1, hev2] with m ⟨hm1, hmeas1⟩ ⟨hm2, hmeas2⟩
  have h1_ge : 1 - δ ≤ (P m).real {ω | lam1 < (posSemidef_rescaledNTKOne α m X
      ((init m).W0 ω)).isHermitian.minEigenvalue} := by linarith
  have h2_ge : 1 - δ ≤ (P m).real {ω | lam2 < (posSemidef_rescaledNTKTwo α m X
      ((init m).W0 ω)).isHermitian.minEigenvalue} := by linarith
  let E₁ : Set (Ω m) := {ω | lam1 < (posSemidef_rescaledNTKOne α m X
    ((init m).W0 ω)).isHermitian.minEigenvalue}
  let E₂ : Set (Ω m) := {ω | lam2 < (posSemidef_rescaledNTKTwo α m X
    ((init m).W0 ω)).isHermitian.minEigenvalue}
  let E₀ : Set (Ω m) := {ω | lam1 + lam2 < (posSemidef_rescaledNTK α m X
    ((init m).W0 ω)).isHermitian.minEigenvalue}
  have hinter_sub : E₁ ∩ E₂ ⊆ E₀ := by
    intro ω ⟨hω1, hω2⟩
    have hadd :=
      ((posSemidef_rescaledNTKOne α m X ((init m).W0 ω)).isHermitian.le_minEigenvalue_add
        (posSemidef_rescaledNTKTwo α m X ((init m).W0 ω)).isHermitian)
    have hcongr :
        ((posSemidef_rescaledNTKOne α m X ((init m).W0 ω)).isHermitian.add
          (posSemidef_rescaledNTKTwo α m X ((init m).W0 ω)).isHermitian).minEigenvalue =
        (posSemidef_rescaledNTK α m X ((init m).W0 ω)).isHermitian.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr (rescaledNTK_def α m ▸ rfl) _ _
    dsimp only [E₁, E₂, E₀, Set.mem_ofPred_eq] at hω1 hω2 ⊢
    linarith [hω1, hω2, hadd, hcongr]
  have hcompl1 : (P m).real E₁ᶜ ≤ δ' / 2 := by
    rw [measureReal_compl hmeas1, probReal_univ]; linarith
  have hcompl2 : (P m).real E₂ᶜ ≤ δ' / 2 := by
    rw [measureReal_compl hmeas2, probReal_univ]; linarith
  have hcompl_inter : (P m).real (E₁ ∩ E₂)ᶜ ≤ δ' := by
    rw [Set.compl_inter]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  have hinter_ge : 1 - δ' ≤ (P m).real (E₁ ∩ E₂) := by
    have h := measureReal_compl (μ := P m) (hmeas1.inter hmeas2)
    rw [probReal_univ] at h
    linarith
  have h0_ge : 1 - δ ≤ (P m).real E₀ :=
    (by linarith : 1 - δ ≤ 1 - δ').trans
      (hinter_ge.trans (measureReal_mono hinter_sub (measure_ne_top (P m) _)))
  exact ⟨h1_ge, h2_ge, h0_ge⟩

end Papers.arxiv_2206_08065
