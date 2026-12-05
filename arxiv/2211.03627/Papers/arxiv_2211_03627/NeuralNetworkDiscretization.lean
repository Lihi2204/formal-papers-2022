module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v1), https://arxiv.org/abs/2211.03627v1, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2211_03627.DirichletSpaces1D
public import Papers.arxiv_2211_03627.DoubleRitz
public import Papers.arxiv_2211_03627.RightZeroSpace1D
public import Papers.arxiv_2211_03627.TwoDimTransportSpace

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Neural Network Discretization, Boundary Lifts, and Table 1 Formulations

Formalization of Section 3.1, Table 1, and the model composition architectures (Figures 2–4) of
Carlos Uriarte, David Pardo, Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method
(D²RM) for solving Partial Differential Equations using Neural Networks* (`arXiv:2211.03627v1`,
`main.tex`, lines 295–335 and 459–483):

1. **Fully connected architectures and realization sets**: parameter
   sets `annParamsWithDims`, `Real.tanh` smoothness, and 1D/2D scalar realization sets.
2. **Strongly imposed boundary-lifting ansatz (`u_D + D · u_NN`) and D²RM sequential composition**:
   Sobolev lifts of `C¹`/`C²` functions and `Real.tanh` networks into `DirichletH10`, `DirichletH2`,
   `DirichletH2Lap`, `RightZeroH1`, `TransportInflowH1`, `UnitIntervalL2`, and `UnitSquareL2`, plus
   the sequential trial-to-test composition `v_D + D_V · (τ_NN ∘ u)` from Figure 4.
3. **Optimization formulations**: normalized WAN functional
   `wanNormalizedJ`, GDRM error–residual and Céa-type quasi-optimality bounds, and D²RM exact
   perturbation identity and two-term residual/trial error bounds.

## Main declarations

- `annParamsWithDims`, `annScalarRealize`, `annScalarRealize1D`, `annScalarRealize2D`,
  `contDiff_annScalarRealize1D_tanh`, `contDiff_annScalarRealize2D_tanh`, `annRealizations1D`,
  `annRealizations2D`.
- `contDiffOnIccToW1p`, `contDiffOnIccToDirichletH10`, `contDiffOnIccToDirichletH2`,
  `contDiffOnIccToRightZeroH1`, `boundaryLiftAnsatz`, `dirichletCutoff1D`, `rightZeroCutoff1D`,
  `inflowCutoff2D`, `annToDirichletH10`, `annToDirichletH2`, `annToDirichletH2Lap`,
  `annToRightZeroH1`, `annToTransportInflowH1`, `annSubspaceDirichletH10`,
  `annSubspaceDirichletH2`, `annSubspaceRightZeroH1`, `annSubspaceTransportInflowH1`.
- `annTrialToTestEval1D`, `annTrialToTestEval2D`, `annComposeToDirichletH10`,
  `annComposeToRightZeroH1`, `annComposeToUnitSquareL2`.
- `wanNormalizedJ`, `sSup_wanNormalizedJ_le_sSup_sphere`,
  `norm_sub_pgSolution_le_sqrt_genRitzFunctional`, `gdrm_quasi_optimality`,
  `ritzFunctional_sub_genRitzFunctional`, `abs_ritzFunctional_sub_genRitzFunctional_le`,
  `norm_residual_le_sqrt_doubleRitz`, `norm_sub_pgSolution_le_sqrt_doubleRitz`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{FC_architecture}`, lines 295–334),
  Table 1 (`\label{table_methods_NNs}`, lines 321–334), and Section 4.2 Figures 2–4
  (`\label{figure:implementation_sketch_MIN_MAX}`, lines 459–483).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Fully Connected Architecture & Realization Sets (Section 3.1) -/

section Architecture

/-- Parameter subset `Θ(dims)` of feedforward ANNs with layer-width tuple `dims : List ℕ`. -/
def annParamsWithDims (dims : List ℕ) : Set NeuralNetwork.ANN := {Φ | Φ.dims = dims}
lemma annParamsWithDims_def (dims : List ℕ) : annParamsWithDims dims = {Φ | Φ.dims = dims} := by rfl
@[simp, grind =] lemma mem_annParamsWithDims_iff (dims : List ℕ) (Φ : NeuralNetwork.ANN) :
    Φ ∈ annParamsWithDims dims ↔ Φ.dims = dims := by rfl

/-- If `dims.length < 2`, `annParamsWithDims dims` is empty since `2 ≤ Φ.dims.length`. -/
theorem annParamsWithDims_eq_empty_of_length_lt_two {dims : List ℕ} (h : dims.length < 2) :
    annParamsWithDims dims = ∅ := by
  ext Φ; simp only [mem_annParamsWithDims_iff, Set.mem_empty_iff_false, iff_false]
  intro hdims; have h2 := Φ.two_le_length_dims; rw [hdims] at h2; omega

/-- Any network in `annParamsWithDims dims` with `3 ≤ dims.length` has depth `k ≥ 1`. -/
theorem one_le_hiddenLength_of_mem_annParamsWithDims {dims : List ℕ} {Φ : NeuralNetwork.ANN}
    (hΦ : Φ ∈ annParamsWithDims dims) (hlen : 3 ≤ dims.length) : 1 ≤ Φ.hiddenLength := by
  rw [mem_annParamsWithDims_iff] at hΦ; have h1 : Φ.dims.length = Φ.length + 1 := Φ.length_dims
  rw [hΦ] at h1; rw [NeuralNetwork.ANN.hiddenLength_def]; omega

private def zeroChain : (m k : ℕ) → List ℕ → Σ n : ℕ, NeuralNetwork.ANNChain m n
  | _, k, [] => ⟨k, NeuralNetwork.ANNChain.single ⟨0, 0⟩⟩
  | _, k, p :: rest => let tail := zeroChain k p rest; ⟨tail.1, .cons ⟨0, 0⟩ tail.2⟩
private lemma zeroChain_dims : ∀ (m k : ℕ) (rest : List ℕ),
    (zeroChain m k rest).2.dims = m :: k :: rest
  | _, _, [] => rfl
  | _, k, p :: rest => by simp [zeroChain, zeroChain_dims k p rest]

/-- For every `dims : List ℕ` with `2 ≤ dims.length`, `annParamsWithDims dims` is nonempty. -/
theorem exists_mem_annParamsWithDims {dims : List ℕ} (h : 2 ≤ dims.length) :
    ∃ Φ : NeuralNetwork.ANN, Φ ∈ annParamsWithDims dims := by
  rcases dims with _ | ⟨m, _ | ⟨k, rest⟩⟩
  · simp at h
  · simp at h
  · let z := zeroChain m k rest; exact ⟨⟨m, z.1, z.2⟩, by
      rw [mem_annParamsWithDims_iff, NeuralNetwork.ANN.dims_mk]; exact zeroChain_dims m k rest⟩

/-- Scalar Euclidean realization `EuclideanSpace ℝ (Fin d) → ℝ` of an `ANN`. -/
def annScalarRealize (d : ℕ) (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = d ∧ Φ.outDim = 1) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Φ.realizeEuclidScalar a hΦ.1 hΦ.2
lemma annScalarRealize_def (d : ℕ) (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = d ∧ Φ.outDim = 1) :
    annScalarRealize d a Φ hΦ = Φ.realizeEuclidScalar a hΦ.1 hΦ.2 := by rfl
@[simp, grind =] lemma annScalarRealize_apply (d : ℕ) (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = d ∧ Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    annScalarRealize d a Φ hΦ x = Φ.realizeAt a hΦ.1 hΦ.2 x.ofLp 0 := by rfl

/-- One-dimensional scalar realization `ℝ → ℝ` of an `ANN`. -/
def annScalarRealize1D (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) (x : ℝ) : ℝ := Φ.realizeAt a hΦ.1 hΦ.2 (fun _ ↦ x) 0
lemma annScalarRealize1D_def (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) (x : ℝ) :
    annScalarRealize1D a Φ hΦ x = Φ.realizeAt a hΦ.1 hΦ.2 (fun _ ↦ x) 0 := by rfl
@[simp, grind =] lemma annScalarRealize1D_apply (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) (x : ℝ) :
    annScalarRealize1D a Φ hΦ x = Φ.realizeAt a hΦ.1 hΦ.2 (fun _ ↦ x) 0 := by rfl

/-- Two-dimensional scalar realization `EuclideanSpace ℝ (Fin 2) → ℝ` of an `ANN`. -/
def annScalarRealize2D (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) : EuclideanSpace ℝ (Fin 2) → ℝ := annScalarRealize 2 a Φ hΦ
lemma annScalarRealize2D_def (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) :
    annScalarRealize2D a Φ hΦ = annScalarRealize 2 a Φ hΦ := by rfl
@[simp, grind =] lemma annScalarRealize2D_apply (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    annScalarRealize2D a Φ hΦ x = Φ.realizeAt a hΦ.1 hΦ.2 x.ofLp 0 := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `annScalarRealize` when `a` is `ContDiff ℝ k`. -/
theorem contDiff_annScalarRealize {k : WithTop ℕ∞} {d : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = d ∧ Φ.outDim = 1) :
    ContDiff ℝ k (annScalarRealize d a Φ hΦ) := Φ.contDiff_realizeEuclidScalar ha hΦ.1 hΦ.2

/-- Smoothness (`ContDiff ℝ k`) of `annScalarRealize1D` when `a` is `ContDiff ℝ k`. -/
theorem contDiff_annScalarRealize1D {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    ContDiff ℝ k (annScalarRealize1D a Φ hΦ) := by
  have hfun : annScalarRealize1D a Φ hΦ =
      fun x : ℝ ↦ (Φ.realizeAt a hΦ.1 hΦ.2 (fun _ : Fin 1 ↦ x)) 0 := by rfl
  rw [hfun]; exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((Φ.contDiff_realizeAt ha hΦ.1 hΦ.2).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Every `Real.tanh`-activated 1D scalar ANN realization is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_annScalarRealize1D_tanh (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) : ContDiff ℝ ⊤ (annScalarRealize1D Real.tanh Φ hΦ) :=
  contDiff_annScalarRealize1D NeuralNetwork.contDiff_tanh Φ hΦ

/-- Every `Real.tanh`-activated 2D scalar ANN realization is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_annScalarRealize2D_tanh (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) : ContDiff ℝ ⊤ (annScalarRealize2D Real.tanh Φ hΦ) :=
  contDiff_annScalarRealize NeuralNetwork.contDiff_tanh Φ hΦ

/-- Set of 1D scalar realizations `ℝ → ℝ` of ANNs with dimensions `dims` and activation `a`. -/
def annRealizations1D (dims : List ℕ) (a : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {u | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ u = annScalarRealize1D a Φ hΦ}

/-- Set of 2D scalar realizations `EuclideanSpace ℝ (Fin 2) → ℝ` of ANNs with `dims`. -/
def annRealizations2D (dims : List ℕ) (a : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {u | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ u = annScalarRealize2D a Φ hΦ}

@[simp, grind =] lemma mem_annRealizations1D_iff (dims : List ℕ) (a : ℝ → ℝ) (u : ℝ → ℝ) :
    u ∈ annRealizations1D dims a ↔ ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
      Φ ∈ annParamsWithDims dims ∧ u = annScalarRealize1D a Φ hΦ := by rfl
@[simp, grind =] lemma mem_annRealizations2D_iff (dims : List ℕ) (a : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    u ∈ annRealizations2D dims a ↔ ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1),
      Φ ∈ annParamsWithDims dims ∧ u = annScalarRealize2D a Φ hΦ := by rfl

theorem contDiff_of_mem_annRealizations1D_tanh {dims : List ℕ} {u : ℝ → ℝ}
    (hu : u ∈ annRealizations1D dims Real.tanh) : ContDiff ℝ ⊤ u := by
  obtain ⟨Φ, hΦ, _, rfl⟩ := hu; exact contDiff_annScalarRealize1D_tanh Φ hΦ
theorem contDiff_of_mem_annRealizations2D_tanh {dims : List ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : u ∈ annRealizations2D dims Real.tanh) :
    ContDiff ℝ ⊤ u := by
  obtain ⟨Φ, hΦ, _, rfl⟩ := hu; exact contDiff_annScalarRealize2D_tanh Φ hΦ

private def negLastChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → NeuralNetwork.ANNChain m n
  | _, _, .single L => .single ⟨-L.weight, -L.bias⟩
  | _, _, .cons head tail => .cons head (negLastChain tail)
private lemma negLastChain_dims :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n), (negLastChain c).dims = c.dims
  | _, _, .single _ => rfl
  | _, _, .cons _ tail => by simp [negLastChain, negLastChain_dims tail]
private lemma negLastChain_realize :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ),
      (negLastChain c).realize a x = -(c.realize a x)
  | _, _, .single L, _, x => by
    ext i; simp [negLastChain, NeuralNetwork.AffineLayer.eval_apply, Matrix.neg_mulVec]; ring
  | _, _, .cons head tail, a, x => by simp [negLastChain, negLastChain_realize tail]
private def negLastANN (Φ : NeuralNetwork.ANN) : NeuralNetwork.ANN :=
  ⟨Φ.inDim, Φ.outDim, negLastChain Φ.chain⟩
private lemma negLastANN_dims (Φ : NeuralNetwork.ANN) : (negLastANN Φ).dims = Φ.dims :=
  negLastChain_dims Φ.chain
private lemma annScalarRealize1D_negLastANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1)
    (hΦ' : (negLastANN Φ).inDim = 1 ∧ (negLastANN Φ).outDim = 1) (x : ℝ) :
    annScalarRealize1D a (negLastANN Φ) hΦ' x = -annScalarRealize1D a Φ hΦ x := by
  simp only [annScalarRealize1D_apply, NeuralNetwork.ANN.realizeAt_apply, negLastANN,
    NeuralNetwork.ANN.realize_mk]; rw [negLastChain_realize]; rfl

end Architecture

/-! ### 2. Strongly Imposed Boundary Lifts into Genuine Sobolev Spaces -/

section SobolevLifts

local instance instIsFiniteMeasureΩ₁'' : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma derivWithin_Icc_ae_eq_deriv (g : ℝ → ℝ) :
    derivWithin g (Icc 0 1) =ᵐ[volume.restrict (Ioo 0 1)] deriv g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- `L²((0, 1))` membership of `deriv g` for any `g` that is `C¹` on `[0, 1]`. -/
theorem memLp_deriv_of_contDiffOn_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    MemLp (deriv g) 2 (volume.restrict (Ioo 0 1)) :=
  (memLp_unitInterval_of_continuousOn
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).ae_eq
      (derivWithin_Icc_ae_eq_deriv g)

private lemma hasWeakFDerivOn_of_contDiffOn_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    TauCeti.HasWeakFDerivOn volume Ω₁ ((memLp_unitInterval_of_continuousOn hg.continuousOn).toLp g)
      (fun x ↦ innerSL ℝ ((memLp_deriv_of_contDiffOn_Icc hg).toLp (deriv g) x)) := by
  have hg'_cont := hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hweak : TauCeti.HasWeakLineDerivOn volume Ω₁ g (deriv g) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hg.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (((hg'_cont.mono Ioo_subset_Icc_self).congr (fun x hx ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm)).locallyIntegrableOn
          measurableSet_Ioo) fun x hx ↦ ?_
    have hdiff := ((hg x (Ioo_subset_Icc_self hx)).contDiffAt
      (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := hweak.smul_direction v; simp only [smul_eq_mul, mul_one] at hsmul
  refine (hsmul.congr_ae
    (memLp_unitInterval_of_continuousOn hg.continuousOn).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [(memLp_deriv_of_contDiffOn_Icc hg).coeFn_toLp] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  rw [hx]

/-- Reusable constructor embedding any `C¹([0, 1])` function `g` into `TauCeti.W1p volume Ω₁ 2`. -/
def contDiffOnIccToW1p (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    TauCeti.W1p volume Ω₁ 2 :=
  TauCeti.W1p.mk (memLp_unitInterval_of_continuousOn hg.continuousOn |>.toLp g)
    (memLp_deriv_of_contDiffOn_Icc hg |>.toLp (deriv g)) (hasWeakFDerivOn_of_contDiffOn_Icc hg)

theorem value_contDiffOnIccToW1p_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    (TauCeti.W1p.value (contDiffOnIccToW1p g hg) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] g := by
  rw [contDiffOnIccToW1p, TauCeti.W1p.value_mk]
  exact (memLp_unitInterval_of_continuousOn hg.continuousOn).coeFn_toLp

theorem gradient_contDiffOnIccToW1p_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    (TauCeti.W1p.gradient (contDiffOnIccToW1p g hg) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      deriv g := by
  rw [contDiffOnIccToW1p, TauCeti.W1p.gradient_mk]
  exact (memLp_deriv_of_contDiffOn_Icc hg).coeFn_toLp

@[grind =] theorem intervalRepresentativeL_contDiffOnIccToW1p (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (contDiffOnIccToW1p g hg) t = g t.1 := by
  let gc : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ g s.1, hg.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one (contDiffOnIccToW1p g hg) = gc := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ gc]
    filter_upwards [value_contDiffOnIccToW1p_ae g hg, ae_restrict_mem measurableSet_Ioo]
      with x hx hmx
    change TauCeti.W1p.value (contDiffOnIccToW1p g hg) x = g (projIcc 0 1 zero_le_one x)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx)]; exact hx
  rw [hrep]; rfl

@[grind =] theorem intervalTraceL_contDiffOnIccToW1p (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    TauCeti.W1p.intervalTraceL zero_lt_one (contDiffOnIccToW1p g hg) = (g 0, g 1) := by
  rw [TauCeti.W1p.intervalTraceL_apply]
  exact Prod.ext (intervalRepresentativeL_contDiffOnIccToW1p g hg _)
    (intervalRepresentativeL_contDiffOnIccToW1p g hg _)

/-- Lift any `C¹([0, 1])` function vanishing at `0` and `1` into `DirichletH10`. -/
def contDiffOnIccToDirichletH10 (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) : DirichletH10 :=
  ⟨⟨contDiffOnIccToW1p g hg, by
    change contDiffOnIccToW1p g hg ∈ TauCeti.w1p0Submodule volume Ω₁ 2
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
      intervalTraceL_contDiffOnIccToW1p, h0, h1]; rfl⟩⟩

theorem dirichletH10ValueL_contDiffOnIcc_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) : (dirichletH10ValueL (contDiffOnIccToDirichletH10 g hg h0 h1) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] g := by
  rw [dirichletH10ValueL_apply]; exact value_contDiffOnIccToW1p_ae g hg

theorem dirichletH10DerivL_contDiffOnIcc_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) : (dirichletH10DerivL (contDiffOnIccToDirichletH10 g hg h0 h1) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] deriv g := by
  rw [dirichletH10DerivL_apply]; exact gradient_contDiffOnIccToW1p_ae g hg

@[grind =] theorem dirichletH10EvalAt_contDiffOnIcc (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) (h0 : g 0 = 0) (h1 : g 1 = 0) (t : Icc (0 : ℝ) 1) :
    dirichletH10EvalAt t (contDiffOnIccToDirichletH10 g hg h0 h1) = g t.1 := by
  rw [dirichletH10EvalAt_apply]; exact intervalRepresentativeL_contDiffOnIccToW1p g hg t

/-- Lift any `C¹([0, 1])` function vanishing at `1` into `RightZeroH1`. -/
def contDiffOnIccToRightZeroH1 (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (h1 : g 1 = 0) : RightZeroH1 :=
  ⟨contDiffOnIccToW1p g hg, by rw [intervalTraceL_contDiffOnIccToW1p]; exact h1⟩

theorem rightZeroH1ValueL_contDiffOnIcc_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (h1 : g 1 = 0) : (rightZeroH1ValueL (contDiffOnIccToRightZeroH1 g hg h1) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 1)] g := by
  rw [rightZeroH1ValueL_apply]; exact value_contDiffOnIccToW1p_ae g hg

@[grind =] theorem rightZeroH1EvalAt_contDiffOnIcc (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) (h1 : g 1 = 0) (t : Icc (0 : ℝ) 1) :
    rightZeroH1EvalAt t (contDiffOnIccToRightZeroH1 g hg h1) = g t.1 := by
  rw [rightZeroH1EvalAt_apply]; exact intervalRepresentativeL_contDiffOnIccToW1p g hg t

/-- `L²((0, 1))` membership of `iteratedDeriv 2 g` for any `g` that is `C²` on `[0, 1]`. -/
theorem memLp_iteratedDeriv2_of_contDiffOn_Icc {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 1)) :
    MemLp (iteratedDeriv 2 g) 2 (volume.restrict (Ioo 0 1)) := by
  let g₁ := derivWithin g (Icc 0 1)
  have hg₁ : ContDiffOn ℝ 1 g₁ (Icc 0 1) :=
    hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  refine (memLp_unitInterval_of_continuousOn
    (hg₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hloc : g₁ =ᶠ[nhds x] deriv g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hloc.deriv_eq,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma exists_wkp_of_contDiffOn_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 1)) :
    ∃ w : TauCeti.Wkp volume Ω₁ 2 2, TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 1)] g ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        deriv g ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo 0 1)]
        iteratedDeriv 2 g :=
  TauCeti.Wkp.exists_two_of_contDiffOn (hg.mono Ioo_subset_Icc_self)
    (memLp_unitInterval_of_continuousOn hg.continuousOn)
    (memLp_deriv_of_contDiffOn_Icc (hg.of_le one_le_two))
    (memLp_iteratedDeriv2_of_contDiffOn_Icc hg)

/-- Lift any `C²([0, 1])` function vanishing at `0` and `1` into `DirichletH2`. -/
def contDiffOnIccToDirichletH2 (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) : DirichletH2 :=
  let w := (exists_wkp_of_contDiffOn_Icc hg).choose
  have hmem : TauCeti.Wkp.firstOrder 1 w ∈ TauCeti.w1p0Submodule volume Ω₁ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one]
    let gc : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ g s.1, hg.continuousOn.domRestrict⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) =
        gc := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ gc]
      have hw0 := (exists_wkp_of_contDiffOn_Icc hg).choose_spec.1
      rw [← TauCeti.Wkp.value_firstOrder 1 w] at hw0
      filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with x hx hmx
      change TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 w) x = g (projIcc 0 1 zero_le_one x)
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx)]; exact hx
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]; exact Prod.ext h0 h1
  ⟨w, TauCeti.Wkp.firstOrder_one w ▸ hmem⟩

theorem h2ValueL_contDiffOnIcc_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) :
    (h2ValueL (contDiffOnIccToDirichletH2 g hg h0 h1) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      g := by rw [h2ValueL_apply]; exact (exists_wkp_of_contDiffOn_Icc hg).choose_spec.1

theorem negSecondDerivL_contDiffOnIcc_ae (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) :
    (negSecondDerivL (contDiffOnIccToDirichletH2 g hg h0 h1) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 1)] fun x ↦ -iteratedDeriv 2 g x := by
  filter_upwards [negSecondDerivL_ae (contDiffOnIccToDirichletH2 g hg h0 h1),
    (exists_wkp_of_contDiffOn_Icc hg).choose_spec.2.2] with x hx1 hx2
  rw [hx1]; exact congrArg Neg.neg hx2

private lemma dirichletH10ValueL_injective : Function.Injective dirichletH10ValueL := fun _ _ h ↦
  DirichletH10.toW1p0_injective (Subtype.ext (TauCeti.W1p.ext_value (by simpa using h)))

theorem dirichletH2ToH10L_contDiffOnIcc (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 0) :
    dirichletH2ToH10L (contDiffOnIccToDirichletH2 g hg h0 h1) =
      contDiffOnIccToDirichletH10 g (hg.of_le one_le_two) h0 h1 := by
  apply dirichletH10ValueL_injective; apply Lp.ext
  have hv1 : (dirichletH10ValueL (dirichletH2ToH10L (contDiffOnIccToDirichletH2 g hg h0 h1)) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] g := by
    simp only [dirichletH10ValueL_apply, dirichletH2ToH10L_apply_toW1p0,
      TauCeti.Wkp.value_lowerOrder_one, ← h2ValueL_apply]
    exact h2ValueL_contDiffOnIcc_ae g hg h0 h1
  exact hv1.trans (dirichletH10ValueL_contDiffOnIcc_ae g (hg.of_le one_le_two) h0 h1).symm

/-! #### Boundary Lift Ansatz `u_D + D · u_NN`, Cutoffs, and `Real.tanh` Embeddings -/

/-- Boundary-lifting ansatz `u_D(x) + D(x) * g(x)`. -/
def boundaryLiftAnsatz {X : Type*} (uD D g : X → ℝ) (x : X) : ℝ := uD x + D x * g x
@[simp, grind =] lemma boundaryLiftAnsatz_apply {X : Type*} (uD D g : X → ℝ) (x : X) :
    boundaryLiftAnsatz uD D g x = uD x + D x * g x := by rfl

/-- Auxiliary 1D Dirichlet cutoff `D₁(x) = x * (1 - x)` vanishing at `0` and `1`. -/
def dirichletCutoff1D (x : ℝ) : ℝ := x * (1 - x)
@[simp, grind =] lemma dirichletCutoff1D_zero : dirichletCutoff1D 0 = 0 := by
  simp [dirichletCutoff1D]
@[simp, grind =] lemma dirichletCutoff1D_one : dirichletCutoff1D 1 = 0 := by
  simp [dirichletCutoff1D]
theorem dirichletCutoff1D_ne_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dirichletCutoff1D x ≠ 0 := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'

/-- Auxiliary 1D right-endpoint cutoff `D_R(x) = 1 - x` vanishing at `1`. -/
def rightZeroCutoff1D (x : ℝ) : ℝ := 1 - x
@[simp, grind =] lemma rightZeroCutoff1D_one : rightZeroCutoff1D 1 = 0 := by
  simp [rightZeroCutoff1D]
theorem rightZeroCutoff1D_ne_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    rightZeroCutoff1D x ≠ 0 := (sub_pos.mpr hx.2).ne'

/-- Auxiliary 2D inflow cutoff `D₂(p) = p 0 * p 1` vanishing on `{0} × [0, 1] ∪ [0, 1] × {0}`. -/
def inflowCutoff2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 * p 1
@[simp, grind =] lemma inflowCutoff2D_left (y : ℝ) :
    inflowCutoff2D (EuclideanSpace.single 1 y) = 0 := by simp [inflowCutoff2D]
@[simp, grind =] lemma inflowCutoff2D_bot (x : ℝ) :
    inflowCutoff2D (EuclideanSpace.single 0 x) = 0 := by simp [inflowCutoff2D]
theorem inflowCutoff2D_ne_zero_of_mem_Ioc {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ Ioc (0 : ℝ) 1) (hp1 : p 1 ∈ Ioc (0 : ℝ) 1) : inflowCutoff2D p ≠ 0 :=
  (mul_pos hp0.1 hp1.1).ne'

/-- Lift a general boundary ansatz `uD + D * g` into `DirichletH10`. -/
def boundaryLiftAnsatzToDirichletH10 (uD D g : ℝ → ℝ) (huD : ContDiffOn ℝ 1 uD (Icc 0 1))
    (hD : ContDiffOn ℝ 1 D (Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (huD0 : uD 0 = 0) (huD1 : uD 1 = 0) (hD0 : D 0 = 0) (hD1 : D 1 = 0) : DirichletH10 :=
  contDiffOnIccToDirichletH10 (boundaryLiftAnsatz uD D g)
    (huD.add (hD.mul hg)) (by simp [huD0, hD0]) (by simp [huD1, hD1])

/-- Lift a general boundary ansatz `uD + D * g` into `DirichletH2`. -/
def boundaryLiftAnsatzToDirichletH2 (uD D g : ℝ → ℝ) (huD : ContDiffOn ℝ 2 uD (Icc 0 1))
    (hD : ContDiffOn ℝ 2 D (Icc 0 1)) (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (huD0 : uD 0 = 0) (huD1 : uD 1 = 0) (hD0 : D 0 = 0) (hD1 : D 1 = 0) : DirichletH2 :=
  contDiffOnIccToDirichletH2 (boundaryLiftAnsatz uD D g)
    (huD.add (hD.mul hg)) (by simp [huD0, hD0]) (by simp [huD1, hD1])

/-- Lift a general boundary ansatz `uD + D * g` into `RightZeroH1`. -/
def boundaryLiftAnsatzToRightZeroH1 (uD D g : ℝ → ℝ) (huD : ContDiffOn ℝ 1 uD (Icc 0 1))
    (hD : ContDiffOn ℝ 1 D (Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (huD1 : uD 1 = 0) (hD1 : D 1 = 0) : RightZeroH1 :=
  contDiffOnIccToRightZeroH1 (boundaryLiftAnsatz uD D g)
    (huD.add (hD.mul hg)) (by simp [huD1, hD1])

/-- Lift a general boundary ansatz `uD + D * g` into `TransportInflowH1`. -/
def boundaryLiftAnsatzToTransportInflowH1 (uD D g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (huD : ContDiff ℝ 1 uD) (hD : ContDiff ℝ 1 D) (hg : ContDiff ℝ 1 g)
    (huD_left : ∀ y ∈ Icc (0 : ℝ) 1, uD (EuclideanSpace.single 1 y) = 0)
    (huD_bot : ∀ x ∈ Icc (0 : ℝ) 1, uD (EuclideanSpace.single 0 x) = 0)
    (hD_left : ∀ y ∈ Icc (0 : ℝ) 1, D (EuclideanSpace.single 1 y) = 0)
    (hD_bot : ∀ x ∈ Icc (0 : ℝ) 1, D (EuclideanSpace.single 0 x) = 0) : TransportInflowH1 :=
  TransportInflowH1.ofContDiff (boundaryLiftAnsatz uD D g) (huD.add (hD.mul hg))
    (fun y hy ↦ by simp [huD_left y hy, hD_left y hy])
    (fun x hx ↦ by simp [huD_bot x hx, hD_bot x hx])

/-- Lift a `Real.tanh` 1D ANN realization into `DirichletH10` via `x ↦ x (1 - x) u_NN(x)`. -/
def annToDirichletH10 (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) : DirichletH10 :=
  contDiffOnIccToDirichletH10 (fun x ↦ x * (1 - x) * annScalarRealize1D Real.tanh Φ hΦ x)
    (((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_annScalarRealize1D_tanh Φ hΦ)).of_le le_top).contDiffOn (by simp) (by simp)

lemma annToDirichletH10_def (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    annToDirichletH10 Φ hΦ =
      contDiffOnIccToDirichletH10 (fun x ↦ x * (1 - x) * annScalarRealize1D Real.tanh Φ hΦ x)
        (((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
          (contDiff_annScalarRealize1D_tanh Φ hΦ)).of_le le_top).contDiffOn (by simp) (by simp) :=
  by rfl

@[grind =] theorem dirichletH10EvalAt_annToDirichletH10 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) (t : Icc (0 : ℝ) 1) :
    dirichletH10EvalAt t (annToDirichletH10 Φ hΦ) =
      t.1 * (1 - t.1) * annScalarRealize1D Real.tanh Φ hΦ t.1 := by
  rw [annToDirichletH10, dirichletH10EvalAt_contDiffOnIcc]

/-- Lift a `Real.tanh` 1D ANN realization into `DirichletH2` via `x ↦ x (1 - x) u_NN(x)`. -/
def annToDirichletH2 (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) : DirichletH2 :=
  contDiffOnIccToDirichletH2 (fun x ↦ x * (1 - x) * annScalarRealize1D Real.tanh Φ hΦ x)
    (((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_annScalarRealize1D_tanh Φ hΦ)).of_le le_top).contDiffOn (by simp) (by simp)

/-- Lift a `Real.tanh` 1D ANN realization into `DirichletH2Lap`. -/
def annToDirichletH2Lap (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    DirichletH2Lap := ⟨annToDirichletH2 Φ hΦ⟩

@[simp, grind =] lemma toDirichletH2_annToDirichletH2Lap (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    (annToDirichletH2Lap Φ hΦ).toDirichletH2 = annToDirichletH2 Φ hΦ := by rfl

theorem dirichletH2ToH10L_annToDirichletH2 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    dirichletH2ToH10L (annToDirichletH2 Φ hΦ) = annToDirichletH10 Φ hΦ := by
  rw [annToDirichletH2, annToDirichletH10]; exact dirichletH2ToH10L_contDiffOnIcc _ _ _ _

/-- Lift a `Real.tanh` 1D ANN realization into `RightZeroH1` via `x ↦ (1 - x) u_NN(x)`. -/
def annToRightZeroH1 (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) : RightZeroH1 :=
  contDiffOnIccToRightZeroH1 (fun x ↦ (1 - x) * annScalarRealize1D Real.tanh Φ hΦ x)
    (((contDiff_const.sub contDiff_id).mul
      (contDiff_annScalarRealize1D_tanh Φ hΦ)).of_le le_top).contDiffOn (by simp)

@[grind =] theorem rightZeroH1EvalAt_annToRightZeroH1 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) (t : Icc (0 : ℝ) 1) :
    rightZeroH1EvalAt t (annToRightZeroH1 Φ hΦ) =
      (1 - t.1) * annScalarRealize1D Real.tanh Φ hΦ t.1 := by
  rw [annToRightZeroH1, rightZeroH1EvalAt_contDiffOnIcc]

/-- Lift a `Real.tanh` 2D ANN realization into `TransportInflowH1`. -/
def annToTransportInflowH1 (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) :
    TransportInflowH1 :=
  TransportInflowH1.ofContDiff (fun p ↦ p 0 * p 1 * annScalarRealize2D Real.tanh Φ hΦ p)
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).mul
      (contDiff_annScalarRealize2D_tanh Φ hΦ)).of_le le_top)
    (fun y _ ↦ by simp) (fun x _ ↦ by simp)

lemma annToTransportInflowH1_def (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) :
    annToTransportInflowH1 Φ hΦ =
      TransportInflowH1.ofContDiff (fun p ↦ p 0 * p 1 * annScalarRealize2D Real.tanh Φ hΦ p)
        ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).mul
          (contDiff_annScalarRealize2D_tanh Φ hΦ)).of_le le_top)
        (fun y _ ↦ by simp) (fun x _ ↦ by simp) := by rfl

theorem valL_annToTransportInflowH1_ae (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) : TransportInflowH1.valL (annToTransportInflowH1 Φ hΦ) =ᵐ[
      volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ p 0 * p 1 * annScalarRealize2D Real.tanh Φ hΦ p := by
  rw [annToTransportInflowH1]; exact TransportInflowH1.valL_ofContDiff_ae _ _ _ _

/-- Embed a boundary-free `Real.tanh` 1D ANN realization into `UnitIntervalL2`. -/
def annToUnitIntervalL2 (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    UnitIntervalL2 :=
  (memLp_unitInterval_of_continuousOn
    (contDiff_annScalarRealize1D_tanh Φ hΦ).continuous.continuousOn).toLp
      (annScalarRealize1D Real.tanh Φ hΦ)
theorem annToUnitIntervalL2_ae (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    (annToUnitIntervalL2 Φ hΦ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      annScalarRealize1D Real.tanh Φ hΦ := by
  rw [annToUnitIntervalL2]; exact (memLp_unitInterval_of_continuousOn
    (contDiff_annScalarRealize1D_tanh Φ hΦ).continuous.continuousOn).coeFn_toLp

/-- Embed a boundary-free `Real.tanh` 2D ANN realization into `UnitSquareL2`. -/
def annToUnitSquareL2 (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) :
    UnitSquareL2 :=
  (memLp_unitSquare_of_continuous (contDiff_annScalarRealize2D_tanh Φ hΦ).continuous).toLp
    (annScalarRealize2D Real.tanh Φ hΦ)
theorem annToUnitSquareL2_ae (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1) :
    (annToUnitSquareL2 Φ hΦ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      annScalarRealize2D Real.tanh Φ hΦ := by
  rw [annToUnitSquareL2]; exact (memLp_unitSquare_of_continuous
    (contDiff_annScalarRealize2D_tanh Φ hΦ).continuous).coeFn_toLp

/-- NN trial/test realization subset `U_NN ⊂ DirichletH10`. -/
def annSubspaceDirichletH10 (dims : List ℕ) : Set DirichletH10 :=
  {u | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ u = annToDirichletH10 Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceDirichletH10_iff (dims : List ℕ) (u : DirichletH10) :
    u ∈ annSubspaceDirichletH10 dims ↔ ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
      Φ ∈ annParamsWithDims dims ∧ u = annToDirichletH10 Φ hΦ := by rfl

/-- NN trial realization subset `U_NN ⊂ DirichletH2`. -/
def annSubspaceDirichletH2 (dims : List ℕ) : Set DirichletH2 :=
  {u | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ u = annToDirichletH2 Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceDirichletH2_iff (dims : List ℕ) (u : DirichletH2) :
    u ∈ annSubspaceDirichletH2 dims ↔ ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
      Φ ∈ annParamsWithDims dims ∧ u = annToDirichletH2 Φ hΦ := by rfl

/-- NN test realization subset `V_NN ⊂ DirichletH2Lap`. -/
def annSubspaceDirichletH2Lap (dims : List ℕ) : Set DirichletH2Lap :=
  {u | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ u = annToDirichletH2Lap Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceDirichletH2Lap_iff (dims : List ℕ) (u : DirichletH2Lap) :
    u ∈ annSubspaceDirichletH2Lap dims ↔
      ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
        Φ ∈ annParamsWithDims dims ∧ u = annToDirichletH2Lap Φ hΦ := by rfl

/-- NN test realization subset `V_NN ⊂ RightZeroH1`. -/
def annSubspaceRightZeroH1 (dims : List ℕ) : Set RightZeroH1 :=
  {v | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ v = annToRightZeroH1 Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceRightZeroH1_iff (dims : List ℕ) (v : RightZeroH1) :
    v ∈ annSubspaceRightZeroH1 dims ↔ ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
      Φ ∈ annParamsWithDims dims ∧ v = annToRightZeroH1 Φ hΦ := by rfl

/-- NN trial realization subset `U_NN ⊂ TransportInflowH1`. -/
def annSubspaceTransportInflowH1 (dims : List ℕ) : Set TransportInflowH1 :=
  {u | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ u = annToTransportInflowH1 Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceTransportInflowH1_iff (dims : List ℕ)
    (u : TransportInflowH1) :
    u ∈ annSubspaceTransportInflowH1 dims ↔
      ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1),
        Φ ∈ annParamsWithDims dims ∧ u = annToTransportInflowH1 Φ hΦ := by rfl

/-- NN realization subset of `UnitIntervalL2`. -/
def annSubspaceUnitIntervalL2 (dims : List ℕ) : Set UnitIntervalL2 :=
  {f | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ f = annToUnitIntervalL2 Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceUnitIntervalL2_iff (dims : List ℕ) (f : UnitIntervalL2) :
    f ∈ annSubspaceUnitIntervalL2 dims ↔
      ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1),
        Φ ∈ annParamsWithDims dims ∧ f = annToUnitIntervalL2 Φ hΦ := by rfl

/-- NN realization subset of `UnitSquareL2`. -/
def annSubspaceUnitSquareL2 (dims : List ℕ) : Set UnitSquareL2 :=
  {f | ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1),
    Φ ∈ annParamsWithDims dims ∧ f = annToUnitSquareL2 Φ hΦ}
@[simp, grind =] lemma mem_annSubspaceUnitSquareL2_iff (dims : List ℕ) (f : UnitSquareL2) :
    f ∈ annSubspaceUnitSquareL2 dims ↔
      ∃ (Φ : NeuralNetwork.ANN) (hΦ : Φ.inDim = 2 ∧ Φ.outDim = 1),
        Φ ∈ annParamsWithDims dims ∧ f = annToUnitSquareL2 Φ hΦ := by rfl

/-- Symmetry of `annSubspaceDirichletH10 dims` under negation. -/
theorem neg_mem_annSubspaceDirichletH10 {dims : List ℕ} {u : DirichletH10}
    (hu : u ∈ annSubspaceDirichletH10 dims) : -u ∈ annSubspaceDirichletH10 dims := by
  obtain ⟨Φ, hΦ, hdims, rfl⟩ := hu
  have hΦ' : (negLastANN Φ).inDim = 1 ∧ (negLastANN Φ).outDim = 1 := hΦ
  refine ⟨negLastANN Φ, hΦ', by simpa [mem_annParamsWithDims_iff, negLastANN_dims] using hdims, ?_⟩
  apply dirichletH10ValueL_injective; rw [map_neg]; apply Lp.ext
  rw [annToDirichletH10, annToDirichletH10]
  filter_upwards [Lp.coeFn_neg (dirichletH10ValueL _),
    dirichletH10ValueL_contDiffOnIcc_ae _ _ _ _,
    dirichletH10ValueL_contDiffOnIcc_ae _ _ _ _] with x hx1 hx2 hx3
  rw [hx1, Pi.neg_apply, hx2, hx3, annScalarRealize1D_negLastANN Real.tanh Φ hΦ hΦ' x]; ring


/-! #### Sequential D²RM Trial-to-Test Network Composition (`τ_NN ∘ u`) -/

/-- Pointwise 1D trial-to-test network evaluation `x ↦ Φ_τ(g(x))` composing a scalar `1 → 1`
network `Φ_τ` with a 1D trial function `g : ℝ → ℝ`. -/
def annTrialToTestEval1D (a : ℝ → ℝ) (Φτ : NeuralNetwork.ANN)
    (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  annScalarRealize1D a Φτ hΦτ (g x)

@[simp, grind =] lemma annTrialToTestEval1D_apply (a : ℝ → ℝ) (Φτ : NeuralNetwork.ANN)
    (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1) (g : ℝ → ℝ) (x : ℝ) :
    annTrialToTestEval1D a Φτ hΦτ g x = annScalarRealize1D a Φτ hΦτ (g x) := by rfl

/-- Smoothness (`ContDiffOn ℝ 1`) of `annTrialToTestEval1D Real.tanh` on `[0, 1]`. -/
theorem contDiffOn_annTrialToTestEval1D_tanh (Φτ : NeuralNetwork.ANN)
    (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    ContDiffOn ℝ 1 (annTrialToTestEval1D Real.tanh Φτ hΦτ g) (Icc 0 1) :=
  ((contDiff_annScalarRealize1D_tanh Φτ hΦτ).of_le le_top).comp_contDiffOn hg

/-- Pointwise 2D trial-to-test network evaluation `p ↦ Φ_τ(g(p))` composing a scalar `1 → 1`
network `Φ_τ` with a 2D trial function `g : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def annTrialToTestEval2D (a : ℝ → ℝ) (Φτ : NeuralNetwork.ANN)
    (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  annScalarRealize1D a Φτ hΦτ (g p)

@[simp, grind =] lemma annTrialToTestEval2D_apply (a : ℝ → ℝ) (Φτ : NeuralNetwork.ANN)
    (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    annTrialToTestEval2D a Φτ hΦτ g p = annScalarRealize1D a Φτ hΦτ (g p) := by rfl

/-- Continuity of `annTrialToTestEval2D Real.tanh` for continuous 2D trial functions. -/
theorem continuous_annTrialToTestEval2D_tanh (Φτ : NeuralNetwork.ANN)
    (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    Continuous (annTrialToTestEval2D Real.tanh Φτ hΦτ g) :=
  (contDiff_annScalarRealize1D_tanh Φτ hΦτ).continuous.comp hg

/-- Homogeneous Dirichlet test lift `x ↦ x (1 - x) Φ_τ(g(x))` in `DirichletH10` for a `C¹([0, 1])`
trial function `g` composed with a `Real.tanh` trial-to-test network `Φ_τ`. -/
def annComposeToDirichletH10 (Φτ : NeuralNetwork.ANN) (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1)) : DirichletH10 :=
  boundaryLiftAnsatzToDirichletH10 0 dirichletCutoff1D
    (annTrialToTestEval1D Real.tanh Φτ hΦτ g) contDiffOn_const
    ((contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn)
    (contDiffOn_annTrialToTestEval1D_tanh Φτ hΦτ hg) rfl rfl
    dirichletCutoff1D_zero dirichletCutoff1D_one

/-- Outflow-zero test lift `x ↦ (1 - x) Φ_τ(g(x))` in `RightZeroH1` for a boundary-free
`C¹([0, 1])` trial function `g` composed with a `Real.tanh` trial-to-test network `Φ_τ`. -/
def annComposeToRightZeroH1 (Φτ : NeuralNetwork.ANN) (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Icc 0 1)) : RightZeroH1 :=
  boundaryLiftAnsatzToRightZeroH1 0 rightZeroCutoff1D
    (annTrialToTestEval1D Real.tanh Φτ hΦτ g) contDiffOn_const
    ((contDiff_const.sub contDiff_id).contDiffOn)
    (contDiffOn_annTrialToTestEval1D_tanh Φτ hΦτ hg) rfl rightZeroCutoff1D_one

/-- Boundary-free 2D `L²` test realization `p ↦ Φ_τ(g(p))` in `UnitSquareL2` for a continuous 2D
trial function `g` composed with a `Real.tanh` trial-to-test network `Φ_τ`. -/
def annComposeToUnitSquareL2 (Φτ : NeuralNetwork.ANN) (hΦτ : Φτ.inDim = 1 ∧ Φτ.outDim = 1)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : Continuous g) : UnitSquareL2 :=
  (memLp_unitSquare_of_continuous (continuous_annTrialToTestEval2D_tanh Φτ hΦτ hg)).toLp
    (annTrialToTestEval2D Real.tanh Φτ hΦτ g)

end SobolevLifts

/-! ### 3. Table 1 Optimization Formulations (WANs, GDRM, D²RM) -/

section TableOne

section WANs

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalized WAN saddle functional `(B u - l)(v / ‖v‖)` guarded at `v = 0` to `0`. -/
def wanNormalizedJ (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) : ℝ :=
  @ite ℝ (v = 0) (Classical.propDecidable _) 0 (saddleJ b l u ((‖v‖)⁻¹ • v))
lemma wanNormalizedJ_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) :
    wanNormalizedJ b l u v =
      @ite ℝ (v = 0) (Classical.propDecidable _) 0 (saddleJ b l u ((‖v‖)⁻¹ • v)) := by rfl
@[simp, grind =] lemma wanNormalizedJ_zero (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    wanNormalizedJ b l u 0 = 0 := by classical simp [wanNormalizedJ_def]
lemma wanNormalizedJ_of_ne_zero (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U)
    {v : V} (hv : v ≠ 0) : wanNormalizedJ b l u v = (b u - l) ((‖v‖)⁻¹ • v) := by
  classical
  rw [wanNormalizedJ_def, ite_eq_right hv, saddleJ_def]
lemma wanNormalizedJ_neg (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) :
    wanNormalizedJ b l u (-v) = -wanNormalizedJ b l u v := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [wanNormalizedJ_of_ne_zero b l u (neg_ne_zero.mpr hv), wanNormalizedJ_of_ne_zero b l u hv,
      norm_neg, smul_neg, map_neg]
lemma wanNormalizedJ_eq_saddleJ_of_norm_eq_one (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (u : U) {v : V} (hv : ‖v‖ = 1) : wanNormalizedJ b l u v = saddleJ b l u v := by
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  rw [wanNormalizedJ_of_ne_zero b l u hv0, hv, inv_one, one_smul, saddleJ_def]

private lemma inv_norm_smul_mem_sphere {v : V} (hv : v ≠ 0) :
    (‖v‖)⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem abs_wanNormalizedJ_le_norm_residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (u : U) (v : V) : |wanNormalizedJ b l u v| ≤ ‖b u - l‖ := by
  by_cases hv : v = 0
  · subst hv; simp [norm_nonneg]
  · rw [wanNormalizedJ_of_ne_zero b l u hv]
    have hnorm : ‖(‖v‖)⁻¹ • v‖ = 1 := mem_sphere_zero_iff_norm.mp (inv_norm_smul_mem_sphere hv)
    calc |(b u - l) ((‖v‖)⁻¹ • v)| = ‖(b u - l) ((‖v‖)⁻¹ • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b u - l‖ * ‖(‖v‖)⁻¹ • v‖ := (b u - l).le_opNorm _
      _ = ‖b u - l‖ := by rw [hnorm, mul_one]

theorem wanNormalizedJ_le_norm_residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (u : U) (v : V) : wanNormalizedJ b l u v ≤ ‖b u - l‖ :=
  (le_abs_self _).trans (abs_wanNormalizedJ_le_norm_residual b l u v)

theorem bddAbove_wanNormalizedJ_image (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (u : U) (S : Set V) : BddAbove (wanNormalizedJ b l u '' S) :=
  ⟨‖b u - l‖, by rintro _ ⟨v, _, rfl⟩; exact wanNormalizedJ_le_norm_residual b l u v⟩

theorem sSup_wanNormalizedJ_le_norm_residual (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (u : U) (S : Set V) : sSup (wanNormalizedJ b l u '' S) ≤ ‖b u - l‖ := by
  by_cases hne : (wanNormalizedJ b l u '' S).Nonempty
  · exact csSup_le hne (by rintro _ ⟨v, _, rfl⟩; exact wanNormalizedJ_le_norm_residual b l u v)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact norm_nonneg _

/-- WAN test-supremum comparison over `V_NN \ {0}`:
`sSup (wanNormalizedJ b l u '' (V_NN \ {0})) ≤ sSup (saddleJ b l u '' Metric.sphere 0 1) =
‖b u - l‖`. -/
theorem sSup_wanNormalizedJ_le_sSup_sphere [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (u : U) (V_NN : Set V) :
    sSup (wanNormalizedJ b l u '' (V_NN \ {0})) ≤ sSup (saddleJ b l u '' Metric.sphere 0 1) ∧
      sSup (saddleJ b l u '' Metric.sphere 0 1) = ‖b u - l‖ :=
  ⟨(sSup_sphere_saddleJ b l u).symm ▸ sSup_wanNormalizedJ_le_norm_residual b l u (V_NN \ {0}),
    sSup_sphere_saddleJ b l u⟩

end WANs

section WANAndRitzHilbert

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- For symmetric `V_NN` (`v ∈ V_NN → -v ∈ V_NN`), `u* = pgSolution b hγ hnd l` minimizes the WAN
supremum objective over `U_NN`. -/
theorem isMinOn_wanNormalizedJ_of_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (U_NN : Set U) {V_NN : Set V} (hsym : ∀ v ∈ V_NN, -v ∈ V_NN) :
    IsMinOn (fun u : U ↦ sSup (wanNormalizedJ b l u '' (V_NN \ {0}))) U_NN
      (pgSolution b hγ hnd l) := by
  intro u _
  have hstar_le : sSup (wanNormalizedJ b l (pgSolution b hγ hnd l) '' (V_NN \ {0})) ≤ 0 := by
    simpa [norm_residual_pgSolution_eq_zero] using
      sSup_wanNormalizedJ_le_norm_residual b l (pgSolution b hγ hnd l) (V_NN \ {0})
  have hnonneg : ∀ w : U, 0 ≤ sSup (wanNormalizedJ b l w '' (V_NN \ {0})) := fun w ↦ by
    by_cases hne : (V_NN \ {0}).Nonempty
    · obtain ⟨v, hv⟩ := hne; have hnv : -v ∈ V_NN \ {0} := ⟨hsym v hv.1, neg_ne_zero.mpr hv.2⟩
      have hbdd := bddAbove_wanNormalizedJ_image b l w (V_NN \ {0})
      have h1 := le_csSup hbdd ⟨v, hv, rfl⟩; have h2 := le_csSup hbdd ⟨-v, hnv, rfl⟩
      rw [wanNormalizedJ_neg] at h2; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  exact hstar_le.trans (hnonneg u)

/-- **GDRM error–residual control**: `‖u - u*‖ ≤ √(2 (F_T(u) - F_T(u*))) / γ`. -/
theorem norm_sub_pgSolution_le_sqrt_genRitzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (u : U) : ‖u - pgSolution b hγ hnd l‖ ≤ Real.sqrt (2 * (genRitzFunctional b l u -
      genRitzFunctional b l (pgSolution b hγ hnd l))) / γ := by
  have henergy := genRitzFunctional_sub_pgSolution b hγ hnd l u
  have hsqrt : Real.sqrt (2 * (genRitzFunctional b l u -
      genRitzFunctional b l (pgSolution b hγ hnd l))) = ‖b u - l‖ := by
    rw [henergy, show 2 * ((1 / 2 : ℝ) * ‖b u - l‖ ^ 2) = ‖b u - l‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt, div_eq_inv_mul, ← one_div]
  exact norm_sub_le_inv_mul_norm_residual hγ (apply_pgSolution b hγ hnd l) u

/-- **GDRM Céa-type quasi-optimality on `U_NN`**: if `uNN` minimizes `genRitzFunctional b l` on
`U_NN` and `∀ w, ‖b w‖ ≤ M * ‖w‖`, then `‖uNN - u*‖ ≤ (M / γ) * ‖w - u*‖` for all `w ∈ U_NN`. -/
theorem gdrm_quasi_optimality (b : U →L[ℝ] V →L[ℝ] ℝ) {γ M : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (hupper : ∀ w : U, ‖b w‖ ≤ M * ‖w‖) (l : StrongDual ℝ V)
    {U_NN : Set U} {uNN : U} (hmin : IsMinOn (genRitzFunctional b l) U_NN uNN)
    {w : U} (hw : w ∈ U_NN) :
    ‖uNN - pgSolution b hγ hnd l‖ ≤ (M / γ) * ‖w - pgSolution b hγ hnd l‖ := by
  have hle : genRitzFunctional b l uNN ≤ genRitzFunctional b l w := hmin hw
  have h1 := genRitzFunctional_sub_pgSolution b hγ hnd l uNN
  have h2 := genRitzFunctional_sub_pgSolution b hγ hnd l w
  have hres : ‖b uNN - l‖ ≤ ‖b w - l‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hbw : ‖b w - l‖ ≤ M * ‖w - pgSolution b hγ hnd l‖ := by
    rw [show b w - l = b (w - pgSolution b hγ hnd l) by rw [map_sub, apply_pgSolution]]
    exact hupper _
  calc ‖uNN - pgSolution b hγ hnd l‖
      ≤ (1 / γ) * ‖b uNN - l‖ :=
        norm_sub_le_inv_mul_norm_residual hγ (apply_pgSolution b hγ hnd l) uNN
    _ ≤ (1 / γ) * ‖b w - l‖ := mul_le_mul_of_nonneg_left hres (one_div_nonneg.mpr hγ.pos.le)
    _ ≤ (1 / γ) * (M * ‖w - pgSolution b hγ hnd l‖) :=
        mul_le_mul_of_nonneg_left hbw (one_div_nonneg.mpr hγ.pos.le)
    _ = (M / γ) * ‖w - pgSolution b hγ hnd l‖ := by ring

end WANAndRitzHilbert

section DoubleRitzPerturbation

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **D²RM exact perturbation identity**:
`F_τ(u) - F_T(u) = (1 / 2) * ‖τ u - T u‖ ^ 2 + ⟪T u - R_V⁻¹ l, τ u - T u⟫`. -/
theorem ritzFunctional_sub_genRitzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (τ : U → V) (u : U) : ritzFunctional l (τ u) - genRitzFunctional b l u =
      (1 / 2 : ℝ) * ‖τ u - trialToTest b u‖ ^ 2 +
        ⟪trialToTest b u - (rieszOp V).symm l, τ u - trialToTest b u⟫_ℝ := by
  let r : V := (rieszOp V).symm l; let Tu : V := trialToTest b u
  have h1 := ritzFunctional_sub_rieszOp_symm l (τ u)
  have h2 := ritzFunctional_sub_rieszOp_symm l Tu
  have hnorm : ‖τ u - r‖ ^ 2 = ‖Tu - r‖ ^ 2 + 2 * ⟪Tu - r, τ u - Tu⟫_ℝ + ‖τ u - Tu‖ ^ 2 := by
    rw [show τ u - r = (Tu - r) + (τ u - Tu) by abel, norm_add_sq_real]
  rw [genRitzFunctional_def]
  change ritzFunctional l (τ u) - ritzFunctional l Tu =
    (1 / 2 : ℝ) * ‖τ u - Tu‖ ^ 2 + ⟪Tu - r, τ u - Tu⟫_ℝ
  linarith

theorem norm_trialToTest_sub_rieszOp_symm_eq (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (u : U) : ‖trialToTest b u - (rieszOp V).symm l‖ = ‖b u - l‖ := by
  rw [trialToTest_apply, ← map_sub, norm_rieszOp_symm]

/-- **D²RM explicit two-term a posteriori bound** on `|F_τ(u) - F_T(u)|`. -/
theorem abs_ritzFunctional_sub_genRitzFunctional_le (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (τ : U → V) (u : U) : |ritzFunctional l (τ u) - genRitzFunctional b l u| ≤
      (innerRitzFunctional b u (τ u) - innerRitzFunctional b u (trialToTest b u)) +
        ‖b u - l‖ * Real.sqrt (2 * (innerRitzFunctional b u (τ u) -
          innerRitzFunctional b u (trialToTest b u))) := by
  have hgap := innerRitzFunctional_sub_trialToTest b u (τ u)
  have hsqrt : ‖τ u - trialToTest b u‖ = Real.sqrt (2 * (innerRitzFunctional b u (τ u) -
      innerRitzFunctional b u (trialToTest b u))) := by
    rw [hgap, show 2 * ((1 / 2 : ℝ) * ‖τ u - trialToTest b u‖ ^ 2) =
      ‖τ u - trialToTest b u‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
  rw [ritzFunctional_sub_genRitzFunctional, ← hgap]
  have hcs : |⟪trialToTest b u - (rieszOp V).symm l, τ u - trialToTest b u⟫_ℝ| ≤
      ‖b u - l‖ * Real.sqrt (2 * (innerRitzFunctional b u (τ u) -
        innerRitzFunctional b u (trialToTest b u))) := by
    rw [← norm_trialToTest_sub_rieszOp_symm_eq b l u, ← hsqrt]; exact abs_real_inner_le_norm _ _
  have hgn : 0 ≤ innerRitzFunctional b u (τ u) - innerRitzFunctional b u (trialToTest b u) := by
    rw [hgap]; positivity
  calc |(innerRitzFunctional b u (τ u) - innerRitzFunctional b u (trialToTest b u)) +
          ⟪trialToTest b u - (rieszOp V).symm l, τ u - trialToTest b u⟫_ℝ|
      ≤ |innerRitzFunctional b u (τ u) - innerRitzFunctional b u (trialToTest b u)| +
          |⟪trialToTest b u - (rieszOp V).symm l, τ u - trialToTest b u⟫_ℝ| := abs_add_le _ _
    _ ≤ (innerRitzFunctional b u (τ u) - innerRitzFunctional b u (trialToTest b u)) +
          ‖b u - l‖ * Real.sqrt (2 * (innerRitzFunctional b u (τ u) -
            innerRitzFunctional b u (trialToTest b u))) := by rw [abs_of_nonneg hgn]; linarith

end DoubleRitzPerturbation

section DoubleRitzHilbertBound

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **D²RM residual bound**:
`‖b u - l‖ ≤ √(2 (F_τ(u) - F_T(u*))) + √(2 (L_u(τ u) - L_u(T u)))`. -/
theorem norm_residual_le_sqrt_doubleRitz (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (τ : U → V) (u : U) : ‖b u - l‖ ≤
      Real.sqrt (2 * (ritzFunctional l (τ u) - genRitzFunctional b l (pgSolution b hγ hnd l))) +
      Real.sqrt (2 * (innerRitzFunctional b u (τ u) -
        innerRitzFunctional b u (trialToTest b u))) := by
  have houter : 2 * (ritzFunctional l (τ u) - genRitzFunctional b l (pgSolution b hγ hnd l)) =
      ‖τ u - (rieszOp V).symm l‖ ^ 2 := by
    rw [genRitzFunctional_pgSolution, ritzFunctional_sub_rieszOp_symm]; ring
  have hinner := innerRitzFunctional_sub_trialToTest b u (τ u)
  rw [houter, Real.sqrt_sq (norm_nonneg _), hinner,
    show 2 * ((1 / 2 : ℝ) * ‖τ u - trialToTest b u‖ ^ 2) = ‖τ u - trialToTest b u‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _), ← norm_trialToTest_sub_rieszOp_symm_eq b l u]
  calc ‖trialToTest b u - (rieszOp V).symm l‖
      = ‖(trialToTest b u - τ u) + (τ u - (rieszOp V).symm l)‖ := by abel_nf
    _ ≤ ‖trialToTest b u - τ u‖ + ‖τ u - (rieszOp V).symm l‖ := norm_add_le _ _
    _ = ‖τ u - (rieszOp V).symm l‖ + ‖τ u - trialToTest b u‖ := by
        rw [norm_sub_rev (trialToTest b u) (τ u), add_comm]

/-- **D²RM trial error bound**:
`‖u - u*‖ ≤ (√(2 (F_τ(u) - F_T(u*))) + √(2 (L_u(τ u) - L_u(T u)))) / γ`. -/
theorem norm_sub_pgSolution_le_sqrt_doubleRitz (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (τ : U → V) (u : U) : ‖u - pgSolution b hγ hnd l‖ ≤
      (Real.sqrt (2 * (ritzFunctional l (τ u) - genRitzFunctional b l (pgSolution b hγ hnd l))) +
      Real.sqrt (2 * (innerRitzFunctional b u (τ u) -
        innerRitzFunctional b u (trialToTest b u)))) / γ := by
  rw [div_eq_inv_mul, ← one_div]
  exact (norm_sub_le_inv_mul_norm_residual hγ (apply_pgSolution b hγ hnd l) u).trans
    (mul_le_mul_of_nonneg_left (norm_residual_le_sqrt_doubleRitz b hγ hnd l τ u)
      (one_div_nonneg.mpr hγ.pos.le))

end DoubleRitzHilbertBound

end TableOne


end Papers.arxiv_2211_03627

end
