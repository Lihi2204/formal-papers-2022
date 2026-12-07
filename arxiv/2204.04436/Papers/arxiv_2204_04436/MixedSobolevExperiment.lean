module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.MixedSobolevHyperbolicCross

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mixed Sobolev Tensor Embeddings and 5D Numerical Experiment (`Subsection 4.5`)

This module formalizes the tensor embedding `(Fin d → SobolevH2Unit) → SobolevH2MixUnit d`, the
tensorized B-spline cutout `b2CutTensor`, the complex `L₂((0, 1)^d)` bounded orthonormal system
`etaH2MixUnit`, the uniform BOS specialization of Theorem 1.1 on `(0, 1)^d`,
and the 5-dimensional numerical experiment guarantee from Subsection 4.5 of Felix Bartel,
*Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
(`arXiv:2204.04436v3`, lines 1017–1085), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.sobolevH2MixTensor`,
  `Papers.arxiv_2204_04436.sobolevH2MixToL2_tensor`,
  `Papers.arxiv_2204_04436.norm_sq_sobolevH2MixTensor`: tensor product of `H²(0, 1)` functions
  into `H²_mix((0, 1)^d)` with multiplicative squared Sobolev norm.
* `Papers.arxiv_2204_04436.b2CutTensor`,
  `Papers.arxiv_2204_04436.b2CutTensorSobolev`,
  `Papers.arxiv_2204_04436.b2CutTensorComplexLp`,
  `Papers.arxiv_2204_04436.b2CutTensor_five_oscillation`: tensorized B-spline cutout `∏ B₂^cut`
  in `H²_mix((0, 1)^d)` and `L_∞((0, 1)^d)`, with 5D oscillation `7775 / 32768`.
* `Papers.arxiv_2204_04436.etaH2MixUnit`,
  `Papers.arxiv_2204_04436.etaH2MixComplexLp`,
  `Papers.arxiv_2204_04436.christoffel_etaH2MixUnit_le`: complex `[0, 1]^d`-supported `H²_mix`
  bounded orthonormal system with `N(V_m, x) ≤ 6^d * m`.
* `Papers.arxiv_2204_04436.mixedH2_weightedLS_L2_error_noisy`,
  `Papers.arxiv_2204_04436.experiment_d5_b2CutTensor_noisy_L2_bound`,
  `Papers.arxiv_2204_04436.experiment_d5_nonvacuous`: uniform BOS `L₂` error guarantee for
  `H²_mix`, the 5D experiment bound at `n = 1,000,000` and `t = 6` (`prob > 0.99`), and its
  joint satisfiability witness.

## Source correspondence

* `paper_expand.tex`: Subsection 4.5 (lines 1017–1085).

## Formalization Notes

* Line 1025: the oscillation of `∏_{j=1}^5 B₂^cut(x_j)` on `[0, 1]^5` is `7775 / 32768`, not `5/8`.
* Lines 1030 and 1032: `N(V_m) / m ≤ 6⁵` (not `6`), and `10 · 6⁵ m (log m + 6) > 10⁶` for `m ≥ 2`.
* Lines 1043–1044: the leading discretization term writes `14 (1 + √(6 N(V_m) / n))² e_{L₂}²`
  via the flawed Remark 3.3 bound; `experiment_d5_b2CutTensor_noisy_L2_bound` proves the sound
  `bestL2Error + √(6 / n) * bestL2LInfError` bound.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Distributions ENNReal InnerProductSpace Real

local instance instFactOneLeTwoENNRealMixExp : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance instIsProbabilityMeasureUnitIntervalMixExp :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

/-! ### Section 1: Tensor Embedding `(Fin d → SobolevH2Unit) → SobolevH2MixUnit d` -/

section TensorEmbedding

private lemma unitIntervalMeasure_eq_restrict_exp :
    unitIntervalMeasure = (volume : Measure ℝ).restrict (unitOpenInterval : Set ℝ) := by
  rw [unitIntervalMeasure_def, unitOpenInterval_coe]

private lemma funSplitAt_symm_eq_add_smul {d : ℕ} (j : Fin d)
    (xhat : {i : Fin d // i ≠ j} → ℝ) (y : ℝ) :
    (Homeomorph.funSplitAt ℝ j).symm (y, xhat) =
      (Homeomorph.funSplitAt ℝ j).symm (0, xhat) + y • Pi.single j (1 : ℝ) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Homeomorph.funSplitAt_symm_apply]
  split_ifs with h <;> simp [h]

private lemma sliceTest1D_tsupport_subset {d : ℕ} (j : Fin d) (φ : 𝓓(unitOpenCube d, ℝ))
    (xhat : {i : Fin d // i ≠ j} → ℝ) :
    tsupport (fun y : ℝ ↦
        (φ : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat))) ⊆
      (fun x : Fin d → ℝ ↦ x j) '' tsupport (φ : (Fin d → ℝ) → ℝ) := by
  have hKc : IsCompact ((fun x : Fin d → ℝ ↦ x j) '' tsupport (φ : (Fin d → ℝ) → ℝ)) :=
    φ.hasCompactSupport.isCompact.image (continuous_apply j)
  refine closure_minimal (fun y hy ↦ ?_) hKc.isClosed
  by_contra hny
  refine hy (image_eq_zero_of_notMem_tsupport fun hm ↦ hny ?_)
  exact ⟨(Homeomorph.funSplitAt ℝ j).symm (y, xhat), hm, by
    simp [Homeomorph.funSplitAt_symm_apply]⟩

private noncomputable def sliceTest1D {d : ℕ} (j : Fin d) (φ : 𝓓(unitOpenCube d, ℝ))
    (xhat : {i : Fin d // i ≠ j} → ℝ) : 𝓓(unitOpenInterval, ℝ) where
  toFun y := (φ : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat))
  contDiff' := by
    have hfun : (fun y : ℝ ↦ (φ : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat))) =
        fun y : ℝ ↦
          (φ : (Fin d → ℝ) → ℝ)
            ((Homeomorph.funSplitAt ℝ j).symm (0, xhat) + y • Pi.single j (1 : ℝ)) :=
      funext (fun y ↦ congrArg (φ : (Fin d → ℝ) → ℝ) (funSplitAt_symm_eq_add_smul j xhat y))
    rw [hfun]
    exact φ.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  hasCompactSupport' :=
    (φ.hasCompactSupport.isCompact.image (continuous_apply j)).of_isClosed_subset
      (isClosed_tsupport _) (sliceTest1D_tsupport_subset j φ xhat)
  tsupport_subset' := (sliceTest1D_tsupport_subset j φ xhat).trans fun _ ⟨x, hx, hxe⟩ ↦
    hxe ▸ (unitOpenInterval_coe ▸ (unitOpenCube_coe d ▸ φ.tsupport_subset hx) j trivial)

private lemma sliceTest1D_apply {d : ℕ} (j : Fin d) (φ : 𝓓(unitOpenCube d, ℝ))
    (xhat : {i : Fin d // i ≠ j} → ℝ) (y : ℝ) :
    (sliceTest1D j φ xhat : ℝ → ℝ) y =
      (φ : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) := by rfl

private lemma sliceTest1D_deriv_apply {d : ℕ} (j : Fin d) (φ : 𝓓(unitOpenCube d, ℝ))
    (xhat : {i : Fin d // i ≠ j} → ℝ) (y : ℝ) :
    lineDeriv ℝ (sliceTest1D j φ xhat : ℝ → ℝ) y (1 : ℝ) =
      (sliceTest1D j (TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ) xhat : ℝ → ℝ) y := by
  let x₀ : Fin d → ℝ := (Homeomorph.funSplitAt ℝ j).symm (0, xhat)
  let φ' : 𝓓(unitOpenCube d, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ
  have hfun : (sliceTest1D j φ xhat : ℝ → ℝ) =
      fun t : ℝ ↦ (φ : (Fin d → ℝ) → ℝ) (x₀ + t • Pi.single j (1 : ℝ)) :=
    funext fun t ↦ by rw [sliceTest1D_apply, funSplitAt_symm_eq_add_smul j xhat t]
  have hd := φ.contDiff.differentiable (by simp) (x₀ + y • Pi.single j (1 : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) y := by
    simpa only [one_smul] using ((hasDerivAt_id' y).smul_const (Pi.single j (1 : ℝ))).const_add x₀
  have hda : HasDerivAt (sliceTest1D j φ xhat : ℝ → ℝ)
      (lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ)
        ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) (Pi.single j 1)) y := by
    rw [hfun, funSplitAt_symm_eq_add_smul j xhat y, hd.lineDeriv_eq_fderiv]
    exact hd.hasFDerivAt.comp_hasDerivAt y hline
  rw [TauCeti.lineDeriv_one, hda.deriv, sliceTest1D_apply]
  exact (TestFunction.lineDerivCLM_apply_of_le le_top).symm

private lemma integral_test1D_eq_unitInterval (ψ : 𝓓(unitOpenInterval, ℝ))
    (w : Lp ℝ 2 unitIntervalMeasure) :
    (∫ y : ℝ, (ψ : ℝ → ℝ) y * (w : ℝ → ℝ) y) =
      ∫ y : ℝ, (ψ : ℝ → ℝ) y * (w : ℝ → ℝ) y ∂unitIntervalMeasure := by
  rw [congrArg (fun ν ↦ ∫ y : ℝ, (ψ : ℝ → ℝ) y * (w : ℝ → ℝ) y ∂ν)
    unitIntervalMeasure_eq_restrict_exp]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h)]

private lemma integral_testCube_prod_L2piMul {d : ℕ} (j : Fin d) (φd : 𝓓(unitOpenCube d, ℝ))
    (F : Fin d → Lp ℝ 2 unitIntervalMeasure) :
    (∫ x, (φd : (Fin d → ℝ) → ℝ) x * (TauCeti.L2piMul F : (Fin d → ℝ) → ℝ) x) =
      ∫ xhat : {i : Fin d // i ≠ j} → ℝ,
        (∫ y : ℝ, (φd : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) *
          (F j : ℝ → ℝ) y ∂unitIntervalMeasure) *
          (∏ i : {i : Fin d // i ≠ j}, (F i.1 : ℝ → ℝ) (xhat i)) ∂(unitCubeMeasureHat j) := by
  let e := (Homeomorph.funSplitAt ℝ j).toMeasurableEquiv
  let prodFn : (Fin d → ℝ) → ℝ := fun x ↦ ∏ i : Fin d, (F i : ℝ → ℝ) (x i)
  let G : (Fin d → ℝ) → ℝ := fun x ↦ (φd : (Fin d → ℝ) → ℝ) x * prodFn x
  have hw : (TauCeti.L2piMul F : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d] prodFn :=
    coeFn_L2piMul_prod F (fun i y ↦ (F i : ℝ → ℝ) y) fun _ ↦ Filter.EventuallyEq.rfl
  have h_restr : (∫ x, (φd : (Fin d → ℝ) → ℝ) x * (TauCeti.L2piMul F : (Fin d → ℝ) → ℝ) x) =
      ∫ x, G x ∂unitCubeMeasure d := by
    rw [show (∫ x, (φd : _ → ℝ) x * (TauCeti.L2piMul F : _ → ℝ) x) =
        ∫ x in (unitOpenCube d : Set _), (φd : _ → ℝ) x * (TauCeti.L2piMul F : _ → ℝ) x from
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φd.tsupport_subset h)]).symm,
      ← unitCubeMeasure_eq_restrict]
    exact integral_congr_ae (hw.mono fun x hx ↦ by simp [G, hx])
  obtain ⟨M₀, hM₀⟩ := φd.continuous.norm.bddAbove_range_of_hasCompactSupport
    φd.hasCompactSupport.norm
  have hG_int : Integrable (G ∘ e.symm) (unitIntervalMeasure.prod (unitCubeMeasureHat j)) :=
    ((measurePreserving_funSplitAt j).symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      ((((Lp.memLp (TauCeti.L2piMul F)).integrable (by norm_num)).bdd_mul
        φd.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ (hM₀ ⟨x, rfl⟩).trans (le_max_left _ 0))).congr
        (hw.mono fun x hx ↦ by simp [G, hx]))
  rw [h_restr, ← (measurePreserving_funSplitAt j).symm.integral_comp' G]
  dsimp only [Function.comp_def] at hG_int ⊢
  rw [integral_prod_symm _ hG_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xhat ↦ ?_)
  dsimp only; rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpe : (∏ i : {i : Fin d // i ≠ j}, (F i.1 : ℝ → ℝ) (xhat i)) =
      ∏ i ∈ Finset.univ.erase j, (F i : ℝ → ℝ) (e.symm (y, xhat) i) :=
    Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩,
        Finset.mem_univ _, rfl⟩) fun i _ ↦ by simp [e, Homeomorph.funSplitAt_symm_apply, i.2]
  dsimp only [G, prodFn]
  change (φd : _ → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) * _ = _
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (F i : ℝ → ℝ) (e.symm (y, xhat) i))
      (Finset.mem_univ j),
    show e.symm (y, xhat) j = y by simp [e, Homeomorph.funSplitAt_symm_apply], ← hpe]
  ring

private noncomputable def sobolevH2MixTensorCoord (d : ℕ) (u : Fin d → SobolevH2Unit)
    (α : Fin d → Bool) : Lp ℝ 2 (unitCubeMeasure d) :=
  TauCeti.L2piMul fun j : Fin d ↦ if α j then sobolevH2Deriv2L2 (u j) else sobolevH2ToL2 (u j)

private lemma sobolevH2MixTensorCoord_mem {d : ℕ} (u : Fin d → SobolevH2Unit)
    (α : Fin d → Bool) (j : Fin d) (hj : α j = false) (φ : 𝓓(unitOpenCube d, ℝ)) :
    (∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1))
        x (Pi.single j 1) * (sobolevH2MixTensorCoord d u α : (Fin d → ℝ) → ℝ) x) =
      ∫ x, (φ : (Fin d → ℝ) → ℝ) x *
        (sobolevH2MixTensorCoord d u (Function.update α j true) : (Fin d → ℝ) → ℝ) x := by
  let φ' : 𝓓(unitOpenCube d, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ
  let φ'' : 𝓓(unitOpenCube d, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ'
  have hφ'' (x : Fin d → ℝ) :
      (φ'' : (Fin d → ℝ) → ℝ) x =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1)) x
          (Pi.single j 1) := by
    change (TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ' : _ → ℝ) x = _
    rw [TestFunction.lineDerivCLM_apply_of_le le_top]
    congr 1; funext y
    exact TestFunction.lineDerivCLM_apply_of_le le_top
  simp_rw [← hφ'']
  let F₁ : Fin d → Lp ℝ 2 unitIntervalMeasure := fun i ↦
    if α i then sobolevH2Deriv2L2 (u i) else sobolevH2ToL2 (u i)
  let F₂ : Fin d → Lp ℝ 2 unitIntervalMeasure := fun i ↦
    if Function.update α j true i then sobolevH2Deriv2L2 (u i) else sobolevH2ToL2 (u i)
  change (∫ x, (φ'' : (Fin d → ℝ) → ℝ) x * (TauCeti.L2piMul F₁ : (Fin d → ℝ) → ℝ) x) =
    ∫ x, (φ : (Fin d → ℝ) → ℝ) x * (TauCeti.L2piMul F₂ : (Fin d → ℝ) → ℝ) x
  rw [integral_testCube_prod_L2piMul j φ'' F₁, integral_testCube_prod_L2piMul j φ F₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xhat ↦ ?_)
  dsimp only
  have hother :
      (∏ i : {i : Fin d // i ≠ j}, (F₁ i.1 : ℝ → ℝ) (xhat i)) =
        ∏ i : {i : Fin d // i ≠ j}, (F₂ i.1 : ℝ → ℝ) (xhat i) :=
    Finset.prod_congr rfl fun i _ ↦ by dsimp [F₁, F₂]; rw [Function.update_of_ne i.2]
  have h1d :
      (∫ y : ℝ, (φ'' : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) *
          (F₁ j : ℝ → ℝ) y ∂unitIntervalMeasure) =
        ∫ y : ℝ, (φ : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) *
          (F₂ j : ℝ → ℝ) y ∂unitIntervalMeasure := by
    dsimp [F₁, F₂]
    simp only [hj, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    let φ₁ : 𝓓(unitOpenInterval, ℝ) := sliceTest1D j φ xhat
    let φ₁' : 𝓓(unitOpenInterval, ℝ) := sliceTest1D j φ' xhat
    let φ₁'' : 𝓓(unitOpenInterval, ℝ) := sliceTest1D j φ'' xhat
    obtain ⟨hw1, hw2⟩ := sobolevH2Deriv1L2_spec (u j)
    have hibp1 := hw1.integral_lineDeriv_smul_eq_neg_integral_smul φ₁'
    have hibp2 := hw2.integral_lineDeriv_smul_eq_neg_integral_smul φ₁
    have hs1 : ∀ y : ℝ, lineDeriv ℝ (φ₁' : ℝ → ℝ) y 1 = (φ₁'' : ℝ → ℝ) y :=
      fun y ↦ sliceTest1D_deriv_apply j φ' xhat y
    have hs2 : ∀ y : ℝ, lineDeriv ℝ (φ₁ : ℝ → ℝ) y 1 = (φ₁' : ℝ → ℝ) y :=
      fun y ↦ sliceTest1D_deriv_apply j φ xhat y
    simp only [smul_eq_mul, hs1] at hibp1
    simp only [smul_eq_mul, hs2] at hibp2
    change (∫ y : ℝ, (φ₁'' : ℝ → ℝ) y * (sobolevH2ToL2 (u j) : ℝ → ℝ) y ∂unitIntervalMeasure) =
      ∫ y : ℝ, (φ₁ : ℝ → ℝ) y * (sobolevH2Deriv2L2 (u j) : ℝ → ℝ) y ∂unitIntervalMeasure
    rw [← integral_test1D_eq_unitInterval φ₁'' (sobolevH2ToL2 (u j)),
      ← integral_test1D_eq_unitInterval φ₁ (sobolevH2Deriv2L2 (u j))]
    linarith [hibp1, hibp2]
  rw [h1d, hother]

/-- Tensor product `(u_1, ..., u_d) ↦ ∏ j, u_j` from `(Fin d → H²(0, 1))` to
`H²_mix((0, 1)^d)`. -/
noncomputable def sobolevH2MixTensor (d : ℕ) (u : Fin d → SobolevH2Unit) : SobolevH2MixUnit d :=
  ⟨WithLp.toLp 2 (sobolevH2MixTensorCoord d u),
    (mem_sobolevH2MixSubmodule_iff _).mpr fun α j hj φ ↦
      sobolevH2MixTensorCoord_mem u α j hj φ⟩

@[simp]
theorem sobolevH2MixTensor_apply (d : ℕ) (u : Fin d → SobolevH2Unit) (α : Fin d → Bool) :
    (sobolevH2MixTensor d u).1 α =
      TauCeti.L2piMul fun j : Fin d ↦
        if α j then sobolevH2Deriv2L2 (u j) else sobolevH2ToL2 (u j) := by rfl

theorem sobolevH2MixToL2_tensor (d : ℕ) (u : Fin d → SobolevH2Unit) :
    sobolevH2MixToL2 d (sobolevH2MixTensor d u) =
      TauCeti.L2piMul fun j : Fin d ↦ sobolevH2ToL2 (u j) := by
  rw [sobolevH2MixToL2_apply, sobolevH2MixTensor_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

theorem norm_sq_sobolevH2MixTensor (d : ℕ) (u : Fin d → SobolevH2Unit) :
    ‖sobolevH2MixTensor d u‖ ^ 2 = ∏ j : Fin d, ‖u j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sobolevH2MixUnit_inner_eq]
  have hterm (α : Fin d → Bool) :
      ⟪(sobolevH2MixTensor d u).1 α, (sobolevH2MixTensor d u).1 α⟫_ℝ =
        ∏ j : Fin d,
          ‖if α j then sobolevH2Deriv2L2 (u j) else sobolevH2ToL2 (u j)‖ ^ 2 := by
    let F : Fin d → Lp ℝ 2 unitIntervalMeasure := fun j ↦
      if α j then sobolevH2Deriv2L2 (u j) else sobolevH2ToL2 (u j)
    rw [real_inner_self_eq_norm_sq]
    change ‖TauCeti.L2piMul F‖ ^ 2 = ∏ j : Fin d, ‖F j‖ ^ 2
    rw [TauCeti.norm_L2piMul, Finset.prod_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (j : Fin d) (b : Bool) ↦
    ‖if b then sobolevH2Deriv2L2 (u j) else sobolevH2ToL2 (u j)‖ ^ 2]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [add_comm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← sobolevH2Unit_inner_eq, real_inner_self_eq_norm_sq]

end TensorEmbedding

/-! ### Section 2: Tensorized `B₂^cut` and Complex `H²_mix` Bounded Orthonormal System -/

section TensorBasisAndB2Cut

/-- Tensorized quadratic B-spline cutout `∏ j, B₂^cut(x j)` on `ℝ^d`. -/
noncomputable def b2CutTensor (d : ℕ) (x : Fin d → ℝ) : ℝ := ∏ j : Fin d, b2Cut (x j)

theorem b2CutTensor_def (d : ℕ) (x : Fin d → ℝ) :
    b2CutTensor d x = ∏ j : Fin d, b2Cut (x j) := by rfl

@[simp]
theorem b2CutTensor_apply (d : ℕ) (x : Fin d → ℝ) :
    b2CutTensor d x = ∏ j : Fin d, b2Cut (x j) := by rfl

theorem b2CutTensor_continuous (d : ℕ) : Continuous (b2CutTensor d) := by
  unfold b2CutTensor
  suffices h : ∀ s : Finset (Fin d), Continuous (fun x : Fin d → ℝ ↦ ∏ j ∈ s, b2Cut (x j)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (b2Cut_continuous.comp (continuous_apply j)).mul ih

theorem b2CutTensor_bounds_on_cube (d : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    (1 / 8 : ℝ) ^ d ≤ b2CutTensor d x ∧ b2CutTensor d x ≤ (3 / 4 : ℝ) ^ d := by
  have hlo : (∏ _ : Fin d, (1 / 8 : ℝ)) ≤ b2CutTensor d x := Finset.prod_le_prod₀
    (fun _ _ ↦ by norm_num) fun j _ ↦ (b2Cut_bounds_on_Icc (hx j (Set.mem_univ j))).1
  have hhi : b2CutTensor d x ≤ ∏ _ : Fin d, (3 / 4 : ℝ) := Finset.prod_le_prod₀
    (fun j _ ↦ by linarith [(b2Cut_bounds_on_Icc (hx j (Set.mem_univ j))).1])
    fun j _ ↦ (b2Cut_bounds_on_Icc (hx j (Set.mem_univ j))).2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem b2CutTensor_five_oscillation :
    let K : Set (Fin 5 → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)
    sSup (b2CutTensor 5 '' K) - sInf (b2CutTensor 5 '' K) = 7775 / 32768 := by
  intro K
  have h0_mem : (0 : Fin 5 → ℝ) ∈ K := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have h1_mem : (fun _ : Fin 5 ↦ (1 : ℝ)) ∈ K := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hne : (b2CutTensor 5 '' K).Nonempty := ⟨b2CutTensor 5 0, 0, h0_mem, rfl⟩
  have hsup : sSup (b2CutTensor 5 '' K) = (3 / 4 : ℝ) ^ 5 := le_antisymm
    (csSup_le hne fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (b2CutTensor_bounds_on_cube 5 hx).2)
    (le_csSup ⟨(3 / 4 : ℝ) ^ 5, fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (b2CutTensor_bounds_on_cube 5 hx).2⟩
      ⟨0, h0_mem, by
        simp only [b2CutTensor_apply, Pi.zero_apply, b2Cut_zero, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]⟩)
  have hinf : sInf (b2CutTensor 5 '' K) = (1 / 8 : ℝ) ^ 5 := le_antisymm
    (csInf_le ⟨(1 / 8 : ℝ) ^ 5, fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (b2CutTensor_bounds_on_cube 5 hx).1⟩
      ⟨fun _ ↦ 1, h1_mem, by
        simp only [b2CutTensor_apply, b2Cut_one, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]⟩)
    (le_csInf hne fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (b2CutTensor_bounds_on_cube 5 hx).1)
  rw [hsup, hinf]; norm_num

/-- Canonical lift of `b2CutTensor d` into `SobolevH2MixUnit d`. -/
noncomputable def b2CutTensorSobolev (d : ℕ) : SobolevH2MixUnit d :=
  sobolevH2MixTensor d (fun _ ↦ b2CutSobolev)

theorem sobolevH2MixToL2_b2CutTensorSobolev (d : ℕ) :
    (sobolevH2MixToL2 d (b2CutTensorSobolev d) : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d]
      b2CutTensor d := by
  rw [b2CutTensorSobolev, sobolevH2MixToL2_tensor]
  exact coeFn_L2piMul_prod (fun _ ↦ sobolevH2ToL2 b2CutSobolev) (fun _ ↦ b2Cut)
    fun _ ↦ b2CutSobolev_coeFn_ae

theorem norm_sq_b2CutTensorSobolev (d : ℕ) :
    ‖b2CutTensorSobolev d‖ ^ 2 = (‖b2CutSobolev‖ ^ 2) ^ d := by
  rw [b2CutTensorSobolev, norm_sq_sobolevH2MixTensor, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Complex-valued tensorized `B₂^cut` function on `ℝ^d`. -/
noncomputable def b2CutTensorComplex (d : ℕ) (x : Fin d → ℝ) : ℂ := ((b2CutTensor d x : ℝ) : ℂ)

theorem b2CutTensorComplex_def (d : ℕ) (x : Fin d → ℝ) :
    b2CutTensorComplex d x = ((b2CutTensor d x : ℝ) : ℂ) := by rfl

theorem memLp_top_b2CutTensorComplex (d : ℕ) :
    MemLp (b2CutTensorComplex d) ∞ (unitCubeMeasure d) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    (b2CutTensor_continuous d)).aestronglyMeasurable ((3 / 4 : ℝ) ^ d) ?_
  rw [unitCubeMeasure_eq_restrict, ae_restrict_iff' (unitOpenCube d).isOpen.measurableSet]
  filter_upwards with x hx
  have hxc : x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    fun j hj ↦ Set.Ioo_subset_Icc_self ((unitOpenCube_coe d ▸ hx) j hj)
  have hbd := b2CutTensor_bounds_on_cube d hxc
  have hnn : 0 ≤ b2CutTensor d x := le_trans (by positivity) hbd.1
  rw [b2CutTensorComplex_def, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact hbd.2

/-- Canonical `L₂((0, 1)^d; ℂ)` representative of `b2CutTensorComplex d`. -/
noncomputable def b2CutTensorComplexLp (d : ℕ) : Lp ℂ 2 (unitCubeMeasure d) :=
  (memLp_top_b2CutTensorComplex d).mono_exponent (by norm_num) |>.toLp (b2CutTensorComplex d)

theorem b2CutTensorComplexLp_coeFn (d : ℕ) :
    (b2CutTensorComplexLp d : (Fin d → ℝ) → ℂ) =ᵐ[unitCubeMeasure d] b2CutTensorComplex d :=
  MemLp.coeFn_toLp _

/-- Complex `L₂(0, 1)` eigenfunction `η_k` on `unitIntervalMeasure`. -/
noncomputable def etaH2ComplexUnitLp (k : ℕ) : Lp ℂ 2 unitIntervalMeasure :=
  (MemLp.of_bound
    (Complex.continuous_ofReal.comp (continuous_etaH2 k)).aestronglyMeasurable
    (Real.sqrt 6) (by
      rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs]
      have hxc := Set.Ioo_subset_Icc_self hx
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · obtain rfl : k = 0 := by omega
        exact (abs_etaH2_zero_le x).trans (Real.one_le_sqrt.mpr (by norm_num))
      · exact (abs_etaH2_one_le hxc).trans (Real.sqrt_le_sqrt (by norm_num))
      · exact abs_etaH2_le_sqrt_six hk2 hxc)).toLp (fun x ↦ (etaH2 k x : ℂ))

theorem etaH2ComplexUnitLp_coeFn (k : ℕ) :
    (etaH2ComplexUnitLp k : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x ↦ (etaH2 k x : ℂ) :=
  MemLp.coeFn_toLp _

theorem orthonormal_etaH2ComplexUnitLp : Orthonormal ℂ etaH2ComplexUnitLp := by
  rw [orthonormal_iff_ite]; intro k l; rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(etaH2ComplexUnitLp k : ℝ → ℂ) x, (etaH2ComplexUnitLp l : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      unitIntervalMeasure] fun x ↦ ((etaH2 k x * etaH2 l x : ℝ) : ℂ) := by
    filter_upwards [etaH2ComplexUnitLp_coeFn k, etaH2ComplexUnitLp_coeFn l] with x hxk hxl
    rw [hxk, hxl, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, etaH2_orthonormal_L2]
  split_ifs <;> simp

/-- `[0, 1]^d`-restricted complex `H²_mix` eigenfunction `η_k` (zero outside `[0, 1]^d`),
ensuring the global uniform BOS bound `‖etaH2MixUnit d k x‖ ≤ (√6)^d`. -/
noncomputable def etaH2MixUnit (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℂ :=
  ((Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)).indicator (fun y ↦ etaH2Mix d k y) x : ℂ)

theorem etaH2MixUnit_def (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    etaH2MixUnit d k x =
      ((Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)).indicator (fun y ↦ etaH2Mix d k y) x : ℂ) :=
  by rfl

theorem norm_etaH2MixUnit_le (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    ‖etaH2MixUnit d k x‖ ≤ (Real.sqrt 6) ^ d := by
  rw [etaH2MixUnit_def]
  by_cases hx : x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
    exact abs_etaH2Mix_le d k fun j ↦ hx j (Set.mem_univ j)
  · rw [Set.indicator_of_notMem hx]
    simp only [norm_zero]
    positivity

/-- Complex `L₂((0, 1)^d; ℂ)` basis element for `etaH2MixUnit d k`. -/
noncomputable def etaH2MixComplexLp (d : ℕ) (k : Fin d → ℕ) : Lp ℂ 2 (unitCubeMeasure d) :=
  TauCeti.L2piMul fun j : Fin d ↦ etaH2ComplexUnitLp (k j)

theorem etaH2MixComplexLp_def (d : ℕ) (k : Fin d → ℕ) :
    etaH2MixComplexLp d k = TauCeti.L2piMul fun j : Fin d ↦ etaH2ComplexUnitLp (k j) := by rfl

theorem etaH2MixComplexLp_coeFn (d : ℕ) (k : Fin d → ℕ) :
    (etaH2MixComplexLp d k : (Fin d → ℝ) → ℂ) =ᵐ[unitCubeMeasure d] etaH2MixUnit d k := by
  have hq := ae_all_iff.mpr fun j : Fin d ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ unitIntervalMeasure) j).ae
      (etaH2ComplexUnitLp_coeFn (k j))
  have hcube : ∀ᵐ x ∂unitCubeMeasure d, x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    rw [unitCubeMeasure_eq_restrict]
    exact (ae_restrict_mem (unitOpenCube d).isOpen.measurableSet).mono
      fun x hx j hj ↦ Set.Ioo_subset_Icc_self ((unitOpenCube_coe d ▸ hx) j hj)
  filter_upwards [TauCeti.coeFn_L2piMul (fun j ↦ etaH2ComplexUnitLp (k j)), hq,
    hcube] with x hx hxall hxc
  rw [etaH2MixComplexLp_def]
  change ((TauCeti.L2piMul fun j : Fin d ↦ etaH2ComplexUnitLp (k j) : (Fin d → ℝ) → ℂ) x) =
    etaH2MixUnit d k x
  rw [hx, etaH2MixUnit_def]
  change (∏ j : Fin d, (etaH2ComplexUnitLp (k j) : ℝ → ℂ) (x j)) =
    ((Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)).indicator (fun y ↦ etaH2Mix d k y) x : ℂ)
  rw [Set.indicator_of_mem hxc, etaH2Mix_apply, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ hxall j

theorem orthonormal_etaH2MixComplexLp (d : ℕ) : Orthonormal ℂ (etaH2MixComplexLp d) :=
  TauCeti.orthonormal_L2piMul (μ := fun _ : Fin d ↦ unitIntervalMeasure)
    (fun _ ↦ orthonormal_etaH2ComplexUnitLp)

theorem christoffel_etaH2MixUnit_le {d m : ℕ} (idx : Fin m ↪ (Fin d → ℕ)) (x : Fin d → ℝ) :
    christoffel (fun i : Fin m ↦ etaH2MixUnit d (idx i)) x ≤ (6 : ℝ) ^ d * (m : ℝ) := by
  have h := christoffel_le_mul_sq (fun i : Fin m ↦ etaH2MixUnit d (idx i))
    (pow_nonneg (Real.sqrt_nonneg 6) d) (fun i y ↦ norm_etaH2MixUnit_le d (idx i) y) x
  refine h.trans_eq ?_
  rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by norm_num), mul_comm]

theorem bddAbove_christoffel_etaH2MixUnit {d m : ℕ} (idx : Fin m ↪ (Fin d → ℕ)) :
    BddAbove (Set.range (christoffel fun i : Fin m ↦ etaH2MixUnit d (idx i))) :=
  bddAbove_christoffel_of_bound _ (pow_nonneg (Real.sqrt_nonneg 6) d)
    fun i y ↦ norm_etaH2MixUnit_le d (idx i) y

theorem christoffelSup_etaH2MixUnit_le {d m : ℕ} (idx : Fin m ↪ (Fin d → ℕ)) :
    christoffelSup (fun i : Fin m ↦ etaH2MixUnit d (idx i)) ≤ (6 : ℝ) ^ d * (m : ℝ) := by
  rw [christoffelSup_def (fun i : Fin m ↦ etaH2MixUnit d (idx i))]
  exact Real.iSup_le (christoffel_etaH2MixUnit_le idx) (by positivity)

end TensorBasisAndB2Cut

/-! ### Section 3: Uniform BOS `L₂` Guarantee for `H²_mix` and 5D Experiment (`Subsection 4.5`) -/

section Experiment5D

theorem uniformDensity_unitCubeMeasure (d : ℕ) (x : Fin d → ℝ) :
    uniformDensity (unitCubeMeasure d) x = 1 := by
  rw [uniformDensity_def, probReal_univ, one_div_one]

/-- Specialization of Theorem 1.1 to the `H²_mix((0, 1)^d)` bounded orthonormal
system `etaH2MixUnit` under uniform sampling (`ϱ ≡ 1`) on `unitCubeMeasure d`. -/
theorem mixedH2_weightedLS_L2_error_noisy {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → (Fin d → ℝ)} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_law : ∀ i, Measure.map (X i) P = unitCubeMeasure d)
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B)
    (idx : Fin m ↪ (Fin d → ℕ)) {f : (Fin d → ℝ) → ℂ} {fLp : Lp ℂ 2 (unitCubeMeasure d)}
    (hf_ae : (fLp : (Fin d → ℝ) → ℂ) =ᵐ[unitCubeMeasure d] f)
    (hf_mem : MemLp f ∞ (unitCubeMeasure d)) {R t : ℝ} (ht : 0 ≤ t)
    (hR : ∀ x, christoffel (fun i : Fin m ↦ etaH2MixUnit d (idx i)) x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    let η : Fin m → (Fin d → ℝ) → ℂ := fun i ↦ etaH2MixUnit d (idx i)
    let ηLp : Fin m → Lp ℂ 2 (unitCubeMeasure d) := fun i ↦ etaH2MixComplexLp d (idx i)
    1 - 3 * Real.exp (-t) ≤ P.real {ω |
      ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun _ ↦ (1 : ℝ))
          (fun i ↦ f (X i ω) + eps i ω)‖ ^ 2 ≤
        14 * (bestL2Error ηLp fLp +
            Real.sqrt (t / (n : ℝ)) * bestL2LInfError η ηLp f fLp) ^ 2 +
          4 * (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
            128 * B ^ 2 * t / (n : ℝ))} := by
  intro η ηLp
  let ϱ : (Fin d → ℝ) → ℝ := uniformDensity (unitCubeMeasure d)
  have hϱ_eq : ϱ = fun _ ↦ (1 : ℝ) := funext (uniformDensity_unitCubeMeasure d)
  have hwith : (unitCubeMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ϱ x)) =
      unitCubeMeasure d := by
    simp [hϱ_eq]
  have hη : Orthonormal ℂ ηLp := (orthonormal_etaH2MixComplexLp d).comp _ idx.injective
  have hae : ∀ i, (ηLp i : (Fin d → ℝ) → ℂ) =ᵐ[unitCubeMeasure d] η i :=
    fun i ↦ etaH2MixComplexLp_coeFn d (idx i)
  have hη_mem : ∀ i : Fin m, MemLp (η i) ∞ (unitCubeMeasure d) := fun i ↦
    memLp_top_of_bound ((Lp.aestronglyMeasurable (ηLp i)).congr (hae i)) ((Real.sqrt 6) ^ d)
      (.of_forall fun x ↦ norm_etaH2MixUnit_le d (idx i) x)
  have hg_mem : MemLp (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) ∞
      (unitCubeMeasure d) :=
    hf_mem.sub ((show evalSpan η (bestL2Coeffs ηLp fLp) = fun x ↦
      ∑ k : Fin m, (bestL2Coeffs ηLp fLp k • η k) x by
        ext x; simp [evalSpan_apply, smul_eq_mul]) ▸
      MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦ (hη_mem k).const_smul _)
  have hmain := weightedLS_L2_error_noisy_of_memLp_top (μ := unitCubeMeasure d) (ϱ := ϱ)
    (hϱ_eq ▸ aemeasurable_const) (fun _ ↦ by rw [hϱ_eq]; norm_num)
    (.of_forall fun _ ↦ by rw [hϱ_eq]; norm_num)
    (by rw [hwith]; exact isProbabilityMeasure_unitCubeMeasure d) hX_indep hX_meas
    (fun i ↦ by rw [hwith]; exact hX_law i)
    hXeps_indep heps_indep heps_meas heps_mean hB heps_var heps_bdd hη hae hf_ae
    (invSup := 1) ht (.of_forall fun x ↦ by rw [hϱ_eq, div_one]; exact hR x) hle
    (.of_forall fun _ ↦ by rw [hϱ_eq, inv_one]) hg_mem
  simpa only [hϱ_eq, inv_one, Real.sqrt_one, one_mul, mul_one] using hmain

/-- Subsection 4.5 (`paper_expand.tex`, lines 1017–1085): 5-dimensional noisy least squares error
guarantee for `f(x) = ∏_{j=1}^5 B₂^cut(x_j)` at `n = 1,000,000` uniform samples and `t = 6`, with
joint probability exceeding `0.99`. (Uses the sound `bestL2Error + √(6 / n) * bestL2LInfError`
discretization term rather than the flawed Remark 3.3 inequality printed at line 1044.) -/
theorem experiment_d5_b2CutTensor_noisy_L2_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 1000000 → Ω → (Fin 5 → ℝ)} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_law : ∀ i, Measure.map (X i) P = unitCubeMeasure 5)
    {eps : Fin 1000000 → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B)
    (idx : Fin m ↪ (Fin 5 → ℕ)) {R : ℝ}
    (hR : ∀ x, christoffel (fun i : Fin m ↦ etaH2MixUnit 5 (idx i)) x ≤ R)
    (hle : 10 * R * (Real.log m + 6) ≤ (1000000 : ℕ)) :
    let η : Fin m → (Fin 5 → ℝ) → ℂ := fun i ↦ etaH2MixUnit 5 (idx i)
    let ηLp : Fin m → Lp ℂ 2 (unitCubeMeasure 5) := fun i ↦ etaH2MixComplexLp 5 (idx i)
    let f := b2CutTensorComplex 5
    let fLp := b2CutTensorComplexLp 5
    (0.99 : ℝ) < 1 - 3 * Real.exp (-6) ∧
    1 - 3 * Real.exp (-6) ≤ P.real {ω |
      ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun _ ↦ (1 : ℝ))
          (fun i ↦ f (X i ω) + eps i ω)‖ ^ 2 ≤
        14 * (bestL2Error ηLp fLp +
            Real.sqrt (6 / (1000000 : ℝ)) * bestL2LInfError η ηLp f fLp) ^ 2 +
          ((m : ℝ) / (1000000 : ℝ)) * (138 * B * Real.sqrt (σ ^ 2) + 4 * σ ^ 2) +
          0.0031 * B ^ 2} := by
  intro η ηLp f fLp
  have hprob_gt : (0.99 : ℝ) < 1 - 3 * Real.exp (-6) := by
    have hpow : (300 : ℝ) < (2.7 : ℝ) ^ (6 : ℕ) := by norm_num
    have hexp6 : (300 : ℝ) < Real.exp 6 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (300 : ℝ) < (2.7 : ℝ) ^ (6 : ℕ) := hpow
        _ < (Real.exp 1) ^ (6 : ℕ) := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
        _ = Real.exp 6 := by norm_num
    have hinv : Real.exp (-6) < 1 / 300 := by
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 6) (by norm_num)).mpr (by linarith)
    linarith
  have hcore := mixedH2_weightedLS_L2_error_noisy hX_indep hX_meas hX_law hXeps_indep heps_indep
    heps_meas heps_mean hB heps_var heps_bdd idx (b2CutTensorComplexLp_coeFn 5)
    (memLp_top_b2CutTensorComplex 5) (by norm_num : (0 : ℝ) ≤ 6) hR hle
  refine ⟨hprob_gt, hcore.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsqrt6 : Real.sqrt 6 ≤ 246 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_mul : Real.sqrt (6 * σ ^ 2) = Real.sqrt 6 * Real.sqrt (σ ^ 2) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) (σ ^ 2)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / (1000000 : ℝ) := by positivity
  have hBσ : 0 ≤ B * Real.sqrt (σ ^ 2) := mul_nonneg hB (Real.sqrt_nonneg _)
  have hinner : 4 * 14 * B * Real.sqrt (6 * σ ^ 2) ≤
      138 * B * Real.sqrt (σ ^ 2) := by
    rw [hsqrt_mul]
    calc 4 * 14 * B * (Real.sqrt 6 * Real.sqrt (σ ^ 2))
        = (56 * Real.sqrt 6) * (B * Real.sqrt (σ ^ 2)) := by ring
      _ ≤ (56 * (246 / 100)) * (B * Real.sqrt (σ ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hBσ
      _ ≤ 138 * (B * Real.sqrt (σ ^ 2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hBσ
      _ = 138 * B * Real.sqrt (σ ^ 2) := by ring
  have hnoise_const : 4 * (128 * B ^ 2 * 6 / (1000000 : ℝ)) ≤ 0.0031 * B ^ 2 := by
    have hsq : 0 ≤ B ^ 2 := sq_nonneg B
    linarith
  have hterm_m :
      4 * (((m : ℝ) / (1000000 : ℝ)) * (14 * B * Real.sqrt (6 * σ ^ 2) + σ ^ 2)) ≤
        ((m : ℝ) / (1000000 : ℝ)) * (138 * B * Real.sqrt (σ ^ 2) + 4 * σ ^ 2) := by
    rw [show 4 * (((m : ℝ) / (1000000 : ℝ)) * (14 * B * Real.sqrt (6 * σ ^ 2) + σ ^ 2)) =
        ((m : ℝ) / (1000000 : ℝ)) * (4 * 14 * B * Real.sqrt (6 * σ ^ 2) + 4 * σ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hm_nonneg
  linarith [hω, hterm_m, hnoise_const]

/-- Joint non-vacuity witness for `experiment_d5_b2CutTensor_noisy_L2_bound` (`m = 2`, `n = 10^6`,
`t = 6`, `B = 1`, `σ = 1`) using i.i.d. uniform samples on `(0, 1)^5` and independent i.i.d.
Rademacher `±1` noise. -/
theorem experiment_d5_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 1000000 → Ω → (Fin 5 → ℝ)) (eps : Fin 1000000 → Ω → ℂ)
      (idx : Fin 2 ↪ (Fin 5 → ℕ)) (R : ℝ),
      iIndepFun X P ∧ (∀ i, AEMeasurable (X i) P) ∧
      (∀ i, Measure.map (X i) P = unitCubeMeasure 5) ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P ∧
      iIndepFun eps P ∧ (∀ i, AEMeasurable (eps i) P) ∧
      (∀ i, ∫ ω, eps i ω ∂P = 0) ∧
      (∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P = (1 : ℝ) ^ 2) ∧
      (∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
      (∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ (1 : ℝ)) ∧
      (∀ x, christoffel (fun i : Fin 2 ↦ etaH2MixUnit 5 (idx i)) x ≤ R) ∧
      10 * R * (Real.log (2 : ℕ) + 6) ≤ (1000000 : ℕ) := by
  let rad : Measure ℂ :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℂ)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℂ))
  have hrad_prob : IsProbabilityMeasure rad := by
    refine ⟨?_⟩
    have hhalf : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simpa [rad] using hhalf
  let PX : Measure (Fin 1000000 → (Fin 5 → ℝ)) :=
    Measure.pi (fun _ : Fin 1000000 ↦ unitCubeMeasure 5)
  let Pnoise : Measure (Fin 1000000 → ℂ) :=
    Measure.pi (fun _ : Fin 1000000 ↦ rad)
  have : IsProbabilityMeasure PX := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure Pnoise := Measure.pi.instIsProbabilityMeasure _
  let Ω : Type := (Fin 1000000 → (Fin 5 → ℝ)) × (Fin 1000000 → ℂ)
  let P : Measure Ω := PX.prod Pnoise
  let X : Fin 1000000 → Ω → (Fin 5 → ℝ) := fun i ω ↦ ω.1 i
  let eps : Fin 1000000 → Ω → ℂ := fun i ω ↦ ω.2 i
  let idxFun : Fin 2 → Fin 5 → ℕ :=
    fun i j ↦ if i = 0 then 0 else if j = 0 then 1 else 0
  let idx : Fin 2 ↪ (Fin 5 → ℕ) := ⟨idxFun, fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · have h0 := congrFun hab 0; simp [idxFun] at h0
    · have h0 := congrFun hab 0; simp [idxFun] at h0
    · rfl⟩
  let R : ℝ := 4
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have heps_meas : ∀ i, Measurable (eps i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hmap_fst : Measure.map Prod.fst P = PX := Measure.map_fst_prod.trans (by simp)
  have hmap_snd : Measure.map Prod.snd P = Pnoise := Measure.map_snd_prod.trans (by simp)
  have hX_law : ∀ i, Measure.map (X i) P = unitCubeMeasure 5 := fun i ↦ by
    have hm2 : Measure.map (Function.eval i) PX = unitCubeMeasure 5 :=
      (measurePreserving_eval (fun _ : Fin 1000000 ↦ unitCubeMeasure 5) i).map_eq
    change Measure.map (Function.eval i ∘ Prod.fst) P = unitCubeMeasure 5
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, hmap_fst, hm2]
  have heps_law : ∀ i, Measure.map (eps i) P = rad := fun i ↦ by
    have hm2 : Measure.map (Function.eval i) Pnoise = rad :=
      (measurePreserving_eval (fun _ : Fin 1000000 ↦ rad) i).map_eq
    change Measure.map (Function.eval i ∘ Prod.snd) P = rad
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, hmap_snd, hm2]
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    have h1 : Measure.map (fun ω : Ω ↦ fun i ↦ X i ω) P = PX := hmap_fst
    rw [h1]
    exact congrArg Measure.pi (funext fun i ↦ (hX_law i).symm)
  have heps_indep : iIndepFun eps P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (heps_meas i).aemeasurable)]
    have h1 : Measure.map (fun ω : Ω ↦ fun i ↦ eps i ω) P = Pnoise := hmap_snd
    rw [h1]
    exact congrArg Measure.pi (funext fun i ↦ (heps_law i).symm)
  have hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P := by
    have : IsProbabilityMeasure (Measure.map Prod.fst P) := ⟨by rw [hmap_fst]; exact measure_univ⟩
    have : IsProbabilityMeasure (Measure.map Prod.snd P) := ⟨by rw [hmap_snd]; exact measure_univ⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map' measurable_fst.aemeasurable
      measurable_snd.aemeasurable inferInstance inferInstance]
    change Measure.map id P = (Measure.map Prod.fst P).prod (Measure.map Prod.snd P)
    rw [Measure.map_id, hmap_fst, hmap_snd]
  have heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0 := fun i ↦ by
    have hm := integral_map (heps_meas i).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℂ → ℂ) (Measure.map (eps i) P))
    change (∫ z : ℂ, z ∂Measure.map (eps i) P) = ∫ ω, eps i ω ∂P at hm
    have hint : ∀ a : ℂ, Integrable (fun z : ℂ ↦ z) ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := by
      intro a
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp⟩
      refine (MemLp.of_bound (p := 1) aestronglyMeasurable_id ‖a‖ ?_).integrable le_rfl
      rw [ae_iff, smul_apply]
      simp
    rw [← hm, heps_law i]
    dsimp only [rad]
    rw [integral_add_measure (hint 1) (hint (-1)), integral_smul_measure, integral_smul_measure]
    simp
  have heps_var_eq : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P = (1 : ℝ) ^ 2 := fun i ↦ by
    have hm := integral_map (μ := P) (heps_meas i).aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable
    change (∫ z : ℂ, ‖z‖ ^ 2 ∂Measure.map (eps i) P) = ∫ ω, ‖eps i ω‖ ^ 2 ∂P at hm
    have hint2 : ∀ a : ℂ, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := by
      intro a
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp⟩
      refine (MemLp.of_bound (p := 1) (continuous_norm.pow 2).aestronglyMeasurable
        (‖a‖ ^ 2) ?_).integrable le_rfl
      rw [ae_iff, smul_apply]
      simp
    rw [← hm, heps_law i]
    dsimp only [rad]
    rw [integral_add_measure (hint2 1) (hint2 (-1)), integral_smul_measure, integral_smul_measure]
    simp
    norm_num
  have heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ (1 : ℝ) ^ 2 := fun i ↦
    (heps_var_eq i).le
  have heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ (1 : ℝ) := fun i ↦ by
    refine ae_of_ae_map (heps_meas i).aemeasurable (p := fun z : ℂ ↦ ‖z‖ ≤ (1 : ℝ)) ?_
    rw [heps_law i]
    change (rad : Measure ℂ) {z : ℂ | ¬ ‖z‖ ≤ 1} = 0
    simp [rad]
  have hR_le : ∀ x, christoffel (fun i : Fin 2 ↦ etaH2MixUnit 5 (idx i)) x ≤ R := fun x ↦ by
    rw [christoffel_apply, Fin.sum_univ_two, etaH2MixUnit_def, etaH2MixUnit_def]
    by_cases hx : x ∈ Set.univ.pi (fun _ : Fin 5 ↦ Set.Icc (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, etaH2Mix_apply, etaH2Mix_apply,
        Finset.abs_prod, Finset.abs_prod]
      have h0 : (∏ j : Fin 5, |etaH2 (idx 0 j) (x j)|) ^ 2 ≤ 1 := by
        have hprod1 : (∏ j : Fin 5, |etaH2 (idx 0 j) (x j)|) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by
            have hidx0 : idx 0 j = 0 := by rfl
            rw [hidx0, etaH2_zero, abs_one]
        rw [hprod1]; norm_num
      have h1 : (∏ j : Fin 5, |etaH2 (idx 1 j) (x j)|) ^ 2 ≤ 3 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 5 ↦ |etaH2 (idx 1 j) (x j)|)
          (Finset.mem_univ (0 : Fin 5))]
        have hidx10 : idx 1 0 = 1 := by rfl
        have hprod_rest : (∏ j ∈ Finset.univ.erase (0 : Fin 5), |etaH2 (idx 1 j) (x j)|) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
            have hidx1j : idx 1 j = 0 := by
              change idxFun 1 j = 0
              simp [idxFun, hj0]
            rw [hidx1j, etaH2_zero, abs_one]
        rw [hidx10, hprod_rest, mul_one]
        have hle_sqrt3 : |etaH2 1 (x 0)| ≤ Real.sqrt 3 :=
          abs_etaH2_one_le (hx 0 (Set.mem_univ 0))
        calc |etaH2 1 (x 0)| ^ 2
            ≤ (Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_sqrt3 2
          _ = 3 := Real.sq_sqrt (by norm_num)
      dsimp only [R]; linarith
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp [R]
  have hle : 10 * R * (Real.log (2 : ℕ) + 6) ≤ (1000000 : ℕ) := by
    have hlog : Real.log (2 : ℕ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      simpa using h
    dsimp only [R]
    norm_num only [Nat.cast_ofNat] at hlog ⊢
    linarith
  exact ⟨Ω, inferInstance, P, inferInstance, X, eps, idx, R, hX_indep,
    fun i ↦ (hX_meas i).aemeasurable, hX_law, hXeps_indep, heps_indep,
    fun i ↦ (heps_meas i).aemeasurable, heps_mean, heps_var_eq, heps_var, heps_bdd, hR_le, hle⟩

end Experiment5D

end Papers.arxiv_2204_04436
