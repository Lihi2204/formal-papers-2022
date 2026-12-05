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

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2204_04436.MixedSobolevBasis

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mixed Sobolev Eigenbases on `(0, 1)^d` for `H¹_mix` and `H²_mix`

Formalization of tensorized Sobolev elements `etaH1MixSobolev` and `etaH2MixSobolev`, their Gram
operator eigenvalue equations, orthonormal Sobolev Hilbert bases `etaH1MixHilbertBasisSobolev` and
`etaH2MixHilbertBasisSobolev`, and complete eigenspace classifications from Felix Bartel
(*arXiv:2204.04436v1*, Subsection 4.4, lines 961–984), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace Real

local instance instFactOneLeTwoENNRealMixBasis2 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance instIsProbabilityMeasureUnitIntervalMixBasis2 :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
local instance instCompleteSpaceSobolevH1MixUnitMix2 (d : ℕ) :
    CompleteSpace (SobolevH1MixUnit d) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_sobolevH1MixSubmodule d).isComplete
local instance instCompleteSpaceSobolevH2MixUnitMix2 (d : ℕ) :
    CompleteSpace (SobolevH2MixUnit d) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_sobolevH2MixSubmodule d).isComplete

/-! ### Section 1: Private Tensor Integration and Spectral Helpers -/

section Helpers

private lemma unitOpenInterval_eq : unitOpenInterval = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
  TopologicalSpace.Opens.ext unitOpenInterval_coe
private lemma integral_unitIntervalMeasure (f : ℝ → ℝ) :
    (∫ y, f y ∂unitIntervalMeasure) = ∫ y in (0 : ℝ)..1, f y := by
  rw [unitIntervalMeasure_def, setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
private lemma locallyIntegrableOn_unit2 (w : Lp ℝ 2 unitIntervalMeasure) :
    LocallyIntegrableOn (w : ℝ → ℝ) unitOpenInterval volume :=
  IntegrableOn.locallyIntegrableOn <| by
    rw [IntegrableOn, unitOpenInterval_coe, ← unitIntervalMeasure_def]
    exact (Lp.memLp w).integrable (by norm_num)
private lemma locallyIntegrableOn_cube2 {d : ℕ} (w : Lp ℝ 2 (unitCubeMeasure d)) :
    LocallyIntegrableOn (w : (Fin d → ℝ) → ℝ) (unitOpenCube d : Set _) volume :=
  IntegrableOn.locallyIntegrableOn <| by
    rw [IntegrableOn, ← unitCubeMeasure_eq_restrict]; exact (Lp.memLp w).integrable (by norm_num)
private noncomputable def continuousToL2Unit {f : ℝ → ℝ} (hf : Continuous f) :
    Lp ℝ 2 unitIntervalMeasure :=
  have hex := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  (MemLp.of_bound hf.aestronglyMeasurable (Classical.choose hex) (by
    rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun _ hx ↦
      Classical.choose_spec hex _ (Set.Ioo_subset_Icc_self hx))).toLp f
private lemma continuousToL2Unit_coeFn {f : ℝ → ℝ} (hf : Continuous f) :
    (continuousToL2Unit hf : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  dsimp only [continuousToL2Unit]; exact MemLp.coeFn_toLp _
private lemma test1D_lineDeriv_apply (φ₁ : 𝓓(unitOpenInterval, ℝ)) (y : ℝ) :
    ((TestFunction.lineDerivCLM ℝ 1 φ₁ : 𝓓(unitOpenInterval, ℝ)) : ℝ → ℝ) y =
      deriv (φ₁ : ℝ → ℝ) y := by
  rw [TestFunction.lineDerivCLM_apply_of_le le_top, TauCeti.lineDeriv_one]
private lemma cube_lineDeriv_apply {d : ℕ} (j : Fin d) (φ : 𝓓(unitOpenCube d, ℝ))
    (x : Fin d → ℝ) :
    ((TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ : 𝓓(unitOpenCube d, ℝ)) : _ → ℝ) x =
      lineDeriv ℝ (φ : _ → ℝ) x (Pi.single j 1) := TestFunction.lineDerivCLM_apply_of_le le_top
private lemma testFunction_split_ibp {d : ℕ} (j : Fin d) (φ : 𝓓(unitOpenCube d, ℝ))
    (xhat : {i : Fin d // i ≠ j} → ℝ) {v v' : ℝ → ℝ}
    (hv : ∀ y, HasDerivAt v (v' y) y) (hv' : Continuous v') :
    (∫ y in (0 : ℝ)..1, lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ)
        ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) (Pi.single j 1) * v y) =
      -∫ y in (0 : ℝ)..1, (φ : (Fin d → ℝ) → ℝ)
        ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) * v' y := by
  let e := Homeomorph.funSplitAt ℝ j; let x₀ := e.symm (0, xhat)
  let φ' : 𝓓(unitOpenCube d, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ
  have hbdry {y : ℝ} (hy : y ∉ Set.Ioo (0 : ℝ) 1) : (φ : _ → ℝ) (e.symm (y, xhat)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy <| by
      have hc := (unitOpenCube_coe d) ▸ φ.tsupport_subset hm
      simpa [e, Homeomorph.funSplitAt_symm_apply] using hc j trivial
  have hderiv (y : ℝ) : HasDerivAt (fun t ↦ (φ : _ → ℝ) (e.symm (t, xhat)))
      ((φ' : _ → ℝ) (e.symm (y, xhat))) y := by
    have hline (t : ℝ) : e.symm (t, xhat) = x₀ + t • Pi.single j (1 : ℝ) := by
      ext i; simp only [x₀, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Homeomorph.funSplitAt_symm_apply]; split_ifs with h <;> simp [h]
    dsimp only [φ']; simp_rw [hline, cube_lineDeriv_apply]
    have hd := φ.contDiff.differentiable (by simp) (x₀ + y • Pi.single j (1 : ℝ))
    simpa only [Function.comp_def, id_eq, one_smul, ← hd.lineDeriv_eq_fderiv] using
      hd.hasFDerivAt.comp_hasDerivAt y (((hasDerivAt_id y).smul_const _).const_add x₀)
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hderiv y)
    (fun y _ ↦ hv y) ((φ'.continuous.comp <| e.symm.continuous.comp <|
      continuous_id.prodMk continuous_const).intervalIntegrable 0 1) (hv'.intervalIntegrable 0 1)
  rw [hbdry (by simp), hbdry (by simp), zero_mul, zero_mul, sub_zero] at h_ibp
  dsimp only [φ'] at h_ibp; simp_rw [cube_lineDeriv_apply] at h_ibp; linarith [h_ibp]
private lemma tensorTest_lineDeriv_1D {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) :
    (tensorTest j (TestFunction.lineDerivCLM ℝ 1 φ₁) ψ : (Fin d → ℝ) → ℝ) =
      fun x ↦ lineDeriv ℝ (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) x (Pi.single j 1) := by
  ext x; rw [tensorTest_apply, test1D_lineDeriv_apply, lineDeriv_tensorTest]
private lemma integral_test1D_deriv_sliceOp {d : ℕ} (j : Fin d) (φ₁ : 𝓓(unitOpenInterval, ℝ))
    (ψ : 𝓓(unitOpenCubeHat j, ℝ)) (w : Lp ℝ 2 (unitCubeMeasure d)) :
    (∫ y, deriv (φ₁ : ℝ → ℝ) y * (sliceOp j (testHatToLp j ψ) w : ℝ → ℝ) y) =
      ∫ x, lineDeriv ℝ (tensorTest j φ₁ ψ : (Fin d → ℝ) → ℝ) x (Pi.single j 1) *
        (w : (Fin d → ℝ) → ℝ) x := by
  simp_rw [← test1D_lineDeriv_apply φ₁]
  rw [integral_test1D_mul_L2 _, inner_test1D_sliceOp, tensorTest_lineDeriv_1D]
private lemma integral_testCube_prod {d : ℕ} (j : Fin d) (φd : 𝓓(unitOpenCube d, ℝ))
    (w : Lp ℝ 2 (unitCubeMeasure d)) (f : Fin d → ℝ → ℝ)
    (hw : (w : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d] fun x ↦ ∏ i : Fin d, f i (x i)) :
    (∫ x, (φd : (Fin d → ℝ) → ℝ) x * (w : (Fin d → ℝ) → ℝ) x) =
      ∫ xhat : {i : Fin d // i ≠ j} → ℝ, (∫ y in (0 : ℝ)..1, (φd : (Fin d → ℝ) → ℝ)
        ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) * f j y) *
          (∏ i : {i : Fin d // i ≠ j}, f i.1 (xhat i)) ∂(unitCubeMeasureHat j) := by
  let e := (Homeomorph.funSplitAt ℝ j).toMeasurableEquiv
  let G : (Fin d → ℝ) → ℝ := fun x ↦ (φd : _ → ℝ) x * ∏ i : Fin d, f i (x i)
  have h_restr : (∫ x, (φd : _ → ℝ) x * (w : _ → ℝ) x) = ∫ x, G x ∂unitCubeMeasure d := by
    rw [show (∫ x, (φd : _ → ℝ) x * (w : _ → ℝ) x) = ∫ x in (unitOpenCube d : Set _),
        (φd : _ → ℝ) x * (w : _ → ℝ) x from (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx
        (φd.tsupport_subset h)]).symm, ← unitCubeMeasure_eq_restrict]
    exact integral_congr_ae (hw.mono fun x hx ↦ by simp [G, hx])
  obtain ⟨M₀, hM₀⟩ := φd.continuous.norm.bddAbove_range_of_hasCompactSupport
    φd.hasCompactSupport.norm
  have h_fubini := integral_prod_symm (G ∘ e.symm) (((measurePreserving_funSplitAt j).symm
    |>.integrable_comp_emb e.symm.measurableEmbedding).mpr ((((Lp.memLp w).integrable
      (by norm_num)).bdd_mul φd.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (hM₀ ⟨x, rfl⟩).trans (le_max_left _ 0))).congr
      (hw.mono fun x hx ↦ by simp [G, hx])))
  rw [h_restr, ← (measurePreserving_funSplitAt j).symm.integral_comp' G]
  dsimp only [Function.comp_def] at h_fubini ⊢; rw [h_fubini]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xhat ↦ ?_)
  dsimp only; rw [← integral_unitIntervalMeasure, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpe : (∏ i : {i : Fin d // i ≠ j}, f i.1 (xhat i)) =
      ∏ i ∈ Finset.univ.erase j, f i (e.symm (y, xhat) i) :=
    Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩,
        Finset.mem_univ _, rfl⟩) fun i _ ↦ by simp [e, Homeomorph.funSplitAt_symm_apply, i.2]
  dsimp only [G]; change (φd : _ → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) * _ = _
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (e.symm (y, xhat) i)) (Finset.mem_univ j),
    show e.symm (y, xhat) j = y by simp [e, Homeomorph.funSplitAt_symm_apply], ← hpe]; ring
private lemma integral_testCube_prod_update {d : ℕ} (j : Fin d) (φA φB : 𝓓(unitOpenCube d, ℝ))
    (e₀ e₁ : ℕ → Lp ℝ 2 unitIntervalMeasure) (f₀ f₁ : ℕ → ℝ → ℝ)
    (he₀ : ∀ n, (e₀ n : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f₀ n)
    (he₁ : ∀ n, (e₁ n : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f₁ n) (k : Fin d → ℕ)
    (α : Fin d → Bool) (hj : α j = false) (s : ℝ) (hibp : ∀ xhat : {i : Fin d // i ≠ j} → ℝ,
      (∫ y in (0 : ℝ)..1, (φA : (Fin d → ℝ) → ℝ)
        ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) * f₀ (k j) y) = s * ∫ y in (0 : ℝ)..1,
          (φB : (Fin d → ℝ) → ℝ) ((Homeomorph.funSplitAt ℝ j).symm (y, xhat)) * f₁ (k j) y) :
    (∫ x, (φA : (Fin d → ℝ) → ℝ) x * (TauCeti.L2piMul
      (fun i ↦ if α i then e₁ (k i) else e₀ (k i)) : (Fin d → ℝ) → ℝ) x) =
    s * ∫ x, (φB : (Fin d → ℝ) → ℝ) x * (TauCeti.L2piMul (fun i ↦
      if Function.update α j true i then e₁ (k i) else e₀ (k i)) : (Fin d → ℝ) → ℝ) x := by
  let F₀ := fun i : Fin d ↦ if α i then e₁ (k i) else e₀ (k i)
  let F₁ := fun i : Fin d ↦ if Function.update α j true i then e₁ (k i) else e₀ (k i)
  let g₀ (i : Fin d) (y : ℝ) := if α i then f₁ (k i) y else f₀ (k i) y
  let g₁ (i : Fin d) (y : ℝ) := if Function.update α j true i then f₁ (k i) y else f₀ (k i) y
  have hL := integral_testCube_prod j φA (TauCeti.L2piMul F₀) g₀ (coeFn_L2piMul_prod F₀ g₀
    fun i ↦ by dsimp only [F₀, g₀]; split_ifs <;> [exact he₁ _; exact he₀ _])
  have hR := integral_testCube_prod j φB (TauCeti.L2piMul F₁) g₁ (coeFn_L2piMul_prod F₁ g₁
    fun i ↦ by dsimp only [F₁, g₁]; split_ifs <;> [exact he₁ _; exact he₀ _])
  refine hL.trans ((?_ : _ = s * _).trans (congrArg (s * ·) hR).symm)
  rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun xhat ↦ ?_)
  dsimp only; rw [show g₀ j = f₀ (k j) from funext fun y ↦ by simp [g₀, hj],
    show g₁ j = f₁ (k j) from funext fun y ↦ by simp [g₁],
    Finset.prod_congr rfl fun i _ ↦ (by dsimp only [g₀, g₁]; rw [Function.update_of_ne i.2] :
      g₀ i.1 (xhat i) = g₁ i.1 (xhat i)), hibp xhat]; ring
private lemma inner_L2piMul_update_eq_of_sliceOp {d : ℕ} (j : Fin d)
    (F : Fin d → Lp ℝ 2 unitIntervalMeasure) (a b : Lp ℝ 2 unitIntervalMeasure)
    (w₁ w₂ : Lp ℝ 2 (unitCubeMeasure d)) (c : ℝ) (h : ∀ ψ : 𝓓(unitOpenCubeHat j, ℝ),
      ⟪a, sliceOp j (testHatToLp j ψ) w₁⟫_ℝ = c * ⟪b, sliceOp j (testHatToLp j ψ) w₂⟫_ℝ) :
    ⟪TauCeti.L2piMul (Function.update F j a), w₁⟫_ℝ =
      c * ⟪TauCeti.L2piMul (Function.update F j b), w₂⟫_ℝ := by
  have hz : (piSplitMulRight j a).adjoint w₁ = c • (piSplitMulRight j b).adjoint w₂ := by
    refine hat_lp_eq_of_forall_test_inner_eq j fun ψ ↦ ?_
    simpa only [sliceOp_def, ContinuousLinearMap.adjoint_inner_right, piSplitMulLeft_apply,
      piSplitMulRight_apply, inner_smul_right] using h ψ
  let G : Lp ℝ 2 (unitCubeMeasureHat j) := TauCeti.L2piMul fun i : {i : Fin d // i ≠ j} ↦ F i.1
  have hupd (x) : TauCeti.L2piMul (Function.update F j x) = piSplitMul j x G := by
    have h1 := piSplitMul_L2piMul j (Function.update F j x)
    rw [Function.update_self, show (TauCeti.L2piMul fun i : {i : Fin d // i ≠ j} ↦
        Function.update F j x i.1) = G from by
      congr 1; exact funext fun i ↦ Function.update_of_ne i.2 x F] at h1
    exact h1.symm
  have hG := congrArg (⟪G, ·⟫_ℝ) hz
  rwa [ContinuousLinearMap.adjoint_inner_right, piSplitMulRight_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, piSplitMulRight_apply, ← hupd a, ← hupd b] at hG
private lemma sum_bool_eq_prod_one_add_mul {d : ℕ} (c : (Fin d → Bool) → ℝ) (r : Fin d → ℝ)
    (hc : ∀ (α : Fin d → Bool) (j : Fin d), α j = false →
      c (Function.update α j true) = r j * c α) :
    ∑ α : Fin d → Bool, c α = (∏ j : Fin d, (1 + r j)) * c (fun _ ↦ false) := by
  have h_ind (s : Finset (Fin d)) :
      c (fun j ↦ decide (j ∈ s)) = (∏ j ∈ s, r j) * c (fun _ ↦ false) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [← show Function.update (fun i ↦ decide (i ∈ s)) j true =
          fun i ↦ decide (i ∈ insert j s) by ext i; by_cases hij : i = j <;> simp [hij],
        hc _ j (decide_eq_false hj), ih, Finset.prod_insert hj]; ring
  rw [show ∑ α : Fin d → Bool, c α = ∑ s ∈ (Finset.univ : Finset (Fin d)).powerset,
      c (fun j ↦ decide (j ∈ s)) from (Finset.sum_bij (fun s _ j ↦ decide (j ∈ s))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Finset.ext fun j ↦ by
          simpa using congrFun h j) (fun α _ ↦ ⟨Finset.univ.filter fun j ↦ α j = true,
          Finset.mem_powerset.mpr (Finset.subset_univ _), by ext j; simp⟩)
        fun _ _ ↦ rfl).symm, Finset.sum_congr rfl fun s _ ↦ h_ind s, ← Finset.sum_mul]
  congr 1; simp_rw [add_comm (1 : ℝ), Finset.prod_add_one]
private lemma mixGramOp_eigenvector_of_slice {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →L[ℝ] Lp ℝ 2 (unitCubeMeasure d)) (W : H →L[ℝ] H)
    (hW_inner : ∀ u v, ⟪W u, v⟫_ℝ = ⟪ι u, ι v⟫_ℝ)
    (coord : H → (Fin d → Bool) → Lp ℝ 2 (unitCubeMeasure d))
    (hinner : ∀ u v : H, ⟪u, v⟫_ℝ = ∑ α : Fin d → Bool, ⟪coord u α, coord v α⟫_ℝ)
    (hι : ∀ u : H, ι u = coord u (fun _ ↦ false)) (e₀ e₁ : ℕ → Lp ℝ 2 unitIntervalMeasure)
    (σSq1D : ℕ → ℝ) (hσ1D_pos : ∀ n, 0 < σSq1D n) (k : Fin d → ℕ) (eS : H)
    (heS_coord : ∀ α, coord eS α =
      TauCeti.L2piMul fun j : Fin d ↦ if α j then e₁ (k j) else e₀ (k j))
    (hslice : ∀ (v : H) (α : Fin d → Bool) (j : Fin d), α j = false →
      ∀ ψ : 𝓓(unitOpenCubeHat j, ℝ),
        ⟪e₀ (k j), sliceOp j (testHatToLp j ψ) (coord v α)⟫_ℝ = σSq1D (k j) *
          (⟪e₀ (k j), sliceOp j (testHatToLp j ψ) (coord v α)⟫_ℝ +
            ⟪e₁ (k j), sliceOp j (testHatToLp j ψ) (coord v (Function.update α j true))⟫_ℝ)) :
    W eS = (∏ j : Fin d, σSq1D (k j)) • eS := by
  apply ext_inner_right ℝ; intro v; rw [hW_inner, real_inner_smul_left, hinner, hι, hι]
  let c : (Fin d → Bool) → ℝ := fun α ↦ ⟪coord eS α, coord v α⟫_ℝ
  let r : Fin d → ℝ := fun j ↦ (σSq1D (k j))⁻¹ - 1
  have hstep (α : Fin d → Bool) (j : Fin d) (hj : α j = false) :
      c (Function.update α j true) = r j * c α := by
    let F : Fin d → Lp ℝ 2 unitIntervalMeasure := fun i ↦ if α i then e₁ (k i) else e₀ (k i)
    have hF0 : coord eS α = TauCeti.L2piMul (Function.update F j (e₀ (k j))) := by
      rw [heS_coord]; congr 1; ext i; by_cases hi : i = j <;> simp [F, hi, hj]
    have hF1 : coord eS (Function.update α j true) =
        TauCeti.L2piMul (Function.update F j (e₁ (k j))) := by
      rw [heS_coord]; congr 1; ext i; by_cases hi : i = j <;> simp [F, hi]
    dsimp only [c]; rw [hF0, hF1]; refine inner_L2piMul_update_eq_of_sliceOp j F (e₁ (k j))
      (e₀ (k j)) (coord v (Function.update α j true)) (coord v α) (r j) fun ψ ↦ ?_
    have h1 := hslice v α j hj ψ; have hσne := (hσ1D_pos (k j)).ne'
    dsimp only [r]; field_simp [hσne] at h1 ⊢; linarith
  have hσne : (∏ j : Fin d, σSq1D (k j)) ≠ 0 := (Finset.prod_pos fun j _ ↦ hσ1D_pos (k j)).ne'
  change c (fun _ ↦ false) = (∏ j : Fin d, σSq1D (k j)) * ∑ α : Fin d → Bool, c α
  rw [sum_bool_eq_prod_one_add_mul c r hstep, show (∏ j : Fin d, (1 + r j)) =
    (∏ j : Fin d, σSq1D (k j))⁻¹ from by simp [r, Finset.prod_inv_distrib],
    ← mul_assoc, mul_inv_cancel₀ hσne, one_mul]
private noncomputable def mixGramOpHilbertBasis {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : H →L[ℝ] Lp ℝ 2 (unitCubeMeasure d)) (hι_inj : Function.Injective ι)
    (W : H →L[ℝ] H) (hW_inner : ∀ u v, ⟪W u, v⟫_ℝ = ⟪ι u, ι v⟫_ℝ)
    (σSq : (Fin d → ℕ) → ℝ) (hσ_pos : ∀ k, 0 < σSq k) (eS : (Fin d → ℕ) → H)
    (hL2 : HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (unitCubeMeasure d)))
    (hι_eS : ∀ k, ι (eS k) = hL2 k) (hW_eS : ∀ k, W (eS k) = σSq k • eS k) :
    {b : HilbertBasis (Fin d → ℕ) ℝ H // ∀ k : Fin d → ℕ, b k = Real.sqrt (σSq k) • eS k} :=
  ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ Real.sqrt (σSq k) • eS k) (by
    rw [orthonormal_iff_ite]; intro k l; rw [real_inner_smul_left, real_inner_smul_right]
    have h1 := congrArg (⟪·, eS l⟫_ℝ) (hW_eS k)
    rw [hW_inner, hι_eS, hι_eS, orthonormal_iff_ite.mp hL2.orthonormal k l,
      real_inner_smul_left] at h1
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte] at h1 ⊢; rw [eq_inv_of_mul_eq_one_right h1.symm,
        ← mul_assoc, Real.mul_self_sqrt (hσ_pos k).le, mul_inv_cancel₀ (hσ_pos k).ne']
    · simp only [hkl, ↓reduceIte] at h1 ⊢
      rw [(mul_eq_zero.mp h1.symm).resolve_left (hσ_pos k).ne', mul_zero, mul_zero]) (by
    rw [Submodule.eq_bot_iff]; intro u hu; apply hι_inj; rw [ι.map_zero]
    apply hL2.repr.injective; ext k
    simp only [hL2.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have h0 : ⟪eS k, u⟫_ℝ = 0 := (mul_eq_zero.mp (by
      simpa [real_inner_smul_left] using (Submodule.mem_orthogonal _ u).mp hu _
        (Submodule.subset_span ⟨k, rfl⟩))).resolve_left (Real.sqrt_ne_zero'.mpr (hσ_pos k))
    have hW := congrArg (⟪·, u⟫_ℝ) (hW_eS k)
    rwa [hW_inner, hι_eS, real_inner_smul_left, h0, mul_zero] at hW),
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _)⟩
private lemma mixGramOp_spectral {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →L[ℝ] Lp ℝ 2 (unitCubeMeasure d)) (hι_inj : Function.Injective ι)
    (W : H →L[ℝ] H) (hW_inner : ∀ u v, ⟪W u, v⟫_ℝ = ⟪ι u, ι v⟫_ℝ)
    (σSq : (Fin d → ℕ) → ℝ) (hσ_fin : ∀ {R : ℝ}, 0 < R → {k : Fin d → ℕ | R ≤ σSq k}.Finite)
    (eS : (Fin d → ℕ) → H) (hW_eS : ∀ k, W (eS k) = σSq k • eS k)
    (b : HilbertBasis (Fin d → ℕ) ℝ H) (hb : ∀ k, b k = Real.sqrt (σSq k) • eS k) (μ : ℝ) :
    Module.End.eigenspace (W : Module.End ℝ H) μ =
        Submodule.span ℝ (eS '' {k : Fin d → ℕ | σSq k = μ}) ∧
      ∀ {u : H}, u ≠ 0 → (W u = μ • u ↔ (∃ k : Fin d → ℕ, μ = σSq k) ∧
        u ∈ Submodule.span ℝ (eS '' {k : Fin d → ℕ | σSq k = μ})) := by
  have hesp : Module.End.eigenspace (W : Module.End ℝ H) μ =
      Submodule.span ℝ (eS '' {k : Fin d → ℕ | σSq k = μ}) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨k, hk, hx⟩ ↦
      hx ▸ Module.End.mem_eigenspace_iff.mpr (hk ▸ hW_eS k))
    intro u hu; by_cases hu0 : u = 0; · subst hu0; exact Submodule.zero_mem _
    have heig : W u = μ • u := Module.End.mem_eigenspace_iff.mp hu
    have hμ_pos : 0 < μ := by
      have h1 : ‖ι u‖ ^ 2 = μ * ‖u‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, ← hW_inner,
        heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hu0 (hι_inj (h0.trans ι.map_zero.symm))), sq_nonneg ‖u‖]
    have hcoeff (n : Fin d → ℕ) : (σSq n - μ) * ⟪b n, u⟫_ℝ = 0 := by
      rw [sub_mul, sub_eq_zero, ← real_inner_smul_left, hb n, smul_comm, ← hW_eS n, ← map_smul,
        ← hb n, hW_inner, real_inner_comm, ← hW_inner, heig, real_inner_smul_left]
      rw [real_inner_comm]
    have hF : {k : Fin d → ℕ | σSq k = μ}.Finite := (hσ_fin hμ_pos).subset fun _ hk ↦ hk.symm.le
    have hu_eq : u = ∑ n ∈ hF.toFinset, ⟪b n, u⟫_ℝ • b n := by
      apply b.repr.injective; ext m; rw [b.repr_apply_apply, map_sum, lp.coeFn_sum,
        Finset.sum_apply]; simp_rw [map_smul, b.repr_self, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.single_apply, Pi.single_apply]
      by_cases hm : m ∈ hF.toFinset
      · rw [Finset.sum_eq_single m (fun _ _ hnm ↦ by simp [hnm.symm]) (fun h ↦ absurd hm h)]; simp
      · rw [(mul_eq_zero.mp (hcoeff m)).resolve_left
          (sub_ne_zero.mpr fun h ↦ hm (hF.mem_toFinset.mpr h)), Finset.sum_eq_zero]
        intro n hn; simp [(ne_of_mem_of_not_mem hn hm).symm]
    rw [hu_eq]; refine Submodule.sum_mem _ fun n hn ↦ ?_; rw [hb n, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hF.mem_toFinset.mp hn, rfl⟩)
  refine ⟨hesp, fun {u} hu ↦ ?_⟩
  rw [show (W u = μ • u) ↔ u ∈ Module.End.eigenspace (W : Module.End ℝ H) μ from
    (Module.End.mem_eigenspace_iff (f := (W : Module.End ℝ H))).symm, hesp]
  refine ⟨fun hm ↦ ⟨?_, hm⟩, fun h ↦ h.2⟩; by_contra! hn
  rw [(Set.eq_empty_iff_forall_notMem (s := {k : Fin d → ℕ | σSq k = μ})).mpr
    fun k hk ↦ hn k hk.symm, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
  exact hu hm
end Helpers

/-! ### Section 2: Eigenbasis and Spectral Characterization for `H¹_mix((0, 1)^d)` -/

section H1MixBasis

private lemma hasDerivAt_etaH1' (k : ℕ) (x : ℝ) : HasDerivAt (etaH1 k) (deriv (etaH1 k) x) x :=
  Differentiable.differentiableAt (by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [show etaH1 0 = fun _ ↦ 1 from funext etaH1_zero]; fun_prop
    · rw [show etaH1 k = fun y ↦ Real.sqrt 2 * Real.cos (Real.pi * k * y) from
        funext (etaH1_of_ne_zero hk)]; fun_prop) |>.hasDerivAt
private lemma continuous_deriv_etaH1 (k : ℕ) : Continuous (deriv (etaH1 k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show deriv (etaH1 0) = fun _ ↦ 0 from funext fun _ ↦ by simp [deriv_etaH1]]; fun_prop
  · rw [show deriv (etaH1 k) = fun x ↦ -Real.sqrt 2 * (Real.pi * k) * Real.sin (Real.pi * k * x)
      from funext fun _ ↦ by simp [deriv_etaH1, hk]]; fun_prop
private lemma inner_etaH1_eq_of_weakDeriv (k : ℕ) (sv0 sv1 : Lp ℝ 2 unitIntervalMeasure)
    (h : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (sv0 : ℝ → ℝ) (sv1 : ℝ → ℝ) 1) :
    ⟪etaH1Lp k, sv0⟫_ℝ = σH1Sq k * (⟪etaH1Lp k, sv0⟫_ℝ + ⟪etaH1DerivLp k, sv1⟫_ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : ⟪etaH1DerivLp 0, sv1⟫_ℝ = 0 := by
      rw [L2.inner_def]; exact integral_eq_zero_of_ae
        ((etaH1DerivLp_coeFn 0).mono fun y hy ↦ by simp [hy, deriv_etaH1])
    rw [h0, σH1Sq_apply]; simp
  · set lam : ℝ := Real.pi * (k : ℝ); let φ : ℝ → ℝ := deriv (etaH1 k)
    have h' : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (sv0 : ℝ → ℝ) (sv1 : ℝ → ℝ) 1 := by rwa [← unitOpenInterval_eq]
    have hu' : IntegrableOn (sv1 : ℝ → ℝ) (Set.Ioo 0 1) volume := by
      rw [IntegrableOn, ← unitIntervalMeasure_def]; exact (Lp.memLp sv1).integrable (by norm_num)
    obtain ⟨v, hv_cont, hv_ae⟩ := h'.exists_continuousOn_ae_eq hu'
    have hv_ae' : (sv0 : ℝ → ℝ) =ᵐ[unitIntervalMeasure] v := by
      rw [Filter.EventuallyEq, congrArg ae unitIntervalMeasure_def]; exact hv_ae
    have hφ_eq : φ = fun y ↦ -Real.sqrt 2 * lam * Real.sin (lam * y) :=
      funext fun y ↦ by simp [φ, deriv_etaH1, hk, lam]
    have hdφ : deriv φ = fun y ↦ -(lam ^ 2) * etaH1 k y := by
      rw [hφ_eq]; ext y
      have hd := (((Real.hasDerivAt_sin (lam * y)).comp y
        (by simpa using (hasDerivAt_id y).const_mul lam)).const_mul (-Real.sqrt 2 * lam)).deriv
      dsimp only [Function.comp_def] at hd; rw [hd, etaH1_of_ne_zero hk]; ring
    have hibp := h'.integral_deriv_smul_eq_sub hu' hv_cont hv_ae zero_le_one
      (by rw [hφ_eq]; fun_prop : ContDiff ℝ 1 φ)
    simp only [show φ 0 = 0 by simp [φ, deriv_etaH1, hk], show φ 1 = 0 by
      simp [φ, deriv_etaH1, hk, mul_comm Real.pi, Real.sin_nat_mul_pi],
      smul_eq_mul, zero_mul, sub_zero, hdφ] at hibp
    have hl2 : ⟪etaH1Lp k, sv0⟫_ℝ = ∫ y in (0 : ℝ)..1, etaH1 k y * v y := by
      rw [L2.inner_def, integral_congr_ae (g := fun y ↦ etaH1 k y * v y) (by
        filter_upwards [etaH1Lp_coeFn k, hv_ae'] with y h1 h2; simp [h1, h2, mul_comm]),
        integral_unitIntervalMeasure]
    have hd2 : ⟪etaH1DerivLp k, sv1⟫_ℝ = ∫ y in (0 : ℝ)..1, φ y * (sv1 : ℝ → ℝ) y := by
      rw [L2.inner_def, integral_congr_ae (g := fun y ↦ φ y * (sv1 : ℝ → ℝ) y)
        ((etaH1DerivLp_coeFn k).mono fun y h1 ↦ by simp [h1, φ, mul_comm]),
        integral_unitIntervalMeasure]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, ← hl2] at hibp
    rw [show ⟪etaH1DerivLp k, sv1⟫_ℝ = lam ^ 2 * ⟪etaH1Lp k, sv0⟫_ℝ by
      rw [hd2]; linarith [hibp], σH1Sq_apply]
    change _ = 1 / (1 + lam ^ 2) * _; field_simp [(by positivity : 1 + lam ^ 2 ≠ 0)]
private noncomputable def etaH1MixCoord {d : ℕ} (k : Fin d → ℕ) (α : Fin d → Bool) :
    Lp ℝ 2 (unitCubeMeasure d) :=
  TauCeti.L2piMul fun j : Fin d ↦ if α j then etaH1DerivLp (k j) else etaH1Lp (k j)
private lemma etaH1MixCoord_weakDeriv {d : ℕ} (k : Fin d → ℕ) (α : Fin d → Bool) (j : Fin d)
    (hj : α j = false) :
    TauCeti.HasWeakLineDerivOn volume (unitOpenCube d) (etaH1MixCoord k α : (Fin d → ℝ) → ℝ)
      (etaH1MixCoord k (Function.update α j true) : (Fin d → ℝ) → ℝ) (Pi.single j 1) := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_cube2 _, locallyIntegrableOn_cube2 _, fun φ ↦ ?_⟩
  simp_rw [smul_eq_mul, ← cube_lineDeriv_apply j φ]
  dsimp only [etaH1MixCoord]; rw [neg_eq_neg_one_mul]
  refine integral_testCube_prod_update j (TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ) φ
    etaH1Lp etaH1DerivLp etaH1 (fun n ↦ deriv (etaH1 n)) etaH1Lp_coeFn etaH1DerivLp_coeFn k α hj
    (-1) fun xhat ↦ ?_
  have hibp :=
    testFunction_split_ibp j φ xhat (hasDerivAt_etaH1' (k j)) (continuous_deriv_etaH1 (k j))
  simp_rw [← cube_lineDeriv_apply j φ] at hibp; linarith [hibp]

/-- The `k`-th tensor cosine eigenfunction lifted to `SobolevH1MixUnit d`. -/
noncomputable def etaH1MixSobolev (d : ℕ) (k : Fin d → ℕ) : SobolevH1MixUnit d :=
  ⟨WithLp.toLp 2 (etaH1MixCoord k),
    (mem_sobolevH1MixSubmodule_iff _).mpr fun α j hj ↦ etaH1MixCoord_weakDeriv k α j hj⟩

@[simp] theorem etaH1MixSobolev_apply (d : ℕ) (k : Fin d → ℕ) (α : Fin d → Bool) :
    (etaH1MixSobolev d k).1 α =
      TauCeti.L2piMul fun j : Fin d ↦ if α j then etaH1DerivLp (k j) else etaH1Lp (k j) := by rfl

theorem sobolevH1MixToL2_etaH1MixSobolev (d : ℕ) (k : Fin d → ℕ) :
    sobolevH1MixToL2 d (etaH1MixSobolev d k) = etaH1MixLp d k := by
  rw [sobolevH1MixToL2_apply, etaH1MixSobolev_apply, etaH1MixLp_def]; simp; congr

/-- Each `etaH1MixSobolev d k` is an eigenvector of `sobolevH1MixGramOp d` with eigenvalue
`σH1MixSq d k`. -/
theorem sobolevH1MixGramOp_etaH1MixSobolev (d : ℕ) (k : Fin d → ℕ) :
    sobolevH1MixGramOp d (etaH1MixSobolev d k) = σH1MixSq d k • etaH1MixSobolev d k := by
  rw [σH1MixSq_apply]
  exact mixGramOp_eigenvector_of_slice (sobolevH1MixToL2 d) (sobolevH1MixGramOp d)
    (sobolevH1MixGramOp_inner d) (fun u α ↦ u.1 α) (sobolevH1MixUnit_inner_eq d)
    (sobolevH1MixToL2_apply d) etaH1Lp etaH1DerivLp σH1Sq σH1Sq_pos k (etaH1MixSobolev d k)
    (etaH1MixSobolev_apply d k) fun v α j hj ψ ↦
      inner_etaH1_eq_of_weakDeriv (k j) _ _
        (TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
          ⟨inferInstance, locallyIntegrableOn_unit2 _, locallyIntegrableOn_unit2 _, fun φ₁ ↦ by
            have hv_weak := ((mem_sobolevH1MixSubmodule_iff v.1).mp v.2 α j hj)
              |>.integral_lineDeriv_smul_eq_neg_integral_smul (tensorTest j φ₁ ψ)
            simp only [smul_eq_mul, TauCeti.lineDeriv_one] at hv_weak ⊢
            rw [integral_test1D_deriv_sliceOp, hv_weak,
              ← inner_test1D_sliceOp j φ₁ ψ (v.1 (Function.update α j true)),
              integral_test1D_mul_L2]⟩)

private noncomputable def etaH1MixBasisAux (d : ℕ) :=
  mixGramOpHilbertBasis (sobolevH1MixToL2 d) (sobolevH1MixToL2_injective d)
    (sobolevH1MixGramOp d) (sobolevH1MixGramOp_inner d) (σH1MixSq d) (σH1MixSq_pos d)
    (etaH1MixSobolev d) (etaH1MixHilbertBasisL2 d)
    (fun k ↦ by rw [etaH1MixHilbertBasisL2_apply, sobolevH1MixToL2_etaH1MixSobolev])
    (sobolevH1MixGramOp_etaH1MixSobolev d)

/-- Complete orthonormal eigenbasis `{√(σ_k²) η_k}_{k : Fin d → ℕ}` of `H¹_mix((0, 1)^d)`. -/
noncomputable def etaH1MixHilbertBasisSobolev (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (SobolevH1MixUnit d) := (etaH1MixBasisAux d).1
@[simp] theorem etaH1MixHilbertBasisSobolev_apply (d : ℕ) (k : Fin d → ℕ) :
    etaH1MixHilbertBasisSobolev d k = Real.sqrt (σH1MixSq d k) • etaH1MixSobolev d k :=
  (etaH1MixBasisAux d).2 k

theorem sobolevH1MixGramOp_eigenspace_eq (d : ℕ) (μ : ℝ) :
    Module.End.eigenspace (sobolevH1MixGramOp d : Module.End ℝ (SobolevH1MixUnit d)) μ =
      Submodule.span ℝ (etaH1MixSobolev d '' {k : Fin d → ℕ | σH1MixSq d k = μ}) :=
  (mixGramOp_spectral _ (sobolevH1MixToL2_injective d) _ (sobolevH1MixGramOp_inner d) _
    (finite_setOf_le_σH1MixSq d) _ (sobolevH1MixGramOp_etaH1MixSobolev d) _
    (etaH1MixHilbertBasisSobolev_apply d) μ).1

theorem sobolevH1MixGramOp_eigenpair_iff {d : ℕ} {u : SobolevH1MixUnit d} (hu : u ≠ 0) (μ : ℝ) :
    sobolevH1MixGramOp d u = μ • u ↔
      (∃ k : Fin d → ℕ, μ = σH1MixSq d k) ∧
        u ∈ Submodule.span ℝ (etaH1MixSobolev d '' {k : Fin d → ℕ | σH1MixSq d k = μ}) :=
  (mixGramOp_spectral _ (sobolevH1MixToL2_injective d) _ (sobolevH1MixGramOp_inner d) _
    (finite_setOf_le_σH1MixSq d) _ (sobolevH1MixGramOp_etaH1MixSobolev d) _
    (etaH1MixHilbertBasisSobolev_apply d) μ).2 hu

end H1MixBasis

/-! ### Section 3: Eigenbasis and Spectral Characterization for `H²_mix((0, 1)^d)` -/

section H2MixBasis

private lemma exists_sobolevH2_of_test2 (u₀ u₂ : Lp ℝ 2 unitIntervalMeasure)
    (h : ∀ φ₁ : 𝓓(unitOpenInterval, ℝ),
      (∫ y, deriv (deriv (φ₁ : ℝ → ℝ)) y * (u₀ : ℝ → ℝ) y) =
        ∫ y, (φ₁ : ℝ → ℝ) y * (u₂ : ℝ → ℝ) y) :
    ∃ u : SobolevH2Unit, sobolevH2ToL2 u = u₀ ∧ sobolevH2Deriv2L2 u = u₂ := by
  have hu₂_intOn : IntegrableOn (u₂ : ℝ → ℝ) (Set.Ioo 0 1) volume := by
    rw [IntegrableOn, ← unitIntervalMeasure_def]; exact (Lp.memLp u₂).integrable (by norm_num)
  let U₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (Set.Ioo (0 : ℝ) 1).indicator (u₂ : ℝ → ℝ) s
  have hU₁_cont : Continuous U₁ := intervalIntegral.continuous_primitive
    (fun _ _ ↦ (hu₂_intOn.integrable_indicator measurableSet_Ioo).intervalIntegrable) 0
  have hU₁_weak : TauCeti.HasWeakLineDerivOn volume unitOpenInterval U₁ (u₂ : ℝ → ℝ) 1 := by
    rw [unitOpenInterval_eq]
    exact (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hu₂_intOn.congr_fun
      (fun _ hx ↦ (Set.indicator_of_mem hx _).symm) measurableSet_Ioo)).congr_ae_deriv
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Set.indicator_of_mem hx _)
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := β.normed volume; have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [ρ]; rw [β.tsupport_normed_eq, show β.rOut = (1 / 4 : ℝ) by rfl,
      Real.closedBall_eq_Icc]; exact Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  let ρt : 𝓓(unitOpenInterval, ℝ) := ⟨ρ, hρ, hρc, by rwa [unitOpenInterval_coe]⟩
  let c : ℝ := (∫ y, ρ y * U₁ y) + ∫ y, deriv ρ y * (u₀ : ℝ → ℝ) y
  let w₁ : ℝ → ℝ := fun y ↦ U₁ y - c
  have hw₁_cont : Continuous w₁ := hU₁_cont.sub continuous_const
  let u₁ : Lp ℝ 2 unitIntervalMeasure := continuousToL2Unit hw₁_cont
  have hu₁_ae : (u₁ : ℝ → ℝ) =ᵐ[unitIntervalMeasure] w₁ := continuousToL2Unit_coeFn hw₁_cont
  have hw₁_weak_u2 :
      TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u₁ : ℝ → ℝ) (u₂ : ℝ → ℝ) 1 :=
    ((hU₁_weak.sub (TauCeti.hasWeakLineDerivOn_const c)).congr_ae_deriv
      (Filter.Eventually.of_forall fun _ ↦ sub_zero _)).congr_ae
      (by rw [unitOpenInterval_coe, ← unitIntervalMeasure_def]; exact hu₁_ae.symm)
  have hu₀_weak_w1 :
      TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u₀ : ℝ → ℝ) (u₁ : ℝ → ℝ) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, locallyIntegrableOn_unit2 u₀, locallyIntegrableOn_unit2 u₁, fun g ↦ ?_⟩
    have hgi := g.continuous.integrable_of_hasCompactSupport (μ := volume) g.hasCompactSupport
    obtain ⟨χ, hχ, hχs, hχd⟩ := (g.contDiff.sub (contDiff_const.mul hρ))
      |>.exists_contDiff_deriv_eq_of_integral_eq_zero ((tsupport_sub _ _).trans (Set.union_subset
        (unitOpenInterval_coe ▸ g.tsupport_subset) (tsupport_mul_subset_right.trans hρs))) (by
          rw [integral_sub hgi ((hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul _),
            integral_const_mul, β.integral_normed, mul_one, sub_self])
    let χt : 𝓓(unitOpenInterval, ℝ) := ⟨χ, hχ, isCompact_Icc.of_isClosed_subset
      (isClosed_tsupport χ) (hχs.trans Set.Ioo_subset_Icc_self), by rwa [unitOpenInterval_coe]⟩
    have hd_χ : deriv (deriv χ) =
        fun y ↦ deriv (g : ℝ → ℝ) y - (∫ z, (g : ℝ → ℝ) z) * deriv ρ y := by
      rw [hχd]; exact funext fun y ↦ ((g.contDiff.differentiable (by simp) y).hasDerivAt.sub
        ((hρ.differentiable (by simp) y).hasDerivAt.const_mul _)).deriv
    have hint_d (f : 𝓓(unitOpenInterval, ℝ)) :
        Integrable (fun y ↦ deriv (f : ℝ → ℝ) y * (u₀ : ℝ → ℝ) y) := by
      simpa [test1D_lineDeriv_apply, smul_eq_mul] using TestFunction.integrable_smul
        (TestFunction.lineDerivCLM ℝ 1 f : 𝓓(unitOpenInterval, ℝ)) (locallyIntegrableOn_unit2 u₀)
    have hρi : Integrable (fun y ↦ deriv ρ y * (u₀ : ℝ → ℝ) y) := hint_d ρt
    have hL_split : (∫ y, deriv (deriv χ) y * (u₀ : ℝ → ℝ) y) =
        (∫ y, deriv (g : ℝ → ℝ) y * (u₀ : ℝ → ℝ) y) -
          (∫ z, (g : ℝ → ℝ) z) * ∫ y, deriv ρ y * (u₀ : ℝ → ℝ) y := by
      simp_rw [hd_χ, sub_mul, mul_assoc]
      rw [integral_sub (hint_d g) (hρi.const_mul _), integral_const_mul]
    have hU₁_weak_eq := hU₁_weak.integral_lineDeriv_smul_eq_neg_integral_smul χt
    change (∫ y, lineDeriv ℝ χ y 1 * U₁ y) = -∫ y, χ y * (u₂ : ℝ → ℝ) y at hU₁_weak_eq
    simp only [TauCeti.lineDeriv_one, hχd] at hU₁_weak_eq
    have higU : Integrable (fun y ↦ (g : ℝ → ℝ) y * U₁ y) :=
      (g.continuous.mul hU₁_cont).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
    have hρU : Integrable (fun y ↦ ρ y * U₁ y) :=
      (hρ.continuous.mul hU₁_cont).integrable_of_hasCompactSupport hρc.mul_right
    have hR1 : (∫ y, ((g : ℝ → ℝ) y - (∫ z, (g : ℝ → ℝ) z) * ρ y) * U₁ y) =
        (∫ y, (g : ℝ → ℝ) y * U₁ y) - (∫ z, (g : ℝ → ℝ) z) * ∫ y, ρ y * U₁ y := by
      simp_rw [sub_mul, mul_assoc]; rw [integral_sub higU (hρU.const_mul _), integral_const_mul]
    have hu₁_int : (∫ y, (g : ℝ → ℝ) y * (u₁ : ℝ → ℝ) y) =
        (∫ y, (g : ℝ → ℝ) y * U₁ y) - (∫ z, (g : ℝ → ℝ) z) * c := by
      rw [integral_test1D_mul_L2, L2.inner_def, integral_congr_ae
        (g := fun y ↦ (g : ℝ → ℝ) y * w₁ y) (by
          filter_upwards [test1DToLp_coeFn g, hu₁_ae] with y h1 h2; simp [h1, h2, mul_comm]),
        unitIntervalMeasure_def, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hy
            (unitOpenInterval_coe ▸ g.tsupport_subset h')]]
      simp_rw [w₁, mul_sub]; rw [integral_sub higU (hgi.mul_const c), integral_mul_const]
    have hχ_eq : (∫ y, deriv (deriv χ) y * (u₀ : ℝ → ℝ) y) = ∫ y, χ y * (u₂ : ℝ → ℝ) y := h χt
    simp only [smul_eq_mul, TauCeti.lineDeriv_one]; rw [hu₁_int]
    dsimp only [c] at *; linarith [hχ_eq, hL_split, hU₁_weak_eq, hR1]
  exact ⟨sobolevH2Mk u₀ u₁ u₂ hu₀_weak_w1 hw₁_weak_u2,
    sobolevH2ToL2_mk _ _ _ _ _, sobolevH2Deriv2L2_mk _ _ _ _ _⟩
private noncomputable def etaH2MixCoord {d : ℕ} (k : Fin d → ℕ) (α : Fin d → Bool) :
    Lp ℝ 2 (unitCubeMeasure d) :=
  TauCeti.L2piMul fun j : Fin d ↦ if α j then etaH2D2Lp (k j) else etaH2Lp (k j)
private lemma etaH2MixCoord_weakDeriv2 {d : ℕ} (k : Fin d → ℕ) (α : Fin d → Bool) (j : Fin d)
    (hj : α j = false) (φ : 𝓓(unitOpenCube d, ℝ)) :
    (∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1))
        x (Pi.single j 1) * (etaH2MixCoord k α : (Fin d → ℝ) → ℝ) x) =
      ∫ x, (φ : (Fin d → ℝ) → ℝ) x *
        (etaH2MixCoord k (Function.update α j true) : (Fin d → ℝ) → ℝ) x := by
  let φ' : 𝓓(unitOpenCube d, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ
  let φ'' : 𝓓(unitOpenCube d, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j 1) φ'
  have hφ'' (x) : (φ'' : _ → ℝ) x =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (Pi.single j 1)) x (Pi.single j 1) := by
    rw [cube_lineDeriv_apply, show (φ' : _ → ℝ) = fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y
      (Pi.single j 1) from funext (cube_lineDeriv_apply j φ)]
  simp_rw [← hφ'']; dsimp only [etaH2MixCoord]; rw [← one_mul (∫ x, (φ : _ → ℝ) x * _)]
  refine integral_testCube_prod_update j φ'' φ etaH2Lp etaH2D2Lp etaH2 etaH2D2
    etaH2Lp_coeFn etaH2D2Lp_coeFn k α hj 1 fun xhat ↦ ?_
  have h1 := testFunction_split_ibp j φ' xhat (hasDerivAt_etaH2 (k j)) (continuous_etaH2D1 (k j))
  have h2 := testFunction_split_ibp j φ xhat (hasDerivAt_etaH2D1 (k j)) (continuous_etaH2D2 (k j))
  simp_rw [← cube_lineDeriv_apply j φ'] at h1; simp_rw [← cube_lineDeriv_apply j φ] at h2
  linarith [h1, h2]

/-- The `k`-th tensor `H²` eigenfunction lifted to `SobolevH2MixUnit d`. -/
noncomputable def etaH2MixSobolev (d : ℕ) (k : Fin d → ℕ) : SobolevH2MixUnit d :=
  ⟨WithLp.toLp 2 (etaH2MixCoord k),
    (mem_sobolevH2MixSubmodule_iff _).mpr fun α j hj φ ↦ etaH2MixCoord_weakDeriv2 k α j hj φ⟩

@[simp] theorem etaH2MixSobolev_apply (d : ℕ) (k : Fin d → ℕ) (α : Fin d → Bool) :
    (etaH2MixSobolev d k).1 α =
      TauCeti.L2piMul fun j : Fin d ↦ if α j then etaH2D2Lp (k j) else etaH2Lp (k j) := by rfl

theorem sobolevH2MixToL2_etaH2MixSobolev (d : ℕ) (k : Fin d → ℕ) :
    sobolevH2MixToL2 d (etaH2MixSobolev d k) = etaH2MixLp d k := by
  rw [sobolevH2MixToL2_apply, etaH2MixSobolev_apply, etaH2MixLp_def]; simp; congr

/-- Each `etaH2MixSobolev d k` is an eigenvector of `sobolevH2MixGramOp d` with eigenvalue
`σH2MixSq d k`. -/
theorem sobolevH2MixGramOp_etaH2MixSobolev (d : ℕ) (k : Fin d → ℕ) :
    sobolevH2MixGramOp d (etaH2MixSobolev d k) = σH2MixSq d k • etaH2MixSobolev d k := by
  rw [σH2MixSq_apply]
  exact mixGramOp_eigenvector_of_slice (sobolevH2MixToL2 d) (sobolevH2MixGramOp d)
    (sobolevH2MixGramOp_inner d) (fun u α ↦ u.1 α) (sobolevH2MixUnit_inner_eq d)
    (sobolevH2MixToL2_apply d) etaH2Lp etaH2D2Lp σH2Sq σH2Sq_pos k (etaH2MixSobolev d k)
    (etaH2MixSobolev_apply d k) fun v α j hj ψ ↦ by
      obtain ⟨sv, hsv0, hsv2⟩ := exists_sobolevH2_of_test2 (sliceOp j (testHatToLp j ψ) (v.1 α))
        (sliceOp j (testHatToLp j ψ) (v.1 (Function.update α j true))) fun φ₁ ↦ by
          have h1 := integral_test1D_deriv_sliceOp j (TestFunction.lineDerivCLM ℝ 1 φ₁) ψ (v.1 α)
          rw [funext (test1D_lineDeriv_apply φ₁), tensorTest_lineDeriv_1D] at h1
          rw [h1, ((mem_sobolevH2MixSubmodule_iff v.1).mp v.2) α j hj (tensorTest j φ₁ ψ),
            ← inner_test1D_sliceOp j φ₁ ψ (v.1 (Function.update α j true)),
            integral_test1D_mul_L2]
      have heig2 := congrArg (⟪·, sv⟫_ℝ) (sobolevH2GramOp_etaH2Sobolev (k j))
      rwa [sobolevH2GramOp_inner, real_inner_smul_left, sobolevH2Unit_inner_eq,
        sobolevH2ToL2_etaH2Sobolev, sobolevH2Deriv2L2_etaH2Sobolev, hsv0, hsv2] at heig2

private noncomputable def etaH2MixBasisAux (d : ℕ) :=
  mixGramOpHilbertBasis (sobolevH2MixToL2 d) (sobolevH2MixToL2_injective d)
    (sobolevH2MixGramOp d) (sobolevH2MixGramOp_inner d) (σH2MixSq d) (σH2MixSq_pos d)
    (etaH2MixSobolev d) (etaH2MixHilbertBasisL2 d)
    (fun k ↦ by rw [etaH2MixHilbertBasisL2_apply, sobolevH2MixToL2_etaH2MixSobolev])
    (sobolevH2MixGramOp_etaH2MixSobolev d)

/-- Complete orthonormal eigenbasis `{√(σ_k²) η_k}_{k : Fin d → ℕ}` of `H²_mix((0, 1)^d)`. -/
noncomputable def etaH2MixHilbertBasisSobolev (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (SobolevH2MixUnit d) := (etaH2MixBasisAux d).1
@[simp] theorem etaH2MixHilbertBasisSobolev_apply (d : ℕ) (k : Fin d → ℕ) :
    etaH2MixHilbertBasisSobolev d k = Real.sqrt (σH2MixSq d k) • etaH2MixSobolev d k :=
  (etaH2MixBasisAux d).2 k

theorem sobolevH2MixGramOp_eigenspace_eq (d : ℕ) (μ : ℝ) :
    Module.End.eigenspace (sobolevH2MixGramOp d : Module.End ℝ (SobolevH2MixUnit d)) μ =
      Submodule.span ℝ (etaH2MixSobolev d '' {k : Fin d → ℕ | σH2MixSq d k = μ}) :=
  (mixGramOp_spectral _ (sobolevH2MixToL2_injective d) _ (sobolevH2MixGramOp_inner d) _
    (finite_setOf_le_σH2MixSq d) _ (sobolevH2MixGramOp_etaH2MixSobolev d) _
    (etaH2MixHilbertBasisSobolev_apply d) μ).1

theorem sobolevH2MixGramOp_eigenpair_iff {d : ℕ} {u : SobolevH2MixUnit d} (hu : u ≠ 0) (μ : ℝ) :
    sobolevH2MixGramOp d u = μ • u ↔
      (∃ k : Fin d → ℕ, μ = σH2MixSq d k) ∧
        u ∈ Submodule.span ℝ (etaH2MixSobolev d '' {k : Fin d → ℕ | σH2MixSq d k = μ}) :=
  (mixGramOp_spectral _ (sobolevH2MixToL2_injective d) _ (sobolevH2MixGramOp_inner d) _
    (finite_setOf_le_σH2MixSq d) _ (sobolevH2MixGramOp_etaH2MixSobolev d) _
    (etaH2MixHilbertBasisSobolev_apply d) μ).2 hu

end H2MixBasis

end Papers.arxiv_2204_04436
