module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v1),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2201_01422.SystemModel

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Realify
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Radar Sensing Mutual Information and Water-Filling Waveform Optimization

Formalization in Lean 4 under standard Lean axioms of the radar sensing signal model, conditional
sensing mutual information, complex Hadamard determinant inequality, maximal achievable sensing
rate, water-filling power allocation, optimal waveform characterization, and transmit-power
monotonicity for Ouyang, Liu, and Yang, "On the Performance of Uplink ISAC Systems"
(`arXiv:2201.01422v1`).

## Main declarations
- **Sensing signal, target response & mutual information**: `targetResponseMatrix`,
  `targetResponseMatrix_def`, `targetResponseMatrix_apply`, `sensingSignalMatrix`,
  `sensingSignalMatrix_def`, `sensingSignalMatrix_apply`, `sensingRateDet`, `sensingRateDet_def`,
  `sensingMutualInfo_eq`, `sensingMutualInfo_targetResponseMatrix_eq`, `maxSensingRate`,
  `maxSensingRate_def`, `sortedEigenvalues`, `sortedEigenvalues_antitone`,
  `sortedEigenvalues_pos`, `sortedEigenvectorBasis`, `sortedEigenvectorUnitary`,
  `spectral_theorem_sorted`.
- **Complex Hadamard inequality & water-filling optimization**: `det_re_le_prod_diag_of_posDef`,
  `det_re_eq_prod_diag_iff_of_posDef`, `waterFillingPower`, `waterFillingPower_def`,
  `waterFillingPower_apply`, `existsUnique_waterFillingLevel`, `waterFillingAlloc`,
  `waterFillingAlloc_def`, `waterFillingAlloc_nonneg`, `waterFillingAlloc_of_nonpos`,
  `waterFillingAlloc_eq_waterFillingPower`, `sum_waterFillingAlloc`, `waterFillingAlloc_mono`,
  `optimalSensingRateFormula`, `optimalSensingRateFormula_def`, `canonicalOptimalWaveform`,
  `canonicalOptimalWaveform_def`, `maxSensingRate_eq_waterFilling`,
  `achieves_maxSensingRate_iff`, `maxSensingRate_zero`, `maxSensingRate_strictMono_ps`.

## Source correspondence
- Section II & Section IV (eqs. (9)–(12), Theorem 3): target response matrix `targetResponseMatrix`,
  post-SIC radar sensing observation `sensingSignalMatrix`, conditional sensing mutual information
  `sensingMutualInfo_eq` and `sensingMutualInfo_targetResponseMatrix_eq`, maximal sensing rate
  `maxSensingRate`, water-filling characterization `maxSensingRate_eq_waterFilling` and
  `achieves_maxSensingRate_iff`, and power monotonicity `waterFillingAlloc_mono` and
  `maxSensingRate_strictMono_ps`.
- Appendix C: complex Hadamard inequality (`det_re_le_prod_diag_of_posDef`,
  `det_re_eq_prod_diag_iff_of_posDef`) and water-filling optimality (`waterFilling_sum_log_le`,
  `sensingRateDet_le_optimal`).

-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. Sensing Signal, Sensing Mutual Information, and Maximal Sensing Rate -/

section SensingMutualInfo

/-- Target response matrix `G = (Gᴴ)ᴴ = (Q R_T^{1/2})ᴴ ∈ ℂ^{M × N}`. -/
def targetResponseMatrix {N M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  (targetResponseConjTranspose R_T Q)ᴴ
/-- Definitional unfolding of `targetResponseMatrix`. -/
theorem targetResponseMatrix_def {N M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) :
    targetResponseMatrix R_T Q = (targetResponseConjTranspose R_T Q)ᴴ := by rfl
/-- Entrywise evaluation of `targetResponseMatrix`. -/
@[simp] theorem targetResponseMatrix_apply {N M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (n : Fin N) :
    targetResponseMatrix R_T Q m n = star (targetResponseConjTranspose R_T Q n m) := by rfl
/-- Post-SIC radar sensing signal matrix `Y_s = Gᴴ S + N ∈ ℂ^{N × L}`. -/
def sensingSignalMatrix {N M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (N_mat : Matrix (Fin N) (Fin L) ℂ) : Matrix (Fin N) (Fin L) ℂ :=
  targetResponseConjTranspose R_T Q * S + N_mat
/-- Definitional unfolding of `sensingSignalMatrix`. -/
theorem sensingSignalMatrix_def {N M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (N_mat : Matrix (Fin N) (Fin L) ℂ) :
    sensingSignalMatrix R_T Q S N_mat = targetResponseConjTranspose R_T Q * S + N_mat := by rfl
/-- Entrywise evaluation of `sensingSignalMatrix`. -/
@[simp] theorem sensingSignalMatrix_apply {N M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (N_mat : Matrix (Fin N) (Fin L) ℂ) (n : Fin N) (l : Fin L) :
    sensingSignalMatrix R_T Q S N_mat n l =
      (targetResponseConjTranspose R_T Q * S) n l + N_mat n l := by rfl
/-- Deterministic sensing rate `(N / L') * log₂ det(I_L + Sᴴ R_T S)` for waveform `S`. -/
def sensingRateDet {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (N L' : ℕ) : ℝ :=
  ((N : ℝ) / (L' : ℝ)) * Real.logb 2 ((1 + Sᴴ * R_T * S).det).re
/-- Definitional unfolding of `sensingRateDet`. -/
theorem sensingRateDet_def {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N L' : ℕ) :
    sensingRateDet R_T S N L' =
      ((N : ℝ) / (L' : ℝ)) * Real.logb 2 ((1 + Sᴴ * R_T * S).det).re := by rfl
/-- Maximal achievable sensing rate `R_s` under average transmit power budget `p_s`. -/
def maxSensingRate {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (ps : ℝ) (N L : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ S : Matrix (Fin M) (Fin L) ℂ,
    (S * Sᴴ).trace.re ≤ ps ∧ r = sensingRateDet R_T S N L}
/-- Definitional unfolding of `maxSensingRate`. -/
theorem maxSensingRate_def {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (ps : ℝ) (N L : ℕ) :
    maxSensingRate R_T ps N L =
      sSup {r : ℝ | ∃ S : Matrix (Fin M) (Fin L) ℂ,
        (S * Sᴴ).trace.re ≤ ps ∧ r = sensingRateDet R_T S N L} := by rfl
private lemma posDef_one_add_posSemidef {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : (1 + A).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.PosDef.one (n := n)).isHermitian.add hA.isHermitian) fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg ((Matrix.PosDef.one (n := n)).dotProduct_mulVec_pos hx)
    (hA.dotProduct_mulVec_nonneg x)
private lemma posSemidef_mul_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * Aᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

private lemma re_det_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : 0 < (A.det).re := by
  have hdet : A.det = ((∏ i : n, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    simpa [Complex.ofReal_prod] using hA.isHermitian.det_eq_prod_eigenvalues
  rw [hdet, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

private lemma one_le_re_det_one_add_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) : 1 ≤ ((1 + P).det).re := by
  let H := (posDef_one_add_posSemidef hP).isHermitian
  have heig : ∀ i : Fin n, 1 ≤ H.eigenvalues i := fun i ↦ by
    let v : Fin n → ℂ := ⇑(H.eigenvectorBasis i)
    have hmul : (1 + P) *ᵥ v = H.eigenvalues i • v := H.mulVec_eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      rw [← dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, H.eigenvectorBasis.orthonormal.1 i]; norm_num
    have hquad : star v ⬝ᵥ ((1 + P) *ᵥ v) = (H.eigenvalues i : ℂ) := by
      calc star v ⬝ᵥ ((1 + P) *ᵥ v) = star v ⬝ᵥ (H.eigenvalues i • v) := by rw [hmul]
        _ = (H.eigenvalues i : ℂ) * (star v ⬝ᵥ v) := by
              simp only [dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (H.eigenvalues i : ℂ) := by rw [hv_norm, mul_one]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, hv_norm] at hquad
    have hre := congrArg Complex.re hquad
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    have hnn : 0 ≤ (star v ⬝ᵥ P *ᵥ v).re :=
      (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v)).1
    linarith
  have hdet : (1 + P).det = ((∏ i : Fin n, H.eigenvalues i : ℝ) : ℂ) := by
    simpa [H, Complex.ofReal_prod] using H.det_eq_prod_eigenvalues
  rw [hdet, Complex.ofReal_re]
  suffices ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, H.eigenvalues i from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (heig a) ih

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  have _ : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine le_antisymm (InformationTheory.klDiv_map_le _ _ e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma map_uncurry_properComplex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] :
    (Measure.pi (fun _ : I ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : J → ℂ) 1)).map
      (fun X : I → J → ℂ ↦ fun p : I × J ↦ X p.1 p.2) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : I × J → ℂ) 1 := by
  simp only [properComplexGaussianMeasure_zero_one_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp
      (measurable_pi_apply p.1)) (MeasurableSet.univ_pi hs),
    show (fun X : I → J → ℂ ↦ fun p : I × J ↦ X p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : I ↦ Set.univ.pi (fun j : J ↦ s (i, j))) from by
      ext X; simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall], Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : I × J ↦ stdComplexGaussianMeasure (s p)).symm

private lemma measurePreserving_transpose_pi {L N : ℕ} :
    MeasurePreserving (fun (N_raw : Fin L → Fin N → ℂ) (n : Fin N) (l : Fin L) ↦ N_raw l n)
      (Measure.pi fun _ : Fin L ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1)
      (Measure.pi fun _ : Fin N ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L → ℂ) 1) := by
  let γN := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  let γL := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  let e₁ : (Fin L → Fin N → ℂ) ≃ᵐ (Fin L × Fin N → ℂ) :=
    { toFun := fun X p ↦ X p.1 p.2, invFun := fun Y l n ↦ Y (l, n),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      measurable_toFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1),
      measurable_invFun := measurable_pi_iff.mpr fun l ↦
        measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (l, n) }
  let e₃ : (Fin N × Fin L → ℂ) ≃ᵐ (Fin N → Fin L → ℂ) :=
    { toFun := fun Y n l ↦ Y (n, l), invFun := fun X p ↦ X p.1 p.2,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      measurable_toFun := measurable_pi_iff.mpr fun n ↦
        measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (n, l),
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hmp₁ : MeasurePreserving e₁ (Measure.pi fun _ : Fin L ↦ γN)
      (Measure.pi fun _ : Fin L × Fin N ↦ stdComplexGaussianMeasure) :=
    ⟨e₁.measurable, by
      change (Measure.pi fun _ : Fin L ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun X : Fin L → Fin N → ℂ ↦ fun p : Fin L × Fin N ↦ X p.1 p.2) = _
      rw [map_uncurry_properComplex, properComplexGaussianMeasure_zero_one_eq_pi]⟩
  have hmp₃_inv : MeasurePreserving e₃.symm (Measure.pi fun _ : Fin N ↦ γL)
      (Measure.pi fun _ : Fin N × Fin L ↦ stdComplexGaussianMeasure) :=
    ⟨e₃.symm.measurable, by
      change (Measure.pi fun _ : Fin N ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L → ℂ) 1).map
        (fun X : Fin N → Fin L → ℂ ↦ fun p : Fin N × Fin L ↦ X p.1 p.2) = _
      rw [map_uncurry_properComplex, properComplexGaussianMeasure_zero_one_eq_pi]⟩
  exact hmp₃_inv.symm.comp ((measurePreserving_piCongrLeft
    (fun _ : Fin N × Fin L ↦ stdComplexGaussianMeasure) (Equiv.prodComm (Fin L) (Fin N))).comp hmp₁)

private lemma mutualInfo_pi_const {N : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    InformationTheory.mutualInfo
      ((Measure.pi (fun _ : Fin N ↦ ρ)).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin N))) =
      (N : ℝ≥0∞) * InformationTheory.mutualInfo ρ := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin N)
  let μ := Measure.pi (fun _ : Fin N ↦ ρ)
  have hfst : (μ.map e).fst = Measure.pi (fun _ : Fin N ↦ ρ.fst) := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    change μ.map (fun z n ↦ (z n).1) = _
    rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]; rfl
  have hsnd : (μ.map e).snd = Measure.pi (fun _ : Fin N ↦ ρ.snd) := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    change μ.map (fun z n ↦ (z n).2) = _
    rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]; rfl
  have hprod : (Measure.pi (fun _ : Fin N ↦ ρ.fst)).prod (Measure.pi (fun _ : Fin N ↦ ρ.snd)) =
      (Measure.pi (fun _ : Fin N ↦ ρ.fst.prod ρ.snd)).map e :=
    (measurePreserving_arrowProdEquivProdArrow α β (Fin N)
      (fun _ ↦ ρ.fst) (fun _ ↦ ρ.snd)).map_eq.symm
  rw [InformationTheory.mutualInfo_def, hfst, hsnd, hprod, klDiv_map_measurableEquiv _ _ e,
    InformationTheory.klDiv_pi_eq_multiInfo_add_sum, InformationTheory.multiInfo_pi, zero_add]
  have heval : ∀ i : Fin N,
      InformationTheory.klDiv (μ.map (Function.eval i)) (ρ.fst.prod ρ.snd) =
        InformationTheory.mutualInfo ρ := fun i ↦ by
    rw [(measurePreserving_eval (fun _ : Fin N ↦ ρ) i).map_eq, InformationTheory.mutualInfo_def]
  rw [Finset.sum_congr rfl (fun i _ ↦ heval i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma mutualInfo_properComplex_block {M L : ℕ} (A : Matrix (Fin L) (Fin M) ℂ) :
    InformationTheory.mutualInfo
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L → ℂ) 1) |>.map
        fun p : (Fin M → ℂ) × (Fin L → ℂ) ↦ (A *ᵥ p.1 + p.2, p.1)) =
      ENNReal.ofReal (Real.log ((1 + A * Aᴴ).det).re) := by
  open TauCeti TauCeti.Probability in
  let γM := properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  let γL := properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  let γML := properComplexGaussianMeasure (0 : Fin M ⊕ Fin L → ℂ) 1
  let ρ₁ := (γM.prod γL).map (fun p : (Fin M → ℂ) × (Fin L → ℂ) ↦ (A *ᵥ p.1 + p.2, p.1))
  let ρ₂ := ρ₁.map Prod.swap
  let eSum : (Fin M ⊕ Fin L → ℂ) ≃ᵐ (Fin M → ℂ) × (Fin L → ℂ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin M ⊕ Fin L ↦ ℂ)
  have heSum₁ : ∀ w : Fin M ⊕ Fin L → ℂ, (eSum w).1 = w ∘ Sum.inl := fun _ ↦ rfl
  have heSum₂ : ∀ w : Fin M ⊕ Fin L → ℂ, (eSum w).2 = w ∘ Sum.inr := fun _ ↦ rfl
  have hγML_map : γML.map eSum = γM.prod γL := by
    simpa [γML, γM, γL, eSum, properComplexGaussianMeasure_zero_one_eq_pi] using
      (measurePreserving_sumPiEquivProdPi
        (fun _ : Fin M ⊕ Fin L ↦ stdComplexGaussianMeasure)).map_eq
  let L_blk : Matrix (Fin M ⊕ Fin L) (Fin M ⊕ Fin L) ℂ := Matrix.fromBlocks 1 0 A 1
  let Cov₁ : Matrix (Fin M ⊕ Fin L) (Fin M ⊕ Fin L) ℂ := L_blk * 1 * L_blkᴴ
  let Cov₂ : Matrix (Fin M ⊕ Fin L) (Fin M ⊕ Fin L) ℂ := Matrix.fromBlocks 1 0 0 (1 + A * Aᴴ)
  have hρ₂_eq : ρ₂ = (properComplexGaussianMeasure 0 Cov₁).map eSum := by
    have haff := map_affine_properComplexGaussianMeasure (0 : Fin M ⊕ Fin L → ℂ)
      (Matrix.PosSemidef.one (n := Fin M ⊕ Fin L)) L_blk 0
    simp only [Matrix.mulVec_zero, add_zero] at haff
    dsimp only [ρ₂, ρ₁]
    rw [← haff, Measure.map_map (by fun_prop) (by fun_prop), ← hγML_map,
      Measure.map_map (by fun_prop) eSum.measurable, Measure.map_map eSum.measurable (by fun_prop)]
    congr 1; funext z; dsimp only [Function.comp_apply, Prod.swap]; ext i
    · change (eSum z).1 i = (eSum (L_blk *ᵥ z)).1 i
      rw [heSum₁, heSum₁]; simp [L_blk, Matrix.fromBlocks_mulVec]
    · change (A *ᵥ (eSum z).1 + (eSum z).2) i = (eSum (L_blk *ᵥ z)).2 i
      rw [heSum₁, heSum₂, heSum₂]; simp [L_blk, Matrix.fromBlocks_mulVec]
  have h1AA : (1 + A * Aᴴ).PosDef := posDef_one_add_posSemidef (posSemidef_mul_conjTranspose A)
  have h1AA_sqrt : CFC.sqrt (1 + A * Aᴴ) * (CFC.sqrt (1 + A * Aᴴ))ᴴ = 1 + A * Aᴴ := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + A * Aᴴ))).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ h1AA.posSemidef.nonneg]
  let D_blk : Matrix (Fin M ⊕ Fin L) (Fin M ⊕ Fin L) ℂ :=
    Matrix.fromBlocks 1 0 0 (CFC.sqrt (1 + A * Aᴴ))
  have hD_cov : D_blk * 1 * D_blkᴴ = Cov₂ := by
    rw [Matrix.mul_one]
    simp [D_blk, Cov₂, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h1AA_sqrt]
  have hprod_eq : ρ₂.fst.prod ρ₂.snd = (properComplexGaussianMeasure 0 Cov₂).map eSum := by
    have hρ₂_fst : ρ₂.fst = γM := by
      rw [hρ₂_eq, Measure.fst, Measure.map_map measurable_fst eSum.measurable]
      change (properComplexGaussianMeasure 0 Cov₁).map (fun z ↦ z ∘ Sum.inl) = γM
      rw [map_comp_properComplexGaussianMeasure 0
        (Matrix.PosSemidef.one.mul_mul_conjTranspose_same L_blk) Sum.inl]
      congr 1; ext i j; simp [L_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hρ₂_snd : ρ₂.snd = properComplexGaussianMeasure 0 (1 + A * Aᴴ) := by
      rw [hρ₂_eq, Measure.snd, Measure.map_map measurable_snd eSum.measurable]
      change (properComplexGaussianMeasure 0 Cov₁).map (fun z ↦ z ∘ Sum.inr) = _
      rw [map_comp_properComplexGaussianMeasure 0
        (Matrix.PosSemidef.one.mul_mul_conjTranspose_same L_blk) Sum.inr]
      congr 1; ext i j
      simp [L_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, add_comm]
    have hD_aff := map_affine_properComplexGaussianMeasure (0 : Fin M ⊕ Fin L → ℂ)
      (Matrix.PosSemidef.one (n := Fin M ⊕ Fin L)) D_blk 0
    simp only [Matrix.mulVec_zero, add_zero, hD_cov] at hD_aff
    have hL_aff : (γL.map fun w : Fin L → ℂ ↦ CFC.sqrt (1 + A * Aᴴ) *ᵥ w) =
        properComplexGaussianMeasure 0 (1 + A * Aᴴ) := by
      have h := map_affine_properComplexGaussianMeasure (0 : Fin L → ℂ)
        (Matrix.PosSemidef.one (n := Fin L)) (CFC.sqrt (1 + A * Aᴴ)) 0
      simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one, h1AA_sqrt] using h
    have hmp_prod : MeasurePreserving
        (Prod.map (id : (Fin M → ℂ) → (Fin M → ℂ))
          (fun w : Fin L → ℂ ↦ CFC.sqrt (1 + A * Aᴴ) *ᵥ w))
        (γM.prod γL) (γM.prod (properComplexGaussianMeasure 0 (1 + A * Aᴴ))) :=
      (MeasurePreserving.id γM).prod ⟨by fun_prop, hL_aff⟩
    rw [hρ₂_fst, hρ₂_snd, ← hD_aff, Measure.map_map eSum.measurable (by fun_prop),
      ← hmp_prod.map_eq, ← hγML_map, Measure.map_map (by fun_prop) eSum.measurable]
    congr 1; funext z; ext i
    · change (eSum z).1 i = (eSum (D_blk *ᵥ z)).1 i
      rw [heSum₁, heSum₁]; simp [D_blk, Matrix.fromBlocks_mulVec]
    · change (CFC.sqrt (1 + A * Aᴴ) *ᵥ (eSum z).2) i = (eSum (D_blk *ᵥ z)).2 i
      rw [heSum₂, heSum₂]; simp [D_blk, Matrix.fromBlocks_mulVec]
  have hCov₁_pd : Cov₁.PosDef := by
    have hL_det : L_blk.det = 1 := by simp [L_blk]
    refine (Matrix.PosDef.one (n := Fin M ⊕ Fin L)).mul_mul_conjTranspose_same fun u v huv ↦ ?_
    have huv' : u ᵥ* L_blk = v ᵥ* L_blk := huv
    calc u = u ᵥ* (L_blk * L_blk⁻¹) := by
          rw [Matrix.mul_nonsing_inv L_blk (by rw [hL_det]; exact isUnit_one), Matrix.vecMul_one]
      _ = v ᵥ* (L_blk * L_blk⁻¹) := by rw [← Matrix.vecMul_vecMul, huv', Matrix.vecMul_vecMul]
      _ = v := by
          rw [Matrix.mul_nonsing_inv L_blk (by rw [hL_det]; exact isUnit_one), Matrix.vecMul_one]
  have hCov₂_pd : Cov₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext (i | i) (j | j)
      · simp [Cov₂, Matrix.one_apply, eq_comm]
      · simp [Cov₂]
      · simp [Cov₂]
      · simpa [Cov₂] using h1AA.isHermitian.apply i j
    · have hquad : star x ⬝ᵥ Cov₂ *ᵥ x =
          star (x ∘ Sum.inl) ⬝ᵥ (1 : Matrix (Fin M) (Fin M) ℂ) *ᵥ (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ (1 + A * Aᴴ) *ᵥ (x ∘ Sum.inr) := by
        simp [Cov₂, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
      rw [hquad]
      have h1 := Matrix.PosSemidef.one.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
      have h2 := h1AA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      by_cases hinl : x ∘ Sum.inl = 0
      · have hinr : x ∘ Sum.inr ≠ 0 := fun h ↦ hx (funext fun p ↦ by
          rcases p with i | i
          · exact congrFun hinl i
          · exact congrFun h i)
        exact add_pos_of_nonneg_of_pos h1 (h1AA.dotProduct_mulVec_pos hinr)
      · exact add_pos_of_pos_of_nonneg ((Matrix.PosDef.one (n := Fin M)).dotProduct_mulVec_pos hinl)
          h2
  let eReal := (complexToRealEuclidean (Fin M ⊕ Fin L)).toHomeomorph.toMeasurableEquiv
  let S₁ := complexGaussianRealCovariance Cov₁
  let S₂ := complexGaussianRealCovariance Cov₂
  have hS₁_pd : S₁.PosDef := (posDef_complexGaussianRealCovariance_iff Cov₁).mpr hCov₁_pd
  have hS₂_pd : S₂.PosDef := (posDef_complexGaussianRealCovariance_iff Cov₂).mpr hCov₂_pd
  have hkl_eReal : InformationTheory.klDiv (properComplexGaussianMeasure 0 Cov₁)
      (properComplexGaussianMeasure 0 Cov₂) =
      InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) := by
    have h1 : (properComplexGaussianMeasure 0 Cov₁).map eReal = multivariateGaussian 0 S₁ := by
      simpa only [eReal, S₁, ContinuousLinearEquiv.coe_toHomeomorph,
        Homeomorph.toMeasurableEquiv_coe, map_zero] using
        map_complexToRealEuclidean_properComplexGaussianMeasure 0 Cov₁
    have h2 : (properComplexGaussianMeasure 0 Cov₂).map eReal = multivariateGaussian 0 S₂ := by
      simpa only [eReal, S₂, ContinuousLinearEquiv.coe_toHomeomorph,
        Homeomorph.toMeasurableEquiv_coe, map_zero] using
        map_complexToRealEuclidean_properComplexGaussianMeasure 0 Cov₂
    rw [← h1, ← h2, klDiv_map_measurableEquiv _ _ eReal]
  have hρ₂_prod : ρ₂.fst.prod ρ₂.snd = (properComplexGaussianMeasure 0 Cov₂).map eSum := hprod_eq
  rw [← InformationTheory.mutualInfo_swap ρ₁]
  change InformationTheory.mutualInfo ρ₂ = _
  rw [InformationTheory.mutualInfo_def, hρ₂_prod, hρ₂_eq, klDiv_map_measurableEquiv _ _ eSum,
    hkl_eReal, InformationTheory.klDiv_multivariateGaussian_same_mean 0 hS₁_pd hS₂_pd]
  congr 1
  have hCov₁_det : Cov₁.det = 1 := by
    simp [Cov₁, L_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hdet_real : (1 + A * Aᴴ).det = (((1 + A * Aᴴ).det).re : ℂ) :=
    (h1AA.isHermitian.ofReal_re_det).symm
  have hdet_ratio : S₂.det / S₁.det = ((1 + A * Aᴴ).det).re ^ 2 := by
    simp only [S₁, S₂, complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify,
      RCLike.normSq_to_complex, hCov₁_det, show Cov₂.det = (1 + A * Aᴴ).det by simp [Cov₂]]
    have hpow : (2⁻¹ : ℝ) ^ Fintype.card ((Fin M ⊕ Fin L) ⊕ (Fin M ⊕ Fin L)) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hpow, hdet_real, Complex.normSq_ofReal, Complex.ofReal_re,
      Complex.normSq_one, div_one, sq]
  have hCov₂_inv : Cov₂⁻¹ = Matrix.fromBlocks 1 0 0 (1 + A * Aᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hu : IsUnit (1 + A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1AA.isUnit
    simp [Cov₂, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hu, ← Matrix.fromBlocks_one]
  have hS₂_inv : S₂⁻¹ = (2 : ℝ) • Cov₂⁻¹.realify := by
    refine Matrix.inv_eq_right_inv ?_
    have hu : IsUnit Cov₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hCov₂_pd.isUnit
    simp [S₂, complexGaussianRealCovariance_def, ← Matrix.realify_mul,
      Matrix.mul_nonsing_inv _ hu, Matrix.realify_one]
  have htr_eq : (S₂⁻¹ * S₁).trace = (Fintype.card ((Fin M ⊕ Fin L) ⊕ (Fin M ⊕ Fin L)) : ℝ) := by
    have hmul : S₂⁻¹ * S₁ = (Cov₂⁻¹ * Cov₁).realify := by
      simp [hS₂_inv, S₁, complexGaussianRealCovariance_def, ← Matrix.realify_mul]
    have hblk : Cov₂⁻¹ * Cov₁ = Matrix.fromBlocks 1 Aᴴ ((1 + A * Aᴴ)⁻¹ * A) 1 := by
      have hu : IsUnit (1 + A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1AA.isUnit
      simp [hCov₂_inv, Cov₁, L_blk, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, add_comm (A * Aᴴ) 1,
        Matrix.nonsing_inv_mul _ hu]
    simp [hmul, Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, hblk, Nat.cast_add]
  rw [hdet_ratio, htr_eq, sub_add_cancel, Real.log_pow, Nat.cast_ofNat]; ring

private lemma measurable_matrix_mul_right {N M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (fun Q : Matrix (Fin N) (Fin M) ℂ ↦ Q * B) :=
  Measurable.of_eval_matrix _ fun n m ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ ↦ (Matrix.measurable_apply).mul measurable_const

private lemma measurable_conjTranspose {I J : ℕ} :
    Measurable (fun A : Matrix (Fin I) (Fin J) ℂ ↦ Aᴴ) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp Matrix.measurable_apply

private lemma measurable_sensingSignalRV {N M L K : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) :
    Measurable (fun ω : ISACSampleSpace N M L K ↦
      sensingSignalMatrix R_T (Matrix.of ω.2.1) S (Matrix.of fun n l ↦ ω.2.2.1 l n)) := by
  have h21_meas : Measurable (fun ω : ISACSampleSpace N M L K ↦ ω.2.1) :=
    measurable_fst.comp measurable_snd
  have h221_meas : Measurable (fun ω : ISACSampleSpace N M L K ↦ ω.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine Measurable.of_eval_matrix _ fun n l ↦ ?_
  simp only [sensingSignalMatrix_def, targetResponseConjTranspose_def, Matrix.add_apply,
    Matrix.mul_apply, Matrix.of_apply]
  refine Measurable.add ?_ ((measurable_pi_apply n).comp ((measurable_pi_apply l).comp h221_meas))
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.mul (Finset.measurable_sum _ fun r _ ↦
    ((measurable_pi_apply r).comp ((measurable_pi_apply n).comp h21_meas)).mul measurable_const)
    measurable_const

private lemma measurable_targetResponseConjTransposeRV {N M L K : ℕ}
    (R_T : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (fun ω : ISACSampleSpace N M L K ↦
      targetResponseConjTranspose R_T (Matrix.of ω.2.1)) := by
  have hQ_meas : Measurable (fun ω : ISACSampleSpace N M L K ↦ Matrix.of ω.2.1) :=
    Measurable.of_eval_matrix _ fun n m ↦
      (measurable_pi_apply m).comp
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
  simp_rw [targetResponseConjTranspose_def]
  exact (measurable_matrix_mul_right (CFC.sqrt R_T)).comp hQ_meas

/-- **Sensing mutual information**: when `R_T > 0`, the conditional sensing mutual information
`I(Y_s; Gᴴ | S)` (in bits) under `isacMeasure N M L K pc` equals
`N * log₂ det(I_L + Sᴴ R_T S)`. -/
theorem sensingMutualInfo_eq {N M L K : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) :
    (InformationTheory.mutualInfoRV
      (fun ω : ISACSampleSpace N M L K ↦
        sensingSignalMatrix R_T (Matrix.of ω.2.1) S (Matrix.of fun n l ↦ ω.2.2.1 l n))
      (fun ω : ISACSampleSpace N M L K ↦
        targetResponseConjTranspose R_T (Matrix.of ω.2.1))
      (isacMeasure N M L K pc)).toReal / Real.log 2 =
      (N : ℝ) * Real.logb 2 ((1 + Sᴴ * R_T * S).det).re := by
  let P := isacMeasure N M L K pc
  let Y_s : ISACSampleSpace N M L K → Matrix (Fin N) (Fin L) ℂ := fun ω ↦
    sensingSignalMatrix R_T (Matrix.of ω.2.1) S (Matrix.of fun n l ↦ ω.2.2.1 l n)
  let Q_mat : ISACSampleSpace N M L K → Matrix (Fin N) (Fin M) ℂ := fun ω ↦ Matrix.of ω.2.1
  let G_H : ISACSampleSpace N M L K → Matrix (Fin N) (Fin M) ℂ := fun ω ↦
    targetResponseConjTranspose R_T (Matrix.of ω.2.1)
  let C_sqrt : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt R_T
  have hsqrt_sq : C_sqrt * C_sqrt = R_T := CFC.sqrt_mul_sqrt_self R_T hRT.posSemidef.nonneg
  have hsqrt_det : IsUnit C_sqrt.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 : (C_sqrt * C_sqrt).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hsqrt_sq] at h1; exact (re_det_pos_of_posDef hRT).ne' (by rw [h1, Complex.zero_re])
  have hY_meas : Measurable Y_s := measurable_sensingSignalRV R_T S
  have hQ_meas : Measurable Q_mat := Measurable.of_eval_matrix _ fun n m ↦
    (measurable_pi_apply m).comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
  have hG_eq : G_H = (· * C_sqrt) ∘ Q_mat := funext fun ω ↦ by
    simp [G_H, Q_mat, targetResponseConjTranspose_def, C_sqrt]
  have hQ_eq : Q_mat = (· * C_sqrt⁻¹) ∘ G_H := funext fun ω ↦ by
    simp [G_H, Q_mat, targetResponseConjTranspose_def, C_sqrt, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hsqrt_det]
  have hG_meas : Measurable G_H := measurable_targetResponseConjTransposeRV R_T
  have hmi_GQ : InformationTheory.mutualInfoRV Y_s G_H P =
      InformationTheory.mutualInfoRV Y_s Q_mat P := by
    refine le_antisymm ?_ ?_
    · simpa only [Function.id_comp, ← hG_eq] using InformationTheory.mutualInfoRV_comp_le
        hY_meas.aemeasurable hQ_meas.aemeasurable measurable_id (measurable_matrix_mul_right C_sqrt)
    · simpa only [Function.id_comp, ← hQ_eq] using InformationTheory.mutualInfoRV_comp_le
        hY_meas.aemeasurable hG_meas.aemeasurable measurable_id
        (measurable_matrix_mul_right C_sqrt⁻¹)
  let eNL := (Matrix.ofMeasurableEquiv (Fin N) (Fin L) ℂ).symm
  let eNM := (Matrix.ofMeasurableEquiv (Fin N) (Fin M) ℂ).symm
  have hmi_coords : InformationTheory.mutualInfoRV Y_s Q_mat P =
      InformationTheory.mutualInfoRV (eNL ∘ Y_s) (eNM ∘ Q_mat) P := le_antisymm
    (by simpa [Function.comp_def] using (InformationTheory.mutualInfoRV_comp_le
      (X := eNL ∘ Y_s) (Y := eNM ∘ Q_mat) (eNL.measurable.comp hY_meas).aemeasurable
      (eNM.measurable.comp hQ_meas).aemeasurable eNL.symm.measurable eNM.symm.measurable))
    (InformationTheory.mutualInfoRV_comp_le hY_meas.aemeasurable hQ_meas.aemeasurable
      eNL.measurable eNM.measurable)
  let γM := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  let γL := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  let γN := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  let A : Matrix (Fin L) (Fin M) ℂ := (C_sqrt * S)ᵀ
  let f_row : (Fin M → ℂ) × (Fin L → ℂ) → (Fin L → ℂ) × (Fin M → ℂ) :=
    fun p ↦ (A *ᵥ p.1 + p.2, p.1)
  let ρ₁ : Measure ((Fin L → ℂ) × (Fin M → ℂ)) := (γM.prod γL).map f_row
  have hf_row_meas : Measurable f_row := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun l ↦ ?_) measurable_fst
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact Measurable.add (Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
      ((measurable_pi_apply m).comp measurable_fst)) ((measurable_pi_apply l).comp measurable_snd)
  let φ₁ : ISACSampleSpace N M L K → (Fin N → Fin M → ℂ) × (Fin L → Fin N → ℂ) :=
    fun ω ↦ (ω.2.1, ω.2.2.1)
  have hmp₁ : MeasurePreserving φ₁ P
      ((Measure.pi fun _ : Fin N ↦ γM).prod (Measure.pi fun _ : Fin L ↦ γN)) := by
    rw [show P = isacMeasure N M L K pc from rfl, isacMeasure_def]
    exact ((MeasurePreserving.id _).prod measurePreserving_fst).comp measurePreserving_snd
  let φ₂ : (Fin N → Fin M → ℂ) × (Fin L → Fin N → ℂ) →
      (Fin N → Fin M → ℂ) × (Fin N → Fin L → ℂ) := fun q ↦ (q.1, fun n l ↦ q.2 l n)
  let e_in := (MeasurableEquiv.arrowProdEquivProdArrow (Fin M → ℂ) (Fin L → ℂ) (Fin N)).symm
  let φ := e_in ∘ φ₂ ∘ φ₁
  have hmp_φ : MeasurePreserving φ P (Measure.pi fun _ : Fin N ↦ γM.prod γL) :=
    ((measurePreserving_arrowProdEquivProdArrow (Fin M → ℂ) (Fin L → ℂ) (Fin N)
      (fun _ ↦ γM) (fun _ ↦ γL)).symm).comp
      (((MeasurePreserving.id _).prod measurePreserving_transpose_pi).comp hmp₁)
  let e_out := MeasurableEquiv.arrowProdEquivProdArrow (Fin L → ℂ) (Fin M → ℂ) (Fin N)
  let g_pi : (Fin N → (Fin M → ℂ) × (Fin L → ℂ)) → (Fin N → (Fin L → ℂ) × (Fin M → ℂ)) :=
    fun z n ↦ f_row (z n)
  have hg_pi_meas : Measurable g_pi :=
    measurable_pi_iff.mpr fun n ↦ hf_row_meas.comp (measurable_pi_apply n)
  have hpair_eq : (fun ω : ISACSampleSpace N M L K ↦ ((eNL ∘ Y_s) ω, (eNM ∘ Q_mat) ω)) =
      e_out ∘ g_pi ∘ φ := by
    funext ω; ext n l
    · change sensingSignalMatrix R_T (Matrix.of ω.2.1) S (Matrix.of fun n l ↦ ω.2.2.1 l n) n l =
        (A *ᵥ ω.2.1 n) l + ω.2.2.1 l n
      rw [sensingSignalMatrix_apply, targetResponseConjTranspose_def]
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, A,
        Matrix.transpose_apply, C_sqrt, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact congrArg (· + ω.2.2.1 l n) (Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring)
    · rfl
  have hlaw_pair : P.map (fun ω : ISACSampleSpace N M L K ↦ ((eNL ∘ Y_s) ω, (eNM ∘ Q_mat) ω)) =
      (Measure.pi fun _ : Fin N ↦ ρ₁).map e_out := by
    have hpi_map : (Measure.pi fun _ : Fin N ↦ γM.prod γL).map g_pi =
        Measure.pi fun _ : Fin N ↦ ρ₁ :=
      (measurePreserving_pi (fun _ : Fin N ↦ γM.prod γL) (fun _ : Fin N ↦ ρ₁)
        (fun _ : Fin N ↦ ⟨hf_row_meas, rfl⟩)).map_eq
    rw [hpair_eq, ← Measure.map_map e_out.measurable (hg_pi_meas.comp hmp_φ.measurable),
      ← Measure.map_map hg_pi_meas hmp_φ.measurable, hmp_φ.map_eq, hpi_map]
  have hAA_eq : A * Aᴴ = (Sᴴ * R_T * S)ᵀ := by
    have hsqrt_her : C_sqrtᴴ = C_sqrt :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R_T)).isHermitian.eq
    have hA_conj : Aᴴ = (Sᴴ * C_sqrt)ᵀ := by
      dsimp only [A]; ext l m
      rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.transpose_apply,
        Matrix.mul_apply, Matrix.mul_apply, star_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_mul', mul_comm, ← Matrix.conjTranspose_apply C_sqrt, hsqrt_her,
        Matrix.conjTranspose_apply]
    rw [hA_conj, ← Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C_sqrt,
      hsqrt_sq, Matrix.mul_assoc]
  have hdet_eq : (1 + A * Aᴴ).det = (1 + Sᴴ * R_T * S).det := by
    calc (1 + A * Aᴴ).det = (1ᵀ + (Sᴴ * R_T * S)ᵀ).det := by rw [hAA_eq, Matrix.transpose_one]
      _ = (1 + Sᴴ * R_T * S).det := by rw [← Matrix.transpose_add, Matrix.det_transpose]
  have hdet_ge_one : 1 ≤ ((1 + A * Aᴴ).det).re :=
    one_le_re_det_one_add_posSemidef (posSemidef_mul_conjTranspose A)
  rw [hmi_GQ, hmi_coords, InformationTheory.mutualInfoRV_def, hlaw_pair,
    mutualInfo_pi_const ρ₁, mutualInfo_properComplex_block A, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hdet_ge_one)),
    hdet_eq, mul_div_assoc, Real.logb]

/-- **Sensing mutual information with respect to the target response matrix `G`**: when `R_T > 0`,
the conditional sensing mutual information `I(Y_s; G | S)` (in bits) under `isacMeasure N M L K pc`
equals `N * log₂ det(I_L + Sᴴ R_T S)`. -/
theorem sensingMutualInfo_targetResponseMatrix_eq {N M L K : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) :
    (InformationTheory.mutualInfoRV
      (fun ω : ISACSampleSpace N M L K ↦
        sensingSignalMatrix R_T (Matrix.of ω.2.1) S (Matrix.of fun n l ↦ ω.2.2.1 l n))
      (fun ω : ISACSampleSpace N M L K ↦
        targetResponseMatrix R_T (Matrix.of ω.2.1))
      (isacMeasure N M L K pc)).toReal / Real.log 2 =
      (N : ℝ) * Real.logb 2 ((1 + Sᴴ * R_T * S).det).re := by
  let Y_s : ISACSampleSpace N M L K → Matrix (Fin N) (Fin L) ℂ := fun ω ↦
    sensingSignalMatrix R_T (Matrix.of ω.2.1) S (Matrix.of fun n l ↦ ω.2.2.1 l n)
  let G_H : ISACSampleSpace N M L K → Matrix (Fin N) (Fin M) ℂ := fun ω ↦
    targetResponseConjTranspose R_T (Matrix.of ω.2.1)
  let G : ISACSampleSpace N M L K → Matrix (Fin M) (Fin N) ℂ := fun ω ↦
    targetResponseMatrix R_T (Matrix.of ω.2.1)
  have hY_meas : Measurable Y_s := measurable_sensingSignalRV R_T S
  have hGH_meas : Measurable G_H := measurable_targetResponseConjTransposeRV R_T
  have hG_eq : G = (fun A ↦ Aᴴ) ∘ G_H := rfl
  have hGH_eq : G_H = (fun A ↦ Aᴴ) ∘ G := funext fun ω ↦ by
    simp [G, G_H, targetResponseMatrix_def]
  have hG_meas : Measurable G := hG_eq ▸ measurable_conjTranspose.comp hGH_meas
  have hmi_eq : InformationTheory.mutualInfoRV Y_s G (isacMeasure N M L K pc) =
      InformationTheory.mutualInfoRV Y_s G_H (isacMeasure N M L K pc) := by
    refine le_antisymm ?_ ?_
    · simpa only [Function.id_comp, ← hG_eq] using InformationTheory.mutualInfoRV_comp_le
        hY_meas.aemeasurable hGH_meas.aemeasurable measurable_id measurable_conjTranspose
    · simpa only [Function.id_comp, ← hGH_eq] using InformationTheory.mutualInfoRV_comp_le
        hY_meas.aemeasurable hG_meas.aemeasurable measurable_id measurable_conjTranspose
  change (InformationTheory.mutualInfoRV Y_s G (isacMeasure N M L K pc)).toReal / Real.log 2 = _
  rw [hmi_eq]
  exact sensingMutualInfo_eq hRT S pc

end SensingMutualInfo

/-! ### 2. Complex Hadamard Inequality and Water-Filling Optimization -/

section WaterFilling

private lemma posDef_diag_re_pos {ι : Type*} [Finite ι]
    {B : Matrix ι ι ℂ} (hB : B.PosDef) (i : ι) : 0 < (B i i).re := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hne : (Pi.single i (1 : ℂ) : ι → ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h i; simp at h0
  have hpos := hB.re_dotProduct_pos hne
  have hquad : star (Pi.single i (1 : ℂ) : ι → ℂ) ⬝ᵥ B *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ) =
      B i i := by
    rw [Matrix.mulVec_single_one, dotProduct, Finset.sum_eq_single i]
    · simp [Matrix.col_apply]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rwa [hquad] at hpos

private lemma posDef_diag_im_zero {ι : Type*}
    {B : Matrix ι ι ℂ} (hB : B.PosDef) (i : ι) : (B i i).im = 0 := by
  have h := congrArg Complex.im (hB.isHermitian.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith
private lemma eq_ofReal_re_of_posSemidef_diag {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (i : ι) : A i i = ((A i i).re : ℂ) := by
  have h := congrArg Complex.im (hA.isHermitian.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
private lemma diagonal_real_conjTranspose {M : ℕ} (f : Fin M → ℝ) :
    (Matrix.diagonal (fun m ↦ (f m : ℂ)))ᴴ = Matrix.diagonal (fun m ↦ (f m : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij),
      Matrix.diagonal_apply_ne _ hij, star_zero]
private lemma diagonal_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    Matrix.diagonal (fun i ↦ ((Real.sqrt (f i))⁻¹ : ℂ)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (f i) : ℂ)) = 1 ∧
      Matrix.diagonal (fun i ↦ (Real.sqrt (f i) : ℂ)) *
        Matrix.diagonal (fun i ↦ ((Real.sqrt (f i))⁻¹ : ℂ)) = 1 := by
  constructor <;>
  · rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (f i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hf i)).ne'
      simp [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
private lemma hadamard_scaled_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ ((Real.sqrt (B i i).re)⁻¹ : ℂ))
    let Dinv : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (B i i).re : ℂ))
    D * Dinv = 1 ∧ Dinv * D = 1 ∧ (D * B * D).PosDef ∧
      (D * B * D).realify.PosDef ∧
      (D * B * D).realify.trace = (Fintype.card (ι ⊕ ι) : ℝ) ∧
      (D * B * D).realify.det = ((B.det).re / ∏ i : ι, (B i i).re) ^ 2 := by
  dsimp only
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ ((Real.sqrt (B i i).re)⁻¹ : ℂ))
  let Dinv : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (B i i).re : ℂ))
  obtain ⟨hDDinv, hDinvD⟩ := diagonal_mul_inv_sqrt (posDef_diag_re_pos hB)
  have hD_her : Dᴴ = D := by
    dsimp only [D]; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij),
        Matrix.diagonal_apply_ne _ hij, star_zero]
  have hD_inj : Function.Injective (fun v : ι → ℂ ↦ v ᵥ* D) := by
    intro u v huv; have huv' : u ᵥ* D = v ᵥ* D := huv
    calc u = u ᵥ* (D * Dinv) := by rw [hDDinv, Matrix.vecMul_one]
      _ = v ᵥ* (D * Dinv) := by rw [← Matrix.vecMul_vecMul, huv', Matrix.vecMul_vecMul]
      _ = v := by rw [hDDinv, Matrix.vecMul_one]
  let C : Matrix ι ι ℂ := D * B * D
  have hC_pd : C.PosDef := by simpa only [C, hD_her] using hB.mul_mul_conjTranspose_same hD_inj
  have hC_diag (i : ι) : C i i = 1 := by
    simp only [C, D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
      ← Complex.ofReal_inv]
    have hre : B i i = ((B i i).re : ℂ) := Complex.ext rfl (posDef_diag_im_zero hB i)
    have hmid : (((Real.sqrt (B i i).re)⁻¹ : ℝ) : ℂ) * B i i *
        (((Real.sqrt (B i i).re)⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (B i i).re)⁻¹ : ℝ) : ℂ) * ((B i i).re : ℂ) *
        (((Real.sqrt (B i i).re)⁻¹ : ℝ) : ℂ) := by congr 2
    rw [hmid, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hpos := posDef_diag_re_pos hB i
    have hsne : Real.sqrt (B i i).re ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hmul : (B i i).re = Real.sqrt (B i i).re * Real.sqrt (B i i).re :=
      (Real.mul_self_sqrt hpos.le).symm
    have hsq : (Real.sqrt (B i i).re)⁻¹ * (B i i).re * (Real.sqrt (B i i).re)⁻¹ = 1 := by
      have h1 : (Real.sqrt (B i i).re)⁻¹ * Real.sqrt (B i i).re = 1 := inv_mul_cancel₀ hsne
      calc (Real.sqrt (B i i).re)⁻¹ * (B i i).re * (Real.sqrt (B i i).re)⁻¹
          = (Real.sqrt (B i i).re)⁻¹ * (Real.sqrt (B i i).re * Real.sqrt (B i i).re) *
              (Real.sqrt (B i i).re)⁻¹ := by congr 2
        _ = ((Real.sqrt (B i i).re)⁻¹ * Real.sqrt (B i i).re) *
              (Real.sqrt (B i i).re * (Real.sqrt (B i i).re)⁻¹) := by ring
        _ = 1 := by rw [h1, mul_inv_cancel₀ hsne, one_mul]
    rw [hsq, Complex.ofReal_one]
  have hC_real_pd : C.realify.PosDef := Matrix.posDef_realify_iff.mpr hC_pd
  have hC_real_tr : C.realify.trace = (Fintype.card (ι ⊕ ι) : ℝ) := by
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, hC_diag, Nat.cast_add]
  have hC_det : C.det = (((B.det).re / ∏ i : ι, (B i i).re : ℝ) : ℂ) := by
    have hB_det : B.det = ((B.det).re : ℂ) := (hB.isHermitian.ofReal_re_det).symm
    have hD_det : D.det = ((∏ i : ι, (Real.sqrt (B i i).re)⁻¹ : ℝ) : ℂ) := by
      dsimp only [D]; rw [Matrix.det_diagonal]
      simp only [← Complex.ofReal_inv, Complex.ofReal_prod]
    have hd_prod : (∏ i : ι, (Real.sqrt (B i i).re)⁻¹) * (∏ i : ι, (Real.sqrt (B i i).re)⁻¹) =
        (∏ i : ι, (B i i).re)⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← mul_inv, Real.mul_self_sqrt (posDef_diag_re_pos hB i).le]
    dsimp only [C]
    rw [Matrix.det_mul, Matrix.det_mul, hD_det, hB_det, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; simp only [Complex.ofReal_re]; rw [div_eq_mul_inv, ← hd_prod]; ring
  have hC_real_det : C.realify.det = ((B.det).re / ∏ i : ι, (B i i).re) ^ 2 := by
    rw [Matrix.det_realify, RCLike.normSq_to_complex, hC_det, Complex.normSq_ofReal, sq]
  exact ⟨hDDinv, hDinvD, hC_pd, hC_real_pd, hC_real_tr, hC_real_det⟩

/-- **Complex Hadamard's determinant inequality**: for every Hermitian positive-definite matrix
`B ∈ ℂ^{n × n}`, `Re(det B) ≤ ∏_i Re(B_{ii})`. -/
theorem det_re_le_prod_diag_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    (B.det).re ≤ ∏ i : ι, (B i i).re := by
  obtain ⟨_, _, _, hC_real_pd, hC_real_tr, hC_real_det⟩ := hadamard_scaled_props hB
  have hP_pos : 0 < ∏ i : ι, (B i i).re := Finset.prod_pos fun i _ ↦ posDef_diag_re_pos hB i
  have hq_pos : 0 < (B.det).re / ∏ i : ι, (B i i).re := div_pos (re_det_pos_of_posDef hB) hP_pos
  have hlog := Matrix.log_det_le_trace_sub_card hC_real_pd
  rw [hC_real_det, hC_real_tr, sub_self, Real.log_pow, Nat.cast_ofNat] at hlog
  exact (div_le_one hP_pos).mp ((Real.log_nonpos_iff hq_pos.le).mp (by linarith))

/-- **Equality case of Complex Hadamard's inequality**: for `B.PosDef`,
`Re(det B) = ∏_i Re(B_{ii})` if and only if `B` is diagonal. -/
theorem det_re_eq_prod_diag_iff_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    (B.det).re = ∏ i : ι, (B i i).re ↔ B = Matrix.diagonal (fun i ↦ B i i) := by
  constructor
  · intro heq
    obtain ⟨hDDinv, hDinvD, _, hC_real_pd, hC_real_tr, hC_real_det⟩ := hadamard_scaled_props hB
    have hP_ne : (∏ i : ι, (B i i).re) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ posDef_diag_re_pos hB i).ne'
    have hC_real_one : _ = (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :=
      (Matrix.log_det_eq_trace_sub_card_iff hC_real_pd).mp
        (by rw [hC_real_det, hC_real_tr, (div_eq_one_iff_eq hP_ne).mpr heq]; simp)
    have hC_one : _ = (1 : Matrix ι ι ℂ) :=
      Matrix.realify_injective (hC_real_one.trans Matrix.realify_one.symm)
    let D := Matrix.diagonal (fun i : ι ↦ ((Real.sqrt (B i i).re)⁻¹ : ℂ))
    let Dinv := Matrix.diagonal (fun i : ι ↦ (Real.sqrt (B i i).re : ℂ))
    have hDDinv' : D * Dinv = 1 := hDDinv
    have hDinvD' : Dinv * D = 1 := hDinvD
    have hC_one' : D * B * D = 1 := hC_one
    have hB_eq : B = Dinv * Dinv := by
      calc B = (Dinv * D) * B * (D * Dinv) := by
            rw [hDinvD', hDDinv', Matrix.one_mul, Matrix.mul_one]
        _ = Dinv * (D * B * D) * Dinv := by simp only [Matrix.mul_assoc]
        _ = Dinv * Dinv := by rw [hC_one', Matrix.mul_one]
    rw [hB_eq, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (posDef_diag_re_pos hB i).le]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
  · intro hdiag
    have hre : (fun i ↦ B i i) = (fun i ↦ ((B i i).re : ℂ)) :=
      funext fun i ↦ Complex.ext rfl (posDef_diag_im_zero hB i)
    conv_lhs => rw [hdiag, hre]
    rw [Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Water-filling power allocation `max(0, 1 / ν - 1 / λ_m)` at water level `ν`. -/
def waterFillingPower {M : ℕ} (eigs : Fin M → ℝ) (ν : ℝ) (m : Fin M) : ℝ :=
  max 0 (1 / ν - 1 / eigs m)
/-- Definitional unfolding of `waterFillingPower`. -/
theorem waterFillingPower_def {M : ℕ} (eigs : Fin M → ℝ) (ν : ℝ) :
    waterFillingPower eigs ν = fun m ↦ max 0 (1 / ν - 1 / eigs m) := by rfl
/-- Pointwise evaluation of `waterFillingPower`. -/
@[simp] theorem waterFillingPower_apply {M : ℕ} (eigs : Fin M → ℝ) (ν : ℝ) (m : Fin M) :
    waterFillingPower eigs ν m = max 0 (1 / ν - 1 / eigs m) := by rfl
/-- **Existence and uniqueness of the water-filling level `ν > 0`**: when `0 < M`,
`∀ m, 0 < eigs m`, and `0 < ps`, there exists a unique `ν > 0` satisfying
`∑ m, max 0 (1 / ν - 1 / eigs m) = ps`. -/
theorem existsUnique_waterFillingLevel {M : ℕ} (hM : 0 < M) {eigs : Fin M → ℝ}
    (heigs : ∀ m : Fin M, 0 < eigs m) {ps : ℝ} (hps : 0 < ps) :
    ∃! ν : ℝ, 0 < ν ∧ ∑ m : Fin M, waterFillingPower eigs ν m = ps := by
  let g : ℝ → ℝ := fun μ ↦ ∑ m : Fin M, max 0 (μ - 1 / eigs m)
  have hg_cont : Continuous g := by
    suffices ∀ s : Finset (Fin M), Continuous (fun μ : ℝ ↦ ∑ m ∈ s, max 0 (μ - 1 / eigs m)) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.max (continuous_id.sub continuous_const)).add ih
  have hg0 : g 0 = 0 :=
    Finset.sum_eq_zero fun m _ ↦ max_eq_left (by have := one_div_pos.mpr (heigs m); linarith)
  let m₀ : Fin M := ⟨0, hM⟩
  let μ₁ : ℝ := ps + 1 / eigs m₀
  have hμ₁_pos : 0 < μ₁ := add_pos hps (one_div_pos.mpr (heigs m₀))
  have hgμ₁ : ps ≤ g μ₁ := by
    have hle : max 0 (μ₁ - 1 / eigs m₀) ≤ g μ₁ :=
      Finset.single_le_sum (f := fun m : Fin M ↦ max 0 (μ₁ - 1 / eigs m))
        (fun m _ ↦ le_max_left 0 _) (Finset.mem_univ m₀)
    have heq : max 0 (μ₁ - 1 / eigs m₀) = ps := by
      simp only [μ₁, add_sub_cancel_right]; exact max_eq_right hps.le
    linarith
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc hμ₁_pos.le hg_cont.continuousOn
    ⟨by linarith [hg0], hgμ₁⟩
  have hμ_pos : 0 < μ := by
    rcases eq_or_lt_of_le hμ_mem.1 with rfl | hpos
    · linarith [hg0, hμ_eq]
    · exact hpos
  have hstrict : ∀ {a b : ℝ}, g a = ps → a < b → g a < g b := by
    intro a b ha hab
    have hex : ∃ m₁ : Fin M, 0 < a - 1 / eigs m₁ := by
      by_contra hall; push Not at hall
      have h0 : g a = 0 := Finset.sum_eq_zero fun m _ ↦ max_eq_left (hall m)
      linarith
    obtain ⟨m₁, hm₁⟩ := hex
    refine Finset.sum_lt_sum (fun m _ ↦ max_le_max_left 0 (by linarith))
      ⟨m₁, Finset.mem_univ m₁, ?_⟩
    rw [max_eq_right hm₁.le, max_eq_right (by linarith)]; linarith
  refine ⟨μ⁻¹, ⟨inv_pos.mpr hμ_pos, by simpa [g, one_div, inv_inv] using hμ_eq⟩, ?_⟩
  rintro ν' ⟨hν'_pos, hν'_eq⟩
  have hν'_sum : g ν'⁻¹ = ps := by simpa [g, one_div] using hν'_eq
  rcases lt_trichotomy ν'⁻¹ μ with hlt | heq | hgt
  · exact absurd (hstrict hν'_sum hlt) (by linarith)
  · calc ν' = (ν'⁻¹)⁻¹ := (inv_inv ν').symm
      _ = μ⁻¹ := by rw [heq]
  · exact absurd (hstrict hμ_eq hgt) (by linarith)

/-- Optimal water-filling power allocation `s_m^⋆` for eigenvalues `eigs` and power budget `p_s`. -/
def waterFillingAlloc {M : ℕ} (eigs : Fin M → ℝ) (ps : ℝ) : Fin M → ℝ :=
  if h : 0 < M ∧ (∀ m, 0 < eigs m) ∧ 0 < ps then
    waterFillingPower eigs (existsUnique_waterFillingLevel h.1 h.2.1 h.2.2).choose
  else 0
/-- Definitional unfolding of `waterFillingAlloc`. -/
theorem waterFillingAlloc_def {M : ℕ} (eigs : Fin M → ℝ) (ps : ℝ) :
    waterFillingAlloc eigs ps =
      if h : 0 < M ∧ (∀ m, 0 < eigs m) ∧ 0 < ps then
        waterFillingPower eigs (existsUnique_waterFillingLevel h.1 h.2.1 h.2.2).choose
      else 0 := by rfl
/-- Nonnegativity `0 ≤ s_m^⋆` of the water-filling power allocation at every eigenmode. -/
theorem waterFillingAlloc_nonneg {M : ℕ} (eigs : Fin M → ℝ) (ps : ℝ) (m : Fin M) :
    0 ≤ waterFillingAlloc eigs ps m := by
  rw [waterFillingAlloc_def]
  split_ifs with h
  · exact le_max_left 0 _
  · simp
/-- When `ps ≤ 0`, the water-filling power allocation vanishes identically. -/
theorem waterFillingAlloc_of_nonpos {M : ℕ} (eigs : Fin M → ℝ) {ps : ℝ} (hps : ps ≤ 0) :
    waterFillingAlloc eigs ps = 0 := by
  rw [waterFillingAlloc_def, dite_eq_right (fun h ↦ absurd h.2.2 (not_lt.mpr hps))]
/-- Any positive water level `ν > 0` whose water-filling powers sum to `ps` equals the canonical
water-filling allocation `waterFillingAlloc eigs ps`. -/
theorem waterFillingAlloc_eq_waterFillingPower {M : ℕ} {eigs : Fin M → ℝ} {ps ν : ℝ}
    (hM : 0 < M) (heigs : ∀ m, 0 < eigs m) (hν : 0 < ν)
    (hsum : ∑ m : Fin M, waterFillingPower eigs ν m = ps) :
    waterFillingAlloc eigs ps = waterFillingPower eigs ν := by
  have hps_nn : 0 ≤ ps := by rw [← hsum]; exact Finset.sum_nonneg fun m _ ↦ le_max_left 0 _
  rcases eq_or_lt_of_le hps_nn with rfl | hps_pos
  · rw [waterFillingAlloc_of_nonpos eigs le_rfl]; funext m
    have hle : max 0 (1 / ν - 1 / eigs m) ≤ ∑ j : Fin M, max 0 (1 / ν - 1 / eigs j) :=
      Finset.single_le_sum (f := fun j : Fin M ↦ max 0 (1 / ν - 1 / eigs j))
        (fun j _ ↦ le_max_left 0 _) (Finset.mem_univ m)
    exact (le_antisymm (hle.trans_eq hsum) (le_max_left 0 _)).symm
  · rw [waterFillingAlloc_def, dite_eq_left ⟨hM, heigs, hps_pos⟩]
    exact congrArg (waterFillingPower eigs)
      ((existsUnique_waterFillingLevel hM heigs hps_pos).choose_spec.2 ν ⟨hν, hsum⟩).symm
/-- Total allocated power across all `M` eigenmodes equals the transmit power budget `ps ≥ 0`. -/
theorem sum_waterFillingAlloc {M : ℕ} {eigs : Fin M → ℝ} {ps : ℝ}
    (hM : 0 < M) (heigs : ∀ m, 0 < eigs m) (hps : 0 ≤ ps) :
    ∑ m : Fin M, waterFillingAlloc eigs ps m = ps := by
  rcases eq_or_lt_of_le hps with rfl | hps_pos
  · simp [waterFillingAlloc_of_nonpos eigs le_rfl]
  · rw [waterFillingAlloc_def, dite_eq_left ⟨hM, heigs, hps_pos⟩]
    exact (existsUnique_waterFillingLevel hM heigs hps_pos).choose_spec.1.2
/-- Pointwise monotonicity of the optimal water-filling power allocation with respect to the
transmit power budget `ps`. -/
theorem waterFillingAlloc_mono {M : ℕ} {eigs : Fin M → ℝ} (hM : 0 < M)
    (heigs : ∀ m, 0 < eigs m) {ps₁ ps₂ : ℝ} (hle : ps₁ ≤ ps₂) (m : Fin M) :
    waterFillingAlloc eigs ps₁ m ≤ waterFillingAlloc eigs ps₂ m := by
  rcases le_or_gt ps₁ 0 with hps₁ | hps₁
  · rw [waterFillingAlloc_of_nonpos eigs hps₁]
    exact waterFillingAlloc_nonneg eigs ps₂ m
  · have hps₂ : 0 < ps₂ := lt_of_lt_of_le hps₁ hle
    let ν₁ := (existsUnique_waterFillingLevel hM heigs hps₁).choose
    let ν₂ := (existsUnique_waterFillingLevel hM heigs hps₂).choose
    have hν₁ := (existsUnique_waterFillingLevel hM heigs hps₁).choose_spec.1
    have hν₂ := (existsUnique_waterFillingLevel hM heigs hps₂).choose_spec.1
    rw [waterFillingAlloc_eq_waterFillingPower hM heigs hν₁.1 hν₁.2,
      waterFillingAlloc_eq_waterFillingPower hM heigs hν₂.1 hν₂.2,
      waterFillingPower_apply, waterFillingPower_apply]
    have hinv : 1 / ν₁ ≤ 1 / ν₂ := by
      by_contra hlt; rw [not_le] at hlt
      have hex : ∃ m₀ : Fin M, 0 < 1 / ν₂ - 1 / eigs m₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ j : Fin M, waterFillingPower eigs ν₂ j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ max_eq_left (hall j)
        linarith [hν₂.2]
      obtain ⟨m₀, hm₀⟩ := hex
      have hsum_lt : ∑ j : Fin M, waterFillingPower eigs ν₂ j <
          ∑ j : Fin M, waterFillingPower eigs ν₁ j := by
        refine Finset.sum_lt_sum (fun j _ ↦ max_le_max_left 0 (by linarith))
          ⟨m₀, Finset.mem_univ m₀, ?_⟩
        simp only [waterFillingPower_apply]
        rw [max_eq_right hm₀.le, max_eq_right (by linarith)]; linarith
      linarith [hν₁.2, hν₂.2]
    exact max_le_max_left 0 (sub_le_sub_right hinv _)
/-- Closed-form water-filling maximal sensing rate `(N / L) ∑_m log₂(1 + λ_m s_m^⋆)`. -/
def optimalSensingRateFormula {M : ℕ} (eigs : Fin M → ℝ) (ps : ℝ) (N L : ℕ) : ℝ :=
  ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + eigs m * waterFillingAlloc eigs ps m)
/-- Definitional unfolding of `optimalSensingRateFormula`. -/
theorem optimalSensingRateFormula_def {M : ℕ} (eigs : Fin M → ℝ) (ps : ℝ) (N L : ℕ) :
    optimalSensingRateFormula eigs ps N L =
      ((N : ℝ) / (L : ℝ)) *
        ∑ m : Fin M, Real.logb 2 (1 + eigs m * waterFillingAlloc eigs ps m) := by rfl

/-- Antitone eigenvalues `λ_0 ≥ λ_1 ≥ ... ≥ λ_{M-1}` of a Hermitian `M × M` matrix. -/
def sortedEigenvalues {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    Fin M → ℝ :=
  fun m ↦ hA.eigenvalues₀ ((finCongr (Fintype.card_fin M)).symm m)

/-- Definitional unfolding of `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    sortedEigenvalues hA =
      fun m ↦ hA.eigenvalues₀ ((finCongr (Fintype.card_fin M)).symm m) := by rfl

/-- Decreasing spectral ordering `λ_0 ≥ ... ≥ λ_{M-1}` for `sortedEigenvalues`. -/
theorem sortedEigenvalues_antitone {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    Antitone (sortedEigenvalues hA) := by
  intro i j hij
  exact hA.eigenvalues₀_antitone hij

/-- Strict positivity of every eigenvalue of a positive-definite matrix in descending order. -/
theorem sortedEigenvalues_pos {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef)
    (m : Fin M) : 0 < sortedEigenvalues hA.isHermitian m := by
  have h := hA.eigenvalues_pos
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
      ((finCongr (Fintype.card_fin M)).symm m))
  rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at h

/-- Orthonormal eigenbasis of a Hermitian `M × M` matrix ordered by `sortedEigenvalues hA`. -/
noncomputable def sortedEigenvectorBasis {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) : OrthonormalBasis (Fin M) ℂ (EuclideanSpace ℂ (Fin M)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    (by simp [finrank_euclideanSpace])).reindex (finCongr (Fintype.card_fin M))

/-- Unitary eigenvector matrix `U_T` whose columns correspond to `sortedEigenvalues hA`. -/
def sortedEigenvectorUnitary {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    Matrix.unitaryGroup (Fin M) ℂ :=
  ⟨(EuclideanSpace.basisFun (Fin M) ℂ).toBasis.toMatrix (sortedEigenvectorBasis hA).toBasis,
    (EuclideanSpace.basisFun (Fin M) ℂ).toMatrix_orthonormalBasis_mem_unitary
      (sortedEigenvectorBasis hA)⟩

/-- Left-unitary identity `U_Tᴴ U_T = 1` for `sortedEigenvectorUnitary`. -/
theorem sortedEigenvectorUnitary_conjTranspose_mul_self {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ)ᴴ *
      (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.star_mul_self_of_mem (sortedEigenvectorUnitary hA).2

/-- Right-unitary identity `U_T U_Tᴴ = 1` for `sortedEigenvectorUnitary`. -/
theorem sortedEigenvectorUnitary_mul_conjTranspose {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ) *
      (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.mul_star_self_of_mem (sortedEigenvectorUnitary hA).2

private lemma mulVec_sortedEigenvectorBasis {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (j : Fin M) :
    A *ᵥ ⇑(sortedEigenvectorBasis hA j) =
      (sortedEigenvalues hA j) • ⇑(sortedEigenvectorBasis hA j) := by
  simpa only [sortedEigenvectorBasis, sortedEigenvalues_def, OrthonormalBasis.reindex_apply,
    Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      congr(⇑$((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
        (by simp [finrank_euclideanSpace]) ((finCongr (Fintype.card_fin M)).symm j)))

private lemma sortedEigenvectorUnitary_mulVec {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (j : Fin M) :
    (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ) *ᵥ Pi.single j 1 =
      ⇑(sortedEigenvectorBasis hA j) := by
  rw [Matrix.mulVec_single_one]; rfl

private lemma star_sortedEigenvectorUnitary_mulVec {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (j : Fin M) :
    (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ ⇑(sortedEigenvectorBasis hA j) =
      Pi.single j 1 := by
  rw [← sortedEigenvectorUnitary_mulVec hA j, Matrix.mulVec_mulVec,
    sortedEigenvectorUnitary_conjTranspose_mul_self, Matrix.one_mulVec]

/-- Ordered spectral decomposition `A = U_T * diagonal(sortedEigenvalues hA) * U_Tᴴ`. -/
theorem spectral_theorem_sorted {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    A = (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun m ↦ (sortedEigenvalues hA m : ℂ)) *
      (sortedEigenvectorUnitary hA : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hA
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (sortedEigenvalues hA m : ℂ))
  have hdiag : Uᴴ * A * U = D := by
    apply Matrix.toEuclideanLin.injective
    apply (EuclideanSpace.basisFun (Fin M) ℂ).toBasis.ext
    intro j
    simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sortedEigenvectorUnitary_mulVec, mulVec_sortedEigenvectorBasis,
      Matrix.mulVec_smul, star_sortedEigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single]
    apply PiLp.ext fun k ↦ ?_
    simp only [Pi.smul_apply, Pi.single_apply, Complex.real_smul, mul_ite, mul_one, mul_zero]
  calc A = (U * Uᴴ) * A * (U * Uᴴ) := by
        rw [sortedEigenvectorUnitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * D * Uᴴ := by rw [hdiag]

/-- Canonical water-filling optimal radar waveform matrix `S₀ = U_T [Δ^{1/2}, 0]` using the
descending spectral order `λ_1 ≥ ... ≥ λ_M > 0`. -/
def canonicalOptimalWaveform {M L : ℕ} (_hML : M ≤ L) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) (ps : ℝ) : Matrix (Fin M) (Fin L) ℂ :=
  (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
    Matrix.of (fun m (l : Fin L) ↦
      if l.val < M then
        if m.val = l.val then
          (Real.sqrt (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m) : ℂ)
        else 0
      else 0)
/-- Definitional unfolding of `canonicalOptimalWaveform`. -/
theorem canonicalOptimalWaveform_def {M L : ℕ} (_hML : M ≤ L) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) (ps : ℝ) :
    canonicalOptimalWaveform _hML hRT ps =
      (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.of (fun m (l : Fin L) ↦
          if l.val < M then
            if m.val = l.val then
              (Real.sqrt (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m) : ℂ)
            else 0
          else 0) := by rfl

/-- Sample covariance `S₀ S₀ᴴ = U_T Δ^⋆ U_Tᴴ` of the canonical optimal radar waveform. -/
theorem canonicalOptimalWaveform_mul_conjTranspose {M L : ℕ} (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps : ℝ) :
    canonicalOptimalWaveform hML hRT ps * (canonicalOptimalWaveform hML hRT ps)ᴴ =
      (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal
          (fun m ↦ (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m : ℂ)) *
        (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  let sStar := waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps
  let E₀ : Matrix (Fin M) (Fin L) ℂ := Matrix.of fun m (l : Fin L) ↦
    if l.val < M then if m.val = l.val then (Real.sqrt (sStar m) : ℂ) else 0 else 0
  have hEE : E₀ * E₀ᴴ = Matrix.diagonal (fun m ↦ (sStar m : ℂ)) := by
    ext m₁ m₂
    simp only [E₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hm : m₁ = m₂
    · subst hm
      let l₀ : Fin L := ⟨m₁.val, lt_of_lt_of_le m₁.isLt hML⟩
      rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ l₀)).elim)]
      · simp only [l₀, m₁.isLt, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (Real.mul_self_sqrt (waterFillingAlloc_nonneg _ ps m₁))
      · by_cases hlt : l.val < M
        · by_cases heq : m₁.val = l.val
          · exact absurd (Fin.ext heq.symm) hl
          · simp [hlt, heq]
        · simp [hlt]
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlt : l.val < M
      · by_cases h1 : m₁.val = l.val <;> by_cases h2 : m₂.val = l.val
        · exact absurd (Fin.ext (h1.trans h2.symm)) hm
        · simp [hlt, h1, h2]
        · simp [hlt, h1, h2]
        · simp [hlt, h1, h2, star_zero]
      · simp [hlt, star_zero]
  rw [canonicalOptimalWaveform_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc E₀, hEE, ← Matrix.mul_assoc]

/-- Transmit power `Re(tr(S₀ S₀ᴴ)) = p_s` of the canonical optimal radar waveform. -/
theorem trace_canonicalOptimalWaveform_mul_conjTranspose {M L : ℕ} (hM : 0 < M)
    (hML : M ≤ L) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps) :
    ((canonicalOptimalWaveform hML hRT ps * (canonicalOptimalWaveform hML hRT ps)ᴴ).trace).re =
      ps := by
  rw [canonicalOptimalWaveform_mul_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    sortedEigenvectorUnitary_conjTranspose_mul_self hRT.isHermitian, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact sum_waterFillingAlloc hM (sortedEigenvalues_pos hRT) hps

private lemma sensingRateDet_of_mul_conjTranspose_eq_diag {M L N : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps : ℝ)
    {S : Matrix (Fin M) (Fin L) ℂ}
    (hSS : S * Sᴴ = (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun m ↦ (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m : ℂ)) *
      (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    sensingRateDet R_T S N L =
      optimalSensingRateFormula (sortedEigenvalues hRT.isHermitian) ps N L := by
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT.isHermitian
  let eigs := sortedEigenvalues hRT.isHermitian
  let sStar := waterFillingAlloc eigs ps
  let Λ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (eigs m : ℂ))
  let Δ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (sStar m : ℂ))
  have hUU : Uᴴ * U = 1 := sortedEigenvectorUnitary_conjTranspose_mul_self hRT.isHermitian
  have hU_mul : U * Uᴴ = 1 := sortedEigenvectorUnitary_mul_conjTranspose hRT.isHermitian
  have hdet : (1 + Sᴴ * R_T * S).det = ((∏ m : Fin M, (1 + eigs m * sStar m) : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc Sᴴ, Matrix.det_one_add_mul_comm Sᴴ (R_T * S),
      Matrix.mul_assoc R_T S Sᴴ]
    have hmul_eq : R_T * (S * Sᴴ) = (U * Λ * Uᴴ) * (U * Δ * Uᴴ) := by
      rw [hSS]; exact congrArg (· * (U * Δ * Uᴴ)) (spectral_theorem_sorted hRT.isHermitian)
    have hprod : (U * Λ * Uᴴ) * (U * Δ * Uᴴ) = U * (Λ * Δ) * Uᴴ := by
      calc (U * Λ * Uᴴ) * (U * Δ * Uᴴ)
          = U * Λ * (Uᴴ * U) * Δ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Λ * Δ) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hadd_u : U * Uᴴ + U * (Λ * Δ) * Uᴴ = U * (1 + Λ * Δ) * Uᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [hmul_eq, hprod, ← hU_mul, hadd_u, Matrix.det_mul, Matrix.det_mul,
      mul_comm (U.det), mul_assoc (1 + Λ * Δ).det, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, mul_one]
    have hdiag : (1 : Matrix (Fin M) (Fin M) ℂ) + Λ * Δ =
        Matrix.diagonal (fun m ↦ ((1 + eigs m * sStar m : ℝ) : ℂ)) := by
      ext m₁ m₂
      by_cases hm : m₁ = m₂
      · subst hm; simp [Λ, Δ]
      · simp [Λ, Δ, hm]
    rw [hdiag, Matrix.det_diagonal, Complex.ofReal_prod]
  rw [sensingRateDet_def, optimalSensingRateFormula_def, hdet, Complex.ofReal_re,
    Real.logb_prod _ _ (fun m _ ↦ by
      have := sortedEigenvalues_pos hRT m; have := waterFillingAlloc_nonneg eigs ps m; positivity)]

/-- Scalar water-filling optimality: for positive channel gains `eigs` and any nonnegative power
vector `x` with `∑ m, x m ≤ ps`, the sum `∑ m, log(1 + eigs m * x m)` is maximized uniquely at
`waterFillingAlloc eigs ps`. -/
theorem waterFilling_sum_log_le {M : ℕ} (hM : 0 < M) {eigs : Fin M → ℝ}
    (heigs : ∀ m, 0 < eigs m) {ps : ℝ} (hps : 0 ≤ ps) {x : Fin M → ℝ}
    (hx_nn : ∀ m, 0 ≤ x m) (hx_sum : ∑ m, x m ≤ ps) :
    (∑ m : Fin M, Real.log (1 + eigs m * x m) ≤
        ∑ m : Fin M, Real.log (1 + eigs m * waterFillingAlloc eigs ps m)) ∧
      ((∑ m : Fin M, Real.log (1 + eigs m * x m) =
          ∑ m : Fin M, Real.log (1 + eigs m * waterFillingAlloc eigs ps m)) →
        x = waterFillingAlloc eigs ps) := by
  let sStar := waterFillingAlloc eigs ps
  rcases eq_or_lt_of_le hps with rfl | hps_pos
  · have hs0 : sStar = 0 := waterFillingAlloc_of_nonpos eigs le_rfl
    have hx0 : x = 0 := funext fun m ↦ le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ m)).trans hx_sum)
      (hx_nn m)
    simp [sStar, hs0, hx0]
  · let ν := (existsUnique_waterFillingLevel hM heigs hps_pos).choose
    have hν_pos : 0 < ν := (existsUnique_waterFillingLevel hM heigs hps_pos).choose_spec.1.1
    have hsum_s : ∑ m : Fin M, sStar m = ps := sum_waterFillingAlloc hM heigs hps_pos.le
    have hh : 0 < M ∧ (∀ m, 0 < eigs m) ∧ 0 < ps := ⟨hM, heigs, hps_pos⟩
    have hs_eq : ∀ m, sStar m = max 0 (1 / ν - 1 / eigs m) := fun m ↦ by
      dsimp only [sStar, ν]; rw [waterFillingAlloc_def, dite_eq_left hh]; rfl
    have hpos_denom : ∀ m, 0 < 1 + eigs m * sStar m := fun m ↦ by
      have := heigs m; have := waterFillingAlloc_nonneg eigs ps m; positivity
    have hpos_num : ∀ m, 0 < 1 + eigs m * x m := fun m ↦ by
      have := heigs m; have := hx_nn m; positivity
    have hlin_bound (m : Fin M) :
        (1 + eigs m * x m) / (1 + eigs m * sStar m) - 1 ≤ ν * (x m - sStar m) := by
      have hd := (hpos_denom m).ne'
      have hdiff : (1 + eigs m * x m) / (1 + eigs m * sStar m) - 1 =
          (eigs m / (1 + eigs m * sStar m)) * (x m - sStar m) := by field_simp [hd]; ring
      rw [hdiff]
      rcases lt_or_ge 0 (1 / ν - 1 / eigs m) with hact | hinact
      · have hsm : sStar m = 1 / ν - 1 / eigs m := by rw [hs_eq m, max_eq_right hact.le]
        have hslope : eigs m / (1 + eigs m * sStar m) = ν := by
          have heigs_ne := (heigs m).ne'; have hνne := hν_pos.ne'
          rw [hsm]; field_simp [heigs_ne, hνne]; ring
        rw [hslope]
      · have hsm : sStar m = 0 := by rw [hs_eq m, max_eq_left hinact]
        have heigs_le : eigs m ≤ ν :=
          (one_div_le_one_div hν_pos (heigs m)).mp (sub_nonpos.mp hinact)
        rw [hsm, mul_zero, add_zero, div_one, sub_zero]
        exact mul_le_mul_of_nonneg_right heigs_le (hx_nn m)
    have hlog_bound (m : Fin M) :
        Real.log (1 + eigs m * x m) - Real.log (1 + eigs m * sStar m) ≤ ν * (x m - sStar m) := by
      have hconc := Real.log_le_sub_one_of_pos (div_pos (hpos_num m) (hpos_denom m))
      rw [Real.log_div (hpos_num m).ne' (hpos_denom m).ne'] at hconc
      exact hconc.trans (hlin_bound m)
    have hsum_le : ∑ m : Fin M, Real.log (1 + eigs m * x m) ≤
        ∑ m : Fin M, Real.log (1 + eigs m * sStar m) := by
      have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hlog_bound m
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_s] at h1
      have h2 : ν * (∑ m : Fin M, x m - ps) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hν_pos.le (sub_nonpos.mpr hx_sum)
      linarith
    refine ⟨hsum_le, fun heq ↦ funext fun m ↦ ?_⟩
    have hterm_eq : Real.log (1 + eigs m * x m) - Real.log (1 + eigs m * sStar m) =
        ν * (x m - sStar m) := by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hlog_bound j)
        ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hlog_bound m) hne⟩
      rw [Finset.sum_sub_distrib, heq, sub_self, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hsum_s] at hsum_lt
      have h2 : ν * (∑ j : Fin M, x j - ps) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hν_pos.le (sub_nonpos.mpr hx_sum)
      linarith
    have hlog_eq : Real.log ((1 + eigs m * x m) / (1 + eigs m * sStar m)) =
        (1 + eigs m * x m) / (1 + eigs m * sStar m) - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos_num m) (hpos_denom m))
      rw [Real.log_div (hpos_num m).ne' (hpos_denom m).ne'] at h1 ⊢
      linarith [hlin_bound m]
    have hratio_one : (1 + eigs m * x m) / (1 + eigs m * sStar m) = 1 := by
      by_contra hrne
      exact (Real.log_lt_sub_one_of_pos (div_pos (hpos_num m) (hpos_denom m)) hrne).ne hlog_eq
    exact mul_left_cancel₀ (heigs m).ne'
      (add_left_cancel ((div_eq_one_iff_eq (hpos_denom m).ne').mp hratio_one))

/-- Upper bound `sensingRateDet R_T S N L ≤ optimalSensingRateFormula` and equality condition
`S Sᴴ = U_T Δ^⋆ U_Tᴴ` for any feasible radar waveform `S` in the descending spectral order. -/
theorem sensingRateDet_le_optimal {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps)
    {S : Matrix (Fin M) (Fin L) ℂ} (hS : (S * Sᴴ).trace.re ≤ ps) :
    sensingRateDet R_T S N L ≤
        optimalSensingRateFormula (sortedEigenvalues hRT.isHermitian) ps N L ∧
      (sensingRateDet R_T S N L =
          optimalSensingRateFormula (sortedEigenvalues hRT.isHermitian) ps N L →
        S * Sᴴ = (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal
            (fun m ↦ (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m : ℂ)) *
          (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ)ᴴ) := by
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT.isHermitian
  let eigs := sortedEigenvalues hRT.isHermitian
  let sStar := waterFillingAlloc eigs ps
  let Λ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (eigs m : ℂ))
  let Λ_sqrt : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (Real.sqrt (eigs m) : ℂ))
  let Δ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (sStar m : ℂ))
  have hU_mul : U * Uᴴ = 1 := sortedEigenvectorUnitary_mul_conjTranspose hRT.isHermitian
  have hRT_spec : R_T = U * Λ * Uᴴ := spectral_theorem_sorted hRT.isHermitian
  have hΛ_sq : Λ_sqrt * Λ_sqrt = Λ := by
    rw [Matrix.diagonal_mul_diagonal]; ext m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm; simp only [Λ, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (sortedEigenvalues_pos hRT m₁).le)
    · dsimp only [Λ_sqrt, Λ]; rw [Matrix.diagonal_apply_ne _ hm, Matrix.diagonal_apply_ne _ hm]
  have hΛ_her : Λ_sqrtᴴ = Λ_sqrt := diagonal_real_conjTranspose _
  let Q_mat : Matrix (Fin M) (Fin M) ℂ := Uᴴ * S * Sᴴ * U
  have hQ_psd : Q_mat.PosSemidef := by
    have heq : Q_mat = (Uᴴ * S) * (Uᴴ * S)ᴴ := by
      simp [Q_mat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]; exact posSemidef_mul_conjTranspose _
  let B : Matrix (Fin M) (Fin M) ℂ := 1 + Λ_sqrt * Q_mat * Λ_sqrt
  have hB_pd : B.PosDef := by
    have hLQL : (Λ_sqrt * Q_mat * Λ_sqrt).PosSemidef := by
      simpa only [hΛ_her] using hQ_psd.mul_mul_conjTranspose_same Λ_sqrt
    exact posDef_one_add_posSemidef hLQL
  have hdet_B : (1 + Sᴴ * R_T * S).det = B.det := by
    have h1 : Sᴴ * R_T * S = (Sᴴ * U * Λ_sqrt) * (Λ_sqrt * Uᴴ * S) := by
      rw [hRT_spec, ← hΛ_sq]; simp only [Matrix.mul_assoc]
    have h2 : (Λ_sqrt * Uᴴ * S) * (Sᴴ * U * Λ_sqrt) = Λ_sqrt * Q_mat * Λ_sqrt := by
      simp only [Q_mat, Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  let x : Fin M → ℝ := fun m ↦ (Q_mat m m).re
  have hx_nn : ∀ m, 0 ≤ x m := fun m ↦ (Complex.nonneg_iff.mp (hQ_psd.diag_nonneg (i := m))).1
  have hx_sum : ∑ m : Fin M, x m ≤ ps := by
    have htr : Q_mat.trace = (S * Sᴴ).trace := by
      calc (Uᴴ * S * Sᴴ * U).trace = ((Uᴴ * (S * Sᴴ)) * U).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (Uᴴ * (S * Sᴴ))).trace := Matrix.trace_mul_comm _ U
        _ = (S * Sᴴ).trace := by rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    have hsum_eq : ∑ m : Fin M, x m = (Q_mat.trace).re := by simp [Matrix.trace, Complex.re_sum, x]
    rw [hsum_eq, htr]; exact hS
  have hB_diag (m : Fin M) : (B m m).re = 1 + eigs m * x m := by
    have hQ_re : Q_mat m m = (x m : ℂ) := eq_ofReal_re_of_posSemidef_diag hQ_psd m
    simp only [B, Λ_sqrt, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq', hQ_re, ← Complex.ofReal_mul, Complex.add_re,
      Complex.one_re, Complex.ofReal_re]
    calc 1 + Real.sqrt (eigs m) * x m * Real.sqrt (eigs m)
        = 1 + (Real.sqrt (eigs m) * Real.sqrt (eigs m)) * x m := by ring
      _ = 1 + eigs m * x m := by rw [Real.mul_self_sqrt (sortedEigenvalues_pos hRT m).le]
  have hhad := det_re_le_prod_diag_of_posDef hB_pd
  simp_rw [hB_diag] at hhad
  have hdet_pos : 0 < (B.det).re := re_det_pos_of_posDef hB_pd
  have hprod_pos : 0 < ∏ m : Fin M, (1 + eigs m * x m) :=
    Finset.prod_pos fun m _ ↦ by have := sortedEigenvalues_pos hRT m; have := hx_nn m; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff_pos : 0 < (N : ℝ) / (L : ℝ) :=
    div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr (lt_of_lt_of_le hM hML))
  obtain ⟨hwf_le, hwf_eq⟩ := waterFilling_sum_log_le hM (sortedEigenvalues_pos hRT) hps hx_nn hx_sum
  have hle1 : Real.logb 2 (B.det).re ≤ Real.logb 2 (∏ m : Fin M, (1 + eigs m * x m)) :=
    div_le_div_of_nonneg_right (Real.log_le_log hdet_pos hhad) hlog2_pos.le
  have hprod_logb : Real.logb 2 (∏ m : Fin M, (1 + eigs m * x m)) =
      (∑ m : Fin M, Real.log (1 + eigs m * x m)) / Real.log 2 := by
    rw [Real.logb_prod _ _ (fun m _ ↦ by
      have := sortedEigenvalues_pos hRT m; have := hx_nn m; positivity)]
    simp only [Real.logb, Finset.sum_div]
  have hle2 : Real.logb 2 (∏ m : Fin M, (1 + eigs m * x m)) ≤
      ∑ m : Fin M, Real.logb 2 (1 + eigs m * sStar m) := by
    rw [hprod_logb]; simpa only [Real.logb, Finset.sum_div] using
      div_le_div_of_nonneg_right hwf_le hlog2_pos.le
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [sensingRateDet_def, optimalSensingRateFormula_def, hdet_B]
    exact mul_le_mul_of_nonneg_left (hle1.trans hle2) hcoeff_pos.le
  · rw [sensingRateDet_def, optimalSensingRateFormula_def] at heq
    have hsum_logb_eq : Real.logb 2 ((1 + Sᴴ * R_T * S).det).re =
        ∑ m : Fin M, Real.logb 2 (1 + eigs m * sStar m) := mul_left_cancel₀ hcoeff_pos.ne' heq
    rw [← hdet_B, hsum_logb_eq] at hle1
    have h1 : Real.logb 2 (B.det).re = Real.logb 2 (∏ m : Fin M, (1 + eigs m * x m)) := by
      rw [← hdet_B, hsum_logb_eq]; exact le_antisymm hle1 hle2
    have h2 : ∑ m : Fin M, Real.log (1 + eigs m * x m) =
        ∑ m : Fin M, Real.log (1 + eigs m * sStar m) := by
      rw [hprod_logb] at hle1; simp only [Real.logb, ← Finset.sum_div] at hle1
      exact le_antisymm hwf_le ((div_le_div_iff_of_pos_right hlog2_pos).mp hle1)
    have hx_eq : x = sStar := hwf_eq h2
    have hhad_eq : (B.det).re = ∏ m : Fin M, (B m m).re := by
      simp_rw [hB_diag]
      exact Real.logb_injOn_pos (b := (2 : ℝ)) one_lt_two hdet_pos hprod_pos h1
    have hB_diag_mat : B = Matrix.diagonal (fun m ↦ B m m) :=
      (det_re_eq_prod_diag_iff_of_posDef hB_pd).mp hhad_eq
    let Λ_inv : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal (fun m ↦ ((Real.sqrt (eigs m))⁻¹ : ℂ))
    obtain ⟨hΛ_inv_mul, hΛ_mul_inv⟩ := diagonal_mul_inv_sqrt (sortedEigenvalues_pos hRT)
    have hB_diag_eq : Matrix.diagonal (fun m ↦ B m m) = 1 + Λ_sqrt * Δ * Λ_sqrt := by
      ext m₁ m₂
      by_cases hm : m₁ = m₂
      · subst hm
        have hre := eq_ofReal_re_of_posSemidef_diag hB_pd.posSemidef m₁
        rw [Matrix.diagonal_apply_eq, hre, hB_diag m₁, hx_eq]
        simp only [Δ, Λ_sqrt, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
          Matrix.diagonal_apply, ite_mul, zero_mul, Finset.mem_univ, ↓reduceIte,
          mul_ite, mul_zero, Finset.sum_ite_eq', ← Complex.ofReal_mul, ← Complex.ofReal_one,
          ← Complex.ofReal_add]
        refine congrArg Complex.ofReal ?_
        calc 1 + eigs m₁ * sStar m₁
            = 1 + (Real.sqrt (eigs m₁) * Real.sqrt (eigs m₁)) * sStar m₁ := by
                rw [Real.mul_self_sqrt (sortedEigenvalues_pos hRT m₁).le]
          _ = 1 + Real.sqrt (eigs m₁) * sStar m₁ * Real.sqrt (eigs m₁) := by ring
      · simp [Δ, Λ_sqrt, hm]
    have hLQL_eq : Λ_sqrt * Q_mat * Λ_sqrt = Λ_sqrt * Δ * Λ_sqrt :=
      add_left_cancel (hB_diag_mat.trans hB_diag_eq)
    have hQ_eq : Q_mat = Δ := by
      calc Q_mat = (Λ_inv * Λ_sqrt) * Q_mat * (Λ_sqrt * Λ_inv) := by
            rw [hΛ_inv_mul, hΛ_mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = Λ_inv * (Λ_sqrt * Q_mat * Λ_sqrt) * Λ_inv := by simp only [Matrix.mul_assoc]
        _ = Λ_inv * (Λ_sqrt * Δ * Λ_sqrt) * Λ_inv := by rw [hLQL_eq]
        _ = (Λ_inv * Λ_sqrt) * Δ * (Λ_sqrt * Λ_inv) := by simp only [Matrix.mul_assoc]
        _ = Δ := by rw [hΛ_inv_mul, hΛ_mul_inv, Matrix.one_mul, Matrix.mul_one]
    calc S * Sᴴ = (U * Uᴴ) * (S * Sᴴ) * (U * Uᴴ) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * Q_mat * Uᴴ := by simp only [Q_mat, Matrix.mul_assoc]
      _ = U * Δ * Uᴴ := by rw [hQ_eq]

/-- **Water-filling maximal sensing rate**: when `0 < M ≤ L`, `0 < N`, `R_T > 0`, and `0 ≤ p_s`,
`maxSensingRate R_T ps N L` equals `(N / L) ∑_m log₂(1 + λ_m s_m^⋆)` with antitone eigenvalues
`λ_0 ≥ ... ≥ λ_{M-1} > 0`. -/
theorem maxSensingRate_eq_waterFilling {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps) :
    maxSensingRate R_T ps N L =
      optimalSensingRateFormula (sortedEigenvalues hRT.isHermitian) ps N L := by
  let S₀ := canonicalOptimalWaveform hML hRT ps
  have hS₀_feas : (S₀ * S₀ᴴ).trace.re ≤ ps :=
    (trace_canonicalOptimalWaveform_mul_conjTranspose hM hML hRT hps).le
  have hS₀_val : sensingRateDet R_T S₀ N L =
      optimalSensingRateFormula (sortedEigenvalues hRT.isHermitian) ps N L :=
    sensingRateDet_of_mul_conjTranspose_eq_diag hRT ps
      (canonicalOptimalWaveform_mul_conjTranspose hML hRT ps)
  rw [maxSensingRate_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨sensingRateDet R_T S₀ N L, ⟨S₀, hS₀_feas, rfl⟩⟩ ?_
    rintro r ⟨S, hS, rfl⟩; exact (sensingRateDet_le_optimal hM hML hN hRT hps hS).1
  · refine le_csSup ⟨optimalSensingRateFormula (sortedEigenvalues hRT.isHermitian) ps N L, ?_⟩
      ⟨S₀, hS₀_feas, hS₀_val.symm⟩
    rintro r ⟨S, hS, rfl⟩; exact (sensingRateDet_le_optimal hM hML hN hRT hps hS).1

/-- **Optimal sensing waveform characterization**: a feasible waveform `S` with
`Re(tr(S Sᴴ)) ≤ p_s` achieves `maxSensingRate R_T ps N L` if and only if
`S Sᴴ = U_T Δ^⋆ U_Tᴴ` in the decreasing spectral order `sortedEigenvalues hRT.isHermitian`. -/
theorem achieves_maxSensingRate_iff {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps)
    {S : Matrix (Fin M) (Fin L) ℂ} (hS : (S * Sᴴ).trace.re ≤ ps) :
    sensingRateDet R_T S N L = maxSensingRate R_T ps N L ↔
      S * Sᴴ = (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal
          (fun m ↦ (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m : ℂ)) *
        (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  rw [maxSensingRate_eq_waterFilling hM hML hN hRT hps]
  exact ⟨(sensingRateDet_le_optimal hM hML hN hRT hps hS).2,
    sensingRateDet_of_mul_conjTranspose_eq_diag hRT ps⟩

/-- Zero transmit power budget yields zero maximal sensing rate. -/
theorem maxSensingRate_zero {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    maxSensingRate R_T 0 N L = 0 := by
  rw [maxSensingRate_eq_waterFilling hM hML hN hRT le_rfl, optimalSensingRateFormula_def,
    waterFillingAlloc_of_nonpos _ le_rfl]
  simp

/-- Strict monotonicity of the maximal achievable sensing rate with respect to the transmit power
budget `ps` on `[0, ∞)`. -/
theorem maxSensingRate_strictMono_ps {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps₁ ps₂ : ℝ} (hps₁ : 0 ≤ ps₁)
    (hlt : ps₁ < ps₂) :
    maxSensingRate R_T ps₁ N L < maxSensingRate R_T ps₂ N L := by
  have hps₂ : 0 ≤ ps₂ := hps₁.trans hlt.le
  rw [maxSensingRate_eq_waterFilling hM hML hN hRT hps₁,
    maxSensingRate_eq_waterFilling hM hML hN hRT hps₂,
    optimalSensingRateFormula_def, optimalSensingRateFormula_def]
  let eigs := sortedEigenvalues hRT.isHermitian
  have heigs := sortedEigenvalues_pos hRT
  have hcoeff_pos : 0 < (N : ℝ) / (L : ℝ) :=
    div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr (lt_of_lt_of_le hM hML))
  refine mul_lt_mul_of_pos_left ?_ hcoeff_pos
  have hex : ∃ m₀ : Fin M,
      waterFillingAlloc eigs ps₁ m₀ < waterFillingAlloc eigs ps₂ m₀ := by
    by_contra hall; push Not at hall
    have hsum_le : ∑ m : Fin M, waterFillingAlloc eigs ps₂ m ≤
        ∑ m : Fin M, waterFillingAlloc eigs ps₁ m :=
      Finset.sum_le_sum fun m _ ↦ hall m
    rw [sum_waterFillingAlloc hM heigs hps₁, sum_waterFillingAlloc hM heigs hps₂] at hsum_le
    linarith
  obtain ⟨m₀, hm₀⟩ := hex
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
  · rw [Real.logb, Real.logb]
    have hpos₁ : 0 < 1 + eigs m * waterFillingAlloc eigs ps₁ m := by
      have := heigs m; have := waterFillingAlloc_nonneg eigs ps₁ m; positivity
    have hmono := mul_le_mul_of_nonneg_left (waterFillingAlloc_mono hM heigs hlt.le m)
      (heigs m).le
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos₁ (by linarith)) hlog2.le
  · rw [Real.logb, Real.logb]
    have hpos₁ : 0 < 1 + eigs m₀ * waterFillingAlloc eigs ps₁ m₀ := by
      have := heigs m₀; have := waterFillingAlloc_nonneg eigs ps₁ m₀; positivity
    have hstrict := mul_lt_mul_of_pos_left hm₀ (heigs m₀)
    exact div_lt_div_of_pos_right (Real.log_lt_log hpos₁ (by linarith)) hlog2

end WaterFilling

end Papers.arxiv_2201_01422
