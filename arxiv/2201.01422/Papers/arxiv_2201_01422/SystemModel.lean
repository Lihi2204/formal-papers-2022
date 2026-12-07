module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.ZeroForcingModel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Canonical Joint Gaussian Probability Space and Post-Combining Channel Gain Laws

Formalization in Lean 4 under standard Lean axioms of the joint complex Gaussian probability space,
almost-sure full column rank of the channel submatrices, exact Gamma and exponential post-combining
channel-gain laws, mutual independence of near and cell-edge gains, and expected interference-plus-
noise power for Ouyang, Liu, and Yang, "On the Performance of Uplink ISAC Systems"
(`arXiv:2201.01422v2`), re-exporting `ZeroForcingModel`.

## Main declarations
- **Probability space**: `ChannelSpace`, `channelMat`, `channelMeasure`, `ISACSampleSpace`,
  `isacMeasure`, `ae_rank_subChannelMatrix`.
- **Channel-gain laws & independence**: `hasLaw_nearGain_channelMeasure`,
  `hasLaw_edgeGain_channelMeasure`, `indepFun_nearGain_edgeGain_channelMeasure`,
  `hasLaw_nearGain`, `hasLaw_edgeGain`, `indepFun_nearGain_edgeGain`.
- **Interference-plus-noise second moments**: `integrable_norm_sq_radarInterference`,
  `integrable_norm_sq_filteredNoise`, `integrable_norm_sq_radarInterference_add_filteredNoise`,
  `integral_norm_sq_radarInterference`, `integral_norm_sq_filteredNoise`,
  `integral_norm_sq_radarInterference_add_filteredNoise`.

## Source correspondence
- Section II, eq. (1) (`\label{RadCom_Signal_Matrix}`): joint Gaussian channel, target scattering,
  symbol, and AWGN laws (`channelMeasure`, `isacMeasure`).
- Appendix A (`\label{Proof_Theorem_CR_OP}`): Gamma/exponential channel laws (`hasLaw_nearGain`,
  `hasLaw_edgeGain`), mutual independence (`indepFun_nearGain_edgeGain`), and
  interference-plus-noise second moment (`integral_norm_sq_radarInterference_add_filteredNoise`).

-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  Topology

namespace Papers.arxiv_2201_01422

/-! ### Canonical Probability Space and Distributional Laws -/

section ProbabilitySpace

open TauCeti TauCeti.Probability

/-- Sample space `Fin (2 * K) → (Fin N → ℂ)` of `2 * K` i.i.d. `ℂN(0, I_N)` channel vectors. -/
abbrev ChannelSpace (N K : ℕ) : Type := Fin (2 * K) → (Fin N → ℂ)

/-- Assemble the `2 * K` column vectors of `H : ChannelSpace N K` into the `N × (2 * K)` channel
matrix `[h_1 h_{1'} ... h_K h_{K'}]`. -/
def channelMat {N K : ℕ} (H : ChannelSpace N K) : Matrix (Fin N) (Fin (2 * K)) ℂ :=
  Matrix.of fun n j ↦ H j n

/-- Definitional unfolding of `channelMat`. -/
theorem channelMat_def {N K : ℕ} (H : ChannelSpace N K) :
    channelMat H = Matrix.of fun n j ↦ H j n := by rfl

/-- Entry evaluation of `channelMat`. -/
@[simp]
theorem channelMat_apply {N K : ℕ} (H : ChannelSpace N K) (n : Fin N) (j : Fin (2 * K)) :
    channelMat H n j = H j n := by rfl

/-- Canonical product Gaussian probability measure on `ChannelSpace N K`. -/
def channelMeasure (N K : ℕ) : Measure (ChannelSpace N K) :=
  Measure.pi (fun _ : Fin (2 * K) ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1)

/-- Definitional unfolding of `channelMeasure`. -/
theorem channelMeasure_def (N K : ℕ) : channelMeasure N K =
    Measure.pi (fun _ : Fin (2 * K) ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1) := by rfl

/-- `channelMeasure N K` is a probability measure. -/
instance isProbabilityMeasure_channelMeasure (N K : ℕ) :
    IsProbabilityMeasure (channelMeasure N K) := by rw [channelMeasure_def]; infer_instance

/-- Joint sample space for channel `H`, target scattering `Q`, noise `N_mat`, and symbols `x`. -/
abbrev ISACSampleSpace (N M L K : ℕ) : Type :=
  ChannelSpace N K × (Fin N → Fin M → ℂ) × (Fin L → Fin N → ℂ) × (Fin (2 * K) → Fin L → ℂ)

private abbrev qNoiseSymMeasure (N M L K : ℕ) (pc : ℝ) :
    Measure ((Fin N → Fin M → ℂ) × (Fin L → Fin N → ℂ) × (Fin (2 * K) → Fin L → ℂ)) :=
  (Measure.pi (fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).prod
    ((Measure.pi (fun _ : Fin L ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1)).prod
      (Measure.pi (fun _ : Fin (2 * K) ↦ Measure.pi (fun _ : Fin L ↦
        stdComplexGaussianMeasure.map (fun z : ℂ ↦ (Real.sqrt pc : ℂ) * z)))))

/-- Joint product probability measure on `ISACSampleSpace N M L K`. -/
def isacMeasure (N M L K : ℕ) (pc : ℝ) : Measure (ISACSampleSpace N M L K) :=
  (channelMeasure N K).prod
    ((Measure.pi (fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).prod
      ((Measure.pi (fun _ : Fin L ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1)).prod
        (Measure.pi (fun _ : Fin (2 * K) ↦ Measure.pi (fun _ : Fin L ↦
          stdComplexGaussianMeasure.map (fun z : ℂ ↦ (Real.sqrt pc : ℂ) * z))))))

/-- Definitional unfolding of `isacMeasure`. -/
theorem isacMeasure_def (N M L K : ℕ) (pc : ℝ) : isacMeasure N M L K pc =
    (channelMeasure N K).prod
      ((Measure.pi (fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).prod
        ((Measure.pi (fun _ : Fin L ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1)).prod
          (Measure.pi (fun _ : Fin (2 * K) ↦ Measure.pi (fun _ : Fin L ↦
            stdComplexGaussianMeasure.map (fun z : ℂ ↦ (Real.sqrt pc : ℂ) * z)))))) := by rfl

/-- `isacMeasure N M L K pc` is a probability measure. -/
instance isProbabilityMeasure_isacMeasure (N M L K : ℕ) (pc : ℝ) :
    IsProbabilityMeasure (isacMeasure N M L K pc) := by rw [isacMeasure_def]; infer_instance
private lemma nullSingletonClass_stdComplexGaussianMeasure :
    NullSingletonClass stdComplexGaussianMeasure := by
  refine ⟨fun z ↦ ?_⟩
  have hre : stdComplexGaussianMeasure.map Complex.re = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
    have h := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ.map Prod.fst)
      map_re_im_stdComplexGaussianMeasure
    rwa [Measure.map_map continuous_fst.measurable (by fun_prop),
      (MeasureTheory.measurePreserving_fst (μ := gaussianReal 0 (2⁻¹ : ℝ≥0))
        (ν := gaussianReal 0 (2⁻¹ : ℝ≥0))).map_eq] at h
  have : NullSingletonClass (gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  refine measure_mono_null (fun w hw ↦ by
    simp only [Set.mem_singleton_iff] at hw; subst hw; rfl :
      ({z} : Set ℂ) ⊆ Complex.re ⁻¹' {z.re}) ?_
  rw [← Measure.map_apply Complex.continuous_re.measurable (measurableSet_singleton z.re),
    hre, measure_singleton]
private lemma map_uncurry_pi_properComplex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] :
    (Measure.pi (fun _ : I ↦ properComplexGaussianMeasure (0 : J → ℂ) 1)).map
      (fun X : I → J → ℂ ↦ fun p : I × J ↦ X p.1 p.2) =
      properComplexGaussianMeasure (0 : I × J → ℂ) 1 := by
  simp only [properComplexGaussianMeasure_zero_one_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp
      (measurable_pi_apply p.1)) (MeasurableSet.univ_pi hs),
    show (fun X : I → J → ℂ ↦ fun p : I × J ↦ X p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : I ↦ Set.univ.pi (fun j : J ↦ s (i, j))) from by
      ext X; simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall], Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : I × J ↦ stdComplexGaussianMeasure (s p)).symm
private lemma continuous_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)
/-- Almost sure full column rank: when `0 < K` and `2 * K ≤ N`, `subChannelMatrix (channelMat H) k`
has rank `2 * K - 1` almost surely under `channelMeasure N K`. -/
theorem ae_rank_subChannelMatrix {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (k : Fin K) :
    ∀ᵐ H ∂channelMeasure N K, (subChannelMatrix (channelMat H) k).rank = 2 * K - 1 := by
  let r := 2 * K - 1
  let rowEmb : Fin r ↪ Fin N := ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let colEmb : Fin r ↪ Fin (2 * K) := ⟨subChannelCol k, subChannelCol_injective k⟩
  let P : MvPolynomial (Fin (2 * K) × Fin N) ℂ := MvPolynomial.rename Prod.swap
    ((Matrix.mvPolynomialX (Fin N) (Fin (2 * K)) ℂ).submatrix rowEmb colEmb).det
  let E : Matrix (Fin N) (Fin (2 * K)) ℂ :=
    Matrix.of fun a b ↦ if ∃ i : Fin r, rowEmb i = a ∧ colEmb i = b then 1 else 0
  have hE_sub : E.submatrix rowEmb colEmb = 1 := by
    ext i j; simp only [E, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, rowEmb.injective.eq_iff, colEmb.injective.eq_iff]
  have hP_ne : P ≠ 0 := fun h0 ↦ zero_ne_one ((by rw [h0, map_zero] :
      MvPolynomial.eval (fun p : Fin (2 * K) × Fin N ↦ E p.2 p.1) P = 0).symm.trans (by
    have hae := Matrix.aeval_det_submatrix_mvPolynomialX (R := ℂ) E rowEmb colEmb
    rw [hE_sub, Matrix.det_one] at hae
    simp only [P, MvPolynomial.eval_rename]
    exact hae))
  have : NullSingletonClass stdComplexGaussianMeasure :=
    nullSingletonClass_stdComplexGaussianMeasure
  have hnull_H : channelMeasure N K
      {H : ChannelSpace N K | ((channelMat H).submatrix rowEmb colEmb).det = 0} = 0 := by
    rw [show {H : ChannelSpace N K | ((channelMat H).submatrix rowEmb colEmb).det = 0} =
        (fun H : ChannelSpace N K ↦ fun p : Fin (2 * K) × Fin N ↦ H p.1 p.2) ⁻¹'
          {x : Fin (2 * K) × Fin N → ℂ | MvPolynomial.eval x P = 0} from by
        ext H; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        rw [← Matrix.aeval_det_submatrix_mvPolynomialX (R := ℂ) (channelMat H) rowEmb colEmb]
        simp only [P, MvPolynomial.eval_rename]; rfl,
      ← Measure.map_apply
        (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
        (isClosed_eq (continuous_mvPolynomial_eval P) continuous_const).measurableSet,
      show (channelMeasure N K).map
          (fun H : ChannelSpace N K ↦ fun p : Fin (2 * K) × Fin N ↦ H p.1 p.2) =
        Measure.pi (fun _ : Fin (2 * K) × Fin N ↦ stdComplexGaussianMeasure) from by
        rw [channelMeasure_def, map_uncurry_pi_properComplex,
          properComplexGaussianMeasure_zero_one_eq_pi],
      MvPolynomial.measure_pi_setOfPred_eval_eq_zero
        (fun _ : Fin (2 * K) × Fin N ↦ stdComplexGaussianMeasure) P hP_ne]
  rw [ae_iff]; refine measure_mono_null (fun H hH ↦ ?_) hnull_H
  simp only [Set.mem_ofPred_eq] at hH ⊢; by_contra hdet; apply hH
  refine le_antisymm (by simpa [r] using (subChannelMatrix (channelMat H) k).rank_le_card_width) ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨rowEmb, Embedding.refl _, ?_⟩
  simpa only [subChannelMatrix_def, Matrix.submatrix_submatrix, Function.comp_id,
    Function.id_comp, Embedding.coe_refl,
    show (subChannelCol k : Fin (2 * K - 1) → Fin (2 * K)) = ⇑colEmb from rfl] using hdet
private lemma measurable_matrix_inv {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun A : Matrix n n ℂ ↦ A⁻¹) := by
  rw [show (fun A : Matrix n n ℂ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate from
    funext fun A ↦ by ext i j; rw [Matrix.inv_def]; by_cases h : A.det = 0 <;> simp [h]]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable
private lemma measurable_matrix_mul {m n k : Type*} [Fintype n] {α : Type*} [MeasurableSpace α]
    {f : α → Matrix m n ℂ} {g : α → Matrix n k ℂ}
    (hf : ∀ i j, Measurable fun a ↦ f a i j) (hg : ∀ i j, Measurable fun a ↦ g a i j) :
    ∀ i j, Measurable fun a ↦ (f a * g a) i j := fun i j ↦ by
  simp only [Matrix.mul_apply]; exact Finset.measurable_sum _ fun r _ ↦ (hf i r).mul (hg r j)
private lemma measurable_vecNorm {N : ℕ} : Measurable (vecNorm (N := N)) := by
  rw [show (vecNorm (N := N)) = fun v ↦ Real.sqrt (star v ⬝ᵥ v).re from funext vecNorm_def]
  exact (Real.continuous_sqrt.comp (Complex.continuous_re.comp
    (by simp only [dotProduct]; fun_prop))).measurable
private lemma measurable_zfCombiner {N K : ℕ} (k : Fin K) :
    Measurable (fun H : ChannelSpace N K ↦ zfCombiner (channelMat H) k) := by
  have hsub : ∀ n j,
      Measurable (fun H : ChannelSpace N K ↦ subChannelMatrix (channelMat H) k n j) := fun n j ↦ by
    simp only [subChannelMatrix_def, Matrix.submatrix_apply, id_eq, channelMat_apply]
    exact (measurable_pi_apply n).comp (measurable_pi_apply (subChannelCol k j))
  have hgram : Measurable (fun H : ChannelSpace N K ↦
      (subChannelMatrix (channelMat H) k)ᴴ * subChannelMatrix (channelMat H) k) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_matrix_mul (fun r s ↦ continuous_star.measurable.comp (hsub s r)) hsub i j
  have hinv : ∀ i j, Measurable (fun H : ChannelSpace N K ↦
      ((subChannelMatrix (channelMat H) k)ᴴ * subChannelMatrix (channelMat H) k)⁻¹ i j) :=
    fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_matrix_inv.comp hgram))
  have hraw : Measurable (fun H : ChannelSpace N K ↦ zfRawVector (channelMat H) k) := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    simp only [zfRawVector_def, zfPseudoInv_def]
    exact measurable_matrix_mul hsub hinv n (nearSubIdx k)
  refine measurable_pi_iff.mpr fun n ↦ ?_
  simp only [zfCombiner_def, Pi.smul_apply, smul_eq_mul]
  exact continuous_mul.measurable.comp
    ((measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      (measurable_vecNorm.comp hraw))).prodMk ((measurable_pi_apply n).comp hraw))
private lemma measurable_gain_col {N K : ℕ} (k : Fin K) (m : Fin (2 * K)) :
    Measurable (fun H : ChannelSpace N K ↦
      ‖star (zfCombiner (channelMat H) k) ⬝ᵥ (fun n ↦ H m n)‖ ^ 2) :=
  (continuous_norm.measurable.comp (by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun n _ ↦ (continuous_star.measurable.comp
      ((measurable_pi_apply n).comp (measurable_zfCombiner k))).mul
      ((measurable_pi_apply n).comp (measurable_pi_apply m)))).pow_const 2
private lemma measurable_nearGain {N K : ℕ} (k : Fin K) :
    Measurable (fun H : ChannelSpace N K ↦ nearGain (channelMat H) k) := by
  simp only [nearGain_def, nearChannel_def, channelMat_apply]
  exact measurable_gain_col k (nearIdx k)
private lemma measurable_edgeGain {N K : ℕ} (k : Fin K) :
    Measurable (fun H : ChannelSpace N K ↦ edgeGain (channelMat H) k) := by
  simp only [edgeGain_def, edgeChannel_def, channelMat_apply]
  exact measurable_gain_col k (edgeIdx k)
private lemma trace_eq_rank_of_mul_self {ι K : Type*} [Fintype ι] [Field K]
    {M : Matrix ι ι K} (hM : M * M = M) : M.trace = (M.rank : K) := by
  classical
  obtain ⟨L, R, hLR⟩ := M.exists_eq_mul_fin_rank
  have hL_inj : Function.Injective L.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective L).mp
    (Matrix.rank_left_factor_eq (Fintype.card_fin M.rank).symm hLR)
  have hRT_inj : Function.Injective Rᵀ.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective Rᵀ).mp
    (Matrix.rank_left_factor_eq (by rw [Matrix.rank_transpose, Fintype.card_fin])
      (by rw [← Matrix.transpose_mul, ← hLR] : Mᵀ = Rᵀ * Lᵀ))
  have hRL_mul_R : R * L * R = R := by
    ext i j
    have hcol : L *ᵥ (fun a ↦ (R * L * R) a j) = L *ᵥ (fun a ↦ R a j) := funext fun n ↦ by
      have h1 : (L * (R * L * R)) n j = (L * R) n j := by
        calc (L * (R * L * R)) n j = ((L * R) * (L * R)) n j := by simp only [Matrix.mul_assoc]
          _ = (L * R) n j := by rw [← hLR, hM]
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
    exact congrFun (hL_inj hcol) i
  have hRL : R * L = 1 := by
    ext i j
    have hrow : Rᵀ *ᵥ (fun b ↦ (R * L) i b) =
        Rᵀ *ᵥ (fun b ↦ (1 : Matrix (Fin M.rank) (Fin M.rank) K) i b) := funext fun c ↦ by
      have h1 : (R * (L * R)) i c = R i c := by
        rw [← Matrix.mul_assoc]; exact congrFun (congrFun hRL_mul_R i) c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ i (fun b ↦ R b c)]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Finset.mul_sum] at h1
      exact (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring).trans h1
    exact congrFun (hRT_inj hrow) j
  conv_lhs => rw [hLR]
  rw [Matrix.trace_mul_comm, hRL, Matrix.trace_one, Fintype.card_fin]
private lemma map_vecNorm_sq_orthProj {N r : ℕ} (hr : 0 < r)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ_her : Q.IsHermitian) (hQ_idem : Q * Q = Q)
    (hQ_trace : Q.trace = (r : ℂ)) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).map
      (fun h : Fin N → ℂ ↦ vecNorm (Q *ᵥ h) ^ 2) = gammaMeasure (r : ℝ) 1 := by
  let μ := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
  let E := EuclideanSpace ℝ (Fin N ⊕ Fin N)
  let φ : (Fin N → ℂ) → E := fun h ↦ Real.sqrt 2 • complexToRealEuclidean (Fin N) h
  have hμ_φ : μ.map φ = stdGaussian E := by
    have haff := map_add_smul_multivariateGaussian (0 : E)
      ((Matrix.PosSemidef.one (n := Fin N ⊕ Fin N)).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      0 (Real.sqrt 2)
    simp only [zero_add, smul_zero, Real.sq_sqrt zero_le_two, smul_smul,
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, multivariateGaussian_zero_one] at haff
    rw [← haff, ← show μ.map (complexToRealEuclidean (Fin N)) =
        multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) from by
        rw [map_complexToRealEuclidean_properComplexGaussianMeasure]
        simp [complexGaussianRealCovariance_def, Matrix.realify_one],
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  let T : E →ₗ[ℝ] E := Q.realify.toEuclideanLin
  have hQ_real_idem : Q.realify * Q.realify = Q.realify := by rw [← Matrix.realify_mul, hQ_idem]
  have hT_proj : ∀ x : E, T x = (LinearMap.range T).starProjection x := fun x ↦
    (Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self T x) (by
      rintro _ ⟨z, rfl⟩
      have hsym : T.IsSymmetric := fun u v ↦ by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial,
          show Q.realify.IsSymm from by
            rw [Matrix.IsSymm, ← Matrix.realify_conjTranspose, hQ_her.eq]]
      rw [hsym z (x - T x), map_sub, show T (T x) = T x from by
        change WithLp.toLp 2 (Q.realify *ᵥ (WithLp.toLp 2 (Q.realify *ᵥ x.ofLp)).ofLp) =
          WithLp.toLp 2 (Q.realify *ᵥ x.ofLp)
        rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hQ_real_idem],
        sub_self, inner_zero_right])).symm
  have hfinrank : Module.finrank ℝ (LinearMap.range T) = 2 * r := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.cast_injective (by
      rw [← trace_eq_rank_of_mul_self hQ_real_idem]
      have htr_re : Q.trace.re = (r : ℝ) := by simpa using congrArg Complex.re hQ_trace
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
        Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, RCLike.re_to_complex,
        Nat.cast_mul, Nat.cast_ofNat]
      have hsum_re : ∑ n : Fin N, (Q n n).re = Q.trace.re := by simp [Matrix.trace, Complex.re_sum]
      linarith : (Q.realify.rank : ℝ) = ((2 * r : ℕ) : ℝ))
  have hnorm_eq : ∀ h : Fin N → ℂ,
      vecNorm (Q *ᵥ h) ^ 2 = (2⁻¹ : ℝ) * ‖(LinearMap.range T).starProjection (φ h)‖ ^ 2 := by
    intro h; rw [← hT_proj (φ h), show T (φ h) = φ (Q *ᵥ h) from by
      dsimp only [T, φ]; rw [map_smul, ← complexToRealEuclidean_mulVec]]
    have hφ_norm : ‖φ (Q *ᵥ h)‖ ^ 2 = 2 * vecNorm (Q *ᵥ h) ^ 2 := by
      dsimp only [φ]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt zero_le_two,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs,
        sq_abs, ← Finset.sum_add_distrib, vecNorm_sq]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun n _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq])
    linarith
  have hstd := (LinearMap.range T).map_norm_sq_starProjection_stdGaussian
  rw [hfinrank, Nat.cast_mul, Nat.cast_ofNat] at hstd
  rw [show (fun h : Fin N → ℂ ↦ vecNorm (Q *ᵥ h) ^ 2) = (fun y : ℝ ↦ (2⁻¹ : ℝ) * y) ∘
      (fun x : E ↦ ‖(LinearMap.range T).starProjection x‖ ^ 2) ∘ φ from funext hnorm_eq,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hμ_φ, hstd,
    chiSquaredMeasure_eq_gammaMeasure (by positivity), gammaMeasure_map_const_mul (by norm_num)]
  congr 1 <;> norm_num
private lemma map_norm_sq_unit_dotProduct_properComplexGaussian {N : ℕ}
    {w : Fin N → ℂ} (hw : vecNorm w = 1) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).map
      (fun h : Fin N → ℂ ↦ ‖star w ⬝ᵥ h‖ ^ 2) = expMeasure 1 := by
  let L : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ n ↦ star (w n)
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_one, Matrix.mul_apply, Matrix.one_apply_eq]
    change ∑ n : Fin N, L 0 n * Lᴴ n 0 = 1
    rw [show (∑ n : Fin N, L 0 n * Lᴴ n 0) = star w ⬝ᵥ w from by
      simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun n _ ↦ by simp [L],
      star_dotProduct_self_eq_vecNorm_sq, hw]; norm_num
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ)
    (Matrix.PosSemidef.one (n := Fin N)) L 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  have hmod := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (Matrix.PosSemidef.one (n := Fin 1)) 0
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
    Measure.map_id'] at hmod
  rw [show (fun h : Fin N → ℂ ↦ ‖star w ⬝ᵥ h‖ ^ 2) =
      (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) ∘ (fun h : Fin N → ℂ ↦ L *ᵥ h + 0) from
      funext fun h ↦ by simp [L, Matrix.mulVec, dotProduct],
    ← Measure.map_map (by fun_prop) (by fun_prop), haff, hmod]
private def insertCol {N R : ℕ} (p : Fin (R + 1)) (v : Fin N → ℂ) (M : Fin R → (Fin N → ℂ)) :
    Fin (R + 1) → (Fin N → ℂ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) ↦ Fin N → ℂ) p).symm (v, M)
private lemma insertCol_same {N R : ℕ} (p : Fin (R + 1)) (v : Fin N → ℂ) (M : Fin R → (Fin N → ℂ)) :
    insertCol p v M p = v := by simp [insertCol, MeasurableEquiv.piFinSuccAbove_symm_apply]
private lemma insertCol_succAbove {N R : ℕ} (p : Fin (R + 1)) (v : Fin N → ℂ)
    (M : Fin R → (Fin N → ℂ)) (j : Fin R) : insertCol p v M (p.succAbove j) = M j := by
  simp [insertCol, MeasurableEquiv.piFinSuccAbove_symm_apply]
private def combineEdge {N K : ℕ} (k : Fin K)
    (q : (Fin N → ℂ) × (Fin (2 * K - 1) → (Fin N → ℂ))) : ChannelSpace N K :=
  fun j ↦ insertCol ((edgeIdx k).cast (by have := k.isLt; omega)) q.1 q.2
    ((finCongr (by have := k.isLt; omega)).symm j)
private def combineNear {N K : ℕ} (k : Fin K)
    (q : (Fin N → ℂ) × (Fin (2 * K - 2) → (Fin N → ℂ))) : Fin (2 * K - 1) → (Fin N → ℂ) :=
  fun r ↦ insertCol ((nearSubIdx k).cast (by have := k.isLt; omega)) q.1 q.2
    ((finCongr (by have := k.isLt; omega)).symm r)
private lemma measurePreserving_insertCol_congr {N R S : ℕ} (p : Fin (R + 1))
    (e : Fin (R + 1) ≃ Fin S) :
    MeasurePreserving (fun q : (Fin N → ℂ) × (Fin R → (Fin N → ℂ)) ↦
        fun j : Fin S ↦ insertCol p q.1 q.2 (e.symm j))
      ((properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
        (Measure.pi fun _ : Fin R ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1))
      (Measure.pi fun _ : Fin S ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1) := by
  let γN := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
  rw [← show (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin S ↦ Fin N → ℂ) e) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) ↦ Fin N → ℂ) p).symm) =
      fun q : (Fin N → ℂ) × (Fin R → (Fin N → ℂ)) ↦
        fun j : Fin S ↦ insertCol p q.1 q.2 (e.symm j) from
      funext fun q ↦ funext fun j ↦ by
        simp [insertCol, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]]
  exact (measurePreserving_piCongrLeft (fun _ : Fin S ↦ γN) e).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (R + 1) ↦ γN) p).symm
private lemma measurePreserving_combineEdge {N K : ℕ} (k : Fin K) :
    MeasurePreserving (combineEdge (N := N) k)
      ((properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
        (Measure.pi fun _ : Fin (2 * K - 1) ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1))
      (channelMeasure N K) :=
  measurePreserving_insertCol_congr ((edgeIdx k).cast (by have := k.isLt; omega))
    (finCongr (by have := k.isLt; omega))
private lemma measurePreserving_combineNear {N K : ℕ} (k : Fin K) :
    MeasurePreserving (combineNear (N := N) k)
      ((properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
        (Measure.pi fun _ : Fin (2 * K - 2) ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1))
      (Measure.pi fun _ : Fin (2 * K - 1) ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1) :=
  measurePreserving_insertCol_congr ((nearSubIdx k).cast (by have := k.isLt; omega))
    (finCongr (by have := k.isLt; omega))
private lemma subChannelMatrix_combineEdge {N K : ℕ} (k : Fin K) (h_edge : Fin N → ℂ)
    (H_sub : Fin (2 * K - 1) → (Fin N → ℂ)) :
    subChannelMatrix (channelMat (combineEdge k (h_edge, H_sub))) k =
      Matrix.of fun n r ↦ H_sub r n := by
  ext n r; simp [subChannelMatrix_def, combineEdge, subChannelCol_def, insertCol_succAbove]
private lemma edgeChannel_combineEdge {N K : ℕ} (k : Fin K) (h_edge : Fin N → ℂ)
    (H_sub : Fin (2 * K - 1) → (Fin N → ℂ)) :
    edgeChannel (channelMat (combineEdge k (h_edge, H_sub))) k = h_edge := by
  ext n; simp [combineEdge, insertCol_same]
private lemma nearChannel_combineEdge {N K : ℕ} (k : Fin K) (h_edge : Fin N → ℂ)
    (H_sub : Fin (2 * K - 1) → (Fin N → ℂ)) :
    nearChannel (channelMat (combineEdge k (h_edge, H_sub))) k = H_sub (nearSubIdx k) := by
  ext n; rw [← subChannelMatrix_col_nearSubIdx, subChannelMatrix_combineEdge, Matrix.of_apply]
private lemma nearChannel_combineNear {N K : ℕ} (k : Fin K) (h_edge h_near : Fin N → ℂ)
    (H_other : Fin (2 * K - 2) → (Fin N → ℂ)) :
    nearChannel (channelMat (combineEdge k (h_edge, combineNear k (h_near, H_other)))) k =
      h_near := by
  rw [nearChannel_combineEdge]; ext n; simp [combineNear, insertCol_same]
private lemma otherChannelMatrix_combineNear {N K : ℕ} (k : Fin K) (h_edge h_near : Fin N → ℂ)
    (H_other : Fin (2 * K - 2) → (Fin N → ℂ)) :
    otherChannelMatrix (channelMat (combineEdge k (h_edge, combineNear k (h_near, H_other)))) k =
      Matrix.of fun n s ↦ H_other s n := by
  ext n s; rw [otherChannelMatrix_def, Matrix.submatrix_apply, id_eq, subChannelMatrix_combineEdge,
    Matrix.of_apply]; simp [combineNear, otherChannelCol_def, insertCol_succAbove]
private lemma ae_rank_Hsub {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (k : Fin K) :
    ∀ᵐ H_sub ∂(Measure.pi fun _ : Fin (2 * K - 1) ↦
      properComplexGaussianMeasure (0 : Fin N → ℂ) 1),
      (Matrix.of fun n r ↦ H_sub r n).rank = 2 * K - 1 := by
  obtain ⟨h₀, hh₀⟩ := (Measure.ae_ae_of_ae_prod
    ((measurePreserving_combineEdge (N := N) k).quasiMeasurePreserving.ae
      (ae_rank_subChannelMatrix hK hN k))).exists
  filter_upwards [hh₀] with H_sub hH; rwa [← subChannelMatrix_combineEdge k h₀ H_sub]
/-- Marginal law of the `k`-th near-user effective channel gain `|w_kᴴ h_k|^2` under
`channelMeasure N K`: when `0 < K` and `2 * K ≤ N`, it follows the Gamma distribution
`Gamma(N - 2 * K + 2, 1)`. -/
theorem hasLaw_nearGain_channelMeasure {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (k : Fin K) :
    HasLaw (fun H ↦ nearGain (channelMat H) k)
      (gammaMeasure (antennaExcessSucc N K : ℝ) 1) (channelMeasure N K) := by
  have hmeas_gain := measurable_nearGain (N := N) k
  refine ⟨hmeas_gain.aemeasurable, ?_⟩
  let γN := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
  let μother := Measure.pi (fun _ : Fin (2 * K - 2) ↦ γN)
  have hmp₁ := measurePreserving_combineEdge (N := N) k
  have hmp₂ := measurePreserving_combineNear (N := N) k
  have hae_other : ∀ᵐ H_other ∂μother, ∀ᵐ h_near ∂γN,
      (subChannelMatrix (channelMat (combineEdge k (0, combineNear k (h_near, H_other)))) k).rank =
        2 * K - 1 := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μother) (ν := γN)).quasiMeasurePreserving.ae
        (hmp₂.quasiMeasurePreserving.ae (ae_rank_Hsub hK hN k)))] with H_other hH
    filter_upwards [hH] with h_near hn
    rwa [subChannelMatrix_combineEdge k 0 (combineNear k (h_near, H_other))]
  have hmeas_sub : Measurable (fun H_sub : Fin (2 * K - 1) → (Fin N → ℂ) ↦
      nearGain (channelMat (combineEdge k (0, H_sub))) k) :=
    hmeas_gain.comp (hmp₁.measurable.comp (measurable_prodMk_left (x := 0)))
  have hmeas_g : Measurable (fun q : (Fin N → ℂ) × (Fin (2 * K - 2) → (Fin N → ℂ)) ↦
      nearGain (channelMat (combineEdge k (0, combineNear k q))) k) :=
    hmeas_sub.comp hmp₂.measurable
  rw [← hmp₁.map_eq, Measure.map_map hmeas_gain hmp₁.measurable,
    show (fun H ↦ nearGain (channelMat H) k) ∘ combineEdge k =
      (fun H_sub ↦ nearGain (channelMat (combineEdge k (0, H_sub))) k) ∘ Prod.snd from
      funext fun ⟨_, H_sub⟩ ↦ by simp only [Function.comp_apply, nearGain_def, zfCombiner_def,
        zfRawVector_def, zfPseudoInv_def, subChannelMatrix_combineEdge, nearChannel_combineEdge],
    ← Measure.map_map hmeas_sub measurable_snd, MeasureTheory.measurePreserving_snd.map_eq,
    ← hmp₂.map_eq, Measure.map_map hmeas_sub hmp₂.measurable]
  refine Measure.ext fun s hs ↦ ?_
  change (Measure.map (fun q ↦
    nearGain (channelMat (combineEdge k (0, combineNear k q))) k) (γN.prod μother)) s = _
  rw [Measure.map_apply hmeas_g hs, Measure.prod_apply_symm (hmeas_g hs)]
  have hae_slice : (fun H_other : Fin (2 * K - 2) → (Fin N → ℂ) ↦
      γN ((fun h_near : Fin N → ℂ ↦ (h_near, H_other)) ⁻¹'
        ((fun q ↦ nearGain (channelMat (combineEdge k (0, combineNear k q))) k) ⁻¹' s))) =ᵐ[μother]
      fun _ ↦ gammaMeasure (antennaExcessSucc N K : ℝ) 1 s := by
    filter_upwards [hae_other] with H_other hH_other
    obtain ⟨_, hh₀⟩ := hH_other.exists
    let A_other : Matrix (Fin N) (Fin (2 * K - 2)) ℂ := Matrix.of fun n s ↦ H_other s n
    let Q_other : Matrix (Fin N) (Fin N) ℂ := orthProjComplement A_other
    have hQ_trace : Q_other.trace = ((antennaExcessSucc N K : ℕ) : ℂ) := by
      have htr : Q_other.trace = (N : ℂ) - ((2 * K - 2 : ℕ) : ℂ) := by
        simpa only [otherChannelMatrix_combineNear, A_other, Q_other] using
          trace_orthProjComplement_of_rank_eq hh₀
      rw [htr, antennaExcessSucc_def, ← Nat.cast_sub (by omega),
        show N - (2 * K - 2) = N - 2 * K + 2 by omega]
    have hae_eq : (fun h_near : Fin N → ℂ ↦
        nearGain (channelMat (combineEdge k (0, combineNear k (h_near, H_other)))) k) =ᵐ[γN]
        (fun h_near : Fin N → ℂ ↦ vecNorm (Q_other *ᵥ h_near) ^ 2) := by
      filter_upwards [hH_other] with h_near hn
      rw [nearGain_def, norm_sq_star_zfCombiner_dotProduct_nearChannel_eq_vecNorm_sq hn,
        otherChannelMatrix_combineNear, nearChannel_combineNear]
    change γN ((fun h_near : Fin N → ℂ ↦
      nearGain (channelMat (combineEdge k (0, combineNear k (h_near, H_other)))) k) ⁻¹' s) = _
    rw [← Measure.map_apply (f := fun h_near : Fin N → ℂ ↦
          nearGain (channelMat (combineEdge k (0, combineNear k (h_near, H_other)))) k)
        (hmeas_g.comp (measurable_id.prodMk measurable_const)) hs,
      Measure.map_congr hae_eq, map_vecNorm_sq_orthProj (by rw [antennaExcessSucc_def]; omega)
        (isHermitian_orthProjComplement A_other) (by
          simpa only [otherChannelMatrix_combineNear, A_other, Q_other] using
            orthProjComplement_mul_self_of_rank_eq hh₀) hQ_trace]
  rw [lintegral_congr_ae hae_slice, lintegral_const, measure_univ, mul_one]
private lemma measure_inter_nearGain_edgeGain {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (k : Fin K) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    channelMeasure N K ((fun H ↦ nearGain (channelMat H) k) ⁻¹' s ∩
      (fun H ↦ edgeGain (channelMat H) k) ⁻¹' t) =
      channelMeasure N K ((fun H ↦ nearGain (channelMat H) k) ⁻¹' s) * expMeasure 1 t := by
  classical
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm_near := measurable_nearGain (N := N) k; have hm_edge := measurable_edgeGain (N := N) k
  let γN := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
  let μsub := Measure.pi (fun _ : Fin (2 * K - 1) ↦ γN)
  have hmp₁ := measurePreserving_combineEdge (N := N) k
  have hnear_indep_edge : ∀ (h_edge : Fin N → ℂ) (H_sub : Fin (2 * K - 1) → (Fin N → ℂ)),
      nearGain (channelMat (combineEdge k (h_edge, H_sub))) k =
        nearGain (channelMat (combineEdge k (0, H_sub))) k := fun _ _ ↦ by
    simp only [nearGain_def, zfCombiner_def, zfRawVector_def, zfPseudoInv_def,
      subChannelMatrix_combineEdge, nearChannel_combineEdge]
  rw [← hmp₁.measure_preimage ((hm_near hs).inter (hm_edge ht)).nullMeasurableSet,
    ← hmp₁.measure_preimage (hm_near hs).nullMeasurableSet,
    Measure.prod_apply_symm (hmp₁.measurable ((hm_near hs).inter (hm_edge ht))),
    Measure.prod_apply_symm (hmp₁.measurable (hm_near hs))]
  have hae_inter : (fun H_sub : Fin (2 * K - 1) → (Fin N → ℂ) ↦
      γN ((fun h_edge : Fin N → ℂ ↦ (h_edge, H_sub)) ⁻¹'
        (combineEdge k ⁻¹' ((fun H ↦ nearGain (channelMat H) k) ⁻¹' s ∩
          (fun H ↦ edgeGain (channelMat H) k) ⁻¹' t)))) =ᵐ[μsub]
      fun H_sub ↦ γN ((fun h_edge : Fin N → ℂ ↦ (h_edge, H_sub)) ⁻¹'
        (combineEdge k ⁻¹' ((fun H ↦ nearGain (channelMat H) k) ⁻¹' s))) * expMeasure 1 t := by
    filter_upwards [ae_rank_Hsub hK hN k] with H_sub hH_sub
    let H₀ := combineEdge k (0, H_sub); let w := zfCombiner (channelMat H₀) k
    have hexp_t : γN ((fun h_edge : Fin N → ℂ ↦
        edgeGain (channelMat (combineEdge k (h_edge, H_sub))) k) ⁻¹' t) = expMeasure 1 t := by
      rw [← Measure.map_apply
          (f := fun h_edge : Fin N → ℂ ↦ edgeGain (channelMat (combineEdge k (h_edge, H_sub))) k)
          (hm_edge.comp (hmp₁.measurable.comp (measurable_id.prodMk measurable_const))) ht,
        show (fun h_edge : Fin N → ℂ ↦ edgeGain (channelMat (combineEdge k (h_edge, H_sub))) k) =
          fun h_edge ↦ ‖star w ⬝ᵥ h_edge‖ ^ 2 from funext fun h_edge ↦ by
            rw [edgeGain_def, show zfCombiner (channelMat (combineEdge k (h_edge, H_sub))) k = w by
              simp only [w, H₀, zfCombiner_def, zfRawVector_def, zfPseudoInv_def,
                subChannelMatrix_combineEdge], edgeChannel_combineEdge k h_edge H_sub],
        map_norm_sq_unit_dotProduct_properComplexGaussian (vecNorm_zfCombiner_of_rank_eq
          (by rwa [subChannelMatrix_combineEdge k 0 H_sub] :
            (subChannelMatrix (channelMat H₀) k).rank = 2 * K - 1))]
    rw [show ((fun h_edge : Fin N → ℂ ↦ (h_edge, H_sub)) ⁻¹' (combineEdge k ⁻¹'
          ((fun H ↦ nearGain (channelMat H) k) ⁻¹' s ∩
            (fun H ↦ edgeGain (channelMat H) k) ⁻¹' t))) =
        if nearGain (channelMat H₀) k ∈ s then
          ((fun h_edge : Fin N → ℂ ↦ edgeGain (channelMat (combineEdge k (h_edge, H_sub))) k) ⁻¹' t)
        else ∅ from by
          ext h_edge; split_ifs with hm <;> simp [hnear_indep_edge h_edge H_sub, H₀, hm],
      show ((fun h_edge : Fin N → ℂ ↦ (h_edge, H_sub)) ⁻¹'
          (combineEdge k ⁻¹' ((fun H ↦ nearGain (channelMat H) k) ⁻¹' s))) =
        if nearGain (channelMat H₀) k ∈ s then Set.univ else ∅ from by
        ext h_edge; split_ifs with hm <;> simp [hnear_indep_edge h_edge H_sub, H₀, hm]]
    split_ifs with hm <;> simp [hexp_t]
  rw [lintegral_congr_ae hae_inter, lintegral_mul_const']; exact measure_ne_top _ _

/-- Marginal law of `edgeGain` under `channelMeasure N K`: `expMeasure 1` when `0 < K` and
`2 * K ≤ N`. -/
theorem hasLaw_edgeGain_channelMeasure {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (k : Fin K) :
    HasLaw (fun H ↦ edgeGain (channelMat H) k) (expMeasure 1) (channelMeasure N K) := by
  have hm := measurable_edgeGain (N := N) k
  refine ⟨hm.aemeasurable, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply hm ht]
  simpa only [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] using
    measure_inter_nearGain_edgeGain hK hN k MeasurableSet.univ ht
/-- Independence of `nearGain` and `edgeGain` under `channelMeasure N K` when `0 < K` and
`2 * K ≤ N`. -/
theorem indepFun_nearGain_edgeGain_channelMeasure {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (k : Fin K) :
    IndepFun (fun H ↦ nearGain (channelMat H) k) (fun H ↦ edgeGain (channelMat H) k)
      (channelMeasure N K) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [measure_inter_nearGain_edgeGain hK hN k hs ht,
    ← Measure.map_apply (measurable_edgeGain k) ht,
    (hasLaw_edgeGain_channelMeasure hK hN k).map_eq]
private lemma hasLaw_fst_isacMeasure {N M L K : ℕ} {α : Type*} [MeasurableSpace α]
    {f : ChannelSpace N K → α} {ν : Measure α} (hf : Measurable f)
    (hlaw : HasLaw f ν (channelMeasure N K)) (pc : ℝ) :
    HasLaw (fun ω : ISACSampleSpace N M L K ↦ f ω.1) ν (isacMeasure N M L K pc) := by
  refine ⟨(hf.comp measurable_fst).aemeasurable, ?_⟩
  change (isacMeasure N M L K pc).map (f ∘ Prod.fst) = ν
  rw [← Measure.map_map hf measurable_fst, isacMeasure_def,
    MeasureTheory.measurePreserving_fst.map_eq, hlaw.map_eq]
/-- Marginal law of `nearGain` on `isacMeasure N M L K pc`: `Gamma(N - 2 * K + 2, 1)`. -/
theorem hasLaw_nearGain {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (pc : ℝ) (k : Fin K) :
    HasLaw (fun ω : ISACSampleSpace N M L K ↦ nearGain (channelMat ω.1) k)
      (gammaMeasure (antennaExcessSucc N K : ℝ) 1) (isacMeasure N M L K pc) :=
  hasLaw_fst_isacMeasure (measurable_nearGain (N := N) k)
    (hasLaw_nearGain_channelMeasure hK hN k) pc
/-- Marginal law of `edgeGain` on `isacMeasure N M L K pc`: `expMeasure 1`. -/
theorem hasLaw_edgeGain {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (pc : ℝ) (k : Fin K) :
    HasLaw (fun ω : ISACSampleSpace N M L K ↦ edgeGain (channelMat ω.1) k)
      (expMeasure 1) (isacMeasure N M L K pc) :=
  hasLaw_fst_isacMeasure (measurable_edgeGain (N := N) k)
    (hasLaw_edgeGain_channelMeasure hK hN k) pc
/-- Mutual independence of `nearGain` and `edgeGain` on `isacMeasure N M L K pc`. -/
theorem indepFun_nearGain_edgeGain {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (pc : ℝ) (k : Fin K) :
    IndepFun (fun ω : ISACSampleSpace N M L K ↦ nearGain (channelMat ω.1) k)
      (fun ω : ISACSampleSpace N M L K ↦ edgeGain (channelMat ω.1) k)
      (isacMeasure N M L K pc) := by
  have hmp : MeasurePreserving (Prod.fst : ISACSampleSpace N M L K → ChannelSpace N K)
      (isacMeasure N M L K pc) (channelMeasure N K) := MeasureTheory.measurePreserving_fst
  have hm₁ := measurable_nearGain (N := N) k; have hm₂ := measurable_edgeGain (N := N) k
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [show (fun ω : ISACSampleSpace N M L K ↦ nearGain (channelMat ω.1) k) ⁻¹' s =
        Prod.fst ⁻¹' ((fun H : ChannelSpace N K ↦ nearGain (channelMat H) k) ⁻¹' s) from rfl,
    show (fun ω : ISACSampleSpace N M L K ↦ edgeGain (channelMat ω.1) k) ⁻¹' t =
        Prod.fst ⁻¹' ((fun H : ChannelSpace N K ↦ edgeGain (channelMat H) k) ⁻¹' t) from rfl,
    ← Set.preimage_inter, hmp.measure_preimage ((hm₁ hs).inter (hm₂ ht)).nullMeasurableSet,
    hmp.measure_preimage (hm₁ hs).nullMeasurableSet,
    hmp.measure_preimage (hm₂ ht).nullMeasurableSet]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp
    (indepFun_nearGain_edgeGain_channelMeasure hK hN k)) s t hs ht
private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) (hint : Integrable g ν) : Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure hg.aestronglyMeasurable hmp.measurable.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)
private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h1 := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable : AEStronglyMeasurable g (μ.map f))
  rw [hmp.map_eq] at h1; exact h1.symm
private lemma integrable_norm_sq_dotProduct_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖z ⬝ᵥ v‖ ^ 2)
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hsum : MemLp (fun z : ι → ℂ ↦ ∑ i : ι, z i * v i) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ by
      simpa [mul_comm] using (memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ)
        (1 : Matrix ι ι ℂ) i 2 (by simp)).const_mul (v i)
  simpa only [dotProduct, memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable] using hsum
private lemma integral_norm_sq_dotProduct_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    ∫ z : ι → ℂ, ‖z ⬝ᵥ v‖ ^ 2
      ∂properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) = ∑ i : ι, ‖v i‖ ^ 2 := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hterm : ∀ i j : ι, (fun z : ι → ℂ ↦ (z i * v i) * star (z j * v j)) =
      fun z : ι → ℂ ↦ (v i * star (v j)) * (z i * star (z j)) :=
    fun i j ↦ funext fun z ↦ by rw [star_mul']; ring
  have hint_prod : ∀ i j : ι,
      Integrable (fun z : ι → ℂ ↦ (z i * v i) * star (z j * v j)) μ := fun i j ↦ by
    have h := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ)
      (1 : Matrix ι ι ℂ) i j
    simp only [Pi.zero_apply, sub_zero] at h; rw [hterm i j]; exact h.const_mul (v i * star (v j))
  simp_rw [show ∀ z : ι → ℂ, ‖z ⬝ᵥ v‖ ^ 2 =
      (∑ i : ι, ∑ j : ι, (z i * v i) * star (z j * v j)).re from fun z ↦ by
    rw [← Complex.ofReal_re (‖z ⬝ᵥ v‖ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj']
    congr 1; simp only [dotProduct, Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm]
  have hint_sum := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  have hre_comm := Complex.reCLM.integral_comp_comm hint_sum
  simp only [Complex.reCLM_apply] at hre_comm
  rw [hre_comm, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  simp only [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j,
    Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  · have hcov := integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ)
      (Matrix.PosSemidef.one (n := ι)) i i
    simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq] at hcov
    rw [hterm i i, integral_const_mul, hcov, mul_one, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · have hcov := integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ)
      (Matrix.PosSemidef.one (n := ι)) i j
    simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_ne hji.symm] at hcov
    rw [hterm i j, integral_const_mul, hcov, mul_zero]
private lemma norm_dotProduct_sq_le {N : ℕ} (w z : Fin N → ℂ) :
    ‖star w ⬝ᵥ z‖ ^ 2 ≤ vecNorm w ^ 2 * ∑ n : Fin N, ‖z n‖ ^ 2 := by
  rw [vecNorm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun n _ ↦ by rw [Pi.star_apply, norm_mul, norm_star])) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖w n‖) (fun n ↦ ‖z n‖))
private lemma norm_dotProduct_zfCombiner_sq_le {N K : ℕ} (H : ChannelSpace N K) (k : Fin K)
    (z : Fin N → ℂ) : ‖star (zfCombiner (channelMat H) k) ⬝ᵥ z‖ ^ 2 ≤ ∑ n : Fin N, ‖z n‖ ^ 2 :=
  (norm_dotProduct_sq_le _ z).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (vecNorm_zfCombiner_sq_le_one (channelMat H) k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
private lemma norm_sq_radarInterference_le {N M L K : ℕ}
    (H : ChannelSpace N K) (R_T : Matrix (Fin M) (Fin M) ℂ) (Q_raw : Fin N → Fin M → ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (k : Fin K) (i : Fin L) :
    ‖radarInterference (channelMat H) R_T (Matrix.of Q_raw) S k i‖ ^ 2 ≤
      ∑ n : Fin N, ‖Q_raw n ⬝ᵥ (fun m ↦ (CFC.sqrt R_T * S) m i)‖ ^ 2 := by
  rw [radarInterference_def, show
    (fun n : Fin N ↦ (targetResponseConjTranspose R_T (Matrix.of Q_raw) * S) n i) =
      fun n ↦ Q_raw n ⬝ᵥ (fun m ↦ (CFC.sqrt R_T * S) m i) from
      funext fun n ↦ by rw [targetResponseConjTranspose_def, Matrix.mul_assoc]; rfl]
  exact norm_dotProduct_zfCombiner_sq_le H k _
private lemma norm_sq_filteredNoise_le {N L K : ℕ}
    (H : ChannelSpace N K) (N_raw : Fin L → Fin N → ℂ) (k : Fin K) (i : Fin L) :
    ‖filteredNoise (channelMat H) (Matrix.of fun n l ↦ N_raw l n) k i‖ ^ 2 ≤
      ∑ n : Fin N, ‖N_raw i n‖ ^ 2 := by
  rw [filteredNoise_def]
  exact norm_dotProduct_zfCombiner_sq_le H k (N_raw i)
private lemma measurable_norm_sq_dotProduct_const {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Measurable (fun z : ι → ℂ ↦ ‖z ⬝ᵥ v‖ ^ 2) :=
  (continuous_norm.measurable.comp (Finset.measurable_sum _ fun p _ ↦
    (measurable_pi_apply p).mul measurable_const)).pow_const 2
private lemma integrable_sum_pi_comp {α ι β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : ι → Measure β} [∀ i, IsProbabilityMeasure (ν i)]
    {proj : α → (ι → β)} (hmp : MeasurePreserving proj μ (Measure.pi ν)) (g : ι → β → ℝ)
    (hg : ∀ i, Measurable (g i)) (hint : ∀ i, Integrable (g i) (ν i)) :
    Integrable (fun a ↦ ∑ i, g i (proj a i)) μ :=
  integrable_comp_mp hmp (Finset.measurable_sum _ fun i _ ↦ (hg i).comp (measurable_pi_apply i))
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_mp (MeasureTheory.measurePreserving_eval ν i) (hg i) (hint i))

/-- Integrability of `‖r_{k,i}‖^2` on `isacMeasure N M L K pc`. -/
theorem integrable_norm_sq_radarInterference {N M L K : ℕ}
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S k i‖ ^ 2)
      (isacMeasure N M L K pc) := by
  let v : Fin M → ℂ := fun m ↦ (CFC.sqrt R_T * S) m i
  let μrow := properComplexGaussianMeasure (0 : Fin M → ℂ) (1 : Matrix (Fin M) (Fin M) ℂ)
  have hmp_Q : MeasurePreserving (fun ω : ISACSampleSpace N M L K ↦ ω.2.1)
      (isacMeasure N M L K pc) (Measure.pi fun _ : Fin N ↦ μrow) := by
    rw [isacMeasure_def]
    exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
  have hmeas : Measurable (fun ω : ISACSampleSpace N M L K ↦
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S k i‖ ^ 2) :=
    (continuous_norm.measurable.comp (by
      simp only [radarInterference_def, targetResponseConjTranspose_def, Matrix.mul_apply,
        Matrix.of_apply, dotProduct]
      exact Finset.measurable_sum _ fun n _ ↦ (continuous_star.measurable.comp
        ((measurable_pi_apply n).comp ((measurable_zfCombiner k).comp measurable_fst))).mul
        (by fun_prop))).pow_const 2
  exact (integrable_sum_pi_comp hmp_Q (fun _ z ↦ ‖z ⬝ᵥ v‖ ^ 2)
      (fun _ ↦ measurable_norm_sq_dotProduct_const v)
      (fun _ ↦ integrable_norm_sq_dotProduct_properComplexGaussian v)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq_radarInterference_le ω.1 R_T ω.2.1 S k i)

/-- Integrability of `‖n_{k,i}‖^2` on `isacMeasure N M L K pc`. -/
theorem integrable_norm_sq_filteredNoise {N M L K : ℕ} (pc : ℝ) (k : Fin K) (i : Fin L) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      ‖filteredNoise (channelMat ω.1) (Matrix.of fun n l ↦ ω.2.2.1 l n) k i‖ ^ 2)
      (isacMeasure N M L K pc) := by
  let μcol := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
  have hmp_N : MeasurePreserving (fun ω : ISACSampleSpace N M L K ↦ ω.2.2.1)
      (isacMeasure N M L K pc) (Measure.pi fun _ : Fin L ↦ μcol) := by
    rw [isacMeasure_def]
    exact MeasureTheory.measurePreserving_fst.comp
      (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd)
  have hint_n : ∀ n : Fin N, Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2) μcol := fun n ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
        (1 : Matrix (Fin N) (Fin N) ℂ) n
  have hmeas : Measurable (fun ω : ISACSampleSpace N M L K ↦
      ‖filteredNoise (channelMat ω.1) (Matrix.of fun n l ↦ ω.2.2.1 l n) k i‖ ^ 2) :=
    (continuous_norm.measurable.comp (by
      simp only [filteredNoise_def, Matrix.of_apply, dotProduct]
      exact Finset.measurable_sum _ fun n _ ↦ (continuous_star.measurable.comp
        ((measurable_pi_apply n).comp ((measurable_zfCombiner k).comp measurable_fst))).mul
        (by fun_prop))).pow_const 2
  exact (integrable_comp_mp hmp_N
    (Finset.measurable_sum _ fun n _ ↦ (continuous_norm.measurable.comp
      ((measurable_pi_apply n).comp (measurable_pi_apply i))).pow_const 2)
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_comp_mp (MeasureTheory.measurePreserving_eval (fun _ : Fin L ↦ μcol) i)
        ((continuous_norm.measurable.comp (measurable_pi_apply n)).pow_const 2) (hint_n n))).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_filteredNoise_le ω.1 ω.2.2.1 k i)

/-- Integrability of `‖r_{k,i}‖^2 + ‖n_{k,i}‖^2` on `isacMeasure N M L K pc`. -/
theorem integrable_norm_sq_radarInterference_add_filteredNoise {N M L K : ℕ}
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S k i‖ ^ 2 +
        ‖filteredNoise (channelMat ω.1) (Matrix.of fun n l ↦ ω.2.2.1 l n) k i‖ ^ 2)
      (isacMeasure N M L K pc) :=
  (integrable_norm_sq_radarInterference R_T S pc k i).add
    (integrable_norm_sq_filteredNoise pc k i)
private lemma sum_norm_sq_sqrt_mul {M L : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosSemidef) (S : Matrix (Fin M) (Fin L) ℂ) (i : Fin L) :
    ∑ m : Fin M, ‖(CFC.sqrt R_T * S) m i‖ ^ 2 =
      ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖ := by
  let v : Fin M → ℂ := fun m ↦ (CFC.sqrt R_T * S) m i
  let si : Fin M → ℂ := fun m ↦ S m i
  have hq : 0 ≤ star si ⬝ᵥ (R_T *ᵥ si) := hRT.dotProduct_mulVec_nonneg si
  rw [← re_star_dotProduct_self v, show star v ⬝ᵥ v = star si ⬝ᵥ (R_T *ᵥ si) from by
      rw [show v = CFC.sqrt R_T *ᵥ si from rfl, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R_T)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self R_T],
    ← show ‖star si ⬝ᵥ (R_T *ᵥ si)‖ = (star si ⬝ᵥ (R_T *ᵥ si)).re from by
      rw [Complex.norm_def, Complex.normSq_apply, (Complex.nonneg_iff.mp hq).2.symm,
        mul_zero, add_zero, Real.sqrt_mul_self (Complex.nonneg_iff.mp hq).1]]

private lemma integral_qNoiseSym_fst {N M L K : ℕ} (pc : ℝ) (f : (Fin N → Fin M → ℂ) → ℝ)
    (hf : Measurable f) : ∫ q, f q.1 ∂qNoiseSymMeasure N M L K pc =
      ∫ Q_raw : Fin N → Fin M → ℂ, f Q_raw
        ∂Measure.pi (fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1) :=
  integral_comp_mp MeasureTheory.measurePreserving_fst hf
private lemma integral_qNoiseSym_snd_fst {N M L K : ℕ} (pc : ℝ) (f : (Fin L → Fin N → ℂ) → ℝ)
    (hf : Measurable f) : ∫ q, f q.2.1 ∂qNoiseSymMeasure N M L K pc =
      ∫ N_raw : Fin L → Fin N → ℂ, f N_raw
        ∂Measure.pi (fun _ : Fin L ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1) :=
  integral_comp_mp (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd) hf

/-- Expected squared radar interference `𝔼[‖r_{k,i}‖^2] = ‖s_iᴴ R_T s_i‖` when `R_T ≥ 0`,
`0 < K`, and `2 * K ≤ N`. -/
theorem integral_norm_sq_radarInterference {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L) :
    ∫ ω : ISACSampleSpace N M L K,
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S k i‖ ^ 2
      ∂isacMeasure N M L K pc = ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖ := by
  let v : Fin M → ℂ := fun m ↦ (CFC.sqrt R_T * S) m i
  have hinner_Q : ∀ w : Fin N → ℂ,
      ∫ Q_raw : Fin N → Fin M → ℂ, ‖∑ n : Fin N, star (w n) * (Q_raw n ⬝ᵥ v)‖ ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1) =
        vecNorm w ^ 2 * ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖ := fun w ↦ by
    let u : Fin N × Fin M → ℂ := fun p ↦ star (w p.1) * v p.2
    rw [show (fun Q_raw : Fin N → Fin M → ℂ ↦ ‖∑ n : Fin N, star (w n) * (Q_raw n ⬝ᵥ v)‖ ^ 2) =
        fun Q_raw ↦ ‖(fun p : Fin N × Fin M ↦ Q_raw p.1 p.2) ⬝ᵥ u‖ ^ 2 from funext fun Q_raw ↦ by
          simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum, u]; congr 2
          exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring,
      integral_comp_mp (μ := Measure.pi (fun _ : Fin N ↦
          properComplexGaussianMeasure (0 : Fin M → ℂ) 1))
        ⟨measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1),
          map_uncurry_pi_properComplex⟩ (measurable_norm_sq_dotProduct_const u),
      integral_norm_sq_dotProduct_properComplexGaussian u, Fintype.sum_prod_type]
    dsimp only [u, v]
    simp only [norm_mul, norm_star, mul_pow, ← Finset.mul_sum, sum_norm_sq_sqrt_mul hRT S i,
      ← Finset.sum_mul, vecNorm_sq]
  rw [isacMeasure_def, MeasureTheory.integral_prod _
      (integrable_norm_sq_radarInterference R_T S pc k i)]
  have hae_H : (fun H : ChannelSpace N K ↦
      ∫ q, ‖radarInterference (channelMat H) R_T (Matrix.of q.1) S k i‖ ^ 2
        ∂qNoiseSymMeasure N M L K pc) =ᵐ[channelMeasure N K]
      fun _ ↦ ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖ := by
    filter_upwards [ae_rank_subChannelMatrix hK hN k] with H hH
    simp_rw [show ∀ Q_raw : Fin N → Fin M → ℂ,
        ‖radarInterference (channelMat H) R_T (Matrix.of Q_raw) S k i‖ ^ 2 =
          ‖∑ n : Fin N, star (zfCombiner (channelMat H) k n) * (Q_raw n ⬝ᵥ v)‖ ^ 2 from
      fun Q_raw ↦ by
        rw [radarInterference_def]; congr 1
        simp only [dotProduct, Pi.star_apply, targetResponseConjTranspose_def, Matrix.mul_assoc]
        rfl]
    rw [integral_qNoiseSym_fst pc
        (fun Q_raw ↦ ‖∑ n : Fin N, star (zfCombiner (channelMat H) k n) * (Q_raw n ⬝ᵥ v)‖ ^ 2)
        ((continuous_norm.measurable.comp (by simp only [dotProduct]; fun_prop)).pow_const 2),
      hinner_Q, vecNorm_zfCombiner_of_rank_eq hH, one_pow, one_mul]
  rw [integral_congr_ae hae_H, integral_const, probReal_univ, one_smul]

/-- Expected squared filtered noise `𝔼[‖n_{k,i}‖^2] = 1` when `0 < K` and `2 * K ≤ N`. -/
theorem integral_norm_sq_filteredNoise {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (pc : ℝ) (k : Fin K) (i : Fin L) :
    ∫ ω : ISACSampleSpace N M L K,
      ‖filteredNoise (channelMat ω.1) (Matrix.of fun n l ↦ ω.2.2.1 l n) k i‖ ^ 2
      ∂isacMeasure N M L K pc = 1 := by
  rw [isacMeasure_def, MeasureTheory.integral_prod _ (integrable_norm_sq_filteredNoise _ _ _)]
  have hae_H : (fun H : ChannelSpace N K ↦
      ∫ q, ‖filteredNoise (channelMat H) (Matrix.of fun n l ↦ q.2.1 l n) k i‖ ^ 2
        ∂qNoiseSymMeasure N M L K pc) =ᵐ[channelMeasure N K] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_rank_subChannelMatrix hK hN k] with H hH
    simp_rw [show ∀ N_raw : Fin L → Fin N → ℂ,
        ‖filteredNoise (channelMat H) (Matrix.of fun n l ↦ N_raw l n) k i‖ ^ 2 =
          ‖N_raw i ⬝ᵥ star (zfCombiner (channelMat H) k)‖ ^ 2 from
      fun N_raw ↦ by simp [filteredNoise_def, dotProduct_comm]]
    rw [integral_qNoiseSym_snd_fst pc
        (fun N_raw ↦ ‖N_raw i ⬝ᵥ star (zfCombiner (channelMat H) k)‖ ^ 2)
        ((measurable_norm_sq_dotProduct_const (star (zfCombiner (channelMat H) k))).comp
          (measurable_pi_apply i)),
      integral_comp_mp (MeasureTheory.measurePreserving_eval
        (fun _ : Fin L ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1) i)
        (measurable_norm_sq_dotProduct_const (star (zfCombiner (channelMat H) k))),
      integral_norm_sq_dotProduct_properComplexGaussian (star (zfCombiner (channelMat H) k)),
      show ∑ n : Fin N, ‖star (zfCombiner (channelMat H) k) n‖ ^ 2 =
        vecNorm (zfCombiner (channelMat H) k) ^ 2 from by
        rw [vecNorm_sq]; exact Finset.sum_congr rfl fun n _ ↦ by rw [Pi.star_apply, norm_star],
      vecNorm_zfCombiner_of_rank_eq hH, one_pow]
  rw [integral_congr_ae hae_H, integral_const, probReal_univ, one_smul]
/-- Total second moment `𝔼[‖r_{k,i}‖^2 + ‖n_{k,i}‖^2] = σ_i^2` when `R_T ≥ 0`, `0 < K`, and
`2 * K ≤ N`. -/
theorem integral_norm_sq_radarInterference_add_filteredNoise {N M L K : ℕ}
    (hK : 0 < K) (hN : 2 * K ≤ N) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L) :
    ∫ ω : ISACSampleSpace N M L K,
      (‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S k i‖ ^ 2 +
        ‖filteredNoise (channelMat ω.1) (Matrix.of fun n l ↦ ω.2.2.1 l n) k i‖ ^ 2)
      ∂isacMeasure N M L K pc = sigmaSq R_T S i := by
  rw [integral_add (integrable_norm_sq_radarInterference R_T S pc k i)
    (integrable_norm_sq_filteredNoise pc k i),
    integral_norm_sq_radarInterference hK hN hRT S pc k i,
    integral_norm_sq_filteredNoise hK hN pc k i, sigmaSq_def, add_comm]
end ProbabilitySpace
end Papers.arxiv_2201_01422
