module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ConstrainedCov
public import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Noise Correlation and Effective-Dimension Concentration for Constrained ERM

This module formalizes the two noise-correlation concentration lemmas used in Section 3.3 and
Appendix B of Ma, Pathak, and Wainwright under standard Lean axioms, building on the finite-rank
model and covariance concentration in `ConstrainedCov`:

1. **First-coordinate noise correlation bound**:
   `constrainedNoiseVec` and `constrained_second_moment`.
2. **Effective-dimension sub-gamma concentration**:
   `constrainedEffWeightedSum` and `constrained_effective_dimension`, proved by conditioning on
   noise vectors in the $\chi^2$ energy band `‖w‖₂² ∈ [3n/4, 5n/4]` and using column independence
   of the design matrix `x` via `Measure.infinitePi`.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Noise Correlation Vector & Second-Moment Lemma -/

/-- Sample noise-eigenfunction correlation coordinate
`v_j(x, w) = n⁻¹ ∑ i, w_i φ_j(x_i)`. -/
def constrainedNoiseVec (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (j : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, w i * lowerBoundEigenfun j (x i)

/-- Definitional formula for `constrainedNoiseVec`. -/
theorem constrainedNoiseVec_def (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (j : ℕ) :
    constrainedNoiseVec n x w j = (n : ℝ)⁻¹ * ∑ i : Fin n, w i * lowerBoundEigenfun j (x i) := by
  rfl

/-- Pointwise evaluation formula for `constrainedNoiseVec`. -/
@[simp]
theorem constrainedNoiseVec_apply (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (j : ℕ) :
    constrainedNoiseVec n x w j = (n : ℝ)⁻¹ * ∑ i : Fin n, w i * lowerBoundEigenfun j (x i) := by
  rfl

private lemma measurable_constrainedNoiseVec (n j : ℕ) :
    Measurable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
      constrainedNoiseVec n xw.1 xw.2 j) := by
  simp_rw [constrainedNoiseVec_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_lowerBoundEigenfun j).comp ((measurable_pi_apply i).comp measurable_fst)))

private lemma sampleMeasure_const_eq_prod {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    sampleMeasure P (Kernel.const X ν) n =
      (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ ν) := by
  ext s hs
  rw [sampleMeasure_def, Measure.compProd_apply hs, Measure.prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  rw [noiseSampleKernel_apply]; simp only [Kernel.const_apply]

/-- Second-moment tail bound: under `constrainedSource B` and
standard Gaussian noise, `|v_0| ≤ 10 / √(n B)` holds with probability at least `99 / 100`. -/
theorem constrained_second_moment {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    MeasurableSet {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
        |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)} ∧
      (99 / 100 : ℝ) ≤ μ_sample.real {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
        |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)} := by
  intro μ_sample
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  let Pn_x := Measure.pi fun _ : Fin n ↦ constrainedSource B
  let Pn_w := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  have hμ_eq : μ_sample = Pn_x.prod Pn_w :=
    sampleMeasure_const_eq_prod (constrainedSource B) (gaussianReal 0 1) n
  have hmeas_set : MeasurableSet {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
      |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_constrainedNoiseVec n 0))
      measurable_const
  refine ⟨hmeas_set, ?_⟩
  have hw_law (i : Fin n) :
      HasLaw (fun w : Fin n → ℝ ↦ w i) (gaussianReal (0 : ℝ) 1) Pn_w :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i).map_eq⟩
  have hw_int (i : Fin n) : Integrable (fun w : Fin n → ℝ ↦ w i) Pn_w :=
    (hasSubgaussianMGF_of_hasLaw_gaussianReal (hw_law i)).integrable
  have hw_sq_int (i : Fin n) : Integrable (fun w : Fin n → ℝ ↦ w i ^ 2) Pn_w := by
    have hsg := (hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hw_law i)).integrable
    exact (hsg.add (integrable_const (1 : ℝ))).congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp; ring)
  have hw_mean (i : Fin n) : ∫ w : Fin n → ℝ, w i ∂Pn_w = 0 := by
    rw [(hw_law i).integral_eq, integral_id_gaussianReal]
  have hw_sq_mean (i : Fin n) : ∫ w : Fin n → ℝ, w i ^ 2 ∂Pn_w = 1 := by
    have h0 := (hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hw_law i)).integral_eq_zero
    rw [integral_sub (hw_sq_int i) (integrable_const (1 : ℝ)), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h0
    linarith
  have hterm_int (i j : Fin n) :
      Integrable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
        (xw.2 i * xw.2 j) * (lowerBoundEigenfun 0 (xw.1 i) * lowerBoundEigenfun 0 (xw.1 j)))
        (Pn_x.prod Pn_w) := by
    have hdom : Integrable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
        ((xw.2 i) ^ 2 + (xw.2 j) ^ 2) / 2) (Pn_x.prod Pn_w) :=
      (((hw_sq_int i).add (hw_sq_int j)).div_const 2).comp_snd (μ := Pn_x)
    have hmeas_ij : Measurable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
        (xw.2 i * xw.2 j) * (lowerBoundEigenfun 0 (xw.1 i) * lowerBoundEigenfun 0 (xw.1 j))) :=
      (((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_pi_apply j).comp measurable_snd)).mul
        (((measurable_lowerBoundEigenfun 0).comp ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_lowerBoundEigenfun 0).comp ((measurable_pi_apply j).comp measurable_fst)))
    refine hdom.mono' hmeas_ij.aestronglyMeasurable (Filter.Eventually.of_forall fun xw ↦ ?_)
    have hbd (k : Fin n) : |lowerBoundEigenfun 0 (xw.1 k)| ≤ 1 :=
      (isEigenfunBounded_iff lowerBoundEigenfun).mp isEigenfunBounded_lowerBoundEigenfun 0 _
    have hφ : |lowerBoundEigenfun 0 (xw.1 i) * lowerBoundEigenfun 0 (xw.1 j)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hbd i) (hbd j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |xw.2 i * xw.2 j| * |lowerBoundEigenfun 0 (xw.1 i) * lowerBoundEigenfun 0 (xw.1 j)| ≤
        |xw.2 i * xw.2 j| :=
      (mul_le_mul_of_nonneg_left hφ (abs_nonneg _)).trans_eq (mul_one _)
    have h2 : |xw.2 i * xw.2 j| ≤ ((xw.2 i) ^ 2 + (xw.2 j) ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|xw.2 i| - |xw.2 j|), sq_abs (xw.2 i), sq_abs (xw.2 j)]
    exact h1.trans h2
  have hexpand (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) :
      (constrainedNoiseVec n x w 0) ^ 2 = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (w i * w j) * (lowerBoundEigenfun 0 (x i) * lowerBoundEigenfun 0 (x j)) := by
    rw [constrainedNoiseVec_apply, mul_pow, sq (∑ i : Fin n, w i * lowerBoundEigenfun 0 (x i)),
      Finset.sum_mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_sq : Integrable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
      (constrainedNoiseVec n xw.1 xw.2 0) ^ 2) (Pn_x.prod Pn_w) := by
    simp_rw [hexpand]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j).const_mul _
  have hw_pair_int (i j : Fin n) : Integrable (fun w : Fin n → ℝ ↦ w i * w j) Pn_w := by
    refine (((hw_sq_int i).add (hw_sq_int j)).div_const 2).mono'
      ((hw_int i).aestronglyMeasurable.mul (hw_int j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
  have hw_cov (i j : Fin n) : ∫ w : Fin n → ℝ, w i * w j ∂Pn_w = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq, hw_sq_mean]
    · simp only [hij, ↓reduceIte]
      have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1)
        (X := fun _ (t : ℝ) ↦ t) (fun _ ↦ aemeasurable_id)).indepFun hij
      rw [hind.integral_fun_mul_eq_mul_integral (hw_int i).aestronglyMeasurable
        (hw_int j).aestronglyMeasurable, hw_mean i, zero_mul]
  have hinner (x : Fin n → ℕ → ℝ) :
      (∫ w : Fin n → ℝ, (constrainedNoiseVec n x w 0) ^ 2 ∂Pn_w) =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (lowerBoundEigenfun 0 (x i)) ^ 2 := by
    simp_rw [hexpand, integral_const_mul]; congr 1
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hw_pair_int i j).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hw_pair_int i j).mul_const _]
    simp_rw [integral_mul_const, hw_cov]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [sq]
  have hx_int (i : Fin n) : Integrable (fun x : Fin n → ℕ → ℝ ↦
      (lowerBoundEigenfun 0 (x i)) ^ 2) Pn_x := by
    refine Integrable.of_bound
      (((measurable_lowerBoundEigenfun 0).comp (measurable_pi_apply i)).pow_const
        2 |>.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _)
      ((isEigenfunBounded_iff lowerBoundEigenfun).mp isEigenfunBounded_lowerBoundEigenfun 0 _)
  have hx_mean (i : Fin n) :
      ∫ x : Fin n → ℕ → ℝ, (lowerBoundEigenfun 0 (x i)) ^ 2 ∂Pn_x = 1 / B := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ constrainedSource B) i
    have hmap := integral_map (μ := Pn_x) (measurable_pi_apply i).aemeasurable
      (f := fun z ↦ lowerBoundEigenfun 0 z * lowerBoundEigenfun 0 z)
      (by rw [hmp.map_eq]; exact ((measurable_lowerBoundEigenfun 0).mul
        (measurable_lowerBoundEigenfun 0)).aestronglyMeasurable)
    rw [hmp.map_eq, integral_lowerBoundEigenfun_mul_constrainedSource hB 0 0] at hmap
    simpa [sq] using hmap.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB_pos : 0 < B := by linarith
  have hmoment : ∫ xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ),
      (constrainedNoiseVec n xw.1 xw.2 0) ^ 2 ∂μ_sample = 1 / ((n : ℝ) * B) := by
    rw [hμ_eq, integral_prod _ (by simpa only [← hμ_eq] using hint_sq)]
    simp_rw [hinner, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hx_int i, hx_mean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hB_pos.ne']
  let ε : ℝ := (10 / Real.sqrt ((n : ℝ) * B)) ^ 2
  have hε_eq : ε = 100 / ((n : ℝ) * B) := by
    dsimp [ε]; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ_sample)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (by simpa only [← hμ_eq] using hint_sq) ε
  have hsub : {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
      |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)}ᶜ ⊆
      {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) | ε ≤ (constrainedNoiseVec n xw.1 xw.2 0) ^ 2} := by
    intro xw hxw; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hxw ⊢
    rw [← sq_abs (constrainedNoiseVec n xw.1 xw.2 0)]
    exact pow_le_pow_left₀ (by positivity) hxw.le 2
  have hcompl_le : μ_sample.real {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
      |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)}ᶜ ≤ 1 / 100 := by
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε_pos.le).trans hmarkov
    rw [hmoment] at h1
    calc μ_sample.real {xw | |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)}ᶜ
        ≤ (1 / ((n : ℝ) * B)) / ε := (le_div_iff₀' hε_pos).mpr h1
      _ = 1 / 100 := by rw [hε_eq]; field_simp [hn_pos.ne', hB_pos.ne']
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  linarith [probReal_compl_eq_one_sub (μ := μ_sample) hmeas_set]

/-! ### 2. Effective-Dimension Sub-Gamma Concentration -/

/-- Effective-dimension weighted squared noise correlation sum
$\sum_{j=1}^{n-1} v_j(x, w)^2 / (1 + \alpha / (B \mu_j))$. -/
def constrainedEffWeightedSum (B α : ℝ) (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 n,
    (constrainedNoiseVec n x w j) ^ 2 / (1 + α / (B * constrainedEigenval n j))

/-- Definitional formula for `constrainedEffWeightedSum`. -/
theorem constrainedEffWeightedSum_def (B α : ℝ) (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) :
    constrainedEffWeightedSum B α n x w =
      ∑ j ∈ Finset.Ico 1 n,
        (constrainedNoiseVec n x w j) ^ 2 / (1 + α / (B * constrainedEigenval n j)) := by rfl

private def flipPiEquiv (n : ℕ) : (Fin n → ℕ → ℝ) ≃ᵐ (ℕ → Fin n → ℝ) where
  toFun x k i := x i k
  invFun y i k := y k i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply k).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply i).comp (measurable_pi_apply k)

private lemma map_flipPiEquiv_constrainedSource {B : ℝ} (hB : 1 ≤ B) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ constrainedSource B).map (flipPiEquiv n) =
      Measure.infinitePi fun k : ℕ ↦ Measure.pi fun _ : Fin n ↦ constrainedCoordLaw B k := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : ∀ k : ℕ, IsProbabilityMeasure (constrainedCoordLaw B k) :=
    isProbabilityMeasure_constrainedCoordLaw hB
  let P1 : Measure (Fin n × ℕ → ℝ) :=
    Measure.infinitePi fun p : Fin n × ℕ ↦ constrainedCoordLaw B p.2
  let P2 : Measure (ℕ × Fin n → ℝ) :=
    Measure.infinitePi fun q : ℕ × Fin n ↦ constrainedCoordLaw B q.1
  have h1 : (Measure.pi fun _ : Fin n ↦ constrainedSource B) =
      P1.map (MeasurableEquiv.curry (Fin n) ℕ ℝ) := by
    rw [← Measure.infinitePi_eq_pi, constrainedSource_def]
    exact (Measure.infinitePi_map_curry (fun (_ : Fin n) k ↦ constrainedCoordLaw B k)).symm
  have h2 : P1.map (MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin n ↦ ℝ)
      (Equiv.prodComm (Fin n) ℕ)) = P2 :=
    Measure.infinitePi_map_piCongrLeft (fun q : ℕ × Fin n ↦ constrainedCoordLaw B q.1)
      (Equiv.prodComm (Fin n) ℕ)
  have h3 : P2.map (MeasurableEquiv.curry ℕ (Fin n) ℝ) =
      Measure.infinitePi fun k : ℕ ↦ Measure.pi fun _ : Fin n ↦ constrainedCoordLaw B k := by
    rw [Measure.infinitePi_map_curry (fun k (_ : Fin n) ↦ constrainedCoordLaw B k)]
    simp_rw [Measure.infinitePi_eq_pi]
  have hcomp : ⇑(flipPiEquiv n) ∘ ⇑(MeasurableEquiv.curry (Fin n) ℕ ℝ) =
      ⇑(MeasurableEquiv.curry ℕ (Fin n) ℝ) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin n ↦ ℝ) (Equiv.prodComm (Fin n) ℕ)) := by
    ext f k i; rfl
  rw [h1, Measure.map_map (flipPiEquiv n).measurable (MeasurableEquiv.curry (Fin n) ℕ ℝ).measurable,
    hcomp, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin n) ℝ).measurable
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin n ↦ ℝ) (Equiv.prodComm (Fin n) ℕ)).measurable,
    h2, h3]

private lemma effWeights_bounds {n : ℕ} (hn : 2 ≤ n) {B α : ℝ} (hB : 1 ≤ B)
    (hα : B / (4 * (n : ℝ) ^ 2) < α ∧ α < B / 4) :
    let η : ℕ → ℝ := fun k ↦ (1 + α / (B * constrainedEigenval n k))⁻¹
    0 < α ∧ 2 < Real.sqrt (B / α) ∧ Real.sqrt (B / α) < 2 * (n : ℝ) ∧
      (∀ k, 0 ≤ η k ∧ η k ≤ 1) ∧
      (1 / 8 : ℝ) * Real.sqrt (B / α) ≤ ∑ k ∈ Finset.Ico 1 n, η k ∧
      ∑ k ∈ Finset.Ico 1 n, η k ≤ 3 * Real.sqrt (B / α) := by
  intro η
  have hB_pos : 0 < B := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα.1
  let R : ℝ := Real.sqrt (B / α)
  have h4_lt : 4 < B / α := (lt_div_iff₀ hα_pos).mpr (by linarith [hα.2])
  have hlt_4n2 : B / α < 4 * (n : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hα_pos]; linarith [(div_lt_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)).mp hα.1]
  have hR_gt2 : 2 < R := (Real.lt_sqrt zero_le_two).mpr (by linarith)
  have hR_lt_2n : R < 2 * (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (n : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hη_bd (k : ℕ) : 0 ≤ η k ∧ η k ≤ 1 := by
    have hμ_nn : 0 ≤ constrainedEigenval n k := by
      rw [constrainedEigenval_apply]; split_ifs <;> positivity
    have : 0 ≤ α / (B * constrainedEigenval n k) := by positivity
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  let K : ℕ := Nat.floor R
  have h2_le_K : 2 ≤ K := Nat.le_floor (by exact_mod_cast hR_gt2.le)
  have hK_le_R : (K : ℝ) ≤ R := Nat.floor_le (Real.sqrt_nonneg _)
  have hR_lt_K1 : R < (K : ℝ) + 1 := Nat.lt_floor_add_one R
  let M : ℕ := min n K
  have h2_le_M : 2 ≤ M := le_min hn h2_le_K
  have hM_le_n : M ≤ n := min_le_left _ _
  have hM_le_R : (M : ℝ) ≤ R := (Nat.cast_le.mpr (min_le_right _ _)).trans hK_le_R
  have hR_div2_le_M : R / 2 ≤ (M : ℝ) := by
    dsimp [M]; rw [Nat.cast_min]; exact le_min (by linarith) (by linarith)
  have hlow : (1 / 8 : ℝ) * R ≤ ∑ k ∈ Finset.Ico 1 n, η k := by
    have hsub_sum : ∑ k ∈ Finset.Ico 1 M, η k ≤ ∑ k ∈ Finset.Ico 1 n, η k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hM_le_n)
        fun k _ _ ↦ (hη_bd k).1
    have hterm_ge : ∑ k ∈ Finset.Ico 1 M, (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico 1 M, η k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk; have hkn : k < n := lt_of_lt_of_le hk.2 hM_le_n
      have hk_sq : (k + 1 : ℝ) ^ 2 ≤ B / α := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ B / α)]
        exact pow_le_pow_left₀ (by positivity)
          ((by exact_mod_cast (by omega : k + 1 ≤ M) : (k + 1 : ℝ) ≤ (M : ℝ)).trans hM_le_R) 2
      have hden_le : 1 + α / (B * constrainedEigenval n k) ≤ 2 := by
        rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hkn h,
          show α / (B * (1 / ((k + 1 : ℝ) ^ 2))) = (α / B) * (k + 1 : ℝ) ^ 2 by
            field_simp [hB_pos.ne']]
        have h1 : (α / B) * (k + 1 : ℝ) ^ 2 ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one hB_pos]; nlinarith [(le_div_iff₀ hα_pos).mp hk_sq]
        linarith
      have hden_pos : 0 < 1 + α / (B * constrainedEigenval n k) := by
        have : 0 ≤ α / (B * constrainedEigenval n k) := by
          rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hkn h]; positivity
        linarith
      dsimp [η]; rw [← one_div]; exact one_div_le_one_div_of_le hden_pos hden_le
    have hcard : ∑ _k ∈ Finset.Ico 1 M, (1 / 2 : ℝ) = ((M - 1 : ℕ) : ℝ) * (1 / 2) := by
      simp [Nat.card_Ico]
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ M)
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2_le_M
    linarith [hsub_sum, hterm_ge, hcard, hcast, hM2, hR_div2_le_M]
  have hhi : ∑ k ∈ Finset.Ico 1 n, η k ≤ 3 * R := by
    rcases le_or_gt n K with hnK | hKn
    · have h1 : ∑ k ∈ Finset.Ico 1 n, η k ≤ ∑ _k ∈ Finset.Ico 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (hη_bd k).2
      have h2 : ∑ _k ∈ Finset.Ico 1 n, (1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by simp [Nat.card_Ico]
      have hn_le_K : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
      have hsub1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    · have h1K : 1 ≤ K := by omega
      rw [← Finset.sum_Ico_consecutive η h1K hKn.le]
      have hpart1 : ∑ k ∈ Finset.Ico 1 K, η k ≤ R := by
        have h1 : ∑ k ∈ Finset.Ico 1 K, η k ≤ ∑ _k ∈ Finset.Ico 1 K, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (hη_bd k).2
        have h2 : ∑ _k ∈ Finset.Ico 1 K, (1 : ℝ) = ((K - 1 : ℕ) : ℝ) := by simp [Nat.card_Ico]
        have hsub1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
        linarith
      have hpart2 : ∑ k ∈ Finset.Ico K n, η k ≤ 2 * R := by
        have hterm (k : ℕ) (hk : k ∈ Finset.Ico K n) :
            η k ≤ R ^ 2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mem_Ico] at hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have h1 : η k ≤ B / (α * (k + 1 : ℝ) ^ 2) := by
            dsimp [η]; rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk.2 h]
            have hden_ge : α * (k + 1 : ℝ) ^ 2 / B ≤ 1 + α / (B * (1 / ((k + 1 : ℝ) ^ 2))) := by
              rw [show α / (B * (1 / ((k + 1 : ℝ) ^ 2))) = α * (k + 1 : ℝ) ^ 2 / B by
                field_simp [hB_pos.ne']]; linarith
            calc (1 + α / (B * (1 / ((k + 1 : ℝ) ^ 2))))⁻¹
                ≤ (α * (k + 1 : ℝ) ^ 2 / B)⁻¹ := inv_anti₀ (by positivity) hden_ge
              _ = B / (α * (k + 1 : ℝ) ^ 2) := inv_div _ _
          have h12 : η k ≤ R ^ 2 * (1 / ((k + 1 : ℝ) ^ 2)) := h1.trans_eq (by
            dsimp [R]; rw [Real.sq_sqrt (by positivity : 0 ≤ B / α)]
            field_simp [hB_pos.ne', hα_pos.ne'])
          have h3 : 1 / ((k + 1 : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by
              push_cast; field_simp; ring]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
          exact h12.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg R))
        have hsum_le : ∑ k ∈ Finset.Ico K n, η k ≤
            R ^ 2 * ∑ k ∈ Finset.Ico K n, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        have htele : (∑ k ∈ Finset.Ico K n, 1 / ((k + 1 : ℕ) : ℝ)) -
            (∑ k ∈ Finset.Ico K n, 1 / (k : ℝ)) = 1 / (n : ℝ) - 1 / (K : ℝ) := by
          simpa using Finset.sum_Ico_sub (fun j : ℕ ↦ (1 / (j : ℝ))) hKn.le
        rw [Finset.sum_sub_distrib] at hsum_le
        have hsum_inv : (∑ k ∈ Finset.Ico K n, 1 / (k : ℝ)) -
            (∑ k ∈ Finset.Ico K n, 1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 / (K : ℝ) := by
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith
        have hR_div_K : R / (K : ℝ) ≤ 2 := by
          have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1K
          rw [div_le_iff₀ hK_pos]; linarith
        calc ∑ k ∈ Finset.Ico K n, η k
            ≤ R ^ 2 * (1 / (K : ℝ)) :=
              hsum_le.trans (mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg R))
          _ = R * (R / (K : ℝ)) := by ring
          _ ≤ R * 2 := mul_le_mul_of_nonneg_left hR_div_K (Real.sqrt_nonneg _)
          _ = 2 * R := by ring
      linarith
  exact ⟨hα_pos, hR_gt2, hR_lt_2n, hη_bd, hlow, hhi⟩

private lemma cond_effective_dimension_of_mem_Ew {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    {α : ℝ} (hα : B / (4 * (n : ℝ) ^ 2) < α ∧ α < B / 4)
    {w : Fin n → ℝ} (hw_lo : (3 / 4 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n, w i ^ 2)
    (hw_hi : ∑ i : Fin n, w i ^ 2 ≤ (5 / 4 : ℝ) * (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ constrainedSource B).real {x : Fin n → ℕ → ℝ |
      ¬ ((3 / 64 : ℝ) * (Real.sqrt (B / α) / (n : ℝ)) ≤
            constrainedEffWeightedSum B α n x w ∧
          constrainedEffWeightedSum B α n x w ≤
            (45 / 8 : ℝ) * (Real.sqrt (B / α) / (n : ℝ)))} ≤
      2 * Real.exp (-(1 / 16512 : ℝ) * Real.sqrt (B / α)) := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : ∀ k : ℕ, IsProbabilityMeasure (constrainedCoordLaw B k) :=
    isProbabilityMeasure_constrainedCoordLaw hB
  let Pn_x := Measure.pi fun _ : Fin n ↦ constrainedSource B
  let μ_col : ℕ → Measure (Fin n → ℝ) := fun k ↦ Measure.pi fun _ : Fin n ↦ constrainedCoordLaw B k
  let W2 : ℝ := ∑ i : Fin n, w i ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hW2_pos : 0 < W2 := by dsimp [W2]; linarith
  let η : ℕ → ℝ := fun k ↦ (1 + α / (B * constrainedEigenval n k))⁻¹
  obtain ⟨_, _, _, hη_bd, hS_lo, hS_hi⟩ := effWeights_bounds hn hB hα
  have hη_nn (k : ℕ) : 0 ≤ η k := (hη_bd k).1
  have hη_le1 (k : ℕ) : η k ≤ 1 := (hη_bd k).2
  let R : ℝ := Real.sqrt (B / α)
  let S : ℝ := ∑ k ∈ Finset.Ico 1 n, η k
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_lo
  let u : ℕ → (Fin n → ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt W2)⁻¹ * ∑ i : Fin n, w i * lowerBoundEigenfun k (x i)
  let g : ℕ → (Fin n → ℝ) → ℝ := fun k y ↦
    (Real.sqrt W2)⁻¹ * ∑ i : Fin n, w i * max (-1) (min 1 (y i))
  have hg_meas (k : ℕ) : Measurable (g k) := measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      (measurable_const.max (measurable_const.min (measurable_pi_apply i))))
  have hu_eq (k : ℕ) (x : Fin n → ℕ → ℝ) : u k x = g k ((flipPiEquiv n x) k) := by
    simp [u, g, flipPiEquiv, lowerBoundEigenfun_apply]
  have hu_meas (k : ℕ) : Measurable (u k) := by
    rw [show u k = fun x ↦ g k ((flipPiEquiv n x) k) from funext (hu_eq k)]
    exact (hg_meas k).comp ((measurable_pi_apply k).comp (flipPiEquiv n).measurable)
  have hu_indep : iIndepFun u Pn_x := by
    have hflip := map_flipPiEquiv_constrainedSource hB n
    have hcol := iIndepFun_infinitePi (P := μ_col) (X := g) hg_meas
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hu_meas]
    have h1 : (fun x k ↦ u k x) = (fun z k ↦ g k (z k)) ∘ flipPiEquiv n := funext fun x ↦
      funext fun k ↦ hu_eq k x
    have hm1 : Measurable (fun (z : ℕ → Fin n → ℝ) k ↦ g k (z k)) :=
      measurable_pi_iff.mpr fun k ↦ (hg_meas k).comp (measurable_pi_apply k)
    have hcol_map : (Measure.infinitePi μ_col).map (fun z k ↦ g k (z k)) =
        Measure.infinitePi fun k ↦ (Measure.infinitePi μ_col).map (fun z ↦ g k (z k)) :=
      hcol.map_fun_eq_infinitePi_map (fun k ↦ (hg_meas k).comp (measurable_pi_apply k))
    have hmap_all : Pn_x.map (fun x k ↦ u k x) =
        Measure.infinitePi fun k ↦ (μ_col k).map (g k) := by
      rw [h1, ← Measure.map_map hm1 (flipPiEquiv n).measurable, hflip, hcol_map]
      exact congrArg Measure.infinitePi (funext fun k ↦ by
        rw [show (fun z : ℕ → Fin n → ℝ ↦ g k (z k)) = g k ∘ Function.eval k from rfl,
          ← Measure.map_map (hg_meas k) (measurable_pi_apply k), Measure.infinitePi_map_eval])
    rw [hmap_all]
    refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
    have h2 : u k = g k ∘ (fun z : ℕ → Fin n → ℝ ↦ z k) ∘ flipPiEquiv n := funext (hu_eq k)
    rw [h2, ← Measure.map_map (hg_meas k) ((measurable_pi_apply k).comp (flipPiEquiv n).measurable),
      ← Measure.map_map (measurable_pi_apply k) (flipPiEquiv n).measurable, hflip,
      Measure.infinitePi_map_eval]
  have hsub_u (k : ℕ) (hk : 1 ≤ k) :
      HasTwoSidedSubGammaMGF (fun x ↦ u k x ^ 2 - 1) 256 4 Pn_x := by
    have hcol_eq : μ_col k = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure := by
      dsimp [μ_col]; rw [constrainedCoordLaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hmap_k : Pn_x.map (fun x i ↦ x i k) = μ_col k := by
      have hev : (fun (x : Fin n → ℕ → ℝ) (i : Fin n) ↦ x i k) = Function.eval k ∘ flipPiEquiv n :=
        rfl
      rw [hev, ← Measure.map_map (measurable_pi_apply k) (flipPiEquiv n).measurable,
        map_flipPiEquiv_constrainedSource hB n, Measure.infinitePi_map_eval]
    let ε : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ max (-1) (min 1 (y i))
    have hε_meas (i : Fin n) : Measurable (ε i) :=
      measurable_const.max (measurable_const.min (measurable_pi_apply i))
    have hε_ae : (fun t : ℝ ↦ max (-1) (min 1 t)) =ᵐ[TauCeti.Probability.rademacherMeasure] id :=
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono
        fun t ht ↦ by rcases ht with rfl | rfl <;> norm_num
    have hε_law (i : Fin n) : HasLaw (ε i) TauCeti.Probability.rademacherMeasure (μ_col k) := by
      refine ⟨(hε_meas i).aemeasurable, ?_⟩
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
      have hcomp : ε i = (fun t : ℝ ↦ max (-1) (min 1 t)) ∘ Function.eval i := rfl
      have hmc : Measurable (fun t : ℝ ↦ max (-1) (min 1 t)) :=
        measurable_const.max (measurable_const.min measurable_id')
      rw [hcomp, ← Measure.map_map hmc (measurable_pi_apply i), hcol_eq, hmp.map_eq,
        Measure.map_congr hε_ae, Measure.map_id]
    let c : Fin n → ℝ := fun i ↦ (Real.sqrt W2)⁻¹ * w i
    let c_nn : Fin n → ℝ≥0 := fun i ↦ ⟨c i ^ 2, sq_nonneg _⟩
    have hc_sum_sq : ∑ i : Fin n, c i ^ 2 = 1 := by
      simp_rw [c, mul_pow, inv_pow, Real.sq_sqrt hW2_pos.le, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hW2_pos.ne'
    have hsg_y : HasSubgaussianMGF (g k) 1 (μ_col k) := by
      have hind_y : iIndepFun (fun i y ↦ c i * ε i y) (μ_col k) := by
        rw [hcol_eq]
        exact iIndepFun_pi (X := fun i (t : ℝ) ↦ c i * max (-1) (min 1 t)) fun _ ↦
          (measurable_const.mul (measurable_const.max (measurable_const.min
            measurable_id'))).aemeasurable
      have hsum_y := HasSubgaussianMGF.sum_of_iIndepFun hind_y (s := Finset.univ)
        (c := c_nn) fun i _ ↦ by
          have hi := (hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hε_law i)).const_mul (c i)
          exact (mul_one (c_nn i)).symm ▸ hi
      have hsum_c : (∑ i : Fin n, c_nn i) = 1 :=
        NNReal.coe_injective (by
          rw [NNReal.coe_sum, NNReal.coe_one]; simp only [c_nn]; exact hc_sum_sq)
      have hg_eq : g k = fun y ↦ ∑ i : Fin n, c i * ε i y := by
        ext y; dsimp [g, c, ε]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rwa [← hg_eq, hsum_c] at hsum_y
    have hu_comp : u k = g k ∘ fun x i ↦ x i k := by ext x; simp [u, g, lowerBoundEigenfun_apply]
    have hcol_meas : Measurable (fun (x : Fin n → ℕ → ℝ) (i : Fin n) ↦ x i k) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply k).comp (measurable_pi_apply i)
    have hsg_u : HasSubgaussianMGF (u k) 1 Pn_x := by
      rw [hu_comp]
      exact HasSubgaussianMGF.of_map hcol_meas.aemeasurable (by rw [hmap_k]; exact hsg_y)
    have hint_u_sq : ∫ x, u k x ^ 2 ∂Pn_x = 1 := by
      have hint_col : AEStronglyMeasurable (fun y : Fin n → ℝ ↦ g k y ^ 2)
          (Pn_x.map (fun x i ↦ x i k)) := by
        rw [hmap_k]; exact ((hg_meas k).pow_const 2).aestronglyMeasurable
      have hmap := integral_map hcol_meas.aemeasurable hint_col
      rw [hmap_k] at hmap
      rw [hu_comp]; change ∫ x, g k (fun i ↦ x i k) ^ 2 ∂Pn_x = 1; rw [← hmap]
      have hexp (y : Fin n → ℝ) : g k y ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (ε i y * ε j y) := by
        have hg_eq : g k y = ∑ i : Fin n, c i * ε i y := by
          dsimp [g, c, ε]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hg_eq, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hε_bd (i : Fin n) (y : Fin n → ℝ) : |ε i y| ≤ 1 :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hε_pair (i j : Fin n) : Integrable (fun y ↦ (c i * c j) * (ε i y * ε j y)) (μ_col k) :=
        Integrable.of_bound
          ((measurable_const.mul ((hε_meas i).mul (hε_meas j))).aestronglyMeasurable)
          |c i * c j| (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul (ε i y)]
            have h1 : |ε i y| * |ε j y| ≤ 1 :=
              (mul_le_mul (hε_bd i y) (hε_bd j y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _))
      have hε_ind : iIndepFun ε (μ_col k) := by
        rw [hcol_eq]
        exact iIndepFun_pi (X := fun _ (t : ℝ) ↦ max (-1) (min 1 t))
          fun _ ↦ (measurable_const.max (measurable_const.min measurable_id')).aemeasurable
      have hε_cov (i j : Fin n) : ∫ y, ε i y * ε j y ∂(μ_col k) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          have hmap_i := integral_map (μ := μ_col k) (hε_meas i).aemeasurable
            (f := fun t : ℝ ↦ t * t) (by rw [(hε_law i).map_eq]; exact (measurable_id.mul
              measurable_id).aestronglyMeasurable)
          rw [(hε_law i).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hmap_i
          norm_num at hmap_i; exact hmap_i.symm
        · simp only [hij, ↓reduceIte]
          have hmean_i : ∫ y, ε i y ∂(μ_col k) = 0 := by
            rw [(hε_law i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
          rw [(hε_ind.indepFun hij).integral_fun_mul_eq_mul_integral
            (hε_meas i).aestronglyMeasurable (hε_meas j).aestronglyMeasurable,
            hmean_i, zero_mul]
      simp_rw [hexp]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hε_pair i j]
      have hrow (i : Fin n) : (∫ y, ∑ j : Fin n, (c i * c j) * (ε i y * ε j y) ∂(μ_col k)) =
          c i ^ 2 := by
        rw [integral_finsetSum _ fun j _ ↦ hε_pair i j]
        simp_rw [integral_const_mul, hε_cov]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [sq]
      simp_rw [hrow]; exact hc_sum_sq
    simpa [hint_u_sq] using hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF hsg_u
  have hY_indep : iIndepFun (fun k x ↦ η k * (u k x ^ 2 - 1)) Pn_x :=
    hu_indep.comp (fun k t ↦ η k * (t ^ 2 - 1))
      fun _ ↦ measurable_const.mul ((measurable_id.pow_const 2).sub_const 1)
  let vη : ℕ → ℝ≥0 := fun k ↦ ⟨256 * η k, mul_nonneg (by norm_num) (hη_nn k)⟩
  have hvη_coe (k : ℕ) : (vη k : ℝ) = 256 * η k := rfl
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hY_indep (s := Finset.Ico 1 n)
    (v := vη) (c := fun _ ↦ (4 : ℝ≥0)) fun k hk ↦ by
      have hcm := (hsub_u k (Finset.mem_Ico.mp hk).1).const_mul (η k)
      have hnorm_eq : (‖η k‖₊ : ℝ) = η k := by
        rw [coe_nnNorm, Real.norm_eq_abs]; exact abs_of_nonneg (hη_nn k)
      refine hcm.mono ?_ ?_
      · change ((‖η k‖₊ ^ 2 * 256 : ℝ≥0) : ℝ) ≤ (vη k : ℝ)
        push_cast [hnorm_eq]; rw [hvη_coe]; nlinarith [hη_nn k, hη_le1 k]
      · change ((‖η k‖₊ * 4 : ℝ≥0) : ℝ) ≤ (4 : ℝ)
        push_cast [hnorm_eq]; nlinarith [hη_le1 k]
  let V : ℝ≥0 := ∑ k ∈ Finset.Ico 1 n, vη k
  let C : ℝ≥0 := (Finset.Ico 1 n).sup (fun _ ↦ (4 : ℝ≥0))
  have hV_val : (V : ℝ) = 256 * S := by
    dsimp [V, S]; rw [NNReal.coe_sum]; simp_rw [hvη_coe, ← Finset.mul_sum]
  have hC_le : (C : ℝ) ≤ 4 := by exact_mod_cast (Finset.sup_le fun _ _ ↦ le_rfl : C ≤ 4)
  have htail := hsum_sg.measureReal_abs_ge_le (t := S / 2) (by positivity)
  have hexp_le : Real.exp (-(S / 2) ^ 2 / (2 * ((V : ℝ) + (C : ℝ) * (S / 2)))) ≤
      Real.exp (-(1 / 16512 : ℝ) * R) := by
    refine Real.exp_le_exp.mpr ?_
    have hden_le : 2 * ((V : ℝ) + (C : ℝ) * (S / 2)) ≤ 516 * S := by rw [hV_val]; nlinarith [hC_le]
    have hden_pos : 0 < 2 * ((V : ℝ) + (C : ℝ) * (S / 2)) := by rw [hV_val]; positivity
    have h1 : -(S / 2) ^ 2 / (2 * ((V : ℝ) + (C : ℝ) * (S / 2))) ≤ -(S / 2) ^ 2 / (516 * S) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have h2 : -(S / 2) ^ 2 / (516 * S) = -S / 2064 := by field_simp [hS_pos.ne']; ring
    linarith [hS_lo]
  have hconc : Pn_x.real {x : Fin n → ℕ → ℝ |
      S / 2 ≤ |∑ k ∈ Finset.Ico 1 n, η k * (u k x ^ 2 - 1)|} ≤
      2 * Real.exp (-(1 / 16512 : ℝ) * R) :=
    htail.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
  refine (measureReal_mono ?_).trans hconc
  intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢; by_contra hlt; rw [not_le] at hlt
  have hsum_eq : ∑ k ∈ Finset.Ico 1 n, η k * (u k x ^ 2 - 1) =
      (∑ k ∈ Finset.Ico 1 n, η k * u k x ^ 2) - S := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rfl
  rw [hsum_eq, abs_lt] at hlt
  have hU_lo : S / 2 ≤ ∑ k ∈ Finset.Ico 1 n, η k * u k x ^ 2 := by linarith
  have hU_hi : ∑ k ∈ Finset.Ico 1 n, η k * u k x ^ 2 ≤ (3 / 2 : ℝ) * S := by linarith
  have hlink : constrainedEffWeightedSum B α n x w =
      (W2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 1 n, η k * u k x ^ 2 := by
    rw [constrainedEffWeightedSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvec : (constrainedNoiseVec n x w k) ^ 2 = (W2 / (n : ℝ) ^ 2) * u k x ^ 2 := by
      rw [constrainedNoiseVec_apply]; dsimp [u]
      rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hW2_pos.le]
      field_simp [hW2_pos.ne', hn_pos.ne']
    dsimp [η]; rw [hvec]; ring
  have hW_lo : 3 / (4 * (n : ℝ)) ≤ W2 / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
    calc 3 / (4 * (n : ℝ)) * (n : ℝ) ^ 2 = (3 / 4 : ℝ) * (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ W2 := hw_lo
  have hW_hi : W2 / (n : ℝ) ^ 2 ≤ 5 / (4 * (n : ℝ)) := by
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    calc W2 ≤ (5 / 4 : ℝ) * (n : ℝ) := hw_hi
      _ = 5 / (4 * (n : ℝ)) * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hE_lo : (3 / 64 : ℝ) * (R / (n : ℝ)) ≤ constrainedEffWeightedSum B α n x w := by
    rw [hlink]
    calc (3 / 64 : ℝ) * (R / (n : ℝ)) = (3 / (4 * (n : ℝ))) * ((1 / 16 : ℝ) * R) := by ring
      _ ≤ (W2 / (n : ℝ) ^ 2) * (S / 2) :=
          mul_le_mul hW_lo (by linarith) (by positivity) (by positivity)
      _ ≤ (W2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 1 n, η k * u k x ^ 2 :=
          mul_le_mul_of_nonneg_left hU_lo (by positivity)
  have hE_hi : constrainedEffWeightedSum B α n x w ≤ (45 / 8 : ℝ) * (R / (n : ℝ)) := by
    rw [hlink]
    calc (W2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 1 n, η k * u k x ^ 2
        ≤ (5 / (4 * (n : ℝ))) * ((3 / 2 : ℝ) * (3 * R)) :=
          mul_le_mul hW_hi (by linarith) (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (hη_nn k) (sq_nonneg _)) (by positivity)
      _ = (45 / 8 : ℝ) * (R / (n : ℝ)) := by ring
  exact hx ⟨hE_lo, hE_hi⟩

/-- Effective-dimension weighted sub-gamma concentration:
for `2 ≤ n`, `1 ≤ B`, and `B / (4 n²) < α < B / 4`, the weighted correlation sum lies in
`[(3/64) √(B/α)/n, (45/8) √(B/α)/n]` with probability at least `1 - 4 exp (-√(B/α) / 16512)`. -/
theorem constrained_effective_dimension {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    {α : ℝ} (hα : B / (4 * (n : ℝ) ^ 2) < α ∧ α < B / 4) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    MeasurableSet {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
        (3 / 64 : ℝ) * (Real.sqrt (B / α) / (n : ℝ)) ≤
          constrainedEffWeightedSum B α n xw.1 xw.2 ∧
        constrainedEffWeightedSum B α n xw.1 xw.2 ≤
          (45 / 8 : ℝ) * (Real.sqrt (B / α) / (n : ℝ))} ∧
      1 - 4 * Real.exp (-(1 / 16512 : ℝ) * Real.sqrt (B / α)) ≤
        μ_sample.real {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
          (3 / 64 : ℝ) * (Real.sqrt (B / α) / (n : ℝ)) ≤
            constrainedEffWeightedSum B α n xw.1 xw.2 ∧
          constrainedEffWeightedSum B α n xw.1 xw.2 ≤
            (45 / 8 : ℝ) * (Real.sqrt (B / α) / (n : ℝ))} := by
  intro μ_sample
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  let Pn_x := Measure.pi fun _ : Fin n ↦ constrainedSource B
  let Pn_w := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  have hμ_eq : μ_sample = Pn_x.prod Pn_w :=
    sampleMeasure_const_eq_prod (constrainedSource B) (gaussianReal 0 1) n
  have hmeas_sum : Measurable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
      constrainedEffWeightedSum B α n xw.1 xw.2) := by
    simp_rw [constrainedEffWeightedSum_def]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_constrainedNoiseVec n j).pow_const 2).div_const _
  let R : ℝ := Real.sqrt (B / α)
  let E : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) := {xw |
    (3 / 64 : ℝ) * (R / (n : ℝ)) ≤ constrainedEffWeightedSum B α n xw.1 xw.2 ∧
    constrainedEffWeightedSum B α n xw.1 xw.2 ≤ (45 / 8 : ℝ) * (R / (n : ℝ))}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const hmeas_sum).inter
      (measurableSet_le hmeas_sum measurable_const)
  refine ⟨hE_meas, ?_⟩
  obtain ⟨_, _, hR_lt_2n, _, _, _⟩ := effWeights_bounds hn hB hα
  let E_w : Set (Fin n → ℝ) := {w |
    (3 / 4 : ℝ) * (n : ℝ) ≤ (∑ i : Fin n, w i ^ 2) ∧
    (∑ i : Fin n, w i ^ 2) ≤ (5 / 4 : ℝ) * (n : ℝ)}
  have hEw_meas : MeasurableSet E_w := by
    have hms : Measurable (fun w : Fin n → ℝ ↦ ∑ i : Fin n, w i ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    exact (measurableSet_le measurable_const hms).inter (measurableSet_le hms measurable_const)
  have hEw_compl : Pn_w.real E_wᶜ ≤ 2 * Real.exp (-(1 / 16512 : ℝ) * R) := by
    have hsg_w (i : Fin n) : HasTwoSidedSubGammaMGF (fun w : Fin n → ℝ ↦ w i ^ 2 - 1) 2 2 Pn_w :=
      hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i).map_eq⟩
    have hind_w : iIndepFun (fun (i : Fin n) (w : Fin n → ℝ) ↦ w i ^ 2 - 1) Pn_w :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1)
        (X := fun _ (t : ℝ) ↦ t ^ 2 - 1) fun _ ↦ by fun_prop
    have hsum_w := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_w (s := Finset.univ)
      (v := fun _ ↦ (2 : ℝ≥0)) (c := fun _ ↦ (2 : ℝ≥0)) fun i _ ↦ hsg_w i
    let Vw : ℝ≥0 := ∑ _i : Fin n, (2 : ℝ≥0)
    let Cw : ℝ≥0 := (Finset.univ : Finset (Fin n)).sup fun _ ↦ (2 : ℝ≥0)
    have hV_eq : (Vw : ℝ) = 2 * (n : ℝ) := by dsimp [Vw]; simp [mul_comm]
    have hC_le : (Cw : ℝ) ≤ 2 := by exact_mod_cast (Finset.sup_le fun _ _ ↦ le_rfl : Cw ≤ 2)
    have htail := hsum_w.measureReal_abs_ge_le (t := (n : ℝ) / 4) (by positivity)
    have hsub_w : E_wᶜ ⊆ {w : Fin n → ℝ | (n : ℝ) / 4 ≤ |∑ i : Fin n, (w i ^ 2 - 1)|} := by
      intro w hw; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E_w, not_and, not_le] at hw ⊢
      have hsum_eq : ∑ i : Fin n, (w i ^ 2 - 1) = (∑ i : Fin n, w i ^ 2) - (n : ℝ) := by
        simp [Finset.sum_sub_distrib]
      rw [hsum_eq]
      by_cases h1 : (3 / 4 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n, w i ^ 2
      · exact le_trans (by linarith [hw h1]) (le_abs_self _)
      · rw [not_le] at h1; exact le_trans (by linarith) (neg_le_abs _)
    have hexp_w : Real.exp (-((n : ℝ) / 4) ^ 2 / (2 * ((Vw : ℝ) + (Cw : ℝ) * ((n : ℝ) / 4)))) ≤
        Real.exp (-(1 / 16512 : ℝ) * R) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hden_le : 2 * ((Vw : ℝ) + (Cw : ℝ) * ((n : ℝ) / 4)) ≤ 5 * (n : ℝ) := by
        rw [hV_eq]; nlinarith [hC_le]
      have hden_pos : 0 < 2 * ((Vw : ℝ) + (Cw : ℝ) * ((n : ℝ) / 4)) := by rw [hV_eq]; positivity
      have h1 : -((n : ℝ) / 4) ^ 2 / (2 * ((Vw : ℝ) + (Cw : ℝ) * ((n : ℝ) / 4))) ≤
          -((n : ℝ) / 4) ^ 2 / (5 * (n : ℝ)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      have h2 : -((n : ℝ) / 4) ^ 2 / (5 * (n : ℝ)) = -(n : ℝ) / 80 := by
        field_simp [hn_pos.ne']; ring
      linarith [hR_lt_2n]
    exact (measureReal_mono hsub_w).trans
      (htail.trans (mul_le_mul_of_nonneg_left hexp_w zero_le_two))
  let p : ℝ := Real.exp (-(1 / 16512 : ℝ) * R)
  have hp_nn : 0 ≤ p := Real.exp_nonneg _
  have h1 : ∫⁻ w in E_wᶜ, Pn_x ((fun x ↦ (x, w)) ⁻¹' Eᶜ) ∂Pn_w ≤ ENNReal.ofReal (2 * p) := by
    calc ∫⁻ w in E_wᶜ, Pn_x ((fun x ↦ (x, w)) ⁻¹' Eᶜ) ∂Pn_w
        ≤ ∫⁻ _ in E_wᶜ, (1 : ℝ≥0∞) ∂Pn_w := lintegral_mono fun _ ↦ prob_le_one
      _ = Pn_w E_wᶜ := by simp
      _ ≤ ENNReal.ofReal (2 * p) := by
          have hc := hEw_compl; rw [Measure.real] at hc
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hc
  have h2 : ∫⁻ w in E_w, Pn_x ((fun x ↦ (x, w)) ⁻¹' Eᶜ) ∂Pn_w ≤ ENNReal.ofReal (2 * p) := by
    calc ∫⁻ w in E_w, Pn_x ((fun x ↦ (x, w)) ⁻¹' Eᶜ) ∂Pn_w
        ≤ ∫⁻ _ in E_w, ENNReal.ofReal (2 * p) ∂Pn_w := by
          refine setLIntegral_mono' hEw_meas fun w hw ↦ ?_
          have hc := cond_effective_dimension_of_mem_Ew hn hB hα hw.1 hw.2
          rw [Measure.real] at hc
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hc
      _ ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (2 * p) ∂Pn_w := lintegral_mono_set (Set.subset_univ _)
      _ = ENNReal.ofReal (2 * p) := by simp
  have hcomp : μ_sample Eᶜ ≤ ENNReal.ofReal (2 * p) + ENNReal.ofReal (2 * p) := by
    rw [hμ_eq, Measure.prod_apply_symm hE_meas.compl, ← lintegral_add_compl _ hEw_meas]
    exact add_le_add h2 h1
  have hcompl_real : μ_sample.real Eᶜ ≤ 4 * p := by
    rw [Measure.real]
    calc (μ_sample Eᶜ).toReal
        ≤ (ENNReal.ofReal (2 * p) + ENNReal.ofReal (2 * p)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hcomp
      _ = 2 * p + 2 * p := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity)]
      _ = 4 * p := by ring
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  linarith [probReal_compl_eq_one_sub (μ := μ_sample) hE_meas]

end

end Papers.arxiv_2205_02986
