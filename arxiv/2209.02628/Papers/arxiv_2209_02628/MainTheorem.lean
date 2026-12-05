module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.ErrorAnalysis
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Main Convergence Theorem and Optimal Step-Size Analysis for WCR

End-to-end formalization of the sharp repairs of Theorem 1 (`thm:w`, `main.tex:490–493, 1246–1263`)
and the refutation and sharp repair of the optimal time-step remark (`main.tex:1267`) of Lu, Zeng,
Jiang, Zhu, and Hu (`arXiv:2209.02628`), wired directly to Assumption 1 and proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.exists_pseudoinv_perturbation_bound`,
  `exists_uniform_pseudoinv_perturbation_bound`: pointwise and uniform compactness-based
  perturbation bounds for the Moore-Penrose pseudoinverse of full-column-rank matrices.
- `Papers.arxiv_2209_02628.theorem_w_of_ae_pseudoinv_bound`,
  `theorem_w_of_ae_pseudoinv_bound_of_assumption1`: Repair 1B of Theorem 1 under Assumption 1
  plus an a.s. uniform empirical pseudoinverse bound.
- `Papers.arxiv_2209_02628.theorem_w_good_event_and_prob`,
  `theorem_w_good_event_and_prob_of_assumption1`: Repair 1A of Theorem 1 under Assumption 1
  alone, with constants independent of $N$, $\Delta t$, and the sample grid `times`.
- `Papers.arxiv_2209_02628.wcrErrorRate`, `optimal_dt_paper_claim_false`,
  `optimal_dt_minimizer`: refutation and sharp unique-minimizer repair of the optimal $\Delta t$
  remark.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory LinearMultistep
open scoped BigOperators NNReal ENNReal Matrix Matrix.Norms.Operator

/-! ### 0. Local Measure-Theoretic and Topological Helpers -/

private lemma integrable_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_fun {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_fun {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_two_of_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f P) (hf_bdd : ∀ ω, |f ω| ≤ B) : MemLp f 2 P :=
  MemLp.of_bound hf_meas B (Filter.Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hf_bdd ω)

private lemma variance_le_sq_of_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} {m B : ℝ}
    (hf_mem : MemLp f 2 P) (hf_mean : ∫ ω, f ω ∂P = m) (hf_bdd : ∀ ω, |f ω| ≤ B) :
    ∫ ω, (f ω - m) ^ 2 ∂P ≤ B ^ 2 := by
  have hsq_int : Integrable (fun ω ↦ (f ω) ^ 2) P := hf_mem.integrable_sq
  have hf_int : Integrable f P := hf_mem.integrable one_le_two
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * m * f ω + m ^ 2 := by ext ω; ring
  have hsub_int : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) P :=
    hsq_int.sub (hf_int.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const _),
    integral_sub hsq_int (hf_int.const_mul (2 * m)), integral_const_mul, hf_mean, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hle : ∫ ω, (f ω) ^ 2 ∂P ≤ ∫ _ω, B ^ 2 ∂P :=
    integral_mono hsq_int (integrable_const _) fun ω ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd ω) 2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  nlinarith [sq_nonneg m]

private lemma integral_comp_sample_eq_densityExpectation {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → Fin d → ℝ} {p : (Fin d → ℝ) → ℝ → ℝ} {t : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hX_meas : Measurable X) (hp_nonneg : ∀ x, 0 ≤ p x t) (hp_meas : Measurable (fun x ↦ p x t))
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x t)))
    (hg_meas : Measurable g) :
    ∫ ω, g (X ω) ∂P = densityExpectation p g t := by
  rw [densityExpectation_apply,
    (integral_map hX_meas.aemeasurable hg_meas.aestronglyMeasurable).symm,
    hX_law, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg x)]

private lemma norm_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ ∑ i : ι, |v i| := by
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

private lemma measurable_pi_norm {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → ι → ℝ} (hv : ∀ i, Measurable (fun ω ↦ v ω i)) :
    Measurable (fun ω ↦ ‖v ω‖) :=
  (Measurable.of_eval hv).norm

private lemma linfty_opNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C) :
    ‖B‖ ≤ C ↔ ∀ r : m, ∑ c : n, |B r c| ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  lift C to ℝ≥0 using hC
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ ?_⟩
  · have hr := h r (Finset.mem_univ r)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at hr
    simp only [coe_nnNorm, Real.norm_eq_abs] at hr
    exact hr
  · rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnNorm, Real.norm_eq_abs]
    exact h r

private lemma row_sum_abs_le_linfty_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (r : m) : ∑ c : n, |B r c| ≤ ‖B‖ :=
  (linfty_opNorm_le_iff (norm_nonneg B)).mp le_rfl r

private lemma pinv_eq_normal_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
  have h := Matrix.pinv_eq_of_mulVec_injective hA
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp <| by
    have hu := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  rw [pinv_eq_normal_eq hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

private lemma mul_measureReal_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} {s : Set Ω}
    (hX_int : Integrable X P) (hX_nonneg : ∀ ω, 0 ≤ X ω) (hs : MeasurableSet s)
    (hbound : ∀ ω ∈ s, a ≤ X ω) :
    a * P.real s ≤ ∫ ω, X ω ∂P :=
  calc
    a * P.real s = ∫ _ω in s, a ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in s, X ω ∂P := setIntegral_mono_on integrableOn_const hX_int.integrableOn hs hbound
    _ ≤ ∫ ω, X ω ∂P := setIntegral_le_integral hX_int (Filter.Eventually.of_forall hX_nonneg)

/-! ### 1. Matrix Pseudoinverse Perturbation (Pointwise and Uniform) -/

private lemma mulVec_injective_iff_det_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    Function.Injective A.mulVec ↔ (Aᵀ * A).det ≠ 0 := by
  rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

private lemma continuous_matrix_det {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.det : Matrix n n ℝ → ℝ) := by
  have h : (Matrix.det : Matrix n n ℝ → ℝ) = fun A ↦
      ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i : n, A (σ i) i := by
    ext A; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact continuous_sum_fun Finset.univ fun σ _ ↦
    continuous_const.mul (continuous_prod_fun Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply (σ i)))

private lemma continuous_matrix_adjugate {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.adjugate : Matrix n n ℝ → Matrix n n ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have h : (fun A : Matrix n n ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i 1)).det := by ext A; exact Matrix.adjugate_apply A i j
  rw [h]
  refine continuous_matrix_det.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)

private lemma continuous_matrix_mul {m n p : Type*} [Fintype n] :
    Continuous (fun pair : Matrix m n ℝ × Matrix n p ℝ ↦ pair.1 * pair.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  refine continuous_sum_fun Finset.univ fun k _ ↦ ?_
  have h1 : Continuous (fun pair : Matrix m n ℝ × Matrix n p ℝ ↦ pair.1 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous (fun pair : Matrix m n ℝ × Matrix n p ℝ ↦ pair.2 k j) :=
    (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
  exact h1.mul h2

private lemma continuous_matrix_transpose {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma measurable_matrix_det_comp {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {B : Ω → Matrix n n ℝ} (hB : ∀ i j, Measurable (fun ω ↦ B ω i j)) :
    Measurable (fun ω ↦ (B ω).det) := by
  have h : (fun ω ↦ (B ω).det) = fun ω ↦
      ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i : n, B ω (σ i) i := by
    ext ω; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact Finset.measurable_sum _ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hB (σ i) i)

private lemma measurable_normalPseudoInv_entry {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {A : Ω → Matrix m n ℝ}
    (hA : ∀ r c, Measurable (fun ω ↦ A ω r c)) (i : n) (j : m) :
    Measurable (fun ω ↦ (((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ) i j) := by
  have hATA : ∀ a b : n, Measurable (fun ω ↦ ((A ω)ᵀ * A ω) a b) := fun a b ↦ by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun r _ ↦ (hA r a).mul (hA r b)
  have hdet : Measurable (fun ω ↦ ((A ω)ᵀ * A ω).det) := measurable_matrix_det_comp hATA
  have hadj : ∀ a b : n, Measurable (fun ω ↦ ((A ω)ᵀ * A ω).adjugate a b) := fun a b ↦ by
    have heq : (fun ω ↦ ((A ω)ᵀ * A ω).adjugate a b) =
        fun ω ↦ (((A ω)ᵀ * A ω).updateRow b (Pi.single a 1)).det := by
      ext ω; exact Matrix.adjugate_apply _ a b
    rw [heq]
    refine measurable_matrix_det_comp fun r c ↦ ?_
    by_cases hr : r = b
    · subst hr; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne hr]; exact hATA r c
  have heq : (fun ω ↦ (((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ) i j) =
      fun ω ↦ ∑ k : n, (((A ω)ᵀ * A ω).det)⁻¹ * ((A ω)ᵀ * A ω).adjugate i k * A ω j k := by
    ext ω; simp [Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦ ((measurable_inv.comp hdet).mul (hadj i k)).mul (hA j k)

private lemma pinv_linfty_norm_pos_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    0 < ‖A.pinv‖ := by
  classical
  refine lt_of_le_of_ne (norm_nonneg _) ?_
  intro heq
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have h1 : (A.pinv * A) j₀ j₀ = 1 := by
    rw [pinv_mul_self_of_mulVec_injective hA, Matrix.one_apply_eq]
  have hzero : ∀ i : m, A.pinv j₀ i = 0 := fun i ↦ by
    have hrow := row_sum_abs_le_linfty_opNorm A.pinv j₀
    rw [← heq] at hrow
    exact abs_eq_zero.mp (le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hrow)
      (abs_nonneg _))
  simp [Matrix.mul_apply, hzero] at h1

private lemma continuousAt_normalPseudoInv_infNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Abar : Matrix m n ℝ}
    (hAbar : Function.Injective Abar.mulVec) :
    ContinuousAt (fun A : Matrix m n ℝ ↦ ‖(Aᵀ * A)⁻¹ * Aᵀ‖) Abar := by
  have hATA_cont : Continuous (fun A : Matrix m n ℝ ↦ Aᵀ * A) :=
    continuous_matrix_mul.comp (continuous_matrix_transpose.prodMk continuous_id)
  have hf_cont : Continuous (fun A : Matrix m n ℝ ↦ (Aᵀ * A).det) :=
    continuous_matrix_det.comp hATA_cont
  have hf_ne : (Abarᵀ * Abar).det ≠ 0 := (mulVec_injective_iff_det_ne_zero Abar).mp hAbar
  have hinv_cont : ContinuousAt (fun A : Matrix m n ℝ ↦ (Aᵀ * A)⁻¹) Abar := by
    have hdef : (fun A : Matrix m n ℝ ↦ (Aᵀ * A)⁻¹) =
        fun A ↦ ((Aᵀ * A).det)⁻¹ • (Aᵀ * A).adjugate := by
      ext A i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hdef]
    exact (hf_cont.continuousAt.inv₀ hf_ne).smul
      (continuous_matrix_adjugate.comp hATA_cont).continuousAt
  exact continuous_norm.continuousAt.comp
    (continuous_matrix_mul.continuousAt.comp
      (hinv_cont.prodMk continuous_matrix_transpose.continuousAt))

/-- Matrix pseudoinverse perturbation lemma: if $\overline{\mathbf{A}}$ has full column rank,
there exists $\delta > 0$ such that every matrix $\mathbf{A}$ with
$\|\mathbf{A} - \overline{\mathbf{A}}\|_\infty \le \delta$ also has full column rank and
satisfies $\|\mathbf{A}^\dagger\|_\infty \le 2 \|\overline{\mathbf{A}}^\dagger\|_\infty$. -/
theorem exists_pseudoinv_perturbation_bound {m n : Type*} [Fintype m] [Fintype n]
    {Abar : Matrix m n ℝ} (hAbar : Function.Injective Abar.mulVec) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Matrix m n ℝ, ‖A - Abar‖ ≤ δ →
      Function.Injective A.mulVec ∧ ‖A.pinv‖ ≤ 2 * ‖Abar.pinv‖ := by
  classical
  by_cases hn : IsEmpty n
  · refine ⟨1, one_pos, fun A _ ↦ ⟨fun _ _ _ ↦ by ext j; exact hn.elim j, ?_⟩⟩
    have h0 : ∀ B : Matrix n m ℝ, ‖B‖ = 0 := fun B ↦
      le_antisymm ((linfty_opNorm_le_iff le_rfl).mpr fun r ↦ hn.elim r) (norm_nonneg B)
    rw [h0, h0, mul_zero]
  · rw [not_isEmpty_iff] at hn
    have hpos_norm : 0 < ‖Abar.pinv‖ := pinv_linfty_norm_pos_of_mulVec_injective hAbar
    let toMat : (m × n → ℝ) → Matrix m n ℝ := fun x r c ↦ x (r, c)
    let xbar : m × n → ℝ := fun p ↦ Abar p.1 p.2
    have htoMat_xbar : toMat xbar = Abar := rfl
    have htoMat_cont : Continuous toMat :=
      continuous_pi fun r ↦ continuous_pi fun c ↦ continuous_apply (r, c)
    let f : Matrix m n ℝ → ℝ := fun A ↦ (Aᵀ * A).det
    let g : Matrix m n ℝ → ℝ := fun A ↦ ‖(Aᵀ * A)⁻¹ * Aᵀ‖
    have hf_cont : Continuous f :=
      continuous_matrix_det.comp (continuous_matrix_mul.comp
        (continuous_matrix_transpose.prodMk continuous_id))
    have hf_ne : f Abar ≠ 0 := (mulVec_injective_iff_det_ne_zero Abar).mp hAbar
    have hg_cont : ContinuousAt g Abar := continuousAt_normalPseudoInv_infNorm hAbar
    have hg_val : g Abar = ‖Abar.pinv‖ := by
      dsimp [g]; rw [pinv_eq_normal_eq hAbar]
    have hU1 : {x : m × n → ℝ | f (toMat x) ≠ 0} ∈ nhds xbar :=
      (hf_cont.comp htoMat_cont).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (show (f ∘ toMat) xbar ≠ 0 by simp [htoMat_xbar, hf_ne]))
    have hU2 : {x : m × n → ℝ | g (toMat x) < 2 * ‖Abar.pinv‖} ∈ nhds xbar := by
      have hcomp : ContinuousAt (g ∘ toMat) xbar :=
        ContinuousAt.comp (f := toMat) (g := g) (show ContinuousAt g (toMat xbar) from hg_cont)
          htoMat_cont.continuousAt
      exact hcomp.preimage_mem_nhds (isOpen_Iio.mem_nhds (by
        change g (toMat xbar) < 2 * ‖Abar.pinv‖
        rw [htoMat_xbar, hg_val]; linarith [hpos_norm]))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU1 hU2)
    refine ⟨ε / 2, half_pos hε, fun A hA ↦ ?_⟩
    let x : m × n → ℝ := fun p ↦ A p.1 p.2
    have hdist : dist x xbar < ε := by
      have hdist_le : dist x xbar ≤ ‖A - Abar‖ := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg (A - Abar))]
        intro p; rw [Real.norm_eq_abs]
        exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2)).trans
          (row_sum_abs_le_linfty_opNorm (A - Abar) p.1)
      linarith
    obtain ⟨hfA, hgA⟩ := hball (Metric.mem_ball.mpr hdist)
    have hinjA : Function.Injective A.mulVec :=
      (mulVec_injective_iff_det_ne_zero A).mpr hfA
    exact ⟨hinjA, by rw [pinv_eq_normal_eq hinjA]; exact hgA.le⟩

/-- Uniform matrix pseudoinverse perturbation lemma via finite-dimensional compactness:
for any bounds $B_A, C_2 \ge 0$, there exists a single $\delta > 0$ depending only on the matrix
dimensions and $(B_A, C_2)$ such that for every full-column-rank matrix $\overline{\mathbf{A}}$
with $\|\overline{\mathbf{A}}\|_\infty \le B_A$ and $\|\overline{\mathbf{A}}^\dagger\|_\infty \le
C_2$, every perturbation $\mathbf{A}$ with $\|\mathbf{A} - \overline{\mathbf{A}}\|_\infty \le
\delta$ has full column rank and satisfies $\|\mathbf{A}^\dagger\|_\infty \le 2 C_2$. -/
theorem exists_uniform_pseudoinv_perturbation_bound {m n : Type*} [Fintype m] [Fintype n]
    {B_A C₂ : ℝ} (hB_A : 0 ≤ B_A) (hC₂ : 0 ≤ C₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Abar : Matrix m n ℝ,
      ‖Abar‖ ≤ B_A →
      Function.Injective Abar.mulVec →
      ‖Abar.pinv‖ ≤ C₂ →
      ∀ A : Matrix m n ℝ, ‖A - Abar‖ ≤ δ →
        Function.Injective A.mulVec ∧ ‖A.pinv‖ ≤ 2 * C₂ := by
  classical
  by_cases hn : IsEmpty n
  · refine ⟨1, one_pos, fun _ _ _ _ A _ ↦ ⟨fun _ _ _ ↦ by ext j; exact hn.elim j, ?_⟩⟩
    have h0 : ‖A.pinv‖ = 0 :=
      le_antisymm ((linfty_opNorm_le_iff le_rfl).mpr fun r ↦ hn.elim r) (norm_nonneg _)
    rw [h0]; linarith
  · rw [not_isEmpty_iff] at hn
    by_cases hC₂_zero : C₂ = 0
    · refine ⟨1, one_pos, fun Abar _ hAbar hnorm _ _ ↦ ?_⟩
      have hpos := pinv_linfty_norm_pos_of_mulVec_injective hAbar
      linarith
    · have hC₂_pos : 0 < C₂ := lt_of_le_of_ne hC₂ (Ne.symm hC₂_zero)
      let toMat : (m × n → ℝ) → Matrix m n ℝ := fun x r c ↦ x (r, c)
      let toMat' : (n × m → ℝ) → Matrix n m ℝ := fun y r c ↦ y (r, c)
      have htoMat_cont : Continuous toMat :=
        continuous_pi fun r ↦ continuous_pi fun c ↦ continuous_apply (r, c)
      have htoMat'_cont : Continuous toMat' :=
        continuous_pi fun r ↦ continuous_pi fun c ↦ continuous_apply (r, c)
      let K : Set (m × n → ℝ) :=
        {x | ‖toMat x‖ ≤ B_A ∧ Function.Injective (toMat x).mulVec ∧ ‖(toMat x).pinv‖ ≤ C₂}
      have hK_sub : K ⊆ Metric.closedBall (0 : m × n → ℝ) B_A := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_A]
        intro p; rw [Real.norm_eq_abs]
        exact ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2)).trans
          (row_sum_abs_le_linfty_opNorm (toMat x) p.1)).trans hx.1
      have hK_closed : IsClosed K := by
        rw [← isSeqClosed_iff_isClosed]
        intro u x hu htend
        have hnorm_x : ‖toMat x‖ ≤ B_A :=
          le_of_tendsto ((continuous_norm.comp htoMat_cont).continuousAt.tendsto.comp htend)
            (Filter.Eventually.of_forall fun k ↦ (hu k).1)
        let v : ℕ → (n × m → ℝ) := fun k p ↦ (toMat (u k)).pinv p.1 p.2
        have hv_mem : ∀ k, v k ∈ Metric.closedBall (0 : n × m → ℝ) C₂ := fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC₂]
          intro p; rw [Real.norm_eq_abs]
          exact ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2)).trans
            (row_sum_abs_le_linfty_opNorm (toMat (u k)).pinv p.1)).trans (hu k).2.2
        obtain ⟨y, _, φ, hφ_mono, hv_tend⟩ :=
          (isCompact_closedBall (0 : n × m → ℝ) C₂).tendsto_subseq hv_mem
        have hu_tend : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
          htend.comp hφ_mono.tendsto_atTop
        have hmul_tend : Filter.Tendsto
            (fun k ↦ toMat' (v (φ k)) * toMat (u (φ k))) Filter.atTop (nhds (toMat' y * toMat x)) :=
          continuous_matrix_mul.continuousAt.tendsto.comp
            ((htoMat'_cont.continuousAt.tendsto.comp hv_tend).prodMk_nhds
              (htoMat_cont.continuousAt.tendsto.comp hu_tend))
        have hmul_one : ∀ k, toMat' (v (φ k)) * toMat (u (φ k)) = 1 := fun k ↦
          pinv_mul_self_of_mulVec_injective (hu (φ k)).2.1
        have hleft_inv : toMat' y * toMat x = 1 :=
          tendsto_nhds_unique hmul_tend (by simp_rw [hmul_one]; exact tendsto_const_nhds)
        have hinj_x : Function.Injective (toMat x).mulVec := fun a b hab ↦ by
          calc
            a = (1 : Matrix n n ℝ).mulVec a := (Matrix.one_mulVec a).symm
            _ = (toMat' y * toMat x).mulVec a := by rw [hleft_inv]
            _ = (toMat' y).mulVec ((toMat x).mulVec a) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = (toMat' y).mulVec ((toMat x).mulVec b) := by rw [hab]
            _ = (toMat' y * toMat x).mulVec b := Matrix.mulVec_mulVec _ _ _
            _ = (1 : Matrix n n ℝ).mulVec b := by rw [hleft_inv]
            _ = b := Matrix.one_mulVec b
        have hpinv_tend : Filter.Tendsto
            (fun k ↦ ‖((toMat (u k))ᵀ * toMat (u k))⁻¹ * (toMat (u k))ᵀ‖)
            Filter.atTop (nhds ‖((toMat x)ᵀ * toMat x)⁻¹ * (toMat x)ᵀ‖) :=
          (continuousAt_normalPseudoInv_infNorm hinj_x).tendsto.comp
            (htoMat_cont.continuousAt.tendsto.comp htend)
        have hpinv_le : ‖(toMat x).pinv‖ ≤ C₂ := by
          rw [pinv_eq_normal_eq hinj_x]
          refine le_of_tendsto hpinv_tend (Filter.Eventually.of_forall fun k ↦ ?_)
          rw [← pinv_eq_normal_eq (hu k).2.1]
          exact (hu k).2.2
        exact ⟨hnorm_x, hinj_x, hpinv_le⟩
      have hK_compact : IsCompact K :=
        (isCompact_closedBall (0 : m × n → ℝ) B_A).of_isClosed_subset hK_closed hK_sub
      let U : Set (m × n → ℝ) :=
        {x | Function.Injective (toMat x).mulVec ∧ ‖(toMat x).pinv‖ < 2 * C₂}
      have hU_open : IsOpen U := by
        rw [isOpen_iff_mem_nhds]
        intro x hx
        let f : Matrix m n ℝ → ℝ := fun A ↦ (Aᵀ * A).det
        let g : Matrix m n ℝ → ℝ := fun A ↦ ‖(Aᵀ * A)⁻¹ * Aᵀ‖
        have hf_cont : Continuous f :=
          continuous_matrix_det.comp (continuous_matrix_mul.comp
            (continuous_matrix_transpose.prodMk continuous_id))
        have hf_ne : f (toMat x) ≠ 0 :=
          (mulVec_injective_iff_det_ne_zero (toMat x)).mp hx.1
        have hU1 : {z : m × n → ℝ | f (toMat z) ≠ 0} ∈ nhds x :=
          (hf_cont.comp htoMat_cont).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hf_ne)
        have hg_val : g (toMat x) < 2 * C₂ := by
          dsimp [g]; rw [← pinv_eq_normal_eq hx.1]; exact hx.2
        have hU2 : {z : m × n → ℝ | g (toMat z) < 2 * C₂} ∈ nhds x := by
          have hg_c : ContinuousAt (g ∘ toMat) x :=
            (continuousAt_normalPseudoInv_infNorm hx.1).comp htoMat_cont.continuousAt
          exact hg_c.preimage_mem_nhds (isOpen_Iio.mem_nhds hg_val)
        refine Filter.mem_of_superset (Filter.inter_mem hU1 hU2) fun z ⟨hfz, hgz⟩ ↦ ?_
        have hinjz : Function.Injective (toMat z).mulVec :=
          (mulVec_injective_iff_det_ne_zero (toMat z)).mpr hfz
        exact ⟨hinjz, by rw [pinv_eq_normal_eq hinjz]; exact hgz⟩
      have hKU : K ⊆ U := fun x hx ↦ ⟨hx.2.1, lt_of_le_of_lt hx.2.2 (by linarith)⟩
      obtain ⟨ε, hε_pos, hthick⟩ := hK_compact.exists_thickening_subset_open hU_open hKU
      refine ⟨ε / 2, half_pos hε_pos, fun Abar hAbar_bd hAbar_inj hAbar_pinv A hdiff ↦ ?_⟩
      let xbar : m × n → ℝ := fun p ↦ Abar p.1 p.2
      let x : m × n → ℝ := fun p ↦ A p.1 p.2
      have hxbar_mem : xbar ∈ K := ⟨hAbar_bd, hAbar_inj, hAbar_pinv⟩
      have hdist : dist x xbar < ε := by
        have hdist_le : dist x xbar ≤ ‖A - Abar‖ := by
          rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg (A - Abar))]
          intro p; rw [Real.norm_eq_abs]
          exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2)).trans
            (row_sum_abs_le_linfty_opNorm (A - Abar) p.1)
        linarith
      have hx_mem : x ∈ U := hthick (Metric.mem_thickening_iff.mpr ⟨xbar, hxbar_mem, hdist⟩)
      exact ⟨hx_mem.1, hx_mem.2.le⟩

/-! ### 2. Assumption 1 Measurability and Uniform Bounds -/

private lemma continuous_coordPartial_schwartz {d : ℕ} (ψ : SchwartzMap (Fin d → ℝ) ℝ)
    (s : Fin d) : Continuous (coordPartial s (ψ : (Fin d → ℝ) → ℝ)) := by
  have hψ_smooth : ContDiff ℝ (2 : ℕ) (ψ : (Fin d → ℝ) → ℝ) := ψ.smooth 2
  have hψ_diff : Differentiable ℝ (ψ : (Fin d → ℝ) → ℝ) :=
    hψ_smooth.differentiable (by decide)
  have hf_cont : Continuous (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) :=
    (hψ_smooth.fderiv_right (m := (1 : ℕ)) (by norm_num)).continuous
  have hcs_eq : coordPartial s (ψ : (Fin d → ℝ) → ℝ) =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single s (1 : ℝ))
        (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ) y) := by
    ext y; rw [coordPartial_apply, (hψ_diff y).lineDeriv_eq_fderiv]; rfl
  rw [hcs_eq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single s (1 : ℝ))).continuous.comp hf_cont

private lemma continuous_coordPartial_two_schwartz {d : ℕ} (ψ : SchwartzMap (Fin d → ℝ) ℝ)
    (r s : Fin d) : Continuous (coordPartial r (coordPartial s (ψ : (Fin d → ℝ) → ℝ))) := by
  have hψ_smooth : ContDiff ℝ (2 : ℕ) (ψ : (Fin d → ℝ) → ℝ) := ψ.smooth 2
  have hψ_diff : Differentiable ℝ (ψ : (Fin d → ℝ) → ℝ) :=
    hψ_smooth.differentiable (by decide)
  have hf_c1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) :=
    hψ_smooth.fderiv_right (m := (1 : ℕ)) (by norm_num)
  have hcs_eq : coordPartial s (ψ : (Fin d → ℝ) → ℝ) =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single s (1 : ℝ))
        (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ) y) := by
    ext y; rw [coordPartial_apply, (hψ_diff y).lineDeriv_eq_fderiv]; rfl
  have hcs_c1 : ContDiff ℝ (1 : ℕ) (coordPartial s (ψ : (Fin d → ℝ) → ℝ)) := by
    rw [hcs_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single s (1 : ℝ))).contDiff.comp hf_c1
  have hcs_diff : Differentiable ℝ (coordPartial s (ψ : (Fin d → ℝ) → ℝ)) :=
    hcs_c1.differentiable (by decide)
  have hcs_fderiv_cont : Continuous (fderiv ℝ (coordPartial s (ψ : (Fin d → ℝ) → ℝ))) :=
    (hcs_c1.fderiv_right (m := (0 : ℕ)) (by norm_num)).continuous
  have hcrs_eq : coordPartial r (coordPartial s (ψ : (Fin d → ℝ) → ℝ)) =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))
        (fderiv ℝ (coordPartial s (ψ : (Fin d → ℝ) → ℝ)) y) := by
    ext y; rw [coordPartial_apply, (hcs_diff y).lineDeriv_eq_fderiv]; rfl
  rw [hcrs_eq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))).continuous.comp hcs_fderiv_cont

private lemma generatorAction_eq_sum_basisTestFeature {d b : ℕ}
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζ : CoeffIdx d b → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    generatorAction (fun y _ ↦ evalDrift Λ ζ y) (fun y _ ↦ evalDiffusion Λ ζ y) ψ x 0 =
      ∑ col : CoeffIdx d b, basisTestFeature Λ ψ col x * ζ col := by
  rw [generatorAction_apply, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalDrift_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [basisTestFeature_inl]; ring
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalDiffusion_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [basisTestFeature_inr]; ring

private lemma assumption1_meas_and_bounds {d b Mtest : ℕ}
    (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (hΛ_meas : ∀ j : Fin b, Measurable (Λ j))
    (hΛ_alg : ∀ j : Fin b, HasAlgebraicGrowth (Λ j))
    (ζstar : CoeffIdx d b → ℝ)
    (ψ : Fin Mtest → SchwartzMap (Fin d → ℝ) ℝ) :
    (∀ m : Fin Mtest, Measurable (fun x ↦ (ψ m) x)) ∧
    (∀ m : Fin Mtest, ∀ col : CoeffIdx d b,
      Measurable (basisTestFeature Λ (fun x ↦ (ψ m) x) col)) ∧
    (∀ m : Fin Mtest, Measurable (fun x ↦
      generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (fun y ↦ (ψ m) y) x 0)) ∧
    (∃ B₀ ≥ 0, ∀ m : Fin Mtest, ∀ x : Fin d → ℝ, |(ψ m) x| ≤ B₀) ∧
    (∃ B_feat ≥ 0, ∀ m : Fin Mtest, ∀ col : CoeffIdx d b, ∀ x : Fin d → ℝ,
      |basisTestFeature Λ (fun y ↦ (ψ m) y) col x| ≤ B_feat) ∧
    (∃ B₁ ≥ 0, ∀ m : Fin Mtest, ∀ x : Fin d → ℝ,
      |generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (fun y ↦ (ψ m) y) x 0| ≤ B₁) := by
  have hψ_meas : ∀ m : Fin Mtest, Measurable (fun x ↦ (ψ m) x) :=
    fun m ↦ (ψ m).continuous.measurable
  have hfeat_meas : ∀ m : Fin Mtest, ∀ col : CoeffIdx d b,
      Measurable (basisTestFeature Λ (fun x ↦ (ψ m) x) col) := fun m col ↦ by
    cases col with
    | inl p =>
      have heq : basisTestFeature Λ (fun x ↦ (ψ m) x) (Sum.inl p) =
          fun x ↦ Λ p.2 x * coordPartial p.1 (ψ m : (Fin d → ℝ) → ℝ) x := by
        ext x; exact basisTestFeature_inl Λ _ p.1 p.2 x
      rw [heq]
      exact (hΛ_meas p.2).mul (continuous_coordPartial_schwartz (ψ m) p.1).measurable
    | inr p =>
      have heq : basisTestFeature Λ (fun x ↦ (ψ m) x) (Sum.inr p) =
          fun x ↦ Λ p.2.2 x * coordPartial p.2.1 (coordPartial p.1 (ψ m : (Fin d → ℝ) → ℝ)) x := by
        ext x; exact basisTestFeature_inr Λ _ p.1 p.2.1 p.2.2 x
      rw [heq]
      exact (hΛ_meas p.2.2).mul (continuous_coordPartial_two_schwartz (ψ m) p.2.1 p.1).measurable
  have hgen_meas : ∀ m : Fin Mtest, Measurable (fun x ↦
      generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (fun y ↦ (ψ m) y) x 0) := fun m ↦ by
    simp_rw [generatorAction_eq_sum_basisTestFeature]
    exact Finset.measurable_sum _ fun col _ ↦ (hfeat_meas m col).mul measurable_const
  have hB₀_each : ∀ m : Fin Mtest, ∃ B ≥ 0, ∀ x : Fin d → ℝ, |(ψ m) x| ≤ B := fun m ↦ by
    obtain ⟨⟨B, hB, hbd⟩, _, _⟩ :=
      schwartz_mul_algebraicGrowth_bdd (ψ m) (hasAlgebraicGrowth_const (1 : ℝ))
    exact ⟨B, hB, fun x ↦ by simpa only [one_mul] using hbd x⟩
  choose B₀_fn hB₀_nn hB₀_le using hB₀_each
  let B₀ : ℝ := ∑ m : Fin Mtest, B₀_fn m
  have hB₀_nonneg : 0 ≤ B₀ := Finset.sum_nonneg fun m _ ↦ hB₀_nn m
  have hB₀_bdd : ∀ m x, |(ψ m) x| ≤ B₀ := fun m x ↦
    (hB₀_le m x).trans (Finset.single_le_sum (fun m' _ ↦ hB₀_nn m') (Finset.mem_univ m))
  have hBfeat_each : ∀ m : Fin Mtest, ∀ col : CoeffIdx d b,
      ∃ B ≥ 0, ∀ x : Fin d → ℝ, |basisTestFeature Λ (fun y ↦ (ψ m) y) col x| ≤ B := fun m col ↦ by
    rcases col with ⟨r, j⟩ | ⟨s, r, q⟩
    · obtain ⟨_, h1, _⟩ := schwartz_mul_algebraicGrowth_bdd (ψ m) (hΛ_alg j)
      obtain ⟨B, hB, hbd⟩ := h1 r
      exact ⟨B, hB, fun x ↦ by rw [basisTestFeature_inl]; exact hbd x⟩
    · obtain ⟨_, _, h2⟩ := schwartz_mul_algebraicGrowth_bdd (ψ m) (hΛ_alg q)
      obtain ⟨B, hB, hbd⟩ := h2 r s
      exact ⟨B, hB, fun x ↦ by rw [basisTestFeature_inr]; exact hbd x⟩
  choose Bfeat_fn hBfeat_nn hBfeat_le using hBfeat_each
  let B_feat : ℝ := ∑ m : Fin Mtest, ∑ col : CoeffIdx d b, Bfeat_fn m col
  have hBfeat_nonneg : 0 ≤ B_feat :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun col _ ↦ hBfeat_nn m col
  have hBfeat_bdd : ∀ m col x, |basisTestFeature Λ (fun y ↦ (ψ m) y) col x| ≤ B_feat :=
    fun m col x ↦ (hBfeat_le m col x).trans
      ((Finset.single_le_sum (fun col' _ ↦ hBfeat_nn m col') (Finset.mem_univ col)).trans
        (Finset.single_le_sum
          (fun m' _ ↦ Finset.sum_nonneg fun col' _ ↦ hBfeat_nn m' col') (Finset.mem_univ m)))
  let B₁ : ℝ := (∑ col : CoeffIdx d b, |ζstar col|) * B_feat
  have hB₁_nonneg : 0 ≤ B₁ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hBfeat_nonneg
  have hB₁_bdd : ∀ m x, |generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
      (fun y _ ↦ evalDiffusion Λ ζstar y) (fun y ↦ (ψ m) y) x 0| ≤ B₁ := fun m x ↦ by
    rw [generatorAction_eq_sum_basisTestFeature]
    calc
      |∑ col : CoeffIdx d b, basisTestFeature Λ (fun y ↦ (ψ m) y) col x * ζstar col|
        ≤ ∑ col : CoeffIdx d b, |basisTestFeature Λ (fun y ↦ (ψ m) y) col x * ζstar col| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ col : CoeffIdx d b, |ζstar col| * |basisTestFeature Λ (fun y ↦ (ψ m) y) col x| := by
          refine Finset.sum_congr rfl fun col _ ↦ by rw [abs_mul, mul_comm]
      _ ≤ ∑ col : CoeffIdx d b, |ζstar col| * B_feat :=
          Finset.sum_le_sum fun col _ ↦
            mul_le_mul_of_nonneg_left (hBfeat_bdd m col x) (abs_nonneg _)
      _ = B₁ := (Finset.sum_mul _ _ _).symm
  exact ⟨hψ_meas, hfeat_meas, hgen_meas, ⟨B₀, hB₀_nonneg, hB₀_bdd⟩,
    ⟨B_feat, hBfeat_nonneg, hBfeat_bdd⟩, ⟨B₁, hB₁_nonneg, hB₁_bdd⟩⟩

private lemma residual_meas_and_int {d b k L N Mtest : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearMultistep k) (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζstar : CoeffIdx d b → ℝ)
    (ψf : Fin Mtest → (Fin d → ℝ) → ℝ)
    (samples : Ω → Fin L → Fin N → Fin d → ℝ) (Δt B₀ B₁ : ℝ)
    (hs_meas : ∀ l n, Measurable (fun ω ↦ samples ω l n))
    (hψ_meas : ∀ m, Measurable (ψf m))
    (hgen_meas : ∀ m, Measurable (fun x ↦
      generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (ψf m) x 0))
    (hψ_bdd : ∀ m x, |ψf m x| ≤ B₀)
    (hgen_bdd : ∀ m x,
      |generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (ψf m) x 0| ≤ B₁) :
    let R : Ω → Fin Mtest × Fin (L - k) → ℝ := fun ω r ↦
      empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
        (samples ω) (ψf r.1) Δt r.2
    (∀ r : Fin Mtest × Fin (L - k), Measurable (fun ω ↦ R ω r)) ∧
    Integrable (fun ω ↦ ‖R ω‖) P := by
  intro R
  have hR_meas : ∀ r : Fin Mtest × Fin (L - k), Measurable (fun ω ↦ R ω r) := fun r ↦ by
    dsimp [R]; simp_rw [empiricalDiscreteResidual_apply, empiricalAvg_apply]
    exact (Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
      (Measurable.const_mul (Finset.measurable_sum _ fun n _ ↦
        (hψ_meas r.1).comp (hs_meas _ n)) _) _) _).sub
      (Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul (Measurable.const_mul
        (Finset.measurable_sum _ fun n _ ↦ (hgen_meas r.1).comp (hs_meas _ n)) _) _)
  have hR_int : ∀ r : Fin Mtest × Fin (L - k), Integrable (fun ω ↦ R ω r) P := fun r ↦ by
    dsimp [R]; simp_rw [empiricalDiscreteResidual_apply, empiricalAvg_apply]
    refine ((integrable_sum_fun Finset.univ fun j _ ↦ ((integrable_sum_fun Finset.univ fun n _ ↦
      (memLp_two_of_bdd P ((hψ_meas r.1).comp (hs_meas _ n)).aestronglyMeasurable
        (fun ω ↦ hψ_bdd r.1 _)).integrable one_le_two).const_mul _).const_mul _).const_mul _).sub
      (integrable_sum_fun Finset.univ fun j _ ↦ ((integrable_sum_fun Finset.univ fun n _ ↦
        (memLp_two_of_bdd P ((hgen_meas r.1).comp (hs_meas _ n)).aestronglyMeasurable
          (fun ω ↦ hgen_bdd r.1 _)).integrable one_le_two).const_mul _).const_mul _)
  have hsup_int : Integrable (fun ω ↦ ‖R ω‖) P :=
    (integrable_sum_fun Finset.univ fun r _ ↦ (hR_int r).abs).mono'
      (measurable_pi_norm hR_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_le_sum_abs (R ω))
  exact ⟨hR_meas, hsup_int⟩

/-! ### 3. End-to-End Sharp Repairs of Theorem 1 -/

/-- Repair 1B of Theorem 1 (`thm:w`, `main.tex:490–493, 1246–1263`): under Assumption 1 together
with an a.s. full-column-rank and uniform pseudoinverse bound $\|\mathbf{A}^\dagger\|_\infty \le
C_2'$, there exists a constant $C \ge 0$ independent of $N$, $\Delta t$, and the time grid `times`
such that $\mathbb{E}[\|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty] \le
C \left(\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha\right)$. -/
theorem theorem_w_of_ae_pseudoinv_bound.{u} {d b k L Mtest α : ℕ}
    (M : LinearMultistep k) (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (hΛ_meas : ∀ j : Fin b, Measurable (Λ j))
    (hΛ_alg : ∀ j : Fin b, HasAlgebraicGrowth (Λ j))
    (ζstar : CoeffIdx d b → ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ)
    (ψ : Fin Mtest → SchwartzMap (Fin d → ℝ) ℝ)
    {T M_bound C₂' : ℝ} (hT : 0 ≤ T) (hC₂' : 0 ≤ C₂')
    (hp_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_meas : ∀ t ∈ Set.Icc 0 T, Measurable (fun x ↦ p x t))
    (hweak : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      weakResidual (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) p (ψ m) s = 0)
    (hy_smooth : ∀ m : Fin Mtest,
      ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p (ψ m)) (Set.Icc 0 T))
    (hy_diff : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (densityExpectation p (ψ m)) s)
    (hy_bound : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p (ψ m)) (Set.Icc 0 T) s‖ ≤
        M_bound) :
    ∃ C ≥ 0, ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (times : Fin L → ℝ)
      (samples : Ω → Fin L → Fin N → Fin d → ℝ) {Δt : ℝ},
      0 < N → 0 < Δt → Δt ≤ T →
      (∀ l : Fin L, times l ∈ Set.Icc 0 T) →
      (∀ (i : Fin (L - k)) (j : Fin (k + 1)),
        times ⟨i.1 + j.1, by omega⟩ = times ⟨i.1, by omega⟩ + (j : ℝ) * Δt) →
      (∀ l n, Measurable (fun ω ↦ samples ω l n)) →
      (∀ l, Pairwise fun n₁ n₂ : Fin N ↦
        IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P) →
      (∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l)))) →
      (∀ᵐ ω ∂P,
        Function.Injective
          (stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).mulVec ∧
        ‖(stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).pinv‖ ≤ C₂') →
      let ζhat : Ω → CoeffIdx d b → ℝ := fun ω ↦
        (stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).pinv.mulVec
          (stackedRhs M (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ)) Δt)
      ∫ ω, ‖ζhat ω - ζstar‖ ∂P ≤ C * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
  let ψf : Fin Mtest → (Fin d → ℝ) → ℝ := fun m ↦ (ψ m : (Fin d → ℝ) → ℝ)
  obtain ⟨hψ_meas, hfeat_meas, hgen_meas, ⟨B₀, hB₀, hψ_bdd⟩, _, ⟨B₁, hB₁, hgen_bdd⟩⟩ :=
    assumption1_meas_and_bounds Λ hΛ_meas hΛ_alg ζstar ψ
  let M' : ℝ := max 0 M_bound
  let C' : ℝ := ((Mtest * (L - k) : ℕ) : ℝ) *
    max ((∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
      T * (∑ j : Fin (k + 1), |M.beta j|) * B₁)
      (M' * lmmErrorConst M α)
  have hC'_nonneg : 0 ≤ C' := by
    refine mul_nonneg (Nat.cast_nonneg _) (le_trans ?_ (le_max_right _ _))
    exact mul_nonneg (le_max_left 0 M_bound) (lmmErrorConst_nonneg M α)
  refine ⟨C₂' * C', mul_nonneg hC₂' hC'_nonneg, ?_⟩
  intro N Ω _ P _ times samples Δt hN hΔt_pos hΔt_le htimes_mem htimes
    hs_meas hs_indep hs_law hae ζhat
  let A : Ω → Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ :=
    fun ω ↦ stackedMatrix M Λ (samples ω) ψf
  let R : Ω → Fin Mtest × Fin (L - k) → ℝ := fun ω r ↦
    empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
      (samples ω) (ψf r.1) Δt r.2
  have hA_meas : ∀ r col, Measurable (fun ω ↦ A ω r col) := fun r col ↦ by
    simp_rw [A, stackedMatrix_apply, lmmBlockMatrix_apply, snapshotMatrix_apply,
      empiricalAvg_apply]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
      (Measurable.const_mul (Finset.measurable_sum _ fun n _ ↦
        (hfeat_meas r.1 col).comp (hs_meas _ n)) _) _
  obtain ⟨hR_meas, hR_int⟩ :=
    residual_meas_and_int P M Λ ζstar ψf samples Δt B₀ B₁ hs_meas hψ_meas hgen_meas hψ_bdd hgen_bdd
  have hy_bd' : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p (ψf m)) (Set.Icc 0 T) s‖ ≤ M' :=
    fun m s hs ↦ (hy_bound m s hs).trans (le_max_right 0 M_bound)
  have hR_bd : ∫ ω, ‖R ω‖ ∂P ≤ C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) :=
    (integral_norm_residual_le P M hα hcons Λ ζstar p times ψf samples
      hN hT hΔt_pos hΔt_le hB₀ hB₁ htimes_mem htimes hp_nonneg hp_meas
      hs_meas hs_indep hs_law hψ_meas hgen_meas hψ_bdd hgen_bdd
      hweak hy_smooth hy_diff hy_bd').2
  have hpt : ∀ᵐ ω ∂P, ‖ζhat ω - ζstar‖ ≤ C₂' * ‖R ω‖ := by
    filter_upwards [hae] with ω ⟨hinj, hnorm⟩
    dsimp only [ζhat]
    rw [ols_error_eq_pseudoinv_mulVec_residual M Λ (samples ω) ψf ζstar Δt hinj]
    exact (Matrix.linfty_opNorm_mulVec (A ω).pinv (R ω)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hae_meas : AEStronglyMeasurable (fun ω ↦ ‖ζhat ω - ζstar‖) P := by
    let g : Ω → ℝ := fun ω ↦ ‖(((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ).mulVec (R ω)‖
    have hg_meas : Measurable g := measurable_pi_norm fun c ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun r _ ↦
        (measurable_normalPseudoInv_entry hA_meas c r).mul (hR_meas r)
    refine hg_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω ⟨hinj, _⟩
    dsimp only [g, ζhat, A, R]
    rw [ols_error_eq_pseudoinv_mulVec_residual M Λ (samples ω) ψf ζstar Δt hinj,
      pinv_eq_normal_eq hinj]
  have hζ_int : Integrable (fun ω ↦ ‖ζhat ω - ζstar‖) P :=
    (hR_int.const_mul C₂').mono' hae_meas (by
      filter_upwards [hpt] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hω)
  calc
    ∫ ω, ‖ζhat ω - ζstar‖ ∂P
      ≤ ∫ ω, C₂' * ‖R ω‖ ∂P := integral_mono_ae hζ_int (hR_int.const_mul C₂') hpt
    _ = C₂' * ∫ ω, ‖R ω‖ ∂P := integral_const_mul C₂' _
    _ ≤ C₂' * (C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α)) :=
        mul_le_mul_of_nonneg_left hR_bd hC₂'
    _ = C₂' * C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by ring

/-- Repair 1A of Theorem 1 (`thm:w`, `main.tex:490–493, 1152, 1246–1263`): under Assumption 1 alone
(full column rank and $\|\overline{\mathbf{A}}^\dagger\|_\infty \le C_2$ for the population
matrix $\overline{\mathbf{A}}$), there exist constants $C_0, C' \ge 0$ independent of $N$,
$\Delta t$, and the sample grid `times` such that on the good event
$E_{\mathrm{good}} = \{\mathbf{A} \text{ has full column rank} \wedge
\|\mathbf{A}^\dagger\|_\infty \le 2 C_2\}$:
(a) $\mathbb{P}(E_{\mathrm{good}}^c) \le C_0 / N$,
(b) $\mathbb{E}[\mathbf{1}_{E_{\mathrm{good}}} \|\hat{\boldsymbol{\zeta}} -
\boldsymbol{\zeta}^\star\|_\infty] \le 2 C_2 C' (\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha)$,
and (c) for every $\varepsilon > 0$, $\mathbb{P}(\|\hat{\boldsymbol{\zeta}} -
\boldsymbol{\zeta}^\star\|_\infty \ge \varepsilon) \le \frac{C_0}{N} +
\frac{2 C_2 C'}{\varepsilon} (\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha)$. -/
theorem theorem_w_good_event_and_prob.{u} {d b k L Mtest α : ℕ}
    (M : LinearMultistep k) (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (hΛ_meas : ∀ j : Fin b, Measurable (Λ j))
    (hΛ_alg : ∀ j : Fin b, HasAlgebraicGrowth (Λ j))
    (ζstar : CoeffIdx d b → ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ)
    (ψ : Fin Mtest → SchwartzMap (Fin d → ℝ) ℝ)
    {T M_bound C₂ : ℝ} (hT : 0 ≤ T) (hC₂ : 0 ≤ C₂)
    (hp_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_meas : ∀ t ∈ Set.Icc 0 T, Measurable (fun x ↦ p x t))
    (hweak : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      weakResidual (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) p (ψ m) s = 0)
    (hy_smooth : ∀ m : Fin Mtest,
      ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p (ψ m)) (Set.Icc 0 T))
    (hy_diff : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (densityExpectation p (ψ m)) s)
    (hy_bound : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p (ψ m)) (Set.Icc 0 T) s‖ ≤
        M_bound) :
    ∃ C₀ ≥ 0, ∃ C' ≥ 0, ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (times : Fin L → ℝ)
      (samples : Ω → Fin L → Fin N → Fin d → ℝ) {Δt : ℝ},
      0 < N → 0 < Δt → Δt ≤ T →
      (∀ l : Fin L, times l ∈ Set.Icc 0 T) →
      (∀ (i : Fin (L - k)) (j : Fin (k + 1)),
        times ⟨i.1 + j.1, by omega⟩ = times ⟨i.1, by omega⟩ + (j : ℝ) * Δt) →
      (∀ l n, Measurable (fun ω ↦ samples ω l n)) →
      (∀ l, Pairwise fun n₁ n₂ : Fin N ↦
        IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P) →
      (∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l)))) →
      Function.Injective
        (popStackedMatrix M Λ p times (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).mulVec →
      ‖(popStackedMatrix M Λ p times (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).pinv‖ ≤ C₂ →
      let A : Ω → Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ := fun ω ↦
        stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))
      let ζhat : Ω → CoeffIdx d b → ℝ := fun ω ↦
        (A ω).pinv.mulVec
          (stackedRhs M (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ)) Δt)
      let E_good : Set Ω := {ω | Function.Injective (A ω).mulVec ∧ ‖(A ω).pinv‖ ≤ 2 * C₂}
      P.real E_goodᶜ ≤ C₀ / (N : ℝ) ∧
      ∫ ω, Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω ∂P ≤
        2 * C₂ * C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) ∧
      ∀ ε : ℝ, 0 < ε →
        P.real {ω | ε ≤ ‖ζhat ω - ζstar‖} ≤
          C₀ / (N : ℝ) +
            (2 * C₂ * C' / ε) * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
  let ψf : Fin Mtest → (Fin d → ℝ) → ℝ := fun m ↦ (ψ m : (Fin d → ℝ) → ℝ)
  obtain ⟨hψ_meas, hfeat_meas, hgen_meas, ⟨B₀, hB₀, hψ_bdd⟩,
    ⟨B_feat, hBfeat, hfeat_bdd⟩, ⟨B₁, hB₁, hgen_bdd⟩⟩ :=
    assumption1_meas_and_bounds Λ hΛ_meas hΛ_alg ζstar ψ
  let K : ℕ := Fintype.card (CoeffIdx d b)
  let B_A : ℝ := (K : ℝ) * (∑ j : Fin (k + 1), |M.beta j|) * B_feat
  have hB_A_nonneg : 0 ≤ B_A :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hBfeat
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := exists_uniform_pseudoinv_perturbation_bound
    (m := Fin Mtest × Fin (L - k)) (n := CoeffIdx d b) hB_A_nonneg hC₂
  let V_A : ℝ := ((k + 1 : ℕ) : ℝ) * (∑ j : Fin (k + 1), (M.beta j) ^ 2) * B_feat ^ 2
  let C₀ : ℝ := if K = 0 then 0 else
    ((Fintype.card ((Fin Mtest × Fin (L - k)) × CoeffIdx d b) : ℕ) : ℝ) *
      (V_A / (δ / (K : ℝ)) ^ 2)
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp only [C₀]; split_ifs <;> positivity
  let M' : ℝ := max 0 M_bound
  let C' : ℝ := ((Mtest * (L - k) : ℕ) : ℝ) *
    max ((∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
      T * (∑ j : Fin (k + 1), |M.beta j|) * B₁)
      (M' * lmmErrorConst M α)
  have hC'_nonneg : 0 ≤ C' := by
    refine mul_nonneg (Nat.cast_nonneg _) (le_trans ?_ (le_max_right _ _))
    exact mul_nonneg (le_max_left 0 M_bound) (lmmErrorConst_nonneg M α)
  refine ⟨C₀, hC₀_nonneg, C', hC'_nonneg, ?_⟩
  intro N Ω _ P _ times samples Δt hN hΔt_pos hΔt_le htimes_mem htimes
    hs_meas hs_indep hs_law hAbar_inj hAbar_C₂ A ζhat E_good
  let Abar := popStackedMatrix M Λ p times ψf
  let R : Ω → Fin Mtest × Fin (L - k) → ℝ := fun ω r ↦
    empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
      (samples ω) (ψf r.1) Δt r.2
  have hAbar_bd : ‖Abar‖ ≤ B_A := by
    rw [linfty_opNorm_le_iff hB_A_nonneg]
    intro r
    have hentry_bd : ∀ col : CoeffIdx d b,
        |Abar r col| ≤ (∑ j : Fin (k + 1), |M.beta j|) * B_feat := fun col ↦ by
      simp only [Abar, popStackedMatrix_apply]
      have hexp_bd : ∀ l : Fin L,
          |densityExpectation p (basisTestFeature Λ (ψf r.1) col) (times l)| ≤ B_feat := fun l ↦ by
        let n₀ : Fin N := ⟨0, hN⟩
        have heq := integral_comp_sample_eq_densityExpectation P (hs_meas l n₀)
          (fun x ↦ hp_nonneg x (times l) (htimes_mem l))
          (hp_meas (times l) (htimes_mem l)) (hs_law l n₀) (hfeat_meas r.1 col)
        rw [← heq]
        have hf_int : Integrable (fun ω ↦ basisTestFeature Λ (ψf r.1) col (samples ω l n₀)) P :=
          (memLp_two_of_bdd P ((hfeat_meas r.1 col).comp (hs_meas l n₀)).aestronglyMeasurable
            (fun ω ↦ hfeat_bdd r.1 col _)).integrable one_le_two
        calc
          |∫ ω, basisTestFeature Λ (ψf r.1) col (samples ω l n₀) ∂P|
            ≤ ∫ ω, |basisTestFeature Λ (ψf r.1) col (samples ω l n₀)| ∂P :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ω, B_feat ∂P :=
              integral_mono hf_int.abs (integrable_const B_feat) fun ω ↦ hfeat_bdd r.1 col _
          _ = B_feat := by simp
      calc
        |∑ j : Fin (k + 1), M.beta j *
            densityExpectation p (basisTestFeature Λ (ψf r.1) col)
              (times ⟨r.2.1 + j.1, by omega⟩)|
          ≤ ∑ j : Fin (k + 1), |M.beta j *
              densityExpectation p (basisTestFeature Λ (ψf r.1) col)
                (times ⟨r.2.1 + j.1, by omega⟩)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (k + 1), |M.beta j| *
              |densityExpectation p (basisTestFeature Λ (ψf r.1) col)
                (times ⟨r.2.1 + j.1, by omega⟩)| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : Fin (k + 1), |M.beta j| * B_feat :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hexp_bd _) (abs_nonneg _)
        _ = (∑ j : Fin (k + 1), |M.beta j|) * B_feat := (Finset.sum_mul _ _ _).symm
    calc
      ∑ col : CoeffIdx d b, |Abar r col|
        ≤ ∑ _col : CoeffIdx d b, (∑ j : Fin (k + 1), |M.beta j|) * B_feat :=
          Finset.sum_le_sum fun col _ ↦ hentry_bd col
      _ = B_A := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B_A, K]; ring
  have hδ : ∀ B : Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ,
      ‖B - Abar‖ ≤ δ → Function.Injective B.mulVec ∧ ‖B.pinv‖ ≤ 2 * C₂ :=
    hδ_unif Abar hAbar_bd hAbar_inj hAbar_C₂
  have hA_entry : ∀ r col, Measurable (fun ω ↦ A ω r col) := fun r col ↦ by
    simp_rw [A, stackedMatrix_apply, lmmBlockMatrix_apply, snapshotMatrix_apply,
      empiricalAvg_apply]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
      (Measurable.const_mul (Finset.measurable_sum _ fun n _ ↦
        (hfeat_meas r.1 col).comp (hs_meas _ n)) _) _
  obtain ⟨hR_meas, hR_int⟩ :=
    residual_meas_and_int P M Λ ζstar ψf samples Δt B₀ B₁ hs_meas hψ_meas hgen_meas hψ_bdd hgen_bdd
  have hy_bd' : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p (ψf m)) (Set.Icc 0 T) s‖ ≤ M' :=
    fun m s hs ↦ (hy_bound m s hs).trans (le_max_right 0 M_bound)
  have hR_bd : ∫ ω, ‖R ω‖ ∂P ≤ C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) :=
    (integral_norm_residual_le P M hα hcons Λ ζstar p times ψf samples
      hN hT hΔt_pos hΔt_le hB₀ hB₁ htimes_mem htimes hp_nonneg hp_meas
      hs_meas hs_indep hs_law hψ_meas hgen_meas hψ_bdd hgen_bdd
      hweak hy_smooth hy_diff hy_bd').2
  have hE_meas : MeasurableSet E_good := by
    have hE_eq : E_good =
        {ω | ((A ω)ᵀ * A ω).det ≠ 0} ∩
          {ω | ‖((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ‖ ≤ 2 * C₂} := by
      ext ω
      simp only [E_good, Set.mem_inter_iff, Set.mem_ofPred_eq,
        mulVec_injective_iff_det_ne_zero]
      exact and_congr_right fun hd ↦ by
        rw [pinv_eq_normal_eq ((mulVec_injective_iff_det_ne_zero _).mpr hd)]
    rw [hE_eq]
    have hATA_det : Measurable (fun ω ↦ ((A ω)ᵀ * A ω).det) :=
      measurable_matrix_det_comp fun a b ↦ by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun r _ ↦ (hA_entry r a).mul (hA_entry r b)
    have hnorm_meas : Measurable (fun ω ↦ ‖((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ‖) := by
      have heq : (fun ω ↦ ‖((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ‖) =
          fun ω ↦ ‖fun i ↦ ∑ j, |(((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ) i j|‖ := by
        ext ω
        rw [Matrix.linfty_opNorm_def, Pi.norm_def]
        congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
        apply NNReal.coe_injective
        rw [coe_nnNorm, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
          NNReal.coe_sum]
        simp only [coe_nnNorm, Real.norm_eq_abs]
      rw [heq]
      exact measurable_pi_norm fun i ↦ Finset.measurable_sum _ fun j _ ↦
        continuous_abs.measurable.comp (measurable_normalPseudoInv_entry hA_entry i j)
    exact ((measurableSet_singleton (0 : ℝ)).compl.preimage hATA_det).inter
      (measurableSet_le hnorm_meas measurable_const)
  have hpart_a : P.real E_goodᶜ ≤ C₀ / (N : ℝ) := by
    by_cases hK : K = 0
    · have hEc_empty : E_goodᶜ = ∅ := by
        ext ω; simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        have h0 : ‖A ω - Abar‖ ≤ δ := (linfty_opNorm_le_iff hδ_pos.le).mpr fun r ↦ by
          have hcard : Finset.univ (α := CoeffIdx d b) = ∅ := Finset.card_eq_zero.mp hK
          simp [hcard, hδ_pos.le]
        exact hδ (A ω) h0
      rw [hEc_empty, measureReal_empty]; exact div_nonneg hC₀_nonneg (Nat.cast_nonneg N)
    · have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      have hsub : E_goodᶜ ⊆ ⋃ p_idx : (Fin Mtest × Fin (L - k)) × CoeffIdx d b,
          {ω | δ / (K : ℝ) ≤ |(A ω - Abar) p_idx.1 p_idx.2|} := fun ω hω ↦ by
        have hgt : δ < ‖A ω - Abar‖ := by
          by_contra hle; push Not at hle
          exact hω (hδ (A ω) hle)
        have hex_r : ∃ r : Fin Mtest × Fin (L - k),
            δ < ∑ col : CoeffIdx d b, |(A ω - Abar) r col| := by
          by_contra hall; push Not at hall; linarith [(linfty_opNorm_le_iff hδ_pos.le).mpr hall]
        obtain ⟨r, hr⟩ := hex_r
        have hex_c : ∃ col : CoeffIdx d b, δ / (K : ℝ) ≤ |(A ω - Abar) r col| := by
          by_contra hall; push Not at hall
          have hsum_le : ∑ col : CoeffIdx d b, |(A ω - Abar) r col| ≤
              ∑ _col : CoeffIdx d b, δ / (K : ℝ) := Finset.sum_le_sum fun col _ ↦ (hall col).le
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
          linarith [mul_div_cancel₀ δ hK_pos.ne']
        obtain ⟨col, hcol⟩ := hex_c; exact Set.mem_iUnion.mpr ⟨(r, col), hcol⟩
      have hentry : ∀ (r : Fin Mtest × Fin (L - k)) (col : CoeffIdx d b),
          P.real {ω | δ / (K : ℝ) ≤ |(A ω - Abar) r col|} ≤
            (V_A / (δ / (K : ℝ)) ^ 2) / (N : ℝ) := fun r col ↦ by
        let f := basisTestFeature Λ (ψf r.1) col
        let idx : Fin (k + 1) → Fin L := fun j ↦ ⟨r.2.1 + j.1, by omega⟩
        let S : Fin (k + 1) → Ω → ℝ := fun j ω ↦
          empiricalAvg (samples ω (idx j)) f - densityExpectation p f (times (idx j))
        have hdiff_eq : ∀ ω, (A ω - Abar) r col = ∑ j : Fin (k + 1), M.beta j * S j ω := fun ω ↦ by
          simp only [A, Abar, Matrix.sub_apply, stackedMatrix_apply, lmmBlockMatrix_apply,
            snapshotMatrix_apply, popStackedMatrix_apply, S, idx, f]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
        have hS_sq_bd : ∀ j : Fin (k + 1), ∫ ω, (S j ω) ^ 2 ∂P ≤ B_feat ^ 2 / (N : ℝ) := fun j ↦ by
          have hmem : ∀ n : Fin N, MemLp (fun ω ↦ f (samples ω (idx j) n)) 2 P := fun n ↦
            memLp_two_of_bdd P ((hfeat_meas r.1 col).comp (hs_meas (idx j) n)).aestronglyMeasurable
              (fun ω ↦ hfeat_bdd r.1 col _)
          have hmean : ∀ n : Fin N,
              ∫ ω, f (samples ω (idx j) n) ∂P = densityExpectation p f (times (idx j)) := fun n ↦
            integral_comp_sample_eq_densityExpectation P (hs_meas (idx j) n)
              (fun x ↦ hp_nonneg x (times (idx j)) (htimes_mem (idx j)))
              (hp_meas (times (idx j)) (htimes_mem (idx j)))
              (hs_law (idx j) n) (hfeat_meas r.1 col)
          simpa only [S, empiricalAvg_apply] using
            (integral_sq_empiricalAvg_sub_expectation_le P hN
              (fun n ω ↦ f (samples ω (idx j) n)) (densityExpectation p f (times (idx j)))
              (B_feat ^ 2) hmem hmean
              (fun _ _ hne ↦ (hs_indep (idx j) hne).comp (hfeat_meas r.1 col) (hfeat_meas r.1 col))
              fun n ↦ variance_le_sq_of_bdd P (hmem n) (hmean n) (fun ω ↦ hfeat_bdd r.1 col _)).2
        have hS_sq_int : ∀ j : Fin (k + 1), Integrable (fun ω ↦ (S j ω) ^ 2) P := fun j ↦ by
          have hmem : MemLp (S j) 2 P := by
            simp_rw [S, empiricalAvg_apply]
            exact ((memLp_sum_fun Finset.univ fun n _ ↦ memLp_two_of_bdd P
              ((hfeat_meas r.1 col).comp (hs_meas (idx j) n)).aestronglyMeasurable
              (fun ω ↦ hfeat_bdd r.1 col _)).const_mul _).sub (memLp_const _)
          exact hmem.integrable_sq
        have hsq_le : ∀ ω, ((A ω - Abar) r col) ^ 2 ≤
            ((k + 1 : ℕ) : ℝ) * ∑ j : Fin (k + 1), (M.beta j) ^ 2 * (S j ω) ^ 2 := fun ω ↦ by
          rw [hdiff_eq ω]
          have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun j : Fin (k + 1) ↦ M.beta j * S j ω)
          simp only [Finset.card_univ, Fintype.card_fin] at hcs
          exact hcs.trans_eq (by congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ _)
        have hsq_int : Integrable (fun ω ↦ ((A ω - Abar) r col) ^ 2) P :=
          ((integrable_sum_fun Finset.univ fun j _ ↦
            (hS_sq_int j).const_mul ((M.beta j) ^ 2)).const_mul _).mono'
            (((hA_entry r col).sub measurable_const).pow_const 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le ω)
        have hEsq : ∫ ω, ((A ω - Abar) r col) ^ 2 ∂P ≤ V_A / (N : ℝ) :=
          calc
            ∫ ω, ((A ω - Abar) r col) ^ 2 ∂P
              ≤ ∫ ω, ((k + 1 : ℕ) : ℝ) * ∑ j : Fin (k + 1), (M.beta j) ^ 2 * (S j ω) ^ 2 ∂P :=
                integral_mono hsq_int
                  ((integrable_sum_fun Finset.univ fun j _ ↦
                    (hS_sq_int j).const_mul _).const_mul _) hsq_le
            _ = ((k + 1 : ℕ) : ℝ) * ∑ j : Fin (k + 1), (M.beta j) ^ 2 * ∫ ω, (S j ω) ^ 2 ∂P := by
                rw [integral_const_mul,
                  integral_sum_fun Finset.univ fun j _ ↦ (hS_sq_int j).const_mul _]
                congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
            _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ j : Fin (k + 1), (M.beta j) ^ 2 * (B_feat ^ 2 / (N : ℝ)) := by
                gcongr with j; exact hS_sq_bd j
            _ = V_A / (N : ℝ) := by dsimp only [V_A]; rw [← Finset.sum_mul]; ring
        have hset_meas : MeasurableSet {ω | δ / (K : ℝ) ≤ |(A ω - Abar) r col|} :=
          measurableSet_le measurable_const
            (continuous_abs.measurable.comp ((hA_entry r col).sub measurable_const))
        have hmarkov := mul_measureReal_le_integral_of_nonneg P
          (a := (δ / (K : ℝ)) ^ 2) (s := {ω | δ / (K : ℝ) ≤ |(A ω - Abar) r col|})
          hsq_int (fun _ ↦ sq_nonneg _) hset_meas (fun ω hω ↦ by
            rw [← sq_abs ((A ω - Abar) r col)]
            exact pow_le_pow_left₀ (div_nonneg hδ_pos.le hK_pos.le) hω 2)
        have hpos_sq : 0 < (δ / (K : ℝ)) ^ 2 := pow_pos (div_pos hδ_pos hK_pos) 2
        rw [div_div, mul_comm ((δ / (K : ℝ)) ^ 2), ← div_div]
        exact (le_div_iff₀' hpos_sq).mpr (hmarkov.trans hEsq)
      calc
        P.real E_goodᶜ
          ≤ ∑ p_idx : (Fin Mtest × Fin (L - k)) × CoeffIdx d b,
              P.real {ω | δ / (K : ℝ) ≤ |(A ω - Abar) p_idx.1 p_idx.2|} :=
            (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
        _ ≤ ∑ _p_idx : (Fin Mtest × Fin (L - k)) × CoeffIdx d b,
              (V_A / (δ / (K : ℝ)) ^ 2) / (N : ℝ) :=
            Finset.sum_le_sum fun p_idx _ ↦ hentry p_idx.1 p_idx.2
        _ = C₀ / (N : ℝ) := by
            simp only [C₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hK), Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]; ring
  have hind_meas : Measurable (Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖)) := by
    let g : Ω → ℝ := fun ω ↦ ‖(((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ).mulVec (R ω)‖
    have hg_meas : Measurable g := measurable_pi_norm fun c ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun r _ ↦
        (measurable_normalPseudoInv_entry hA_entry c r).mul (hR_meas r)
    have heq : Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) =
        Set.indicator E_good g := by
      ext ω; by_cases hω : ω ∈ E_good
      · simp only [Set.indicator_of_mem hω, g, ζhat, A, R]
        rw [ols_error_eq_pseudoinv_mulVec_residual M Λ (samples ω) ψf ζstar Δt hω.1,
          pinv_eq_normal_eq hω.1]
      · simp [Set.indicator_of_notMem hω]
    rw [heq]; exact hg_meas.indicator hE_meas
  have hind_le : ∀ ω, Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω ≤
      2 * C₂ * ‖R ω‖ := fun ω ↦ by
    by_cases hω : ω ∈ E_good
    · rw [Set.indicator_of_mem hω]; dsimp only [ζhat]
      rw [ols_error_eq_pseudoinv_mulVec_residual M Λ (samples ω) ψf ζstar Δt hω.1]
      exact (Matrix.linfty_opNorm_mulVec (A ω).pinv (R ω)).trans
        (mul_le_mul_of_nonneg_right hω.2 (norm_nonneg _))
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (mul_nonneg (by norm_num) hC₂) (norm_nonneg _)
  have hind_nonneg : ∀ ω, 0 ≤ Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω := fun ω ↦ by
    by_cases hω : ω ∈ E_good
    · rw [Set.indicator_of_mem hω]; exact norm_nonneg _
    · rw [Set.indicator_of_notMem hω]
  have hind_int : Integrable (Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖)) P :=
    (hR_int.const_mul (2 * C₂)).mono' hind_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hind_nonneg ω)]; exact hind_le ω)
  have hpart_b : ∫ ω, Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω ∂P ≤
      2 * C₂ * C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) :=
    calc
      ∫ ω, Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω ∂P
        ≤ ∫ ω, 2 * C₂ * ‖R ω‖ ∂P :=
          integral_mono hind_int (hR_int.const_mul (2 * C₂)) hind_le
      _ = 2 * C₂ * ∫ ω, ‖R ω‖ ∂P := integral_const_mul _ _
      _ ≤ 2 * C₂ * (C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α)) :=
          mul_le_mul_of_nonneg_left hR_bd (by positivity)
      _ = 2 * C₂ * C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by ring
  refine ⟨hpart_a, hpart_b, fun ε hε ↦ ?_⟩
  let S_ε : Set Ω := {ω | ε ≤ Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω}
  have hS_sub : {ω | ε ≤ ‖ζhat ω - ζstar‖} ⊆ E_goodᶜ ∪ S_ε := fun ω hω ↦ by
    by_cases hE : ω ∈ E_good
    · right; change ε ≤ Set.indicator E_good _ ω; rw [Set.indicator_of_mem hE]; exact hω
    · exact Or.inl hE
  have hmarkov := mul_measureReal_le_integral_of_nonneg P (a := ε) (s := S_ε)
    hind_int hind_nonneg (measurableSet_le measurable_const hind_meas) (fun _ hω ↦ hω)
  have hS_bd : P.real S_ε ≤ (2 * C₂ * C' / ε) * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
    rw [div_mul_eq_mul_div]; exact (le_div_iff₀' hε).mpr (hmarkov.trans hpart_b)
  exact ((measureReal_mono hS_sub).trans (measureReal_union_le _ _)).trans
    (add_le_add hpart_a hS_bd)

/-- Direct Assumption 1(2) wrapper for `theorem_w_of_ae_pseudoinv_bound` (`thm:w`,
`main.tex:490–493, 1129–1132, 1246–1263`): derives the $[0, T]$-regularity and $(\alpha + 1)$-th
derivative bound of `densityExpectation p (ψ m)` from $C^{\alpha+1}$ temporal smoothness and
$|\partial_t^j p(\mathbf{x}, t)| \le K$ ($1 \le j \le \alpha + 1$) on an open neighborhood
$U \supseteq [0, T]$. -/
theorem theorem_w_of_ae_pseudoinv_bound_of_assumption1.{u} {d b k L Mtest α : ℕ}
    (M : LinearMultistep k) (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (hΛ_meas : ∀ j : Fin b, Measurable (Λ j))
    (hΛ_alg : ∀ j : Fin b, HasAlgebraicGrowth (Λ j)) (ζstar : CoeffIdx d b → ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : Fin Mtest → SchwartzMap (Fin d → ℝ) ℝ)
    {T K C₂' : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hC₂' : 0 ≤ C₂')
    {U : Set ℝ} (hU : IsOpen U) (hTU : Set.Icc 0 T ⊆ U)
    (hp_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_meas : ∀ t ∈ Set.Icc 0 T, Measurable (fun x ↦ p x t))
    (hp_meas_U : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_cd : ∀ x : Fin d → ℝ, ContDiffOn ℝ (α + 1 : ℕ) (p x) U)
    (hp_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p x t) volume)
    (hp_dom : ∀ j, 1 ≤ j → j ≤ α + 1 → ∀ x : Fin d → ℝ, ∀ t ∈ U, |iteratedDeriv j (p x) t| ≤ K)
    (hweak : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      weakResidual (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) p (ψ m) s = 0) :
    ∃ C ≥ 0, ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (times : Fin L → ℝ)
      (samples : Ω → Fin L → Fin N → Fin d → ℝ) {Δt : ℝ},
      0 < N → 0 < Δt → Δt ≤ T → (∀ l : Fin L, times l ∈ Set.Icc 0 T) →
      (∀ (i : Fin (L - k)) (j : Fin (k + 1)),
        times ⟨i.1 + j.1, by omega⟩ = times ⟨i.1, by omega⟩ + (j : ℝ) * Δt) →
      (∀ l n, Measurable (fun ω ↦ samples ω l n)) →
      (∀ l, Pairwise fun n₁ n₂ : Fin N ↦
        IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P) →
      (∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l)))) →
      (∀ᵐ ω ∂P,
        Function.Injective
          (stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).mulVec ∧
        ‖(stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).pinv‖ ≤ C₂') →
      let ζhat : Ω → CoeffIdx d b → ℝ := fun ω ↦
        (stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).pinv.mulVec
          (stackedRhs M (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ)) Δt)
      ∫ ω, ‖ζhat ω - ζstar‖ ∂P ≤ C * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
  have hreg := fun m : Fin Mtest ↦ densityExpectation_regularity_of_timeDeriv_of_Icc
    p (ψ m) α hT hK hU hTU hp_meas_U hp_cd hp_int hp_dom
  refine theorem_w_of_ae_pseudoinv_bound M hα hcons Λ hΛ_meas hΛ_alg ζstar p ψ
    (M_bound := K * ∑ m : Fin Mtest, ∫ x : Fin d → ℝ, |(ψ m) x|) hT hC₂' hp_nonneg hp_meas
    hweak (fun m ↦ (hreg m).1) (fun m ↦ (hreg m).2.1) fun m s hs ↦
      ((hreg m).2.2.2 s hs).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun m' ↦ ∫ x : Fin d → ℝ, |(ψ m') x|)
        (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ m)) hK)

/-- Direct Assumption 1(2) wrapper for `theorem_w_good_event_and_prob` (`thm:w`,
`main.tex:490–493, 1129–1132, 1152, 1246–1263`): derives the $[0, T]$-regularity and
$(\alpha + 1)$-th derivative bound of `densityExpectation p (ψ m)` from $C^{\alpha+1}$ temporal
smoothness and $|\partial_t^j p(\mathbf{x}, t)| \le K$ ($1 \le j \le \alpha + 1$) on an open
neighborhood $U \supseteq [0, T]$. -/
theorem theorem_w_good_event_and_prob_of_assumption1.{u} {d b k L Mtest α : ℕ}
    (M : LinearMultistep k) (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (hΛ_meas : ∀ j : Fin b, Measurable (Λ j))
    (hΛ_alg : ∀ j : Fin b, HasAlgebraicGrowth (Λ j)) (ζstar : CoeffIdx d b → ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : Fin Mtest → SchwartzMap (Fin d → ℝ) ℝ)
    {T K C₂ : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hC₂ : 0 ≤ C₂)
    {U : Set ℝ} (hU : IsOpen U) (hTU : Set.Icc 0 T ⊆ U)
    (hp_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_meas : ∀ t ∈ Set.Icc 0 T, Measurable (fun x ↦ p x t))
    (hp_meas_U : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_cd : ∀ x : Fin d → ℝ, ContDiffOn ℝ (α + 1 : ℕ) (p x) U)
    (hp_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p x t) volume)
    (hp_dom : ∀ j, 1 ≤ j → j ≤ α + 1 → ∀ x : Fin d → ℝ, ∀ t ∈ U, |iteratedDeriv j (p x) t| ≤ K)
    (hweak : ∀ m : Fin Mtest, ∀ s ∈ Set.Icc 0 T,
      weakResidual (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) p (ψ m) s = 0) :
    ∃ C₀ ≥ 0, ∃ C' ≥ 0, ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (times : Fin L → ℝ)
      (samples : Ω → Fin L → Fin N → Fin d → ℝ) {Δt : ℝ},
      0 < N → 0 < Δt → Δt ≤ T → (∀ l : Fin L, times l ∈ Set.Icc 0 T) →
      (∀ (i : Fin (L - k)) (j : Fin (k + 1)),
        times ⟨i.1 + j.1, by omega⟩ = times ⟨i.1, by omega⟩ + (j : ℝ) * Δt) →
      (∀ l n, Measurable (fun ω ↦ samples ω l n)) →
      (∀ l, Pairwise fun n₁ n₂ : Fin N ↦
        IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P) →
      (∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l)))) →
      Function.Injective
        (popStackedMatrix M Λ p times (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).mulVec →
      ‖(popStackedMatrix M Λ p times (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))).pinv‖ ≤ C₂ →
      let A : Ω → Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ := fun ω ↦
        stackedMatrix M Λ (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ))
      let ζhat : Ω → CoeffIdx d b → ℝ := fun ω ↦ (A ω).pinv.mulVec
        (stackedRhs M (samples ω) (fun m ↦ (ψ m : (Fin d → ℝ) → ℝ)) Δt)
      let E_good : Set Ω := {ω | Function.Injective (A ω).mulVec ∧ ‖(A ω).pinv‖ ≤ 2 * C₂}
      P.real E_goodᶜ ≤ C₀ / (N : ℝ) ∧
      ∫ ω, Set.indicator E_good (fun ω ↦ ‖ζhat ω - ζstar‖) ω ∂P ≤
        2 * C₂ * C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) ∧
      ∀ ε : ℝ, 0 < ε → P.real {ω | ε ≤ ‖ζhat ω - ζstar‖} ≤
        C₀ / (N : ℝ) + (2 * C₂ * C' / ε) * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
  have hreg := fun m : Fin Mtest ↦ densityExpectation_regularity_of_timeDeriv_of_Icc
    p (ψ m) α hT hK hU hTU hp_meas_U hp_cd hp_int hp_dom
  refine theorem_w_good_event_and_prob M hα hcons Λ hΛ_meas hΛ_alg ζstar p ψ
    (M_bound := K * ∑ m : Fin Mtest, ∫ x : Fin d → ℝ, |(ψ m) x|) hT hC₂ hp_nonneg hp_meas
    hweak (fun m ↦ (hreg m).1) (fun m ↦ (hreg m).2.1) fun m s hs ↦
      ((hreg m).2.2.2 s hs).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun m' ↦ ∫ x : Fin d → ℝ, |(ψ m') x|)
        (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ m)) hK)

/-! ### 4. Formalization Note: Optimal $\Delta t$ Remark -/

/-- The WCR error rate function $\frac{1}{\sqrt{N}\,\Delta t} + \Delta t^\alpha$ appearing in
Theorem 1 (`main.tex:492, 1248, 1267`). -/
noncomputable def wcrErrorRate (N α : ℕ) (Δt : ℝ) : ℝ :=
  1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α

lemma wcrErrorRate_def (N α : ℕ) :
    wcrErrorRate N α = fun Δt ↦ 1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α := by rfl

@[simp]
lemma wcrErrorRate_apply (N α : ℕ) (Δt : ℝ) :
    wcrErrorRate N α Δt = 1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α := by rfl

private lemma wcrErrorRate_ge_optimal {N α : ℕ} (hα : 1 ≤ α) (hN : 1 ≤ N)
    {Δt : ℝ} (hΔt : 0 < Δt) :
    (1 + (α : ℝ)) * (α : ℝ) ^ (-((α : ℝ) / ((α : ℝ) + 1))) *
        (N : ℝ) ^ (-((α : ℝ) / (2 * ((α : ℝ) + 1)))) ≤
      wcrErrorRate N α Δt := by
  set a : ℝ := (α : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have ha1_pos : 0 < a + 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let w₁ : ℝ := a / (a + 1); let w₂ : ℝ := 1 / (a + 1)
  let x : ℝ := 1 / (a * Real.sqrt (N : ℝ) * Δt); let y : ℝ := Δt ^ α
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [ha1_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg ha_pos.le ha1_pos.le)
    (div_nonneg zero_le_one ha1_pos.le) (by positivity : 0 ≤ x) (pow_nonneg hΔt.le α) hw_sum
  have hrhs : (1 + a) * (w₁ * x + w₂ * y) = wcrErrorRate N α Δt := by
    rw [wcrErrorRate_apply]; dsimp [w₁, w₂, x, y]
    field_simp [ha_pos.ne', ha1_pos.ne', hs_pos.ne', hΔt.ne']; ring
  have hlhs : x ^ w₁ * y ^ w₂ = a ^ (-(a / (a + 1))) * (N : ℝ) ^ (-(a / (2 * (a + 1)))) := by
    have hx_eq : x ^ w₁ = a ^ (-w₁) * (Real.sqrt (N : ℝ)) ^ (-w₁) * Δt ^ (-w₁) := by
      dsimp [x]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow (by positivity) hΔt.le, Real.mul_rpow ha_pos.le hs_pos.le]
    have hy_eq : y ^ w₂ = Δt ^ w₁ := by
      dsimp [y, w₁, w₂]; rw [← Real.rpow_natCast Δt α, ← Real.rpow_mul hΔt.le]
      congr 1; change a * (1 / (a + 1)) = a / (a + 1); ring
    have hs_eq : (Real.sqrt (N : ℝ)) ^ (-w₁) = (N : ℝ) ^ (-(a / (2 * (a + 1)))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
      congr 1; dsimp [w₁]; field_simp [ha1_pos.ne']
    rw [hx_eq, hy_eq, hs_eq, mul_assoc, mul_assoc, ← Real.rpow_add hΔt, neg_add_cancel,
      Real.rpow_zero, mul_one]
  calc
    (1 + a) * a ^ (-(a / (a + 1))) * (N : ℝ) ^ (-(a / (2 * (a + 1))))
      = (1 + a) * (x ^ w₁ * y ^ w₂) := by rw [hlhs]; ring
    _ ≤ (1 + a) * (w₁ * x + w₂ * y) := mul_le_mul_of_nonneg_left hamgm (by linarith)
    _ = wcrErrorRate N α Δt := hrhs

/-- Refutation of the optimal $\Delta t$ remark (`main.tex:1267`):
(a) the paper's formula $\Delta t = N^{-1/(2(\alpha-1))}$ at $\alpha = 2$ gives
$\frac{1}{\sqrt{N}\Delta t} + \Delta t^2 = 1 + \frac{1}{N} \ge 1$ for all $N \ge 1$;
(b) for every $\alpha \ge 1$, $N \ge 1$, and $\Delta t > 0$, the error rate obeys the sharp lower
bound $(1 + \alpha)\alpha^{-\alpha/(\alpha+1)} N^{-\alpha/(2(\alpha+1))}$;
(c) no choice of $\Delta t(N) > 0$ can achieve $O(1/\sqrt{N})$ for any $\alpha \ge 1$. -/
theorem optimal_dt_paper_claim_false :
    (∀ N : ℕ, 1 ≤ N →
      let Δt : ℝ := (N : ℝ) ^ (-(1 : ℝ) / (2 * ((2 : ℝ) - 1)))
      wcrErrorRate N 2 Δt = 1 + 1 / (N : ℝ) ∧ 1 ≤ wcrErrorRate N 2 Δt) ∧
    (∀ {N α : ℕ} (_hα : 1 ≤ α) (_hN : 1 ≤ N) {Δt : ℝ} (_hΔt : 0 < Δt),
      (1 + (α : ℝ)) * (α : ℝ) ^ (-((α : ℝ) / ((α : ℝ) + 1))) *
          (N : ℝ) ^ (-((α : ℝ) / (2 * ((α : ℝ) + 1)))) ≤
        wcrErrorRate N α Δt) ∧
    (∀ {α : ℕ}, 1 ≤ α → ¬ ∃ (C : ℝ) (Δt : ℕ → ℝ),
      (∀ N : ℕ, 1 ≤ N → 0 < Δt N) ∧
      (∀ N : ℕ, 1 ≤ N → wcrErrorRate N α (Δt N) ≤ C / Real.sqrt (N : ℝ))) := by
  refine ⟨?_, fun {_ _} hα hN {_} hΔt ↦ wcrErrorRate_ge_optimal hα hN hΔt, ?_⟩
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hΔt_eq : (N : ℝ) ^ (-(1 : ℝ) / (2 * ((2 : ℝ) - 1))) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]; congr 1; norm_num
    dsimp only
    rw [hΔt_eq, wcrErrorRate_apply, mul_inv_cancel₀ hs_pos.ne', div_one, inv_pow,
      Real.sq_sqrt hN_pos.le, one_div]
    exact ⟨rfl, le_add_of_nonneg_right (inv_nonneg.mpr hN_pos.le)⟩
  · intro α hα ⟨C, Δt, hΔt_pos, hbd⟩
    set a : ℝ := (α : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
    have ha1_pos : 0 < a + 1 := by linarith
    let K : ℝ := (1 + a) * a ^ (-(a / (a + 1)))
    have hK_pos : 0 < K := mul_pos (by linarith) (Real.rpow_pos_of_pos ha_pos _)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 ((max 0 (C / K) + 1) ^ (2 * (α + 1))))
    have hN_ge1 : 1 ≤ N := by exact_mod_cast ((le_max_left _ _).trans_lt hN_gt).le
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hNpow : (N : ℝ) ^ (-(a / (2 * (a + 1)))) * Real.sqrt (N : ℝ) =
        (N : ℝ) ^ (1 / (2 * (a + 1))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]
      congr 1; field_simp [ha1_pos.ne']; ring
    have hmul : K * (N : ℝ) ^ (1 / (2 * (a + 1))) ≤ C := by
      have h1 := mul_le_mul_of_nonneg_right
        ((wcrErrorRate_ge_optimal hα hN_ge1 (hΔt_pos N hN_ge1)).trans (hbd N hN_ge1)) hs_pos.le
      rw [div_mul_cancel₀ C hs_pos.ne'] at h1
      have h2 : K * (N : ℝ) ^ (1 / (2 * (a + 1))) =
          (1 + a) * a ^ (-(a / (a + 1))) * (N : ℝ) ^ (-(a / (2 * (a + 1)))) *
            Real.sqrt (N : ℝ) := by dsimp only [K]; rw [← hNpow]; ring
      exact h2.le.trans h1
    have hM_nonneg : 0 ≤ max 0 (C / K) + 1 := by positivity
    have hpow : max 0 (C / K) + 1 < (N : ℝ) ^ (1 / (2 * (a + 1))) := by
      have h1 := Real.rpow_lt_rpow (pow_nonneg hM_nonneg _)
        ((le_max_right _ _).trans_lt hN_gt) (by positivity : (0 : ℝ) < 1 / (2 * (a + 1)))
      rw [← Real.rpow_natCast (max 0 (C / K) + 1) (2 * (α + 1)),
        ← Real.rpow_mul hM_nonneg] at h1
      have heq : ((2 * (α + 1) : ℕ) : ℝ) * (1 / (2 * (a + 1))) = 1 := by
        push_cast; change (2 * (a + 1)) * (1 / (2 * (a + 1))) = 1; field_simp [ha1_pos.ne']
      rwa [heq, Real.rpow_one] at h1
    have hC_lt : C < K * (N : ℝ) ^ (1 / (2 * (a + 1))) :=
      (div_lt_iff₀' hK_pos).mp
        (lt_of_le_of_lt (le_trans (le_max_right 0 (C / K)) (by linarith)) hpow)
    linarith

/-- Sharp repair of the optimal $\Delta t$ remark (`main.tex:1267`): for every $\alpha \ge 1$
and $N \ge 1$, the unique positive minimizer $\Delta t^\star = (\alpha \sqrt{N})^{-1/(\alpha+1)}$
attains the exact minimum value
$(1 + \alpha)\alpha^{-\alpha/(\alpha+1)} N^{-\alpha/(2(\alpha+1))}$ of
$\Delta t \mapsto \frac{1}{\sqrt{N}\,\Delta t} + \Delta t^\alpha$, with strict inequality for
every other $\Delta t > 0$. -/
theorem optimal_dt_minimizer {N α : ℕ} (hα : 1 ≤ α) (hN : 1 ≤ N) :
    let ΔtStar : ℝ := ((α : ℝ) * Real.sqrt (N : ℝ)) ^ (-(1 : ℝ) / ((α : ℝ) + 1))
    0 < ΔtStar ∧
    wcrErrorRate N α ΔtStar =
      (1 + (α : ℝ)) * (α : ℝ) ^ (-((α : ℝ) / ((α : ℝ) + 1))) *
        (N : ℝ) ^ (-((α : ℝ) / (2 * ((α : ℝ) + 1)))) ∧
    (∀ Δt : ℝ, 0 < Δt → wcrErrorRate N α ΔtStar ≤ wcrErrorRate N α Δt) ∧
    ∀ Δt : ℝ, 0 < Δt → Δt ≠ ΔtStar → wcrErrorRate N α ΔtStar < wcrErrorRate N α Δt := by
  set a : ℝ := (α : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have ha1_pos : 0 < a + 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have has_pos : 0 < a * Real.sqrt (N : ℝ) := mul_pos ha_pos hs_pos
  intro ΔtStar
  have hΔtStar_pos : 0 < ΔtStar := Real.rpow_pos_of_pos has_pos _
  have hval : wcrErrorRate N α ΔtStar =
      (1 + a) * a ^ (-(a / (a + 1))) * (N : ℝ) ^ (-(a / (2 * (a + 1)))) := by
    have hpow_α : ΔtStar ^ α = (a * Real.sqrt (N : ℝ)) ^ (-(a / (a + 1))) := by
      dsimp only [ΔtStar]
      rw [← Real.rpow_natCast _ α, ← Real.rpow_mul has_pos.le]
      congr 1; change (-(1 : ℝ) / (a + 1)) * a = -(a / (a + 1)); ring
    have hterm1 : 1 / (Real.sqrt (N : ℝ) * ΔtStar) =
        a * (a * Real.sqrt (N : ℝ)) ^ (-(a / (a + 1))) := by
      dsimp only [ΔtStar]
      have h1 : 1 / (Real.sqrt (N : ℝ) * (a * Real.sqrt (N : ℝ)) ^ (-(1 : ℝ) / (a + 1))) =
          a * ((a * Real.sqrt (N : ℝ)) ^ (-1 : ℝ) *
            (a * Real.sqrt (N : ℝ)) ^ (1 / (a + 1))) := by
        rw [neg_div, Real.rpow_neg has_pos.le, Real.rpow_neg_one]
        field_simp [ha_pos.ne', hs_pos.ne', (Real.rpow_pos_of_pos has_pos (1 / (a + 1))).ne']
      rw [h1, ← Real.rpow_add has_pos]
      congr 2; field_simp [ha1_pos.ne']; ring
    have hsplit : (a * Real.sqrt (N : ℝ)) ^ (-(a / (a + 1))) =
        a ^ (-(a / (a + 1))) * (N : ℝ) ^ (-(a / (2 * (a + 1)))) := by
      rw [Real.mul_rpow ha_pos.le hs_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
      congr 2; field_simp [ha1_pos.ne']
    rw [wcrErrorRate_apply, hterm1, hpow_α, hsplit]; ring
  have hle : ∀ Δt : ℝ, 0 < Δt → wcrErrorRate N α ΔtStar ≤ wcrErrorRate N α Δt :=
    fun Δt hΔt ↦ by rw [hval]; exact wcrErrorRate_ge_optimal hα hN hΔt
  refine ⟨hΔtStar_pos, hval, hle, fun Δt hΔt hne ↦ lt_of_le_of_ne (hle Δt hΔt) fun heq ↦ hne ?_⟩
  let w₁ : ℝ := a / (a + 1); let w₂ : ℝ := 1 / (a + 1)
  let x : ℝ := 1 / (a * Real.sqrt (N : ℝ) * Δt); let y : ℝ := Δt ^ α
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [ha1_pos.ne']
  have hrhs : (1 + a) * (w₁ * x + w₂ * y) = wcrErrorRate N α Δt := by
    rw [wcrErrorRate_apply]; dsimp [w₁, w₂, x, y]
    field_simp [ha_pos.ne', ha1_pos.ne', hs_pos.ne', hΔt.ne']; ring
  have hlhs : x ^ w₁ * y ^ w₂ = a ^ (-(a / (a + 1))) * (N : ℝ) ^ (-(a / (2 * (a + 1)))) := by
    have hx_eq : x ^ w₁ = a ^ (-w₁) * (Real.sqrt (N : ℝ)) ^ (-w₁) * Δt ^ (-w₁) := by
      dsimp [x]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow (by positivity) hΔt.le, Real.mul_rpow ha_pos.le hs_pos.le]
    have hy_eq : y ^ w₂ = Δt ^ w₁ := by
      dsimp [y, w₁, w₂]; rw [← Real.rpow_natCast Δt α, ← Real.rpow_mul hΔt.le]
      congr 1; change a * (1 / (a + 1)) = a / (a + 1); ring
    have hs_eq : (Real.sqrt (N : ℝ)) ^ (-w₁) = (N : ℝ) ^ (-(a / (2 * (a + 1)))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
      congr 1; dsimp [w₁]; field_simp [ha1_pos.ne']
    rw [hx_eq, hy_eq, hs_eq, mul_assoc, mul_assoc, ← Real.rpow_add hΔt, neg_add_cancel,
      Real.rpow_zero, mul_one]
  have hgm_eq : x ^ w₁ * y ^ w₂ = w₁ * x + w₂ * y := by
    have h1 : (1 + a) * (x ^ w₁ * y ^ w₂) = (1 + a) * (w₁ * x + w₂ * y) := by
      rw [hrhs, ← heq, hval, hlhs]; ring
    exact mul_left_cancel₀ (by linarith : (1 + a) ≠ 0) h1
  have hxy : x = y :=
    (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (div_pos ha_pos ha1_pos)
      (div_pos one_pos ha1_pos) (by positivity) (pow_nonneg hΔt.le α) hw_sum).mp hgm_eq
  have hΔt_pow : Δt ^ (α + 1) = (a * Real.sqrt (N : ℝ))⁻¹ := by
    have h1 : x * Δt = y * Δt := congrArg (· * Δt) hxy
    dsimp only [x, y] at h1
    rw [pow_succ, ← h1]
    field_simp [has_pos.ne', hΔt.ne']
  have hStar_pow : ΔtStar ^ (α + 1) = (a * Real.sqrt (N : ℝ))⁻¹ := by
    dsimp only [ΔtStar]
    rw [← Real.rpow_natCast _ (α + 1), ← Real.rpow_mul has_pos.le]
    have hexp : -(1 : ℝ) / (a + 1) * ((α + 1 : ℕ) : ℝ) = -1 := by
      push_cast; change -(1 : ℝ) / (a + 1) * (a + 1) = -1; field_simp [ha1_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  exact (pow_left_inj₀ hΔt.le hΔtStar_pos.le (Nat.succ_ne_zero α)).mp (hΔt_pow.trans hStar_pow.symm)

end Papers.arxiv_2209_02628
