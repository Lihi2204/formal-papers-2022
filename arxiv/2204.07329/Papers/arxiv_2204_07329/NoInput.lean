module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v2),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2204_07329.Defs
public import Papers.arxiv_2204_07329.Preliminaries
public import Papers.arxiv_2204_07329.QuadraticCVaR
public import Papers.arxiv_2204_07329.IidCVaR
public import Papers.arxiv_2204_07329.Lyapunov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Input-Free Linear Stochastic Systems: Practical Stability, Ultimate Boundedness, and Invariance

Formalization of Lemma 3.2 (`lem:stability`), Theorem 3.4 (`thm:uub`), Theorem 3.6 (`thm:inv`),
and Remark 3.7 of Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and Positive
Invariance"* (`arXiv:2204.07329v2`).

## Main declarations

- `Papers.arxiv_2204_07329.lem_stability`: Sufficient condition for practical asymptotic
  worst-case CVaR stability (`Lemma 3.2`, `lem:stability`).
- `Papers.arxiv_2204_07329.thm_uub`: Worst-case CVaR ultimate boundedness for balls of squared
  radius `r^2 > \varepsilon^{-1}\mathrm{Tr}(P)` (`Theorem 3.4`, `thm:uub`).
- `Papers.arxiv_2204_07329.thm_inv` and `Papers.arxiv_2204_07329.thm_inv_of_alpha`:
  Worst-case CVaR positive invariance (`Theorem 3.6`, `thm:inv`, and `Remark 3.7`).

## Source correspondence

- Lemma 3.2 (`root2.tex:301-336`, `lem:stability`): `lem_stability`.
- Theorem 3.4 (`root2.tex:352-377`, `thm:uub`): `thm_uub`.
- Theorem 3.6 (`root2.tex:389-443`, `thm:inv`): `thm_inv`.
- Remark 3.7 (`root2.tex:446-453`): `thm_inv_of_alpha`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

open MeasureTheory Filter
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2204_07329

section Helpers

private theorem toEuclideanLin_coord {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) (i : ι₁) :
    (M.toEuclideanLin x).ofLp i = ∑ j : ι₂, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem continuous_euclidean_norm_sq {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    Continuous (fun x ↦ ‖f x‖ ^ 2) := by
  have heq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : Fin n, ((f x).ofLp i) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hsum : ∀ S : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ S, ((f x).ofLp i) ^ 2) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a S ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a S, ((f x).ofLp i) ^ 2) =
            fun x ↦ ((f x).ofLp a) ^ 2 + ∑ i ∈ S, ((f x).ofLp i) ^ 2 := by
          ext x; rw [Finset.sum_insert ha]
        rw [h1]
        exact (((continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp hf)).pow 2).add ih
  exact hsum Finset.univ

private theorem continuous_flattenVec {m n : ℕ} :
    Continuous (@flattenVec m n) := by
  let e_mn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Fin n ↦ ℝ)
  let e_n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have heq : (@flattenVec m n) = fun ξ ↦ e_mn.symm (fun p ↦ e_n (ξ p.1) p.2) := by
    ext ξ p
    simp [e_mn, e_n]
  rw [heq]
  refine e_mn.symm.continuous.comp (continuous_pi fun p ↦ ?_)
  exact (continuous_apply p.2).comp (e_n.continuous.comp (continuous_apply p.1))

private theorem continuous_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous M.toEuclideanLin :=
  M.toEuclideanLin.continuous_of_finiteDimensional

private theorem continuous_toEuclideanLin_prod {m t n : ℕ}
    (M : Matrix (Fin m) (Fin t × Fin n) ℝ) :
    Continuous M.toEuclideanLin :=
  M.toEuclideanLin.continuous_of_finiteDimensional

private theorem spectralNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (A ^ k) ≤ Matrix.spectralNorm A ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Matrix.spectralNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.spectralNorm_mul_le (A ^ k) A).trans
        (mul_le_mul_of_nonneg_right ih (Matrix.spectralNorm_nonneg A))

private theorem integral_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have h : ∀ S : Finset ι, (∫ x, ∑ i ∈ S, f i x ∂μ) = ∑ i ∈ S, ∫ x, f i x ∂μ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        have hintS : Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
          clear ha ih
          induction S using Finset.induction_on with
          | empty => simp
          | @insert b T hb ihT =>
              have heq : (fun x ↦ ∑ i ∈ insert b T, f i x) = fun x ↦ f b x + ∑ i ∈ T, f i x := by
                ext x; rw [Finset.sum_insert hb]
              rw [heq]; exact (hf b).add ihT
        have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
          ext x; rw [Finset.sum_insert ha]
        rw [heq, integral_add (hf a) hintS, Finset.sum_insert ha, ih]
  exact h Finset.univ

private theorem integrable_quad_of_iidAmbiguity {k n_w : ℕ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    {P : Measure (Fin k → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet k Sigmaw) (C : ℝ)
    (f : (Fin k → EuclideanSpace ℝ (Fin n_w)) → ℝ)
    (hf_meas : AEStronglyMeasurable f P)
    (hf_bound : ∀ w : Fin k → EuclideanSpace ℝ (Fin n_w),
      ‖f w‖ ≤ C * (1 + ∑ s : Fin k, ‖w s‖ ^ 2)) :
    Integrable f P := by
  obtain ⟨_, hsq, _, _⟩ := (mem_iidAmbiguitySet_iff).mp hP
  have hsum_int : Integrable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ∑ s : Fin k, ‖w s‖ ^ 2) P := by
    have h : ∀ S : Finset (Fin k), Integrable (fun w ↦ ∑ s ∈ S, ‖w s‖ ^ 2) P := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          have heq : (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦ ∑ s ∈ insert a S, ‖w s‖ ^ 2) =
              fun w ↦ ‖w a‖ ^ 2 + ∑ s ∈ S, ‖w s‖ ^ 2 := by
            ext w; rw [Finset.sum_insert ha]
          rw [heq]; exact (hsq a).add ih
    exact h Finset.univ
  have hdom : Integrable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      C * (1 + ∑ s : Fin k, ‖w s‖ ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add hsum_int).const_mul C
  exact hdom.mono' hf_meas (Filter.Eventually.of_forall hf_bound)

private theorem linStateNoInput_extendFin_castSucc {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {k : ℕ}
    (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) :
    linStateNoInput A E x₀ (extendFin w) (k + 1) =
      A.toEuclideanLin
        (linStateNoInput A E x₀ (extendFin fun s : Fin k ↦ w s.castSucc) k) +
        E.toEuclideanLin (w (Fin.last k)) := by
  rw [linStateNoInput_succ, extendFin_of_lt _ (Nat.lt_succ_self k)]
  have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast]
  refine congrArg (fun z ↦ A.toEuclideanLin z + E.toEuclideanLin (w (Fin.last k))) ?_
  have hprefix : ∀ t : ℕ, t ≤ k →
      linStateNoInput A E x₀ (extendFin w) t =
        linStateNoInput A E x₀ (extendFin fun s : Fin k ↦ w s.castSucc) t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        rw [linStateNoInput_succ, linStateNoInput_succ, ih (Nat.le_of_succ_le ht),
          extendFin_of_lt _ (Nat.lt_of_succ_le ht),
          extendFin_of_lt _ (Nat.lt_of_succ_le (Nat.le_succ_of_le ht))]
        rfl
  exact hprefix k le_rfl

private theorem integrable_blockControllability_norm_sq {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) P := by
  have hcont : Continuous (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) :=
    continuous_euclidean_norm_sq
      ((continuous_toEuclideanLin_prod (blockControllabilityMatrix A E t)).comp
        continuous_flattenVec)
  refine integrable_quad_of_iidAmbiguity hP
    (Matrix.spectralNorm (blockControllabilityMatrix A E t) ^ 2) _
    hcont.aestronglyMeasurable fun w ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hflat_sq : ‖flattenVec w‖ ^ 2 = ∑ s : Fin t, ‖w s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]; simp only [flattenVec_apply]
  have hn := Matrix.norm_toEuclideanLin_le_spectralNorm
    (blockControllabilityMatrix A E t) (flattenVec w)
  calc
    ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2
      ≤ (Matrix.spectralNorm (blockControllabilityMatrix A E t) * ‖flattenVec w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = Matrix.spectralNorm (blockControllabilityMatrix A E t) ^ 2 *
          ∑ s : Fin t, ‖w s‖ ^ 2 := by rw [← hflat_sq]; ring
    _ ≤ Matrix.spectralNorm (blockControllabilityMatrix A E t) ^ 2 *
          (1 + ∑ s : Fin t, ‖w s‖ ^ 2) := by
        nlinarith [sq_nonneg (Matrix.spectralNorm (blockControllabilityMatrix A E t))]

private theorem cvar_blockControllability_le {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    cvar P ε (fun w ↦
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) ≤
      ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace := by
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint := integrable_blockControllability_norm_sq A E hP
  have hobj := cvar_le_obj hint hε 0
  have hmax : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      max (‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 - 0) 0) =
      fun w ↦ ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 := by
    ext w; simp
  rw [hmax, zero_add] at hobj
  have hexp : (∫ w : Fin t → EuclideanSpace ℝ (Fin n_w),
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 ∂P) =
      (((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) *
        (blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t).trace := by
    have hid : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) =
        fun w ↦ ∑ p₁ : Fin t × Fin n_w, ∑ p₂ : Fin t × Fin n_w,
          ((blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t) p₁ p₂ *
            ((w p₁.1).ofLp p₁.2 * (w p₂.1).ofLp p₂.2) := by
      ext w
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, toEuclideanLin_coord, flattenVec_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hid]
    obtain ⟨_, hsqP, _, hcovP⟩ := (mem_iidAmbiguitySet_iff).mp hP
    have hprodP : ∀ p₁ p₂ : Fin t × Fin n_w,
        Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
          (w p₁.1).ofLp p₁.2 * (w p₂.1).ofLp p₂.2) P := by
      intro p₁ p₂
      have hdom : ∀ w : Fin t → EuclideanSpace ℝ (Fin n_w),
          ‖(w p₁.1).ofLp p₁.2 * (w p₂.1).ofLp p₂.2‖ ≤ ‖w p₁.1‖ ^ 2 + ‖w p₂.1‖ ^ 2 := by
        intro w
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |(w p₁.1).ofLp p₁.2| ≤ ‖w p₁.1‖ := PiLp.norm_apply_le (w p₁.1) p₁.2
        have h2 : |(w p₂.1).ofLp p₂.2| ≤ ‖w p₂.1‖ := PiLp.norm_apply_le (w p₂.1) p₂.2
        have hmul_le : |(w p₁.1).ofLp p₁.2| * |(w p₂.1).ofLp p₂.2| ≤ ‖w p₁.1‖ * ‖w p₂.1‖ :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        nlinarith [sq_nonneg (‖w p₁.1‖ - ‖w p₂.1‖)]
      refine ((hsqP p₁.1).add (hsqP p₂.1)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall hdom)
    rw [integral_sum_univ fun p₁ ↦
      integrable_quad_of_iidAmbiguity hP (∑ p₂ : Fin t × Fin n_w,
        |((blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t) p₁ p₂| * 2)
        _ (Continuous.aestronglyMeasurable (by fun_prop)) fun w ↦ ?_]
    · have hinner : ∀ p₁ : Fin t × Fin n_w,
          (∫ w : Fin t → EuclideanSpace ℝ (Fin n_w),
            ∑ p₂ : Fin t × Fin n_w,
              ((blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t) p₁ p₂ *
                ((w p₁.1).ofLp p₁.2 * (w p₂.1).ofLp p₂.2) ∂P) =
          ∑ p₂ : Fin t × Fin n_w,
            ((blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t) p₁ p₂ *
              (((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) p₁ p₂) := by
        intro p₁
        rw [integral_sum_univ fun p₂ ↦ (hprodP p₁ p₂).const_mul _]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [integral_const_mul, hcovP p₁.1 p₂.1 p₁.2 p₂.2]
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_congr rfl fun p₁ _ ↦ hinner p₁]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p₂ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |(w p₁.1).ofLp p₁.2| ≤ ‖w p₁.1‖ := PiLp.norm_apply_le (w p₁.1) p₁.2
      have h2 : |(w p₂.1).ofLp p₂.2| ≤ ‖w p₂.1‖ := PiLp.norm_apply_le (w p₂.1) p₂.2
      have hmul_le : |(w p₁.1).ofLp p₁.2| * |(w p₂.1).ofLp p₂.2| ≤ ‖w p₁.1‖ ^ 2 + ‖w p₂.1‖ ^ 2 := by
        have hm := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        nlinarith [sq_nonneg (‖w p₁.1‖ - ‖w p₂.1‖)]
      have hs1 : ‖w p₁.1‖ ^ 2 ≤ ∑ s : Fin t, ‖w s‖ ^ 2 :=
        Finset.single_le_sum (f := fun s : Fin t ↦ ‖w s‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p₁.1)
      have hs2 : ‖w p₂.1‖ ^ 2 ≤ ∑ s : Fin t, ‖w s‖ ^ 2 :=
        Finset.single_le_sum (f := fun s : Fin t ↦ ‖w s‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p₂.1)
      have hbound_p : |(w p₁.1).ofLp p₁.2| * |(w p₂.1).ofLp p₂.2| ≤
          2 * (1 + ∑ s : Fin t, ‖w s‖ ^ 2) := by linarith
      nlinarith [abs_nonneg (((blockControllabilityMatrix A E t)ᵀ *
        blockControllabilityMatrix A E t) p₁ p₂)]
  rw [hexp] at hobj
  have hle_tr := trace_kronecker_blockControllability_le_lyapunov A E hSigma hA t
  exact hobj.trans (mul_le_mul_of_nonneg_left hle_tr (inv_nonneg.mpr hε.1.le))

private theorem integrable_linStateNoInput_norm_sq {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n_x))
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) P := by
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_H := integrable_blockControllability_norm_sq A E hP
  have hmeas_lhs : AEStronglyMeasurable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) P := by
    have heq : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) =
        fun w ↦ ‖(A ^ t).toEuclideanLin x₀ +
          (blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 := by
      ext w; rw [linStateNoInput_extendFin_eq]
    rw [heq]
    exact (continuous_euclidean_norm_sq (continuous_const.add
      ((continuous_toEuclideanLin_prod (blockControllabilityMatrix A E t)).comp
        continuous_flattenVec))).aestronglyMeasurable
  refine ((integrable_const (2 * ‖(A ^ t).toEuclideanLin x₀‖ ^ 2)).add
    (hint_H.const_mul 2)).mono' hmeas_lhs (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), linStateNoInput_extendFin_eq]
  have hsp := norm_add_sq_le_of_pos ((A ^ t).toEuclideanLin x₀)
    ((blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)) zero_lt_one
  have h1 : (1 : ℝ) + 1⁻¹ ^ 2 = 2 := by norm_num
  have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h1, h2] at hsp
  dsimp only [Pi.add_apply]
  linarith

private theorem cvar_linStateNoInput_quad_le {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) (x₀ : EuclideanSpace ℝ (Fin n_x))
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    cvar P ε (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) ≤
      (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
        (1 + α⁻¹ ^ 2) * (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace) := by
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_H := integrable_blockControllability_norm_sq A E hP
  have hint_lhs := integrable_linStateNoInput_norm_sq A E x₀ hP
  have hpoint : ∀ w : Fin t → EuclideanSpace ℝ (Fin n_w),
      ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2 ≤
        (1 + α⁻¹ ^ 2) *
          ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 +
          (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 := by
    intro w
    rw [linStateNoInput_extendFin_eq]
    have hsp := norm_add_sq_le_of_pos ((A ^ t).toEuclideanLin x₀)
      ((blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)) hα
    have hAtx : ‖(A ^ t).toEuclideanLin x₀‖ ^ 2 ≤
        (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 := by
      have hn := (Matrix.norm_toEuclideanLin_le_spectralNorm (A ^ t) x₀).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_pow_le A t) (norm_nonneg x₀))
      calc
        ‖(A ^ t).toEuclideanLin x₀‖ ^ 2 ≤ (Matrix.spectralNorm A ^ t * ‖x₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
    nlinarith
  have hint_rhs : Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      (1 + α⁻¹ ^ 2) *
        ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 +
        (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2) P :=
    (hint_H.const_mul _).add (integrable_const _)
  have hmon := cvar_monotone hint_lhs hint_rhs hε (Filter.Eventually.of_forall hpoint)
  have hadd := cvar_add_const (hint_H.const_mul (1 + α⁻¹ ^ 2)) hε
    ((1 + α ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2)
  have hsmul := cvar_smul_nonneg hint_H hε (by positivity : 0 ≤ 1 + α⁻¹ ^ 2)
  have hH_le := cvar_blockControllability_le A E hSigma hA hε hP
  nlinarith

private theorem bddAbove_cvar_linStateNoInput {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    BddAbove ((fun Q ↦ cvar Q ε
      (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2)) ''
      IidAmbiguitySet t Sigmaw) := by
  refine ⟨(1 + (1 : ℝ) ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
    (1 + (1 : ℝ)⁻¹ ^ 2) * (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace), ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact cvar_linStateNoInput_quad_le A E hSigma hA hε zero_lt_one x₀ hQ

private theorem worstCaseCVaR_noInput_quad_bound {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℕ) :
    worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
      (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2) ≤
      (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
        (1 + α⁻¹ ^ 2) * (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace) :=
  worstCaseCVaR_le (iidAmbiguitySet_nonempty (m := t) hSigma) ε _ fun _ hP ↦
    cvar_linStateNoInput_quad_le A E hSigma hA hε hα x₀ hP

private theorem thm_inv_step {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {c₁ c₂ r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hstep_pt : ∀ (x : EuclideanSpace ℝ (Fin n_x)) (w : EuclideanSpace ℝ (Fin n_w)),
      ‖A.toEuclideanLin x + E.toEuclideanLin w‖ ^ 2 ≤ c₁ * ‖x‖ ^ 2 + c₂ * ‖E.toEuclideanLin w‖ ^ 2)
    (hstep_coeff : c₁ * r ^ 2 + c₂ * (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) ≤ r ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (k : ℕ)
    (ih : worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
      (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) k‖ ^ 2) ≤ r ^ 2) :
    worstCaseCVaR (IidAmbiguitySet (k + 1) Sigmaw) ε
      (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) (k + 1)‖ ^ 2) ≤ r ^ 2 := by
  have hne := iidAmbiguitySet_nonempty (m := k + 1) hSigma.posSemidef
  refine worstCaseCVaR_le hne ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  let π_init : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) →
      (Fin k → EuclideanSpace ℝ (Fin n_w)) := fun w s ↦ w s.castSucc
  let π_last : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) →
      EuclideanSpace ℝ (Fin n_w) := fun w ↦ w (Fin.last k)
  have hcont_pi : Continuous π_init :=
    continuous_pi fun s : Fin k ↦ continuous_apply s.castSucc
  have hmeas_init : Measurable π_init := hcont_pi.measurable
  have hmeas_last : Measurable π_last := measurable_pi_apply (Fin.last k)
  have hP_init : P.map π_init ∈ IidAmbiguitySet k Sigmaw := map_init_mem_iidAmbiguitySet hP
  have hP_last : P.map π_last ∈ MomentAmbiguitySet 0 Sigmaw :=
    map_last_mem_momentAmbiguitySet hP
  have : IsProbabilityMeasure (P.map π_init) := (mem_iidAmbiguitySet_iff.mp hP_init).1
  have : IsProbabilityMeasure (P.map π_last) := (mem_momentAmbiguitySet_iff.mp hP_last).1
  let L1 : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) → ℝ :=
    fun w ↦ c₁ * ‖linStateNoInput A E x₀ (extendFin (π_init w)) k‖ ^ 2
  let L2 : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) → ℝ :=
    fun w ↦ c₂ * ‖E.toEuclideanLin (π_last w)‖ ^ 2
  have hpoint : ∀ w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w),
      ‖linStateNoInput A E x₀ (extendFin w) (k + 1)‖ ^ 2 ≤ L1 w + L2 w := by
    intro w
    rw [linStateNoInput_extendFin_castSucc]
    exact hstep_pt _ _
  have hcont_k : Continuous (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateNoInput A E x₀ (extendFin w') k‖ ^ 2) := by
    have heq : (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
        ‖linStateNoInput A E x₀ (extendFin w') k‖ ^ 2) =
        fun w' ↦ ‖(A ^ k).toEuclideanLin x₀ +
          (blockControllabilityMatrix A E k).toEuclideanLin
            (flattenVec w')‖ ^ 2 := by
      ext w'; rw [linStateNoInput_extendFin_eq]
    rw [heq]
    exact continuous_euclidean_norm_sq (continuous_const.add
      ((continuous_toEuclideanLin_prod (blockControllabilityMatrix A E k)).comp
        continuous_flattenVec))
  have hint_init_map := integrable_linStateNoInput_norm_sq A E x₀ hP_init
  have hint_L1_base : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateNoInput A E x₀ (extendFin (π_init w)) k‖ ^ 2) P :=
    (integrable_map_measure hcont_k.aestronglyMeasurable
      hmeas_init.aemeasurable).mp hint_init_map
  have hcont_E : Continuous (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦ ‖E.toEuclideanLin ξ‖ ^ 2) :=
    continuous_euclidean_norm_sq (continuous_toEuclideanLin E)
  have hint_last_map : Integrable (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
      ‖E.toEuclideanLin ξ‖ ^ 2) (P.map π_last) := by
    have h := integrable_quadratic_loss_of_mem_momentAmbiguitySet hP_last E 0 0
    simpa only [add_zero] using h
  have hint_L2_base : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖E.toEuclideanLin (π_last w)‖ ^ 2) P :=
    (integrable_map_measure hcont_E.aestronglyMeasurable
      hmeas_last.aemeasurable).mp hint_last_map
  have hint_L1 : Integrable L1 P := hint_L1_base.const_mul _
  have hint_L2 : Integrable L2 P := hint_L2_base.const_mul _
  have hint_lhs := integrable_linStateNoInput_norm_sq A E x₀ hP
  have hmon := cvar_monotone hint_lhs (hint_L1.add hint_L2) hε
    (Filter.Eventually.of_forall hpoint)
  have hsub := cvar_subadditive hint_L1 hint_L2 hε
  have hsmul1 := cvar_smul_nonneg hint_L1_base hε hc₁
  have hsmul2 := cvar_smul_nonneg hint_L2_base hε hc₂
  have hcvar1 : cvar P ε (fun w ↦
      ‖linStateNoInput A E x₀ (extendFin (π_init w)) k‖ ^ 2) ≤ r ^ 2 := by
    have hmap := cvar_map hmeas_init hint_init_map ε
    have hle := le_worstCaseCVaR hP_init ε
      (fun w' ↦ ‖linStateNoInput A E x₀ (extendFin w') k‖ ^ 2)
      (bddAbove_cvar_linStateNoInput A E hSigma.posSemidef hA hε x₀)
    change cvar P ε
      ((fun w' ↦ ‖linStateNoInput A E x₀ (extendFin w') k‖ ^ 2) ∘ π_init) ≤ r ^ 2
    rw [← hmap]
    linarith
  have hcvar2 : cvar P ε (fun w ↦ ‖E.toEuclideanLin (π_last w)‖ ^ 2) ≤
      ε⁻¹ * (Sigmaw * Eᵀ * E).trace := by
    have hmap := cvar_map hmeas_last hint_last_map ε
    have hbdd_0 : BddAbove
        ((fun Q ↦ cvar Q ε (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖E.toEuclideanLin ξ‖ ^ 2)) '' MomentAmbiguitySet 0 Sigmaw) := by
      refine ⟨ε⁻¹ * (Sigmaw * Eᵀ * E).trace, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintQ
      have hobj := cvar_le_obj hintQ hε 0
      have hmax : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          max (‖E.toEuclideanLin ξ‖ ^ 2 - 0) 0) =
          fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
        ext ξ; simp
      rw [hmax, zero_add] at hobj
      have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexp
      rw [hexp] at hobj
      exact hobj
    have hle := le_worstCaseCVaR hP_last ε
      (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦ ‖E.toEuclideanLin ξ‖ ^ 2) hbdd_0
    rw [worstCaseCVaR_zero_mean_quadratic_eq hSigma.posSemidef hε E] at hle
    change cvar P ε ((fun ξ : EuclideanSpace ℝ (Fin n_w) ↦ ‖E.toEuclideanLin ξ‖ ^ 2) ∘ π_last) ≤
      ε⁻¹ * (Sigmaw * Eᵀ * E).trace
    rw [← hmap]
    exact hle
  have hmul1 := mul_le_mul_of_nonneg_left hcvar1 hc₁
  have hmul2 := mul_le_mul_of_nonneg_left hcvar2 hc₂
  change (cvar P ε fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) (k + 1)‖ ^ 2) ≤
    cvar P ε (fun ω ↦ L1 ω + L2 ω) at hmon
  dsimp [L1, L2] at hmon hsub
  linarith

private theorem thm_inv_core {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {c₁ c₂ r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hstep_pt : ∀ (x : EuclideanSpace ℝ (Fin n_x)) (w : EuclideanSpace ℝ (Fin n_w)),
      ‖A.toEuclideanLin x + E.toEuclideanLin w‖ ^ 2 ≤ c₁ * ‖x‖ ^ 2 + c₂ * ‖E.toEuclideanLin w‖ ^ 2)
    (hstep_coeff : c₁ * r ^ 2 + c₂ * (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) ≤ r ^ 2) :
    IsCVaRPosInvariant A E Sigmaw ε (fun x ↦ ‖x‖ ^ 2 - r ^ 2) := by
  rw [IsCVaRPosInvariant_def]
  intro x₀ hx₀
  have hinv_all : ∀ k : ℕ,
      worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
        (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) k‖ ^ 2) ≤ r ^ 2 := by
    intro k
    induction k with
    | zero =>
        have hne0 := iidAmbiguitySet_nonempty (m := 0) hSigma.posSemidef
        refine worstCaseCVaR_le hne0 ε _ fun P hP ↦ ?_
        have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
        have hconst : (fun w : Fin 0 → EuclideanSpace ℝ (Fin n_w) ↦
            ‖linStateNoInput A E x₀ (extendFin w) 0‖ ^ 2) = fun _ ↦ ‖x₀‖ ^ 2 := by
          ext w; simp
        rw [hconst, cvar_const P hε]
        linarith
    | succ k ih =>
        exact thm_inv_step A E hSigma hA hε hc₁ hc₂ hstep_pt hstep_coeff x₀ k ih
  intro k hk
  have hne := iidAmbiguitySet_nonempty (m := k) hSigma.posSemidef
  refine worstCaseCVaR_le hne ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_P := integrable_linStateNoInput_norm_sq A E x₀ hP
  have hfn : (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateNoInput A E x₀ (extendFin w) k‖ ^ 2 - r ^ 2) =
      fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) k‖ ^ 2 + (-r ^ 2) := by
    ext w; ring
  rw [hfn, cvar_add_const hint_P hε (-r ^ 2)]
  have hle_P := le_worstCaseCVaR hP ε
    (fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) k‖ ^ 2)
    (bddAbove_cvar_linStateNoInput A E hSigma.posSemidef hA hε x₀)
  linarith [hinv_all k]

end Helpers

public section

/-! ### Practical Stability, Ultimate Boundedness, and Positive Invariance (`Section III`) -/

/-- **Lemma 3.2 (`lem:stability`)**: If `\|A\| < 1` and `(A, E)` is reachable (with
`\Sigma_w \succ 0`), then the input-free linear stochastic system `x_{t+1} = A x_t + E w_t` is
practically asymptotically worst-case CVaR stable. -/
theorem lem_stability {n_x n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {E : Matrix (Fin n_x) (Fin n_w) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsPracticalCVaRStable A E Sigmaw ε := by
  rw [IsPracticalCVaRStable_def]
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  have hP_tr_nonneg : 0 ≤ (discreteLyapunovSeries A E Sigmaw).trace :=
    hP_pos.posSemidef.trace_nonneg
  let ρ : ℝ := (Matrix.spectralNorm A ^ 2 + 1) / 2
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hAsq_lt : Matrix.spectralNorm A ^ 2 < 1 := by nlinarith
  have hAsq_le_ρ : Matrix.spectralNorm A ^ 2 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith
  let c_exp : ℝ := -Real.log ρ
  have hc_exp_pos : 0 < c_exp := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt_one)
  let β : ℝ → ℝ → ℝ := fun s t ↦ 2 * s * Real.exp (-c_exp * t)
  let c : ℝ := 2 * (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace)
  refine ⟨β, c, ODE.isClassKL_mul_exp (by norm_num) hc_exp_pos, ?_, ?_⟩
  · dsimp [c]
    have hε_inv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.1.le
    positivity
  · intro x₀ t
    have hb := worstCaseCVaR_noInput_quad_bound A E hSigma.posSemidef hA hε zero_lt_one x₀ t
    have h1 : (1 + (1 : ℝ) ^ 2) = 2 := by norm_num
    have h2 : (1 + (1 : ℝ)⁻¹ ^ 2) = 2 := by norm_num
    rw [h1, h2] at hb
    have hρ_pow : (Matrix.spectralNorm A ^ 2) ^ t ≤ Real.exp (-c_exp * (t : ℝ)) := by
      have hpow1 : (Matrix.spectralNorm A ^ 2) ^ t ≤ ρ ^ t :=
        pow_le_pow_left₀ (sq_nonneg _) hAsq_le_ρ t
      have hpow2 : ρ ^ t = Real.exp (-c_exp * (t : ℝ)) := by
        rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]
        dsimp [c_exp]
        ring_nf
      linarith
    have hβ_ge : 2 * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 ≤ β (‖x₀‖ ^ 2) t := by
      dsimp [β]
      nlinarith [sq_nonneg ‖x₀‖]
    dsimp [c]
    linarith

/-- **Theorem 3.4 (`thm:uub`)**: For `\|A\| < 1` and `(A, E)` reachable (with `\Sigma_w \succ 0`),
any ball `\{x \in \mathbb{R}^{n_x} : \|x\|^2 - r^2 \leq 0\}` with
`r^2 > \varepsilon^{-1}\mathrm{Tr}(P)` is a worst-case CVaR ultimate bound for the input-free
system `x_{t+1} = A x_t + E w_t`. -/
theorem thm_uub {n_x n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {E : Matrix (Fin n_x) (Fin n_w) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r)
    (hr_bound : ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace < r ^ 2) :
    IsCVaRUltimateBound A E Sigmaw ε (fun x ↦ ‖x‖ ^ 2 - r ^ 2) := by
  rw [IsCVaRUltimateBound_def]
  have hr_pos : 0 < r := hr
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  set trTerm : ℝ := ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace
  have htr_nonneg : 0 ≤ trTerm :=
    mul_nonneg (inv_nonneg.mpr hε.1.le) hP_pos.posSemidef.trace_nonneg
  have hgap : 0 < r ^ 2 - trTerm := sub_pos.mpr hr_bound
  set α : ℝ := Real.sqrt (2 * trTerm / (r ^ 2 - trTerm) + 1)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 2 * trTerm / (r ^ 2 - trTerm) + 1 := Real.sq_sqrt (by positivity)
  have hα_den : 0 < 2 * trTerm / (r ^ 2 - trTerm) + 1 := by positivity
  have hα_inv_tr : α⁻¹ ^ 2 * trTerm ≤ (r ^ 2 - trTerm) / 2 := by
    rw [inv_pow, hα_sq, ← div_eq_inv_mul, div_le_iff₀ hα_den]
    have hmul : 2 * trTerm / (r ^ 2 - trTerm) * ((r ^ 2 - trTerm) / 2) = trTerm := by
      field_simp
    nlinarith
  set δ : ℝ := r ^ 2 - (1 + α⁻¹ ^ 2) * trTerm
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hAsq_lt : Matrix.spectralNorm A ^ 2 < 1 := by nlinarith
  intro x₀
  have hne := fun t : ℕ ↦ iidAmbiguitySet_nonempty (m := t) hSigma.posSemidef
  have htend : Tendsto (fun t : ℕ ↦ (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℕ ↦ (Matrix.spectralNorm A ^ 2) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hAsq_lt
    have h1 := (h0.const_mul (1 + α ^ 2)).mul_const (‖x₀‖ ^ 2)
    simpa [mul_assoc] using h1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend δ hδ_pos
  refine ⟨N + 1, Nat.succ_pos N, fun t ht ↦ ?_⟩
  have hdist := hN t (Nat.le_of_succ_le ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  refine worstCaseCVaR_le (hne t) ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_P := integrable_linStateNoInput_norm_sq A E x₀ hP
  have hfn : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2 - r ^ 2) =
      fun w ↦ ‖linStateNoInput A E x₀ (extendFin w) t‖ ^ 2 + (-r ^ 2) := by
    ext w; ring
  rw [hfn, cvar_add_const hint_P hε (-r ^ 2)]
  have hquad_P := cvar_linStateNoInput_quad_le A E hSigma.posSemidef hA hε hα_pos x₀ hP
  dsimp [δ, trTerm] at hdist hquad_P
  linarith

/-- **Theorem 3.6 (`thm:inv`)**: For `\|A\| < 1` and `(A, E)` reachable (with `\Sigma_w \succ 0`),
any ball `\{x \in \mathbb{R}^{n_x} : \|x\|^2 - r^2 \leq 0\}` satisfying
`r^2 \geq (\varepsilon (1 - \|A\|)^2)^{-1} \mathrm{Tr}(\Sigma_w E^\top E)` is a worst-case CVaR
positively invariant set for the input-free system `x_{t+1} = A x_t + E w_t`. -/
theorem thm_inv {n_x n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {E : Matrix (Fin n_x) (Fin n_w) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r)
    (hr_bound : (ε * (1 - Matrix.spectralNorm A) ^ 2)⁻¹ * (Sigmaw * Eᵀ * E).trace ≤ r ^ 2) :
    IsCVaRPosInvariant A E Sigmaw ε (fun x ↦ ‖x‖ ^ 2 - r ^ 2) := by
  have hr_pos : 0 < r := hr
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  have h1mA_pos : 0 < 1 - Matrix.spectralNorm A := sub_pos.mpr hA
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hstep_tr : (1 - Matrix.spectralNorm A)⁻¹ * (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) ≤
      (1 - Matrix.spectralNorm A) * r ^ 2 := by
    have hmul : (1 - Matrix.spectralNorm A)⁻¹ * (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) =
        (1 - Matrix.spectralNorm A) *
          ((ε * (1 - Matrix.spectralNorm A) ^ 2)⁻¹ * (Sigmaw * Eᵀ * E).trace) := by
      have h1 : 1 - Matrix.spectralNorm A ≠ 0 := h1mA_pos.ne'
      have h2 : ε ≠ 0 := hε.1.ne'
      field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hr_bound h1mA_pos.le
  refine thm_inv_core A E hSigma hA hε hAnn (inv_nonneg.mpr h1mA_pos.le)
    (fun x w ↦ norm_mulVec_add_sq_le A hA x (E.toEuclideanLin w)) ?_
  linarith

/-- **Remark 3.7** (`eq. (19)`, `thm_inv_of_alpha`): General parameterized positive invariance
criterion for any `\alpha > 0` satisfying
`\varepsilon^{-1}\mathrm{Tr}(\Sigma_w E^\top E) \leq \alpha^2 ((1 + \alpha^2)^{-1} - \|A\|^2) r^2`.
Setting `\alpha = \sqrt{(1 - \|A\|)/\|A\|}` recovers Theorem 3.6. -/
theorem thm_inv_of_alpha {n_x n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {E : Matrix (Fin n_x) (Fin n_w) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hr_bound : ε⁻¹ * (Sigmaw * Eᵀ * E).trace ≤
      α ^ 2 * ((1 + α ^ 2)⁻¹ - Matrix.spectralNorm A ^ 2) * r ^ 2) :
    IsCVaRPosInvariant A E Sigmaw ε (fun x ↦ ‖x‖ ^ 2 - r ^ 2) := by
  have hr_pos : 0 < r := hr
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  have h1pα_pos : 0 < 1 + α ^ 2 := by positivity
  have h1pαinv_pos : 0 < 1 + α⁻¹ ^ 2 := by positivity
  have hcoeff_sum :
      (1 + α ^ 2) * Matrix.spectralNorm A ^ 2 * r ^ 2 +
        (1 + α⁻¹ ^ 2) * (α ^ 2 * ((1 + α ^ 2)⁻¹ - Matrix.spectralNorm A ^ 2) * r ^ 2) = r ^ 2 := by
    rw [inv_pow]
    have hα_ne : α ≠ 0 := hα.ne'
    have h1pα_ne : 1 + α ^ 2 ≠ 0 := h1pα_pos.ne'
    field_simp
    ring
  refine thm_inv_core A E hSigma hA hε
    (c₁ := (1 + α ^ 2) * Matrix.spectralNorm A ^ 2)
    (mul_nonneg h1pα_pos.le (sq_nonneg _)) h1pαinv_pos.le (fun x w ↦ ?_) ?_
  · have hsp := norm_add_sq_le_of_pos (A.toEuclideanLin x) (E.toEuclideanLin w) hα
    have hAx : ‖A.toEuclideanLin x‖ ^ 2 ≤ Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2 := by
      have hn := Matrix.norm_toEuclideanLin_le_spectralNorm A x
      calc
        ‖A.toEuclideanLin x‖ ^ 2 ≤ (Matrix.spectralNorm A * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2 := by ring
    calc
      ‖A.toEuclideanLin x + E.toEuclideanLin w‖ ^ 2
        ≤ (1 + α ^ 2) * ‖A.toEuclideanLin x‖ ^ 2 + (1 + α⁻¹ ^ 2) * ‖E.toEuclideanLin w‖ ^ 2 := hsp
      _ ≤ (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2) +
            (1 + α⁻¹ ^ 2) * ‖E.toEuclideanLin w‖ ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left hAx h1pα_pos.le) _
      _ = ((1 + α ^ 2) * Matrix.spectralNorm A ^ 2) * ‖x‖ ^ 2 +
            (1 + α⁻¹ ^ 2) * ‖E.toEuclideanLin w‖ ^ 2 := by ring
  · have hmul := mul_le_mul_of_nonneg_left hr_bound h1pαinv_pos.le
    calc
      ((1 + α ^ 2) * Matrix.spectralNorm A ^ 2) * r ^ 2 +
          (1 + α⁻¹ ^ 2) * (ε⁻¹ * (Sigmaw * Eᵀ * E).trace)
        ≤ ((1 + α ^ 2) * Matrix.spectralNorm A ^ 2) * r ^ 2 +
            (1 + α⁻¹ ^ 2) * (α ^ 2 * ((1 + α ^ 2)⁻¹ - Matrix.spectralNorm A ^ 2) * r ^ 2) :=
          add_le_add_right hmul _
      _ = r ^ 2 := hcoeff_sum

end

end Papers.arxiv_2204_07329
