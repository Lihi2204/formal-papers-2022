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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear Stochastic Systems with Bounded Inputs: ISS, Ultimate Boundedness, and Invariance

Formalization of Section IV (`eq. (20)–(30)`, `Lemma 4.2`, `Theorem 4.4`, and `Theorem 4.6`) of
Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and Positive Invariance"*
(`arXiv:2204.07329v2`).

## Main declarations

- `Papers.arxiv_2204_07329.linStateWithInput_eq`: Closed-form state expansion
  `x_t = F_t x_0 + G_t \bar{v}_t + H_t \bar{w}_t` (`eq. (20)`).
- `Papers.arxiv_2204_07329.norm_blockControllability_input_sq_le`: Input-response bound
  `\|G_t \bar{v}_t\|^2 \leq (\|D\| / (1 - \|A\|))^2 \max_{\tau \in [0, t-1]} \|v_\tau\|^2`
  (`eq. (26)`).
- `Papers.arxiv_2204_07329.lem_io_stability`: Sufficient condition for practical worst-case CVaR
  input-to-state stability (`Lemma 4.2`, `lem:io_stability`).
- `Papers.arxiv_2204_07329.thm_r_uub`: Worst-case CVaR ultimate bound with bounded input
  (`Theorem 4.4`, `thm:r_uub`).
- `Papers.arxiv_2204_07329.thm_r_inv`: Worst-case CVaR robust positively invariant set
  (`Theorem 4.6`, `thm:r_inv`).

## Source correspondence

- Equation `(20)` (`root2.tex:478`): `linStateWithInput_eq`.
- Equation `(26)` (`root2.tex:515-519`): `norm_blockControllability_input_sq_le`.
- Lemma 4.2 (`root2.tex:499-535`, `lem:io_stability`): `lem_io_stability`.
- Theorem 4.4 (`root2.tex:545-579`, `thm:r_uub`): `thm_r_uub`.
- Theorem 4.6 (`root2.tex:591-645`, `thm:r_inv`): `thm_r_inv`.

## Formalization Notes

- In `Lemma 4.2` (`root2.tex:500`), the source paper cites `\eqref{eq:no_control}` instead of
  `\eqref{eq:sys}`; see `README.md#formalization-notes`.
-/

open MeasureTheory Filter
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2204_07329

section Helpers

private theorem toEuclideanLin_coord {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) (i : ι₁) :
    (M.toEuclideanLin x).ofLp i = ∑ j : ι₂, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem toEuclideanLin_mul {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  rw [toEuclideanLin_coord, toEuclideanLin_coord]
  simp only [Matrix.mul_apply, toEuclideanLin_coord, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem toEuclideanLin_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  rw [toEuclideanLin_coord]
  simp [Matrix.one_apply]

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

private theorem blockControllabilityMatrix_toEuclideanLin_succ {n_x n_b : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_b) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_b)) (t : ℕ) :
    (blockControllabilityMatrix A B (t + 1)).toEuclideanLin
        (flattenVec fun s : Fin (t + 1) ↦ u s.1) =
      A.toEuclideanLin
          ((blockControllabilityMatrix A B t).toEuclideanLin
            (flattenVec fun s : Fin t ↦ u s.1)) +
        B.toEuclideanLin (u t) := by
  ext i
  rw [PiLp.add_apply, toEuclideanLin_coord, toEuclideanLin_coord, toEuclideanLin_coord]
  have hpair_rhs :
      (∑ p : Fin (t + 1) × Fin n_b,
        blockControllabilityMatrix A B (t + 1) i p *
          (flattenVec fun s : Fin (t + 1) ↦ u s.1).ofLp p) =
      ∑ s : Fin (t + 1), ∑ j : Fin n_b,
        ((A ^ (t - s.1)) * B) i j * (u s.1).ofLp j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hpair_lhs :
      (∑ r : Fin n_x, A i r *
        (∑ p : Fin t × Fin n_b, blockControllabilityMatrix A B t r p *
          (flattenVec fun s : Fin t ↦ u s.1).ofLp p)) =
      ∑ s : Fin t, ∑ j : Fin n_b,
        ((A ^ (t - s.1)) * B) i j * (u s.1).ofLp j := by
    have hmul_in :
        (∑ r : Fin n_x, A i r *
          (∑ p : Fin t × Fin n_b, blockControllabilityMatrix A B t r p *
            (flattenVec fun s : Fin t ↦ u s.1).ofLp p)) =
        ∑ r : Fin n_x, ∑ p : Fin t × Fin n_b,
          A i r * (blockControllabilityMatrix A B t r p *
            (flattenVec fun s : Fin t ↦ u s.1).ofLp p) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    rw [hmul_in, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : t - s.1 = (t - 1 - s.1) + 1 := by omega
    have hmat : ((A ^ (t - s.1)) * B) i j * (u s.1).ofLp j =
        ∑ r : Fin n_x, A i r * ((A ^ (t - 1 - s.1)) * B) r j * (u s.1).ofLp j := by
      rw [hpow, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_mul (Finset.univ : Finset (Fin n_x)) _ _
    rw [hmat]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [blockControllabilityMatrix_apply, flattenVec_apply]
    ring
  have hexp_inner :
      (∑ j : Fin n_x, A i j *
        ((blockControllabilityMatrix A B t).toEuclideanLin
          (flattenVec fun s : Fin t ↦ u s.1)).ofLp j) =
      ∑ r : Fin n_x, A i r *
        (∑ p : Fin t × Fin n_b, blockControllabilityMatrix A B t r p *
          (flattenVec fun s : Fin t ↦ u s.1).ofLp p) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [toEuclideanLin_coord]
  rw [hexp_inner, hpair_rhs, hpair_lhs, Fin.sum_univ_castSucc]
  simp

private theorem blockControllabilityMatrix_toEuclideanLin_eq_sum {n_x n_b : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_b) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_b)) (t : ℕ) :
    (blockControllabilityMatrix A B t).toEuclideanLin
        (flattenVec fun s : Fin t ↦ u s.1) =
      ∑ s : Fin t, ((A ^ (t - 1 - s.1)) * B).toEuclideanLin (u s.1) := by
  induction t with
  | zero =>
      ext i
      rw [toEuclideanLin_coord]
      simp
  | succ t ih =>
      rw [blockControllabilityMatrix_toEuclideanLin_succ, ih, Fin.sum_univ_castSucc, map_sum]
      simp only [Fin.val_last, add_tsub_cancel_right, tsub_self, pow_zero, Fin.val_castSucc]
      rw [Matrix.one_mul]
      refine congrArg (· + B.toEuclideanLin (u t)) ?_
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpow : t - s.1 = (t - 1 - s.1) + 1 := by omega
      rw [← toEuclideanLin_mul, ← Matrix.mul_assoc, ← pow_succ', ← hpow]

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

private theorem linStateWithInput_extendFin_castSucc {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    {k : ℕ} (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) :
    linStateWithInput A D E x₀ v (extendFin w) (k + 1) =
      A.toEuclideanLin
          (linStateWithInput A D E x₀ v (extendFin fun s : Fin k ↦ w s.castSucc) k) +
        (D.toEuclideanLin (v k) + E.toEuclideanLin (w (Fin.last k))) := by
  rw [linStateWithInput_succ, extendFin_of_lt _ (Nat.lt_succ_self k)]
  have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast]
  have hprefix : ∀ t : ℕ, t ≤ k →
      linStateWithInput A D E x₀ v (extendFin w) t =
        linStateWithInput A D E x₀ v (extendFin fun s : Fin k ↦ w s.castSucc) t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        rw [linStateWithInput_succ, linStateWithInput_succ, ih (Nat.le_of_succ_le ht),
          extendFin_of_lt _ (Nat.lt_of_succ_le ht),
          extendFin_of_lt _ (Nat.lt_of_succ_le (Nat.le_succ_of_le ht))]
        rfl
  rw [hprefix k le_rfl]
  abel

end Helpers

public section

/-! ### 1. State Expansion and Input-Response Bound (`eq. (20), (26)`) -/

/-- **Equation `(20)`**: Closed-form state evolution
`x_t = F_t x_0 + G_t \bar{v}_t + H_t \bar{w}_t` of `x_{t+1} = A x_t + D v_t + E w_t`. -/
theorem linStateWithInput_eq {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    linStateWithInput A D E x₀ v w t =
      (A ^ t).toEuclideanLin x₀ +
        (blockControllabilityMatrix A D t).toEuclideanLin
          (flattenVec fun s : Fin t ↦ v s.1) +
        (blockControllabilityMatrix A E t).toEuclideanLin
          (flattenVec fun s : Fin t ↦ w s.1) := by
  induction t with
  | zero =>
      rw [linStateWithInput_zero, pow_zero, toEuclideanLin_one]
      have hD0 : (blockControllabilityMatrix A D 0).toEuclideanLin
          (flattenVec fun s : Fin 0 ↦ v s.1) = 0 := by
        ext i; rw [toEuclideanLin_coord]; simp
      have hE0 : (blockControllabilityMatrix A E 0).toEuclideanLin
          (flattenVec fun s : Fin 0 ↦ w s.1) = 0 := by
        ext i; rw [toEuclideanLin_coord]; simp
      rw [hD0, hE0, add_zero, add_zero]
  | succ t ih =>
      rw [linStateWithInput_succ, ih, map_add, map_add, ← toEuclideanLin_mul, ← pow_succ',
        blockControllabilityMatrix_toEuclideanLin_succ A D v t,
        blockControllabilityMatrix_toEuclideanLin_succ A E w t]
      abel

/-- Specialized state expansion for `extendFin w` on a finite `t`-step disturbance tuple `w`. -/
theorem linStateWithInput_extendFin_eq {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    {t : ℕ} (w : Fin t → EuclideanSpace ℝ (Fin n_w)) :
    linStateWithInput A D E x₀ v (extendFin w) t =
      (A ^ t).toEuclideanLin x₀ +
        (blockControllabilityMatrix A D t).toEuclideanLin
          (flattenVec fun s : Fin t ↦ v s.1) +
        (blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w) := by
  rw [linStateWithInput_eq]
  have hw : (fun s : Fin t ↦ extendFin w s.1) = w := by
    ext s i
    rw [extendFin_of_lt _ s.2]
  rw [hw]

/-- **Equation `(26)`**: Input-response norm-squared bound
`\|G_t \bar{v}_t\|^2 \leq (\|D\| / (1 - \|A\|))^2 \max_{\tau \in [0, t-1]} \|v_\tau\|^2`
for `\|A\| < 1`. -/
theorem norm_blockControllability_input_sq_le {n_x n_v : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (hA : Matrix.spectralNorm A < 1)
    (v : ℕ → EuclideanSpace ℝ (Fin n_v)) (t : ℕ) :
    ‖(blockControllabilityMatrix A D t).toEuclideanLin
        (flattenVec fun s : Fin t ↦ v s.1)‖ ^ 2 ≤
      (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t := by
  have h1mA_pos : 0 < 1 - Matrix.spectralNorm A := sub_pos.mpr hA
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hDnn : 0 ≤ Matrix.spectralNorm D := Matrix.spectralNorm_nonneg D
  have hmax_nn : 0 ≤ maxInputNormSq v t := by
    rw [maxInputNormSq_def]
    split_ifs with ht
    · exact le_trans (sq_nonneg _)
        (Finset.le_sup' (f := fun τ ↦ ‖v τ‖ ^ 2) (Finset.mem_range.mpr ht))
    · exact le_rfl
  rw [blockControllabilityMatrix_toEuclideanLin_eq_sum]
  have hnorm_le :
      ‖∑ s : Fin t, ((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ ≤
        (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) * Real.sqrt (maxInputNormSq v t) := by
    have hterm : ∀ s : Fin t,
        ‖((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ ≤
          Matrix.spectralNorm A ^ (t - 1 - s.1) *
            (Matrix.spectralNorm D * Real.sqrt (maxInputNormSq v t)) := by
      intro s
      have ht_pos : 0 < t := Nat.zero_lt_of_lt s.2
      have hvs_sq : ‖v s.1‖ ^ 2 ≤ maxInputNormSq v t := by
        simp only [maxInputNormSq_def, ht_pos, ↓reduceDIte]
        exact Finset.le_sup' (f := fun τ ↦ ‖v τ‖ ^ 2) (Finset.mem_range.mpr s.2)
      have hvs : ‖v s.1‖ ≤ Real.sqrt (maxInputNormSq v t) := Real.le_sqrt_of_sq_le hvs_sq
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm ((A ^ (t - 1 - s.1)) * D) (v s.1)
      have h2 := Matrix.spectralNorm_mul_le (A ^ (t - 1 - s.1)) D
      have h3 := spectralNorm_pow_le A (t - 1 - s.1)
      calc
        ‖((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖
          ≤ Matrix.spectralNorm ((A ^ (t - 1 - s.1)) * D) * ‖v s.1‖ := h1
        _ ≤ (Matrix.spectralNorm A ^ (t - 1 - s.1) * Matrix.spectralNorm D) *
              Real.sqrt (maxInputNormSq v t) :=
            mul_le_mul (h2.trans (mul_le_mul h3 le_rfl hDnn (pow_nonneg hAnn _))) hvs
              (norm_nonneg _) (mul_nonneg (pow_nonneg hAnn _) hDnn)
        _ = Matrix.spectralNorm A ^ (t - 1 - s.1) *
              (Matrix.spectralNorm D * Real.sqrt (maxInputNormSq v t)) := by ring
    have hsum_le :
        (∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1)) ≤ (1 - Matrix.spectralNorm A)⁻¹ := by
      have hrev : (∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1)) =
          ∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k := by
        rw [← Fin.sum_univ_eq_sum_range]
        have hcomp := Equiv.sum_comp (e := Fin.revPerm)
          (g := fun s : Fin t ↦ Matrix.spectralNorm A ^ s.1)
        have hval : ∀ s : Fin t, (Fin.revPerm s).1 = t - 1 - s.1 := fun s ↦ by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        have hcomp' : (∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1)) =
            ∑ s : Fin t, Matrix.spectralNorm A ^ (Fin.revPerm s).1 :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hval s]
        exact hcomp'.trans hcomp
      rw [hrev, ← one_div, le_div_iff₀ h1mA_pos]
      have hgeom : (1 - Matrix.spectralNorm A) *
          (∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k) = 1 - Matrix.spectralNorm A ^ t :=
        mul_neg_geom_sum (Matrix.spectralNorm A) t
      have hpow_nn : 0 ≤ Matrix.spectralNorm A ^ t := pow_nonneg hAnn t
      linarith
    calc
      ‖∑ s : Fin t, ((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖
        ≤ ∑ s : Fin t, ‖((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1) *
            (Matrix.spectralNorm D * Real.sqrt (maxInputNormSq v t)) :=
          Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1)) *
            (Matrix.spectralNorm D * Real.sqrt (maxInputNormSq v t)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - Matrix.spectralNorm A)⁻¹ *
            (Matrix.spectralNorm D * Real.sqrt (maxInputNormSq v t)) :=
          mul_le_mul_of_nonneg_right hsum_le (mul_nonneg hDnn (Real.sqrt_nonneg _))
      _ = (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) *
            Real.sqrt (maxInputNormSq v t) := by
          rw [div_eq_inv_mul]; ring
  calc
    ‖∑ s : Fin t, ((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ ^ 2
      ≤ ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) *
          Real.sqrt (maxInputNormSq v t)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 *
          Real.sqrt (maxInputNormSq v t) ^ 2 := by ring
    _ = (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t := by
        rw [Real.sq_sqrt hmax_nn]

/-- Uniform input-bound corollary of `norm_blockControllability_input_sq_le` when
`\|v_\tau\| \leq d` for all `\tau`. -/
theorem norm_blockControllability_input_sq_le_of_bound {n_x n_v : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (hA : Matrix.spectralNorm A < 1) {d : ℝ} (hd : 0 ≤ d)
    {v : ℕ → EuclideanSpace ℝ (Fin n_v)} (hv : ∀ τ : ℕ, ‖v τ‖ ≤ d) (t : ℕ) :
    ‖(blockControllabilityMatrix A D t).toEuclideanLin
        (flattenVec fun s : Fin t ↦ v s.1)‖ ^ 2 ≤
      (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * d ^ 2 := by
  have hd_nn : 0 ≤ d := hd
  have hmax_le : maxInputNormSq v t ≤ d ^ 2 := by
    rw [maxInputNormSq_def]
    split_ifs with ht
    · refine Finset.sup'_le _ _ fun τ _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hv τ) 2
    · exact sq_nonneg d
  exact (norm_blockControllability_input_sq_le A D hA v t).trans
    (mul_le_mul_of_nonneg_left hmax_le (sq_nonneg _))

/-- Sharp finite-horizon geometric input-response bound: when `\|A\| < 1`, `\|v_\tau\| \leq d`,
and `\|D\| d \leq (1 - \|A\|) \Delta`,
`\|G_t \bar{v}_t\|^2 \leq (1 - \|A\|^t)^2 \Delta^2`. -/
theorem norm_blockControllability_input_sq_le_geom {n_x n_v : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (hA : Matrix.spectralNorm A < 1) {d Δ : ℝ}
    (hd_bound : Matrix.spectralNorm D * d ≤ (1 - Matrix.spectralNorm A) * Δ)
    {v : ℕ → EuclideanSpace ℝ (Fin n_v)} (hv : ∀ τ : ℕ, ‖v τ‖ ≤ d) (t : ℕ) :
    ‖(blockControllabilityMatrix A D t).toEuclideanLin
        (flattenVec fun s : Fin t ↦ v s.1)‖ ^ 2 ≤
      (1 - Matrix.spectralNorm A ^ t) ^ 2 * Δ ^ 2 := by
  have _ := hA
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hDnn : 0 ≤ Matrix.spectralNorm D := Matrix.spectralNorm_nonneg D
  rw [blockControllabilityMatrix_toEuclideanLin_eq_sum]
  have hterm : ∀ s : Fin t,
      ‖((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ ≤
        Matrix.spectralNorm A ^ (t - 1 - s.1) * (Matrix.spectralNorm D * d) := by
    intro s
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm ((A ^ (t - 1 - s.1)) * D) (v s.1)
    have h2 := Matrix.spectralNorm_mul_le (A ^ (t - 1 - s.1)) D
    have h3 := spectralNorm_pow_le A (t - 1 - s.1)
    calc
      ‖((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖
        ≤ Matrix.spectralNorm ((A ^ (t - 1 - s.1)) * D) * ‖v s.1‖ := h1
      _ ≤ (Matrix.spectralNorm A ^ (t - 1 - s.1) * Matrix.spectralNorm D) * d :=
          mul_le_mul (h2.trans (mul_le_mul h3 le_rfl hDnn (pow_nonneg hAnn _))) (hv s.1)
            (norm_nonneg _) (mul_nonneg (pow_nonneg hAnn _) hDnn)
      _ = Matrix.spectralNorm A ^ (t - 1 - s.1) * (Matrix.spectralNorm D * d) := by ring
  have hrev : (∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1)) =
      ∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcomp := Equiv.sum_comp (e := Fin.revPerm)
      (g := fun s : Fin t ↦ Matrix.spectralNorm A ^ s.1)
    have hval : ∀ s : Fin t, (Fin.revPerm s).1 = t - 1 - s.1 := fun s ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    exact (Finset.sum_congr rfl fun s _ ↦ by rw [hval s]).trans hcomp
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hAnn k
  have hgeom : (1 - Matrix.spectralNorm A) *
      (∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k) = 1 - Matrix.spectralNorm A ^ t :=
    mul_neg_geom_sum (Matrix.spectralNorm A) t
  have hnorm_le : ‖∑ s : Fin t, ((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ ≤
      (1 - Matrix.spectralNorm A ^ t) * Δ := by
    calc
      ‖∑ s : Fin t, ((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖
        ≤ ∑ s : Fin t, ‖((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ := norm_sum_le _ _
      _ ≤ ∑ s : Fin t, Matrix.spectralNorm A ^ (t - 1 - s.1) * (Matrix.spectralNorm D * d) :=
          Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k) * (Matrix.spectralNorm D * d) := by
          rw [← Finset.sum_mul, hrev]
      _ ≤ (∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k) *
            ((1 - Matrix.spectralNorm A) * Δ) :=
          mul_le_mul_of_nonneg_left hd_bound hsum_nn
      _ = ((1 - Matrix.spectralNorm A) *
            (∑ k ∈ Finset.range t, Matrix.spectralNorm A ^ k)) * Δ := by ring
      _ = (1 - Matrix.spectralNorm A ^ t) * Δ := by rw [hgeom]
  calc
    ‖∑ s : Fin t, ((A ^ (t - 1 - s.1)) * D).toEuclideanLin (v s.1)‖ ^ 2
      ≤ ((1 - Matrix.spectralNorm A ^ t) * Δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (1 - Matrix.spectralNorm A ^ t) ^ 2 * Δ ^ 2 := by ring

end

section InputHelpers

private theorem integrable_linStateWithInput_norm_sq {n_x n_v n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) P := by
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_H := integrable_blockControllability_norm_sq A E hP
  let baseVec : EuclideanSpace ℝ (Fin n_x) :=
    (A ^ t).toEuclideanLin x₀ +
      (blockControllabilityMatrix A D t).toEuclideanLin
        (flattenVec fun s : Fin t ↦ v s.1)
  have hmeas_lhs : AEStronglyMeasurable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) P := by
    have heq : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) =
        fun w ↦ ‖baseVec +
          (blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 := by
      ext w; rw [linStateWithInput_extendFin_eq]
    rw [heq]
    exact (continuous_euclidean_norm_sq (continuous_const.add
      ((continuous_toEuclideanLin_prod (blockControllabilityMatrix A E t)).comp
        continuous_flattenVec))).aestronglyMeasurable
  refine ((integrable_const (2 * ‖baseVec‖ ^ 2)).add
    (hint_H.const_mul 2)).mono' hmeas_lhs (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), linStateWithInput_extendFin_eq]
  have hsp := norm_add_sq_le_of_pos baseVec
    ((blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)) zero_lt_one
  norm_num at hsp
  dsimp [baseVec] at hsp ⊢
  linarith

private theorem cvar_linStateWithInput_quad_le {n_x n_v n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v))
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    cvar P ε (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) ≤
      (1 + α₁ ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
        (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
          (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t +
        (1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2) *
          (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace) := by
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hc_H : 0 ≤ (1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2) := by positivity
  set c_const : ℝ :=
    (1 + α₁ ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
      (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
        (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t
  have hint_H := integrable_blockControllability_norm_sq A E hP
  have hint_lhs := integrable_linStateWithInput_norm_sq A D E x₀ v hP
  have hpoint : ∀ w : Fin t → EuclideanSpace ℝ (Fin n_w),
      ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2 ≤
        ((1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2)) *
          ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 + c_const := by
    intro w
    rw [linStateWithInput_extendFin_eq, add_assoc]
    have hsp1 := norm_add_sq_le_of_pos ((A ^ t).toEuclideanLin x₀)
      ((blockControllabilityMatrix A D t).toEuclideanLin (flattenVec fun s : Fin t ↦ v s.1) +
        (blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)) hα₁
    have hsp2 := norm_add_sq_le_of_pos
      ((blockControllabilityMatrix A D t).toEuclideanLin (flattenVec fun s : Fin t ↦ v s.1))
      ((blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)) hα₂
    have hAtx : ‖(A ^ t).toEuclideanLin x₀‖ ^ 2 ≤ (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 := by
      have hn := (Matrix.norm_toEuclideanLin_le_spectralNorm (A ^ t) x₀).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_pow_le A t) (norm_nonneg x₀))
      calc
        ‖(A ^ t).toEuclideanLin x₀‖ ^ 2 ≤ (Matrix.spectralNorm A ^ t * ‖x₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
    have hGv := norm_blockControllability_input_sq_le A D hA v t
    have hm1 := mul_le_mul_of_nonneg_left hAtx (by positivity : 0 ≤ 1 + α₁ ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left hGv
      (by positivity : 0 ≤ (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2))
    have hm3 := mul_le_mul_of_nonneg_left hsp2 (by positivity : 0 ≤ 1 + α₁⁻¹ ^ 2)
    dsimp [c_const]
    linarith
  have hint_rhs : Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ((1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2)) *
        ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2 + c_const) P :=
    (hint_H.const_mul _).add (integrable_const _)
  have hmon := cvar_monotone hint_lhs hint_rhs hε (Filter.Eventually.of_forall hpoint)
  have hadd := cvar_add_const (hint_H.const_mul ((1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2))) hε c_const
  have hsmul := cvar_smul_nonneg hint_H hε hc_H
  have hH_le := cvar_blockControllability_le A E hSigma hA hε hP
  have hmH := mul_le_mul_of_nonneg_left hH_le hc_H
  dsimp [c_const] at hmon hadd
  linarith

private theorem bddAbove_cvar_linStateWithInput {n_x n_v n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)) :
    BddAbove ((fun Q ↦ cvar Q ε
      (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2)) ''
      IidAmbiguitySet t Sigmaw) := by
  refine ⟨(1 + (1 : ℝ) ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
    (1 + (1 : ℝ)⁻¹ ^ 2) * (1 + (1 : ℝ) ^ 2) *
      (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t +
    (1 + (1 : ℝ)⁻¹ ^ 2) * (1 + (1 : ℝ)⁻¹ ^ 2) *
      (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace), ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact cvar_linStateWithInput_quad_le A D E hSigma hA hε zero_lt_one zero_lt_one x₀ v hQ

private theorem worstCaseCVaR_withInput_quad_bound {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)) (t : ℕ) :
    worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
      (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2) ≤
      (1 + α₁ ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 +
        (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
          (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t +
        (1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2) *
          (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace) :=
  worstCaseCVaR_le (iidAmbiguitySet_nonempty (m := t) hSigma) ε _ fun _ hP ↦
    cvar_linStateWithInput_quad_le A D E hSigma hA hε hα₁ hα₂ x₀ v hP

private theorem thm_r_inv_step_dist {n_x n_v n_w : ℕ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosDef)
    {ε d a b : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ d)
    (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (ha : a = Matrix.spectralNorm D * d)
    (hb : b = Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace))
    (u : EuclideanSpace ℝ (Fin n_v)) (hu : ‖u‖ ≤ d) :
    worstCaseCVaR (MomentAmbiguitySet 0 Sigmaw) ε
      (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) ≤ (a + b) ^ 2 := by
  have hDnn : 0 ≤ Matrix.spectralNorm D := Matrix.spectralNorm_nonneg D
  set trE : ℝ := ε⁻¹ * (Sigmaw * Eᵀ * E).trace
  have htrE_nn : 0 ≤ trE := by
    have h0 := worstCaseCVaR_zero_mean_quadratic_eq hSigma.posSemidef hε E
    have hne0 := momentAmbiguitySet_nonempty (n := n_w) hSigma.posSemidef
    obtain ⟨Q₀, hQ₀⟩ := hne0
    have : IsProbabilityMeasure Q₀ := (mem_momentAmbiguitySet_iff.mp hQ₀).1
    have hint0 := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ₀ E 0 0
    simp only [add_zero] at hint0
    have hge := integral_le_cvar hint0 hε
    have hpos_int : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin n_w), ‖E.toEuclideanLin ξ‖ ^ 2 ∂Q₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hbdd : BddAbove ((fun Q ↦ cvar Q ε (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖E.toEuclideanLin ξ‖ ^ 2)) '' MomentAmbiguitySet 0 Sigmaw) := by
      refine ⟨trE, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintQ
      have hobj := cvar_le_obj hintQ hε 0
      have hmax : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          max (‖E.toEuclideanLin ξ‖ ^ 2 - 0) 0) = fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
        ext ξ; simp
      rw [hmax, zero_add] at hobj
      have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexp
      rw [hexp] at hobj; exact hobj
    have hnonneg := (hpos_int.trans hge).trans (le_worstCaseCVaR hQ₀ ε _ hbdd)
    rw [h0] at hnonneg; exact hnonneg
  have ha_nn : 0 ≤ a := by rw [ha]; exact mul_nonneg hDnn hd
  have hb_nn : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg trE
  have hb_sq : b ^ 2 = trE := by rw [hb]; exact Real.sq_sqrt htrE_nn
  have hDu_le : ‖D.toEuclideanLin u‖ ≤ a := by
    rw [ha]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm D u).trans (mul_le_mul_of_nonneg_left hu hDnn)
  have hne0 := momentAmbiguitySet_nonempty (n := n_w) hSigma.posSemidef
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hDu0 : D.toEuclideanLin u = 0 := norm_le_zero_iff.mp (ha0 ▸ hDu_le)
    have heq : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) =
        fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
      ext ξ; rw [hDu0, zero_add]
    rw [heq, worstCaseCVaR_zero_mean_quadratic_eq hSigma.posSemidef hε E, ← ha0, zero_add, hb_sq]
  · rcases hb_nn.eq_or_lt with hb0 | hb_pos
    · have htr0 : trE = 0 := by rw [← hb_sq, ← hb0]; norm_num
      refine worstCaseCVaR_le hne0 ε _ fun Q hQ ↦ ?_
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintE := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintE
      have hexpE := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexpE
      have htrE_zero : (Sigmaw * Eᵀ * E).trace = 0 := by
        dsimp [trE] at htr0
        exact (mul_eq_zero.mp htr0).resolve_left (inv_ne_zero hε.1.ne')
      rw [htrE_zero] at hexpE
      have hae_zero : ∀ᵐ ξ ∂Q, ‖E.toEuclideanLin ξ‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hintE).mp hexpE
      have hae_le : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) ≤ᵐ[Q] fun _ ↦ a ^ 2 := by
        filter_upwards [hae_zero] with ξ hξ
        have hE0 : E.toEuclideanLin ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hξ)
        rw [hE0, add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) hDu_le 2
      have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) Q := by
        have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
            ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) :=
          continuous_euclidean_norm_sq (continuous_const.add (continuous_toEuclideanLin E))
        refine ((integrable_const (2 * ‖D.toEuclideanLin u‖ ^ 2)).add
          (hintE.const_mul 2)).mono' hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsp := norm_add_sq_le_of_pos (D.toEuclideanLin u) (E.toEuclideanLin ξ) zero_lt_one
        norm_num at hsp
        dsimp only [Pi.add_apply]
        linarith
      have hmon := cvar_monotone hint_lhs (integrable_const (a ^ 2)) hε hae_le
      rw [cvar_const Q hε] at hmon
      rw [← hb0, add_zero]
      exact hmon
    · set α₂ : ℝ := Real.sqrt (b / a)
      have hα₂_pos : 0 < α₂ := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
      have hα₂_sq : α₂ ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_nn ha_nn)
      have hcoeff_ab : (1 + α₂ ^ 2) * a ^ 2 + (1 + α₂⁻¹ ^ 2) * b ^ 2 = (a + b) ^ 2 := by
        rw [inv_pow, hα₂_sq]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        have hb_ne : b ≠ 0 := hb_pos.ne'
        field_simp; ring
      refine worstCaseCVaR_le hne0 ε _ fun Q hQ ↦ ?_
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintE := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintE
      have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n_w),
          ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2 ≤
            (1 + α₂⁻¹ ^ 2) * ‖E.toEuclideanLin ξ‖ ^ 2 + (1 + α₂ ^ 2) * a ^ 2 := by
        intro ξ
        have hsp := norm_add_sq_le_of_pos (D.toEuclideanLin u) (E.toEuclideanLin ξ) hα₂_pos
        have hDu_sq : ‖D.toEuclideanLin u‖ ^ 2 ≤ a ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hDu_le 2
        nlinarith [sq_nonneg α₂]
      have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) Q := by
        have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
            ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) :=
          continuous_euclidean_norm_sq (continuous_const.add (continuous_toEuclideanLin E))
        refine ((hintE.const_mul (1 + α₂⁻¹ ^ 2)).add
          (integrable_const ((1 + α₂ ^ 2) * a ^ 2))).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ξ
      have hmon := cvar_monotone hint_lhs
        ((hintE.const_mul (1 + α₂⁻¹ ^ 2)).add
          (integrable_const ((1 + α₂ ^ 2) * a ^ 2))) hε
        (Filter.Eventually.of_forall hpt)
      have hadd := cvar_add_const (hintE.const_mul (1 + α₂⁻¹ ^ 2)) hε ((1 + α₂ ^ 2) * a ^ 2)
      have hsmul := cvar_smul_nonneg hintE hε (by positivity : 0 ≤ 1 + α₂⁻¹ ^ 2)
      have hobj := cvar_le_obj hintE hε 0
      have hmax : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          max (‖E.toEuclideanLin ξ‖ ^ 2 - 0) 0) = fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
        ext ξ; simp
      rw [hmax, zero_add] at hobj
      have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexp
      rw [hexp] at hobj
      have hb_eq : ε⁻¹ * (Sigmaw * Eᵀ * E).trace = b ^ 2 := hb_sq.symm
      rw [hb_eq] at hobj
      have hmul_b := mul_le_mul_of_nonneg_left hobj (by positivity : 0 ≤ 1 + α₂⁻¹ ^ 2)
      have hmon1 : cvar Q ε (fun ξ ↦ ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2) ≤
          (1 + α₂⁻¹ ^ 2) * (cvar Q ε fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2) +
            (1 + α₂ ^ 2) * a ^ 2 :=
        hmon.trans (hadd.trans (congrArg (· + (1 + α₂ ^ 2) * a ^ 2) hsmul)).le
      calc
        cvar Q ε (fun ξ ↦ ‖D.toEuclideanLin u + E.toEuclideanLin ξ‖ ^ 2)
          ≤ (1 + α₂⁻¹ ^ 2) * (cvar Q ε fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2) +
              (1 + α₂ ^ 2) * a ^ 2 := hmon1
        _ ≤ (1 + α₂⁻¹ ^ 2) * b ^ 2 + (1 + α₂ ^ 2) * a ^ 2 := add_le_add_left hmul_b _
        _ = (a + b) ^ 2 := by linarith [hcoeff_ab]

private theorem thm_r_inv_step {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    {ε r ab : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (v : ℕ → EuclideanSpace ℝ (Fin n_v)) (k : ℕ)
    (hab_k : worstCaseCVaR (MomentAmbiguitySet 0 Sigmaw) ε
      (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) ≤ ab)
    (hab_bound : (1 - Matrix.spectralNorm A)⁻¹ * ab ≤ (1 - Matrix.spectralNorm A) * r ^ 2)
    (ih : worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
      (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) k‖ ^ 2) ≤ r ^ 2) :
    worstCaseCVaR (IidAmbiguitySet (k + 1) Sigmaw) ε
      (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) (k + 1)‖ ^ 2) ≤ r ^ 2 := by
  have h1mA_pos : 0 < 1 - Matrix.spectralNorm A := sub_pos.mpr hA
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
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
    fun w ↦ Matrix.spectralNorm A *
      ‖linStateWithInput A D E x₀ v (extendFin (π_init w)) k‖ ^ 2
  let L2 : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) → ℝ :=
    fun w ↦ (1 - Matrix.spectralNorm A)⁻¹ *
      ‖D.toEuclideanLin (v k) + E.toEuclideanLin (π_last w)‖ ^ 2
  have hpoint : ∀ w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w),
      ‖linStateWithInput A D E x₀ v (extendFin w) (k + 1)‖ ^ 2 ≤ L1 w + L2 w := by
    intro w
    rw [linStateWithInput_extendFin_castSucc]
    exact norm_mulVec_add_sq_le A hA _ _
  have hcont_k : Continuous (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateWithInput A D E x₀ v (extendFin w') k‖ ^ 2) := by
    have heq : (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
        ‖linStateWithInput A D E x₀ v (extendFin w') k‖ ^ 2) =
        fun w' ↦ ‖((A ^ k).toEuclideanLin x₀ +
          (blockControllabilityMatrix A D k).toEuclideanLin
            (flattenVec fun s : Fin k ↦ v s.1)) +
          (blockControllabilityMatrix A E k).toEuclideanLin
            (flattenVec w')‖ ^ 2 := by
      ext w'; rw [linStateWithInput_extendFin_eq]
    rw [heq]
    exact continuous_euclidean_norm_sq (continuous_const.add
      ((continuous_toEuclideanLin_prod (blockControllabilityMatrix A E k)).comp
        continuous_flattenVec))
  have hint_init_map := integrable_linStateWithInput_norm_sq A D E x₀ v hP_init
  have hint_L1_base : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateWithInput A D E x₀ v (extendFin (π_init w)) k‖ ^ 2) P :=
    (integrable_map_measure hcont_k.aestronglyMeasurable
      hmeas_init.aemeasurable).mp hint_init_map
  have hcont_last : Continuous (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
      ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) :=
    continuous_euclidean_norm_sq (continuous_const.add (continuous_toEuclideanLin E))
  have hint_last_map : Integrable (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
      ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) (P.map π_last) := by
    have hintE := integrable_quadratic_loss_of_mem_momentAmbiguitySet hP_last E 0 0
    simp only [add_zero] at hintE
    refine ((integrable_const (2 * ‖D.toEuclideanLin (v k)‖ ^ 2)).add
      (hintE.const_mul 2)).mono' hcont_last.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsp := norm_add_sq_le_of_pos (D.toEuclideanLin (v k)) (E.toEuclideanLin ξ) zero_lt_one
    norm_num at hsp
    dsimp only [Pi.add_apply]
    linarith
  have hint_L2_base : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖D.toEuclideanLin (v k) + E.toEuclideanLin (π_last w)‖ ^ 2) P :=
    (integrable_map_measure hcont_last.aestronglyMeasurable
      hmeas_last.aemeasurable).mp hint_last_map
  have hint_L1 : Integrable L1 P := hint_L1_base.const_mul _
  have hint_L2 : Integrable L2 P := hint_L2_base.const_mul _
  have hint_lhs := integrable_linStateWithInput_norm_sq A D E x₀ v hP
  have hmon := cvar_monotone hint_lhs (hint_L1.add hint_L2) hε
    (Filter.Eventually.of_forall hpoint)
  have hsub := cvar_subadditive hint_L1 hint_L2 hε
  have hsmul1 := cvar_smul_nonneg hint_L1_base hε hAnn
  have hsmul2 := cvar_smul_nonneg hint_L2_base hε (inv_nonneg.mpr h1mA_pos.le)
  have hcvar1 : cvar P ε (fun w ↦
      ‖linStateWithInput A D E x₀ v (extendFin (π_init w)) k‖ ^ 2) ≤ r ^ 2 := by
    have hmap := cvar_map hmeas_init hint_init_map ε
    have hle := le_worstCaseCVaR hP_init ε
      (fun w' ↦ ‖linStateWithInput A D E x₀ v (extendFin w') k‖ ^ 2)
      (bddAbove_cvar_linStateWithInput A D E hSigma.posSemidef hA hε x₀ v)
    change cvar P ε
      ((fun w' ↦ ‖linStateWithInput A D E x₀ v (extendFin w') k‖ ^ 2) ∘ π_init) ≤ r ^ 2
    rw [← hmap]
    linarith
  have hcvar2 : cvar P ε (fun w ↦
      ‖D.toEuclideanLin (v k) + E.toEuclideanLin (π_last w)‖ ^ 2) ≤ ab := by
    have hmap := cvar_map hmeas_last hint_last_map ε
    have hbdd_0 : BddAbove
        ((fun Q ↦ cvar Q ε (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2)) ''
          MomentAmbiguitySet 0 Sigmaw) := by
      refine ⟨2 * (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) + 2 * ‖D.toEuclideanLin (v k)‖ ^ 2, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintE := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintE
      have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n_w),
          ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2 ≤
            2 * ‖E.toEuclideanLin ξ‖ ^ 2 + 2 * ‖D.toEuclideanLin (v k)‖ ^ 2 := by
        intro ξ
        have hsp := norm_add_sq_le_of_pos (D.toEuclideanLin (v k))
          (E.toEuclideanLin ξ) zero_lt_one
        norm_num at hsp; linarith
      have hintL : Integrable (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) Q := by
        refine ((hintE.const_mul 2).add
          (integrable_const (2 * ‖D.toEuclideanLin (v k)‖ ^ 2))).mono'
          hcont_last.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ξ
      have hm := cvar_monotone hintL
        ((hintE.const_mul 2).add (integrable_const (2 * ‖D.toEuclideanLin (v k)‖ ^ 2))) hε
        (Filter.Eventually.of_forall hpt)
      have ha := cvar_add_const (hintE.const_mul 2) hε (2 * ‖D.toEuclideanLin (v k)‖ ^ 2)
      have hs := cvar_smul_nonneg hintE hε zero_le_two
      have hobj := cvar_le_obj hintE hε 0
      have hmax : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          max (‖E.toEuclideanLin ξ‖ ^ 2 - 0) 0) = fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
        ext ξ; simp
      rw [hmax, zero_add] at hobj
      have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexp
      rw [hexp] at hobj
      have hmul2 := mul_le_mul_of_nonneg_left hobj zero_le_two
      have hm1 : cvar Q ε (fun ξ ↦ ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) ≤
          2 * (cvar Q ε fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2) + 2 * ‖D.toEuclideanLin (v k)‖ ^ 2 :=
        hm.trans (ha.trans (congrArg (· + 2 * ‖D.toEuclideanLin (v k)‖ ^ 2) hs)).le
      exact hm1.trans (add_le_add_left hmul2 _)
    have hle := le_worstCaseCVaR hP_last ε
      (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) hbdd_0
    change cvar P ε
      ((fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖D.toEuclideanLin (v k) + E.toEuclideanLin ξ‖ ^ 2) ∘ π_last) ≤ ab
    rw [← hmap]
    exact hle.trans hab_k
  have hmul_cvar1 := mul_le_mul_of_nonneg_left hcvar1 hAnn
  have hmul_cvar2 := mul_le_mul_of_nonneg_left hcvar2 (inv_nonneg.mpr h1mA_pos.le)
  have hring : Matrix.spectralNorm A * r ^ 2 + (1 - Matrix.spectralNorm A) * r ^ 2 = r ^ 2 := by
    ring
  have hmon' : cvar P ε (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) (k + 1)‖ ^ 2) ≤
      Matrix.spectralNorm A * cvar P ε
        (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin (π_init w)) k‖ ^ 2) +
      (1 - Matrix.spectralNorm A)⁻¹ * cvar P ε
        (fun w ↦ ‖D.toEuclideanLin (v k) + E.toEuclideanLin (π_last w)‖ ^ 2) := by
    calc
      cvar P ε (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) (k + 1)‖ ^ 2)
        ≤ cvar P ε (fun ω ↦ L1 ω + L2 ω) := hmon
      _ ≤ cvar P ε L1 + cvar P ε L2 := hsub
      _ = _ := by rw [hsmul1, hsmul2]
  calc
    cvar P ε (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) (k + 1)‖ ^ 2)
      ≤ Matrix.spectralNorm A * r ^ 2 + (1 - Matrix.spectralNorm A) * r ^ 2 := by
          linarith [hmon', hmul_cvar1, hmul_cvar2, hab_bound]
    _ = r ^ 2 := hring

end InputHelpers

public section

/-! ### 2. Practical ISS, Ultimate Boundedness, and Robust Invariance (`Section IV-B, IV-C`) -/

/-- **Lemma 4.2 (`lem:io_stability`)**: If `\|A\| < 1` and `(A, E)` is reachable (with
`\Sigma_w \succ 0`), then `x_{t+1} = A x_t + D v_t + E w_t` is practically worst-case CVaR
input-to-state stable (`eq. (27)`). -/
theorem lem_io_stability {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {D : Matrix (Fin n_x) (Fin n_v) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℝ) :
    IsPracticalCVaRISS A D E Sigmaw ε d := by
  rw [IsPracticalCVaRISS_def]
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  have hP_tr_nn : 0 ≤ (discreteLyapunovSeries A E Sigmaw).trace := hP_pos.posSemidef.trace_nonneg
  let ρ : ℝ := (Matrix.spectralNorm A ^ 2 + 1) / 2
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hAsq_lt : Matrix.spectralNorm A ^ 2 < 1 := by nlinarith
  have hAsq_le_ρ : Matrix.spectralNorm A ^ 2 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith
  let c_exp : ℝ := -Real.log ρ
  have hc_exp_pos : 0 < c_exp := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt_one)
  let β : ℝ → ℝ → ℝ := fun s t ↦ 2 * s * Real.exp (-c_exp * t)
  let κ : ℝ := 4 * (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 + 1
  let γ : ℝ → ℝ := fun s ↦ κ * s
  let c : ℝ := 4 * (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace)
  refine ⟨β, γ, c, ODE.isClassKL_mul_exp (by norm_num) hc_exp_pos,
    ODE.isClassK_mul_left (by dsimp [κ]; positivity), ?_, ?_⟩
  · dsimp [c]
    have hε_inv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.1.le
    positivity
  · intro x₀ v _ t
    have hb := worstCaseCVaR_withInput_quad_bound A D E hSigma.posSemidef hA hε
      zero_lt_one zero_lt_one x₀ v t
    have h1 : (1 + (1 : ℝ) ^ 2) = 2 := by norm_num
    have h2 : (1 + (1 : ℝ)⁻¹ ^ 2) = 2 := by norm_num
    rw [h1, h2] at hb
    have hρ_pow : (Matrix.spectralNorm A ^ 2) ^ t ≤ Real.exp (-c_exp * (t : ℝ)) := by
      have hpow1 : (Matrix.spectralNorm A ^ 2) ^ t ≤ ρ ^ t :=
        pow_le_pow_left₀ (sq_nonneg _) hAsq_le_ρ t
      have hpow2 : ρ ^ t = Real.exp (-c_exp * (t : ℝ)) := by
        rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]
        dsimp [c_exp]; ring_nf
      linarith
    have hβ_ge : 2 * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2 ≤ β (‖x₀‖ ^ 2) t := by
      dsimp [β]; nlinarith [sq_nonneg ‖x₀‖]
    have hmax_nn : 0 ≤ maxInputNormSq v t := by
      rw [maxInputNormSq_def]
      split_ifs with ht
      · exact le_trans (sq_nonneg _)
          (Finset.le_sup' (f := fun τ ↦ ‖v τ‖ ^ 2) (Finset.mem_range.mpr ht))
      · exact le_rfl
    have hγ_ge : 2 * 2 * (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 *
        maxInputNormSq v t ≤ γ (maxInputNormSq v t) := by
      dsimp [γ, κ]; nlinarith
    dsimp [c]
    linarith

/-- **Theorem 4.4 (`thm:r_uub`)**: For `\|A\| < 1` and `(A, E)` reachable (with `\Sigma_w \succ 0`),
any ball `\{x \in \mathbb{R}^{n_x} : \|x\|^2 - r^2 \leq 0\}` satisfying
`r^2 > \left(\frac{\|D\|}{1 - \|A\|} d + \sqrt{\varepsilon^{-1}\mathrm{Tr}(P)}\right)^2`
is a worst-case CVaR ultimate bound with bounded input (`\|v_\tau\| \leq d`). -/
theorem thm_r_uub {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {D : Matrix (Fin n_x) (Fin n_v) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hr_bound :
      (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A) * d +
        Real.sqrt (ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace)) ^ 2 < r ^ 2) :
    IsCVaRInputUltimateBound A D E Sigmaw ε d (fun x ↦ ‖x‖ ^ 2 - r ^ 2) := by
  rw [IsCVaRInputUltimateBound_def]
  have hr_pos : 0 < r := hr
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  have h1mA_pos : 0 < 1 - Matrix.spectralNorm A := sub_pos.mpr hA
  set trTerm : ℝ := ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace
  have htr_nn : 0 ≤ trTerm := mul_nonneg (inv_nonneg.mpr hε.1.le) hP_pos.posSemidef.trace_nonneg
  set a : ℝ := Matrix.spectralNorm D / (1 - Matrix.spectralNorm A) * d
  set b : ℝ := Real.sqrt trTerm
  have ha_nn : 0 ≤ a := mul_nonneg (div_nonneg (Matrix.spectralNorm_nonneg D) h1mA_pos.le) hd
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg trTerm
  have hb_sq : b ^ 2 = trTerm := Real.sq_sqrt htr_nn
  set gap : ℝ := r ^ 2 - (a + b) ^ 2
  have hgap : 0 < gap := sub_pos.mpr hr_bound
  set M : ℝ := (a + b) ^ 2 + gap / 4
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  set α₁ : ℝ := Real.sqrt (2 * M / (gap / 4) + 1)
  have hα₁_pos : 0 < α₁ := Real.sqrt_pos.mpr (by positivity)
  have hα₁_sq : α₁ ^ 2 = 2 * M / (gap / 4) + 1 := Real.sq_sqrt (by positivity)
  have hα₁_den : 0 < 2 * M / (gap / 4) + 1 := by positivity
  have hα₁_inv_M : α₁⁻¹ ^ 2 * M ≤ gap / 8 := by
    rw [inv_pow, hα₁_sq, ← div_eq_inv_mul, div_le_iff₀ hα₁_den]
    have hmul : 2 * M / (gap / 4) * (gap / 8) = M := by field_simp; ring
    nlinarith
  obtain ⟨α₂, hα₂_pos, hα₂_split⟩ :=
    exists_pos_quad_split_le ha_nn hb_nn (by positivity : 0 < gap / 4)
  set δ : ℝ := r ^ 2 - (1 + α₁⁻¹ ^ 2) * M
  have hδ_pos : 0 < δ := by
    have hexpM : (1 + α₁⁻¹ ^ 2) * M = M + α₁⁻¹ ^ 2 * M := by ring
    dsimp [δ]
    rw [hexpM]
    dsimp [M, gap] at hα₁_inv_M ⊢
    linarith
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hAsq_lt : Matrix.spectralNorm A ^ 2 < 1 := by nlinarith
  intro x₀ v hv
  have hne := fun t : ℕ ↦ iidAmbiguitySet_nonempty (m := t) hSigma.posSemidef
  have htend : Tendsto (fun t : ℕ ↦ (1 + α₁ ^ 2) * (Matrix.spectralNorm A ^ 2) ^ t * ‖x₀‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℕ ↦ (Matrix.spectralNorm A ^ 2) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hAsq_lt
    have h1 := (h0.const_mul (1 + α₁ ^ 2)).mul_const (‖x₀‖ ^ 2)
    simpa [mul_assoc] using h1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend δ hδ_pos
  refine ⟨N + 1, Nat.succ_pos N, fun t ht ↦ ?_⟩
  have hdist := hN t (Nat.le_of_succ_le ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hmax_le : maxInputNormSq v t ≤ d ^ 2 := by
    rw [maxInputNormSq_def]
    split_ifs with ht0
    · refine Finset.sup'_le _ _ fun τ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv τ) 2
    · exact sq_nonneg d
  have htail_le :
      (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
          (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t +
        (1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2) * trTerm ≤ (1 + α₁⁻¹ ^ 2) * M := by
    have ha_sq : a ^ 2 = (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * d ^ 2 := by
      dsimp [a]; ring
    have h1 : (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
        (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t ≤
        (1 + α₁⁻¹ ^ 2) * ((1 + α₂ ^ 2) * a ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hmax_le
        (by positivity : 0 ≤ (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
          (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2)
      calc
        (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
            (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t
          ≤ (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
              (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * d ^ 2 := hm
        _ = (1 + α₁⁻¹ ^ 2) * ((1 + α₂ ^ 2) * a ^ 2) := by rw [ha_sq]; ring
    have h2 : (1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2) * trTerm =
        (1 + α₁⁻¹ ^ 2) * ((1 + α₂⁻¹ ^ 2) * b ^ 2) := by rw [hb_sq]; ring
    calc
      (1 + α₁⁻¹ ^ 2) * (1 + α₂ ^ 2) *
          (Matrix.spectralNorm D / (1 - Matrix.spectralNorm A)) ^ 2 * maxInputNormSq v t +
        (1 + α₁⁻¹ ^ 2) * (1 + α₂⁻¹ ^ 2) * trTerm
        ≤ (1 + α₁⁻¹ ^ 2) * ((1 + α₂ ^ 2) * a ^ 2) +
            (1 + α₁⁻¹ ^ 2) * ((1 + α₂⁻¹ ^ 2) * b ^ 2) := by linarith
      _ = (1 + α₁⁻¹ ^ 2) * ((1 + α₂ ^ 2) * a ^ 2 + (1 + α₂⁻¹ ^ 2) * b ^ 2) := by ring
      _ ≤ (1 + α₁⁻¹ ^ 2) * M :=
          mul_le_mul_of_nonneg_left hα₂_split (by positivity)
  refine worstCaseCVaR_le (hne t) ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_P := integrable_linStateWithInput_norm_sq A D E x₀ v hP
  have hfn : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2 - r ^ 2) =
      fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) t‖ ^ 2 + (-r ^ 2) := by
    ext w; ring
  rw [hfn, cvar_add_const hint_P hε (-r ^ 2)]
  have hquad_P := cvar_linStateWithInput_quad_le A D E hSigma.posSemidef hA hε
    hα₁_pos hα₂_pos x₀ v hP
  dsimp [δ, trTerm] at hdist hquad_P htail_le
  linarith

/-- **Theorem 4.6 (`thm:r_inv`)**: For `\|A\| < 1` and `(A, E)` reachable (with `\Sigma_w \succ 0`),
any ball `\{x \in \mathbb{R}^{n_x} : \|x\|^2 - r^2 \leq 0\}` satisfying
`r^2 \geq (1 - \|A\|)^{-2} (\|D\| d + \sqrt{\varepsilon^{-1}\mathrm{Tr}(\Sigma_w E^\top E)})^2`
is a worst-case CVaR robust positively invariant set under `\|v_\tau\| \leq d`. -/
theorem thm_r_inv {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {D : Matrix (Fin n_x) (Fin n_v) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hA : Matrix.spectralNorm A < 1)
    (hreach : IsReachable A E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hr_bound :
      (1 - Matrix.spectralNorm A)⁻¹ ^ 2 *
        (Matrix.spectralNorm D * d +
          Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace)) ^ 2 ≤ r ^ 2) :
    IsCVaRRobustPosInvariant A D E Sigmaw ε d (fun x ↦ ‖x‖ ^ 2 - r ^ 2) := by
  rw [IsCVaRRobustPosInvariant_def]
  have hr_pos : 0 < r := hr
  have hP_pos := discreteLyapunovSeries_posDef A E hSigma hA hreach
  have h1mA_pos : 0 < 1 - Matrix.spectralNorm A := sub_pos.mpr hA
  set a : ℝ := Matrix.spectralNorm D * d
  set b : ℝ := Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace)
  have hab_bound :
      (1 - Matrix.spectralNorm A)⁻¹ * (a + b) ^ 2 ≤ (1 - Matrix.spectralNorm A) * r ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hr_bound (sq_nonneg (1 - Matrix.spectralNorm A))
    have h1 : 1 - Matrix.spectralNorm A ≠ 0 := h1mA_pos.ne'
    have hlhs :
        (1 - Matrix.spectralNorm A) ^ 2 *
          ((1 - Matrix.spectralNorm A)⁻¹ ^ 2 * (a + b) ^ 2) = (a + b) ^ 2 := by field_simp
    rw [hlhs] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1mA_pos.le)
    have hrhs :
        (1 - Matrix.spectralNorm A)⁻¹ *
          ((1 - Matrix.spectralNorm A) ^ 2 * r ^ 2) = (1 - Matrix.spectralNorm A) * r ^ 2 := by
      field_simp
    rw [hrhs] at hmul2
    exact hmul2
  intro x₀ hx₀ v hv
  have hinv_all : ∀ k : ℕ,
      worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
        (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) k‖ ^ 2) ≤ r ^ 2 := by
    intro k
    induction k with
    | zero =>
        have hne0 := iidAmbiguitySet_nonempty (m := 0) hSigma.posSemidef
        refine worstCaseCVaR_le hne0 ε _ fun P hP ↦ ?_
        have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
        have hconst : (fun w : Fin 0 → EuclideanSpace ℝ (Fin n_w) ↦
            ‖linStateWithInput A D E x₀ v (extendFin w) 0‖ ^ 2) = fun _ ↦ ‖x₀‖ ^ 2 := by
          ext w; simp
        rw [hconst, cvar_const P hε]; linarith
    | succ k ih =>
        exact thm_r_inv_step A D E hSigma hA hε x₀ v k
          (thm_r_inv_step_dist hSigma hε hd D E rfl rfl (v k) (hv k))
          hab_bound ih
  intro k hk
  have hne := iidAmbiguitySet_nonempty (m := k) hSigma.posSemidef
  refine worstCaseCVaR_le hne ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hint_P := integrable_linStateWithInput_norm_sq A D E x₀ v hP
  have hfn : (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖linStateWithInput A D E x₀ v (extendFin w) k‖ ^ 2 - r ^ 2) =
      fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) k‖ ^ 2 + (-r ^ 2) := by
    ext w; ring
  rw [hfn, cvar_add_const hint_P hε (-r ^ 2)]
  have hle_P := le_worstCaseCVaR hP ε
    (fun w ↦ ‖linStateWithInput A D E x₀ v (extendFin w) k‖ ^ 2)
    (bddAbove_cvar_linStateWithInput A D E hSigma.posSemidef hA hε x₀ v)
  linarith [hinv_all k]

end

end Papers.arxiv_2204_07329
