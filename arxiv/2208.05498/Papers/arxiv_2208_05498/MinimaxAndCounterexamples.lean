module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Incorporating History and Deviations in Forward--Backward Splitting",
   arXiv:2208.05498 (v1), https://arxiv.org/abs/2208.05498. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05498.SpecialCases

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Skew-Symmetric Minimax Problem, Joint Non-Vacuity, and Safeguarding Counterexamples

Formalization under standard Lean axioms of the planar skew-symmetric minimax benchmark, an
anisotropic multivalued constrained joint non-vacuity witness, and concrete counterexamples to
the unweighted parallel-safeguarding claims in Sadeghi--Banert--Giselsson (*Incorporating
History and Deviations in Forward--Backward Splitting*, `arXiv:2208.05498v1`).

## Main declarations

Unless prefixed by a root namespace, all declarations live in `Papers.arxiv_2208_05498`:

- **Planar skew-symmetric minimax problem**: `minimaxPayoff`, `minimaxPayoff_def`,
  `minimaxPayoff_apply`, `IsMinimaxSaddlePoint`, `isMinimaxSaddlePoint_def`,
  `isMinimaxSaddlePoint_iff_payoff`, `minimaxSkewOp`, `minimaxSkewOp_apply`,
  `minimaxSkewOp_apply_zero`, `minimaxSkewOp_apply_one`, `minimaxInit`, `minimaxInit_def`,
  `minimaxInit_zero`, `minimaxInit_one`, `inner_minimaxSkewOp_self`,
  `inner_minimaxSkewOp_skew`, `isMaximalMonotone_minimaxSkewOp`, `zeroSet_minimaxSkewOp`,
  `zeroSet_minimaxSkewOp_opAdd_zero`, `isMinimaxSaddlePoint_iff`,
  `isMinimaxSaddlePoint_iff_eq_zero`, `minimax_fixedKappa_tendsto_zero`,
  `minimax_tunableFB_convergence`.
- **Anisotropic constrained joint non-vacuity witness**:
  `exists_anisotropic_constrained_joint_nonvacuity_witness`.
- **Parallel-safeguarding counterexamples**:
  `erratum_prop_convergence_sc_i_counterexample`,
  `erratum_prop_convergence_sc_ii_counterexample`,
  `erratum_remark_scP_affine_shift_counterexample`.

## Source correspondence

Anchored to `ms_revision1.tex`:
- `\label{sec:numerical-experiments}` and `\label{eq:lambda_n-exp-e}`: `minimaxPayoff`,
  `IsMinimaxSaddlePoint`, `minimaxSkewOp`, `minimaxInit`, `isMaximalMonotone_minimaxSkewOp`,
  `zeroSet_minimaxSkewOp`, `isMinimaxSaddlePoint_iff`, `minimax_fixedKappa_tendsto_zero`,
  `minimax_tunableFB_convergence`.
- `\label{assum:monotone_inclusion}`, and
  `\label{prop:convergence-sc}`: `exists_anisotropic_constrained_joint_nonvacuity_witness`,
  `erratum_prop_convergence_sc_i_counterexample`,
  `erratum_prop_convergence_sc_ii_counterexample`,
  `erratum_remark_scP_affine_shift_counterexample`.

## Formalization Notes

In `ms_revision1.tex` (`arXiv:2208.05498v1`), the proof of `\label{prop:convergence-sc}` writes
`\lambda_{n+1} + \mu_{n+1} = \lambda_n^2 / \lambda_0` in place of `\lambda_{n+1}^2 / \lambda_0`,
omitting the factor `(f(n + 1) / f(n))^2` from the safeguarding bound:
`erratum_prop_convergence_sc_i_counterexample` refutes part (i) at `n = 2` even with
`0 < \varepsilon_0`, and `erratum_prop_convergence_sc_ii_counterexample` refutes part (ii) via a
harmonic-series lower bound. Moreover, the remark following `\label{prop:convergence-sc}` writes
`- C(y_n - p_n)` instead of `+ (C p_n - C y_n)`, which fails for affine/nonlinear `C` with `C 0 ≠ 0`
(`erratum_remark_scP_affine_shift_counterexample`).
-/

public section

namespace Papers.arxiv_2208_05498

open Filter MonotoneOperator Topology
open scoped InnerProductSpace

/-! ### Planar Skew-Symmetric Minimax Benchmark -/

section MinimaxBenchmark

/-- Bilinear payoff $(x, y) \mapsto x y$ of the planar minimax problem
$\max_{y \in \mathbb{R}} \min_{x \in \mathbb{R}} x y$. -/
def minimaxPayoff (x y : ℝ) : ℝ := x * y

/-- Definitional unfolding of `minimaxPayoff`. -/
theorem minimaxPayoff_def : minimaxPayoff = fun x y : ℝ ↦ x * y := by rfl

/-- Pointwise evaluation of `minimaxPayoff`. -/
@[simp, grind =] theorem minimaxPayoff_apply (x y : ℝ) : minimaxPayoff x y = x * y := by rfl

/-- Saddle-point optimality condition for $z = (x, y) \in \mathbb{R}^2$ with respect to the
planar minimax problem $\max_{y \in \mathbb{R}} \min_{x \in \mathbb{R}} x y$. -/
def IsMinimaxSaddlePoint (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ x : ℝ, minimaxPayoff (z 0) (z 1) ≤ minimaxPayoff x (z 1)) ∧
    (∀ y : ℝ, minimaxPayoff (z 0) y ≤ minimaxPayoff (z 0) (z 1))

/-- Definitional unfolding of `IsMinimaxSaddlePoint`. -/
theorem isMinimaxSaddlePoint_def (z : EuclideanSpace ℝ (Fin 2)) :
    IsMinimaxSaddlePoint z = ((∀ x : ℝ, minimaxPayoff (z 0) (z 1) ≤ minimaxPayoff x (z 1)) ∧
      (∀ y : ℝ, minimaxPayoff (z 0) y ≤ minimaxPayoff (z 0) (z 1))) := by rfl

/-- Characterization of `IsMinimaxSaddlePoint` in terms of `minimaxPayoff`. -/
@[simp, grind =] theorem isMinimaxSaddlePoint_iff_payoff {z : EuclideanSpace ℝ (Fin 2)} :
    IsMinimaxSaddlePoint z ↔ (∀ x : ℝ, minimaxPayoff (z 0) (z 1) ≤ minimaxPayoff x (z 1)) ∧
      (∀ y : ℝ, minimaxPayoff (z 0) y ≤ minimaxPayoff (z 0) (z 1)) := by rfl

private def minimaxSkewLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![-z 1, z 0]
  map_add' z w := by ext i; fin_cases i <;> simp; ring
  map_smul' c z := by ext i; fin_cases i <;> simp

/-- Skew-symmetric continuous linear operator $A : \mathbb{R}^2 \to \mathbb{R}^2$ given by
$A(x, y) = (-y, x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minimaxSkewOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  minimaxSkewLinear.toContinuousLinearMap

/-- Vector-level evaluation of `minimaxSkewOp`. -/
theorem minimaxSkewOp_apply (z : EuclideanSpace ℝ (Fin 2)) :
    minimaxSkewOp z = WithLp.toLp 2 ![-z 1, z 0] := by rfl

/-- First coordinate of `minimaxSkewOp z`. -/
@[simp, grind =] theorem minimaxSkewOp_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    minimaxSkewOp z 0 = -z 1 := by rfl

/-- Second coordinate of `minimaxSkewOp z`. -/
@[simp, grind =] theorem minimaxSkewOp_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    minimaxSkewOp z 1 = z 0 := by rfl

/-- Initial iterate $z_0 = (3, 3)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minimaxInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]

/-- Definitional unfolding of `minimaxInit`. -/
theorem minimaxInit_def : minimaxInit = WithLp.toLp 2 ![3, 3] := by rfl

/-- First coordinate of `minimaxInit`. -/
@[simp, grind =] theorem minimaxInit_zero : minimaxInit 0 = 3 := by rfl

/-- Second coordinate of `minimaxInit`. -/
@[simp, grind =] theorem minimaxInit_one : minimaxInit 1 = 3 := by rfl

/-- Orthogonality $\langle A z, z \rangle = 0$ for the planar skew-symmetric operator. -/
theorem inner_minimaxSkewOp_self (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪minimaxSkewOp z, z⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [minimaxSkewOp_apply_zero, minimaxSkewOp_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Skew-symmetry $\langle A z, w \rangle = -\langle z, A w \rangle$ of `minimaxSkewOp`. -/
theorem inner_minimaxSkewOp_skew (z w : EuclideanSpace ℝ (Fin 2)) :
    ⟪minimaxSkewOp z, w⟫_ℝ = -⟪z, minimaxSkewOp w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [minimaxSkewOp_apply_zero, minimaxSkewOp_apply_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma isMonotoneOperator_minimaxSkewOp : IsMonotoneOperator minimaxSkewOp := by
  intro z w; rw [← map_sub, inner_minimaxSkewOp_self]

/-- Maximal monotonicity of the single-valued operator `ofFun minimaxSkewOp`. -/
theorem isMaximalMonotone_minimaxSkewOp : IsMaximalMonotone (ofFun minimaxSkewOp) := by
  have h := isMaximalMonotone_zero.opAdd_ofFun_of_lipschitzWith
    isMonotoneOperator_minimaxSkewOp minimaxSkewOp.lipschitzWith
  rwa [opAdd_ofFun, show (fun x : EuclideanSpace ℝ (Fin 2) ↦
    (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x + minimaxSkewOp x) =
    minimaxSkewOp by ext x; simp] at h

/-- The monotone inclusion $0 \in A z$ for `minimaxSkewOp` has unique solution $z = 0$. -/
theorem zeroSet_minimaxSkewOp : zeroSet (ofFun minimaxSkewOp) = {0} := by
  ext z; rw [zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  have h0 : minimaxSkewOp z 0 = 0 := by rw [hz]; rfl
  have h1 : minimaxSkewOp z 1 = 0 := by rw [hz]; rfl
  rw [minimaxSkewOp_apply_zero, neg_eq_zero] at h0; rw [minimaxSkewOp_apply_one] at h1
  ext i; fin_cases i
  · exact h1
  · exact h0

/-- Adding the zero forward operator preserves the unique solution $\{0\}$ of `minimaxSkewOp`. -/
theorem zeroSet_minimaxSkewOp_opAdd_zero :
    zeroSet (opAdd (ofFun minimaxSkewOp)
      (ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) = {0} := by
  rw [opAdd_ofFun, show (fun x : EuclideanSpace ℝ (Fin 2) ↦
    minimaxSkewOp x + (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) =
    minimaxSkewOp by ext x; simp, zeroSet_minimaxSkewOp]

/-- Equivalence between minimax saddle-point optimality and $z = 0$. -/
theorem isMinimaxSaddlePoint_iff_eq_zero {z : EuclideanSpace ℝ (Fin 2)} :
    IsMinimaxSaddlePoint z ↔ z = 0 := by
  rw [isMinimaxSaddlePoint_iff_payoff]
  refine ⟨fun ⟨hmin, hmax⟩ ↦ ?_, fun hz ↦ by subst hz; simp⟩
  have h1 := hmin (z 0 - z 1); have h2 := hmax (z 1 + z 0)
  simp only [minimaxPayoff_apply] at h1 h2
  have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0)]
  have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1)]
  ext i; fin_cases i
  · exact hz0
  · exact hz1

/-- Equivalence between minimax saddle-point optimality and the monotone inclusion
$0 \in A z$ for `minimaxSkewOp`. -/
theorem isMinimaxSaddlePoint_iff {z : EuclideanSpace ℝ (Fin 2)} :
    IsMinimaxSaddlePoint z ↔ 0 ∈ ofFun minimaxSkewOp z := by
  rw [isMinimaxSaddlePoint_iff_eq_zero, ← mem_zeroSet_iff, zeroSet_minimaxSkewOp,
    Set.mem_singleton_iff]

private lemma tendsto_of_tendsto_toWeakSpace_fin2
    {u : ℕ → EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    (h : Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (u n))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) z))) :
    Tendsto u atTop (𝓝 z) := by
  have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h
  have h0 : Tendsto (fun n : ℕ ↦ (u n 0 - z 0) ^ 2) atTop (𝓝 0) := by
    simpa using ((heval (EuclideanSpace.proj 0)).sub_const (z 0)).pow 2
  have h1 : Tendsto (fun n : ℕ ↦ (u n 1 - z 1) ^ 2) atTop (𝓝 0) := by
    simpa using ((heval (EuclideanSpace.proj 1)).sub_const (z 1)).pow 2
  have hsq : Tendsto (fun n : ℕ ↦ (u n 0 - z 0) ^ 2 + (u n 1 - z 1) ^ 2) atTop (𝓝 0) := by
    simpa using h0.add h1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  rw [← Real.sqrt_zero]
  refine ((Real.continuous_sqrt.tendsto 0).comp hsq).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_)
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma isDualMetricCocoercive_zero_fun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) : IsDualMetricCocoercive hM 0 (0 : H → H) :=
  fun _ _ ↦ by simp

/-- Weak and norm convergence to $0$ of the fixed-$\kappa$ algorithm on the planar minimax
problem with $\gamma = 1 / 10$, $\hat{\beta} = 1 / 1000$, $x_0 = (3, 3)$, and every
$\kappa \in (-1, 1)$. -/
theorem minimax_fixedKappa_tendsto_zero {κ : ℝ} (hκ : κ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
        (fixedKappaP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
          (1 / 10) (1 / 1000) κ n))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) 0)) ∧
      Tendsto (fun n : ℕ ↦
        fixedKappaP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
          (1 / 10) (1 / 1000) κ n) atTop (𝓝 0) := by
  have hZero : (zeroSet (opAdd (ofFun minimaxSkewOp)
      (ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))).Nonempty := by
    rw [zeroSet_minimaxSkewOp_opAdd_zero]; exact Set.singleton_nonempty 0
  obtain ⟨xBar, hxBar, hweak⟩ := fixedKappa_weak_convergence
    (hM := isMetricOperator_id) isMaximalMonotone_minimaxSkewOp
    (β := 0) (isDualMetricCocoercive_zero_fun isMetricOperator_id) minimaxInit
    (hbeta := 1 / 1000) (ε := 1 / 10000) (γ := 1 / 10) (κ := κ)
    (by norm_num) le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ hκ hZero
  rw [zeroSet_minimaxSkewOp_opAdd_zero, Set.mem_singleton_iff] at hxBar; subst hxBar
  exact ⟨hweak, tendsto_of_tendsto_toWeakSpace_fin2 hweak⟩

/-- Convergence of tunable forward--backward splitting on the planar minimax problem with
$\lambda_n = (1 + n)^e (1 - \gamma \hat{\beta} / 4)^e$, $\gamma = 1 / 10$,
$\hat{\beta} = 1 / 1000$, and initial iterate $z_0 = (3, 3)$:
(a) for $e \in (0, 1]$, quantitative $O(1 / (1 + n)^{2 e})$ residual bound and convergence to
$0$;
(b) for $e \in [0, 1)$, summability of $\|p_n - y_n\|^2$;
(c) for $e = 0$, weak and norm convergence of $p_n$ to the unique saddle point $0$. -/
theorem minimax_tunableFB_convergence :
    let lam : ℝ → ℕ → ℝ := fun e n ↦
      (1 + (n : ℝ)) ^ e * (1 - (1 / 10 : ℝ) * (1 / 1000) / 4) ^ e
    let lam₀ : ℝ → ℝ := fun e ↦ (1 - (1 / 10 : ℝ) * (1 / 1000) / 4) ^ e
    (∀ e ∈ Set.Ioc (0 : ℝ) 1,
      (∀ n : ℕ,
        ‖(1 / (1 / 10 : ℝ)) •
            (tunableFBP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
                (1 / 10) (lam e) (1 / 1000) n -
              tunableFBY isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
                (1 / 10) (lam e) (1 / 1000) n)‖ ^ 2 ≤
          2 * ‖minimaxInit‖ ^ 2 /
            ((1 / 10 : ℝ) ^ 2 * (4 - (1 / 10 : ℝ) * (1 / 1000) - 2 * lam₀ e) *
              lam₀ e * (1 + (n : ℝ)) ^ (2 * e))) ∧
        Tendsto (fun n : ℕ ↦
          ‖(1 / (1 / 10 : ℝ)) •
              (tunableFBP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
                  (1 / 10) (lam e) (1 / 1000) n -
                tunableFBY isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
                  (1 / 10) (lam e) (1 / 1000) n)‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ e ∈ Set.Ico (0 : ℝ) 1,
        Summable (fun n : ℕ ↦
          ‖tunableFBP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
              (1 / 10) (lam e) (1 / 1000) n -
            tunableFBY isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
              (1 / 10) (lam e) (1 / 1000) n‖ ^ 2)) ∧
      (Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
          (tunableFBP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
            (1 / 10) (lam 0) (1 / 1000) n))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) 0)) ∧
        Tendsto (fun n : ℕ ↦
          tunableFBP isMetricOperator_id (ofFun minimaxSkewOp) 0 minimaxInit
            (1 / 10) (lam 0) (1 / 1000) n) atTop (𝓝 0)) := by
  intro lam lam₀
  have hIdNormSq : ∀ v : EuclideanSpace ℝ (Fin 2),
      metricNorm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v ^ 2 = ‖v‖ ^ 2 :=
    fun v ↦ by rw [metricNorm_sq isMetricOperator_id, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  have hxs0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun minimaxSkewOp)
      (ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) := by
    rw [zeroSet_minimaxSkewOp_opAdd_zero]; exact Set.mem_singleton 0
  have hlam₀_pos : ∀ {e : ℝ}, 0 < lam₀ e := fun {e} ↦ Real.rpow_pos_of_pos (by norm_num) e
  have hγhb : ∀ {e : ℝ}, 0 ≤ e →
      (1 / 10000 : ℝ) ≤ (1 / 10 : ℝ) * (1 / 1000) ∧
        (1 / 10 : ℝ) * (1 / 1000) ≤ 4 - 2 * lam₀ e - 1 / 10000 := fun {e} he₀ ↦ by
    have hle1 : lam₀ e ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) he₀
    exact ⟨by norm_num, by linarith⟩
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · have hf := lambdaSeqAssum_rpow_of_le he.1.le he.2
    have htop : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)) ^ e) atTop atTop :=
      (tendsto_rpow_atTop he.1).comp
        (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    obtain ⟨hbd, htend⟩ := prop_convergence_tunable_FB_i
      (hM := isMetricOperator_id) isMaximalMonotone_minimaxSkewOp
      (β := 0) (isDualMetricCocoercive_zero_fun isMetricOperator_id) minimaxInit
      (hbeta := 1 / 1000) (ε := 1 / 10000) (lam₀ := lam₀ e) (γ := 1 / 10)
      (by norm_num) hlam₀_pos le_rfl hf (hγhb he.1.le) (by norm_num) hxs0 htop
    refine ⟨fun n ↦ ?_, htend.congr fun n ↦ hIdNormSq _⟩
    have hn := hbd n
    rw [hIdNormSq, tunableFBY_zero, sub_zero, hIdNormSq] at hn
    refine hn.trans_eq ?_
    have hpow : ((1 + (n : ℝ)) ^ e) ^ 2 = (1 + (n : ℝ)) ^ (2 * e) := by
      rw [← Real.rpow_natCast ((1 + (n : ℝ)) ^ e) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + (n : ℝ)), Nat.cast_ofNat, mul_comm]
    rw [hpow]
  · exact (prop_convergence_tunable_FB_ii
      (hM := isMetricOperator_id) isMaximalMonotone_minimaxSkewOp
      (β := 0) (isDualMetricCocoercive_zero_fun isMetricOperator_id) minimaxInit
      (hbeta := 1 / 1000) (ε := 1 / 10000) (lam₀ := lam₀ e) (γ := 1 / 10)
      (by norm_num) hlam₀_pos le_rfl (lambdaSeqAssum_rpow he.1 he.2) (hγhb he.1) ⟨0, hxs0⟩
      (by norm_num) (deriv_rpow_one_add_zero_lt_one he.2)).2
  · obtain ⟨_, xBar, hxBar, hweak⟩ := prop_convergence_tunable_FB_iii
      (hM := isMetricOperator_id) isMaximalMonotone_minimaxSkewOp
      (β := 0) (isDualMetricCocoercive_zero_fun isMetricOperator_id) minimaxInit
      (hbeta := 1 / 1000) (ε := 1 / 10000) (lam₀ := lam₀ 0) (γ := 1 / 10)
      (by norm_num) hlam₀_pos le_rfl (lambdaSeqAssum_rpow_of_le le_rfl zero_le_one)
      (hγhb le_rfl) (by norm_num) ⟨0, hxs0⟩ (fun _ ↦ Real.rpow_zero _)
    rw [zeroSet_minimaxSkewOp_opAdd_zero, Set.mem_singleton_iff] at hxBar
    subst hxBar
    exact ⟨hweak, tendsto_of_tendsto_toWeakSpace_fin2 hweak⟩

end MinimaxBenchmark

/-! ### Anisotropic Constrained Joint Non-Vacuity Witness -/

section JointNonVacuity

/-- Joint non-vacuity witness on $\ell^2(\mathbb{R} \times \mathbb{R})$ with genuinely
anisotropic metric operator $M = \mathrm{Diag}(2, 1/2)$ ($l_{\min} = 1/2 < 2 = l_{\max}$),
multivalued normal-cone operator $A = N_{\mathbb{R}_+ \times \mathbb{R}_+}$, non-constant
cocoercive operator $C = \mathrm{id}$ with $\beta = 2 > 0$, non-zero initial point
$x_0 = (1, 1) \ne 0$, unique solution $\mathrm{zer}(A + C) = \{0\}$, and explicit parameters
simultaneously satisfying every standing and convergence hypothesis of `prop_convergence_sc_i`
and `prop_convergence_sc_ii`. -/
theorem exists_anisotropic_constrained_joint_nonvacuity_witness :
    let M : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
      prodMetricOp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    let K : Set (WithLp 2 (ℝ × ℝ)) :=
      {z : WithLp 2 (ℝ × ℝ) | z.fst ∈ Set.Ici (0 : ℝ) ∧ z.snd ∈ Set.Ici (0 : ℝ)}
    let A : WithLp 2 (ℝ × ℝ) → Set (WithLp 2 (ℝ × ℝ)) :=
      VariationalAnalysis.convexNormalCone K
    let C : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun z ↦ z
    let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    let f : ℝ → ℝ := fun x ↦ (1 + x) ^ (1 / 2 : ℝ)
    let κ : ℕ → ℝ := fun _ ↦ 1 / 2
    ∃ hM : IsMetricOperator M (1 / 2) 2,
      (1 / 2 : ℝ) < 2 ∧ x₀ ≠ 0 ∧ (A 0).Nontrivial ∧ IsMaximalMonotone A ∧
      IsDualMetricCocoercive hM 2 C ∧ zeroSet (opAdd A (ofFun C)) = {0} ∧
      SpecialCaseParamsAssum (Set.Ioi (-1)) f 2 3 (1 / 4) (1 / 4) (1 / 2) (1 / 2) κ ∧
      (∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1) ∧
      (2 : ℝ) < 3 ∧ deriv f 0 < 1 ∧ Tendsto (fun n : ℕ ↦ f n) atTop atTop := by
  intro M K A C x₀ f κ
  have hM1 : IsMetricOperator ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 2 2 :=
    ⟨fun x y ↦ by simp; ring, by norm_num, fun x ↦ by simp; ring_nf; rfl,
      fun x ↦ by simp; ring_nf; rfl⟩
  have hM2 : IsMetricOperator ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 / 2) (1 / 2) :=
    ⟨fun x y ↦ by simp; ring, by norm_num, fun x ↦ by simp; ring_nf; rfl,
      fun x ↦ by simp; ring_nf; rfl⟩
  have hM : IsMetricOperator M (1 / 2) 2 := by
    simpa only [show min (2 : ℝ) (1 / 2) = 1 / 2 by norm_num,
      show max (2 : ℝ) (1 / 2) = 2 by norm_num] using hM1.prod hM2
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp.1) h0; norm_num [x₀] at h1
  have hK_zero : (0 : WithLp 2 (ℝ × ℝ)) ∈ K := ⟨le_rfl, le_rfl⟩
  have hK_closed : IsClosed K :=
    (isClosed_Ici.prod isClosed_Ici).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hK_conv : Convex ℝ K := fun _ hz₁ _ hz₂ _ _ ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hz₁.1) (mul_nonneg hb hz₂.1),
      add_nonneg (mul_nonneg ha hz₁.2) (mul_nonneg hb hz₂.2)⟩
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, hK_zero⟩ hK_closed hK_conv
  have hA_nt : (A 0).Nontrivial := by
    refine ⟨0, ⟨hK_zero, fun y _ ↦ by simp⟩, WithLp.toLp 2 (-1, -1),
      ⟨hK_zero, fun y hy ↦ ?_⟩, fun h0 ↦ ?_⟩
    · rw [sub_zero, WithLp.prod_inner_apply]
      have hy1 : 0 ≤ y.ofLp.1 := hy.1; have hy2 : 0 ≤ y.ofLp.2 := hy.2
      simp only [RCLike.inner_apply, conj_trivial]; linarith
    · have h1 := congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp.1) h0.symm; norm_num at h1
  have hC : IsDualMetricCocoercive hM 2 C := by
    rw [isDualMetricCocoercive_iff_isMetricCocoercive_metricInv (by norm_num)]
    have hIdCoc : IsCocoercive 1 C := fun x y ↦ by simp [C]
    simpa only [show (2 : ℝ)⁻¹ = 1 * (1 / 2) by norm_num] using
      isMetricCocoercive_comp_metricInv_of_isCocoercive hM zero_le_one hIdCoc
  have hZeroSet : zeroSet (opAdd A (ofFun C)) = {0} := by
    ext z; rw [mem_zeroSet_iff, mem_opAdd_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rw [mem_ofFun_iff] at hv; dsimp only [C] at hv; subst v
      have hu_eq : u = -z := eq_neg_of_add_eq_zero_left huv; dsimp only [A] at hu
      rw [hu_eq, VariationalAnalysis.convexNormalCone_def, Set.mem_ofPred_eq] at hu
      have h0 := hu.2 0 hK_zero
      rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg ‖z‖)))
    · subst hz; exact ⟨0, ⟨hK_zero, fun y _ ↦ by simp⟩, 0, rfl, add_zero 0⟩
  have hf : LambdaSeqAssum (Set.Ioi (-1)) f := lambdaSeqAssum_rpow (by norm_num) (by norm_num)
  have hsc : SpecialCaseParamsAssum (Set.Ioi (-1)) f 2 3 (1 / 4) (1 / 4) (1 / 2) (1 / 2) κ :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, hf,
      fun _ ↦ ⟨by norm_num [κ], by norm_num [κ]⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1 := fun n ↦ by
    have hfn_sq : f n ^ 2 = 1 + (n : ℝ) := by
      dsimp only [f]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hfn1_sq : f ((n : ℝ) + 1) ^ 2 = 2 + (n : ℝ) := by
      dsimp only [f]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; ring
    rw [div_pow, hfn1_sq, hfn_sq]; dsimp only [κ]
    rw [div_mul_eq_mul_div, div_le_one (by positivity : 0 < 1 + (n : ℝ))]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htop : Tendsto (fun n : ℕ ↦ f n) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  exact ⟨hM, by norm_num, hx₀_ne, hA_nt, hA, hC, hZeroSet, hsc, hbound, by norm_num,
    deriv_rpow_one_add_zero_lt_one (by norm_num), htop⟩

end JointNonVacuity

/-! ### Parallel-Safeguarding Errata Counterexamples -/

section Counterexamples

/-- Counterexample to the unweighted parallel-safeguarding quantitative residual bound when the
factor $(f(n + 1) / f(n))^2$ is omitted: on $H = \mathbb{R}$ with $M = \mathrm{id}$,
$A = N_{\{0\}}$, $C = 0$, $\beta = 0$, $\hat{\beta} = 1 / 2$, $\gamma = 1$,
$\lambda_0 = 1 / 2$, $\varepsilon = 1 / 2$, $\varepsilon_0 = 19 / 100 > 0$,
$\kappa_n = 9 / 10$, $f(x) = 1 + x$, $x_0 = 1$, and $x_\star = 0$, every unweighted parameter
hypothesis holds, yet at $n = 2$ the residual bound fails strictly
($4721929 / 23040000 > 8 / 45$). -/
theorem erratum_prop_convergence_sc_i_counterexample :
    let hM := isMetricOperator_id (H := ℝ)
    let A : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone ({0} : Set ℝ)
    let C : ℝ → ℝ := 0
    let f : ℝ → ℝ := fun x ↦ 1 + x
    let κ : ℕ → ℝ := fun _ ↦ 9 / 10
    let lam : ℕ → ℝ := fun k ↦ f k * (1 / 2)
    IsMaximalMonotone A ∧ IsDualMetricCocoercive hM 0 C ∧
      (0 : ℝ) ∈ zeroSet (opAdd A (ofFun C)) ∧
      SpecialCaseParamsAssum Set.univ f 0 (1 / 2) (1 / 2) (19 / 100) (1 / 2) 1 κ ∧
      (0 : ℝ) < 19 / 100 ∧ Tendsto (fun n : ℕ ↦ f n) atTop atTop ∧
      ¬ (metricNorm (ContinuousLinearMap.id ℝ ℝ)
          (scP hM A C 1 1 lam (1 / 2) κ 2 - scX hM A C 1 1 lam (1 / 2) κ 2 +
            ((f (2 : ℕ) - 1) / f (2 : ℕ)) •
              (scX hM A C 1 1 lam (1 / 2) κ 2 - scPPrev hM A C 1 1 lam (1 / 2) κ 2) -
            ((2 - 1 * (1 / 2 : ℝ) - 2 * (1 / 2)) / (4 - 1 * (1 / 2 : ℝ) - 2 * (1 / 2))) •
              scU hM A C 1 1 lam (1 / 2) κ 2) ^ 2 ≤
        2 * metricNorm (ContinuousLinearMap.id ℝ ℝ) (scY hM A C 1 1 lam (1 / 2) κ 0 - 0) ^ 2 /
          ((4 - 1 * (1 / 2 : ℝ) - 2 * (1 / 2)) * (1 / 2) * f (2 : ℕ) ^ 2)) := by
  intro hM A C f κ lam
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hC : IsDualMetricCocoercive hM 0 C := isDualMetricCocoercive_zero_fun hM
  have hxs : (0 : ℝ) ∈ zeroSet (opAdd A (ofFun C)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    exact ⟨0, ⟨rfl, fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩, 0, rfl, add_zero 0⟩
  have hsc : SpecialCaseParamsAssum Set.univ f 0 (1 / 2) (1 / 2) (19 / 100) (1 / 2) 1 κ :=
    ⟨by norm_num, by norm_num, by norm_num, le_rfl, lambdaSeqAssum_one_add,
      fun _ ↦ ⟨by norm_num [κ], by norm_num [κ]⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have htop : Tendsto (fun n : ℕ ↦ f n) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hres0 : ∀ z : ℝ, precondResolvent (ContinuousLinearMap.id ℝ ℝ) A 1 z = 0 := fun z ↦ by
    symm; rw [hA.eq_precondResolvent_iff hM zero_lt_one]; dsimp only [A]
    rw [VariationalAnalysis.convexNormalCone_def, Set.mem_ofPred_eq]
    exact ⟨rfl, fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩
  have hp0 : ∀ k : ℕ, scP hM A C 1 1 lam (1 / 2) κ k = 0 := fun k ↦ by rw [scP_eq, hres0]
  have hx1 : scX hM A C 1 1 lam (1 / 2) κ 1 = 1 / 2 := by
    rw [scX_succ, scX_zero, hp0 0, scY_zero, scYPrev_zero, scPPrev_zero]; norm_num [lam, f]
  have hu1 : scU hM A C 1 1 lam (1 / 2) κ 1 = -9 / 8 := by
    rw [scU_succ, hp0 0, scX_zero, scPPrev_zero, scU_zero]; norm_num [lam, f, κ]
  have hy1 : scY hM A C 1 1 lam (1 / 2) κ 1 = -3 / 8 := by
    rw [scY_eq, hx1, scYPrev_succ, scY_zero, hu1]; norm_num [lam, f]
  have hx2 : scX hM A C 1 1 lam (1 / 2) κ 2 = 11 / 8 := by
    rw [scX_succ, hx1, hp0 1, hy1, scYPrev_succ, scY_zero, scPPrev_succ, hp0 0]
    norm_num [lam, f]
  have hu2 : scU hM A C 1 1 lam (1 / 2) κ 2 = -9 / 320 := by
    rw [scU_succ, hp0 1, hx1, scPPrev_succ, hp0 0, hu1]; norm_num [lam, f, κ]
  refine ⟨hA, hC, hxs, hsc, by norm_num, htop, ?_⟩
  rw [metricNorm_sq hM, metricNorm_sq hM, hp0 2, hx2, scPPrev_succ, hp0 1, hu2, scY_zero]
  simp only [ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  norm_num [f]

private lemma hasDerivAt_one_add_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + t / 2) (1 / 2) x := by
  simpa using ((hasDerivAt_id x).div_const (2 : ℝ)).const_add (1 : ℝ)

private lemma deriv_one_add_half_zero : deriv (fun x : ℝ ↦ 1 + x / 2) 0 = 1 / 2 :=
  (hasDerivAt_one_add_half 0).deriv

private lemma lambdaSeqAssum_one_add_half :
    LambdaSeqAssum Set.univ (fun x : ℝ ↦ 1 + x / 2) where
  ici_subset_interior := by simp
  differentiableOn_interior := by
    rw [interior_univ]
    exact fun x _ ↦ (hasDerivAt_one_add_half x).differentiableAt.differentiableWithinAt
  concaveOn := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    have heq : a * (1 + x / 2) + b * (1 + y / 2) = 1 + (a * x + b * y) / 2 := by
      calc a * (1 + x / 2) + b * (1 + y / 2) = (a + b) + (a * x + b * y) / 2 := by ring
        _ = 1 + (a * x + b * y) / 2 := by rw [hab]
    exact heq.le⟩
  monotoneOn := fun _ _ _ _ hxy ↦ by linarith
  map_zero := by norm_num
  deriv_zero_nonneg := by rw [deriv_one_add_half_zero]; norm_num
  deriv_zero_le_one := by rw [deriv_one_add_half_zero]; norm_num

/-- Counterexample to unweighted parallel-safeguarding residual-square summability when the
factor $(f(n + 1) / f(n))^2$ is omitted: on $H = \mathbb{R}$ with $M = \mathrm{id}$,
$A = 0$, $C = \mathrm{id}$, $\beta = 1$, $\hat{\beta} = 2 > \beta$, $\gamma = 1$,
$\lambda_0 = 1 / 2$, $\varepsilon = 1 / 2$, $\varepsilon_0 = 0$, $\kappa_n = 1$,
$f(x) = 1 + x / 2$ ($f'(0) = 1 / 2 < 1$), and $x_0 = 1$, every unweighted parameter hypothesis
holds, yet $\|p_n - y_n\|^2 = y_n^2$ diverges by comparison with the harmonic series. -/
theorem erratum_prop_convergence_sc_ii_counterexample :
    let hM := isMetricOperator_id (H := ℝ)
    let A : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
    let C : ℝ → ℝ := id
    let f : ℝ → ℝ := fun x ↦ 1 + x / 2
    let κ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun k ↦ f k * (1 / 2)
    IsMaximalMonotone A ∧ IsDualMetricCocoercive hM 1 C ∧
      (zeroSet (opAdd A (ofFun C))).Nonempty ∧
      SpecialCaseParamsAssum Set.univ f 1 2 (1 / 2) 0 (1 / 2) 1 κ ∧
      (1 : ℝ) < 2 ∧ deriv f 0 < 1 ∧
      ¬ Summable (fun n : ℕ ↦ ‖scP hM A C 1 1 lam 2 κ n - scY hM A C 1 1 lam 2 κ n‖ ^ 2) := by
  intro hM A C f κ lam
  have hA : IsMaximalMonotone A := isMaximalMonotone_zero
  have hC : IsDualMetricCocoercive hM 1 C := fun x y ↦ by
    rw [metricInv_id, metricNorm_sq hM, ContinuousLinearMap.id_apply, one_mul]; simp [C]
  have hZero : (zeroSet (opAdd A (ofFun C))).Nonempty :=
    ⟨0, by rw [mem_zeroSet_iff, mem_opAdd_iff]; exact ⟨0, rfl, 0, rfl, add_zero 0⟩⟩
  have hsc : SpecialCaseParamsAssum Set.univ f 1 2 (1 / 2) 0 (1 / 2) 1 κ :=
    ⟨by norm_num, le_rfl, by norm_num, zero_le_one, lambdaSeqAssum_one_add_half,
      fun _ ↦ ⟨by norm_num [κ], by norm_num [κ]⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hf' : deriv f 0 < 1 := by rw [deriv_one_add_half_zero]; norm_num
  refine ⟨hA, hC, hZero, hsc, by norm_num, hf', fun hsum ↦ ?_⟩
  have hp0_raw : ∀ n : ℕ, scP hM A C 1 1 lam 2 κ n = 0 := fun n ↦ by
    rw [scP_eq, metricInv_id]
    simp only [C, id_eq, ContinuousLinearMap.id_apply, one_smul, sub_self]
    exact (hA.precondResolvent_eq_self_iff hM zero_lt_one).mpr (by simp [A, zeroSet_ofFun])
  set x : ℕ → ℝ := scX hM A C 1 1 lam 2 κ
  set y : ℕ → ℝ := scY hM A C 1 1 lam 2 κ
  set u : ℕ → ℝ := scU hM A C 1 1 lam 2 κ
  have hlam_eq : ∀ n : ℕ, lam n = ((n : ℝ) + 2) / 4 := fun n ↦ by dsimp only [lam, f]; ring
  have hlam0 : lam 0 = 1 / 2 := by norm_num [lam, f]
  have hx1 : x 1 = 1 / 2 := by
    dsimp only [x]
    rw [scX_succ, scX_zero, hp0_raw 0, scY_zero, scYPrev_zero, scPPrev_zero, hlam0]; norm_num
  have hu1 : u 1 = -1 / 2 := by
    dsimp only [u]
    rw [scU_succ, hp0_raw 0, scX_zero, scPPrev_zero, scU_zero, hlam0]; norm_num [κ]
  have hy_step : ∀ k : ℕ, (((k : ℝ) + 1) + 2) * y (k + 1) =
      2 * x (k + 1) + ((k : ℝ) + 1) * y k + (((k : ℝ) + 1) + 2) * u (k + 1) := fun k ↦ by
    have hyk : y (k + 1) = x (k + 1) +
        ((lam (k + 1) - lam 0) / lam (k + 1)) * (y k - x (k + 1)) + u (k + 1) := by
      dsimp only [y, x, u]; rw [scY_eq, scYPrev_succ, smul_eq_mul]
    have hlamk : lam (k + 1) = (((k : ℝ) + 1) + 2) / 4 := by
      simpa [Nat.cast_add, Nat.cast_one] using hlam_eq (k + 1)
    rw [hyk, hlamk, hlam0]; field_simp [(by positivity : ((k : ℝ) + 1) + 2 ≠ 0)]; ring
  have hxu_step : ∀ k : ℕ,
      x (k + 2) = (1 / 2) * x (k + 1) - ((((k : ℝ) + 1) + 2) / 4) * u (k + 1) ∧
        u (k + 2) = -(1 / (((k : ℝ) + 1) + 2)) * x (k + 1) + (1 / 2) * u (k + 1) := fun k ↦ by
    have hlamk : lam (k + 1) = (((k : ℝ) + 1) + 2) / 4 := by
      simpa [Nat.cast_add, Nat.cast_one] using hlam_eq (k + 1)
    refine ⟨?_, ?_⟩
    · have hxk : x (k + 2) = x (k + 1) + lam (k + 1) * (0 - y (k + 1)) +
          (lam (k + 1) - lam 0) * (y k - 0) := by
        dsimp only [x, y]
        rw [scX_succ, hp0_raw (k + 1), scYPrev_succ, scPPrev_succ, hp0_raw k,
          smul_eq_mul, smul_eq_mul]
      rw [hxk, hlamk, hlam0]; linarith [hy_step k]
    · have huk : u (k + 2) = (1 / 2) * (0 - x (k + 1) +
          ((lam (k + 1) - lam 0) / lam (k + 1)) * (x (k + 1) - 0) - (-1) * u (k + 1)) := by
        dsimp only [u, x]
        rw [scU_succ, hp0_raw (k + 1), scPPrev_succ, hp0_raw k, hlam0]
        simp only [κ, smul_eq_mul]; ring
      rw [huk, hlamk, hlam0]; field_simp [(by positivity : ((k : ℝ) + 1) + 2 ≠ 0)]; ring
  have hrec : ∀ k : ℕ,
      u (k + 1) = -(2 / (((k : ℝ) + 1) + 1)) * x (k + 1) ∧
        x (k + 2) = ((2 * ((k : ℝ) + 1) + 3) / (2 * ((k : ℝ) + 1) + 2)) * x (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨hx2, _⟩ := hxu_step 0; rw [hx1, hu1] at hx2 ⊢; exact ⟨by norm_num, by linarith⟩
    | succ m ih =>
      obtain ⟨hu_m, hx_m⟩ := ih; obtain ⟨_, hu_m2⟩ := hxu_step m
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      have hu_next : u (m + 2) = -(2 / ((((m : ℝ) + 1) + 1) + 1)) * x (m + 2) := by
        rw [hu_m2, hu_m, hx_m]
        field_simp [(by positivity : ((m : ℝ) + 1) + 1 ≠ 0),
          (by positivity : ((m : ℝ) + 1) + 2 ≠ 0), (by positivity : 2 * ((m : ℝ) + 1) + 2 ≠ 0)]
        ring
      obtain ⟨hx_m3, _⟩ := hxu_step (m + 1)
      have hx_next : x (m + 3) =
          ((2 * (((m : ℝ) + 1) + 1) + 3) / (2 * (((m : ℝ) + 1) + 1) + 2)) * x (m + 2) := by
        rw [hx_m3, hcast, hu_next]
        field_simp [(by positivity : (((m : ℝ) + 1) + 1) + 1 ≠ 0),
          (by positivity : 2 * (((m : ℝ) + 1) + 1) + 2 ≠ 0)]; ring
      rw [hcast]; exact ⟨hu_next, hx_next⟩
  have hx_pos_sq : ∀ k : ℕ, 0 < x (k + 1) ∧ x (k + 1) ≤ x (k + 2) ∧
      (((k : ℝ) + 1) + 1) / 8 ≤ x (k + 1) ^ 2 := fun k ↦ by
    induction k with
    | zero =>
      have hx2 := (hrec 0).2; rw [hx1] at hx2 ⊢; exact ⟨by norm_num, by linarith, by norm_num⟩
    | succ m ih =>
      obtain ⟨hpos_m, _, hsq_m⟩ := ih
      have hx_m2 := (hrec m).2; have hx_m3 := (hrec (m + 1)).2
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      have hrat_gt_one : 1 < (2 * ((m : ℝ) + 1) + 3) / (2 * ((m : ℝ) + 1) + 2) :=
        (one_lt_div (by positivity)).mpr (by linarith)
      have hpos_next : 0 < x (m + 2) := by
        rw [hx_m2]; exact mul_pos (zero_lt_one.trans hrat_gt_one) hpos_m
      have hrat_ge_one : 1 ≤ (2 * (((m : ℝ) + 1) + 1) + 3) / (2 * (((m : ℝ) + 1) + 1) + 2) :=
        (one_le_div (by positivity)).mpr (by linarith)
      have hle_next : x (m + 2) ≤ x (m + 3) := by
        rw [hx_m3, hcast]; exact le_mul_of_one_le_left hpos_next.le hrat_ge_one
      have hsq_next : (((m + 1 : ℕ) : ℝ) + 1 + 1) / 8 ≤ x (m + 2) ^ 2 := by
        rw [hcast, hx_m2, mul_pow]
        have hstep_sq : ((((m : ℝ) + 1) + 1) + 1) / 8 ≤
            ((2 * ((m : ℝ) + 1) + 3) / (2 * ((m : ℝ) + 1) + 2)) ^ 2 *
              ((((m : ℝ) + 1) + 1) / 8) := by
          have hd : 0 < (2 * ((m : ℝ) + 1) + 2) ^ 2 * 8 := by positivity
          rw [div_pow, div_mul_div_comm, le_div_iff₀ hd]; nlinarith
        exact hstep_sq.trans (mul_le_mul_of_nonneg_left hsq_m (sq_nonneg _))
      exact ⟨hpos_next, hle_next, hsq_next⟩
  have hx_mono : ∀ {a b : ℕ}, a ≤ b → x (a + 1) ≤ x (b + 1) := by
    intro a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (hx_pos_sq (a + d)).2.1
  let S : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * ((n : ℝ) + 2) * y n
  have hS_step : ∀ k : ℕ, S (k + 1) = S k - 2 * x (k + 1) := fun k ↦ by
    dsimp only [S]; rw [Nat.cast_add_one]
    calc (((k : ℝ) + 1) + 1) * (((k : ℝ) + 1) + 2) * y (k + 1)
        = (((k : ℝ) + 1) + 1) * ((((k : ℝ) + 1) + 2) * y (k + 1)) := by ring
      _ = (((k : ℝ) + 1) + 1) *
            (2 * x (k + 1) + ((k : ℝ) + 1) * y k + (((k : ℝ) + 1) + 2) * u (k + 1)) := by
            rw [hy_step k]
      _ = ((k : ℝ) + 1) * ((k : ℝ) + 2) * y k +
            (((k : ℝ) + 1) + 1) * (2 * x (k + 1) + (((k : ℝ) + 1) + 2) * u (k + 1)) := by ring
      _ = ((k : ℝ) + 1) * ((k : ℝ) + 2) * y k - 2 * x (k + 1) := by
            rw [(hrec k).1]; field_simp [(by positivity : ((k : ℝ) + 1) + 1 ≠ 0)]; ring
  have hS0 : S 0 = 2 := by dsimp only [S, y]; rw [scY_zero]; norm_num
  have hS3 : S 3 = -41 / 24 := by
    have hx2 : x 2 = 5 / 8 := by have h := (hrec 0).2; rw [hx1] at h; norm_num at h; exact h
    have hx3 : x 3 = 35 / 48 := by have h := (hrec 1).2; rw [hx2] at h; norm_num at h; exact h
    rw [hS_step 2, hS_step 1, hS_step 0, hS0, hx1, hx2, hx3]; norm_num
  have hS_neg_mono : ∀ {a b : ℕ}, a ≤ b → -S a ≤ -S b := by
    intro a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega, hS_step (a + d)]
      linarith [(hx_pos_sq (a + d)).1]
  have hS_iter : ∀ (m j : ℕ), -S (m + 1) + 2 * (j : ℝ) * x (m + 1) ≤ -S (m + 1 + j) := by
    intro m j; induction j with
    | zero => simp
    | succ j ih =>
      have hxm : x (m + 1) ≤ x (m + 1 + j + 1) := hx_mono (by omega : m ≤ m + 1 + j)
      rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, hS_step (m + 1 + j), Nat.cast_add_one]
      linarith
  have hy_subseq_lb : ∀ k : ℕ,
      (1 / 72 : ℝ) * (1 / ((k + 4 : ℕ) : ℝ)) ≤ y (2 * (k + 3)) ^ 2 := fun k ↦ by
    set m : ℕ := k + 3
    have hm_ge3 : 3 ≤ m := Nat.le_add_left 3 k
    have hSm_pos : 0 < -S m := by have h := hS_neg_mono hm_ge3; rw [hS3] at h; linarith
    have hiter := hS_iter (k + 2) m
    rw [show k + 2 + 1 + m = 2 * m by omega, show k + 2 + 1 = m by omega] at hiter
    have hxm_sq : ((m : ℝ) + 1) / 8 ≤ x m ^ 2 := by
      have h := (hx_pos_sq (k + 2)).2.2; rw [show k + 2 + 1 = m by omega] at h
      exact le_trans (by dsimp only [m]; push_cast; linarith) h
    have hS2m_lb : 2 * (m : ℝ) * x m ≤ -S (2 * m) := by linarith
    have hS2m_sq : (m : ℝ) ^ 2 * ((m : ℝ) + 1) / 2 ≤ S (2 * m) ^ 2 := by
      have hxm_nn : 0 ≤ x m := by
        have h := (hx_pos_sq (k + 2)).1; rw [show k + 2 + 1 = m by omega] at h; exact h.le
      have hsq1 := pow_le_pow_left₀ (by positivity) hS2m_lb 2; rw [neg_sq] at hsq1
      calc (m : ℝ) ^ 2 * ((m : ℝ) + 1) / 2
          = 4 * (m : ℝ) ^ 2 * (((m : ℝ) + 1) / 8) := by ring
        _ ≤ 4 * (m : ℝ) ^ 2 * x m ^ 2 := mul_le_mul_of_nonneg_left hxm_sq (by positivity)
        _ = (2 * (m : ℝ) * x m) ^ 2 := by ring
        _ ≤ S (2 * m) ^ 2 := hsq1
    have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm_ge3
    have hcoeff_ub : ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) ^ 2 ≤
        36 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      have h1 : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ≤ 6 * (m : ℝ) * ((m : ℝ) + 1) := by
        nlinarith
      linarith [pow_le_pow_left₀ (by positivity) h1 2, show (6 * (m : ℝ) * ((m : ℝ) + 1)) ^ 2 =
        36 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 by ring]
    have hS2m_eq : S (2 * m) ^ 2 =
        ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) ^ 2 * y (2 * m) ^ 2 := by
      dsimp only [S]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    have hprod_le : (m : ℝ) ^ 2 * ((m : ℝ) + 1) / 2 ≤
        36 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * y (2 * m) ^ 2 :=
      hS2m_sq.trans (hS2m_eq ▸ mul_le_mul_of_nonneg_right hcoeff_ub (sq_nonneg _))
    have hcancel : 1 / 2 ≤ 36 * ((m : ℝ) + 1) * y (2 * m) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (by positivity : 0 < (m : ℝ) ^ 2 * ((m : ℝ) + 1))
    have hk4_eq : ((k + 4 : ℕ) : ℝ) = (m : ℝ) + 1 := by dsimp only [m]; push_cast; ring
    rw [hk4_eq, mul_one_div, div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)]; linarith
  have hsum_y : Summable (fun n : ℕ ↦ y n ^ 2) := hsum.congr fun n ↦ by
    rw [hp0_raw n, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 3)) := fun a b hab ↦ by
    dsimp at hab; omega
  have hsum_sub : Summable (fun k : ℕ ↦ y (2 * (k + 3)) ^ 2) := hsum_y.comp_injective hinj
  have hsum_harm_scaled : Summable (fun k : ℕ ↦ (1 / 72 : ℝ) * (1 / ((k + 4 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hy_subseq_lb hsum_sub
  have hsum_shift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 4 : ℕ) : ℝ)) := by
    simpa [mul_assoc] using hsum_harm_scaled.mul_left 72
  exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 4).mp hsum_shift)

/-- Counterexample showing why the Section 5 remark requires `+ (C p_n - C y_n)` rather than
`- C (y_n - p_n)`: on `H = ℝ` with `M = id`, `A = 0`, affine `1`-cocoercive `C x = x - 1`,
`x₀ = 1 ∈ zer(A + C)`, `γ = 1`, `lam₀ = 1 / 2`, `hbeta = 2`, `f = 1`, and `κ = 0`, all standing
and weighted safeguarding hypotheses hold with `y_n = p_n = 1` for every `n`, yet
`(1 / γ) • M (y_n - p_n) - C (y_n - p_n) = 1 ∉ (A + C) p_n` and `M (y_n - p_n) - C (y_n - p_n)`
does not converge to `0`. -/
theorem erratum_remark_scP_affine_shift_counterexample :
    ∃ (M : ℝ →L[ℝ] ℝ) (lMin lMax : ℝ) (hM : IsMetricOperator M lMin lMax)
      (A : ℝ → Set ℝ) (C : ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℝ)
      (β hbeta ε ε₀ lam₀ γ : ℝ) (κ : ℕ → ℝ) (x₀ : ℝ),
      IsMaximalMonotone A ∧ IsDualMetricCocoercive hM β C ∧
      SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ ∧
      (∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1) ∧
      (zeroSet (opAdd A (ofFun C))).Nonempty ∧ β < hbeta ∧ deriv f 0 < 1 ∧
      (∀ n : ℕ, (1 / γ) • M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
          C (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) ∉
        opAdd A (ofFun C) (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n)) ∧
      ¬ Tendsto (fun n : ℕ ↦ M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
          C (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n)) atTop (𝓝 0) := by
  let M := ContinuousLinearMap.id ℝ ℝ
  let hM : IsMetricOperator M 1 1 := isMetricOperator_id
  let A : ℝ → Set ℝ := ofFun 0
  let C : ℝ → ℝ := fun x ↦ x - 1
  let f : ℝ → ℝ := fun _ ↦ 1
  let κ : ℕ → ℝ := fun _ ↦ 0
  let lam : ℕ → ℝ := fun k ↦ f k * (1 / 2)
  have hC : IsDualMetricCocoercive hM 1 C := fun x y ↦ by
    rw [show C x - C y = x - y by dsimp only [C]; ring, metricInv_id, metricNorm_sq hM,
      ContinuousLinearMap.id_apply, one_mul]
  have hsc : SpecialCaseParamsAssum Set.univ f 1 2 (1 / 2) (1 / 2) (1 / 2) 1 κ :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, lambdaSeqAssum_const_one,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h1_zero : (1 : ℝ) ∈ zeroSet (opAdd A (ofFun C)) :=
    ⟨0, rfl, 0, (show C 1 = 0 by norm_num [C]).symm, add_zero 0⟩
  have hfix : precondFBStep hM A C 1 1 = 1 :=
    (isMaximalMonotone_zero.isFixedPt_precondFBStep_iff hM C zero_lt_one).mpr h1_zero
  have hstate : ∀ k : ℕ, scX hM A C 1 1 lam 2 κ k = 1 ∧ scYPrev hM A C 1 1 lam 2 κ k = 1 ∧
      scPPrev hM A C 1 1 lam 2 κ k = 1 ∧ scU hM A C 1 1 lam 2 κ k = 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      have hy : scY hM A C 1 1 lam 2 κ m = 1 := by rw [scY_eq, ih.1, ih.2.1, ih.2.2.2]; simp
      have hp : scP hM A C 1 1 lam 2 κ m = 1 := by rw [scP_eq_precondFBStep, hy, hfix]
      have hx : scX hM A C 1 1 lam 2 κ (m + 1) = 1 := by
        rw [scX_succ, ih.1, ih.2.1, ih.2.2.1, hy, hp]; simp
      have hu : scU hM A C 1 1 lam 2 κ (m + 1) = 0 := by rw [scU_succ]; simp [κ]
      exact ⟨hx, (scYPrev_succ ..).trans hy, (scPPrev_succ ..).trans hp, hu⟩
  have hyp : ∀ n : ℕ, scY hM A C 1 1 lam 2 κ n = 1 ∧ scP hM A C 1 1 lam 2 κ n = 1 := fun n ↦
    ⟨(scYPrev_succ ..).symm.trans (hstate (n + 1)).2.1,
      (scPPrev_succ ..).symm.trans (hstate (n + 1)).2.2.1⟩
  refine ⟨M, 1, 1, hM, A, C, Set.univ, f, 1, 2, 1 / 2, 1 / 2, 1 / 2, 1, κ, 1,
    isMaximalMonotone_zero, hC, hsc, fun _ ↦ by simp [κ], ⟨1, h1_zero⟩, by norm_num,
    deriv_const_one_zero_lt_one, fun n ↦ ?_, ?_⟩
  · obtain ⟨hy, hp⟩ := hyp n
    rw [hy, hp]; rintro ⟨u, hu, v, hv, huv⟩
    simp only [A, C, mem_ofFun_iff] at hu hv
    subst hu hv; norm_num at huv
  · intro htend
    have hconst : (fun n : ℕ ↦ M (scY hM A C 1 1 lam 2 κ n - scP hM A C 1 1 lam 2 κ n) -
        C (scY hM A C 1 1 lam 2 κ n - scP hM A C 1 1 lam 2 κ n)) = fun _ ↦ (1 : ℝ) := by
      ext n; obtain ⟨hy, hp⟩ := hyp n; rw [hy, hp]; norm_num [M, C]
    rw [hconst] at htend
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend tendsto_const_nhds
    norm_num at h01

end Counterexamples

end Papers.arxiv_2208_05498
