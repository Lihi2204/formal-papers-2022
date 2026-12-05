module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Shared Definitions and Analytic Preliminaries for Symmetric (Optimistic) NPG

Core definitions and shared analytic lemmas for Pattathil, Zhang, and Ozdaglar, *Symmetric
(Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `softmax`, `softmax_pos`, `isProbDist_softmax`, `softmax_add_const`, `log_softmax`,
  `abs_log_softmax_sub_le`, `discreteKLDiv_softmax_le`: tabular softmax parameterization via
  `ProbabilityTheory.gibbsWeight 1`.
* `shannonEntropy`, `negShannonEntropy`, `isStronglyConvexWrt_l1NormVec_negShannonEntropy`:
  Shannon entropy and its strong convexity on `{p | IsProbDist p}` via
  `GameTheory.shiftedNegEntropy`.
* `l1NormVec_sq_le_two_mul_discreteKLDiv`, `l2Dist_sq_le_two_mul_discreteKLDiv`, `pairKL`,
  `profileKL`: discrete Pinsker inequality and multi-player KL divergence.
* `vecInner`, `l2NormSq`, `matrixFrobSq`, `matrixFrobNorm`, `matrixPayoff`,
  `entrRegMatrixPayoff`, `existsUnique_entrRegMatrixSaddle`,
  `entrRegMatrixPayoff_saddle_iff_softmax`, `entrRegMatrixPayoff_sub_saddle_eq`,
  `entrRegMatrixValue_mem_Icc`: Euclidean/Frobenius norms and entropy-regularized matrix games.
* `lyapunov_param_step_half`, `lyapunov_param_step_wide`, `lyapunov_seq_decay`,
  `lyapunov_linf_step`: shared Lyapunov contraction lemmas for last-iterate parameter convergence.

## Source correspondence

`Formulation.tex` (`\eqref{equ:zs_matrix_original}`,
`\eqref{equ:policy_para_matrix}`, `\eqref{prob:entr_reg_matrix}`) and
`Tabular_Matrix.tex` (`\eqref{prob:entr_reg_matrix_policy}`).

## Formalization Notes

None in this foundational definitions module; source discrepancies are documented in
`README.md#formalization-notes` and `Papers/arxiv_2210_12812/Errata.lean`.
-/

@[expose] public section

open Filter Set Topology ProbabilityTheory MeasureTheory InformationTheory GameTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Softmax parameterization -/

section Softmax
variable {A : Type*} [Fintype A]

/-- Softmax policy `g_θ(a) = exp(θ a) / ∑ a', exp(θ a')`, instantiated as
`ProbabilityTheory.gibbsWeight 1 θ`. -/
noncomputable def softmax (θ : A → ℝ) (a : A) : ℝ :=
  ProbabilityTheory.gibbsWeight 1 θ a

/-- Definitional equality for `softmax`. -/
theorem softmax_def (θ : A → ℝ) :
    softmax θ = fun a ↦ Real.exp (θ a) / ∑ b : A, Real.exp (θ b) := by
  ext a; simp [softmax, ProbabilityTheory.gibbsWeight_def]

/-- Pointwise evaluation formula for `softmax`. -/
theorem softmax_apply (θ : A → ℝ) (a : A) :
    softmax θ a = Real.exp (θ a) / ∑ b : A, Real.exp (θ b) := by
  simp [softmax, ProbabilityTheory.gibbsWeight_def]

/-- Every coordinate of `softmax θ` is strictly positive on a nonempty finite type. -/
theorem softmax_pos [Nonempty A] (θ : A → ℝ) (a : A) : 0 < softmax θ a :=
  ProbabilityTheory.gibbsWeight_pos 1 θ a

/-- Every coordinate of `softmax θ` is nonnegative. -/
theorem softmax_nonneg (θ : A → ℝ) (a : A) : 0 ≤ softmax θ a :=
  ProbabilityTheory.gibbsWeight_nonneg 1 θ a

/-- The coordinates of `softmax θ` sum to `1` on a nonempty finite type. -/
theorem sum_softmax [Nonempty A] (θ : A → ℝ) : ∑ a : A, softmax θ a = 1 :=
  ProbabilityTheory.sum_gibbsWeight 1 θ

/-- `softmax θ` is a probability distribution on any nonempty finite type. -/
theorem isProbDist_softmax [Nonempty A] (θ : A → ℝ) : IsProbDist (softmax θ) :=
  isProbDist_iff.mpr ⟨softmax_nonneg θ, sum_softmax θ⟩

/-- `softmax 0` is the uniform distribution on a finite type. -/
@[simp] theorem softmax_zero (a : A) :
    softmax (0 : A → ℝ) a = (Fintype.card A : ℝ)⁻¹ := by
  simp [softmax_apply]

/-- Adding a constant vector does not change the softmax policy. -/
theorem softmax_add_const (θ : A → ℝ) (c : ℝ) :
    softmax (fun a ↦ θ a + c) = softmax θ := by
  ext a
  simp only [softmax_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Log-softmax identity `log (softmax θ a) = θ a - log (∑ b, exp (θ b))`. -/
theorem log_softmax [Nonempty A] (θ : A → ℝ) (a : A) :
    Real.log (softmax θ a) = θ a - Real.log (∑ b : A, Real.exp (θ b)) := by
  have hsum : 0 < ∑ b : A, Real.exp (θ b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos (θ b)) Finset.univ_nonempty
  rw [softmax_apply, Real.log_div (Real.exp_ne_zero _) hsum.ne', Real.log_exp]

/-- Two parameter vectors induce the same softmax policy iff they differ by a constant shift. -/
theorem softmax_eq_iff_exists_const [Nonempty A] {θ₁ θ₂ : A → ℝ} :
    softmax θ₁ = softmax θ₂ ↔ ∃ c : ℝ, ∀ a, θ₁ a = θ₂ a + c := by
  constructor
  · intro h
    refine ⟨Real.log (∑ b, Real.exp (θ₁ b)) - Real.log (∑ b, Real.exp (θ₂ b)), fun a ↦ ?_⟩
    have hlog : Real.log (softmax θ₁ a) = Real.log (softmax θ₂ a) :=
      congrArg (fun f ↦ Real.log (f a)) h
    rw [log_softmax, log_softmax] at hlog
    linarith
  · rintro ⟨c, hc⟩
    have hfun : θ₁ = fun a ↦ θ₂ a + c := funext hc
    rw [hfun, softmax_add_const]

/-- A probability distribution equals `softmax θ` iff it is proportional to `exp (θ a)`. -/
theorem eq_softmax_iff_proportional [Nonempty A] {p : A → ℝ} (hp : IsProbDist p) (θ : A → ℝ) :
    p = softmax θ ↔ ∃ c : ℝ, 0 < c ∧ ∀ a, p a = c * Real.exp (θ a) := by
  constructor
  · intro h
    have hsum : 0 < ∑ b : A, Real.exp (θ b) :=
      Finset.sum_pos (fun b _ ↦ Real.exp_pos (θ b)) Finset.univ_nonempty
    refine ⟨(∑ b : A, Real.exp (θ b))⁻¹, inv_pos.mpr hsum, fun a ↦ ?_⟩
    rw [h, softmax_apply, div_eq_inv_mul]
  · rintro ⟨c, hc, hprop⟩
    have hsum : ∑ b : A, Real.exp (θ b) = c⁻¹ := by
      have h1 : 1 = c * ∑ b : A, Real.exp (θ b) := by
        rw [← hp.sum_eq_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ hprop a
      field_simp [hc.ne'] at h1 ⊢
      linarith
    ext a
    rw [softmax_apply, hprop a, hsum, div_inv_eq_mul, mul_comm]

/-- A strictly positive probability distribution is recovered by taking softmax of its logarithm. -/
theorem softmax_log_eq [Nonempty A] {p : A → ℝ} (hp : IsProbDist p) (hpos : ∀ a, 0 < p a) :
    softmax (fun a ↦ Real.log (p a)) = p := by
  symm
  rw [eq_softmax_iff_proportional hp]
  refine ⟨1, one_pos, fun a ↦ ?_⟩
  rw [one_mul, Real.exp_log (hpos a)]

/-- Log-sum-exp is `1`-Lipschitz with respect to the sup norm `‖θ - θ'‖`. -/
theorem abs_log_sum_exp_sub_le [Nonempty A] (θ θ' : A → ℝ) :
    |Real.log (∑ b : A, Real.exp (θ b)) - Real.log (∑ b : A, Real.exp (θ' b))| ≤ ‖θ - θ'‖ := by
  have h1 : ∀ u v : A → ℝ,
      Real.log (∑ b : A, Real.exp (u b)) - Real.log (∑ b : A, Real.exp (v b)) ≤ ‖u - v‖ := by
    intro u v
    have hsum_v : 0 < ∑ b : A, Real.exp (v b) :=
      Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hle : ∑ b : A, Real.exp (u b) ≤ Real.exp ‖u - v‖ * ∑ b : A, Real.exp (v b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hb : |u b - v b| ≤ ‖u - v‖ := by
        simpa [Pi.sub_apply] using norm_le_pi_norm (u - v) b
      linarith [(abs_le.mp hb).2]
    have hsum_u : 0 < ∑ b : A, Real.exp (u b) :=
      Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hlog := Real.log_le_log hsum_u hle
    rw [Real.log_mul (Real.exp_ne_zero _) hsum_v.ne', Real.log_exp] at hlog
    linarith
  rw [abs_le]
  exact ⟨by linarith [h1 θ' θ, norm_sub_rev θ θ'], h1 θ θ'⟩

/-- Coordinatewise log-softmax difference is bounded by `2 * ‖θ - θ'‖`. -/
theorem abs_log_softmax_sub_le [Nonempty A] (θ θ' : A → ℝ) (a : A) :
    |Real.log (softmax θ a) - Real.log (softmax θ' a)| ≤ 2 * ‖θ - θ'‖ := by
  rw [log_softmax, log_softmax]
  have hrew : (θ a - Real.log (∑ b, Real.exp (θ b))) - (θ' a - Real.log (∑ b, Real.exp (θ' b))) =
      (θ a - θ' a) - (Real.log (∑ b, Real.exp (θ b)) - Real.log (∑ b, Real.exp (θ' b))) := by ring
  rw [hrew]
  have ha : |θ a - θ' a| ≤ ‖θ - θ'‖ := by
    simpa [Pi.sub_apply] using norm_le_pi_norm (θ - θ') a
  have hlse := abs_log_sum_exp_sub_le θ θ'
  calc |θ a - θ' a - (Real.log (∑ b, Real.exp (θ b)) - Real.log (∑ b, Real.exp (θ' b)))|
      ≤ |θ a - θ' a| + |Real.log (∑ b, Real.exp (θ b)) - Real.log (∑ b, Real.exp (θ' b))| :=
        abs_sub _ _
    _ ≤ ‖θ - θ'‖ + ‖θ - θ'‖ := add_le_add ha hlse
    _ = 2 * ‖θ - θ'‖ := by ring

end Softmax

/-! ### 2. Shannon entropy and negative entropy -/

section Entropy
variable {A : Type*} [Fintype A]

/-- Shannon entropy `H(p) = -∑ a, p a * log (p a) = ∑ a, Real.negMulLog (p a)`. -/
noncomputable def shannonEntropy (p : A → ℝ) : ℝ :=
  ∑ a : A, Real.negMulLog (p a)

/-- Definitional equality for `shannonEntropy`. -/
theorem shannonEntropy_def : shannonEntropy (A := A) = fun p ↦ ∑ a : A, Real.negMulLog (p a) := rfl

/-- Pointwise formula for `shannonEntropy`. -/
theorem shannonEntropy_apply (p : A → ℝ) : shannonEntropy p = ∑ a : A, Real.negMulLog (p a) := rfl

/-- Negative-sum formula `H(p) = -∑ a, p a * log (p a)`. -/
theorem shannonEntropy_eq_neg_sum_mul_log (p : A → ℝ) :
    shannonEntropy p = -∑ a : A, p a * Real.log (p a) := by
  simp [shannonEntropy_apply, Real.negMulLog_def, Finset.sum_neg_distrib]

/-- Bridge between `shannonEntropy` and `GameTheory.shiftedNegEntropy`. -/
theorem shannonEntropy_eq_log_card_sub_shiftedNegEntropy (p : A → ℝ) :
    shannonEntropy p = Real.log (Fintype.card A) - GameTheory.shiftedNegEntropy p := by
  rw [shannonEntropy_eq_neg_sum_mul_log, GameTheory.shiftedNegEntropy_apply]
  ring

/-- `shannonEntropy` is continuous on `A → ℝ`. -/
theorem continuous_shannonEntropy : Continuous (shannonEntropy (A := A)) := by
  have h : shannonEntropy (A := A) =
      fun p ↦ Real.log (Fintype.card A) - GameTheory.shiftedNegEntropy p :=
    funext shannonEntropy_eq_log_card_sub_shiftedNegEntropy
  rw [h]
  exact continuous_const.sub GameTheory.continuous_shiftedNegEntropy

/-- Shannon entropy is nonnegative on the probability simplex. -/
theorem shannonEntropy_nonneg {p : A → ℝ} (hp : IsProbDist p) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy_eq_log_card_sub_shiftedNegEntropy]
  linarith [GameTheory.shiftedNegEntropy_le_log_card hp]

/-- Shannon entropy is bounded above by `log |A|` on the probability simplex. -/
theorem shannonEntropy_le_log_card {p : A → ℝ} (hp : IsProbDist p) :
    shannonEntropy p ≤ Real.log (Fintype.card A) := by
  rw [shannonEntropy_eq_log_card_sub_shiftedNegEntropy]
  linarith [GameTheory.shiftedNegEntropy_nonneg hp]

/-- Shannon entropy of the uniform distribution equals `log |A|`. -/
@[simp] theorem shannonEntropy_uniform [Nonempty A] :
    shannonEntropy (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) = Real.log (Fintype.card A) := by
  rw [shannonEntropy_eq_log_card_sub_shiftedNegEntropy, GameTheory.shiftedNegEntropy_uniform,
    sub_zero]

/-- Negative Shannon entropy `-H(p) = ∑ a, p a * log (p a)`. -/
noncomputable def negShannonEntropy (p : A → ℝ) : ℝ :=
  -shannonEntropy p

/-- Definitional equality for `negShannonEntropy`. -/
theorem negShannonEntropy_def : negShannonEntropy (A := A) = fun p ↦ -shannonEntropy p := rfl

/-- Sum formula `negShannonEntropy p = ∑ a, p a * log (p a)`. -/
theorem negShannonEntropy_eq_sum (p : A → ℝ) :
    negShannonEntropy p = ∑ a : A, p a * Real.log (p a) := by
  rw [negShannonEntropy, shannonEntropy_eq_neg_sum_mul_log, neg_neg]

/-- Relation `negShannonEntropy p = shiftedNegEntropy p - log |A|`. -/
theorem negShannonEntropy_eq_shifted_sub (p : A → ℝ) :
    negShannonEntropy p = GameTheory.shiftedNegEntropy p - Real.log (Fintype.card A) := by
  rw [negShannonEntropy, shannonEntropy_eq_log_card_sub_shiftedNegEntropy]
  ring

/-- `negShannonEntropy` is continuous on `A → ℝ`. -/
theorem continuous_negShannonEntropy : Continuous (negShannonEntropy (A := A)) :=
  continuous_shannonEntropy.neg

/-- `negShannonEntropy` is `1`-strongly convex wrt `l1NormVec` on `{p | IsProbDist p}`. -/
theorem isStronglyConvexWrt_l1NormVec_negShannonEntropy :
    TauCeti.IsStronglyConvexWrt {p : A → ℝ | IsProbDist p} GameTheory.l1NormVec 1
      negShannonEntropy := by
  refine ⟨GameTheory.convex_isProbDist, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hsc := GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy.2 hp hq ha hb hab
  simp only [negShannonEntropy_eq_shifted_sub]
  have hconst : a * Real.log (Fintype.card A) + b * Real.log (Fintype.card A) =
      Real.log (Fintype.card A) := by rw [← add_mul, hab, one_mul]
  linarith

end Entropy

/-! ### 3. Discrete KL divergence, Pinsker's inequality, and Euclidean/Frobenius norms -/

section KLAndNorms
variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]

/-- Inner product `∑ a, u a * v a` on `A → ℝ`. -/
def vecInner (u v : A → ℝ) : ℝ := ∑ a : A, u a * v a

/-- Definitional equality for `vecInner`. -/
theorem vecInner_def : vecInner (A := A) = fun u v ↦ ∑ a : A, u a * v a := rfl

/-- Pointwise sum formula for `vecInner`. -/
theorem vecInner_apply (u v : A → ℝ) : vecInner u v = ∑ a : A, u a * v a := rfl

/-- Symmetry of `vecInner`. -/
theorem vecInner_comm (u v : A → ℝ) : vecInner u v = vecInner v u :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left linearity of `vecInner` wrt addition. -/
theorem vecInner_add_left (u₁ u₂ v : A → ℝ) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by
  simp only [vecInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right linearity of `vecInner` wrt addition. -/
theorem vecInner_add_right (u v₁ v₂ : A → ℝ) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by
  simp only [vecInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left linearity of `vecInner` wrt subtraction. -/
theorem vecInner_sub_left (u₁ u₂ v : A → ℝ) :
    vecInner (u₁ - u₂) v = vecInner u₁ v - vecInner u₂ v := by
  simp only [vecInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right linearity of `vecInner` wrt subtraction. -/
theorem vecInner_sub_right (u v₁ v₂ : A → ℝ) :
    vecInner u (v₁ - v₂) = vecInner u v₁ - vecInner u v₂ := by
  simp only [vecInner_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left homogeneity of `vecInner`. -/
theorem vecInner_smul_left (c : ℝ) (u v : A → ℝ) : vecInner (c • u) v = c * vecInner u v := by
  simp only [vecInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right homogeneity of `vecInner`. -/
theorem vecInner_smul_right (c : ℝ) (u v : A → ℝ) : vecInner u (c • v) = c * vecInner u v := by
  rw [vecInner_comm, vecInner_smul_left, vecInner_comm]

/-- A constant vector is orthogonal to the difference of any two probability distributions. -/
theorem vecInner_const_sub_eq_zero (c : ℝ) {p q : A → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    vecInner (fun _ ↦ c) (p - q) = 0 := by
  simp only [vecInner_apply, Pi.sub_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hp.sum_eq_one, hq.sum_eq_one, sub_self, mul_zero]

/-- Squared Euclidean ($\ell^2$) norm `∑ a, (v a)^2` on `A → ℝ`. -/
def l2NormSq (v : A → ℝ) : ℝ := ∑ a : A, v a ^ 2

/-- Definitional equality for `l2NormSq`. -/
theorem l2NormSq_def : l2NormSq (A := A) = fun v ↦ ∑ a : A, v a ^ 2 := rfl

/-- Sum formula for `l2NormSq`. -/
theorem l2NormSq_apply (v : A → ℝ) : l2NormSq v = ∑ a : A, v a ^ 2 := rfl

/-- `l2NormSq v` is nonnegative. -/
theorem l2NormSq_nonneg (v : A → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `l2NormSq 0 = 0`. -/
@[simp] theorem l2NormSq_zero : l2NormSq (0 : A → ℝ) = 0 := by simp [l2NormSq_apply]

/-- `l2NormSq v = 0 ↔ v = 0`. -/
@[simp] theorem l2NormSq_eq_zero_iff {v : A → ℝ} : l2NormSq v = 0 ↔ v = 0 := by
  rw [l2NormSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun a ↦ sq_eq_zero_iff.mp (h a (Finset.mem_univ a)),
    fun h a _ ↦ by simp [h]⟩

/-- Scaling identity `l2NormSq (c • v) = c^2 * l2NormSq v`. -/
theorem l2NormSq_smul (c : ℝ) (v : A → ℝ) : l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  simp only [l2NormSq_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- `l2NormSq (u - v) = l2Dist u v ^ 2`. -/
theorem l2NormSq_sub_eq_l2Dist_sq (u v : A → ℝ) : l2NormSq (u - v) = l2Dist u v ^ 2 := by
  rw [l2Dist_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), l2NormSq_apply]
  rfl

/-- Expansion `l2NormSq (u + v) = l2NormSq u + 2 * vecInner u v + l2NormSq v`. -/
theorem l2NormSq_add (u v : A → ℝ) :
    l2NormSq (u + v) = l2NormSq u + 2 * vecInner u v + l2NormSq v := by
  simp only [l2NormSq_apply, vecInner_apply, Pi.add_apply, add_sq, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring_nf

/-- Cauchy–Schwarz inequality `(vecInner u v)^2 ≤ l2NormSq u * l2NormSq v`. -/
theorem vecInner_sq_le_l2NormSq_mul (u v : A → ℝ) :
    vecInner u v ^ 2 ≤ l2NormSq u * l2NormSq v := by
  simpa [vecInner_apply, l2NormSq_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Cauchy–Schwarz inequality `|vecInner u v| ≤ √(l2NormSq u) * √(l2NormSq v)`. -/
theorem abs_vecInner_le_sqrt_l2NormSq (u v : A → ℝ) :
    |vecInner u v| ≤ Real.sqrt (l2NormSq u) * Real.sqrt (l2NormSq v) := by
  rw [← Real.sqrt_mul (l2NormSq_nonneg u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (vecInner_sq_le_l2NormSq_mul u v)

/-- `‖v‖ ^ 2 ≤ l2NormSq v` (sup norm squared bounded by `ℓ²` norm squared). -/
theorem pi_norm_sq_le_l2NormSq (v : A → ℝ) : ‖v‖ ^ 2 ≤ l2NormSq v := by
  have hle : ‖v‖ ≤ Real.sqrt (l2NormSq v) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro a
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ ↦ sq_nonneg (v b)) (Finset.mem_univ a))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (l2NormSq v) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hle 2
    _ = l2NormSq v := Real.sq_sqrt (l2NormSq_nonneg v)

/-- `l2NormSq v ≤ l1NormVec v ^ 2`. -/
theorem l2NormSq_le_l1NormVec_sq (v : A → ℝ) : l2NormSq v ≤ GameTheory.l1NormVec v ^ 2 := by
  have h1 : l2Dist v 0 ≤ 2 * tvDistVec v 0 := l2Dist_le_two_mul_tvDistVec v 0
  have h2 : l2Dist v 0 = Real.sqrt (l2NormSq v) := by
    simp [l2Dist_apply, l2NormSq_apply]
  have h3 : 2 * tvDistVec v 0 = GameTheory.l1NormVec v := by
    rw [← GameTheory.l1NormVec_eq_two_mul_tvDistVec v 0, sub_zero]
  rw [h2, h3] at h1
  calc l2NormSq v = Real.sqrt (l2NormSq v) ^ 2 := (Real.sq_sqrt (l2NormSq_nonneg v)).symm
    _ ≤ GameTheory.l1NormVec v ^ 2 := by
        nlinarith [Real.sqrt_nonneg (l2NormSq v), GameTheory.l1NormVec_nonneg v]

/-- `l2Dist p q ^ 2 ≤ l1NormVec (p - q) ^ 2`. -/
theorem l2Dist_sq_le_l1NormVec_sq (p q : A → ℝ) :
    l2Dist p q ^ 2 ≤ GameTheory.l1NormVec (p - q) ^ 2 := by
  rw [← l2NormSq_sub_eq_l2Dist_sq]
  exact l2NormSq_le_l1NormVec_sq (p - q)

/-- Log-difference expansion of `discreteKLDiv` when `q` is strictly positive. -/
theorem discreteKLDiv_eq_sum_log_sub {p q : A → ℝ} (hq : ∀ a, 0 < q a) :
    discreteKLDiv p q = ∑ a : A, p a * (Real.log (p a) - Real.log (q a)) := by
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : p a = 0
  · simp [hp]
  · rw [Real.log_div hp (hq a).ne']

/-- Entropy form `discreteKLDiv p q = -H(p) - ∑ a, p a * log (q a)` for strictly positive `q`. -/
theorem discreteKLDiv_eq_neg_shannonEntropy_sub {p q : A → ℝ} (hq : ∀ a, 0 < q a) :
    discreteKLDiv p q = -shannonEntropy p - vecInner p (fun a ↦ Real.log (q a)) := by
  rw [discreteKLDiv_eq_sum_log_sub hq, shannonEntropy_eq_neg_sum_mul_log, vecInner_apply, neg_neg,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- KL divergence against the uniform distribution equals `log |A| - H(p)`. -/
theorem discreteKLDiv_uniform_right [Nonempty A] {p : A → ℝ} (hp : IsProbDist p) :
    discreteKLDiv p (fun _ ↦ (Fintype.card A : ℝ)⁻¹) =
      Real.log (Fintype.card A) - shannonEntropy p := by
  have hpos : ∀ _a : A, 0 < (Fintype.card A : ℝ)⁻¹ := fun _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [discreteKLDiv_eq_neg_shannonEntropy_sub hpos, vecInner_apply, Real.log_inv]
  simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  ring

/-- KL divergence against the uniform distribution is at most `log |A|`. -/
theorem discreteKLDiv_uniform_right_le [Nonempty A] {p : A → ℝ} (hp : IsProbDist p) :
    discreteKLDiv p (fun _ ↦ (Fintype.card A : ℝ)⁻¹) ≤ Real.log (Fintype.card A) := by
  rw [discreteKLDiv_uniform_right hp]
  linarith [shannonEntropy_nonneg hp]

/-- KL divergence between two softmax distributions is bounded by `2 * ‖θ - θ'‖`. -/
theorem discreteKLDiv_softmax_le [Nonempty A] (θ θ' : A → ℝ) :
    discreteKLDiv (softmax θ) (softmax θ') ≤ 2 * ‖θ - θ'‖ := by
  rw [discreteKLDiv_eq_sum_log_sub (softmax_pos θ')]
  calc ∑ a : A, softmax θ a * (Real.log (softmax θ a) - Real.log (softmax θ' a))
      ≤ ∑ a : A, softmax θ a * (2 * ‖θ - θ'‖) := by
        refine Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_log_softmax_sub_le θ θ' a))
            (softmax_nonneg θ a)
    _ = 2 * ‖θ - θ'‖ := by rw [← Finset.sum_mul, sum_softmax, one_mul]

/-- **Discrete Pinsker inequality**: `‖p - q‖₁² ≤ 2 * KL(p ‖ q)` on finite probability
distributions, proved from `TauCeti.etvDist_sq_le_two_mul_klDiv`. -/
theorem l1NormVec_sq_le_two_mul_discreteKLDiv {p q : A → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    GameTheory.l1NormVec (p - q) ^ 2 ≤ 2 * discreteKLDiv p q := by
  classical
  let S := {x : A // 0 < q x}
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hzq : ∀ a, ¬ 0 < q a → q a = 0 := fun a hn ↦ le_antisymm (not_lt.mp hn) (hq.nonneg a)
  have hzp : ∀ a, ¬ 0 < q a → p a = 0 := fun a hn ↦ hsupp a (hzq a hn)
  have hrest : ∀ (f : A → ℝ), (∀ a, ¬ 0 < q a → f a = 0) → ∑ x : S, f x.1 = ∑ a : A, f a := by
    intro f hf0
    have hc : ∑ x : {a : A // ¬ 0 < q a}, f x.1 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hf0 x.1 x.2
    linarith [Fintype.sum_subtype_add_sum_subtype (fun a ↦ 0 < q a) f]
  have hpS : IsProbDist (fun x : S ↦ p x.1) :=
    isProbDist_iff.mpr ⟨fun x ↦ hp.nonneg x.1, (hrest p hzp).trans hp.sum_eq_one⟩
  have hqS : IsProbDist (fun x : S ↦ q x.1) :=
    isProbDist_iff.mpr ⟨fun x ↦ hq.nonneg x.1, (hrest q hzq).trans hq.sum_eq_one⟩
  let μ := hpS.toPMF.toMeasure
  let ν := hqS.toPMF.toMeasure
  have hreal : ∀ (r : S → ℝ) (hr : IsProbDist r) (x : S), (hr.toPMF.toMeasure).real {x} = r x :=
    fun r hr x ↦ by
      rw [Measure.real, hr.toPMF.toMeasure_apply_singleton x trivial, hr.toReal_toPMF_apply]
  have hν_ne : ∀ x : S, ν {x} ≠ 0 := fun x h0 ↦ x.2.ne' <| by
    rw [← hreal _ hqS x, Measure.real, h0]; simp
  have hsum_eq : ∑ x : S, p x.1 * Real.log (p x.1 / q x.1) = discreteKLDiv p q := by
    rw [discreteKLDiv_eq_sum]
    exact hrest (fun a ↦ p a * Real.log (p a / q a)) fun a hn ↦ by simp [hzp a hn]
  have hkl_S : klDiv μ ν = ENNReal.ofReal (discreteKLDiv p q) := by
    rw [← hsum_eq, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hreal _ hpS x, hreal _ hqS x]
  have hkl_nn : 0 ≤ discreteKLDiv p q :=
    discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one hsupp
  have hetv : etvDist μ ν = ENNReal.ofReal (GameTheory.l1NormVec (p - q)) := by
    have hl1_eq : GameTheory.l1NormVec ((fun x : S ↦ p x.1) - (fun x : S ↦ q x.1)) =
        GameTheory.l1NormVec (p - q) :=
      hrest (fun a ↦ |p a - q a|) fun a hn ↦ by simp [hzp a hn, hzq a hn]
    rw [← hl1_eq, GameTheory.l1NormVec_eq_two_mul_tvDistVec, two_mul_tvDistVec_eq_tvDist hpS hqS,
      MeasureTheory.tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [hetv, hkl_S, ← ENNReal.ofReal_pow (GameTheory.l1NormVec_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hkl_nn)).mp hpin

/-- Euclidean Pinsker inequality `l2Dist p q ^ 2 ≤ 2 * KL(p ‖ q)`. -/
theorem l2Dist_sq_le_two_mul_discreteKLDiv {p q : A → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    l2Dist p q ^ 2 ≤ 2 * discreteKLDiv p q :=
  (l2Dist_sq_le_l1NormVec_sq p q).trans (l1NormVec_sq_le_two_mul_discreteKLDiv hp hq hsupp)

/-- `KL(p ‖ q) = 0 ↔ p = q` on probability distributions with `q` strictly positive. -/
theorem discreteKLDiv_eq_zero_iff {p q : A → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpos : ∀ a, 0 < q a) : discreteKLDiv p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hpin := l1NormVec_sq_le_two_mul_discreteKLDiv hp hq (fun a ha ↦ absurd ha (hpos a).ne')
    rw [h0, mul_zero] at hpin
    have hsq : GameTheory.l1NormVec (p - q) ^ 2 = 0 := le_antisymm hpin (sq_nonneg _)
    exact sub_eq_zero.mp (GameTheory.l1NormVec_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; exact discreteKLDiv_self p

/-- Joint KL divergence `KL((p₁, q₁) ‖ (p₂, q₂)) = KL(p₁ ‖ p₂) + KL(q₁ ‖ q₂)` for a two-player
policy pair. -/
noncomputable def pairKL (z₁ z₂ : (A → ℝ) × (B → ℝ)) : ℝ :=
  discreteKLDiv z₁.1 z₂.1 + discreteKLDiv z₁.2 z₂.2

/-- Definitional equality for `pairKL`. -/
theorem pairKL_def (z₁ z₂ : (A → ℝ) × (B → ℝ)) :
    pairKL z₁ z₂ = discreteKLDiv z₁.1 z₂.1 + discreteKLDiv z₁.2 z₂.2 := rfl

/-- `pairKL` is nonnegative on probability distribution pairs with absolute continuity. -/
theorem pairKL_nonneg {z₁ z₂ : (A → ℝ) × (B → ℝ)}
    (h11 : IsProbDist z₁.1) (h12 : IsProbDist z₁.2)
    (h21 : IsProbDist z₂.1) (h22 : IsProbDist z₂.2)
    (hs1 : ∀ a, z₂.1 a = 0 → z₁.1 a = 0) (hs2 : ∀ b, z₂.2 b = 0 → z₁.2 b = 0) :
    0 ≤ pairKL z₁ z₂ :=
  add_nonneg (discreteKLDiv_nonneg h11.nonneg h21.nonneg h11.sum_eq_one h21.sum_eq_one hs1)
    (discreteKLDiv_nonneg h12.nonneg h22.nonneg h12.sum_eq_one h22.sum_eq_one hs2)

/-- `pairKL z z = 0`. -/
@[simp] theorem pairKL_self (z : (A → ℝ) × (B → ℝ)) : pairKL z z = 0 := by
  simp [pairKL]

/-- Multi-player profile KL divergence `∑ i, KL(z₁ i ‖ z₂ i)`. -/
noncomputable def profileKL (z₁ z₂ : ι → A → ℝ) : ℝ :=
  ∑ i : ι, discreteKLDiv (z₁ i) (z₂ i)

/-- Definitional equality for `profileKL`. -/
theorem profileKL_def (z₁ z₂ : ι → A → ℝ) :
    profileKL z₁ z₂ = ∑ i : ι, discreteKLDiv (z₁ i) (z₂ i) := rfl

/-- `profileKL z z = 0`. -/
@[simp] theorem profileKL_self (z : ι → A → ℝ) : profileKL z z = 0 := by
  simp [profileKL]

/-- `profileKL` is nonnegative on strategy profiles with absolute continuity. -/
theorem profileKL_nonneg {z₁ z₂ : ι → A → ℝ}
    (h1 : ∀ i, IsProbDist (z₁ i)) (h2 : ∀ i, IsProbDist (z₂ i))
    (hs : ∀ i a, z₂ i a = 0 → z₁ i a = 0) : 0 ≤ profileKL z₁ z₂ :=
  Finset.sum_nonneg fun i _ ↦
    discreteKLDiv_nonneg (h1 i).nonneg (h2 i).nonneg (h1 i).sum_eq_one (h2 i).sum_eq_one (hs i)

/-- Product Pinsker inequality `∑ i, l2Dist (z₁ i) (z₂ i) ^ 2 ≤ 2 * profileKL z₁ z₂`. -/
theorem sum_l2Dist_sq_le_two_mul_profileKL {z₁ z₂ : ι → A → ℝ}
    (h1 : ∀ i, IsProbDist (z₁ i)) (h2 : ∀ i, IsProbDist (z₂ i))
    (hs : ∀ i a, z₂ i a = 0 → z₁ i a = 0) :
    ∑ i : ι, l2Dist (z₁ i) (z₂ i) ^ 2 ≤ 2 * profileKL z₁ z₂ := by
  rw [profileKL_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ l2Dist_sq_le_two_mul_discreteKLDiv (h1 i) (h2 i) (hs i)

/-- Squared Frobenius norm `∑ a, ∑ b, (Q a b)^2`. -/
def matrixFrobSq (Q : Matrix A B ℝ) : ℝ := ∑ a : A, ∑ b : B, Q a b ^ 2

/-- Definitional equality for `matrixFrobSq`. -/
theorem matrixFrobSq_def (Q : Matrix A B ℝ) : matrixFrobSq Q = ∑ a : A, ∑ b : B, Q a b ^ 2 := rfl

/-- `matrixFrobSq Q` is nonnegative. -/
theorem matrixFrobSq_nonneg (Q : Matrix A B ℝ) : 0 ≤ matrixFrobSq Q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `matrixFrobSq Qᵀ = matrixFrobSq Q`. -/
@[simp] theorem matrixFrobSq_transpose (Q : Matrix A B ℝ) : matrixFrobSq Qᵀ = matrixFrobSq Q := by
  rw [matrixFrobSq_def, matrixFrobSq_def, Finset.sum_comm]
  rfl

/-- Frobenius norm `‖Q‖_F = √(∑ a, ∑ b, (Q a b)^2)`. -/
noncomputable def matrixFrobNorm (Q : Matrix A B ℝ) : ℝ := Real.sqrt (matrixFrobSq Q)

/-- Definitional equality for `matrixFrobNorm`. -/
theorem matrixFrobNorm_def (Q : Matrix A B ℝ) : matrixFrobNorm Q = Real.sqrt (matrixFrobSq Q) := rfl

/-- `matrixFrobNorm Q` is nonnegative. -/
theorem matrixFrobNorm_nonneg (Q : Matrix A B ℝ) : 0 ≤ matrixFrobNorm Q := Real.sqrt_nonneg _

/-- `matrixFrobNorm Q ^ 2 = matrixFrobSq Q`. -/
theorem matrixFrobNorm_sq (Q : Matrix A B ℝ) : matrixFrobNorm Q ^ 2 = matrixFrobSq Q :=
  Real.sq_sqrt (matrixFrobSq_nonneg Q)

/-- `matrixFrobNorm Qᵀ = matrixFrobNorm Q`. -/
@[simp] theorem matrixFrobNorm_transpose (Q : Matrix A B ℝ) :
    matrixFrobNorm Qᵀ = matrixFrobNorm Q := by
  simp [matrixFrobNorm_def]

/-- Entrywise bound `|Q a b| ≤ ‖Q‖` (under `Matrix.Norms.Elementwise`). -/
theorem abs_matrix_entry_le_norm (Q : Matrix A B ℝ) (a : A) (b : B) : |Q a b| ≤ ‖Q‖ := by
  have h1 : ‖Q a‖ ≤ ‖Q‖ := norm_le_pi_norm Q a
  have h2 : |Q a b| ≤ ‖Q a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q a) b
  exact h2.trans h1

/-- Entrywise matrix-vector bound `|(Q *ᵥ v) a| ≤ ‖Q‖ * l1NormVec v`. -/
theorem abs_mulVec_apply_le (Q : Matrix A B ℝ) (v : B → ℝ) (a : A) :
    |(Q *ᵥ v) a| ≤ ‖Q‖ * GameTheory.l1NormVec v := by
  rw [Matrix.mulVec, dotProduct, GameTheory.l1NormVec_apply, Finset.mul_sum]
  calc |∑ b : B, Q a b * v b|
      ≤ ∑ b : B, |Q a b * v b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : B, |Q a b| * |v b| := Finset.sum_congr rfl fun b _ ↦ abs_mul _ _
    _ ≤ ∑ b : B, ‖Q‖ * |v b| := Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_right (abs_matrix_entry_le_norm Q a b) (abs_nonneg _)

/-- Sup-norm matrix-vector bound `‖Q *ᵥ v‖ ≤ ‖Q‖ * l1NormVec v`. -/
theorem pi_norm_mulVec_le (Q : Matrix A B ℝ) (v : B → ℝ) :
    ‖Q *ᵥ v‖ ≤ ‖Q‖ * GameTheory.l1NormVec v := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg Q) (GameTheory.l1NormVec_nonneg v))]
  intro a
  simpa [Real.norm_eq_abs] using abs_mulVec_apply_le Q v a

/-- `ℓ²` norm squared bound `l2NormSq (Q *ᵥ v) ≤ |A| * ‖Q‖² * ‖v‖₁²`. -/
theorem l2NormSq_mulVec_le_card_mul_maxNorm_sq (Q : Matrix A B ℝ) (v : B → ℝ) :
    l2NormSq (Q *ᵥ v) ≤ (Fintype.card A : ℝ) * ‖Q‖ ^ 2 * GameTheory.l1NormVec v ^ 2 := by
  rw [l2NormSq_apply]
  calc ∑ a : A, (Q *ᵥ v) a ^ 2
      ≤ ∑ _a : A, (‖Q‖ * GameTheory.l1NormVec v) ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_mulVec_apply_le Q v a) 2
    _ = (Fintype.card A : ℝ) * ‖Q‖ ^ 2 * GameTheory.l1NormVec v ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]; ring

/-- Frobenius bound `l2NormSq (Q *ᵥ v) ≤ matrixFrobSq Q * l2NormSq v`. -/
theorem l2NormSq_mulVec_le_frobSq (Q : Matrix A B ℝ) (v : B → ℝ) :
    l2NormSq (Q *ᵥ v) ≤ matrixFrobSq Q * l2NormSq v := by
  rw [l2NormSq_apply, matrixFrobSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct, l2NormSq_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ Q a b) v

/-- Frobenius-`ℓ¹` bound `l2NormSq (Q *ᵥ v) ≤ matrixFrobSq Q * ‖v‖₁²`. -/
theorem l2NormSq_mulVec_le_frobSq_mul_l1 (Q : Matrix A B ℝ) (v : B → ℝ) :
    l2NormSq (Q *ᵥ v) ≤ matrixFrobSq Q * GameTheory.l1NormVec v ^ 2 :=
  (l2NormSq_mulVec_le_frobSq Q v).trans
    (mul_le_mul_of_nonneg_left (l2NormSq_le_l1NormVec_sq v) (matrixFrobSq_nonneg Q))

/-- `‖Q‖ ≤ matrixFrobNorm Q`. -/
theorem matrixMaxNorm_le_frobNorm (Q : Matrix A B ℝ) : ‖Q‖ ≤ matrixFrobNorm Q := by
  rw [matrixFrobNorm_def]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun b ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt <|
    (Finset.single_le_sum (fun b' _ ↦ sq_nonneg (Q a b')) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a))

/-- `matrixFrobNorm Q ≤ √(|A| * |B|) * ‖Q‖`. -/
theorem matrixFrobNorm_le_sqrt_card_mul_maxNorm (Q : Matrix A B ℝ) :
    matrixFrobNorm Q ≤ Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) * ‖Q‖ := by
  rw [matrixFrobNorm_def]
  have hle : matrixFrobSq Q ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ‖Q‖ ^ 2 := by
    rw [matrixFrobSq_def]
    calc ∑ a : A, ∑ b : B, Q a b ^ 2
        ≤ ∑ _a : A, ∑ _b : B, ‖Q‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_matrix_entry_le_norm Q a b) 2
      _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ‖Q‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc Real.sqrt (matrixFrobSq Q)
      ≤ Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ‖Q‖ ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) * ‖Q‖ := by
        rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
          Real.sqrt_sq (norm_nonneg Q)]

end KLAndNorms

/-! ### 4. Regularized matrix games and saddle-point characterization -/

section RegularizedMatrixGame
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Bilinear matrix-game cost `gᵀ Q h = ∑ a, ∑ b, g a * Q a b * h b`. -/
def matrixPayoff (Q : Matrix A B ℝ) (g : A → ℝ) (h : B → ℝ) : ℝ :=
  ∑ a : A, ∑ b : B, g a * Q a b * h b

/-- Definitional equality for `matrixPayoff`. -/
theorem matrixPayoff_def (Q : Matrix A B ℝ) (g : A → ℝ) (h : B → ℝ) :
    matrixPayoff Q g h = ∑ a : A, ∑ b : B, g a * Q a b * h b := rfl

/-- `matrixPayoff Q g h = vecInner g (Q *ᵥ h)`. -/
theorem matrixPayoff_eq_vecInner_mulVec (Q : Matrix A B ℝ) (g : A → ℝ) (h : B → ℝ) :
    matrixPayoff Q g h = vecInner g (Q *ᵥ h) := by
  simp only [matrixPayoff_def, vecInner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- `matrixPayoff Q g h = vecInner (Qᵀ *ᵥ g) h`. -/
theorem matrixPayoff_eq_vecInner_transpose_mulVec (Q : Matrix A B ℝ) (g : A → ℝ) (h : B → ℝ) :
    matrixPayoff Q g h = vecInner (Qᵀ *ᵥ g) h := by
  rw [matrixPayoff_def, Finset.sum_comm]
  simp only [vecInner_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Entropy-regularized zero-sum matrix game payoff
`f_τ(g, h) = gᵀ Q h - τ H(g) + τ H(h)` (`Formulation.tex` eq. `\eqref{prob:entr_reg_matrix}`). -/
noncomputable def entrRegMatrixPayoff (Q : Matrix A B ℝ) (τ : ℝ) (g : A → ℝ) (h : B → ℝ) : ℝ :=
  matrixPayoff Q g h - τ * shannonEntropy g + τ * shannonEntropy h

/-- Definitional equality for `entrRegMatrixPayoff`. -/
theorem entrRegMatrixPayoff_def (Q : Matrix A B ℝ) (τ : ℝ) (g : A → ℝ) (h : B → ℝ) :
    entrRegMatrixPayoff Q τ g h =
      matrixPayoff Q g h - τ * shannonEntropy g + τ * shannonEntropy h := rfl

/-- Exact bridge to `GameTheory.regMatrixPayoff` using `negShannonEntropy`. -/
theorem entrRegMatrixPayoff_eq_regMatrixPayoff (Q : Matrix A B ℝ) (τ : ℝ) :
    entrRegMatrixPayoff Q τ =
      GameTheory.regMatrixPayoff negShannonEntropy negShannonEntropy τ Q := by
  ext g h
  simp only [entrRegMatrixPayoff_def, matrixPayoff_def, GameTheory.regMatrixPayoff_apply,
    negShannonEntropy]
  ring

/-- Existence and uniqueness of the saddle point `(g*, h*)` of `entrRegMatrixPayoff Q τ` on the
product simplex for every `τ > 0`. -/
theorem existsUnique_entrRegMatrixSaddle [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃! gh : (A → ℝ) × (B → ℝ), IsProbDist gh.1 ∧ IsProbDist gh.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (entrRegMatrixPayoff Q τ) gh.1 gh.2 := by
  rw [entrRegMatrixPayoff_eq_regMatrixPayoff]
  exact GameTheory.existsUnique_isSaddlePointOn_regMatrixPayoff one_pos hτ
    isStronglyConvexWrt_l1NormVec_negShannonEntropy
    isStronglyConvexWrt_l1NormVec_negShannonEntropy Q
    continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn

/-- Canonical unique saddle point `(g*, h*)` of `entrRegMatrixPayoff Q τ`. -/
noncomputable def entrRegMatrixSaddle (Q : Matrix A B ℝ) (τ : ℝ) : (A → ℝ) × (B → ℝ) :=
  GameTheory.regMatrixSaddle negShannonEntropy negShannonEntropy τ Q

/-- Definitional equality for `entrRegMatrixSaddle`. -/
theorem entrRegMatrixSaddle_def (Q : Matrix A B ℝ) (τ : ℝ) :
    entrRegMatrixSaddle Q τ =
      GameTheory.regMatrixSaddle negShannonEntropy negShannonEntropy τ Q := rfl

/-- Canonical minimax value of `entrRegMatrixPayoff Q τ`. -/
noncomputable def entrRegMatrixValue (Q : Matrix A B ℝ) (τ : ℝ) : ℝ :=
  GameTheory.regMatrixValue negShannonEntropy negShannonEntropy τ Q

/-- Definitional equality for `entrRegMatrixValue`. -/
theorem entrRegMatrixValue_def (Q : Matrix A B ℝ) (τ : ℝ) :
    entrRegMatrixValue Q τ =
      GameTheory.regMatrixValue negShannonEntropy negShannonEntropy τ Q := rfl

/-- Specification of `entrRegMatrixSaddle` for `τ ≥ 0`. -/
theorem entrRegMatrixSaddle_spec [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsProbDist (entrRegMatrixSaddle Q τ).1 ∧ IsProbDist (entrRegMatrixSaddle Q τ).2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (entrRegMatrixPayoff Q τ)
        (entrRegMatrixSaddle Q τ).1 (entrRegMatrixSaddle Q τ).2 := by
  rw [entrRegMatrixSaddle, entrRegMatrixPayoff_eq_regMatrixPayoff]
  exact GameTheory.regMatrixSaddle_spec hτ Q continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn
    (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
    (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)

/-- Exact variational identity for `min_{p ∈ Δ} ⟨c, p⟩ - τ H(p)`: its gap above `softmax (-c/τ)`
equals `τ * KL(p ‖ softmax (-c/τ))`. -/
theorem linear_sub_tau_entropy_sub_softmax [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (c : A → ℝ) {p : A → ℝ} (hp : IsProbDist p) :
    (vecInner c p - τ * shannonEntropy p) -
        (vecInner c (softmax (fun a ↦ -c a / τ)) -
          τ * shannonEntropy (softmax (fun a ↦ -c a / τ))) =
      τ * discreteKLDiv p (softmax (fun a ↦ -c a / τ)) := by
  set pStar := softmax (fun a ↦ -c a / τ)
  have hpStar : IsProbDist pStar := isProbDist_softmax _
  have hlog : ∀ a, Real.log (pStar a) = -c a / τ - Real.log (∑ b, Real.exp (-c b / τ)) :=
    fun a ↦ log_softmax _ a
  have hkl : discreteKLDiv p pStar =
      -shannonEntropy p - vecInner p (fun a ↦ Real.log (pStar a)) :=
    discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos _)
  have hkl_self : discreteKLDiv pStar pStar = 0 := discreteKLDiv_self pStar
  have hkl_self' : 0 = -shannonEntropy pStar - vecInner pStar (fun a ↦ Real.log (pStar a)) := by
    rw [← hkl_self, discreteKLDiv_eq_neg_shannonEntropy_sub (softmax_pos _)]
  have hinner : ∀ q : A → ℝ, IsProbDist q →
      τ * vecInner q (fun a ↦ Real.log (pStar a)) =
        -vecInner c q - τ * Real.log (∑ b, Real.exp (-c b / τ)) := by
    intro q hq
    simp only [vecInner_apply, hlog, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : ∑ a : A, τ * (q a * (-c a / τ)) = -∑ a : A, c a * q a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      field_simp [hτ.ne']
    have h2 : ∑ a : A, τ * (q a * Real.log (∑ b, Real.exp (-c b / τ))) =
        τ * Real.log (∑ b, Real.exp (-c b / τ)) := by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, mul_one]
    rw [h1, h2]
  rw [hkl, mul_sub, hinner p hp]
  have hstar_val : τ * shannonEntropy pStar =
      vecInner c pStar + τ * Real.log (∑ b, Real.exp (-c b / τ)) := by
    have h0 : 0 = τ * (-shannonEntropy pStar - vecInner pStar (fun a ↦ Real.log (pStar a))) := by
      rw [← hkl_self', mul_zero]
    rw [mul_sub, hinner pStar hpStar] at h0
    linarith
  linarith

/-- **Softmax characterization of regularized matrix-game saddle points**: for `τ > 0`, `(g, h)`
on the product simplex is a saddle point of `entrRegMatrixPayoff Q τ` iff
`g = softmax (-Q h / τ)` and `h = softmax (Qᵀ g / τ)`. -/
theorem entrRegMatrixPayoff_saddle_iff_softmax [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) {g : A → ℝ} {h : B → ℝ} (hg : IsProbDist g) (hh : IsProbDist h) :
    IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (entrRegMatrixPayoff Q τ) g h ↔
      g = softmax (fun a ↦ -(Q *ᵥ h) a / τ) ∧ h = softmax (fun b ↦ (Qᵀ *ᵥ g) b / τ) := by
  set gBar := softmax (fun a ↦ -(Q *ᵥ h) a / τ)
  set hBar := softmax (fun b ↦ (Qᵀ *ᵥ g) b / τ)
  constructor
  · intro hs
    have hmin : entrRegMatrixPayoff Q τ g h ≤ entrRegMatrixPayoff Q τ gBar h :=
      hs gBar (isProbDist_softmax _) h hh
    have hgap_g := linear_sub_tau_entropy_sub_softmax hτ (Q *ᵥ h) hg
    have hle_g : τ * discreteKLDiv g gBar ≤ 0 := by
      simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_mulVec] at hmin
      rw [vecInner_comm g, vecInner_comm gBar] at hmin
      linarith
    have hkl_g0 : discreteKLDiv g gBar = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hle_g hτ)
      (discreteKLDiv_nonneg hg.nonneg (isProbDist_softmax _).nonneg hg.sum_eq_one
        (isProbDist_softmax _).sum_eq_one fun a ha ↦ absurd ha (softmax_pos _ a).ne')
    have hg_eq : g = gBar :=
      (discreteKLDiv_eq_zero_iff hg (isProbDist_softmax _) (softmax_pos _)).mp hkl_g0
    have hmax : entrRegMatrixPayoff Q τ g hBar ≤ entrRegMatrixPayoff Q τ g h :=
      hs g hg hBar (isProbDist_softmax _)
    have hgap_h := linear_sub_tau_entropy_sub_softmax hτ (-(Qᵀ *ᵥ g)) hh
    have hneg_eq : (fun b ↦ -(-(Qᵀ *ᵥ g)) b / τ) = fun b ↦ (Qᵀ *ᵥ g) b / τ := by
      ext b; simp
    rw [hneg_eq] at hgap_h
    have hle_h : τ * discreteKLDiv h hBar ≤ 0 := by
      simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_transpose_mulVec] at hmax
      have hvn : ∀ q : B → ℝ, vecInner (-(Qᵀ *ᵥ g)) q = -vecInner (Qᵀ *ᵥ g) q := fun q ↦ by
        simp [vecInner_apply, Finset.sum_neg_distrib]
      rw [hvn h, hvn hBar] at hgap_h
      linarith
    have hkl_h0 : discreteKLDiv h hBar = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hle_h hτ)
      (discreteKLDiv_nonneg hh.nonneg (isProbDist_softmax _).nonneg hh.sum_eq_one
        (isProbDist_softmax _).sum_eq_one fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have hh_eq : h = hBar :=
      (discreteKLDiv_eq_zero_iff hh (isProbDist_softmax _) (softmax_pos _)).mp hkl_h0
    exact ⟨hg_eq, hh_eq⟩
  · rintro ⟨hg_eq, hh_eq⟩ g' hg' h' hh'
    dsimp only [gBar] at hg_eq
    dsimp only [hBar] at hh_eq
    have h1 : entrRegMatrixPayoff Q τ g h' ≤ entrRegMatrixPayoff Q τ g h := by
      have hgap_h := linear_sub_tau_entropy_sub_softmax hτ (-(Qᵀ *ᵥ g)) hh'
      have hneg_eq : (fun b ↦ -(-(Qᵀ *ᵥ g)) b / τ) = fun b ↦ (Qᵀ *ᵥ g) b / τ := by ext b; simp
      rw [hneg_eq, ← hh_eq] at hgap_h
      have hkl_nn : 0 ≤ discreteKLDiv h' h := by
        rw [hh_eq]
        exact discreteKLDiv_nonneg hh'.nonneg (isProbDist_softmax _).nonneg hh'.sum_eq_one
          (isProbDist_softmax _).sum_eq_one fun b hb ↦ absurd hb (softmax_pos _ b).ne'
      have hvn : ∀ q : B → ℝ, vecInner (-(Qᵀ *ᵥ g)) q = -vecInner (Qᵀ *ᵥ g) q := fun q ↦ by
        simp [vecInner_apply, Finset.sum_neg_distrib]
      rw [hvn h', hvn h] at hgap_h
      simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_transpose_mulVec]
      nlinarith
    have h2 : entrRegMatrixPayoff Q τ g h ≤ entrRegMatrixPayoff Q τ g' h := by
      have hgap_g := linear_sub_tau_entropy_sub_softmax hτ (Q *ᵥ h) hg'
      rw [← hg_eq] at hgap_g
      have hkl_nn : 0 ≤ discreteKLDiv g' g := by
        rw [hg_eq]
        exact discreteKLDiv_nonneg hg'.nonneg (isProbDist_softmax _).nonneg hg'.sum_eq_one
          (isProbDist_softmax _).sum_eq_one fun a ha ↦ absurd ha (softmax_pos _ a).ne'
      simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_mulVec]
      rw [vecInner_comm g, vecInner_comm g']
      nlinarith
    exact h1.trans h2

/-- Exact decomposition of the regularized payoff gap around a saddle point `(g*, h*)`:
`f_τ(g, h) - f_τ(g*, h*) = (g - g*)ᵀ Q (h - h*) + τ KL(g ‖ g*) - τ KL(h ‖ h*)`. -/
theorem entrRegMatrixPayoff_sub_saddle_eq [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) {gStar g : A → ℝ} {hStar h : B → ℝ}
    (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hg : IsProbDist g) (hh : IsProbDist h)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) :
    entrRegMatrixPayoff Q τ g h - entrRegMatrixPayoff Q τ gStar hStar =
      matrixPayoff Q (g - gStar) (h - hStar) +
        τ * discreteKLDiv g gStar - τ * discreteKLDiv h hStar := by
  obtain ⟨hg_sm, hh_sm⟩ :=
    (entrRegMatrixPayoff_saddle_iff_softmax Q hτ hgStar hhStar).mp hs
  have hgap_g := linear_sub_tau_entropy_sub_softmax hτ (Q *ᵥ hStar) hg
  rw [← hg_sm] at hgap_g
  have hgap_h := linear_sub_tau_entropy_sub_softmax hτ (-(Qᵀ *ᵥ gStar)) hh
  have hneg_eq : (fun b ↦ -(-(Qᵀ *ᵥ gStar)) b / τ) = fun b ↦ (Qᵀ *ᵥ gStar) b / τ := by
    ext b; simp
  rw [hneg_eq, ← hh_sm] at hgap_h
  have hvn : ∀ q : B → ℝ, vecInner (-(Qᵀ *ᵥ gStar)) q = -vecInner (Qᵀ *ᵥ gStar) q := fun q ↦ by
    simp [vecInner_apply, Finset.sum_neg_distrib]
  rw [hvn h, hvn hStar] at hgap_h
  have hbilin : matrixPayoff Q (g - gStar) (h - hStar) =
      matrixPayoff Q g h - matrixPayoff Q g hStar -
        matrixPayoff Q gStar h + matrixPayoff Q gStar hStar := by
    simp only [matrixPayoff_def, Pi.sub_apply]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hghS : matrixPayoff Q g hStar = vecInner (Q *ᵥ hStar) g := by
    rw [matrixPayoff_eq_vecInner_mulVec, vecInner_comm]
  have hgSh : matrixPayoff Q gStar h = vecInner (Qᵀ *ᵥ gStar) h :=
    matrixPayoff_eq_vecInner_transpose_mulVec Q gStar h
  have hgShS1 : matrixPayoff Q gStar hStar = vecInner (Q *ᵥ hStar) gStar := by
    rw [matrixPayoff_eq_vecInner_mulVec, vecInner_comm]
  have hgShS2 : matrixPayoff Q gStar hStar = vecInner (Qᵀ *ᵥ gStar) hStar :=
    matrixPayoff_eq_vecInner_transpose_mulVec Q gStar hStar
  simp only [entrRegMatrixPayoff_def]
  linarith

/-- **Saddle-point entropy cancellation**: when `|A| = |B|` (same action-space size) and
`m ≤ Q a b ≤ M` for all `a, b`, the entropy-regularized minimax value lies in `[m, M]`. -/
theorem entrRegMatrixValue_mem_Icc [Nonempty A] (Q : Matrix A A ℝ) {τ m M : ℝ} (hτ : 0 ≤ τ)
    (hm : ∀ a b, m ≤ Q a b) (hM : ∀ a b, Q a b ≤ M) :
    m ≤ entrRegMatrixValue Q τ ∧ entrRegMatrixValue Q τ ≤ M := by
  set u : A → ℝ := fun _ ↦ (Fintype.card A : ℝ)⁻¹
  have hu : IsProbDist u := GameTheory.isProbDist_uniform
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec Q hτ
  have hval : entrRegMatrixPayoff Q τ (entrRegMatrixSaddle Q τ).1 (entrRegMatrixSaddle Q τ).2 =
      entrRegMatrixValue Q τ := by
    rw [entrRegMatrixValue, entrRegMatrixSaddle, entrRegMatrixPayoff_eq_regMatrixPayoff]
    exact GameTheory.regMatrixSaddle_payoff_eq_regMatrixValue hτ Q
      continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
      (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
      (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
  have hupper := hs u hu _ hh
  have hlower := hs _ hg u hu
  have hbilin_le : ∀ p q : A → ℝ, IsProbDist p → IsProbDist q → matrixPayoff Q p q ≤ M := by
    intro p q hp hq
    calc ∑ a, ∑ b, p a * Q a b * q b
        ≤ ∑ a, ∑ b, p a * M * q b := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM a b) (hp.nonneg a)) (hq.nonneg b)
      _ = M := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one,
            mul_one, one_mul]
  have hbilin_ge : ∀ p q : A → ℝ, IsProbDist p → IsProbDist q → m ≤ matrixPayoff Q p q := by
    intro p q hp hq
    calc m = ∑ a, ∑ b, p a * m * q b := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one,
            mul_one, one_mul]
      _ ≤ ∑ a, ∑ b, p a * Q a b * q b := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hm a b) (hp.nonneg a)) (hq.nonneg b)
  rw [← hval]
  constructor
  · have h1 := hbilin_ge _ u hg hu
    have h2 : shannonEntropy (entrRegMatrixSaddle Q τ).1 ≤ shannonEntropy u := by
      rw [shannonEntropy_uniform]; exact shannonEntropy_le_log_card hg
    simp only [entrRegMatrixPayoff_def] at hlower ⊢
    nlinarith
  · have h1 := hbilin_le u _ hu hh
    have h2 : shannonEntropy (entrRegMatrixSaddle Q τ).2 ≤ shannonEntropy u := by
      rw [shannonEntropy_uniform]; exact shannonEntropy_le_log_card hh
    simp only [entrRegMatrixPayoff_def] at hupper ⊢
    nlinarith

end RegularizedMatrixGame

/-! ### 5. Shared Lyapunov parameter-contraction lemmas -/

section Lyapunov
variable {A : Type*} [Fintype A]

/-- Young-inequality one-step `ℓ²` bound for `u' = (1 - r) • u + ε` (`r > 0`):
`‖u'‖₂² ≤ (1 - r + r²) ‖u‖₂² + (1 + (1 - r)² / r) ‖ε‖₂²`
(`Appendix.tex` eq. `\eqref{eq:call_back_para_conv}`). -/
theorem lyapunov_param_step_half {r : ℝ} (hr : 0 < r) (u ε : A → ℝ) :
    l2NormSq ((1 - r) • u + ε) ≤
      (1 - r + r ^ 2) * l2NormSq u + (1 + (1 - r) ^ 2 / r) * l2NormSq ε := by
  rw [l2NormSq_add, l2NormSq_smul, vecInner_smul_left]
  have hyoung : 2 * (1 - r) * vecInner u ε ≤ r * l2NormSq u + ((1 - r) ^ 2 / r) * l2NormSq ε := by
    have hsq : 0 ≤ ∑ a : A, (Real.sqrt r * u a - ((1 - r) / Real.sqrt r) * ε a) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrt : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hexp : ∑ a : A, (Real.sqrt r * u a - ((1 - r) / Real.sqrt r) * ε a) ^ 2 =
        r * l2NormSq u - 2 * (1 - r) * vecInner u ε + ((1 - r) ^ 2 / r) * l2NormSq ε := by
      simp only [l2NormSq_apply, vecInner_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsq_r : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      rw [sub_sq, mul_pow, mul_pow, div_pow, hsq_r]
      field_simp [hrt, hr.ne']
    linarith
  nlinarith

/-- Wide-range Young-inequality one-step `ℓ²` bound valid for ALL `0 < r < 1`:
`‖(1 - r) • u + ε‖₂² ≤ (1 - r / 2) ‖u‖₂² + (1 + 2 * (1 - r)² / r) ‖ε‖₂²`. -/
theorem lyapunov_param_step_wide {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u ε : A → ℝ) :
    l2NormSq ((1 - r) • u + ε) ≤
      (1 - r / 2) * l2NormSq u + (1 + 2 * (1 - r) ^ 2 / r) * l2NormSq ε := by
  rw [l2NormSq_add, l2NormSq_smul, vecInner_smul_left]
  have hyoung : 2 * (1 - r) * vecInner u ε ≤
      (r / 2) * l2NormSq u + (2 * (1 - r) ^ 2 / r) * l2NormSq ε := by
    have hr2 : 0 < r / 2 := half_pos hr0
    have hrt : Real.sqrt (r / 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    have hsq : 0 ≤ ∑ a : A, (Real.sqrt (r / 2) * u a - ((1 - r) / Real.sqrt (r / 2)) * ε a) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ a : A, (Real.sqrt (r / 2) * u a - ((1 - r) / Real.sqrt (r / 2)) * ε a) ^ 2 =
        (r / 2) * l2NormSq u - 2 * (1 - r) * vecInner u ε +
          (2 * (1 - r) ^ 2 / r) * l2NormSq ε := by
      simp only [l2NormSq_apply, vecInner_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsq_r : Real.sqrt (r / 2) ^ 2 = r / 2 := Real.sq_sqrt hr2.le
      rw [sub_sq, mul_pow, mul_pow, div_pow, hsq_r]
      field_simp [hrt, hr0.ne']
    linarith
  have hquad : (1 - r) ^ 2 + r / 2 ≤ 1 - r / 2 := by nlinarith
  nlinarith [l2NormSq_nonneg u]

/-- One-step `ℓ_∞` counterpart of `lyapunov_param_step_half` (`0 < r ≤ 1`):
`‖(1 - r) • u + ε‖² ≤ (1 - r + r²) ‖u‖² + (1 + (1 - r)² / r) ‖ε‖²`. -/
theorem lyapunov_linf_step {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (u ε : A → ℝ) :
    ‖(1 - r) • u + ε‖ ^ 2 ≤
      (1 - r + r ^ 2) * ‖u‖ ^ 2 + (1 + (1 - r) ^ 2 / r) * ‖ε‖ ^ 2 := by
  have htri : ‖(1 - r) • u + ε‖ ≤ (1 - r) * ‖u‖ + ‖ε‖ := by
    calc ‖(1 - r) • u + ε‖ ≤ ‖(1 - r) • u‖ + ‖ε‖ := norm_add_le _ _
      _ = (1 - r) * ‖u‖ + ‖ε‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1)]
  have hsq : ‖(1 - r) • u + ε‖ ^ 2 ≤ ((1 - r) * ‖u‖ + ‖ε‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyoung : 2 * (1 - r) * ‖u‖ * ‖ε‖ ≤ r * ‖u‖ ^ 2 + ((1 - r) ^ 2 / r) * ‖ε‖ ^ 2 := by
    have h0 : 0 ≤ (Real.sqrt r * ‖u‖ - ((1 - r) / Real.sqrt r) * ‖ε‖) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have hsq_r : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    have hiden : (Real.sqrt r * ‖u‖ - ((1 - r) / Real.sqrt r) * ‖ε‖) ^ 2 =
        r * ‖u‖ ^ 2 - 2 * (1 - r) * ‖u‖ * ‖ε‖ + ((1 - r) ^ 2 / r) * ‖ε‖ ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, div_pow, hsq_r]
      field_simp [hrt, hr0.ne']
    linarith
  nlinarith

/-- **Lyapunov sequence contraction lemma**: if `a (t + 1) ≤ (1 - α) * a t + C * (1 - 2 * α) ^ t`
with `0 < α`, `2 * α < 1`, and `0 ≤ C`, then the Lyapunov sequence
`V t = a t + (C / α) * (1 - 2 * α) ^ t` satisfies `V (t + 1) ≤ (1 - α) * V t`, yielding
`a (t + 1) ≤ (1 - α) ^ (t + 1) * (a 0 + C / α)` and `a (t + 1) ≤ (1 - α) ^ t * (a 0 + C / α)`. -/
theorem lyapunov_seq_decay {a : ℕ → ℝ} {α C : ℝ} (hα0 : 0 < α) (hα1 : 2 * α < 1)
    (hC : 0 ≤ C) (ha_nn : ∀ t, 0 ≤ a t)
    (hstep : ∀ t, a (t + 1) ≤ (1 - α) * a t + C * (1 - 2 * α) ^ t) (t : ℕ) :
    a (t + 1) ≤ (1 - α) ^ (t + 1) * (a 0 + C / α) ∧
      a (t + 1) ≤ (1 - α) ^ t * (a 0 + C / α) := by
  let V : ℕ → ℝ := fun k ↦ a k + (C / α) * (1 - 2 * α) ^ k
  have hV_step : ∀ k, V (k + 1) ≤ (1 - α) * V k := fun k ↦ by
    have hk := hstep k
    have hcoeff : C + (C / α) * (1 - 2 * α) = (1 - α) * (C / α) := by
      field_simp [hα0.ne']; ring
    simp only [V, pow_succ]
    nlinarith [pow_nonneg (show 0 ≤ 1 - 2 * α by linarith) k]
  have hV_ind : ∀ k, V k ≤ (1 - α) ^ k * V 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc V (k + 1) ≤ (1 - α) * V k := hV_step k
        _ ≤ (1 - α) * ((1 - α) ^ k * V 0) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - α) ^ (k + 1) * V 0 := by rw [pow_succ]; ring
  have hV0 : V 0 = a 0 + C / α := by simp [V]
  have hV0_nn : 0 ≤ V 0 := by rw [hV0]; exact add_nonneg (ha_nn 0) (div_nonneg hC hα0.le)
  have htail_nn : 0 ≤ (C / α) * (1 - 2 * α) ^ (t + 1) :=
    mul_nonneg (div_nonneg hC hα0.le) (pow_nonneg (by linarith) _)
  have h1 : a (t + 1) ≤ (1 - α) ^ (t + 1) * (a 0 + C / α) := by
    have := hV_ind (t + 1)
    rw [hV0] at this
    dsimp [V] at this
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have hpow_le : (1 - α) ^ (t + 1) ≤ (1 - α) ^ t := by
    rw [pow_succ]
    nlinarith [pow_nonneg (show 0 ≤ 1 - α by linarith) t]
  exact mul_le_mul_of_nonneg_right hpow_le (hV0 ▸ hV0_nn)

end Lyapunov

end Papers.arxiv_2210_12812
