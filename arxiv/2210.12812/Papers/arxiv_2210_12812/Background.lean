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

public import Papers.arxiv_2210_12812.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameterized Matrix Games, Fisher Geometry, and the Vanilla NPG Pitfall

Formalization of Section 2 and Appendix A of Pattathil, Zhang, and Ozdaglar, *Symmetric
(Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v1`): tabular softmax parameterization of zero-sum matrix games,
nonconvexity-nonconcavity in parameter space, exact Fisher information geometry and Fréchet
gradient derivation of vanilla natural policy gradient (NPG), its equivalence to multiplicative
weights updates (MWU) in policy space, and the parameter non-convergence pitfall of vanilla NPG.

## Main declarations

* `paramMatrixPayoff`, `IsParamEpsNashMatrix`, `IsParamRegSaddleMatrix`,
  `isParamRegSaddleMatrix_iff_policy_saddle`: parameterized (regularized) matrix-game cost and
  parameter-space equilibria.
* `not_convexOn_paramMatrixPayoff_zero`, `not_concaveOn_paramMatrixPayoff_zero`,
  `not_convexOn_negShannonEntropy_comp_softmax`, `not_convexOn_paramMatrixPayoff_pos`,
  `not_concaveOn_paramMatrixPayoff_pos`, `lemma_ncnc`: nonconvexity-nonconcavity of both the
  unregularized and entropy-regularized parameterized matrix games.
* `softmaxScore`, `fisherMatrix`, `fisherMatrix_eq_diag_sub_outer`, `fisherMatrix_isSymm`,
  `vecInner_fisherMatrix_mulVec_nonneg`, `fisherMatrix_mulVec_eq_zero_iff`: softmax score vectors
  and Fisher information matrix properties (symmetry, positive semidefiniteness, constant kernel).
* `hasFDerivAt_log_softmax`, `hasFDerivAt_softmax`, `hasFDerivAt_paramMatrixPayoff_left`,
  `hasFDerivAt_paramMatrixPayoff_right`, `fisher_minNorm_npgDir`: exact Fréchet derivatives and
  minimum-norm Fisher-system solution for NPG.
* `vanillaNPGStepTheta`, `vanillaNPGStepNu`, `vanillaNPGStep`, `vanillaNPGSeq`,
  `softmax_vanillaNPGStepTheta_eq_mwu`, `softmax_vanillaNPGStepNu_eq_mwu`: vanilla NPG updates
  and their policy-space equivalence to regularized MWU.
* `vanillaNPG_fixed_point_softmax`, `not_tendsto_vanillaNPG_zero_tau`,
  `not_tendsto_vanillaNPG_pos_tau`, `lemma_pitfall_NPG`: non-convergence of vanilla NPG parameters
  for all stepsizes $\eta > 0$ and regularization levels $\tau \ge 0$.

## Source correspondence

`Formulation.tex` (`\eqref{equ:policy_para_matrix}`,
`\eqref{eq:hidden_bilinear_problem_og}`, `\eqref{prob:entr_reg_matrix}`,
`\eqref{equ:vanilla_NPG_1}`, `\eqref{equ:vanilla_NPG_2}`) and
`NPG_background.tex`.

## Formalization Notes

* In `NPG_background.tex` (proof of `\label{lemma:ncnc}`), the midpoint softmax of
  $\theta_1 = (0, 0)$ and $\theta_2 = (\log 4, \log 9)$ is stated as $(1/3, 2/3)$ rather than the
  actual value $(2/5, 3/5)$; the unregularized ($\tau = 0$) nonconvexity/nonconcavity inequalities
  still hold at those points, whereas the regularized ($\tau > 0$) entropy nonconvexity is
  established here using the valid witness $\theta_1 = (0, \log 4)$, $\theta_2 = (0, \log 16)$.
* In `Formulation.tex` eq. `\eqref{equ:vanilla_NPG_2}`, the last term in the $\nu$ update is
  written with a minus sign ($-\eta \tau (\log \sum_{b'} e^{\nu_t(b')} - 1)$), whereas substituting
  $\log h_{\nu_t}(b) = \nu_t(b) - \log \sum_{b'} e^{\nu_t(b')}$ into
  $\nu_t + \eta (Q^\top g_{\theta_t} - \tau (\mathbf{1} + \log h_{\nu_t}))$ yields a plus sign
  ($+\eta \tau (\log \sum_{b'} e^{\nu_t(b')} - 1)$); `vanillaNPGStepNu` uses the derived plus sign.
-/

@[expose] public section

open Filter Set Topology ProbabilityTheory InformationTheory GameTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2210_12812

/-! ### 1. Parameterized zero-sum matrix games -/

section ParamMatrixGame
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Parameterized entropy-regularized zero-sum matrix game payoff
`f_τ(θ, ν) = g_θᵀ Q h_ν - τ H(g_θ) + τ H(h_ν)` under tabular softmax parameterization
(`Formulation.tex` eq. `\eqref{prob:entr_reg_matrix}`). -/
noncomputable def paramMatrixPayoff (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ) : ℝ :=
  entrRegMatrixPayoff Q τ (softmax θ) (softmax ν)

/-- Definitional equality for `paramMatrixPayoff`. -/
theorem paramMatrixPayoff_def (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ) :
    paramMatrixPayoff Q τ θ ν = entrRegMatrixPayoff Q τ (softmax θ) (softmax ν) := rfl

/-- At `τ = 0`, `paramMatrixPayoff` reduces to the unregularized hidden bilinear payoff
`g_θᵀ Q h_ν` (`Formulation.tex` eq. `\eqref{eq:hidden_bilinear_problem_og}`). -/
theorem paramMatrixPayoff_zero_tau (Q : Matrix A B ℝ) (θ : A → ℝ) (ν : B → ℝ) :
    paramMatrixPayoff Q 0 θ ν = matrixPayoff Q (softmax θ) (softmax ν) := by
  simp [paramMatrixPayoff_def, entrRegMatrixPayoff_def]

/-- Shifting `θ` by a constant leaves `paramMatrixPayoff` invariant. -/
theorem paramMatrixPayoff_add_const_left (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ)
    (c : ℝ) :
    paramMatrixPayoff Q τ (fun a ↦ θ a + c) ν = paramMatrixPayoff Q τ θ ν := by
  rw [paramMatrixPayoff_def, paramMatrixPayoff_def, softmax_add_const]

/-- Shifting `ν` by a constant leaves `paramMatrixPayoff` invariant. -/
theorem paramMatrixPayoff_add_const_right (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ)
    (c : ℝ) :
    paramMatrixPayoff Q τ θ (fun b ↦ ν b + c) = paramMatrixPayoff Q τ θ ν := by
  rw [paramMatrixPayoff_def, paramMatrixPayoff_def, softmax_add_const]

/-- An `ε`-Nash equilibrium in tabular softmax parameter space for the unregularized zero-sum
matrix game `min_θ max_ν g_θᵀ Q h_ν`. -/
def IsParamEpsNashMatrix (Q : Matrix A B ℝ) (ε : ℝ) (θ : A → ℝ) (ν : B → ℝ) : Prop :=
  ∀ (θ' : A → ℝ) (ν' : B → ℝ),
    matrixPayoff Q (softmax θ) (softmax ν') - ε ≤ matrixPayoff Q (softmax θ) (softmax ν) ∧
    matrixPayoff Q (softmax θ) (softmax ν) ≤ matrixPayoff Q (softmax θ') (softmax ν) + ε

/-- Definitional characterization of `IsParamEpsNashMatrix`. -/
theorem isParamEpsNashMatrix_iff (Q : Matrix A B ℝ) (ε : ℝ) (θ : A → ℝ) (ν : B → ℝ) :
    IsParamEpsNashMatrix Q ε θ ν ↔
      ∀ (θ' : A → ℝ) (ν' : B → ℝ),
        matrixPayoff Q (softmax θ) (softmax ν') - ε ≤ matrixPayoff Q (softmax θ) (softmax ν) ∧
        matrixPayoff Q (softmax θ) (softmax ν) ≤ matrixPayoff Q (softmax θ') (softmax ν) + ε :=
  Iff.rfl

/-- If `(softmax θ, softmax ν)` is an `ε`-saddle point on the product probability simplex, then
`(θ, ν)` is a parameterized `ε`-Nash equilibrium. -/
theorem isParamEpsNashMatrix_of_policy_eps_saddle [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {ε : ℝ} {θ : A → ℝ} {ν : B → ℝ}
    (h1 : ∀ h : B → ℝ, IsProbDist h →
      matrixPayoff Q (softmax θ) h - ε ≤ matrixPayoff Q (softmax θ) (softmax ν))
    (h2 : ∀ g : A → ℝ, IsProbDist g →
      matrixPayoff Q (softmax θ) (softmax ν) ≤ matrixPayoff Q g (softmax ν) + ε) :
    IsParamEpsNashMatrix Q ε θ ν :=
  fun θ' ν' ↦ ⟨h1 (softmax ν') (isProbDist_softmax ν'), h2 (softmax θ') (isProbDist_softmax θ')⟩

/-- Exact saddle point in parameter space for the entropy-regularized game `paramMatrixPayoff`. -/
def IsParamRegSaddleMatrix (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ) : Prop :=
  IsSaddlePointOn Set.univ Set.univ (paramMatrixPayoff Q τ) θ ν

/-- For `τ > 0`, a parameter pair `(θ, ν)` is a saddle point of `paramMatrixPayoff Q τ` over all
parameter vectors iff `(softmax θ, softmax ν)` is the saddle point of `entrRegMatrixPayoff Q τ`
on the product probability simplex. -/
theorem isParamRegSaddleMatrix_iff_policy_saddle [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) (θ : A → ℝ) (ν : B → ℝ) :
    IsParamRegSaddleMatrix Q τ θ ν ↔
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (entrRegMatrixPayoff Q τ)
        (softmax θ) (softmax ν) := by
  constructor
  · intro hs
    rw [entrRegMatrixPayoff_saddle_iff_softmax Q hτ (isProbDist_softmax θ) (isProbDist_softmax ν)]
    set g := softmax θ
    set h := softmax ν
    set θBar : A → ℝ := fun a ↦ -(Q *ᵥ h) a / τ
    set νBar : B → ℝ := fun b ↦ (Qᵀ *ᵥ g) b / τ
    have hmin : paramMatrixPayoff Q τ θ ν ≤ paramMatrixPayoff Q τ θBar ν :=
      hs θBar (Set.mem_univ _) ν (Set.mem_univ _)
    have hgap_g := linear_sub_tau_entropy_sub_softmax hτ (Q *ᵥ h) (isProbDist_softmax θ)
    have hle_g : τ * discreteKLDiv g (softmax θBar) ≤ 0 := by
      simp only [paramMatrixPayoff_def, entrRegMatrixPayoff_def,
        matrixPayoff_eq_vecInner_mulVec] at hmin
      rw [vecInner_comm g, vecInner_comm (softmax θBar)] at hmin
      linarith
    have hkl_g0 : discreteKLDiv g (softmax θBar) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hle_g hτ)
      (discreteKLDiv_nonneg (isProbDist_softmax θ).nonneg (isProbDist_softmax θBar).nonneg
        (isProbDist_softmax θ).sum_eq_one (isProbDist_softmax θBar).sum_eq_one
        fun a ha ↦ absurd ha (softmax_pos θBar a).ne')
    have hg_eq : g = softmax θBar :=
      (discreteKLDiv_eq_zero_iff (isProbDist_softmax θ) (isProbDist_softmax θBar)
        (softmax_pos θBar)).mp hkl_g0
    have hmax : paramMatrixPayoff Q τ θ νBar ≤ paramMatrixPayoff Q τ θ ν :=
      hs θ (Set.mem_univ _) νBar (Set.mem_univ _)
    have hgap_h := linear_sub_tau_entropy_sub_softmax hτ (-(Qᵀ *ᵥ g)) (isProbDist_softmax ν)
    have hneg_eq : (fun b ↦ -(-(Qᵀ *ᵥ g)) b / τ) = νBar := by ext b; simp [νBar]
    rw [hneg_eq] at hgap_h
    have hle_h : τ * discreteKLDiv h (softmax νBar) ≤ 0 := by
      simp only [paramMatrixPayoff_def, entrRegMatrixPayoff_def,
        matrixPayoff_eq_vecInner_transpose_mulVec] at hmax
      have hvn : ∀ q : B → ℝ, vecInner (-(Qᵀ *ᵥ g)) q = -vecInner (Qᵀ *ᵥ g) q := fun q ↦ by
        simp [vecInner_apply, Finset.sum_neg_distrib]
      rw [hvn h, hvn (softmax νBar)] at hgap_h
      linarith
    have hkl_h0 : discreteKLDiv h (softmax νBar) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hle_h hτ)
      (discreteKLDiv_nonneg (isProbDist_softmax ν).nonneg (isProbDist_softmax νBar).nonneg
        (isProbDist_softmax ν).sum_eq_one (isProbDist_softmax νBar).sum_eq_one
        fun b hb ↦ absurd hb (softmax_pos νBar b).ne')
    have hh_eq : h = softmax νBar :=
      (discreteKLDiv_eq_zero_iff (isProbDist_softmax ν) (isProbDist_softmax νBar)
        (softmax_pos νBar)).mp hkl_h0
    exact ⟨hg_eq, hh_eq⟩
  · intro hs θ' _ ν' _
    exact hs (softmax θ') (isProbDist_softmax θ') (softmax ν') (isProbDist_softmax ν')

end ParamMatrixGame

/-! ### 2. Nonconvexity-nonconcavity in parameter space (`lemma:ncnc`) -/

section NonconvexNonconcave

private lemma softmax_fin2_apply (a b : ℝ) :
    softmax ![a, b] 0 = Real.exp a / (Real.exp a + Real.exp b) ∧
    softmax ![a, b] 1 = Real.exp b / (Real.exp a + Real.exp b) := by
  simp [softmax_apply, Fin.sum_univ_two]

private lemma softmax_log_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    softmax ![Real.log x, Real.log y] 0 = x / (x + y) ∧
    softmax ![Real.log x, Real.log y] 1 = y / (x + y) := by
  have h := softmax_fin2_apply (Real.log x) (Real.log y)
  rw [h.1, h.2, Real.exp_log hx, Real.exp_log hy]
  exact ⟨rfl, rfl⟩

private lemma shannonEntropy_fin2 (p : Fin 2 → ℝ) :
    shannonEntropy p = -(p 0 * Real.log (p 0) + p 1 * Real.log (p 1)) := by
  rw [shannonEntropy_eq_neg_sum_mul_log, Fin.sum_univ_two]

/-- **Lemma `lemma:ncnc` (unregularized, nonconvexity in `θ`)**: with `Q = I₂` and
`ν = (0, log 2)` (so `h_ν = (1/3, 2/3)`), the unregularized parameterized cost
`θ ↦ g_θᵀ Q h_ν` is not convex on `ℝ²` (`NPG_background.tex`, proof of `\label{lemma:ncnc}`). -/
theorem not_convexOn_paramMatrixPayoff_zero :
    ¬ ConvexOn ℝ Set.univ
      (fun θ : Fin 2 → ℝ ↦
        paramMatrixPayoff (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 θ ![0, Real.log 2]) := by
  intro hconv
  let θ₁ : Fin 2 → ℝ := ![Real.log 1, Real.log 1]
  let θ₂ : Fin 2 → ℝ := ![Real.log 4, Real.log 9]
  have hineq := hconv.2 (Set.mem_univ θ₁) (Set.mem_univ θ₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ = ![Real.log 2, Real.log 3] := by
    ext i
    match i with
    | 0 =>
      simp only [θ₁, θ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Real.log_one, mul_zero, zero_add]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    | 1 =>
      simp only [θ₁, θ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, Real.log_one, mul_zero, zero_add]
      have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
  rw [hmid] at hineq
  have hν_eq : ![0, Real.log 2] = ![Real.log 1, Real.log 2] := by
    ext i; fin_cases i <;> simp
  rw [hν_eq] at hineq
  have hg1 := softmax_log_pair (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hg2 := softmax_log_pair (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 9)
  have hgm := softmax_log_pair (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
  have hh := softmax_log_pair (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  have heval : ∀ (θ : Fin 2 → ℝ),
      paramMatrixPayoff (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 θ ![Real.log 1, Real.log 2] =
        softmax θ 0 * (1 / 3) + softmax θ 1 * (2 / 3) := fun θ ↦ by
    rw [paramMatrixPayoff_zero_tau, matrixPayoff_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_mul, add_zero,
      zero_add, hh.1, hh.2]
    ring
  dsimp only at hineq
  rw [heval ![Real.log 2, Real.log 3], heval θ₁, heval θ₂, hg1.1, hg1.2, hg2.1, hg2.2, hgm.1,
    hgm.2] at hineq
  simp only [smul_eq_mul] at hineq
  norm_num at hineq

/-- **Lemma `lemma:ncnc` (unregularized, nonconcavity in `ν`)**: with `Q = I₂` and
`θ = (log 2, 0)` (so `g_θ = (2/3, 1/3)`), the unregularized parameterized cost
`ν ↦ g_θᵀ Q h_ν` is not concave on `ℝ²` (`NPG_background.tex`, proof of `\label{lemma:ncnc}`). -/
theorem not_concaveOn_paramMatrixPayoff_zero :
    ¬ ConcaveOn ℝ Set.univ
      (fun ν : Fin 2 → ℝ ↦
        paramMatrixPayoff (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![Real.log 2, 0] ν) := by
  intro hconc
  let ν₁ : Fin 2 → ℝ := ![Real.log 1, Real.log 1]
  let ν₂ : Fin 2 → ℝ := ![Real.log 4, Real.log 9]
  have hineq := hconc.2 (Set.mem_univ ν₁) (Set.mem_univ ν₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ν₁ + (1 / 2 : ℝ) • ν₂ = ![Real.log 2, Real.log 3] := by
    ext i
    match i with
    | 0 =>
      simp only [ν₁, ν₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Real.log_one, mul_zero, zero_add]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    | 1 =>
      simp only [ν₁, ν₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, Real.log_one, mul_zero, zero_add]
      have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
  rw [hmid] at hineq
  have hθ_eq : ![Real.log 2, 0] = ![Real.log 2, Real.log 1] := by
    ext i; fin_cases i <;> simp
  rw [hθ_eq] at hineq
  have hh1 := softmax_log_pair (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hh2 := softmax_log_pair (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 9)
  have hhm := softmax_log_pair (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
  have hg := softmax_log_pair (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  have heval : ∀ (ν : Fin 2 → ℝ),
      paramMatrixPayoff (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![Real.log 2, Real.log 1] ν =
        (2 / 3) * softmax ν 0 + (1 / 3) * softmax ν 1 := fun ν ↦ by
    rw [paramMatrixPayoff_zero_tau, matrixPayoff_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_mul, add_zero,
      zero_add, hg.1, hg.2]
    ring
  dsimp only at hineq
  rw [heval ![Real.log 2, Real.log 3], heval ν₁, heval ν₂, hh1.1, hh1.2, hh2.1, hh2.2, hhm.1,
    hhm.2] at hineq
  simp only [smul_eq_mul] at hineq
  norm_num at hineq

private lemma entropy_midpoint_strict_lt :
    2 * shannonEntropy (softmax ![Real.log 1, Real.log 8]) <
      shannonEntropy (softmax ![Real.log 1, Real.log 4]) +
        shannonEntropy (softmax ![Real.log 1, Real.log 16]) := by
  have hs1 := softmax_log_pair (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4)
  have hs2 := softmax_log_pair (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 16)
  have hsm := softmax_log_pair (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 8)
  have hH1 : shannonEntropy (softmax ![Real.log 1, Real.log 4]) =
      Real.log 5 - (8 / 5 : ℝ) * Real.log 2 := by
    rw [shannonEntropy_fin2, hs1.1, hs1.2]
    norm_num only
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hH2 : shannonEntropy (softmax ![Real.log 1, Real.log 16]) =
      Real.log 17 - (64 / 17 : ℝ) * Real.log 2 := by
    rw [shannonEntropy_fin2, hs2.1, hs2.2]
    norm_num only
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hHm : shannonEntropy (softmax ![Real.log 1, Real.log 8]) =
      2 * Real.log 3 - (8 / 3 : ℝ) * Real.log 2 := by
    rw [shannonEntropy_fin2, hsm.1, hsm.2]
    norm_num only
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hH1, hH2, hHm]
  have hlog85 : Real.log (85 / 81 : ℝ) = Real.log 5 + Real.log 17 - 4 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (85 : ℝ) = 5 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (81 : ℝ) = 3 ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlow : (4 / 85 : ℝ) ≤ Real.log (85 / 81 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 85 / 81)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

/-- Negative Shannon entropy composed with tabular softmax `θ ↦ -H(softmax θ)` is nonconvex
on `ℝ²`, witnessed by `θ₁ = (0, log 4)` and `θ₂ = (0, log 16)`. -/
theorem not_convexOn_negShannonEntropy_comp_softmax :
    ¬ ConvexOn ℝ Set.univ (fun θ : Fin 2 → ℝ ↦ negShannonEntropy (softmax θ)) := by
  intro hconv
  let θ₁ : Fin 2 → ℝ := ![Real.log 1, Real.log 4]
  let θ₂ : Fin 2 → ℝ := ![Real.log 1, Real.log 16]
  have hineq := hconv.2 (Set.mem_univ θ₁) (Set.mem_univ θ₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ = ![Real.log 1, Real.log 8] := by
    ext i
    match i with
    | 0 => simp [θ₁, θ₂]
    | 1 =>
      simp only [θ₁, θ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
  rw [hmid] at hineq
  simp only [negShannonEntropy_def, smul_eq_mul] at hineq
  linarith [entropy_midpoint_strict_lt]

/-- **Lemma `lemma:ncnc` (regularized, nonconvexity in `θ`)**: for any `τ > 0`, `Q = 0`, and any
`ν : Fin 2 → ℝ`, the regularized parameterized cost `θ ↦ f_τ(θ, ν)` is not convex on `ℝ²`. -/
theorem not_convexOn_paramMatrixPayoff_pos {τ : ℝ} (hτ : 0 < τ) (ν : Fin 2 → ℝ) :
    ¬ ConvexOn ℝ Set.univ
      (fun θ : Fin 2 → ℝ ↦ paramMatrixPayoff (0 : Matrix (Fin 2) (Fin 2) ℝ) τ θ ν) := by
  intro hconv
  apply not_convexOn_negShannonEntropy_comp_softmax
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hconv.2 hx hy ha hb hab
  simp only [paramMatrixPayoff_def, entrRegMatrixPayoff_def, matrixPayoff_def, Matrix.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, zero_sub, negShannonEntropy_def, smul_eq_mul] at h ⊢
  have hconst : a * (τ * shannonEntropy (softmax ν)) + b * (τ * shannonEntropy (softmax ν)) =
      τ * shannonEntropy (softmax ν) := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- **Lemma `lemma:ncnc` (regularized, nonconcavity in `ν`)**: for any `τ > 0`, `Q = 0`, and any
`θ : Fin 2 → ℝ`, the regularized parameterized cost `ν ↦ f_τ(θ, ν)` is not concave on `ℝ²`. -/
theorem not_concaveOn_paramMatrixPayoff_pos {τ : ℝ} (hτ : 0 < τ) (θ : Fin 2 → ℝ) :
    ¬ ConcaveOn ℝ Set.univ
      (fun ν : Fin 2 → ℝ ↦ paramMatrixPayoff (0 : Matrix (Fin 2) (Fin 2) ℝ) τ θ ν) := by
  intro hconc
  apply not_convexOn_negShannonEntropy_comp_softmax
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hconc.2 hx hy ha hb hab
  simp only [paramMatrixPayoff_def, entrRegMatrixPayoff_def, matrixPayoff_def, Matrix.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, zero_sub, negShannonEntropy_def, smul_eq_mul] at h ⊢
  have hconst : a * (-(τ * shannonEntropy (softmax θ))) +
      b * (-(τ * shannonEntropy (softmax θ))) = -(τ * shannonEntropy (softmax θ)) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- **Lemma `lemma:ncnc`**: for every regularization parameter `τ ≥ 0`, there exists a `2 × 2`
zero-sum matrix game whose tabular softmax-parameterized objective `paramMatrixPayoff Q τ` is
neither convex in `θ` nor concave in `ν` (`Formulation.tex` `\label{lemma:ncnc}`). -/
theorem lemma_ncnc {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ ν : Fin 2 → ℝ, ¬ ConvexOn ℝ Set.univ (fun θ ↦ paramMatrixPayoff Q τ θ ν)) ∧
      (∃ θ : Fin 2 → ℝ, ¬ ConcaveOn ℝ Set.univ (fun ν ↦ paramMatrixPayoff Q τ θ ν)) := by
  rcases hτ.eq_or_lt with rfl | hpos
  · exact ⟨1, ⟨![0, Real.log 2], not_convexOn_paramMatrixPayoff_zero⟩,
      ⟨![Real.log 2, 0], not_concaveOn_paramMatrixPayoff_zero⟩⟩
  · exact ⟨0, ⟨0, not_convexOn_paramMatrixPayoff_pos hpos 0⟩,
      ⟨0, not_concaveOn_paramMatrixPayoff_pos hpos 0⟩⟩

end NonconvexNonconcave

/-! ### 3. Fisher information matrix and vanilla NPG derivation (`sec:vanilla_NPG_deriv`) -/

section FisherAndVanillaNPG
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Score vector `∇_θ log g_θ(a) = e_a - g_θ` for tabular softmax parameterization
(`NPG_background.tex` eq. (60)). -/
noncomputable def softmaxScore [DecidableEq A] (θ : A → ℝ) (a : A) : A → ℝ :=
  Pi.single a (1 : ℝ) - softmax θ

/-- Definitional equality for `softmaxScore`. -/
theorem softmaxScore_apply [DecidableEq A] (θ : A → ℝ) (a i : A) :
    softmaxScore θ a i = (if i = a then 1 else 0) - softmax θ i := by
  simp [softmaxScore, Pi.single_apply]

/-- Fisher information matrix `F_θ(θ) = E_{a ~ g_θ}[(∇ log g_θ(a))(∇ log g_θ(a))ᵀ]`
(`NPG_background.tex` eq. (58)). -/
noncomputable def fisherMatrix [DecidableEq A] (θ : A → ℝ) : Matrix A A ℝ :=
  Matrix.of fun i j ↦ ∑ a : A, softmax θ a * softmaxScore θ a i * softmaxScore θ a j

/-- Closed-form identity `F_θ(θ) = diag(g_θ) - g_θ g_θᵀ` (`NPG_background.tex` eq. (72)). -/
theorem fisherMatrix_eq_diag_sub_outer [DecidableEq A] [Nonempty A] (θ : A → ℝ) :
    fisherMatrix θ = Matrix.diagonal (softmax θ) - Matrix.vecMulVec (softmax θ) (softmax θ) := by
  ext i j
  simp only [fisherMatrix, Matrix.of_apply, softmaxScore_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  have hsum : ∑ a : A, softmax θ a * ((if i = a then 1 else 0) - softmax θ i) *
      ((if j = a then 1 else 0) - softmax θ j) =
      (∑ a : A, softmax θ a * (if i = a then 1 else 0) * (if j = a then 1 else 0)) -
      softmax θ j * (∑ a : A, softmax θ a * (if i = a then 1 else 0)) -
      softmax θ i * (∑ a : A, softmax θ a * (if j = a then 1 else 0)) +
      softmax θ i * softmax θ j * (∑ a : A, softmax θ a) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum, sum_softmax θ]
  have hi : ∑ a : A, softmax θ a * (if i = a then 1 else 0) = softmax θ i := by simp
  have hj : ∑ a : A, softmax θ a * (if j = a then 1 else 0) = softmax θ j := by simp
  have hij : ∑ a : A, softmax θ a * (if i = a then 1 else 0) * (if j = a then 1 else 0) =
      if i = j then softmax θ i else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro a _ ha; simp [ha.symm]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  rw [hi, hj, hij]
  by_cases h : i = j
  · simp [h]
  · simp [h]; ring

/-- Entrywise formula `[F_θ(θ)]_{i,j} = g_θ(i) (δ_{ij} - g_θ(j))`. -/
theorem fisherMatrix_apply [DecidableEq A] [Nonempty A] (θ : A → ℝ) (i j : A) :
    fisherMatrix θ i j = softmax θ i * ((if i = j then 1 else 0) - softmax θ j) := by
  rw [fisherMatrix_eq_diag_sub_outer]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  split_ifs <;> ring

/-- The Fisher information matrix `fisherMatrix θ` is symmetric. -/
theorem fisherMatrix_isSymm [DecidableEq A] [Nonempty A] (θ : A → ℝ) :
    (fisherMatrix θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherMatrix_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun hji ↦ h hji.symm
    simp [h, h']; ring

/-- Matrix-vector action `(F_θ(θ) v)_i = g_θ(i) (v_i - ⟨g_θ, v⟩)`. -/
theorem fisherMatrix_mulVec [DecidableEq A] [Nonempty A] (θ v : A → ℝ) (i : A) :
    (fisherMatrix θ *ᵥ v) i = softmax θ i * (v i - vecInner (softmax θ) v) := by
  simp only [Matrix.mulVec, dotProduct, fisherMatrix_apply, vecInner_apply]
  have h1 : ∑ j : A, softmax θ i * ((if i = j then 1 else 0) - softmax θ j) * v j =
      softmax θ i * (∑ j : A, (if i = j then v j else 0) - ∑ j : A, softmax θ j * v j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  simp

/-- Constant vectors lie in the kernel of `fisherMatrix θ`. -/
theorem fisherMatrix_mulVec_const [DecidableEq A] [Nonempty A] (θ : A → ℝ) (c : ℝ) :
    fisherMatrix θ *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [fisherMatrix_mulVec, vecInner_apply, ← Finset.sum_mul, sum_softmax, one_mul, sub_self,
    mul_zero, Pi.zero_apply]

/-- Variance form `vᵀ F_θ(θ) v = ∑ a, g_θ(a) (v(a) - ⟨g_θ, v⟩)²`. -/
theorem vecInner_fisherMatrix_mulVec [DecidableEq A] [Nonempty A] (θ v : A → ℝ) :
    vecInner v (fisherMatrix θ *ᵥ v) =
      ∑ a : A, softmax θ a * (v a - vecInner (softmax θ) v) ^ 2 := by
  set m := vecInner (softmax θ) v
  have hsum_dev : ∑ a : A, softmax θ a * (v a - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmax, one_mul]
    exact sub_self m
  have h1 : ∑ a : A, softmax θ a * (v a - m) ^ 2 =
      ∑ a : A, v a * (softmax θ a * (v a - m)) - m * ∑ a : A, softmax θ a * (v a - m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h1, hsum_dev, mul_zero, sub_zero, vecInner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [fisherMatrix_mulVec]

/-- The Fisher information matrix `fisherMatrix θ` is positive semidefinite. -/
theorem vecInner_fisherMatrix_mulVec_nonneg [DecidableEq A] [Nonempty A] (θ v : A → ℝ) :
    0 ≤ vecInner v (fisherMatrix θ *ᵥ v) := by
  rw [vecInner_fisherMatrix_mulVec]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (softmax_nonneg θ a) (sq_nonneg _)

/-- The kernel of `fisherMatrix θ` consists precisely of constant vectors. -/
theorem fisherMatrix_mulVec_eq_zero_iff [DecidableEq A] [Nonempty A] (θ v : A → ℝ) :
    fisherMatrix θ *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ a, v a = c := by
  constructor
  · intro hv
    refine ⟨vecInner (softmax θ) v, fun a ↦ ?_⟩
    have ha : (fisherMatrix θ *ᵥ v) a = 0 := by rw [hv, Pi.zero_apply]
    rw [fisherMatrix_mulVec] at ha
    rcases mul_eq_zero.mp ha with h0 | hsub
    · exact absurd h0 (softmax_pos θ a).ne'
    · exact sub_eq_zero.mp hsub
  · rintro ⟨c, hc⟩
    have hfun : v = fun _ ↦ c := funext hc
    rw [hfun]
    exact fisherMatrix_mulVec_const θ c

/-- Continuous linear functional `v ↦ vecInner u v` on `A → ℝ`. -/
noncomputable def vecInnerCLM (u : A → ℝ) : (A → ℝ) →L[ℝ] ℝ :=
  ∑ a : A, u a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a

/-- Evaluation formula for `vecInnerCLM`. -/
@[simp] theorem vecInnerCLM_apply (u v : A → ℝ) : vecInnerCLM u v = vecInner u v := by
  simp [vecInnerCLM, vecInner_apply]

/-- Continuous linear map `v ↦ fisherMatrix θ *ᵥ v` on `A → ℝ`. -/
noncomputable def fisherCLM [DecidableEq A] (θ : A → ℝ) : (A → ℝ) →L[ℝ] (A → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ vecInnerCLM (fun b ↦ fisherMatrix θ a b)

/-- Evaluation formula for `fisherCLM`. -/
@[simp] theorem fisherCLM_apply [DecidableEq A] (θ v : A → ℝ) :
    fisherCLM θ v = fisherMatrix θ *ᵥ v := by
  ext a
  simp [fisherCLM, Matrix.mulVec, dotProduct, vecInner_apply]

/-- Exact Fréchet derivative of `θ ↦ log (softmax θ a)` (`NPG_background.tex` eq. (60)):
its gradient is `softmaxScore θ a = e_a - g_θ`. -/
theorem hasFDerivAt_log_softmax [DecidableEq A] [Nonempty A] (θ : A → ℝ) (a : A) :
    HasFDerivAt (fun θ' : A → ℝ ↦ Real.log (softmax θ' a))
      (vecInnerCLM (softmaxScore θ a)) θ := by
  have hfn : (fun θ' : A → ℝ ↦ Real.log (softmax θ' a)) =
      fun θ' ↦ θ' a - Real.log (∑ b : A, Real.exp (θ' b)) := funext fun θ' ↦ log_softmax θ' a
  rw [hfn]
  have hproj : HasFDerivAt (fun θ' : A → ℝ ↦ θ' a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) θ :=
    hasFDerivAt_apply a θ
  have hexp : ∀ b : A, HasFDerivAt (fun θ' : A → ℝ ↦ Real.exp (θ' b))
      (Real.exp (θ b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) b) θ :=
    fun b ↦ (hasFDerivAt_apply b θ).exp
  have hsum_exp : HasFDerivAt (fun θ' : A → ℝ ↦ ∑ b : A, Real.exp (θ' b))
      (∑ b : A, Real.exp (θ b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) b) θ :=
    HasFDerivAt.fun_sum fun b _ ↦ hexp b
  have hZ_pos : 0 < ∑ b : A, Real.exp (θ b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog_sum : HasFDerivAt (fun θ' : A → ℝ ↦ Real.log (∑ b : A, Real.exp (θ' b)))
      ((∑ b : A, Real.exp (θ b))⁻¹ •
        (∑ b : A, Real.exp (θ b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) b))
      θ :=
    hsum_exp.log hZ_pos.ne'
  have hsub := hproj.sub hlog_sum
  convert hsub using 1
  ext v
  simp only [vecInnerCLM_apply, vecInner_apply, softmaxScore_apply, FunLike.coe_sub,
    FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, softmax_apply,
    div_eq_inv_mul, Finset.mul_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Exact Fréchet derivative of each coordinate `θ ↦ softmax θ a`
(`NPG_background.tex` eq. (76)). -/
theorem hasFDerivAt_softmax_apply [DecidableEq A] [Nonempty A] (θ : A → ℝ) (a : A) :
    HasFDerivAt (fun θ' : A → ℝ ↦ softmax θ' a)
      (vecInnerCLM (fun b ↦ fisherMatrix θ a b)) θ := by
  have hfn : (fun θ' : A → ℝ ↦ softmax θ' a) = fun θ' ↦ Real.exp (Real.log (softmax θ' a)) :=
    funext fun θ' ↦ (Real.exp_log (softmax_pos θ' a)).symm
  rw [hfn]
  have hc := (hasFDerivAt_log_softmax θ a).exp
  rw [Real.exp_log (softmax_pos θ a)] at hc
  convert hc using 1
  ext v
  simp only [vecInnerCLM_apply, vecInner_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    fisherMatrix_apply, softmaxScore_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : a = b
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

/-- Exact Fréchet Jacobian of `softmax`: `D(softmax)(θ) = fisherMatrix θ`
(`NPG_background.tex` eq. (76)). -/
theorem hasFDerivAt_softmax [DecidableEq A] [Nonempty A] (θ : A → ℝ) :
    HasFDerivAt (softmax (A := A)) (fisherCLM θ) θ :=
  hasFDerivAt_pi.mpr fun a ↦ hasFDerivAt_softmax_apply θ a

/-- Parameter gradient `∇_θ f_τ(θ, ν) = F_θ(θ) (Q h_ν + τ θ)`. -/
noncomputable def gradParamLeft [DecidableEq A] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) : A → ℝ :=
  fisherMatrix θ *ᵥ (Q *ᵥ softmax ν + τ • θ)

/-- Parameter gradient `∇_ν f_τ(θ, ν) = F_ν(ν) (Qᵀ g_θ - τ ν)`. -/
noncomputable def gradParamRight [DecidableEq B] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) : B → ℝ :=
  fisherMatrix ν *ᵥ (Qᵀ *ᵥ softmax θ - τ • ν)

/-- Equivalent log-policy form `∇_θ f_τ(θ, ν) = F_θ(θ) (Q h_ν + τ (1 + log g_θ))`. -/
theorem gradParamLeft_eq_log_form [DecidableEq A] [Nonempty A] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) :
    gradParamLeft Q τ θ ν =
      fisherMatrix θ *ᵥ (Q *ᵥ softmax ν + τ • (fun a ↦ 1 + Real.log (softmax θ a))) := by
  ext i
  simp only [gradParamLeft, fisherMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    vecInner_apply, log_softmax]
  have hshift : ∑ a : A, softmax θ a *
      ((Q *ᵥ softmax ν) a + τ * (1 + (θ a - Real.log (∑ b : A, Real.exp (θ b))))) =
      (∑ a : A, softmax θ a * ((Q *ᵥ softmax ν) a + τ * θ a)) +
        τ * (1 - Real.log (∑ b : A, Real.exp (θ b))) := by
    have hsplit : ∀ a : A,
        softmax θ a *
          ((Q *ᵥ softmax ν) a + τ * (1 + (θ a - Real.log (∑ b : A, Real.exp (θ b))))) =
        softmax θ a * ((Q *ᵥ softmax ν) a + τ * θ a) +
          softmax θ a * (τ * (1 - Real.log (∑ b : A, Real.exp (θ b)))) := fun a ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_softmax, one_mul]
  rw [hshift]
  ring

/-- Equivalent log-policy form `∇_ν f_τ(θ, ν) = F_ν(ν) (Qᵀ g_θ - τ (1 + log h_ν))`. -/
theorem gradParamRight_eq_log_form [DecidableEq B] [Nonempty B] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) :
    gradParamRight Q τ θ ν =
      fisherMatrix ν *ᵥ (Qᵀ *ᵥ softmax θ - τ • (fun b ↦ 1 + Real.log (softmax ν b))) := by
  ext j
  simp only [gradParamRight, fisherMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    vecInner_apply, log_softmax]
  have hshift : ∑ b : B, softmax ν b *
      ((Qᵀ *ᵥ softmax θ) b - τ * (1 + (ν b - Real.log (∑ b' : B, Real.exp (ν b'))))) =
      (∑ b : B, softmax ν b * ((Qᵀ *ᵥ softmax θ) b - τ * ν b)) -
        τ * (1 - Real.log (∑ b' : B, Real.exp (ν b'))) := by
    have hsplit : ∀ b : B,
        softmax ν b *
          ((Qᵀ *ᵥ softmax θ) b - τ * (1 + (ν b - Real.log (∑ b' : B, Real.exp (ν b'))))) =
        softmax ν b * ((Qᵀ *ᵥ softmax θ) b - τ * ν b) -
          softmax ν b * (τ * (1 - Real.log (∑ b' : B, Real.exp (ν b')))) := fun b ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmax, one_mul]
  rw [hshift]
  ring

private lemma hasFDerivAt_negShannonEntropy_comp_softmax [DecidableEq A] [Nonempty A] (θ : A → ℝ) :
    HasFDerivAt (fun θ' : A → ℝ ↦ negShannonEntropy (softmax θ'))
      (vecInnerCLM (fisherMatrix θ *ᵥ (fun a ↦ 1 + Real.log (softmax θ a)))) θ := by
  have hfn : (fun θ' : A → ℝ ↦ negShannonEntropy (softmax θ')) =
      fun θ' ↦ ∑ a : A, softmax θ' a * Real.log (softmax θ' a) :=
    funext fun θ' ↦ negShannonEntropy_eq_sum (softmax θ')
  rw [hfn]
  have hterm : ∀ a : A, HasFDerivAt (fun θ' : A → ℝ ↦ softmax θ' a * Real.log (softmax θ' a))
      ((1 + Real.log (softmax θ a)) • vecInnerCLM (fun b ↦ fisherMatrix θ a b)) θ := fun a ↦ by
    have h1 := hasFDerivAt_softmax_apply θ a
    have h2 := h1.log (softmax_pos θ a).ne'
    have hmul := h1.mul h2
    convert hmul using 1
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecInnerCLM_apply]
    have hne : softmax θ a ≠ 0 := (softmax_pos θ a).ne'
    field_simp [hne]
  have hsum := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
  convert hsum using 1
  ext v
  simp only [vecInnerCLM_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, vecInner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hsym : fisherMatrix θ b a = fisherMatrix θ a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (fisherMatrix_isSymm θ) a) b
  rw [hsym]
  ring

private lemma hasFDerivAt_vecInner_softmax [DecidableEq A] [Nonempty A] (c θ : A → ℝ) :
    HasFDerivAt (fun θ' : A → ℝ ↦ ∑ a : A, softmax θ' a * c a)
      (vecInnerCLM (fisherMatrix θ *ᵥ c)) θ := by
  have hsum : HasFDerivAt (fun θ' : A → ℝ ↦ ∑ a : A, softmax θ' a * c a)
      (∑ a : A, c a • vecInnerCLM (fun b ↦ fisherMatrix θ a b)) θ := by
    refine HasFDerivAt.fun_sum fun a _ ↦ ?_
    exact (hasFDerivAt_softmax_apply θ a).mul_const (c a)
  convert hsum using 1
  ext v
  simp only [vecInnerCLM_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, vecInner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hsym : fisherMatrix θ b a = fisherMatrix θ a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (fisherMatrix_isSymm θ) a) b
  rw [hsym]
  ring

/-- Exact Fréchet derivative of `θ ↦ f_τ(θ, ν)`: its gradient equals
`gradParamLeft Q τ θ ν = F_θ(θ) (Q h_ν + τ θ) = F_θ(θ) (Q h_ν + τ (1 + log g_θ))`. -/
theorem hasFDerivAt_paramMatrixPayoff_left [DecidableEq A] [Nonempty A]
    (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ) :
    HasFDerivAt (fun θ' : A → ℝ ↦ paramMatrixPayoff Q τ θ' ν)
      (vecInnerCLM (gradParamLeft Q τ θ ν)) θ := by
  set c : A → ℝ := Q *ᵥ softmax ν
  have hfn : (fun θ' : A → ℝ ↦ paramMatrixPayoff Q τ θ' ν) =
      fun θ' ↦ (∑ a : A, softmax θ' a * c a) +
        τ * negShannonEntropy (softmax θ') + τ * shannonEntropy (softmax ν) := by
    ext θ'
    rw [paramMatrixPayoff_def, entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_mulVec,
      vecInner_apply, negShannonEntropy_def]
    ring
  rw [hfn]
  have htot := ((hasFDerivAt_vecInner_softmax c θ).add
    ((hasFDerivAt_negShannonEntropy_comp_softmax θ).const_mul τ)).add
    (hasFDerivAt_const (τ * shannonEntropy (softmax ν)) θ)
  convert htot using 1
  rw [gradParamLeft_eq_log_form]
  ext v
  simp only [vecInnerCLM_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul, vecInner_add_left,
    vecInner_smul_left, c]

/-- Exact Fréchet derivative of `ν ↦ f_τ(θ, ν)`: its gradient equals
`gradParamRight Q τ θ ν = F_ν(ν) (Qᵀ g_θ - τ ν) = F_ν(ν) (Qᵀ g_θ - τ (1 + log h_ν))`. -/
theorem hasFDerivAt_paramMatrixPayoff_right [DecidableEq B] [Nonempty B]
    (Q : Matrix A B ℝ) (τ : ℝ) (θ : A → ℝ) (ν : B → ℝ) :
    HasFDerivAt (fun ν' : B → ℝ ↦ paramMatrixPayoff Q τ θ ν')
      (vecInnerCLM (gradParamRight Q τ θ ν)) ν := by
  set c : B → ℝ := Qᵀ *ᵥ softmax θ
  have hfn : (fun ν' : B → ℝ ↦ paramMatrixPayoff Q τ θ ν') =
      fun ν' ↦ (∑ b : B, softmax ν' b * c b) -
        τ * negShannonEntropy (softmax ν') - τ * shannonEntropy (softmax θ) := by
    ext ν'
    rw [paramMatrixPayoff_def, entrRegMatrixPayoff_def,
      matrixPayoff_eq_vecInner_transpose_mulVec, vecInner_apply, negShannonEntropy_def]
    have hcomm : ∑ b : B, c b * softmax ν' b = ∑ b : B, softmax ν' b * c b :=
      Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  rw [hfn]
  have htot := ((hasFDerivAt_vecInner_softmax c ν).sub
    ((hasFDerivAt_negShannonEntropy_comp_softmax ν).const_mul τ)).sub
    (hasFDerivAt_const (τ * shannonEntropy (softmax θ)) ν)
  convert htot using 1
  rw [gradParamRight_eq_log_form]
  ext v
  simp only [vecInnerCLM_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_zero, Matrix.mulVec_sub, Matrix.mulVec_smul, vecInner_sub_left,
    vecInner_smul_left, c]

/-- **Minimum-norm Fisher-system characterization (Moore–Penrose NPG direction)**: projecting out
the mean `c = (∑ b, w b) / |A|` from any direction `w` preserves `fisherMatrix θ *ᵥ w` and
uniquely minimizes the squared Euclidean norm `l2NormSq u` among all solutions to the Fisher
linear system `fisherMatrix θ *ᵥ u = fisherMatrix θ *ᵥ w`. -/
theorem fisher_minNorm_npgDir [DecidableEq A] [Nonempty A] (θ w : A → ℝ) :
    let wMin : A → ℝ := fun a ↦ w a - (∑ b : A, w b) / (Fintype.card A : ℝ)
    fisherMatrix θ *ᵥ wMin = fisherMatrix θ *ᵥ w ∧
      ∀ u : A → ℝ, fisherMatrix θ *ᵥ u = fisherMatrix θ *ᵥ w → l2NormSq wMin ≤ l2NormSq u := by
  intro wMin
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : ∑ a : A, wMin a = 0 := by
    simp only [wMin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
    ring
  have hsub_const : wMin - w = fun _ ↦ -((∑ b : A, w b) / (Fintype.card A : ℝ)) := by
    ext a; simp [wMin]
  have hfeq : fisherMatrix θ *ᵥ wMin = fisherMatrix θ *ᵥ w := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, hsub_const, fisherMatrix_mulVec_const]
  refine ⟨hfeq, fun u hu ↦ ?_⟩
  have hker : fisherMatrix θ *ᵥ (u - wMin) = 0 := by
    rw [Matrix.mulVec_sub, hu, hfeq, sub_self]
  obtain ⟨c, hc⟩ := (fisherMatrix_mulVec_eq_zero_iff θ (u - wMin)).mp hker
  have hu_eq : u = wMin + fun _ ↦ c := by
    ext a
    have ha := hc a
    simp only [Pi.sub_apply] at ha
    simp only [Pi.add_apply]
    linarith
  rw [hu_eq, l2NormSq_add]
  have horth : vecInner wMin (fun _ ↦ c) = 0 := by
    rw [vecInner_apply, ← Finset.sum_mul, hmean, zero_mul]
  rw [horth, mul_zero, add_zero]
  linarith [l2NormSq_nonneg (fun _ : A ↦ c)]

/-- Vanilla NPG update for player 1 (`Formulation.tex` eq. `\eqref{equ:vanilla_NPG_1}`). -/
noncomputable def vanillaNPGStepTheta (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) : A → ℝ :=
  fun a ↦ (1 - η * τ) * θ a - η * (Q *ᵥ softmax ν) a +
    η * τ * (Real.log (∑ a' : A, Real.exp (θ a')) - 1)

/-- Vanilla NPG update for player 2, derived from
`ν + η (Qᵀ g_θ - τ (1 + log h_ν))` (`NPG_background.tex` eq. (92); note that
`Formulation.tex` eq. `\eqref{equ:vanilla_NPG_2}` writes the last term with the opposite sign). -/
noncomputable def vanillaNPGStepNu (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) : B → ℝ :=
  fun b ↦ (1 - η * τ) * ν b + η * (Qᵀ *ᵥ softmax θ) b +
    η * τ * (Real.log (∑ b' : B, Real.exp (ν b')) - 1)

/-- Joint one-step vanilla NPG operator on `(θ, ν)`. -/
noncomputable def vanillaNPGStep (Q : Matrix A B ℝ) (τ η : ℝ)
    (θν : (A → ℝ) × (B → ℝ)) : (A → ℝ) × (B → ℝ) :=
  (vanillaNPGStepTheta Q τ η θν.1 θν.2, vanillaNPGStepNu Q τ η θν.1 θν.2)

/-- Vanilla NPG iterate sequence initialized at `(θ₀, ν₀)`. -/
noncomputable def vanillaNPGSeq (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) : ℕ → (A → ℝ) × (B → ℝ)
  | 0 => (θ₀, ν₀)
  | t + 1 => vanillaNPGStep Q τ η (vanillaNPGSeq Q τ η θ₀ ν₀ t)

/-- Log-gradient form of `vanillaNPGStepTheta` (`NPG_background.tex` eq. (86)). -/
theorem vanillaNPGStepTheta_eq_grad_form [Nonempty A] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) :
    vanillaNPGStepTheta Q τ η θ ν =
      θ - η • (Q *ᵥ softmax ν + τ • (fun a ↦ 1 + Real.log (softmax θ a))) := by
  ext a
  simp only [vanillaNPGStepTheta, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    log_softmax]
  ring

/-- Log-gradient form of `vanillaNPGStepNu` (`NPG_background.tex` eq. (92)). -/
theorem vanillaNPGStepNu_eq_grad_form [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) :
    vanillaNPGStepNu Q τ η θ ν =
      ν + η • (Qᵀ *ᵥ softmax θ - τ • (fun b ↦ 1 + Real.log (softmax ν b))) := by
  ext b
  simp only [vanillaNPGStepNu, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    log_softmax]
  ring

/-- Vanilla NPG and modified NPG induce the exact same softmax policy for player 1. -/
theorem softmax_vanillaNPGStepTheta_eq_mod (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) :
    softmax (vanillaNPGStepTheta Q τ η θ ν) =
      softmax ((1 - η * τ) • θ - η • (Q *ᵥ softmax ν)) := by
  have hshift : vanillaNPGStepTheta Q τ η θ ν =
      fun a ↦ ((1 - η * τ) • θ - η • (Q *ᵥ softmax ν)) a +
        η * τ * (Real.log (∑ a' : A, Real.exp (θ a')) - 1) := by
    ext a
    simp [vanillaNPGStepTheta]
  rw [hshift, softmax_add_const]

/-- Vanilla NPG and modified NPG induce the exact same softmax policy for player 2. -/
theorem softmax_vanillaNPGStepNu_eq_mod (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) :
    softmax (vanillaNPGStepNu Q τ η θ ν) =
      softmax ((1 - η * τ) • ν + η • (Qᵀ *ᵥ softmax θ)) := by
  have hshift : vanillaNPGStepNu Q τ η θ ν =
      fun b ↦ ((1 - η * τ) • ν + η • (Qᵀ *ᵥ softmax θ)) b +
        η * τ * (Real.log (∑ b' : B, Real.exp (ν b')) - 1) := by
    ext b
    simp [vanillaNPGStepNu]
  rw [hshift, softmax_add_const]

/-- Policy-space equivalence of vanilla NPG to regularized MWU for player 1:
`g_{t+1}(a) ∝ g_t(a)^{1 - η τ} exp(-η (Q h_t)_a)`. -/
theorem softmax_vanillaNPGStepTheta_eq_mwu [Nonempty A] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) (a : A) :
    softmax (vanillaNPGStepTheta Q τ η θ ν) a =
      (softmax θ a ^ (1 - η * τ) * Real.exp (-η * (Q *ᵥ softmax ν) a)) /
        ∑ a' : A, softmax θ a' ^ (1 - η * τ) * Real.exp (-η * (Q *ᵥ softmax ν) a') := by
  rw [softmax_vanillaNPGStepTheta_eq_mod]
  have hrew : ∀ x : A, softmax θ x ^ (1 - η * τ) * Real.exp (-η * (Q *ᵥ softmax ν) x) =
      Real.exp (-(1 - η * τ) * Real.log (∑ b : A, Real.exp (θ b))) *
        Real.exp (((1 - η * τ) • θ - η • (Q *ᵥ softmax ν)) x) := fun x ↦ by
    rw [Real.rpow_def_of_pos (softmax_pos θ x), ← Real.exp_add, ← Real.exp_add, log_softmax]
    congr 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero _), softmax_apply]

/-- Policy-space equivalence of vanilla NPG to regularized MWU for player 2:
`h_{t+1}(b) ∝ h_t(b)^{1 - η τ} exp(η (Qᵀ g_t)_b)`. -/
theorem softmax_vanillaNPGStepNu_eq_mwu [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ : A → ℝ) (ν : B → ℝ) (b : B) :
    softmax (vanillaNPGStepNu Q τ η θ ν) b =
      (softmax ν b ^ (1 - η * τ) * Real.exp (η * (Qᵀ *ᵥ softmax θ) b)) /
        ∑ b' : B, softmax ν b' ^ (1 - η * τ) * Real.exp (η * (Qᵀ *ᵥ softmax θ) b') := by
  rw [softmax_vanillaNPGStepNu_eq_mod]
  have hrew : ∀ y : B, softmax ν y ^ (1 - η * τ) * Real.exp (η * (Qᵀ *ᵥ softmax θ) y) =
      Real.exp (-(1 - η * τ) * Real.log (∑ b' : B, Real.exp (ν b'))) *
        Real.exp (((1 - η * τ) • ν + η • (Qᵀ *ᵥ softmax θ)) y) := fun y ↦ by
    rw [Real.rpow_def_of_pos (softmax_pos ν y), ← Real.exp_add, ← Real.exp_add, log_softmax]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero _), softmax_apply]

end FisherAndVanillaNPG

/-! ### 4. Pitfall of vanilla NPG (`lemma:pitfall_NPG`) -/

section VanillaNPGPitfall

private lemma softmax_fin1 (ν : Fin 1 → ℝ) : softmax ν = fun _ ↦ (1 : ℝ) := by
  ext b
  fin_cases b
  simp [softmax_apply]

private lemma mulVec_softmax_fin1 {A : Type*} (Q : Matrix A (Fin 1) ℝ)
    (ν : Fin 1 → ℝ) (a : A) : (Q *ᵥ softmax ν) a = Q a 0 := by
  simp [Matrix.mulVec, dotProduct, softmax_fin1]

/-- **Fixed-point necessary condition for vanilla NPG with a dummy opponent (`|B| = 1`)**:
for `τ > 0` and `η > 0`, any fixed point `θ⋆` of `vanillaNPGStepTheta Q τ η · ν` satisfies
`softmax θ⋆ a = exp(-Q a 0 / τ - 1)` for all `a` (`NPG_background.tex` eq. (135)). -/
theorem vanillaNPG_fixed_point_softmax {A : Type*} [Fintype A] [Nonempty A]
    (Q : Matrix A (Fin 1) ℝ) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (θStar : A → ℝ) (ν : Fin 1 → ℝ)
    (hfix : vanillaNPGStepTheta Q τ η θStar ν = θStar) (a : A) :
    softmax θStar a = Real.exp (-Q a 0 / τ - 1) := by
  have ha := congrFun hfix a
  simp only [vanillaNPGStepTheta, mulVec_softmax_fin1] at ha
  have hητ : η * τ ≠ 0 := (mul_pos hη hτ).ne'
  have hlog : Real.log (softmax θStar a) = -Q a 0 / τ - 1 := by
    rw [log_softmax]
    have h1 : η * τ * (θStar a - Real.log (∑ a' : A, Real.exp (θStar a'))) =
        η * τ * (-Q a 0 / τ - 1) := by
      have htau : η * τ * (-Q a 0 / τ - 1) = -η * Q a 0 - η * τ := by
        field_simp [hτ.ne']
      rw [htau]
      linarith
    exact mul_left_cancel₀ hητ h1
  rw [← Real.exp_log (softmax_pos θStar a), hlog]

/-- Exact closed form for the unregularized (`τ = 0`) vanilla NPG iterates on `Q = [1, 1]ᵀ`
with dummy player 2 (`|B| = 1`): `θ_t(a) = θ_0(a) - t * η`. -/
theorem vanillaNPGSeq_zero_tau_closed_form (η : ℝ) (θ₀ : Fin 2 → ℝ) (ν₀ : Fin 1 → ℝ)
    (t : ℕ) (a : Fin 2) :
    (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 η θ₀ ν₀ t).1 a =
      θ₀ a - (t : ℝ) * η := by
  induction t with
  | zero => simp [vanillaNPGSeq]
  | succ k ih =>
    simp only [vanillaNPGSeq, vanillaNPGStep, vanillaNPGStepTheta, mulVec_softmax_fin1,
      Matrix.of_apply, mul_zero, sub_zero, one_mul, zero_mul, add_zero, ih, Nat.cast_add,
      Nat.cast_one]
    ring

/-- **Lemma `lemma:pitfall_NPG` (`τ = 0`)**: on `Q = [1, 1]ᵀ` with `|B| = 1`, the unregularized
vanilla NPG parameter iterates do not converge for any stepsize `η > 0` and any initialization. -/
theorem not_tendsto_vanillaNPG_zero_tau {η : ℝ} (hη : 0 < η)
    (θ₀ : Fin 2 → ℝ) (ν₀ : Fin 1 → ℝ) (θStar : Fin 2 → ℝ) :
    ¬ Tendsto (fun t ↦ (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))
        0 η θ₀ ν₀ t).1) atTop (𝓝 θStar) := by
  intro htend
  have h0 : Tendsto (fun t ↦ (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))
      0 η θ₀ ν₀ t).1 0) atTop (𝓝 (θStar 0)) :=
    (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp htend
  have hshift : Tendsto (fun t ↦ (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))
      0 η θ₀ ν₀ (t + 1)).1 0) atTop (𝓝 (θStar 0)) :=
    (tendsto_add_atTop_iff_nat 1).mpr h0
  have hdiff := hshift.sub h0
  simp only [sub_self] at hdiff
  have hconst : (fun t : ℕ ↦
      (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 η θ₀ ν₀ (t + 1)).1 0 -
      (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 η θ₀ ν₀ t).1 0) =
      fun _ ↦ -η := by
    ext t
    rw [vanillaNPGSeq_zero_tau_closed_form, vanillaNPGSeq_zero_tau_closed_form, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [hconst] at hdiff
  have hzero : (0 : ℝ) = -η := tendsto_nhds_unique hdiff tendsto_const_nhds
  linarith

/-- **Lemma `lemma:pitfall_NPG` (`τ > 0`)**: for every `τ > 0`, on `Q = [-2τ, -2τ]ᵀ` with
`|B| = 1`, the vanilla NPG parameter iterates have no fixed point and therefore do not converge
for any stepsize `η > 0` and any initialization (`NPG_background.tex`, proof of
`\label{lemma:pitfall_NPG}`). -/
theorem not_tendsto_vanillaNPG_pos_tau {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (θ₀ : Fin 2 → ℝ) (ν₀ : Fin 1 → ℝ) (θStar : Fin 2 → ℝ) :
    ¬ Tendsto (fun t ↦ (vanillaNPGSeq (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ -2 * τ)
        τ η θ₀ ν₀ t).1) atTop (𝓝 θStar) := by
  intro htend
  set Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -2 * τ
  set F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ ↦ vanillaNPGStepTheta Q τ η θ ν₀
  have hstep : ∀ t, (vanillaNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 =
      F (vanillaNPGSeq Q τ η θ₀ ν₀ t).1 := fun t ↦ by
    ext a
    simp only [F, vanillaNPGSeq, vanillaNPGStep, vanillaNPGStepTheta, mulVec_softmax_fin1]
  have hcont : Continuous F := by
    refine continuous_pi fun a ↦ ?_
    have hZ_cont : Continuous (fun θ : Fin 2 → ℝ ↦ ∑ a' : Fin 2, Real.exp (θ a')) := by
      simp only [Fin.sum_univ_two]
      exact (Real.continuous_exp.comp (continuous_apply 0)).add
        (Real.continuous_exp.comp (continuous_apply 1))
    have hZ_ne : ∀ θ : Fin 2 → ℝ, ∑ a' : Fin 2, Real.exp (θ a') ≠ 0 := fun θ ↦
      (Finset.sum_pos (fun a' _ ↦ Real.exp_pos (θ a')) Finset.univ_nonempty).ne'
    have hlog_cont : Continuous (fun θ : Fin 2 → ℝ ↦ Real.log (∑ a' : Fin 2, Real.exp (θ a'))) :=
      hZ_cont.log hZ_ne
    have hrew : (fun θ : Fin 2 → ℝ ↦ F θ a) =
        fun θ ↦ (1 - η * τ) * θ a - η * Q a 0 +
          η * τ * (Real.log (∑ a' : Fin 2, Real.exp (θ a')) - 1) := by
      ext θ
      simp [F, vanillaNPGStepTheta, mulVec_softmax_fin1]
    rw [hrew]
    exact (((continuous_const.mul (continuous_apply a)).sub continuous_const).add
      (continuous_const.mul (hlog_cont.sub continuous_const)))
  have hshift : Tendsto (fun t ↦ (vanillaNPGSeq Q τ η θ₀ ν₀ (t + 1)).1) atTop (𝓝 θStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hF_tend : Tendsto (fun t ↦ (vanillaNPGSeq Q τ η θ₀ ν₀ (t + 1)).1) atTop (𝓝 (F θStar)) := by
    simp_rw [hstep]
    exact hcont.continuousAt.tendsto.comp htend
  have hfix : vanillaNPGStepTheta Q τ η θStar ν₀ = θStar :=
    tendsto_nhds_unique hF_tend hshift
  have hsm := vanillaNPG_fixed_point_softmax Q hτ hη θStar ν₀ hfix 0
  have hval : -Q 0 0 / τ - 1 = 1 := by
    simp only [Q, Matrix.of_apply]
    field_simp [hτ.ne']
    ring
  rw [hval] at hsm
  have hle1 : softmax θStar 0 ≤ 1 := by
    calc softmax θStar 0
        ≤ ∑ a : Fin 2, softmax θStar a :=
          Finset.single_le_sum (fun a _ ↦ softmax_nonneg θStar a) (Finset.mem_univ 0)
      _ = 1 := sum_softmax θStar
  have hexp1 : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  linarith

/-- **Lemma `lemma:pitfall_NPG` (Pitfall of vanilla NPG)**: for every regularization parameter
`τ ≥ 0`, there exists a zero-sum matrix game with dummy player 2 (`|B| = 1`) such that the
vanilla NPG parameter sequence `(θ_t, ν_t)` does not converge for any stepsize `η > 0` and any
initialization (`Formulation.tex` `\label{lemma:pitfall_NPG}`). -/
theorem lemma_pitfall_NPG {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ Q : Matrix (Fin 2) (Fin 1) ℝ,
      ∀ {η : ℝ}, 0 < η → ∀ (θ₀ : Fin 2 → ℝ) (ν₀ : Fin 1 → ℝ)
        (θStar : Fin 2 → ℝ) (νStar : Fin 1 → ℝ),
        ¬ Tendsto (vanillaNPGSeq Q τ η θ₀ ν₀) atTop (𝓝 (θStar, νStar)) := by
  rcases hτ.eq_or_lt with rfl | hpos
  · refine ⟨Matrix.of fun _ _ ↦ (1 : ℝ), fun hη θ₀ ν₀ θStar νStar htend ↦ ?_⟩
    exact not_tendsto_vanillaNPG_zero_tau hη θ₀ ν₀ θStar
      (continuous_fst.continuousAt.tendsto.comp htend)
  · refine ⟨Matrix.of fun _ _ ↦ -2 * τ, fun hη θ₀ ν₀ θStar νStar htend ↦ ?_⟩
    exact not_tendsto_vanillaNPG_pos_tau hpos hη θ₀ ν₀ θStar
      (continuous_fst.continuousAt.tendsto.comp htend)

end VanillaNPGPitfall

end Papers.arxiv_2210_12812
