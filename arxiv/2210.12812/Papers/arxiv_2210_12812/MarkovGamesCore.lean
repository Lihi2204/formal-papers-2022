module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v2, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovGame.Basic
public import Papers.arxiv_2210_12812.FunctionApproxMatrix

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Theory of Entropy-Regularized Two-Player Zero-Sum Markov Games

Formalization of the foundational Markov-game definitions, soft Bellman optimality, existence and
uniqueness of parameterized Nash equilibria, and `Q`-matrix Lipschitz/KL sensitivity from
Section 6 (`Markov.tex`) and Appendix E (`Appendix.tex`) of Pattathil, Zhang, and Ozdaglar,
*Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter
Convergence* (`arXiv:2210.12812v2`), bridged directly to the canonical Markov-game carrier
`PaperLib.Probability.MarkovGame.Basic`.

## Main declarations

* `ZeroSumMarkovGame`, `mgQMat`, `IsMGPolicy`, `mgEvalOp`, `mgValue`, `mgQValue`,
  `mgValue_sub_zero_bounds`, `norm_mgValue_zero_sub_le`,
  `mgValue_zero_exploitability_of_saddle_close`: discounted two-player zero-sum Markov games and
  policy evaluation via Banach contraction.
* `mgBellmanOp`, `mgOptValue`, `mgOptQ`, `mgOptPolicyG`, `mgOptPolicyH`, `mgOptPolicy_saddle`,
  `norm_mgQMat_sub_mgOptQ_le`: soft Bellman optimality operator and minimax value uniqueness.
* `IsPolicyEpsNashMG`, `IsParamEpsNashMG`, `mgOptTheta`, `mgOptNu`, `lemma_exist_para_NE`,
  `isParamEpsNashMG_zero_of_l1_close`, `lemma_exist_para_eps_NE_zero`: parameterized `ε`-NE and
  existence/uniqueness of tabular equilibria.
* `lemma_smooth_wrtQ_l1`, `lemma_smooth_wrtQ_l2`, `pairKL_entrRegMatrixSaddle_le`,
  `mgMatrixOptTheta`, `mgMatrixOptNu`, `l2NormSq_mgMatrixOpt_sub_le`: smoothness of regularized
  NE policies and parameters with respect to `Q`.
* `IsFAMGPolicy`, `mgFAProjQ`, `lemma_smooth_wrtQ_FA`, `mgFABellmanOp`, `mgFAOptValue`,
  `mgFAOptQ`, `mgFAOptPolicyG`, `mgFAOptPolicyH`, `mgFAOptTheta`, `mgFAOptNu`,
  `IsFAPolicyEpsNashMG`, `IsFAInClassEpsNashMG`, `lemma_exist_para_NE_FA`,
  `isFAInClassEpsNashMG_zero_of_l1_close`, `lemma_exist_para_eps_NE_FA_zero`,
  `norm_mgQMat_sub_mgFAOptQ_le`, `l2NormSq_onpgFALimit_sub_le`: linear function approximation.
* `ZeroSumMarkovGame.kernel`, `ZeroSumMarkovGame.isMarkovGameKernel`,
  `mgQMat_eq_horizon_mgQValue`, `mgValue_eq_mgRegPolicyValue`, `mgValue_eq_tsum`,
  `mgOptValue_eq_mgOptimalValue`, `mgFAOptValue_eq_mgOptimalValue`: canonical bridge to
  `PaperLib.Probability.MarkovGame.Basic` and infinite-horizon discounted series formula.

## Source correspondence

`Markov.tex` and `Appendix.tex`.

## Formalization Notes

* **Uniform min–max cost and entropy sign convention (`Markov.tex` lines 24, 52, 173, 182, 189,
  249 and `Appendix.tex` lines 1602, 1684, 1727, 1741–1767)**: the source manuscript mixes reward
  and cost conventions across Section 6 and Appendix E—describing `r` as a reward while Player 1
  minimizes and Player 2 maximizes (`Markov.tex` line 24, `V^*_τ = min_θ max_ν V^{θ,ν}_τ` at
  line 182), printing `V^{g, h*} ≤ V^{g*, h*} ≤ V^{g*, h}` (`Markov.tex` line 52), writing
  `r_t - τ log g_θ + τ log h_ν` in Eq. (6.4) (`Markov.tex` line 173, whose expectation
  `r + τ H(g) - τ H(h)` flips the entropy signs relative to `xᵀ Q y - τ H(x) + τ H(y)` in
  Eq. (2.4) and `Appendix.tex` line 1334), defining `f_τ := -gᵀ Q h - τ H(g) + τ H(h)` in
  Eq. (6.6) (`Markov.tex` line 189) alongside `Q_{t+1} = r + γ E[f_τ]` (`Markov.tex` line 249)
  vs. `r + γ E[-f_τ]` (`Appendix.tex` lines 1602, 1684), and writing `max_θ min_ν` with
  `V^{θ*,ν} ≥ V^* ≥ V^{θ,ν*}` in `Appendix.tex` lines 1727 and 1741–1767. Following
  Eq. (2.4), `Markov.tex` lines 24 and 182, and `Appendix.tex` lines 1321, 1334, 1454–1455, and
  1657, this formalization uses a single uniform min–max cost convention (`r` as stage cost paid by
  Player 1 to Player 2, `f_τ(Q; g, h) = gᵀ Q h - τ H(g) + τ H(h)`, and `V^{g, h}_τ` with stage
  term `r_t + τ log g - τ log h`).
* In `Markov.tex` Definition 6.1 (line 119), the inequalities are printed as
  `V^{\tilde\theta,\nu}(s) - ε ≥ V^{\tilde\theta,\tilde\nu}(s) ≥ V^{\theta,\tilde\nu}(s) + ε`,
  which is unsatisfiable for every `ε > 0` (setting `ν = \tilde\nu` yields `-ε ≥ 0`);
  `IsParamEpsNashMG` and `IsFAInClassEpsNashMG` use the repaired inequalities consistent with
  Player 1 minimizing and Player 2 maximizing.
* In `Appendix.tex` lines 1470–1474, squaring `1 / τ` yields `1 / τ` instead of `1 / τ²`;
  `l2NormSq_mgMatrixOpt_sub_le` and `l2NormSq_onpgFALimit_sub_le` prove the repaired `1 / τ²`
  parameter sensitivity bounds.
* For `τ = 0`, an exact finite-parameter softmax NE (`ε = 0`) need not exist when the unique NE
  lies on the simplex boundary; `lemma_exist_para_NE` and `lemma_exist_para_NE_FA` prove exact
  finite-parameter existence for `τ > 0`, while `isPolicyNashMG_mgOptPolicy`,
  `isFAPolicyNashMG_mgFAOptPolicy`, `lemma_exist_para_eps_NE_zero`, and
  `lemma_exist_para_eps_NE_FA_zero` establish exact policy-space NE existence and finite-parameter
  `ε`-NE existence for `τ = 0`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff l2Dist l2Dist_nonneg)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### Shared private contraction, saddle-point, and sensitivity helpers -/

section PrivateHelpers
private lemma negEnt_conv {A : Type*} [Fintype A] :
    ConvexOn ℝ {p : A → ℝ | IsProbDist p} negShannonEntropy :=
  isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one
private lemma fixedPoint_le_of_mono {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)} {k : ℝ≥0}
    (hf : ContractingWith k T) (hmono : Monotone T) {V : S → ℝ} (hV : T V ≤ V) (s : S) :
    hf.fixedPoint T s ≤ V s :=
  le_of_tendsto' ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V)) fun n ↦
    (Nat.rec le_rfl (fun m ih ↦ Function.iterate_succ_apply' T m V ▸ (hmono ih).trans hV) n :
      T^[n] V ≤ V) s
private lemma le_fixedPoint_of_mono {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)} {k : ℝ≥0}
    (hf : ContractingWith k T) (hmono : Monotone T) {V : S → ℝ} (hV : V ≤ T V) (s : S) :
    V s ≤ hf.fixedPoint T s :=
  ge_of_tendsto' ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V)) fun n ↦
    (Nat.rec le_rfl (fun m ih ↦ Function.iterate_succ_apply' T m V ▸ hV.trans (hmono ih)) n :
      V ≤ T^[n] V) s
private lemma l1NormVec_convex_sub_le {A : Type*} [Fintype A] {p u : A → ℝ}
    (hp : IsProbDist p) (hu : IsProbDist u) {δ : ℝ} (hδ : 0 ≤ δ) :
    l1NormVec (((1 - δ) • p + δ • u) - p) ≤ 2 * δ := by
  rw [show ((1 - δ) • p + δ • u) - p = δ • (u + -p) by ext; simp; ring,
    l1NormVec_smul, abs_of_nonneg hδ]
  exact (mul_le_mul_of_nonneg_left (l1NormVec_add_le _ _) hδ).trans_eq (by
    rw [l1NormVec_neg, l1NormVec_of_isProbDist hu, l1NormVec_of_isProbDist hp]; ring)
private lemma mix_uniform_pos {A : Type*} [Fintype A] [Nonempty A] {p : A → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a : A) :
    0 < ((1 - δ) • p + δ • fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) a := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hp.nonneg a, mul_pos hδ0 (inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := A))))]
private lemma l2Dist_le_l1 {A : Type*} [Fintype A] (u v : A → ℝ) :
    l2Dist u v ≤ l1NormVec (u - v) := by
  nlinarith [l2Dist_sq_le_l1NormVec_sq u v, l2Dist_nonneg u v, l1NormVec_nonneg (u - v)]
private lemma contractingWith_of_norm_le {S : Type*} [Fintype S] {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    {T : (S → ℝ) → (S → ℝ)} (hT : ∀ V₁ V₂, ‖T V₁ - T V₂‖ ≤ γ * ‖V₁ - V₂‖) :
    ContractingWith (⟨γ, h0⟩ : ℝ≥0) T :=
  ⟨Subtype.mk_lt_mk.mpr h1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ by
    change dist (T V₁) (T V₂) ≤ γ * dist V₁ V₂; simpa only [dist_eq_norm] using hT V₁ V₂⟩
private lemma eps_mix_delta {γ ε : ℝ} (hγ : γ < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 6 * δ / (1 - γ) ^ 2 ≤ ε :=
  ⟨min (1 / 2) (ε * (1 - γ) ^ 2 / 6), lt_min (by norm_num) (by have := sub_pos.mpr hγ; positivity),
    (min_le_left _ _).trans (by norm_num), (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hγ))).mpr
      (by linarith [min_le_right (1 / 2 : ℝ) (ε * (1 - γ) ^ 2 / 6)])⟩
private lemma entrReg_val_mono {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {Q₁ Q₂ : Matrix A B ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hQ : ∀ a b, Q₁ a b ≤ Q₂ a b) :
    entrRegMatrixValue Q₁ τ ≤ entrRegMatrixValue Q₂ τ :=
  regMatrixValue_mono hτ continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv negEnt_conv hQ
private lemma entrReg_val_sub_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q₁ Q₂ : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |entrRegMatrixValue Q₁ τ - entrRegMatrixValue Q₂ τ| ≤ ‖Q₁ - Q₂‖ :=
  abs_regMatrixValue_sub_le hτ Q₁ Q₂ continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv negEnt_conv
private lemma entrReg_saddle_val_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixPayoff Q τ (entrRegMatrixSaddle Q τ).1 (entrRegMatrixSaddle Q τ).2 =
      entrRegMatrixValue Q τ := by
  rw [entrRegMatrixPayoff_eq_regMatrixPayoff, entrRegMatrixSaddle_def, entrRegMatrixValue_def]
  exact regMatrixSaddle_payoff_eq_regMatrixValue hτ Q continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv negEnt_conv
private lemma l2NormSq_param_diff_aux {C B A' B' : Type*} [Fintype C] [Fintype B] [Fintype A']
    [Fintype B'] (Md M₂ : Matrix C B ℝ) (Q₁ Q₂ : Matrix A' B' ℝ) (v₁ v₂ : B → ℝ)
    (hv₁ : IsProbDist v₁) {τ : ℝ} (sgn : ℝ) (hτ : 0 < τ) (hsgn : sgn ^ 2 = 1)
    (hv : l1NormVec (v₁ - v₂) ≤ (2 / τ) * ‖Q₁ - Q₂‖) :
    l2NormSq ((sgn * τ⁻¹) • (Md *ᵥ v₁ + M₂ *ᵥ (v₁ - v₂))) ≤
      (2 / τ ^ 2) * (matrixFrobSq Md + (4 / τ ^ 2) * matrixFrobSq M₂ * matrixFrobSq (Q₁ - Q₂)) := by
  rw [l2NormSq_smul, mul_pow, hsgn, one_mul, inv_pow]
  have hpar : l2NormSq (Md *ᵥ v₁ + M₂ *ᵥ (v₁ - v₂)) + l2NormSq (Md *ᵥ v₁ - M₂ *ᵥ (v₁ - v₂)) =
      2 * l2NormSq (Md *ᵥ v₁) + 2 * l2NormSq (M₂ *ᵥ (v₁ - v₂)) := by
    simp only [l2NormSq_apply, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb₁ : l2NormSq (Md *ᵥ v₁) ≤ matrixFrobSq Md := by
    simpa [l1NormVec_of_isProbDist hv₁] using l2NormSq_mulVec_le_frobSq_mul_l1 Md v₁
  have hsq : l1NormVec (v₁ - v₂) ^ 2 ≤ (4 / τ ^ 2) * matrixFrobSq (Q₁ - Q₂) := by
    have h1 := pow_le_pow_left₀ (l1NormVec_nonneg _) hv 2
    have h2 : ‖Q₁ - Q₂‖ ^ 2 ≤ matrixFrobSq (Q₁ - Q₂) := matrixFrobNorm_sq (Q₁ - Q₂) ▸
      pow_le_pow_left₀ (norm_nonneg _) (matrixMaxNorm_le_frobNorm _) 2
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (sq_nonneg τ),
      show ((2 / τ) * ‖Q₁ - Q₂‖) ^ 2 = (4 / τ ^ 2) * ‖Q₁ - Q₂‖ ^ 2 by ring]
  have hb₂ := (l2NormSq_mulVec_le_frobSq_mul_l1 M₂ (v₁ - v₂)).trans
    (mul_le_mul_of_nonneg_left hsq (matrixFrobSq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (show l2NormSq (Md *ᵥ v₁ + M₂ *ᵥ (v₁ - v₂)) ≤
      2 * matrixFrobSq Md + 2 * (matrixFrobSq M₂ * ((4 / τ ^ 2) * matrixFrobSq (Q₁ - Q₂))) by
      linarith [l2NormSq_nonneg (Md *ᵥ v₁ - M₂ *ᵥ (v₁ - v₂))])
    (by positivity)).trans_eq (by field_simp [hτ.ne'])
private lemma kl_pos_nonneg {C : Type*} [Fintype C] {p q : C → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) (hpos : ∀ x, 0 < q x) : 0 ≤ discreteKLDiv p q :=
  discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one fun _ h0 ↦
    absurd h0 (hpos _).ne'
private lemma entrRegMatrixPayoff_br_right_sub {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) (g : A → ℝ) {h : B → ℝ} (hh : IsProbDist h) :
    entrRegMatrixPayoff Q τ g (softmax (fun b ↦ (Qᵀ *ᵥ g) b / τ)) - entrRegMatrixPayoff Q τ g h =
      τ * discreteKLDiv h (softmax (fun b ↦ (Qᵀ *ᵥ g) b / τ)) := by
  have h1 := linear_sub_tau_entropy_sub_softmax hτ (-(Qᵀ *ᵥ g)) hh
  have hvn : ∀ q : B → ℝ, vecInner (-(Qᵀ *ᵥ g)) q = -vecInner (Qᵀ *ᵥ g) q := fun _ ↦ by
    simp [vecInner_apply, Finset.sum_neg_distrib]
  rw [show (fun b ↦ -(-(Qᵀ *ᵥ g)) b / τ) = fun b ↦ (Qᵀ *ᵥ g) b / τ by ext; simp,
    hvn h, hvn (softmax _)] at h1
  simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_transpose_mulVec]; linarith
private lemma entrRegMatrixPayoff_sub_br_left {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) {g : A → ℝ} (hg : IsProbDist g) (h : B → ℝ) :
    entrRegMatrixPayoff Q τ g h - entrRegMatrixPayoff Q τ (softmax (fun a ↦ -(Q *ᵥ h) a / τ)) h =
      τ * discreteKLDiv g (softmax (fun a ↦ -(Q *ᵥ h) a / τ)) := by
  have h1 := linear_sub_tau_entropy_sub_softmax hτ (Q *ᵥ h) hg
  simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_mulVec]
  rw [vecInner_comm g, vecInner_comm (softmax _)]; linarith
end PrivateHelpers

/-! ### 1. Two-player zero-sum discounted Markov games and Q-matrix operator -/

/-- Two-player zero-sum discounted Markov game `(S, A, B, P, r, γ)` (`Markov.tex` lines 21–24),
with stage cost `r(s, a, b) ∈ [0, 1]` paid by Player 1 (minimizer) to Player 2 (maximizer),
kernel `P(· | s, a, b) : PMF S`, and `γ ∈ [0, 1)` (normalizing `Markov.tex` line 24, which calls
`r` a reward while stating Player 1 minimizes and Player 2 maximizes). -/
structure ZeroSumMarkovGame (S A B : Type*) where
  /-- Stage cost `r(s, a, b) ∈ [0, 1]` paid by Player 1 to Player 2. -/
  reward : S → A → B → ℝ
  /-- Lower bound `0 ≤ r(s, a, b)`. -/
  reward_nonneg : ∀ s a b, 0 ≤ reward s a b
  /-- Upper bound `r(s, a, b) ≤ 1`. -/
  reward_le_one : ∀ s a b, reward s a b ≤ 1
  /-- Markov transition probability kernel `P(· | s, a, b) ∈ Δ(S)`. -/
  trans : S → A → B → PMF S
  /-- Discount factor `γ ∈ [0, 1)`. -/
  γ : ℝ
  /-- Nonnegativity `0 ≤ γ`. -/
  hγ_nonneg : 0 ≤ γ
  /-- Strict contraction bound `γ < 1`. -/
  hγ_lt_one : γ < 1

section QOperator
variable {S A B : Type*}
/-- Positivity of `1 - G.γ`. -/
theorem ZeroSumMarkovGame.one_sub_gamma_pos (G : ZeroSumMarkovGame S A B) : 0 < 1 - G.γ :=
  sub_pos.mpr G.hγ_lt_one
/-- State-action Q-matrix `Q_V(s)(a, b) = r(s, a, b) + γ ∑_{s'} P(s' | s, a, b) V(s')`. -/
@[expose] noncomputable def mgQMat [Fintype S] (G : ZeroSumMarkovGame S A B) (V : S → ℝ) (s : S) :
    Matrix A B ℝ :=
  Matrix.of fun a b ↦ G.reward s a b + G.γ * ∑ s' : S, (G.trans s a b s').toReal * V s'
/-- Entrywise evaluation formula for `mgQMat`. -/
@[simp] theorem mgQMat_apply [Fintype S] (G : ZeroSumMarkovGame S A B) (V : S → ℝ) (s : S)
    (a : A) (b : B) :
    mgQMat G V s a b = G.reward s a b + G.γ * ∑ s' : S, (G.trans s a b s').toReal * V s' := rfl
/-- Entrywise monotonicity of `mgQMat` in `V`. -/
theorem mgQMat_mono [Fintype S] (G : ZeroSumMarkovGame S A B) {V₁ V₂ : S → ℝ} (hV : V₁ ≤ V₂)
    (s : S) (a : A) (b : B) : mgQMat G V₁ s a b ≤ mgQMat G V₂ s a b := by
  simp only [mgQMat_apply]; gcongr; exacts [G.hγ_nonneg, hV _]
/-- Constant-shift equivariance `mgQMat G (V + const S c) s a b = mgQMat G V s a b + γ * c`. -/
theorem mgQMat_add_const [Fintype S] (G : ZeroSumMarkovGame S A B) (V : S → ℝ) (c : ℝ)
    (s : S) (a : A) (b : B) :
    mgQMat G (V + Function.const S c) s a b = mgQMat G V s a b + G.γ * c := by
  simp only [mgQMat_apply, Pi.add_apply, Function.const_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one (G.trans s a b), one_mul]; ring
/-- Nonnegativity of `mgQMat G V` when `V ≥ 0`. -/
theorem mgQMat_nonneg [Fintype S] (G : ZeroSumMarkovGame S A B) {V : S → ℝ}
    (hV : ∀ s', 0 ≤ V s') (s : S) (a : A) (b : B) : 0 ≤ mgQMat G V s a b :=
  add_nonneg (G.reward_nonneg s a b) <|
    mul_nonneg G.hγ_nonneg (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hV s'))
/-- Upper bound `mgQMat G V s a b ≤ 1 / (1 - G.γ)` when `∀ s', V s' ≤ 1 / (1 - G.γ)`. -/
theorem mgQMat_le_inv_one_sub [Fintype S] (G : ZeroSumMarkovGame S A B) {V : S → ℝ}
    (hV : ∀ s', V s' ≤ 1 / (1 - G.γ)) (s : S) (a : A) (b : B) :
    mgQMat G V s a b ≤ 1 / (1 - G.γ) := by
  have hsum : ∑ s' : S, (G.trans s a b s').toReal * V s' ≤ 1 / (1 - G.γ) :=
    (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s') ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
  exact (add_le_add (G.reward_le_one s a b) (mul_le_mul_of_nonneg_left hsum G.hγ_nonneg)).trans_eq
    (by field_simp [G.one_sub_gamma_pos.ne']; ring)
/-- Interval invariance: `V ∈ [0, 1/(1-γ)]` implies `mgQMat G V s a b ∈ [0, 1/(1-γ)]`. -/
theorem mgQMat_mem_Icc [Fintype S] (G : ZeroSumMarkovGame S A B) {V : S → ℝ}
    (hV : ∀ s', 0 ≤ V s' ∧ V s' ≤ 1 / (1 - G.γ)) (s : S) (a : A) (b : B) :
    0 ≤ mgQMat G V s a b ∧ mgQMat G V s a b ≤ 1 / (1 - G.γ) :=
  ⟨mgQMat_nonneg G (fun s' ↦ (hV s').1) s a b, mgQMat_le_inv_one_sub G (fun s' ↦ (hV s').2) s a b⟩
/-- Elementwise max-norm contraction `‖mgQMat G V₁ s - mgQMat G V₂ s‖ ≤ G.γ * ‖V₁ - V₂‖`. -/
theorem norm_mgQMat_sub_le [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (V₁ V₂ : S → ℝ) (s : S) :
    ‖mgQMat G V₁ s - mgQMat G V₂ s‖ ≤ G.γ * ‖V₁ - V₂‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg G.hγ_nonneg (norm_nonneg _))).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg G.hγ_nonneg (norm_nonneg _))).mpr fun b ↦ by
      rw [Matrix.sub_apply, Real.norm_eq_abs, show mgQMat G V₁ s a b - mgQMat G V₂ s a b =
          G.γ * ∑ s' : S, (G.trans s a b s').toReal * (V₁ s' - V₂ s') by
            simp only [mgQMat_apply, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib],
        abs_mul, abs_of_nonneg G.hγ_nonneg]
      have hsum : ∑ s' : S, |(G.trans s a b s').toReal * (V₁ s' - V₂ s')| ≤ ‖V₁ - V₂‖ :=
        calc ∑ s' : S, |(G.trans s a b s').toReal * (V₁ s' - V₂ s')|
            ≤ ∑ s' : S, (G.trans s a b s').toReal * ‖V₁ - V₂‖ :=
              Finset.sum_le_sum fun s' _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                have hle : |V₁ s' - V₂ s'| ≤ ‖V₁ - V₂‖ := by
                  simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (V₁ - V₂) s'
                exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
          _ = ‖V₁ - V₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum) G.hγ_nonneg
private lemma norm_mgQMat_sub_opt_aux [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (VStar V' f : S → ℝ) {εv εQ : ℝ} (hεv : 0 ≤ εv) (hεQ : 0 ≤ εQ)
    (hV' : ∀ s, |V' s - f s| ≤ εv) (hf : ∀ s, |f s - VStar s| ≤ εQ) (s : S) :
    ‖mgQMat G V' s - mgQMat G VStar s‖ ≤ G.γ * (εv + εQ) :=
  (norm_mgQMat_sub_le G V' VStar s).trans <| mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (add_nonneg hεv hεQ)).mpr fun s' ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      linarith [abs_sub_le (V' s') (f s') (VStar s'), hV' s', hf s']) G.hγ_nonneg
private lemma projBellman_mem_Icc_aux [Fintype S] [Fintype A] [Nonempty A]
    (G : ZeroSumMarkovGame S A A) {τ : ℝ} (hτ : 0 ≤ τ) (P : Matrix A A ℝ → Matrix A A ℝ)
    (hPm : ∀ {Q₁ Q₂}, (∀ a b, Q₁ a b ≤ Q₂ a b) → ∀ a b, P Q₁ a b ≤ P Q₂ a b)
    (hPI : ∀ {Q m M}, (∀ a b, m ≤ Q a b) → (∀ a b, Q a b ≤ M) → ∀ a b, m ≤ P Q a b ∧ P Q a b ≤ M)
    {T : (S → ℝ) → (S → ℝ)} (hT : ∀ V s, T V s = entrRegMatrixValue (P (mgQMat G V s)) τ)
    (hc : ContractingWith (⟨G.γ, G.hγ_nonneg⟩ : ℝ≥0) T) (s : S) :
    0 ≤ hc.fixedPoint T s ∧ hc.fixedPoint T s ≤ 1 / (1 - G.γ) := by
  have hmono : Monotone T := fun _ _ hV s' ↦ by
    rw [hT, hT]; exact entrReg_val_mono hτ (hPm (mgQMat_mono G hV s'))
  refine ⟨le_fixedPoint_of_mono hc hmono (V := 0) (fun s' ↦ ?_) s,
    fixedPoint_le_of_mono hc hmono (V := fun _ ↦ 1 / (1 - G.γ)) (fun s' ↦ ?_) s⟩
  · have hm := hPI (mgQMat_nonneg G (fun _ ↦ le_rfl) s')
      (fun a b ↦ by simpa using G.reward_le_one s' a b)
    rw [hT]; exact (entrRegMatrixValue_mem_Icc _ hτ (fun a b ↦ (hm a b).1) (fun a b ↦ (hm a b).2)).1
  · have hm := hPI (mgQMat_nonneg G (fun _ ↦ div_nonneg zero_le_one G.one_sub_gamma_pos.le) s')
      (mgQMat_le_inv_one_sub G (fun _ ↦ le_rfl) s')
    rw [hT]; exact (entrRegMatrixValue_mem_Icc _ hτ (fun a b ↦ (hm a b).1) (fun a b ↦ (hm a b).2)).2
end QOperator

/-! ### 2. Stationary policies and policy evaluation via Banach contraction -/

section PolicyEvaluation
variable {S A B : Type*}
/-- Stationary Markov policy predicate: `g s ∈ Δ(A)` for every state `s ∈ S`. -/
@[expose] def IsMGPolicy [Fintype A] (g : S → A → ℝ) : Prop := ∀ s : S, IsProbDist (g s)
/-- Every statewise softmax policy satisfies `IsMGPolicy`. -/
theorem isMGPolicy_softmax [Fintype A] [Nonempty A] (θ : S → A → ℝ) :
    IsMGPolicy (fun s ↦ softmax (θ s)) := fun s ↦ isProbDist_softmax (θ s)

variable [Fintype S] [Fintype A] [Fintype B]
/-- Policy Bellman evaluation operator `(T^{g,h}_τ V)(s) = f_τ(Q_V(s); g(·|s), h(·|s))`. -/
@[expose] noncomputable def mgEvalOp (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    (g : S → A → ℝ) (h : S → B → ℝ) (V : S → ℝ) (s : S) : ℝ :=
  entrRegMatrixPayoff (mgQMat G V s) τ (g s) (h s)
/-- Monotonicity of `mgEvalOp G τ g h` for stationary policies `g, h`. -/
theorem mgEvalOp_mono (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) :
    Monotone (mgEvalOp G τ g h) := fun _ _ hV s ↦ by
  simp only [mgEvalOp, entrRegMatrixPayoff_def, matrixPayoff_def]
  gcongr; exacts [(hh s).nonneg _, (hg s).nonneg _, mgQMat_mono G hV s _ _]
/-- Constant-shift equivariance `mgEvalOp G τ g h (V + c) = mgEvalOp G τ g h V + γ * c`. -/
theorem mgEvalOp_add_const (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (V : S → ℝ) (c : ℝ) :
    mgEvalOp G τ g h (V + Function.const S c) =
      mgEvalOp G τ g h V + Function.const S (G.γ * c) := by
  ext s
  simp only [mgEvalOp, Pi.add_apply, Function.const_apply, entrRegMatrixPayoff_def,
    matrixPayoff_def, mgQMat_add_const, mul_add, add_mul, Finset.sum_add_distrib]
  have hc : ∑ a : A, ∑ b : B, g s a * (G.γ * c) * h s b = G.γ * c := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, (hg s).sum_eq_one, (hh s).sum_eq_one,
      one_mul, mul_one]
  linarith
/-- Sup-norm contraction `‖mgEvalOp G τ g h V₁ - mgEvalOp G τ g h V₂‖ ≤ G.γ * ‖V₁ - V₂‖`. -/
theorem norm_mgEvalOp_sub_le (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (V₁ V₂ : S → ℝ) :
    ‖mgEvalOp G τ g h V₁ - mgEvalOp G τ g h V₂‖ ≤ G.γ * ‖V₁ - V₂‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg G.hγ_nonneg (norm_nonneg _))).mpr fun s ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs, show mgEvalOp G τ g h V₁ s - mgEvalOp G τ g h V₂ s =
        ∑ a, ∑ b, g s a * (mgQMat G V₁ s - mgQMat G V₂ s) a b * h s b by
      simp only [mgEvalOp, entrRegMatrixPayoff_def, matrixPayoff_def, Matrix.sub_apply]
      ring_nf; simp only [← Finset.sum_sub_distrib]]
    exact (abs_bilin_le_norm _ (hg s) (hh s)).trans (norm_mgQMat_sub_le G V₁ V₂ s)
/-- `mgEvalOp G τ g h` is a `G.γ`-contraction on `S → ℝ`. -/
theorem contractingWith_mgEvalOp (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) :
    ContractingWith (⟨G.γ, G.hγ_nonneg⟩ : ℝ≥0) (mgEvalOp G τ g h) :=
  contractingWith_of_norm_le G.hγ_nonneg G.hγ_lt_one (norm_mgEvalOp_sub_le G τ hg hh)
/-- Entropy-regularized state-value `V^{g, h}_τ` (`Markov.tex` Eq. (6.4), normalized to the
uniform min–max convention `gᵀ Q h - τ H(g) + τ H(h)`, i.e., stage term
`r_t + τ log g(a_t | s_t) - τ log h(b_t | s_t)` rather than the sign-flipped
`r_t - τ log g + τ log h` in `Markov.tex` line 173 and `-gᵀ Q h` in line 189). -/
@[expose]
noncomputable def mgValue (G : ZeroSumMarkovGame S A B) (τ : ℝ) (g : S → A → ℝ) (h : S → B → ℝ) :
    S → ℝ := by
  classical exact if hgh : IsMGPolicy g ∧ IsMGPolicy h then
    (contractingWith_mgEvalOp G τ hgh.1 hgh.2).fixedPoint (mgEvalOp G τ g h) else 0
private lemma mgValue_eq_fixedPoint (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) :
    mgValue G τ g h = (contractingWith_mgEvalOp G τ hg hh).fixedPoint (mgEvalOp G τ g h) := by
  unfold mgValue; split_ifs with h; exacts [rfl, absurd ⟨hg, hh⟩ h]
/-- Entropy-regularized state-action Q-value matrix `Q^{g, h}_τ(s)`. -/
@[expose] noncomputable def mgQValue (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    (g : S → A → ℝ) (h : S → B → ℝ) (s : S) : Matrix A B ℝ := mgQMat G (mgValue G τ g h) s
/-- Bellman policy evaluation equation `V^{g,h}_τ(s) = f_τ(Q^{g,h}_τ(s); g(·|s), h(·|s))`. -/
theorem mgValue_eq (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (s : S) :
    mgValue G τ g h s = entrRegMatrixPayoff (mgQValue G τ g h s) τ (g s) (h s) :=
  (congrFun (mgValue_eq_fixedPoint G τ hg hh ▸
    (contractingWith_mgEvalOp G τ hg hh).fixedPoint_isFixedPt) s).symm
/-- Uniqueness of the policy evaluation fixed point. -/
theorem mgValue_unique (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h)
    {V : S → ℝ} (hV : mgEvalOp G τ g h V = V) : V = mgValue G τ g h :=
  mgValue_eq_fixedPoint G τ hg hh ▸ (contractingWith_mgEvalOp G τ hg hh).fixedPoint_unique hV
/-- Superharmonic value comparison: `T^{g,h}_τ V ≤ V` implies `V^{g,h}_τ ≤ V`. -/
theorem mgValue_le_of_mgEvalOp_le (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h)
    {V : S → ℝ} (hV : ∀ s, mgEvalOp G τ g h V s ≤ V s) (s : S) : mgValue G τ g h s ≤ V s :=
  mgValue_eq_fixedPoint G τ hg hh ▸
    fixedPoint_le_of_mono (contractingWith_mgEvalOp G τ hg hh) (mgEvalOp_mono G τ hg hh) hV s
/-- Subharmonic value comparison: `V ≤ T^{g,h}_τ V` implies `V ≤ V^{g,h}_τ`. -/
theorem le_mgValue_of_le_mgEvalOp (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h)
    {V : S → ℝ} (hV : ∀ s, V s ≤ mgEvalOp G τ g h V s) (s : S) : V s ≤ mgValue G τ g h s :=
  mgValue_eq_fixedPoint G τ hg hh ▸
    le_fixedPoint_of_mono (contractingWith_mgEvalOp G τ hg hh) (mgEvalOp_mono G τ hg hh) hV s
/-- Bellman residual bound: `∀ s, |V s - T^{g,h}_τ V s| ≤ δ` gives `‖V - V^{g,h}_τ‖ ≤ δ/(1-γ)`. -/
theorem norm_sub_mgValue_le_of_residual (G : ZeroSumMarkovGame S A B) (τ : ℝ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h)
    {V : S → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hres : ∀ s, |V s - mgEvalOp G τ g h V s| ≤ δ) :
    ‖V - mgValue G τ g h‖ ≤ δ / (1 - G.γ) := by
  have hres_n : ‖V - mgEvalOp G τ g h V‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ).mpr fun s ↦ by simpa [Pi.sub_apply, Real.norm_eq_abs] using hres s
  have htri : ‖V - mgValue G τ g h‖ ≤
      ‖V - mgEvalOp G τ g h V‖ + ‖mgEvalOp G τ g h V - mgEvalOp G τ g h (mgValue G τ g h)‖ := by
    rw [show mgEvalOp G τ g h (mgValue G τ g h) = mgValue G τ g h from
      funext fun s ↦ (mgValue_eq G τ hg hh s).symm]
    simpa [sub_add_sub_cancel] using
      norm_add_le (V - mgEvalOp G τ g h V) (mgEvalOp G τ g h V - mgValue G τ g h)
  rw [le_div_iff₀ G.one_sub_gamma_pos]
  nlinarith [norm_mgEvalOp_sub_le G τ hg hh V (mgValue G τ g h)]
/-- Unregularized policy values lie in `[0, 1 / (1 - γ)]`. -/
theorem mgValue_zero_mem_Icc (G : ZeroSumMarkovGame S A B)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (s : S) :
    0 ≤ mgValue G 0 g h s ∧ mgValue G 0 g h s ≤ 1 / (1 - G.γ) :=
  ⟨le_mgValue_of_le_mgEvalOp G 0 hg hh (V := 0) (fun s' ↦ by
      simp only [Pi.zero_apply, mgEvalOp, entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero,
        matrixPayoff_def]
      exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (mul_nonneg
        ((hg s').nonneg a) (mgQMat_nonneg G (fun _ ↦ le_rfl) s' a b)) ((hh s').nonneg b)) s,
   mgValue_le_of_mgEvalOp_le G 0 hg hh (V := fun _ ↦ 1 / (1 - G.γ)) (fun s' ↦ by
      simp only [mgEvalOp, entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero, matrixPayoff_def]
      calc ∑ a, ∑ b, g s' a * mgQMat G (fun _ ↦ 1 / (1 - G.γ)) s' a b * h s' b
          ≤ ∑ a, ∑ b, g s' a * (1 / (1 - G.γ)) * h s' b :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mgQMat_le_inv_one_sub G (fun _ ↦ le_rfl) s' a b) ((hg s').nonneg a))
                ((hh s').nonneg b)
        _ = 1 / (1 - G.γ) := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, (hg s').sum_eq_one, (hh s').sum_eq_one,
              one_mul, mul_one]) s⟩
/-- Two-sided regularized vs. unregularized value sandwich. -/
theorem mgValue_sub_zero_bounds (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (s : S) :
    mgValue G 0 g h s - τ * Real.log (Fintype.card A) / (1 - G.γ) ≤ mgValue G τ g h s ∧
      mgValue G τ g h s ≤ mgValue G 0 g h s + τ * Real.log (Fintype.card B) / (1 - G.γ) := by
  have h1 := G.one_sub_gamma_pos.ne'; let V₀ := mgValue G 0 g h
  have h0 : ∀ s', matrixPayoff (mgQMat G V₀ s') (g s') (h s') = V₀ s' := fun s' ↦ by
    simpa [V₀, mgQValue, entrRegMatrixPayoff_def] using (mgValue_eq G 0 hg hh s').symm
  let cA := -(τ * Real.log (Fintype.card A) / (1 - G.γ))
  let cB := τ * Real.log (Fintype.card B) / (1 - G.γ)
  have hcA : G.γ * cA - τ * Real.log (Fintype.card A) = cA := by dsimp [cA]; field_simp [h1]; ring
  have hcB : G.γ * cB + τ * Real.log (Fintype.card B) = cB := by dsimp [cB]; field_simp [h1]; ring
  refine ⟨?_, ?_⟩
  · have hlo := le_mgValue_of_le_mgEvalOp G τ hg hh (V := V₀ + Function.const S cA) (fun s' ↦ by
      rw [mgEvalOp_add_const G τ hg hh]
      simp only [Pi.add_apply, Function.const_apply, mgEvalOp, entrRegMatrixPayoff_def, h0]
      nlinarith [shannonEntropy_le_log_card (hg s'), shannonEntropy_nonneg (hh s')]) s
    simpa [V₀, Pi.add_apply, cA, sub_eq_add_neg] using hlo
  · have hhi := mgValue_le_of_mgEvalOp_le G τ hg hh (V := V₀ + Function.const S cB) (fun s' ↦ by
      rw [mgEvalOp_add_const G τ hg hh]
      simp only [Pi.add_apply, Function.const_apply, mgEvalOp, entrRegMatrixPayoff_def, h0]
      nlinarith [shannonEntropy_nonneg (hg s'), shannonEntropy_le_log_card (hh s')]) s
    simpa [V₀, Pi.add_apply, cB] using hhi
/-- Regularized vs. unregularized value difference bound. -/
theorem abs_mgValue_sub_zero_le (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (s : S) :
    |mgValue G τ g h s - mgValue G 0 g h s| ≤
      τ * max (Real.log (Fintype.card A)) (Real.log (Fintype.card B)) / (1 - G.γ) := by
  obtain ⟨hlo, hhi⟩ := mgValue_sub_zero_bounds G hτ hg hh s
  have hM : ∀ x ≤ max (Real.log (Fintype.card A)) (Real.log (Fintype.card B)), τ * x / (1 - G.γ) ≤
      τ * max (Real.log (Fintype.card A)) (Real.log (Fintype.card B)) / (1 - G.γ) := fun _ hx ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hτ) G.one_sub_gamma_pos.le
  exact abs_le.mpr ⟨by linarith [hM _ (le_max_left _ _)], by linarith [hM _ (le_max_right _ _)]⟩
/-- `ℓ¹`-Lipschitz continuity of `V^{g,h}_0`: `‖V^{g₁,h₁}_0 - V^{g₂,h₂}_0‖ ≤ (δ₁+δ₂)/(1-γ)²`. -/
theorem norm_mgValue_zero_sub_le (G : ZeroSumMarkovGame S A B)
    {g₁ g₂ : S → A → ℝ} {h₁ h₂ : S → B → ℝ} (hg₁ : IsMGPolicy g₁) (hg₂ : IsMGPolicy g₂)
    (hh₁ : IsMGPolicy h₁) (hh₂ : IsMGPolicy h₂) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hg : ∀ s, l1NormVec (g₁ s - g₂ s) ≤ δ₁) (hh : ∀ s, l1NormVec (h₁ s - h₂ s) ≤ δ₂) :
    ‖mgValue G 0 g₁ h₁ - mgValue G 0 g₂ h₂‖ ≤ (δ₁ + δ₂) / (1 - G.γ) ^ 2 := by
  have h1 := G.one_sub_gamma_pos
  have hbd := norm_sub_mgValue_le_of_residual G 0 hg₁ hh₁ (V := mgValue G 0 g₂ h₂)
    (div_nonneg (add_nonneg hδ₁ hδ₂) h1.le) fun s ↦ by
    let Q := mgQMat G (mgValue G 0 g₂ h₂) s
    have hQnorm : ‖Q‖ ≤ 1 / (1 - G.γ) := (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one
      h1.le)).mpr fun a ↦ (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one h1.le)).mpr fun b ↦ by
        obtain ⟨hnn, hle⟩ := mgQMat_mem_Icc G (mgValue_zero_mem_Icc G hg₂ hh₂) s a b
        rwa [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [show mgValue G 0 g₂ h₂ s - mgEvalOp G 0 g₁ h₁ (mgValue G 0 g₂ h₂) s =
        (∑ a, ∑ b, (g₂ s a - g₁ s a) * Q a b * h₂ s b) +
          (∑ a, ∑ b, g₁ s a * Q a b * (h₂ s b - h₁ s b)) by
      rw [mgValue_eq G 0 hg₂ hh₂ s]
      simp only [mgQValue, mgEvalOp, entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero,
        matrixPayoff_def, Q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hb₁ := l1NormVec_sub_comm (g₂ s) (g₁ s) ▸ abs_bilin_sub_left_le Q (g₂ s) (g₁ s) (hh₂ s)
    have hb₂ := l1NormVec_sub_comm (h₂ s) (h₁ s) ▸ abs_bilin_sub_right_le Q (hg₁ s) (h₂ s) (h₁ s)
    exact ((abs_add_le _ _).trans (by linarith : _ ≤ ‖Q‖ * (l1NormVec (g₁ s - g₂ s) +
      l1NormVec (h₁ s - h₂ s)))).trans ((mul_le_mul hQnorm (add_le_add (hg s) (hh s))
        (add_nonneg (l1NormVec_nonneg _) (l1NormVec_nonneg _))
        (div_nonneg zero_le_one h1.le)).trans_eq (by ring))
  rwa [norm_sub_rev, div_div, ← sq] at hbd
/-- Unregularized exploitability bound from `ℓ¹`-closeness to any regularized saddle pair. -/
theorem mgValue_zero_exploitability_of_saddle_close (G : ZeroSumMarkovGame S A B)
    {τ : ℝ} (hτ : 0 ≤ τ) {g gStar g' : S → A → ℝ} {h hStar h' : S → B → ℝ} (hg : IsMGPolicy g)
    (hgS : IsMGPolicy gStar) (hg' : IsMGPolicy g') (hh : IsMGPolicy h) (hhS : IsMGPolicy hStar)
    (hh' : IsMGPolicy h') {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hg_c : ∀ s, l1NormVec (g s - gStar s) ≤ δ₁) (hh_c : ∀ s, l1NormVec (h s - hStar s) ≤ δ₂)
    (s : S) (hs1 : mgValue G τ gStar h' s ≤ mgValue G τ gStar hStar s)
    (hs2 : mgValue G τ gStar hStar s ≤ mgValue G τ g' hStar s) :
    mgValue G 0 g h' s - mgValue G 0 g h s ≤ (2 * δ₁ + δ₂) / (1 - G.γ) ^ 2 +
        τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) ∧
      mgValue G 0 g h s - mgValue G 0 g' h s ≤ (δ₁ + 2 * δ₂) / (1 - G.γ) ^ 2 +
        τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) := by
  have hpt : ∀ {a₁ a₂ b₁ b₂ d₁ d₂}, IsMGPolicy a₁ → IsMGPolicy a₂ → IsMGPolicy b₁ → IsMGPolicy b₂ →
      0 ≤ d₁ → 0 ≤ d₂ → (∀ t, l1NormVec (a₁ t - a₂ t) ≤ d₁) →
      (∀ t, l1NormVec (b₁ t - b₂ t) ≤ d₂) →
      |mgValue G 0 a₁ b₁ s - mgValue G 0 a₂ b₂ s| ≤ (d₁ + d₂) / (1 - G.γ) ^ 2 :=
    fun ha₁ ha₂ hb₁ hb₂ hd₁ hd₂ h1 h2 ↦ by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (mgValue G 0 _ _ -
        mgValue G 0 _ _) s).trans (norm_mgValue_zero_sub_le G ha₁ ha₂ hb₁ hb₂ hd₁ hd₂ h1 h2)
  have hgh := abs_le.mp (hpt hg hgS hh hhS hδ₁ hδ₂ hg_c hh_c)
  obtain ⟨hopt_lo, hopt_hi⟩ := mgValue_sub_zero_bounds G hτ hgS hhS s
  have hdiv : τ * Real.log (Fintype.card A) / (1 - G.γ) +
      τ * Real.log (Fintype.card B) / (1 - G.γ) =
      τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) := by ring
  refine ⟨by linarith [(abs_le.mp (hpt hg hgS hh' hh' hδ₁ le_rfl hg_c fun _ ↦ by simp)).2,
      hgh.1, (mgValue_sub_zero_bounds G hτ hgS hh' s).1, (by ring :
        (δ₁ + 0) / (1 - G.γ) ^ 2 + (δ₁ + δ₂) / (1 - G.γ) ^ 2 = (2 * δ₁ + δ₂) / (1 - G.γ) ^ 2)],
    by linarith [(abs_le.mp (hpt hg' hg' hh hhS le_rfl hδ₂ (fun _ ↦ by simp) hh_c)).1,
      hgh.2, (mgValue_sub_zero_bounds G hτ hg' hhS s).2, (by ring :
        (0 + δ₂) / (1 - G.γ) ^ 2 + (δ₁ + δ₂) / (1 - G.γ) ^ 2 = (δ₁ + 2 * δ₂) / (1 - G.γ) ^ 2)]⟩
private lemma mg_ne_unique_aux [Nonempty A] [Nonempty B] (G : ZeroSumMarkovGame S A B)
    {τ : ℝ} (hτ : 0 < τ) {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h)
    (P : Matrix A B ℝ → Matrix A B ℝ) (VStar : S → ℝ)
    (huniqV : ∀ V, (fun s ↦ entrRegMatrixValue (P (mgQMat G V s)) τ) = V → V = VStar) :
    let Q := mgQValue G τ g h
    let g_br : S → A → ℝ := fun t ↦ softmax (fun a ↦ -(P (Q t) *ᵥ h t) a / τ)
    let h_br : S → B → ℝ := fun t ↦ softmax (fun b ↦ ((P (Q t))ᵀ *ᵥ g t) b / τ)
    (∀ s, entrRegMatrixPayoff (Q s) τ (g s) (h s) = entrRegMatrixPayoff (P (Q s)) τ (g s) (h s)) →
    (∀ s, entrRegMatrixPayoff (Q s) τ (g_br s) (h s) =
      entrRegMatrixPayoff (P (Q s)) τ (g_br s) (h s)) →
    (∀ s, entrRegMatrixPayoff (Q s) τ (g s) (h_br s) =
      entrRegMatrixPayoff (P (Q s)) τ (g s) (h_br s)) →
    (∀ s, mgValue G τ g h s ≤ mgValue G τ g_br h s) →
    (∀ s, mgValue G τ g h_br s ≤ mgValue G τ g h s) →
    ∀ s, g s = (entrRegMatrixSaddle (P (mgQMat G VStar s)) τ).1 ∧
      h s = (entrRegMatrixSaddle (P (mgQMat G VStar s)) τ).2 := by
  intro Q g_br h_br hpay hpay_l hpay_r hge hle s
  have hg_br : IsMGPolicy g_br := fun _ ↦ isProbDist_softmax _
  have hh_br : IsMGPolicy h_br := fun _ ↦ isProbDist_softmax _
  have hgap_l : ∀ t, mgValue G τ g h t - mgEvalOp G τ g_br h (mgValue G τ g h) t =
      τ * discreteKLDiv (g t) (g_br t) := fun t ↦ by
    rw [mgEvalOp, mgValue_eq G τ hg hh t, hpay t, show mgQMat G (mgValue G τ g h) t = Q t from rfl,
      hpay_l t]; exact entrRegMatrixPayoff_sub_br_left _ hτ (hg t) _
  have hgap_r : ∀ t, mgEvalOp G τ g h_br (mgValue G τ g h) t - mgValue G τ g h t =
      τ * discreteKLDiv (h t) (h_br t) := fun t ↦ by
    rw [mgEvalOp, mgValue_eq G τ hg hh t, hpay t, show mgQMat G (mgValue G τ g h) t = Q t from rfl,
      hpay_r t]; exact entrRegMatrixPayoff_br_right_sub _ hτ _ (hh t)
  have hg_eq : ∀ t, g t = g_br t := fun t ↦ by
    have hv : mgValue G τ g_br h = mgValue G τ g h := funext fun u ↦ le_antisymm
      (mgValue_le_of_mgEvalOp_le G τ hg_br hh (fun v ↦ by
        linarith [hgap_l v, mul_nonneg hτ.le (kl_pos_nonneg (hg v) (hg_br v) (softmax_pos _))]) u)
      (hge u)
    have hev : mgEvalOp G τ g_br h (mgValue G τ g h) t = mgValue G τ g h t := by
      simpa [mgEvalOp, mgQValue, hv] using (mgValue_eq G τ hg_br hh t).symm
    exact (discreteKLDiv_eq_zero_iff (hg t) (hg_br t) (softmax_pos _)).mp
      ((mul_eq_zero.mp (by linarith [hgap_l t])).resolve_left hτ.ne')
  have hh_eq : ∀ t, h t = h_br t := fun t ↦ by
    have hv : mgValue G τ g h_br = mgValue G τ g h := funext fun u ↦ le_antisymm (hle u) <|
      le_mgValue_of_le_mgEvalOp G τ hg hh_br (fun v ↦ by
        linarith [hgap_r v, mul_nonneg hτ.le (kl_pos_nonneg (hh v) (hh_br v) (softmax_pos _))]) u
    have hev : mgEvalOp G τ g h_br (mgValue G τ g h) t = mgValue G τ g h t := by
      simpa [mgEvalOp, mgQValue, hv] using (mgValue_eq G τ hg hh_br t).symm
    exact (discreteKLDiv_eq_zero_iff (hh t) (hh_br t) (softmax_pos _)).mp
      ((mul_eq_zero.mp (by linarith [hgap_r t])).resolve_left hτ.ne')
  have hsaddle : ∀ t, IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff negShannonEntropy negShannonEntropy τ (P (Q t))) (g t) (h t) := fun t ↦
    entrRegMatrixPayoff_eq_regMatrixPayoff (P (Q t)) τ ▸
      (entrRegMatrixPayoff_saddle_iff_softmax _ hτ (hg t) (hh t)).mpr ⟨hg_eq t, hh_eq t⟩
  have hV_opt : mgValue G τ g h = VStar := huniqV _ <| funext fun t ↦ by
    rw [mgValue_eq G τ hg hh t, hpay t, entrRegMatrixPayoff_eq_regMatrixPayoff,
      entrRegMatrixValue_def]
    exact (maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
      continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
      (hg t) (hh t) (hsaddle t)).2.symm
  have hu := regMatrixSaddle_eq_of_isSaddlePointOn one_pos hτ
    isStronglyConvexWrt_l1NormVec_negShannonEntropy isStronglyConvexWrt_l1NormVec_negShannonEntropy
    continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
    (hg s) (hh s) ((show P (Q s) = P (mgQMat G VStar s) by
      rw [show Q s = mgQMat G (mgValue G τ g h) s from rfl, hV_opt]) ▸ hsaddle s)
  exact ⟨(congrArg Prod.fst hu).symm, (congrArg Prod.snd hu).symm⟩
end PolicyEvaluation

/-! ### 3. Soft Bellman optimality operator, optimal value, and saddle-point property -/

section SoftBellmanOptimality
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
/-- Soft Bellman optimality operator `(T*_τ V)(s) = entrRegMatrixValue (Q_V(s)) τ`. -/
@[expose]
noncomputable def mgBellmanOp (G : ZeroSumMarkovGame S A B) (τ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  entrRegMatrixValue (mgQMat G V s) τ
variable [Nonempty A] [Nonempty B]
/-- Monotonicity of `mgBellmanOp G τ` for `τ ≥ 0`. -/
theorem mgBellmanOp_mono (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    Monotone (mgBellmanOp G τ) := fun _ _ hV s ↦ entrReg_val_mono hτ (mgQMat_mono G hV s)
/-- Sup-norm contraction `‖mgBellmanOp G τ V₁ - mgBellmanOp G τ V₂‖ ≤ G.γ * ‖V₁ - V₂‖`. -/
theorem norm_mgBellmanOp_sub_le (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    (V₁ V₂ : S → ℝ) : ‖mgBellmanOp G τ V₁ - mgBellmanOp G τ V₂‖ ≤ G.γ * ‖V₁ - V₂‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg G.hγ_nonneg (norm_nonneg _))).mpr fun s ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs, mgBellmanOp, mgBellmanOp]
    exact (entrReg_val_sub_le _ _ hτ).trans (norm_mgQMat_sub_le G V₁ V₂ s)
/-- `mgBellmanOp G τ` is a `G.γ`-contraction on `S → ℝ` for `τ ≥ 0`. -/
theorem contractingWith_mgBellmanOp (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    ContractingWith (⟨G.γ, G.hγ_nonneg⟩ : ℝ≥0) (mgBellmanOp G τ) :=
  contractingWith_of_norm_le G.hγ_nonneg G.hγ_lt_one (norm_mgBellmanOp_sub_le G hτ)
/-- Optimal regularized Markov-game state-value `V*_τ` (fixed point of `mgBellmanOp G τ`). -/
@[expose] noncomputable def mgOptValue (G : ZeroSumMarkovGame S A B) (τ : ℝ) : S → ℝ :=
  if hτ : 0 ≤ τ then (contractingWith_mgBellmanOp G hτ).fixedPoint (mgBellmanOp G τ) else 0
private lemma mgOptValue_eq_fixedPoint (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    mgOptValue G τ = (contractingWith_mgBellmanOp G hτ).fixedPoint (mgBellmanOp G τ) := by
  unfold mgOptValue; split_ifs; rfl
/-- Optimal regularized Q-value matrix `Q*_τ(s) = Q_{V*_τ}(s)`. -/
@[expose] noncomputable def mgOptQ (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : Matrix A B ℝ :=
  mgQMat G (mgOptValue G τ) s
/-- Optimal Player 1 stationary policy `g*_τ(·|s)`. -/
@[expose] noncomputable def mgOptPolicyG (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : A → ℝ :=
  (entrRegMatrixSaddle (mgOptQ G τ s) τ).1
/-- Optimal Player 2 stationary policy `h*_τ(·|s)`. -/
@[expose] noncomputable def mgOptPolicyH (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : B → ℝ :=
  (entrRegMatrixSaddle (mgOptQ G τ s) τ).2
/-- Soft Bellman optimality equation `V*_τ(s) = entrRegMatrixValue (Q*_τ(s)) τ`. -/
theorem mgOptValue_eq (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) :
    mgOptValue G τ s = entrRegMatrixValue (mgOptQ G τ s) τ :=
  (congrFun (mgOptValue_eq_fixedPoint G hτ ▸
    (contractingWith_mgBellmanOp G hτ).fixedPoint_isFixedPt) s).symm
/-- Uniqueness of the soft Bellman fixed point `V*_τ`. -/
theorem mgOptValue_unique (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    {V : S → ℝ} (hV : mgBellmanOp G τ V = V) : V = mgOptValue G τ :=
  mgOptValue_eq_fixedPoint G hτ ▸ (contractingWith_mgBellmanOp G hτ).fixedPoint_unique hV
/-- `(mgOptPolicyG G τ, mgOptPolicyH G τ)` are valid stationary policies for `τ ≥ 0`. -/
theorem isMGPolicy_mgOptPolicy (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsMGPolicy (mgOptPolicyG G τ) ∧ IsMGPolicy (mgOptPolicyH G τ) :=
  ⟨fun s ↦ (entrRegMatrixSaddle_spec (mgOptQ G τ s) hτ).1,
   fun s ↦ (entrRegMatrixSaddle_spec (mgOptQ G τ s) hτ).2.1⟩
/-- For symmetric action spaces (`A = B`), `V*_τ(s) ∈ [0, 1/(1-γ)]` for all `τ ≥ 0`. -/
theorem mgOptValue_mem_Icc (G : ZeroSumMarkovGame S A A) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) :
    0 ≤ mgOptValue G τ s ∧ mgOptValue G τ s ≤ 1 / (1 - G.γ) :=
  mgOptValue_eq_fixedPoint G hτ ▸ projBellman_mem_Icc_aux G hτ id (fun h ↦ h)
    (fun hm hM a b ↦ ⟨hm a b, hM a b⟩) (fun _ _ ↦ rfl) (contractingWith_mgBellmanOp G hτ) s
/-- For symmetric action spaces (`A = B`), `Q*_τ(s)(a, b) ∈ [0, 1/(1-γ)]`. -/
theorem mgOptQ_mem_Icc (G : ZeroSumMarkovGame S A A) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) (a b : A) :
    0 ≤ mgOptQ G τ s a b ∧ mgOptQ G τ s a b ≤ 1 / (1 - G.γ) :=
  mgQMat_mem_Icc G (mgOptValue_mem_Icc G hτ) s a b
/-- `(mgOptPolicyG G τ, mgOptPolicyH G τ)` attains value `mgOptValue G τ`. -/
theorem mgValue_mgOptPolicy_eq (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    mgValue G τ (mgOptPolicyG G τ) (mgOptPolicyH G τ) = mgOptValue G τ :=
  (mgValue_unique G τ (isMGPolicy_mgOptPolicy G hτ).1 (isMGPolicy_mgOptPolicy G hτ).2 <| funext
    fun s ↦ by rw [mgEvalOp, mgOptValue_eq G hτ s]; exact entrReg_saddle_val_eq _ hτ).symm
/-- **Markov-game saddle-point optimality** (`Appendix.tex` lines 1749–1768): for every `τ ≥ 0`
and stationary policies `g, h`, `V^{g*_τ, h}_τ(s) ≤ V*_τ(s) ≤ V^{g, h*_τ}_τ(s)`. -/
theorem mgOptPolicy_saddle (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h) (s : S) :
    mgValue G τ (mgOptPolicyG G τ) h s ≤ mgOptValue G τ s ∧
      mgOptValue G τ s ≤ mgValue G τ g (mgOptPolicyH G τ) s := by
  obtain ⟨hgS, hhS⟩ := isMGPolicy_mgOptPolicy G hτ
  have hv : ∀ s', entrRegMatrixPayoff (mgOptQ G τ s') τ (mgOptPolicyG G τ s')
      (mgOptPolicyH G τ s') = mgOptValue G τ s' := fun s' ↦ by
    rw [mgOptValue_eq G hτ s']; exact entrReg_saddle_val_eq _ hτ
  exact ⟨mgValue_le_of_mgEvalOp_le G τ hgS hh (V := mgOptValue G τ) (fun s' ↦ by
      rw [mgEvalOp, ← hv s']
      exact (entrRegMatrixSaddle_spec (mgOptQ G τ s') hτ).2.2 _ (hgS s') _ (hh s')) s,
    le_mgValue_of_le_mgEvalOp G τ hg hhS (V := mgOptValue G τ) (fun s' ↦ by
      rw [mgEvalOp, ← hv s']
      exact (entrRegMatrixSaddle_spec (mgOptQ G τ s') hτ).2.2 _ (hg s') _ (hhS s')) s⟩
/-- One-step approximate soft Bellman Q-contraction. -/
theorem norm_mgQMat_sub_mgOptQ_le (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    (Q : S → Matrix A B ℝ) (V' : S → ℝ) {εv εQ : ℝ} (hεv : 0 ≤ εv) (hεQ : 0 ≤ εQ)
    (hV' : ∀ s, |V' s - entrRegMatrixValue (Q s) τ| ≤ εv)
    (hQ : ∀ s, ‖Q s - mgOptQ G τ s‖ ≤ εQ) (s : S) :
    ‖mgQMat G V' s - mgOptQ G τ s‖ ≤ G.γ * (εv + εQ) :=
  norm_mgQMat_sub_opt_aux G (mgOptValue G τ) V' (fun s' ↦ entrRegMatrixValue (Q s') τ) hεv hεQ hV'
    (fun s' ↦ by rw [mgOptValue_eq G hτ s']; exact (entrReg_val_sub_le _ _ hτ).trans (hQ s')) s
end SoftBellmanOptimality

/-! ### 4. Parameterized `ε`-NE (`def:para_eps_NE`) and tabular existence (`lemma:exist_para_NE`) -/

section TabularEquilibrium
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
/-- Policy-space `ε`-Nash equilibrium of a Markov game. -/
@[expose] def IsPolicyEpsNashMG (G : ZeroSumMarkovGame S A B) (τ ε : ℝ)
    (gTilde : S → A → ℝ) (hTilde : S → B → ℝ) : Prop :=
  IsMGPolicy gTilde ∧ IsMGPolicy hTilde ∧ ∀ s : S,
    (∀ h : S → B → ℝ, IsMGPolicy h → mgValue G τ gTilde h s - ε ≤ mgValue G τ gTilde hTilde s) ∧
    (∀ g : S → A → ℝ, IsMGPolicy g → mgValue G τ gTilde hTilde s ≤ mgValue G τ g hTilde s + ε)
/-- Exact (`ε = 0`) policy-space Nash equilibrium of a Markov game. -/
abbrev IsPolicyNashMG (G : ZeroSumMarkovGame S A B) (τ : ℝ) := IsPolicyEpsNashMG G τ 0
/-- **Definition 6.1 (`def:para_eps_NE`, repaired signs)**: `(θ̃, ν̃)` is a tabular parameterized
`ε`-NE iff `V^{θ̃, ν}_τ(s) - ε ≤ V^{θ̃, ν̃}_τ(s) ≤ V^{θ, ν̃}_τ(s) + ε` for all `s, θ, ν`. -/
@[expose] def IsParamEpsNashMG (G : ZeroSumMarkovGame S A B) (τ ε : ℝ)
    (θTilde : S → A → ℝ) (νTilde : S → B → ℝ) : Prop :=
  ∀ s : S,
    (∀ ν : S → B → ℝ,
      mgValue G τ (fun s' ↦ softmax (θTilde s')) (fun s' ↦ softmax (ν s')) s - ε ≤
        mgValue G τ (fun s' ↦ softmax (θTilde s')) (fun s' ↦ softmax (νTilde s')) s) ∧
    (∀ θ : S → A → ℝ,
      mgValue G τ (fun s' ↦ softmax (θTilde s')) (fun s' ↦ softmax (νTilde s')) s ≤
        mgValue G τ (fun s' ↦ softmax (θ s')) (fun s' ↦ softmax (νTilde s')) s + ε)
/-- Exact (`ε = 0`) tabular parameterized Nash equilibrium of a Markov game. -/
abbrev IsParamNashMG (G : ZeroSumMarkovGame S A B) (τ : ℝ) := IsParamEpsNashMG G τ 0
variable [Nonempty A] [Nonempty B]
/-- For every `τ ≥ 0`, `(mgOptPolicyG G τ, mgOptPolicyH G τ)` is an exact policy-space NE. -/
theorem isPolicyNashMG_mgOptPolicy (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsPolicyNashMG G τ (mgOptPolicyG G τ) (mgOptPolicyH G τ) :=
  ⟨(isMGPolicy_mgOptPolicy G hτ).1, (isMGPolicy_mgOptPolicy G hτ).2, fun s ↦
    ⟨fun h hh ↦ by rw [sub_zero, mgValue_mgOptPolicy_eq G hτ]
                   exact (mgOptPolicy_saddle G hτ (isMGPolicy_mgOptPolicy G hτ).1 hh s).1,
     fun g hg ↦ by rw [add_zero, mgValue_mgOptPolicy_eq G hτ]
                   exact (mgOptPolicy_saddle G hτ hg (isMGPolicy_mgOptPolicy G hτ).2 s).2⟩⟩
/-- Canonical equilibrium parameter `θ*(s) = -Q*_τ(s) h*(·|s) / τ` (`Appendix.tex` (1459)). -/
@[expose] noncomputable def mgOptTheta (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) (a : A) : ℝ :=
  -(mgOptQ G τ s *ᵥ mgOptPolicyH G τ s) a / τ
/-- Canonical equilibrium parameter `ν*(s) = Q*_τ(s)ᵀ g*(·|s) / τ` (`Appendix.tex` (1459)). -/
@[expose] noncomputable def mgOptNu (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) (b : B) : ℝ :=
  ((mgOptQ G τ s)ᵀ *ᵥ mgOptPolicyG G τ s) b / τ
/-- For `τ > 0`, `(softmax (mgOptTheta G τ s), softmax (mgOptNu G τ s))` equals `(g*_τ, h*_τ)`. -/
theorem softmax_mgOpt_eq (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 < τ) (s : S) :
    softmax (mgOptTheta G τ s) = mgOptPolicyG G τ s ∧
      softmax (mgOptNu G τ s) = mgOptPolicyH G τ s := by
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec (mgOptQ G τ s) hτ.le
  obtain ⟨h1, h2⟩ := (entrRegMatrixPayoff_saddle_iff_softmax (mgOptQ G τ s) hτ hg hh).mp hs
  exact ⟨h1.symm, h2.symm⟩
/-- **Lemma 6.2 (`lemma:exist_para_NE`)**: for `τ > 0`, `(mgOptTheta G τ, mgOptNu G τ)` is an
exact tabular parameterized NE realizing `(mgOptPolicyG G τ, mgOptPolicyH G τ)`, and every
tabular parameterized NE `(θ, ν)` induces the exact same unique equilibrium policies. -/
theorem lemma_exist_para_NE (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 < τ) :
    IsParamNashMG G τ (mgOptTheta G τ) (mgOptNu G τ) ∧
      (∀ s, softmax (mgOptTheta G τ s) = mgOptPolicyG G τ s ∧
        softmax (mgOptNu G τ s) = mgOptPolicyH G τ s) ∧
      (∀ θ ν, IsParamNashMG G τ θ ν →
        ∀ s, softmax (θ s) = mgOptPolicyG G τ s ∧ softmax (ν s) = mgOptPolicyH G τ s) := by
  have hsmG : (fun s ↦ softmax (mgOptTheta G τ s)) = mgOptPolicyG G τ :=
    funext fun s ↦ (softmax_mgOpt_eq G hτ s).1
  have hsmH : (fun s ↦ softmax (mgOptNu G τ s)) = mgOptPolicyH G τ :=
    funext fun s ↦ (softmax_mgOpt_eq G hτ s).2
  refine ⟨fun s ↦ ⟨fun ν ↦ by
      rw [sub_zero, hsmG, hsmH, mgValue_mgOptPolicy_eq G hτ.le]
      exact (mgOptPolicy_saddle G hτ.le (isMGPolicy_mgOptPolicy G hτ.le).1
        (isMGPolicy_softmax ν) s).1,
    fun θ ↦ by
      rw [add_zero, hsmG, hsmH, mgValue_mgOptPolicy_eq G hτ.le]
      exact (mgOptPolicy_saddle G hτ.le (isMGPolicy_softmax θ)
        (isMGPolicy_mgOptPolicy G hτ.le).2 s).2⟩, softmax_mgOpt_eq G hτ, fun θ ν hne ↦
    mg_ne_unique_aux G hτ (isMGPolicy_softmax θ) (isMGPolicy_softmax ν) id (mgOptValue G τ)
      (fun _ ↦ mgOptValue_unique G hτ.le) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun s ↦ by simpa only [add_zero, id_eq] using (hne s).2 _)
      (fun s ↦ by simpa only [sub_zero, id_eq] using (hne s).1 _)⟩
/-- Turns `ℓ¹`-closeness to `(mgOptPolicyG G τ, mgOptPolicyH G τ)` into an unregularized `ε`-NE. -/
theorem isParamEpsNashMG_zero_of_l1_close (G : ZeroSumMarkovGame S A B)
    {τ ε δ₁ δ₂ : ℝ} (hτ : 0 ≤ τ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (θ : S → A → ℝ) (ν : S → B → ℝ)
    (hθ : ∀ s, l1NormVec (softmax (θ s) - mgOptPolicyG G τ s) ≤ δ₁)
    (hν : ∀ s, l1NormVec (softmax (ν s) - mgOptPolicyH G τ s) ≤ δ₂)
    (hε₁ : (2 * δ₁ + δ₂) / (1 - G.γ) ^ 2 +
      τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) ≤ ε)
    (hε₂ : (δ₁ + 2 * δ₂) / (1 - G.γ) ^ 2 +
      τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) ≤ ε) :
    IsParamEpsNashMG G 0 ε θ ν := by
  obtain ⟨hgS, hhS, hne⟩ := isPolicyNashMG_mgOptPolicy G hτ
  exact fun s ↦ ⟨fun ν' ↦ by linarith [(mgValue_zero_exploitability_of_saddle_close G hτ
      (isMGPolicy_softmax θ) hgS (isMGPolicy_softmax θ) (isMGPolicy_softmax ν) hhS
      (isMGPolicy_softmax ν') hδ₁ hδ₂ hθ hν s (by simpa using (hne s).1 _ (isMGPolicy_softmax ν'))
      (by simpa using (hne s).2 _ (isMGPolicy_softmax θ))).1],
    fun θ' ↦ by linarith [(mgValue_zero_exploitability_of_saddle_close G hτ
      (isMGPolicy_softmax θ) hgS (isMGPolicy_softmax θ') (isMGPolicy_softmax ν) hhS
      (isMGPolicy_softmax ν) hδ₁ hδ₂ hθ hν s (by simpa using (hne s).1 _ (isMGPolicy_softmax ν))
      (by simpa using (hne s).2 _ (isMGPolicy_softmax θ'))).2]⟩
/-- **Unregularized (`τ = 0`) finite-parameter `ε`-NE existence** (boundary case of
`lemma:exist_para_NE`): for every `ε > 0`, a finite-parameter `ε`-NE exists. -/
theorem lemma_exist_para_eps_NE_zero (G : ZeroSumMarkovGame S A B) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ν, IsParamEpsNashMG G 0 ε θ ν := by
  obtain ⟨δ, hδ0, hδ1, h6δ⟩ := eps_mix_delta G.hγ_lt_one hε
  obtain ⟨hg0, hh0⟩ := isMGPolicy_mgOptPolicy G le_rfl
  let gT : S → A → ℝ := fun s ↦ (1 - δ) • mgOptPolicyG G 0 s + δ • fun _ ↦ (Fintype.card A : ℝ)⁻¹
  let hT : S → B → ℝ := fun s ↦ (1 - δ) • mgOptPolicyH G 0 s + δ • fun _ ↦ (Fintype.card B : ℝ)⁻¹
  refine ⟨fun s a ↦ Real.log (gT s a), fun s b ↦ Real.log (hT s b),
    isParamEpsNashMG_zero_of_l1_close G (τ := 0) (ε := ε) (δ₁ := 2 * δ) (δ₂ := 2 * δ)
      le_rfl (by linarith) (by linarith) _ _ (fun s ↦ by
        rw [softmax_log_eq (convex_isProbDist (hg0 s) isProbDist_uniform (by linarith) hδ0.le
          (by ring)) (mix_uniform_pos (hg0 s) hδ0 hδ1)]
        exact l1NormVec_convex_sub_le (hg0 s) isProbDist_uniform hδ0.le)
      (fun s ↦ by
        rw [softmax_log_eq (convex_isProbDist (hh0 s) isProbDist_uniform (by linarith) hδ0.le
          (by ring)) (mix_uniform_pos (hh0 s) hδ0 hδ1)]
        exact l1NormVec_convex_sub_le (hh0 s) isProbDist_uniform hδ0.le)
      (by convert h6δ using 1; ring) (by convert h6δ using 1; ring)⟩
end TabularEquilibrium

/-! ### 5. Lipschitz/KL smoothness of regularized NE w.r.t. `Q` (`lemma:smooth_wrtQ`) -/

section SmoothnessWrtQ
variable {A B : Type*} [Fintype A] [Fintype B]
/-- **Lemma `lemma:smooth_wrtQ` (`ℓ¹` form)**: `(2 / τ)`-Lipschitz saddle stability in `ℓ¹`. -/
theorem lemma_smooth_wrtQ_l1 [Nonempty A] [Nonempty B] (Q₁ Q₂ : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    l1NormVec ((entrRegMatrixSaddle Q₁ τ).1 - (entrRegMatrixSaddle Q₂ τ).1) +
        l1NormVec ((entrRegMatrixSaddle Q₁ τ).2 - (entrRegMatrixSaddle Q₂ τ).2) ≤
      (2 / τ) * ‖Q₁ - Q₂‖ := by
  simpa only [entrRegMatrixSaddle_def, one_mul] using
    l1NormVec_regMatrixSaddle_sub_le one_pos hτ isStronglyConvexWrt_l1NormVec_negShannonEntropy
      isStronglyConvexWrt_l1NormVec_negShannonEntropy Q₁ Q₂
      continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
/-- **Lemma `lemma:smooth_wrtQ` (`ℓ²` and Frobenius form, `Appendix.tex` eq. (1339))**. -/
theorem lemma_smooth_wrtQ_l2 [Nonempty A] [Nonempty B] (Q₁ Q₂ : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    max (l2Dist (entrRegMatrixSaddle Q₁ τ).1 (entrRegMatrixSaddle Q₂ τ).1)
        (l2Dist (entrRegMatrixSaddle Q₁ τ).2 (entrRegMatrixSaddle Q₂ τ).2) ≤ (2 / τ) * ‖Q₁ - Q₂‖ ∧
      max (l2Dist (entrRegMatrixSaddle Q₁ τ).1 (entrRegMatrixSaddle Q₂ τ).1)
        (l2Dist (entrRegMatrixSaddle Q₁ τ).2 (entrRegMatrixSaddle Q₂ τ).2) ≤
        (2 / τ) * matrixFrobNorm (Q₁ - Q₂) := by
  set z₁ := entrRegMatrixSaddle Q₁ τ; set z₂ := entrRegMatrixSaddle Q₂ τ
  have hl1 := lemma_smooth_wrtQ_l1 Q₁ Q₂ hτ
  have hmax : max (l2Dist z₁.1 z₂.1) (l2Dist z₁.2 z₂.2) ≤ (2 / τ) * ‖Q₁ - Q₂‖ := max_le
    (by linarith [l2Dist_le_l1 z₁.1 z₂.1, l1NormVec_nonneg (z₁.2 - z₂.2)])
    (by linarith [l2Dist_le_l1 z₁.2 z₂.2, l1NormVec_nonneg (z₁.1 - z₂.1)])
  exact ⟨hmax, hmax.trans (mul_le_mul_of_nonneg_left (matrixMaxNorm_le_frobNorm _)
    (div_nonneg zero_le_two hτ.le))⟩
/-- **KL sensitivity**: `pairKL (z*(Q₁)) (z*(Q₂)) ≤ (2 / τ²) * ‖Q₁ - Q₂‖²`. -/
theorem pairKL_entrRegMatrixSaddle_le [Nonempty A] [Nonempty B] (Q₁ Q₂ : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    pairKL (entrRegMatrixSaddle Q₁ τ) (entrRegMatrixSaddle Q₂ τ) ≤
      (2 / τ ^ 2) * ‖Q₁ - Q₂‖ ^ 2 := by
  set z₁ := entrRegMatrixSaddle Q₁ τ; set z₂ := entrRegMatrixSaddle Q₂ τ
  obtain ⟨hg₁, hh₁, hs₁⟩ := entrRegMatrixSaddle_spec Q₁ hτ.le
  obtain ⟨hg₂, hh₂, hs₂⟩ := entrRegMatrixSaddle_spec Q₂ hτ.le
  have hgap_g := entrRegMatrixPayoff_sub_saddle_eq Q₂ hτ hg₂ hh₂ hg₁ hh₂ hs₂
  have hgap_h := entrRegMatrixPayoff_sub_saddle_eq Q₂ hτ hg₂ hh₂ hg₂ hh₁ hs₂
  simp only [sub_self, discreteKLDiv_self, Pi.zero_apply, zero_mul, mul_zero, sub_zero,
    matrixPayoff_def, Finset.sum_const_zero, zero_add] at hgap_g hgap_h
  have hs1_le := (hs₁ z₁.1 hg₁ z₂.2 hh₂).trans (hs₁ z₂.1 hg₂ z₁.2 hh₁)
  have hdiff : (entrRegMatrixPayoff Q₂ τ z₁.1 z₂.2 - entrRegMatrixPayoff Q₁ τ z₁.1 z₂.2) -
      (entrRegMatrixPayoff Q₂ τ z₂.1 z₁.2 - entrRegMatrixPayoff Q₁ τ z₂.1 z₁.2) =
      (∑ a, ∑ b, (z₁.1 a - z₂.1 a) * (Q₂ - Q₁) a b * z₂.2 b) +
        (∑ a, ∑ b, z₂.1 a * (Q₂ - Q₁) a b * (z₂.2 b - z₁.2 b)) := by
    simp only [entrRegMatrixPayoff_def, matrixPayoff_def, Matrix.sub_apply]; ring_nf
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb₁ := norm_sub_rev Q₂ Q₁ ▸ abs_bilin_sub_left_le (Q₂ - Q₁) z₁.1 z₂.1 hh₂
  have hb₂ := norm_sub_rev Q₂ Q₁ ▸ l1NormVec_sub_comm z₂.2 z₁.2 ▸
    abs_bilin_sub_right_le (Q₂ - Q₁) hg₂ z₂.2 z₁.2
  have hτ_kl : τ * pairKL z₁ z₂ ≤ (2 / τ) * ‖Q₁ - Q₂‖ ^ 2 :=
    ((show τ * pairKL z₁ z₂ ≤ ‖Q₁ - Q₂‖ * (l1NormVec (z₁.1 - z₂.1) + l1NormVec (z₁.2 - z₂.2)) by
      simp only [pairKL_def]
      linarith [le_abs_self (∑ a, ∑ b, (z₁.1 a - z₂.1 a) * (Q₂ - Q₁) a b * z₂.2 b),
        le_abs_self (∑ a, ∑ b, z₂.1 a * (Q₂ - Q₁) a b * (z₂.2 b - z₁.2 b))]).trans
      (mul_le_mul_of_nonneg_left (lemma_smooth_wrtQ_l1 Q₁ Q₂ hτ) (norm_nonneg _))).trans_eq
        (by ring)
  rw [← mul_div_cancel_left₀ (pairKL z₁ z₂) hτ.ne']
  exact (div_le_div_of_nonneg_right hτ_kl hτ.le).trans_eq (by field_simp [hτ.ne'])
/-- Canonical matrix-game equilibrium parameter `θ*_Q = -Q h*_Q / τ` (`Appendix.tex` (1459)). -/
@[expose] noncomputable def mgMatrixOptTheta (Q : Matrix A B ℝ) (τ : ℝ) (a : A) : ℝ :=
  -(Q *ᵥ (entrRegMatrixSaddle Q τ).2) a / τ
/-- Canonical matrix-game equilibrium parameter `ν*_Q = Qᵀ g*_Q / τ` (`Appendix.tex` (1459)). -/
@[expose] noncomputable def mgMatrixOptNu (Q : Matrix A B ℝ) (τ : ℝ) (b : B) : ℝ :=
  (Qᵀ *ᵥ (entrRegMatrixSaddle Q τ).1) b / τ
/-- **Repaired `ℓ²` equilibrium parameter sensitivity** (`Appendix.tex` lines 1470–1474,
restoring `1 / τ²` on both `θ*_{Q₁} - θ*_{Q₂}` and `ν*_{Q₁} - ν*_{Q₂}`). -/
theorem l2NormSq_mgMatrixOpt_sub_le [Nonempty A] [Nonempty B] (Q₁ Q₂ : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    l2NormSq (mgMatrixOptTheta Q₁ τ - mgMatrixOptTheta Q₂ τ) ≤
        (2 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq Q₂) * matrixFrobSq (Q₁ - Q₂) ∧
      l2NormSq (mgMatrixOptNu Q₁ τ - mgMatrixOptNu Q₂ τ) ≤
        (2 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq Q₂) * matrixFrobSq (Q₁ - Q₂) := by
  set z₁ := entrRegMatrixSaddle Q₁ τ; set z₂ := entrRegMatrixSaddle Q₂ τ
  have hl1 := lemma_smooth_wrtQ_l1 Q₁ Q₂ hτ
  refine ⟨?_, ?_⟩
  · rw [show mgMatrixOptTheta Q₁ τ - mgMatrixOptTheta Q₂ τ =
        ((-1 : ℝ) * τ⁻¹) • ((Q₁ - Q₂) *ᵥ z₁.2 + Q₂ *ᵥ (z₁.2 - z₂.2)) by
      ext a; simp only [mgMatrixOptTheta, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.sub_mulVec, Matrix.mulVec_sub, div_eq_inv_mul]; ring]
    exact (l2NormSq_param_diff_aux (Q₁ - Q₂) Q₂ Q₁ Q₂ z₁.2 z₂.2
      (entrRegMatrixSaddle_spec Q₁ hτ.le).2.1 (-1) hτ neg_one_sq
      (by linarith [l1NormVec_nonneg (z₁.1 - z₂.1)])).trans_eq (by ring)
  · rw [show mgMatrixOptNu Q₁ τ - mgMatrixOptNu Q₂ τ =
        ((1 : ℝ) * τ⁻¹) • ((Q₁ - Q₂)ᵀ *ᵥ z₁.1 + Q₂ᵀ *ᵥ (z₁.1 - z₂.1)) by
      ext b; simp only [mgMatrixOptNu, Matrix.transpose_sub, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.mulVec_sub, div_eq_inv_mul]; ring]
    have h := l2NormSq_param_diff_aux (Q₁ - Q₂)ᵀ Q₂ᵀ Q₁ Q₂ z₁.1 z₂.1
      (entrRegMatrixSaddle_spec Q₁ hτ.le).1 1 hτ (one_pow 2)
      (by linarith [l1NormVec_nonneg (z₁.2 - z₂.2)])
    rw [matrixFrobSq_transpose, matrixFrobSq_transpose] at h; exact h.trans_eq (by ring)
end SmoothnessWrtQ

/-! ### 6. Linear function approximation for Markov games (`ass:phi_mg`) -/

section LinearFunctionApproxPolicy
variable {S D R : Type*} [Fintype D] [Fintype R]
/-- Stationary policy belonging to `tildeDelta D R` at every state (`Appendix.tex` line 1534). -/
@[expose] def IsFAMGPolicy (g : S → D ⊕ R → ℝ) : Prop := ∀ s : S, g s ∈ tildeDelta D R
/-- Every realizable FA policy is a valid stationary Markov policy. -/
theorem isMGPolicy_of_isFAMGPolicy {g : S → D ⊕ R → ℝ} (hg : IsFAMGPolicy g) : IsMGPolicy g :=
  fun s ↦ (hg s).1
/-- Applying `psiMatrix D R` maps any probability distribution on `D ⊕ R` into `tildeDelta D R`. -/
theorem psiMatrix_mulVec_mem_tildeDelta [DecidableEq D] [Nonempty R]
    {p : D ⊕ R → ℝ} (hp : IsProbDist p) : psiMatrix D R *ᵥ p ∈ tildeDelta D R := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩, fun _ _ ↦ by simp [psiMatrix_mulVec_inr]⟩
  · rcases a with i | r
    · simpa using hp.nonneg (.inl i)
    · rw [psiMatrix_mulVec_inr]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun r' _ ↦ hp.nonneg (.inr r'))
  · simp only [Fintype.sum_sum_type, psiMatrix_mulVec_inl, psiMatrix_mulVec_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    simpa [Fintype.sum_sum_type] using hp.sum_eq_one
end LinearFunctionApproxPolicy

section LinearFunctionApproxMG
variable {S D R D₁ R₁ D₂ R₂ : Type*}
variable [Fintype S] [Fintype D] [Fintype R] [Fintype D₁] [Fintype R₁] [Fintype D₂] [Fintype R₂]
local instance instNonemptySumRight {α β : Type*} [Nonempty β] : Nonempty (α ⊕ β) :=
  ⟨.inr (Classical.arbitrary _)⟩
/-- Projected Q-matrix `Ψ₁ᵀ * Q * Ψ₂` under the full-rank block structure of `ass:phi_mg`. -/
@[expose] noncomputable def mgFAProjQ [DecidableEq D₁] [DecidableEq D₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ :=
  (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
private lemma mgFAProjQ_apply_eq_sum [DecidableEq D₁] [DecidableEq D₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (a : D₁ ⊕ R₁) (b : D₂ ⊕ R₂) :
    mgFAProjQ Q a b = ∑ a', ∑ b', psiMatrix D₁ R₁ a a' * Q a' b' * psiMatrix D₂ R₂ b b' := by
  rw [mgFAProjQ, psiMatrix_transpose]; simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [show psiMatrix D₂ R₂ b' b = psiMatrix D₂ R₂ b b' by
    simpa using congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) b']
private lemma mgFA_payoff_eq_proj [DecidableEq D₁] [DecidableEq D₂] [Nonempty R₁] [Nonempty R₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) {g : D₁ ⊕ R₁ → ℝ} {h : D₂ ⊕ R₂ → ℝ}
    (hg : g ∈ tildeDelta D₁ R₁) (hh : h ∈ tildeDelta D₂ R₂) :
    entrRegMatrixPayoff Q τ g h = entrRegMatrixPayoff (mgFAProjQ Q) τ g h := by
  simp only [entrRegMatrixPayoff_def, mgFAProjQ, matrixPayoff_psi_eq_of_mem_tildeDelta Q hg hh]
/-- Linearity `mgFAProjQ (Q₁ - Q₂) = mgFAProjQ Q₁ - mgFAProjQ Q₂`. -/
theorem mgFAProjQ_sub [DecidableEq D₁] [DecidableEq D₂] (Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) :
    mgFAProjQ (Q₁ - Q₂) = mgFAProjQ Q₁ - mgFAProjQ Q₂ := by
  simp [mgFAProjQ, Matrix.mul_sub, Matrix.sub_mul]
/-- Entrywise monotonicity of `mgFAProjQ`. -/
theorem mgFAProjQ_mono [DecidableEq D₁] [DecidableEq D₂] [Nonempty R₁] [Nonempty R₂]
    {Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ} (hQ : ∀ a b, Q₁ a b ≤ Q₂ a b)
    (a : D₁ ⊕ R₁) (b : D₂ ⊕ R₂) : mgFAProjQ Q₁ a b ≤ mgFAProjQ Q₂ a b := by
  rw [mgFAProjQ_apply_eq_sum, mgFAProjQ_apply_eq_sum]
  exact Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hQ a' b') ((isProbDist_psiMatrix_row a).nonneg a'))
    ((isProbDist_psiMatrix_row b).nonneg b')
/-- Range preservation of `mgFAProjQ`: `m ≤ Q a b ≤ M` implies `m ≤ mgFAProjQ Q a b ≤ M`. -/
theorem mgFAProjQ_mem_Icc [DecidableEq D₁] [DecidableEq D₂] [Nonempty R₁] [Nonempty R₂]
    {Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ} {m M : ℝ}
    (hm : ∀ a b, m ≤ Q a b) (hM : ∀ a b, Q a b ≤ M) (a : D₁ ⊕ R₁) (b : D₂ ⊕ R₂) :
    m ≤ mgFAProjQ Q a b ∧ mgFAProjQ Q a b ≤ M := by
  have hc : ∀ c : ℝ, mgFAProjQ (Matrix.of fun _ _ ↦ c) a b = c := fun c ↦ by
    simp only [mgFAProjQ_apply_eq_sum, Matrix.of_apply, ← Finset.sum_mul, ← Finset.mul_sum,
      (isProbDist_psiMatrix_row a).sum_eq_one, (isProbDist_psiMatrix_row b).sum_eq_one,
      one_mul, mul_one]
  exact ⟨hc m ▸ mgFAProjQ_mono hm a b, hc M ▸ mgFAProjQ_mono hM a b⟩
/-- **Lemma `lemma:smooth_wrtQ` (FA `tildeDelta` form, `Appendix.tex` lines 1330–1342)**. -/
theorem lemma_smooth_wrtQ_FA [DecidableEq D₁] [DecidableEq D₂] [Nonempty R₁] [Nonempty R₂]
    (Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    l1NormVec ((entrRegMatrixSaddle (mgFAProjQ Q₁) τ).1 -
          (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).1) +
        l1NormVec ((entrRegMatrixSaddle (mgFAProjQ Q₁) τ).2 -
          (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).2) ≤ (2 / τ) * ‖Q₁ - Q₂‖ ∧
      max (l2Dist (entrRegMatrixSaddle (mgFAProjQ Q₁) τ).1
            (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).1)
          (l2Dist (entrRegMatrixSaddle (mgFAProjQ Q₁) τ).2
            (entrRegMatrixSaddle (mgFAProjQ Q₂) τ).2) ≤ (2 / τ) * matrixFrobNorm (Q₁ - Q₂) := by
  have hQle : ‖mgFAProjQ Q₁ - mgFAProjQ Q₂‖ ≤ ‖Q₁ - Q₂‖ :=
    mgFAProjQ_sub Q₁ Q₂ ▸ norm_psi_mul_Q_mul_psi_le (Q₁ - Q₂)
  exact ⟨(lemma_smooth_wrtQ_l1 _ _ hτ).trans
      (mul_le_mul_of_nonneg_left hQle (div_nonneg zero_le_two hτ.le)),
    (lemma_smooth_wrtQ_l2 _ _ hτ).1.trans (mul_le_mul_of_nonneg_left
      (hQle.trans (matrixMaxNorm_le_frobNorm _)) (div_nonneg zero_le_two hτ.le))⟩
/-- FA-projected soft Bellman operator (`Appendix.tex`, Eq. (E.23)). -/
@[expose] noncomputable def mgFABellmanOp [DecidableEq D₁] [DecidableEq D₂]
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  entrRegMatrixValue (mgFAProjQ (mgQMat G V s)) τ

section FABellman
variable [DecidableEq D₁] [DecidableEq D₂] [Nonempty R₁] [Nonempty R₂]
/-- Monotonicity of `mgFABellmanOp G τ` for `τ ≥ 0`. -/
theorem mgFABellmanOp_mono (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ : ℝ} (hτ : 0 ≤ τ) :
    Monotone (mgFABellmanOp G τ) := fun _ _ hV s ↦
  entrReg_val_mono hτ (mgFAProjQ_mono (mgQMat_mono G hV s))
/-- Sup-norm contraction `‖mgFABellmanOp G τ V₁ - mgFABellmanOp G τ V₂‖ ≤ G.γ * ‖V₁ - V₂‖`. -/
theorem norm_mgFABellmanOp_sub_le (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) (V₁ V₂ : S → ℝ) :
    ‖mgFABellmanOp G τ V₁ - mgFABellmanOp G τ V₂‖ ≤ G.γ * ‖V₁ - V₂‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg G.hγ_nonneg (norm_nonneg _))).mpr fun s ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs, mgFABellmanOp, mgFABellmanOp]
    exact ((entrReg_val_sub_le _ _ hτ).trans
      (by rw [← mgFAProjQ_sub]; exact norm_psi_mul_Q_mul_psi_le _)).trans
        (norm_mgQMat_sub_le G V₁ V₂ s)
/-- `mgFABellmanOp G τ` is a `G.γ`-contraction on `S → ℝ` for `τ ≥ 0`. -/
theorem contractingWith_mgFABellmanOp (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContractingWith (⟨G.γ, G.hγ_nonneg⟩ : ℝ≥0) (mgFABellmanOp G τ) :=
  contractingWith_of_norm_le G.hγ_nonneg G.hγ_lt_one (norm_mgFABellmanOp_sub_le G hτ)
/-- Optimal in-class regularized state-value `V*_τ` under linear FA. -/
@[expose]
noncomputable def mgFAOptValue (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) : S → ℝ :=
  if hτ : 0 ≤ τ then (contractingWith_mgFABellmanOp G hτ).fixedPoint (mgFABellmanOp G τ) else 0
private lemma mgFAOptValue_eq_fixedPoint (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) : mgFAOptValue G τ =
      (contractingWith_mgFABellmanOp G hτ).fixedPoint (mgFABellmanOp G τ) := by
  unfold mgFAOptValue; split_ifs; rfl
/-- Optimal in-class Q-value matrix `Q*_τ(s) = Q_{V*_τ}(s)` under linear FA. -/
@[expose] noncomputable def mgFAOptQ (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) :
    Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ := mgQMat G (mgFAOptValue G τ) s
/-- Optimal in-class Player 1 policy `g*_τ(·|s) ∈ tildeDelta D₁ R₁`. -/
@[expose]
noncomputable def mgFAOptPolicyG (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) :
    D₁ ⊕ R₁ → ℝ := psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ).1
/-- Optimal in-class Player 2 policy `h*_τ(·|s) ∈ tildeDelta D₂ R₂`. -/
@[expose]
noncomputable def mgFAOptPolicyH (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) :
    D₂ ⊕ R₂ → ℝ := psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ).2
/-- Canonical finite-parameter equilibrium `θ*(s)` of Player 1 under feature blocks `M₁ s`. -/
@[expose] noncomputable def mgFAOptTheta (M₁ : S → Matrix D₁ D₁ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) : D₁ → ℝ :=
  onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (mgFAOptQ G τ s) τ (mgFAOptPolicyH G τ s)
/-- Canonical finite-parameter equilibrium `ν*(s)` of Player 2 under feature blocks `M₂ s`. -/
@[expose] noncomputable def mgFAOptNu (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) : D₂ → ℝ :=
  onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (mgFAOptQ G τ s) τ (mgFAOptPolicyG G τ s)
/-- FA soft Bellman optimality equation. -/
theorem mgFAOptValue_eq (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ : ℝ} (hτ : 0 ≤ τ)
    (s : S) : mgFAOptValue G τ s = entrRegMatrixValue (mgFAProjQ (mgFAOptQ G τ s)) τ :=
  (congrFun (mgFAOptValue_eq_fixedPoint G hτ ▸
    (contractingWith_mgFABellmanOp G hτ).fixedPoint_isFixedPt) s).symm
/-- Uniqueness of `mgFAOptValue`. -/
theorem mgFAOptValue_unique (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) {V : S → ℝ} (hV : mgFABellmanOp G τ V = V) : V = mgFAOptValue G τ :=
  mgFAOptValue_eq_fixedPoint G hτ ▸ (contractingWith_mgFABellmanOp G hτ).fixedPoint_unique hV
/-- For symmetric FA action spaces (`D ⊕ R`), `mgFAOptValue G τ s ∈ [0, 1 / (1 - γ)]`. -/
theorem mgFAOptValue_mem_Icc [DecidableEq D] [Nonempty R]
    (G : ZeroSumMarkovGame S (D ⊕ R) (D ⊕ R)) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) :
    0 ≤ mgFAOptValue G τ s ∧ mgFAOptValue G τ s ≤ 1 / (1 - G.γ) :=
  mgFAOptValue_eq_fixedPoint G hτ ▸ projBellman_mem_Icc_aux G hτ mgFAProjQ
    (fun h ↦ mgFAProjQ_mono h) (fun hm hM ↦ mgFAProjQ_mem_Icc hm hM) (fun _ _ ↦ rfl)
    (contractingWith_mgFABellmanOp G hτ) s
/-- For symmetric FA action spaces (`D ⊕ R`), `mgFAOptQ G τ s a b ∈ [0, 1 / (1 - γ)]`. -/
theorem mgFAOptQ_mem_Icc [DecidableEq D] [Nonempty R]
    (G : ZeroSumMarkovGame S (D ⊕ R) (D ⊕ R)) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) (a b : D ⊕ R) :
    0 ≤ mgFAOptQ G τ s a b ∧ mgFAOptQ G τ s a b ≤ 1 / (1 - G.γ) :=
  mgQMat_mem_Icc G (mgFAOptValue_mem_Icc G hτ) s a b
/-- `(mgFAOptPolicyG G τ, mgFAOptPolicyH G τ)` lie in `tildeDelta` at every state for `τ ≥ 0`. -/
theorem isFAMGPolicy_mgFAOptPolicy (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFAMGPolicy (mgFAOptPolicyG G τ) ∧ IsFAMGPolicy (mgFAOptPolicyH G τ) :=
  ⟨fun _ ↦ psiMatrix_mulVec_mem_tildeDelta (entrRegMatrixSaddle_spec _ hτ).1,
   fun _ ↦ psiMatrix_mulVec_mem_tildeDelta (entrRegMatrixSaddle_spec _ hτ).2.1⟩
/-- For `τ > 0`, `(mgFAOptPolicyG, mgFAOptPolicyH)` equals the saddle of `mgFAProjQ Q*_τ`. -/
theorem mgFAOptPolicy_eq_saddle (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 < τ) (s : S) :
    mgFAOptPolicyG G τ s = (entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ).1 ∧
      mgFAOptPolicyH G τ s = (entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ).2 := by
  have hm := (thm_Nash_char_func_approx (R₁ := R₁) (R₂ := R₂) (M₁ := (1 : Matrix D₁ D₁ ℝ))
    (M₂ := (1 : Matrix D₂ D₂ ℝ)) (by simp) (by simp) (mgFAOptQ G τ s) hτ).1
  exact ⟨psiMatrix_mulVec_of_mem_tildeDelta hm.1.1, psiMatrix_mulVec_of_mem_tildeDelta hm.2.1⟩
/-- Policy-space `ε`-in-class Nash equilibrium over `tildeDelta D₁ R₁ × tildeDelta D₂ R₂`. -/
@[expose] def IsFAPolicyEpsNashMG (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ ε : ℝ)
    (gTilde : S → D₁ ⊕ R₁ → ℝ) (hTilde : S → D₂ ⊕ R₂ → ℝ) : Prop :=
  IsFAMGPolicy gTilde ∧ IsFAMGPolicy hTilde ∧ ∀ s : S,
    (∀ h : S → D₂ ⊕ R₂ → ℝ, IsFAMGPolicy h →
      mgValue G τ gTilde h s - ε ≤ mgValue G τ gTilde hTilde s) ∧
    (∀ g : S → D₁ ⊕ R₁ → ℝ, IsFAMGPolicy g →
      mgValue G τ gTilde hTilde s ≤ mgValue G τ g hTilde s + ε)
/-- Exact (`ε = 0`) policy-space in-class Nash equilibrium over `tildeDelta`. -/
abbrev IsFAPolicyNashMG (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) :=
  IsFAPolicyEpsNashMG G τ 0
/-- Parameterized `ε`-in-class Nash equilibrium under log-linear function approximation. -/
@[expose] def IsFAInClassEpsNashMG (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ ε : ℝ)
    (θTilde : S → D₁ → ℝ) (νTilde : S → D₂ → ℝ) : Prop :=
  ∀ s : S,
    (∀ ν : S → D₂ → ℝ,
      mgValue G τ (fun s' ↦ logLinearPolicy (R := R₁) (M₁ s') (θTilde s'))
        (fun s' ↦ logLinearPolicy (R := R₂) (M₂ s') (ν s')) s - ε ≤
      mgValue G τ (fun s' ↦ logLinearPolicy (R := R₁) (M₁ s') (θTilde s'))
        (fun s' ↦ logLinearPolicy (R := R₂) (M₂ s') (νTilde s')) s) ∧
    (∀ θ : S → D₁ → ℝ,
      mgValue G τ (fun s' ↦ logLinearPolicy (R := R₁) (M₁ s') (θTilde s'))
        (fun s' ↦ logLinearPolicy (R := R₂) (M₂ s') (νTilde s')) s ≤
      mgValue G τ (fun s' ↦ logLinearPolicy (R := R₁) (M₁ s') (θ s'))
        (fun s' ↦ logLinearPolicy (R := R₂) (M₂ s') (νTilde s')) s + ε)
/-- Exact (`ε = 0`) parameterized in-class Nash equilibrium under linear FA. -/
abbrev IsFAInClassNashMG (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) :=
  IsFAInClassEpsNashMG M₁ M₂ G τ 0
private lemma mgFAProjQ_saddle_on_tildeDelta (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let p := psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Q) τ).1
    let q := psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Q) τ).2
    IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂) (entrRegMatrixPayoff Q τ) p q ∧
      entrRegMatrixPayoff Q τ p q = entrRegMatrixValue (mgFAProjQ Q) τ := by
  intro p q; obtain ⟨_, _, hs⟩ := entrRegMatrixSaddle_spec (mgFAProjQ Q) hτ
  have hvalS := entrReg_saddle_val_eq (mgFAProjQ Q) hτ
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · refine ⟨fun g hg h hh ↦ by
      have h0 := hs g hg.1 h hh.1
      simp only [entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero] at h0 ⊢
      simpa only [p, q, mgFAProjQ, matrixPayoff_psi_mul_eq, psiMatrix_mulVec_of_mem_tildeDelta hg,
        psiMatrix_mulVec_of_mem_tildeDelta hh] using h0, by
      simp only [entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero] at hvalS ⊢
      exact (matrixPayoff_psi_mul_eq Q _ _).symm.trans hvalS⟩
  · obtain ⟨hm1, hm2⟩ := (thm_Nash_char_func_approx (R₁ := R₁) (R₂ := R₂)
      (M₁ := (1 : Matrix D₁ D₁ ℝ)) (M₂ := (1 : Matrix D₂ D₂ ℝ)) (by simp) (by simp) Q hτ_pos).1
    have hm1' : (entrRegMatrixSaddle (mgFAProjQ Q) τ).1 ∈ tildeDelta D₁ R₁ := hm1.1
    have hm2' : (entrRegMatrixSaddle (mgFAProjQ Q) τ).2 ∈ tildeDelta D₂ R₂ := hm2.1
    have hp_eq : p = (entrRegMatrixSaddle (mgFAProjQ Q) τ).1 :=
      psiMatrix_mulVec_of_mem_tildeDelta hm1'
    have hq_eq : q = (entrRegMatrixSaddle (mgFAProjQ Q) τ).2 :=
      psiMatrix_mulVec_of_mem_tildeDelta hm2'
    rw [hp_eq, hq_eq]
    exact ⟨fun g hg h hh ↦ by
        rw [mgFA_payoff_eq_proj Q τ hm1' hh, mgFA_payoff_eq_proj Q τ hg hm2']
        exact hs g hg.1 h hh.1,
      by rw [mgFA_payoff_eq_proj Q τ hm1' hm2', hvalS]⟩
/-- `(mgFAOptPolicyG G τ, mgFAOptPolicyH G τ)` attains `mgFAOptValue G τ` for all `τ ≥ 0`. -/
theorem mgValue_mgFAOptPolicy_eq (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mgValue G τ (mgFAOptPolicyG G τ) (mgFAOptPolicyH G τ) = mgFAOptValue G τ :=
  (mgValue_unique G τ (isMGPolicy_of_isFAMGPolicy (isFAMGPolicy_mgFAOptPolicy G hτ).1)
    (isMGPolicy_of_isFAMGPolicy (isFAMGPolicy_mgFAOptPolicy G hτ).2) <| funext fun s ↦ by
      rw [mgEvalOp, mgFAOptValue_eq G hτ s]
      exact (mgFAProjQ_saddle_on_tildeDelta (mgFAOptQ G τ s) hτ).2).symm
/-- For every `τ ≥ 0`, `(mgFAOptPolicyG G τ, mgFAOptPolicyH G τ)` is an exact policy-space
in-class Nash equilibrium over `tildeDelta D₁ R₁ × tildeDelta D₂ R₂`. -/
theorem isFAPolicyNashMG_mgFAOptPolicy (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFAPolicyNashMG G τ (mgFAOptPolicyG G τ) (mgFAOptPolicyH G τ) := by
  obtain ⟨hgFA, hhFA⟩ := isFAMGPolicy_mgFAOptPolicy G hτ
  have hsd := fun s' ↦ mgFAProjQ_saddle_on_tildeDelta (mgFAOptQ G τ s') hτ
  refine ⟨hgFA, hhFA, fun s ↦ ⟨fun h hh ↦ by
      rw [sub_zero, mgValue_mgFAOptPolicy_eq G hτ]
      exact mgValue_le_of_mgEvalOp_le G τ (isMGPolicy_of_isFAMGPolicy hgFA)
        (isMGPolicy_of_isFAMGPolicy hh) (V := mgFAOptValue G τ) (fun s' ↦ by
          rw [mgEvalOp, mgFAOptValue_eq G hτ s', ← (hsd s').2]
          exact (hsd s').1 _ (hgFA s') _ (hh s')) s,
    fun g hg ↦ by
      rw [add_zero, mgValue_mgFAOptPolicy_eq G hτ]
      exact le_mgValue_of_le_mgEvalOp G τ (isMGPolicy_of_isFAMGPolicy hg)
        (isMGPolicy_of_isFAMGPolicy hhFA) (V := mgFAOptValue G τ) (fun s' ↦ by
          rw [mgEvalOp, mgFAOptValue_eq G hτ s', ← (hsd s').2]
          exact (hsd s').1 _ (hg s') _ (hhFA s')) s⟩⟩
/-- **Lemma `lemma:exist_para_NE_FA` (`Appendix.tex` lines 1779–1784)**: under invertible feature
blocks `M₁ s`, `M₂ s` and `τ > 0`, `(mgFAOptTheta M₁ G τ, mgFAOptNu M₂ G τ)` is an exact
finite-parameter in-class NE realizing `(mgFAOptPolicyG G τ, mgFAOptPolicyH G τ)`, and every
in-class NE `(θ, ν)` induces the exact same unique equilibrium policy pair. -/
theorem lemma_exist_para_NE_FA {M₁ : S → Matrix D₁ D₁ ℝ} {M₂ : S → Matrix D₂ D₂ ℝ}
    (hM₁ : ∀ s, IsUnit (M₁ s).det) (hM₂ : ∀ s, IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ : ℝ} (hτ : 0 < τ) :
    IsFAInClassNashMG M₁ M₂ G τ (mgFAOptTheta M₁ G τ) (mgFAOptNu M₂ G τ) ∧
      (∀ s, logLinearPolicy (R := R₁) (M₁ s) (mgFAOptTheta M₁ G τ s) = mgFAOptPolicyG G τ s ∧
        logLinearPolicy (R := R₂) (M₂ s) (mgFAOptNu M₂ G τ s) = mgFAOptPolicyH G τ s) ∧
      (∀ θ ν, IsFAInClassNashMG M₁ M₂ G τ θ ν →
        ∀ s, logLinearPolicy (R := R₁) (M₁ s) (θ s) = mgFAOptPolicyG G τ s ∧
          logLinearPolicy (R := R₂) (M₂ s) (ν s) = mgFAOptPolicyH G τ s) := by
  have hreal : ∀ s, logLinearPolicy (R := R₁) (M₁ s) (mgFAOptTheta M₁ G τ s) = mgFAOptPolicyG G τ s
      ∧ logLinearPolicy (R := R₂) (M₂ s) (mgFAOptNu M₂ G τ s) = mgFAOptPolicyH G τ s := fun s ↦ by
    have hlim := logLinearPolicy_onpgFALimit_eq (R₁ := R₁) (R₂ := R₂) (hM₁ s) (hM₂ s)
      (mgFAOptQ G τ s) hτ
    rw [mgFAOptTheta, mgFAOptNu, (mgFAOptPolicy_eq_saddle G hτ s).1,
      (mgFAOptPolicy_eq_saddle G hτ s).2]; exact ⟨hlim.1, hlim.2.1⟩
  have hpolNE := isFAPolicyNashMG_mgFAOptPolicy G hτ.le
  refine ⟨fun s ↦ ⟨fun ν ↦ by
      simp only [funext fun t ↦ (hreal t).1, funext fun t ↦ (hreal t).2, sub_zero]
      simpa only [sub_zero] using (hpolNE.2.2 s).1 (fun t ↦ logLinearPolicy (R := R₂) (M₂ t) (ν t))
        (fun t ↦ (logLinearPolicy_mem_tildeDeltaPos (M₂ t) (ν t)).1),
    fun θ ↦ by
      simp only [funext fun t ↦ (hreal t).1, funext fun t ↦ (hreal t).2, add_zero]
      simpa only [add_zero] using (hpolNE.2.2 s).2 (fun t ↦ logLinearPolicy (R := R₁) (M₁ t) (θ t))
        (fun t ↦ (logLinearPolicy_mem_tildeDeltaPos (M₁ t) (θ t)).1)⟩, hreal, fun θ ν hne ↦ ?_⟩
  set g := fun s ↦ logLinearPolicy (R := R₁) (M₁ s) (θ s)
  set h := fun s ↦ logLinearPolicy (R := R₂) (M₂ s) (ν s)
  have hgFA : IsFAMGPolicy g := fun s ↦ (logLinearPolicy_mem_tildeDeltaPos (M₁ s) (θ s)).1
  have hhFA : IsFAMGPolicy h := fun s ↦ (logLinearPolicy_mem_tildeDeltaPos (M₂ s) (ν s)).1
  let Q := mgQValue G τ g h; let Qp : S → _ := fun s ↦ mgFAProjQ (Q s)
  let h_br : S → _ := fun s ↦ softmax (fun b ↦ ((Qp s)ᵀ *ᵥ g s) b / τ)
  let g_br : S → _ := fun s ↦ softmax (fun a ↦ -(Qp s *ᵥ h s) a / τ)
  have hh_mem : ∀ s, h_br s ∈ tildeDeltaPos D₂ R₂ := fun s ↦
    ⟨⟨isProbDist_softmax _, fun r₁ r₂ ↦ by
      simp only [h_br, softmax_apply, Qp, mgFAProjQ, Matrix.transpose_mul, psiMatrix_transpose,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, psiMatrix_mulVec_inr]⟩, softmax_pos _⟩
  have hg_mem : ∀ s, g_br s ∈ tildeDeltaPos D₁ R₁ := fun s ↦
    ⟨⟨isProbDist_softmax _, fun r₁ r₂ ↦ by
      simp only [g_br, softmax_apply, Qp, mgFAProjQ, psiMatrix_transpose, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, psiMatrix_mulVec_inr]⟩, softmax_pos _⟩
  choose ν_br hν_br using fun s ↦
    (lemma_char_func_approx_range (R := R₂) (hM₂ s)).symm.subset (hh_mem s)
  choose θ_br hθ_br using fun s ↦
    (lemma_char_func_approx_range (R := R₁) (hM₁ s)).symm.subset (hg_mem s)
  intro s; rw [(mgFAOptPolicy_eq_saddle G hτ s).1, (mgFAOptPolicy_eq_saddle G hτ s).2]
  exact mg_ne_unique_aux G hτ (isMGPolicy_of_isFAMGPolicy hgFA) (isMGPolicy_of_isFAMGPolicy hhFA)
    mgFAProjQ (mgFAOptValue G τ) (fun _ ↦ mgFAOptValue_unique G hτ.le)
    (fun t ↦ mgFA_payoff_eq_proj (Q t) τ (hgFA t) (hhFA t))
    (fun t ↦ mgFA_payoff_eq_proj (Q t) τ (hg_mem t).1 (hhFA t))
    (fun t ↦ mgFA_payoff_eq_proj (Q t) τ (hgFA t) (hh_mem t).1)
    (fun t ↦ by simpa only [add_zero, hθ_br] using (hne t).2 θ_br)
    (fun t ↦ by simpa only [sub_zero, hν_br] using (hne t).1 ν_br) s
/-- Turns `ℓ¹`-closeness to `(mgFAOptPolicyG G τ, mgFAOptPolicyH G τ)` into an unregularized
parameterized `ε`-in-class NE (`IsFAInClassEpsNashMG M₁ M₂ G 0 ε θ ν`). -/
theorem isFAInClassEpsNashMG_zero_of_l1_close {M₁ : S → Matrix D₁ D₁ ℝ} {M₂ : S → Matrix D₂ D₂ ℝ}
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ ε δ₁ δ₂ : ℝ} (hτ : 0 ≤ τ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (θ : S → D₁ → ℝ) (ν : S → D₂ → ℝ)
    (hθ : ∀ s, l1NormVec (logLinearPolicy (R := R₁) (M₁ s) (θ s) - mgFAOptPolicyG G τ s) ≤ δ₁)
    (hν : ∀ s, l1NormVec (logLinearPolicy (R := R₂) (M₂ s) (ν s) - mgFAOptPolicyH G τ s) ≤ δ₂)
    (hε₁ : (2 * δ₁ + δ₂) / (1 - G.γ) ^ 2 + τ *
      (Real.log (Fintype.card (D₁ ⊕ R₁)) + Real.log (Fintype.card (D₂ ⊕ R₂))) / (1 - G.γ) ≤ ε)
    (hε₂ : (δ₁ + 2 * δ₂) / (1 - G.γ) ^ 2 + τ *
      (Real.log (Fintype.card (D₁ ⊕ R₁)) + Real.log (Fintype.card (D₂ ⊕ R₂))) / (1 - G.γ) ≤ ε) :
    IsFAInClassEpsNashMG M₁ M₂ G 0 ε θ ν := by
  obtain ⟨hgFA, hhFA, hne⟩ := isFAPolicyNashMG_mgFAOptPolicy G hτ
  let h1 := fun (θ' : S → D₁ → ℝ) t ↦ (logLinearPolicy_mem_tildeDeltaPos (R := R₁) (M₁ t) (θ' t)).1
  let h2 := fun (ν' : S → D₂ → ℝ) t ↦ (logLinearPolicy_mem_tildeDeltaPos (R := R₂) (M₂ t) (ν' t)).1
  let m1 := fun θ' ↦ isMGPolicy_of_isFAMGPolicy (h1 θ')
  let m2 := fun ν' ↦ isMGPolicy_of_isFAMGPolicy (h2 ν')
  exact fun s ↦ ⟨fun ν' ↦ by linarith [(mgValue_zero_exploitability_of_saddle_close G hτ (m1 θ)
      (isMGPolicy_of_isFAMGPolicy hgFA) (m1 θ) (m2 ν) (isMGPolicy_of_isFAMGPolicy hhFA) (m2 ν')
      hδ₁ hδ₂ hθ hν s (by simpa using (hne s).1 _ (h2 ν')) (by simpa using (hne s).2 _ (h1 θ))).1],
    fun θ' ↦ by linarith [(mgValue_zero_exploitability_of_saddle_close G hτ (m1 θ)
      (isMGPolicy_of_isFAMGPolicy hgFA) (m1 θ') (m2 ν) (isMGPolicy_of_isFAMGPolicy hhFA) (m2 ν)
      hδ₁ hδ₂ hθ hν s (by simpa using (hne s).1 _ (h2 ν)) (by simpa using (hne s).2 _ (h1 θ'))).2]⟩
/-- **Unregularized (`τ = 0`) finite-parameter `ε`-in-class NE existence under linear FA**
(boundary case of `lemma:exist_para_NE_FA`). -/
theorem lemma_exist_para_eps_NE_FA_zero {M₁ : S → Matrix D₁ D₁ ℝ} {M₂ : S → Matrix D₂ D₂ ℝ}
    (hM₁ : ∀ s, IsUnit (M₁ s).det) (hM₂ : ∀ s, IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ν, IsFAInClassEpsNashMG M₁ M₂ G 0 ε θ ν := by
  obtain ⟨δ, hδ0, hδ1, h6δ⟩ := eps_mix_delta G.hγ_lt_one hε
  obtain ⟨hgFA, hhFA⟩ := isFAMGPolicy_mgFAOptPolicy G le_rfl
  choose θ hθ using fun s ↦ (lemma_char_func_approx_range (R := R₁) (hM₁ s)).symm.subset
    ⟨convex_tildeDelta (hgFA s) ⟨isProbDist_uniform, fun _ _ ↦ rfl⟩ (by linarith) hδ0.le (by ring),
      mix_uniform_pos (hgFA s).1 hδ0 hδ1⟩
  choose ν hν using fun s ↦ (lemma_char_func_approx_range (R := R₂) (hM₂ s)).symm.subset
    ⟨convex_tildeDelta (hhFA s) ⟨isProbDist_uniform, fun _ _ ↦ rfl⟩ (by linarith) hδ0.le (by ring),
      mix_uniform_pos (hhFA s).1 hδ0 hδ1⟩
  exact ⟨θ, ν, isFAInClassEpsNashMG_zero_of_l1_close G (τ := 0) (ε := ε) (δ₁ := 2 * δ)
    (δ₂ := 2 * δ) le_rfl (by linarith) (by linarith) θ ν
    (fun s ↦ by rw [hθ s]; exact l1NormVec_convex_sub_le (hgFA s).1 isProbDist_uniform hδ0.le)
    (fun s ↦ by rw [hν s]; exact l1NormVec_convex_sub_le (hhFA s).1 isProbDist_uniform hδ0.le)
    (by convert h6δ using 1; ring) (by convert h6δ using 1; ring)⟩
/-- One-step approximate FA soft Bellman Q-contraction. -/
theorem norm_mgQMat_sub_mgFAOptQ_le (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) (Q : S → Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (V' : S → ℝ)
    {εv εQ : ℝ} (hεv : 0 ≤ εv) (hεQ : 0 ≤ εQ)
    (hV' : ∀ s, |V' s - entrRegMatrixValue (mgFAProjQ (Q s)) τ| ≤ εv)
    (hQ : ∀ s, ‖Q s - mgFAOptQ G τ s‖ ≤ εQ) (s : S) :
    ‖mgQMat G V' s - mgFAOptQ G τ s‖ ≤ G.γ * (εv + εQ) :=
  norm_mgQMat_sub_opt_aux G (mgFAOptValue G τ) V'
    (fun s' ↦ entrRegMatrixValue (mgFAProjQ (Q s')) τ) hεv hεQ hV' (fun s' ↦ by
      rw [mgFAOptValue_eq G hτ s']; exact ((entrReg_val_sub_le _ _ hτ).trans
        (by rw [← mgFAProjQ_sub]; exact norm_psi_mul_Q_mul_psi_le _)).trans (hQ s')) s
/-- `ℓ²` FA equilibrium parameter sensitivity for both players w.r.t. `Q`. -/
theorem l2NormSq_onpgFALimit_sub_le (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let z₁ := entrRegMatrixSaddle (mgFAProjQ Q₁) τ
    let z₂ := entrRegMatrixSaddle (mgFAProjQ Q₂) τ
    let L₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁
    let L₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂
    l2NormSq (onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₁ τ z₁.2 -
        onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₂ τ z₂.2) ≤
      (2 / τ ^ 2) * (matrixFrobSq (L₁ * (Q₁ - Q₂)) +
        (4 / τ ^ 2) * matrixFrobSq (L₁ * Q₂) * matrixFrobSq (Q₁ - Q₂)) ∧
    l2NormSq (onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₁ τ z₁.1 -
        onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₂ τ z₂.1) ≤
      (2 / τ ^ 2) * (matrixFrobSq (L₂ * (Q₁ - Q₂)ᵀ) +
        (4 / τ ^ 2) * matrixFrobSq (L₂ * Q₂ᵀ) * matrixFrobSq (Q₁ - Q₂)) := by
  intro z₁ z₂ L₁ L₂; have hl1 := (lemma_smooth_wrtQ_FA Q₁ Q₂ hτ).1
  refine ⟨?_, ?_⟩
  · rw [show onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₁ τ z₁.2 -
        onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₂ τ z₂.2 =
        ((-1 : ℝ) * τ⁻¹) • ((L₁ * (Q₁ - Q₂)) *ᵥ z₁.2 + (L₁ * Q₂) *ᵥ (z₁.2 - z₂.2)) by
      ext i; simp only [onpgFALimitTheta_apply, L₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, div_eq_inv_mul]; ring]
    exact l2NormSq_param_diff_aux (L₁ * (Q₁ - Q₂)) (L₁ * Q₂) Q₁ Q₂ z₁.2 z₂.2
      (entrRegMatrixSaddle_spec (mgFAProjQ Q₁) hτ.le).2.1 (-1) hτ neg_one_sq
      (by linarith [l1NormVec_nonneg (z₁.1 - z₂.1)])
  · rw [show onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₁ τ z₁.1 -
        onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₂ τ z₂.1 =
        ((1 : ℝ) * τ⁻¹) • ((L₂ * (Q₁ - Q₂)ᵀ) *ᵥ z₁.1 + (L₂ * Q₂ᵀ) *ᵥ (z₁.1 - z₂.1)) by
      ext j; simp only [onpgFALimitNu_apply, L₂, Matrix.transpose_sub, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub,
        div_eq_inv_mul]; ring]
    exact l2NormSq_param_diff_aux (L₂ * (Q₁ - Q₂)ᵀ) (L₂ * Q₂ᵀ) Q₁ Q₂ z₁.1 z₂.1
      (entrRegMatrixSaddle_spec (mgFAProjQ Q₁) hτ.le).1 1 hτ (one_pow 2)
      (by linarith [l1NormVec_nonneg (z₁.2 - z₂.2)])
/-- Definitional equality for `mgOptQ`. -/
theorem mgOptQ_def {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgOptQ G τ s = mgQMat G (mgOptValue G τ) s := rfl
/-- Definitional equality for `mgOptPolicyG`. -/
theorem mgOptPolicyG_def {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgOptPolicyG G τ s = (entrRegMatrixSaddle (mgOptQ G τ s) τ).1 := rfl
/-- Definitional equality for `mgOptPolicyH`. -/
theorem mgOptPolicyH_def {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgOptPolicyH G τ s = (entrRegMatrixSaddle (mgOptQ G τ s) τ).2 := rfl
/-- Pointwise evaluation formula for `mgOptTheta`. -/
theorem mgOptTheta_eq_matrixOpt {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgOptTheta G τ s = mgMatrixOptTheta (mgOptQ G τ s) τ := rfl
/-- Pointwise evaluation formula for `mgOptNu`. -/
theorem mgOptNu_eq_matrixOpt {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgOptNu G τ s = mgMatrixOptNu (mgOptQ G τ s) τ := rfl
/-- Equality between `mgMatrixOptTheta` and `onpgLimitTheta`. -/
theorem mgMatrixOptTheta_eq_onpgLimit {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) (τ : ℝ) :
    mgMatrixOptTheta Q τ = onpgLimitTheta Q τ (entrRegMatrixSaddle Q τ).2 := rfl
/-- Equality between `mgMatrixOptNu` and `onpgLimitNu`. -/
theorem mgMatrixOptNu_eq_onpgLimit {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) (τ : ℝ) :
    mgMatrixOptNu Q τ = onpgLimitNu Q τ (entrRegMatrixSaddle Q τ).1 := rfl
/-- Definitional equality for `mgFAOptQ`. -/
theorem mgFAOptQ_def (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) :
    mgFAOptQ G τ s = mgQMat G (mgFAOptValue G τ) s := rfl
/-- Definitional equality for `mgFAOptTheta`. -/
theorem mgFAOptTheta_def (M₁ : S → Matrix D₁ D₁ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) :
    mgFAOptTheta M₁ G τ s =
      onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (mgFAOptQ G τ s) τ (mgFAOptPolicyH G τ s) :=
  rfl
/-- Definitional equality for `mgFAOptNu`. -/
theorem mgFAOptNu_def (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ : ℝ) (s : S) :
    mgFAOptNu M₂ G τ s =
      onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (mgFAOptQ G τ s) τ (mgFAOptPolicyG G τ s) :=
  rfl
end FABellman
/-- Definitional equality for `mgFAProjQ`. -/
theorem mgFAProjQ_def [DecidableEq D₁] [DecidableEq D₂] (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) :
    mgFAProjQ Q = (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂ := rfl
end LinearFunctionApproxMG

/-! ### 7. Bridge to canonical `PaperLib.Probability.MarkovGame.Basic` carriers -/

section CanonicalMarkovGameBridge
variable {S A B : Type*}
/-- Real-valued transition kernel `P(s' | s, a, b)` associated with a `ZeroSumMarkovGame`. -/
@[expose]
noncomputable def ZeroSumMarkovGame.kernel (G : ZeroSumMarkovGame S A B) (s : S) (a : A) (b : B)
    (s' : S) : ℝ :=
  (G.trans s a b s').toReal
/-- Evaluation formula for `ZeroSumMarkovGame.kernel`. -/
theorem ZeroSumMarkovGame.kernel_apply (G : ZeroSumMarkovGame S A B) (s : S) (a : A) (b : B)
    (s' : S) : G.kernel s a b s' = (G.trans s a b s').toReal := rfl
/-- Every `ZeroSumMarkovGame` defines a canonical `ProbabilityTheory.IsMarkovGameKernel`. -/
theorem ZeroSumMarkovGame.isMarkovGameKernel [Fintype S] (G : ZeroSumMarkovGame S A B) :
    ProbabilityTheory.IsMarkovGameKernel G.kernel :=
  ProbabilityTheory.isMarkovGameKernel_iff.mpr fun _ _ ↦
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun _ ↦ PMF.sum_toReal_eq_one _⟩
/-- `mgQMat` coincides identically with `ProbabilityTheory.mgQValue`. -/
theorem mgQMat_eq_horizon_mgQValue [Fintype S] (G : ZeroSumMarkovGame S A B) (V : S → ℝ) (s : S) :
    mgQMat G V s = ProbabilityTheory.mgQValue G.kernel G.reward G.γ V s := by
  ext a b
  simp [ProbabilityTheory.mgQValue_apply, ZeroSumMarkovGame.kernel_apply G]
/-- `mgValue` coincides with the canonical discounted policy value
`ProbabilityTheory.mgRegPolicyValue` on `Matrix.of g`, `Matrix.of h`. -/
theorem mgValue_eq_mgRegPolicyValue [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) {g : S → A → ℝ} {h : S → B → ℝ}
    (hg : IsMGPolicy g) (hh : IsMGPolicy h) :
    mgValue G τ g h = ProbabilityTheory.mgRegPolicyValue G.kernel G.reward
      negShannonEntropy negShannonEntropy G.γ τ (Matrix.of g) (Matrix.of h) := by
  have hx : ProbabilityTheory.IsStochasticMatrix (Matrix.of g) :=
    ProbabilityTheory.isStochasticMatrix_iff_forall_isProbDist.mpr hg
  have hy : ProbabilityTheory.IsStochasticMatrix (Matrix.of h) :=
    ProbabilityTheory.isStochasticMatrix_iff_forall_isProbDist.mpr hh
  set V := ProbabilityTheory.mgRegPolicyValue G.kernel G.reward negShannonEntropy negShannonEntropy
    G.γ τ (Matrix.of g) (Matrix.of h)
  refine (mgValue_unique G τ hg hh <| funext fun s ↦ ?_).symm
  have hbell := ProbabilityTheory.mgRegPolicyValue_bellman_eq G.isMarkovGameKernel G.reward
    negShannonEntropy negShannonEntropy G.hγ_nonneg G.hγ_lt_one τ hx hy s
  change V s = _ + _ + G.γ * ∑ s', _ * V s' at hbell
  rw [hbell, mgEvalOp, entrRegMatrixPayoff_def, matrixPayoff_def,
    ProbabilityTheory.mgPolicyCost_apply, ProbabilityTheory.mgRegTerm_apply]
  have hgx : Matrix.of g s = g s := rfl
  have hhy : Matrix.of h s = h s := rfl
  rw [hgx, hhy, negShannonEntropy_def, negShannonEntropy_def]
  simp only [Matrix.of_apply, mgQMat_apply, ZeroSumMarkovGame.kernel_apply,
    ProbabilityTheory.mgPolicyTransitionMatrix_apply]
  have hterm : ∑ a : A, ∑ b : B, g s a * (G.reward s a b +
        G.γ * ∑ s' : S, (G.trans s a b s').toReal * V s') * h s b =
      (∑ a : A, ∑ b : B, g s a * h s b * G.reward s a b) + G.γ * ∑ s' : S,
        (∑ a : A, ∑ b : B, g s a * h s b * (G.trans s a b s').toReal) * V s' := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · have hswap1 : ∑ a : A, ∑ b : B, ∑ s' : S,
            g s a * (G.γ * ((G.trans s a b s').toReal * V s')) * h s b =
          ∑ a : A, ∑ s' : S, ∑ b : B,
            g s a * (G.γ * ((G.trans s a b s').toReal * V s')) * h s b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s' _ ↦
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hterm]; ring
/-- **Infinite-horizon discounted series formula** (`Markov.tex` lines 34–37 and
Eq. (6.4)): `mgValue G τ g h s` equals the discounted trajectory sum over `t : ℕ`. -/
theorem mgValue_eq_tsum [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) {g : S → A → ℝ} {h : S → B → ℝ}
    (hg : IsMGPolicy g) (hh : IsMGPolicy h) (s : S) :
    mgValue G τ g h s = ∑' t : ℕ, G.γ ^ t *
      (((ProbabilityTheory.mgPolicyTransitionMatrix G.kernel (Matrix.of g) (Matrix.of h)) ^ t) *ᵥ
        (ProbabilityTheory.mgPolicyCost G.reward (Matrix.of g) (Matrix.of h) +
          τ • ProbabilityTheory.mgRegTerm negShannonEntropy negShannonEntropy
            (Matrix.of g) (Matrix.of h))) s := by
  rw [mgValue_eq_mgRegPolicyValue G τ hg hh]
  exact ProbabilityTheory.mgRegPolicyValue_eq_tsum G.isMarkovGameKernel G.reward
    negShannonEntropy negShannonEntropy G.hγ_nonneg G.hγ_lt_one τ
    (ProbabilityTheory.isStochasticMatrix_iff_forall_isProbDist.mpr hg)
    (ProbabilityTheory.isStochasticMatrix_iff_forall_isProbDist.mpr hh) s
/-- `mgOptValue` coincides with `ProbabilityTheory.mgOptimalValue` for `entrRegMatrixValue`. -/
theorem mgOptValue_eq_mgOptimalValue [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    mgOptValue G τ = ProbabilityTheory.mgOptimalValue G.kernel G.reward G.γ
      (fun M ↦ entrRegMatrixValue M τ) :=
  ProbabilityTheory.eq_mgOptimalValue_of_fixedPt G.isMarkovGameKernel G.reward G.hγ_nonneg
    G.hγ_lt_one (fun M₁ M₂ ↦ entrReg_val_sub_le M₁ M₂ hτ) <| funext fun s ↦ by
      rw [ProbabilityTheory.mgBellmanOp_apply, ← mgQMat_eq_horizon_mgQValue, ← mgOptQ_def]
      exact (mgOptValue_eq G hτ s).symm
/-- `mgFAOptValue` coincides with `ProbabilityTheory.mgOptimalValue` for the FA-projected
stage value `M ↦ entrRegMatrixValue (mgFAProjQ M) τ`. -/
theorem mgFAOptValue_eq_mgOptimalValue {D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [Fintype R₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mgFAOptValue G τ = ProbabilityTheory.mgOptimalValue G.kernel G.reward G.γ
      (fun M ↦ entrRegMatrixValue (mgFAProjQ M) τ) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨.inr (Classical.arbitrary _)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨.inr (Classical.arbitrary _)⟩
  refine ProbabilityTheory.eq_mgOptimalValue_of_fixedPt G.isMarkovGameKernel G.reward G.hγ_nonneg
    G.hγ_lt_one (fun M₁ M₂ ↦ (entrReg_val_sub_le _ _ hτ).trans <| by
      rw [← mgFAProjQ_sub, mgFAProjQ_def]; exact norm_psi_mul_Q_mul_psi_le _) <| funext fun s ↦ ?_
  rw [ProbabilityTheory.mgBellmanOp_apply, ← mgQMat_eq_horizon_mgQValue, ← mgFAOptQ_def]
  exact (mgFAOptValue_eq G hτ s).symm
end CanonicalMarkovGameBridge
end Papers.arxiv_2210_12812
