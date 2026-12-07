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

public import Papers.arxiv_2210_12812.MarkovGamesFAHetCore

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State-Varying Function-Approximation Equilibrium Existence and Canonical Bridge

Formalization of parameterized in-class Nash equilibrium existence and policy-space uniqueness
(`lemma:exist_para_NE_FA`, `Appendix.tex` lines 1779–1784) in the state-varying active-action
linear function-approximation setting (`Appendix.tex` lines 1505–1538), together with the
unregularized `ε`-in-class NE reduction and canonical bridge to `ProbabilityTheory.mgOptimalValue`.

## Main declarations

* `IsFAHetPolicyEpsNashMG`, `IsFAHetPolicyNashMG`, `IsFAHetInClassEpsNashMG`,
  `IsFAHetInClassNashMG`: policy-space and parameterized in-class `ε`-Nash equilibria under
  state-varying active-action decompositions.
* `isFAHetPolicyNashMG_mgFAHetOptPolicy`: exact policy-space in-class NE existence for `τ ≥ 0`.
* `lemma_exist_para_NE_FA_het`: regularized (`τ > 0`) finite-parameter in-class NE existence and
  policy-space uniqueness for state-varying active/redundant splits (including inactive states
  where `D₁ s` or `D₂ s` is empty).
* `isFAHetInClassEpsNashMG_zero_of_l1_close`, `lemma_exist_para_eps_NE_FA_het_zero`:
  unregularized (`τ = 0`) `ε`-in-class NE reduction and existence.
* `mgFAHetOptValue_eq_mgOptimalValue_of_const`: canonical bridge to
  `ProbabilityTheory.mgOptimalValue` when the active/redundant split is state-constant.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Shared private helpers -/

section PrivateHelpers

private lemma mgEvalOp_apply_loc {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (g : S → A → ℝ) (h : S → B → ℝ) (V : S → ℝ) (s : S) :
    mgEvalOp G τ g h V s = entrRegMatrixPayoff (mgQMat G V s) τ (g s) (h s) := rfl

private lemma mgQValue_apply_loc {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (g : S → A → ℝ) (h : S → B → ℝ) (s : S) :
    mgQValue G τ g h s = mgQMat G (mgValue G τ g h) s := rfl

private lemma negEnt_conv_loc {A : Type*} [Fintype A] :
    ConvexOn ℝ {p : A → ℝ | IsProbDist p} negShannonEntropy :=
  isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one

private lemma entrReg_val_sub_le_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q₁ Q₂ : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |entrRegMatrixValue Q₁ τ - entrRegMatrixValue Q₂ τ| ≤ ‖Q₁ - Q₂‖ :=
  abs_regMatrixValue_sub_le hτ Q₁ Q₂ continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv_loc negEnt_conv_loc

private lemma kl_pos_nonneg_loc {C : Type*} [Fintype C] {p q : C → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) (hpos : ∀ x, 0 < q x) : 0 ≤ discreteKLDiv p q :=
  discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one fun _ h0 ↦
    absurd h0 (hpos _).ne'

private lemma entrRegMatrixPayoff_sub_br_left_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) {g : A → ℝ} (hg : IsProbDist g)
    (h : B → ℝ) :
    entrRegMatrixPayoff Q τ g h - entrRegMatrixPayoff Q τ (softmax (fun a ↦ -(Q *ᵥ h) a / τ)) h =
      τ * discreteKLDiv g (softmax (fun a ↦ -(Q *ᵥ h) a / τ)) := by
  have h1 := linear_sub_tau_entropy_sub_softmax hτ (Q *ᵥ h) hg
  simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_mulVec]
  rw [vecInner_comm g, vecInner_comm (softmax _)]; linarith

private lemma entrRegMatrixPayoff_br_right_sub_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty B] (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) (g : A → ℝ) {h : B → ℝ}
    (hh : IsProbDist h) :
    entrRegMatrixPayoff Q τ g (softmax (fun b ↦ (Qᵀ *ᵥ g) b / τ)) - entrRegMatrixPayoff Q τ g h =
      τ * discreteKLDiv h (softmax (fun b ↦ (Qᵀ *ᵥ g) b / τ)) := by
  have h1 := linear_sub_tau_entropy_sub_softmax hτ (-(Qᵀ *ᵥ g)) hh
  have hvn : ∀ q : B → ℝ, vecInner (-(Qᵀ *ᵥ g)) q = -vecInner (Qᵀ *ᵥ g) q := fun _ ↦ by
    simp [vecInner_apply, Finset.sum_neg_distrib]
  rw [show (fun b ↦ -(-(Qᵀ *ᵥ g)) b / τ) = fun b ↦ (Qᵀ *ᵥ g) b / τ by ext; simp,
    hvn h, hvn (softmax _)] at h1
  simp only [entrRegMatrixPayoff_def, matrixPayoff_eq_vecInner_transpose_mulVec]; linarith

private lemma l1NormVec_convex_sub_le_loc {A : Type*} [Fintype A] {p u : A → ℝ}
    (hp : IsProbDist p) (hu : IsProbDist u) {δ : ℝ} (hδ : 0 ≤ δ) :
    l1NormVec (((1 - δ) • p + δ • u) - p) ≤ 2 * δ := by
  rw [show ((1 - δ) • p + δ • u) - p = δ • (u + -p) by ext; simp; ring,
    l1NormVec_smul, abs_of_nonneg hδ]
  exact (mul_le_mul_of_nonneg_left (l1NormVec_add_le _ _) hδ).trans_eq (by
    rw [l1NormVec_neg, l1NormVec_of_isProbDist hu, l1NormVec_of_isProbDist hp]; ring)

private lemma mix_uniform_pos_loc {A : Type*} [Fintype A] [Nonempty A] {p : A → ℝ}
    (hp : IsProbDist p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a : A) :
    0 < ((1 - δ) • p + δ • fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) a := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hp.nonneg a, mul_pos hδ0 (inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := A))))]

private lemma eps_mix_delta_loc {γ ε : ℝ} (hγ : γ < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 6 * δ / (1 - γ) ^ 2 ≤ ε :=
  ⟨min (1 / 2) (ε * (1 - γ) ^ 2 / 6), lt_min (by norm_num) (by have := sub_pos.mpr hγ; positivity),
    (min_le_left _ _).trans (by norm_num), (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hγ))).mpr
      (by linarith [min_le_right (1 / 2 : ℝ) (ε * (1 - γ) ^ 2 / 6)])⟩

private lemma isUnit_det_of_imp_loc {D : Type*} [Fintype D] [DecidableEq D]
    (M : Matrix D D ℝ) (hM : Nonempty D → IsUnit M.det) : IsUnit M.det := by
  by_cases h : Nonempty D
  · exact hM h
  · have : IsEmpty D := not_nonempty_iff.mp h
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private lemma mgFAHet_ne_unique_aux {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 < τ)
    {g : S → A → ℝ} {h : S → B → ℝ} (hg : IsMGPolicy g) (hh : IsMGPolicy h)
    (P : S → Matrix A B ℝ → Matrix A B ℝ) (VStar : S → ℝ)
    (huniqV : ∀ V, (fun s ↦ entrRegMatrixValue (P s (mgQMat G V s)) τ) = V → V = VStar) :
    let Q := mgQValue G τ g h
    let g_br : S → A → ℝ := fun t ↦ softmax (fun a ↦ -(P t (Q t) *ᵥ h t) a / τ)
    let h_br : S → B → ℝ := fun t ↦ softmax (fun b ↦ ((P t (Q t))ᵀ *ᵥ g t) b / τ)
    (∀ s, entrRegMatrixPayoff (Q s) τ (g s) (h s) =
      entrRegMatrixPayoff (P s (Q s)) τ (g s) (h s)) →
    (∀ s, entrRegMatrixPayoff (Q s) τ (g_br s) (h s) =
      entrRegMatrixPayoff (P s (Q s)) τ (g_br s) (h s)) →
    (∀ s, entrRegMatrixPayoff (Q s) τ (g s) (h_br s) =
      entrRegMatrixPayoff (P s (Q s)) τ (g s) (h_br s)) →
    (∀ s, mgValue G τ g h s ≤ mgValue G τ g_br h s) →
    (∀ s, mgValue G τ g h_br s ≤ mgValue G τ g h s) →
    ∀ s, g s = (entrRegMatrixSaddle (P s (mgQMat G VStar s)) τ).1 ∧
      h s = (entrRegMatrixSaddle (P s (mgQMat G VStar s)) τ).2 := by
  intro Q g_br h_br hpay hpay_l hpay_r hge hle s
  have hg_br : IsMGPolicy g_br := fun _ ↦ isProbDist_softmax _
  have hh_br : IsMGPolicy h_br := fun _ ↦ isProbDist_softmax _
  have hgap_l : ∀ t, mgValue G τ g h t - mgEvalOp G τ g_br h (mgValue G τ g h) t =
      τ * discreteKLDiv (g t) (g_br t) := fun t ↦ by
    rw [mgEvalOp_apply_loc, mgValue_eq G τ hg hh t, hpay t,
      show mgQMat G (mgValue G τ g h) t = Q t from (mgQValue_apply_loc G τ g h t).symm, hpay_l t]
    exact entrRegMatrixPayoff_sub_br_left_loc _ hτ (hg t) _
  have hgap_r : ∀ t, mgEvalOp G τ g h_br (mgValue G τ g h) t - mgValue G τ g h t =
      τ * discreteKLDiv (h t) (h_br t) := fun t ↦ by
    rw [mgEvalOp_apply_loc, mgValue_eq G τ hg hh t, hpay t,
      show mgQMat G (mgValue G τ g h) t = Q t from (mgQValue_apply_loc G τ g h t).symm, hpay_r t]
    exact entrRegMatrixPayoff_br_right_sub_loc _ hτ _ (hh t)
  have hg_eq : ∀ t, g t = g_br t := fun t ↦ by
    have hv : mgValue G τ g_br h = mgValue G τ g h := funext fun u ↦ le_antisymm
      (mgValue_le_of_mgEvalOp_le G τ hg_br hh (fun v ↦ by
        have hkl := kl_pos_nonneg_loc (hg v) (hg_br v) (softmax_pos _)
        linarith [hgap_l v, mul_nonneg hτ.le hkl]) u)
      (hge u)
    have hev : mgEvalOp G τ g_br h (mgValue G τ g h) t = mgValue G τ g h t := by
      rw [mgEvalOp_apply_loc, ← hv, ← mgQValue_apply_loc]
      exact (mgValue_eq G τ hg_br hh t).symm
    exact (discreteKLDiv_eq_zero_iff (hg t) (hg_br t) (softmax_pos _)).mp
      ((mul_eq_zero.mp (by linarith [hgap_l t])).resolve_left hτ.ne')
  have hh_eq : ∀ t, h t = h_br t := fun t ↦ by
    have hv : mgValue G τ g h_br = mgValue G τ g h := funext fun u ↦ le_antisymm (hle u) <|
      le_mgValue_of_le_mgEvalOp G τ hg hh_br (fun v ↦ by
        have hkl := kl_pos_nonneg_loc (hh v) (hh_br v) (softmax_pos _)
        linarith [hgap_r v, mul_nonneg hτ.le hkl]) u
    have hev : mgEvalOp G τ g h_br (mgValue G τ g h) t = mgValue G τ g h t := by
      rw [mgEvalOp_apply_loc, ← hv, ← mgQValue_apply_loc]
      exact (mgValue_eq G τ hg hh_br t).symm
    exact (discreteKLDiv_eq_zero_iff (hh t) (hh_br t) (softmax_pos _)).mp
      ((mul_eq_zero.mp (by linarith [hgap_r t])).resolve_left hτ.ne')
  have hsaddle : ∀ t, IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff negShannonEntropy negShannonEntropy τ (P t (Q t))) (g t) (h t) := fun t ↦
    entrRegMatrixPayoff_eq_regMatrixPayoff (P t (Q t)) τ ▸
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
    (hg s) (hh s) ((show P s (Q s) = P s (mgQMat G VStar s) by
      rw [show Q s = mgQMat G (mgValue G τ g h) s from mgQValue_apply_loc G τ g h s,
        hV_opt]) ▸ hsaddle s)
  exact ⟨(congrArg Prod.fst hu).symm, (congrArg Prod.snd hu).symm⟩

end PrivateHelpers

/-! ### 2. State-varying FA equilibria and existence (`lemma:exist_para_NE_FA`) -/

section StateVaryingFAMGEquilibrium

variable {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
variable [Fintype S] [Fintype A] [Fintype B]
variable [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
variable [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]

/-- Policy-space `ε`-in-class NE over `tildeDeltaHet (e₁ s) × tildeDeltaHet (e₂ s)`. -/
@[expose] def IsFAHetPolicyEpsNashMG (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) (τ ε : ℝ)
    (gTilde : S → A → ℝ) (hTilde : S → B → ℝ) : Prop :=
  IsFAHetMGPolicy e₁ gTilde ∧ IsFAHetMGPolicy e₂ hTilde ∧ ∀ s : S,
    (∀ h : S → B → ℝ, IsFAHetMGPolicy e₂ h →
      mgValue G τ gTilde h s - ε ≤ mgValue G τ gTilde hTilde s) ∧
    (∀ g : S → A → ℝ, IsFAHetMGPolicy e₁ g →
      mgValue G τ gTilde hTilde s ≤ mgValue G τ g hTilde s + ε)

omit [∀ s, DecidableEq (D₁ s)] [∀ s, DecidableEq (D₂ s)] in
/-- Characterization of `IsFAHetPolicyEpsNashMG`. -/
theorem isFAHetPolicyEpsNashMG_iff (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) (τ ε : ℝ)
    (gTilde : S → A → ℝ) (hTilde : S → B → ℝ) :
    IsFAHetPolicyEpsNashMG e₁ e₂ G τ ε gTilde hTilde ↔
      IsFAHetMGPolicy e₁ gTilde ∧ IsFAHetMGPolicy e₂ hTilde ∧ ∀ s : S,
        (∀ h : S → B → ℝ, IsFAHetMGPolicy e₂ h →
          mgValue G τ gTilde h s - ε ≤ mgValue G τ gTilde hTilde s) ∧
        (∀ g : S → A → ℝ, IsFAHetMGPolicy e₁ g →
          mgValue G τ gTilde hTilde s ≤ mgValue G τ g hTilde s + ε) := by
  exact (Iff.rfl : IsFAHetPolicyEpsNashMG e₁ e₂ G τ ε gTilde hTilde ↔ _)

/-- Exact (`ε = 0`) policy-space in-class NE over `tildeDeltaHet (e₁ s) × tildeDeltaHet (e₂ s)`. -/
abbrev IsFAHetPolicyNashMG (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) :=
  IsFAHetPolicyEpsNashMG e₁ e₂ G τ 0

/-- Parameterized `ε`-in-class NE under state-varying active-action log-linear FA
(`Appendix.tex` lines 1528–1538, Definition 6.1). -/
@[expose] def IsFAHetInClassEpsNashMG (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ ε : ℝ)
    (θTilde : ∀ s, D₁ s → ℝ) (νTilde : ∀ s, D₂ s → ℝ) : Prop :=
  ∀ s : S,
    (∀ ν : ∀ s', D₂ s' → ℝ,
      mgValue G τ (hetPolicyG e₁ M₁ θTilde) (hetPolicyH e₂ M₂ ν) s - ε ≤
        mgValue G τ (hetPolicyG e₁ M₁ θTilde) (hetPolicyH e₂ M₂ νTilde) s) ∧
    (∀ θ : ∀ s', D₁ s' → ℝ,
      mgValue G τ (hetPolicyG e₁ M₁ θTilde) (hetPolicyH e₂ M₂ νTilde) s ≤
        mgValue G τ (hetPolicyG e₁ M₁ θ) (hetPolicyH e₂ M₂ νTilde) s + ε)

omit [∀ s, DecidableEq (D₁ s)] [∀ s, DecidableEq (D₂ s)] in
/-- Characterization of `IsFAHetInClassEpsNashMG`. -/
theorem isFAHetInClassEpsNashMG_iff (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ ε : ℝ)
    (θTilde : ∀ s, D₁ s → ℝ) (νTilde : ∀ s, D₂ s → ℝ) :
    IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G τ ε θTilde νTilde ↔
      ∀ s : S,
        (∀ ν : ∀ s', D₂ s' → ℝ,
          mgValue G τ (hetPolicyG e₁ M₁ θTilde) (hetPolicyH e₂ M₂ ν) s - ε ≤
            mgValue G τ (hetPolicyG e₁ M₁ θTilde) (hetPolicyH e₂ M₂ νTilde) s) ∧
        (∀ θ : ∀ s', D₁ s' → ℝ,
          mgValue G τ (hetPolicyG e₁ M₁ θTilde) (hetPolicyH e₂ M₂ νTilde) s ≤
            mgValue G τ (hetPolicyG e₁ M₁ θ) (hetPolicyH e₂ M₂ νTilde) s + ε) := by
  exact (Iff.rfl : IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G τ ε θTilde νTilde ↔ _)

/-- Exact (`ε = 0`) parameterized in-class NE under state-varying linear FA. -/
abbrev IsFAHetInClassNashMG (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) :=
  IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G τ 0

section EquilibriumExistence
variable [Nonempty A] [Nonempty B]

/-- For every `τ ≥ 0`, `(mgFAHetOptPolicyG, mgFAHetOptPolicyH)` is an exact policy-space
in-class NE. -/
theorem isFAHetPolicyNashMG_mgFAHetOptPolicy (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFAHetPolicyNashMG e₁ e₂ G τ (mgFAHetOptPolicyG e₁ e₂ G τ) (mgFAHetOptPolicyH e₁ e₂ G τ) := by
  obtain ⟨hgFA, hhFA⟩ := isFAHetMGPolicy_mgFAHetOptPolicy e₁ e₂ G hτ
  have hsd := fun s' ↦ hetFAProjQ_saddle_on_tildeDelta (e₁ s') (e₂ s') (mgFAHetOptQ e₁ e₂ G τ s') hτ
  refine ⟨hgFA, hhFA, fun s ↦ ⟨fun h hh ↦ by
      rw [sub_zero, mgValue_mgFAHetOptPolicy_eq e₁ e₂ G hτ]
      exact mgValue_le_of_mgEvalOp_le G τ (isMGPolicy_of_isFAHetMGPolicy hgFA)
        (isMGPolicy_of_isFAHetMGPolicy hh) (V := mgFAHetOptValue e₁ e₂ G τ) (fun s' ↦ by
          rw [mgEvalOp_apply_loc, mgFAHetOptValue_eq e₁ e₂ G hτ s', ← (hsd s').2.2]
          exact (hsd s').2.1 _ (hgFA s') _ (hh s')) s,
    fun g hg ↦ by
      rw [add_zero, mgValue_mgFAHetOptPolicy_eq e₁ e₂ G hτ]
      exact le_mgValue_of_le_mgEvalOp G τ (isMGPolicy_of_isFAHetMGPolicy hg)
        (isMGPolicy_of_isFAHetMGPolicy hhFA) (V := mgFAHetOptValue e₁ e₂ G τ) (fun s' ↦ by
          rw [mgEvalOp_apply_loc, mgFAHetOptValue_eq e₁ e₂ G hτ s', ← (hsd s').2.2]
          exact (hsd s').2.1 _ (hg s') _ (hhFA s')) s⟩⟩

/-- **Lemma `lemma:exist_para_NE_FA` (`Appendix.tex` lines 1779–1784), state-varying active-action
form**: for `τ > 0` and invertible active feature blocks `M₁ s`, `M₂ s`, `(mgFAHetOptTheta,
mgFAHetOptNu)` is an exact finite-parameter in-class NE realizing `(mgFAHetOptPolicyG,
mgFAHetOptPolicyH)`, and every in-class NE `(θ, ν)` induces the exact same unique policies. -/
theorem lemma_exist_para_NE_FA_het (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    {M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ} {M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ}
    (hM₁ : ∀ s, Nonempty (D₁ s) → IsUnit (M₁ s).det)
    (hM₂ : ∀ s, Nonempty (D₂ s) → IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 < τ) :
    IsFAHetInClassNashMG e₁ e₂ M₁ M₂ G τ
        (mgFAHetOptTheta e₁ e₂ M₁ G τ) (mgFAHetOptNu e₁ e₂ M₂ G τ) ∧
      (∀ s, hetPolicyG e₁ M₁ (mgFAHetOptTheta e₁ e₂ M₁ G τ) s = mgFAHetOptPolicyG e₁ e₂ G τ s ∧
        hetPolicyH e₂ M₂ (mgFAHetOptNu e₁ e₂ M₂ G τ) s = mgFAHetOptPolicyH e₁ e₂ G τ s) ∧
      (∀ (θ : ∀ s, D₁ s → ℝ) (ν : ∀ s, D₂ s → ℝ),
        IsFAHetInClassNashMG e₁ e₂ M₁ M₂ G τ θ ν →
        ∀ s, hetPolicyG e₁ M₁ θ s = mgFAHetOptPolicyG e₁ e₂ G τ s ∧
          hetPolicyH e₂ M₂ ν s = mgFAHetOptPolicyH e₁ e₂ G τ s) := by
  have hreal : ∀ s,
      hetPolicyG e₁ M₁ (mgFAHetOptTheta e₁ e₂ M₁ G τ) s = mgFAHetOptPolicyG e₁ e₂ G τ s ∧
      hetPolicyH e₂ M₂ (mgFAHetOptNu e₁ e₂ M₂ G τ) s = mgFAHetOptPolicyH e₁ e₂ G τ s := fun s ↦ by
    have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
    have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
    have hlim := logLinearPolicy_onpgFALimit_eq_gen (R₁ := R₁ s) (R₂ := R₂ s)
      (isUnit_det_of_imp_loc (M₁ s) (hM₁ s)) (isUnit_det_of_imp_loc (M₂ s) (hM₂ s))
      (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) hτ
    obtain ⟨hs1, hs2, _, _⟩ := mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ s
    rw [hetPolicyG_def, hetPolicyH_def, mgFAHetOptTheta_def, mgFAHetOptNu_def, hs2, hs1]
    exact ⟨by rw [hlim.1, ← hs1, unsplitVec_splitVec],
      by rw [hlim.2.1, ← hs2, unsplitVec_splitVec]⟩
  have hpolNE := isFAHetPolicyNashMG_mgFAHetOptPolicy e₁ e₂ G hτ.le
  refine ⟨fun s ↦ ⟨fun ν ↦ by
      simp only [funext fun t ↦ (hreal t).1, funext fun t ↦ (hreal t).2, sub_zero]
      simpa only [sub_zero] using (hpolNE.2.2 s).1 (hetPolicyH e₂ M₂ ν)
        (fun t ↦ hetPolicyH_mem_tildeDeltaHet e₂ M₂ ν t),
    fun θ ↦ by
      simp only [funext fun t ↦ (hreal t).1, funext fun t ↦ (hreal t).2, add_zero]
      simpa only [add_zero] using (hpolNE.2.2 s).2 (hetPolicyG e₁ M₁ θ)
        (fun t ↦ hetPolicyG_mem_tildeDeltaHet e₁ M₁ θ t)⟩, hreal, fun θ ν hne ↦ ?_⟩
  set g := hetPolicyG e₁ M₁ θ
  set h := hetPolicyH e₂ M₂ ν
  have hgFA : IsFAHetMGPolicy e₁ g := fun s ↦ hetPolicyG_mem_tildeDeltaHet e₁ M₁ θ s
  have hhFA : IsFAHetMGPolicy e₂ h := fun s ↦ hetPolicyH_mem_tildeDeltaHet e₂ M₂ ν s
  let Q := mgQValue G τ g h
  let Qp : S → Matrix A B ℝ := fun s ↦ hetFAProjQ (e₁ s) (e₂ s) (Q s)
  let h_br : S → B → ℝ := fun s ↦ softmax (fun b ↦ ((Qp s)ᵀ *ᵥ g s) b / τ)
  let g_br : S → A → ℝ := fun s ↦ softmax (fun a ↦ -(Qp s *ᵥ h s) a / τ)
  have hh_mem : ∀ s, splitVec (e₂ s) (h_br s) ∈ tildeDeltaPos (D₂ s) (R₂ s) := fun s ↦ by
    have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
    have hsm : splitVec (e₂ s) (h_br s) =
        softmax (fun y ↦ ((splitMat (e₁ s) (e₂ s) (Qp s))ᵀ *ᵥ splitVec (e₁ s) (g s)) y / τ) := by
      dsimp only [h_br]
      rw [splitVec_softmax, splitMat_transpose_mulVec_splitVec]
      rfl
    rw [hsm]
    refine ⟨⟨isProbDist_softmax _, fun r₁ r₂ ↦ ?_⟩, softmax_pos _⟩
    have : Nonempty (R₂ s) := ⟨r₁⟩
    rw [softmax_apply, softmax_apply]
    simp only [Qp, splitMat_hetFAProjQ, mgFAProjQ_def, Matrix.transpose_mul, psiMatrix_transpose,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, psiMatrix_mulVec_inr]
  have hg_mem : ∀ s, splitVec (e₁ s) (g_br s) ∈ tildeDeltaPos (D₁ s) (R₁ s) := fun s ↦ by
    have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
    have hsm : splitVec (e₁ s) (g_br s) =
        softmax (fun x ↦ -(splitMat (e₁ s) (e₂ s) (Qp s) *ᵥ splitVec (e₂ s) (h s)) x / τ) := by
      dsimp only [g_br]
      rw [splitVec_softmax, splitMat_mulVec_splitVec]
      rfl
    rw [hsm]
    refine ⟨⟨isProbDist_softmax _, fun r₁ r₂ ↦ ?_⟩, softmax_pos _⟩
    have : Nonempty (R₁ s) := ⟨r₁⟩
    rw [softmax_apply, softmax_apply]
    simp only [Qp, splitMat_hetFAProjQ, mgFAProjQ_def, psiMatrix_transpose,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, psiMatrix_mulVec_inr]
  choose ν_br hν_br using fun s ↦ by
    have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
    exact (lemma_char_func_approx_range_gen (R := R₂ s)
      (isUnit_det_of_imp_loc (M₂ s) (hM₂ s))).symm.subset (hh_mem s)
  choose θ_br hθ_br using fun s ↦ by
    have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
    exact (lemma_char_func_approx_range_gen (R := R₁ s)
      (isUnit_det_of_imp_loc (M₁ s) (hM₁ s))).symm.subset (hg_mem s)
  have hν_pol : hetPolicyH e₂ M₂ ν_br = h_br := funext fun s ↦ by
    rw [hetPolicyH_def, hν_br s, unsplitVec_splitVec]
  have hθ_pol : hetPolicyG e₁ M₁ θ_br = g_br := funext fun s ↦ by
    rw [hetPolicyG_def, hθ_br s, unsplitVec_splitVec]
  intro s
  rw [(mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ s).2.2.1,
    (mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ s).2.2.2]
  exact mgFAHet_ne_unique_aux G hτ (isMGPolicy_of_isFAHetMGPolicy hgFA)
    (isMGPolicy_of_isFAHetMGPolicy hhFA) (fun t ↦ hetFAProjQ (e₁ t) (e₂ t))
    (mgFAHetOptValue e₁ e₂ G τ) (fun _ ↦ mgFAHetOptValue_unique e₁ e₂ G hτ.le)
    (fun t ↦ (entrRegMatrixPayoff_hetFAProjQ_eq (e₁ t) (e₂ t) (Q t) τ (hgFA t) (hhFA t)).symm)
    (fun t ↦ (entrRegMatrixPayoff_hetFAProjQ_eq (e₁ t) (e₂ t) (Q t) τ
      ((mem_tildeDeltaHet_iff _ _).mpr (hg_mem t).1) (hhFA t)).symm)
    (fun t ↦ (entrRegMatrixPayoff_hetFAProjQ_eq (e₁ t) (e₂ t) (Q t) τ
      (hgFA t) ((mem_tildeDeltaHet_iff _ _).mpr (hh_mem t).1)).symm)
    (fun t ↦ by simpa only [add_zero, hθ_pol] using (hne t).2 θ_br)
    (fun t ↦ by simpa only [sub_zero, hν_pol] using (hne t).1 ν_br) s

/-- Turns `ℓ¹`-closeness to `(mgFAHetOptPolicyG, mgFAHetOptPolicyH)` into an unregularized
state-varying `ε`-in-class NE (`IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G 0 ε θ ν`). -/
theorem isFAHetInClassEpsNashMG_zero_of_l1_close (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) {M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ}
    {M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ} (G : ZeroSumMarkovGame S A B)
    {τ ε δ₁ δ₂ : ℝ} (hτ : 0 ≤ τ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (θ : ∀ s, D₁ s → ℝ) (ν : ∀ s, D₂ s → ℝ)
    (hθ : ∀ s, l1NormVec (hetPolicyG e₁ M₁ θ s - mgFAHetOptPolicyG e₁ e₂ G τ s) ≤ δ₁)
    (hν : ∀ s, l1NormVec (hetPolicyH e₂ M₂ ν s - mgFAHetOptPolicyH e₁ e₂ G τ s) ≤ δ₂)
    (hε₁ : (2 * δ₁ + δ₂) / (1 - G.γ) ^ 2 +
      τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) ≤ ε)
    (hε₂ : (δ₁ + 2 * δ₂) / (1 - G.γ) ^ 2 +
      τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) ≤ ε) :
    IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G 0 ε θ ν := by
  obtain ⟨hgFA, hhFA, hne⟩ := isFAHetPolicyNashMG_mgFAHetOptPolicy e₁ e₂ G hτ
  let h1 := fun (θ' : ∀ s, D₁ s → ℝ) t ↦ hetPolicyG_mem_tildeDeltaHet e₁ M₁ θ' t
  let h2 := fun (ν' : ∀ s, D₂ s → ℝ) t ↦ hetPolicyH_mem_tildeDeltaHet e₂ M₂ ν' t
  let m1 := fun θ' ↦ isMGPolicy_of_isFAHetMGPolicy (h1 θ')
  let m2 := fun ν' ↦ isMGPolicy_of_isFAHetMGPolicy (h2 ν')
  exact fun s ↦ ⟨fun ν' ↦ by linarith [(mgValue_zero_exploitability_of_saddle_close G hτ (m1 θ)
      (isMGPolicy_of_isFAHetMGPolicy hgFA) (m1 θ) (m2 ν) (isMGPolicy_of_isFAHetMGPolicy hhFA)
      (m2 ν') hδ₁ hδ₂ hθ hν s (by simpa using (hne s).1 _ (h2 ν'))
      (by simpa using (hne s).2 _ (h1 θ))).1],
    fun θ' ↦ by linarith [(mgValue_zero_exploitability_of_saddle_close G hτ (m1 θ)
      (isMGPolicy_of_isFAHetMGPolicy hgFA) (m1 θ') (m2 ν) (isMGPolicy_of_isFAHetMGPolicy hhFA)
      (m2 ν) hδ₁ hδ₂ hθ hν s (by simpa using (hne s).1 _ (h2 ν))
      (by simpa using (hne s).2 _ (h1 θ'))).2]⟩

/-- **Unregularized (`τ = 0`) finite-parameter `ε`-in-class NE existence under state-varying
linear FA** (boundary case of `lemma:exist_para_NE_FA`). -/
theorem lemma_exist_para_eps_NE_FA_het_zero (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) {M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ}
    {M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ}
    (hM₁ : ∀ s, Nonempty (D₁ s) → IsUnit (M₁ s).det)
    (hM₂ : ∀ s, Nonempty (D₂ s) → IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S A B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ : ∀ s, D₁ s → ℝ) (ν : ∀ s, D₂ s → ℝ),
      IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G 0 ε θ ν := by
  obtain ⟨δ, hδ0, hδ1, h6δ⟩ := eps_mix_delta_loc G.hγ_lt_one hε
  obtain ⟨hgFA, hhFA⟩ := isFAHetMGPolicy_mgFAHetOptPolicy e₁ e₂ G le_rfl
  choose θ hθ using fun s ↦ by
    have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
    have hu : (fun _ : D₁ s ⊕ R₁ s ↦ (Fintype.card (D₁ s ⊕ R₁ s) : ℝ)⁻¹) ∈
        tildeDelta (D₁ s) (R₁ s) :=
      ⟨GameTheory.isProbDist_uniform, fun _ _ ↦ rfl⟩
    exact (lemma_char_func_approx_range_gen (R := R₁ s)
      (isUnit_det_of_imp_loc (M₁ s) (hM₁ s))).symm.subset
      ⟨convex_tildeDelta ((mem_tildeDeltaHet_iff _ _).mp (hgFA s)) hu (by linarith) hδ0.le
        (by ring), mix_uniform_pos_loc ((mem_tildeDeltaHet_iff _ _).mp (hgFA s)).1 hδ0 hδ1⟩
  choose ν hν using fun s ↦ by
    have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
    have hu : (fun _ : D₂ s ⊕ R₂ s ↦ (Fintype.card (D₂ s ⊕ R₂ s) : ℝ)⁻¹) ∈
        tildeDelta (D₂ s) (R₂ s) :=
      ⟨GameTheory.isProbDist_uniform, fun _ _ ↦ rfl⟩
    exact (lemma_char_func_approx_range_gen (R := R₂ s)
      (isUnit_det_of_imp_loc (M₂ s) (hM₂ s))).symm.subset
      ⟨convex_tildeDelta ((mem_tildeDeltaHet_iff _ _).mp (hhFA s)) hu (by linarith) hδ0.le
        (by ring), mix_uniform_pos_loc ((mem_tildeDeltaHet_iff _ _).mp (hhFA s)).1 hδ0 hδ1⟩
  refine ⟨θ, ν, isFAHetInClassEpsNashMG_zero_of_l1_close e₁ e₂ G (τ := 0) (ε := ε)
    (δ₁ := 2 * δ) (δ₂ := 2 * δ) le_rfl (by linarith) (by linarith) θ ν (fun s ↦ ?_) (fun s ↦ ?_)
    (by convert h6δ using 1; ring) (by convert h6δ using 1; ring)⟩
  · have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
    rw [← l1NormVec_splitVec (e₁ s), splitVec_sub, splitVec_hetPolicyG, hθ s]
    exact l1NormVec_convex_sub_le_loc ((mem_tildeDeltaHet_iff _ _).mp (hgFA s)).1
      GameTheory.isProbDist_uniform hδ0.le
  · have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
    rw [← l1NormVec_splitVec (e₂ s), splitVec_sub, splitVec_hetPolicyH, hν s]
    exact l1NormVec_convex_sub_le_loc ((mem_tildeDeltaHet_iff _ _).mp (hhFA s)).1
      GameTheory.isProbDist_uniform hδ0.le

end EquilibriumExistence

end StateVaryingFAMGEquilibrium

/-! ### 3. Canonical bridge to `ProbabilityTheory.mgOptimalValue` -/

section CanonicalBridge

/-- Canonical bridge: when the active/redundant decomposition is state-independent,
`mgFAHetOptValue` coincides with `ProbabilityTheory.mgOptimalValue` on `hetFAProjQ`. -/
theorem mgFAHetOptValue_eq_mgOptimalValue_of_const {S A B D₁₀ R₁₀ D₂₀ R₂₀ : Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype D₁₀] [Fintype R₁₀] [DecidableEq D₁₀]
    [Fintype D₂₀] [Fintype R₂₀] [DecidableEq D₂₀]
    (e₁₀ : A ≃ D₁₀ ⊕ R₁₀) (e₂₀ : B ≃ D₂₀ ⊕ R₂₀)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    mgFAHetOptValue (fun _ ↦ e₁₀) (fun _ ↦ e₂₀) G τ =
      ProbabilityTheory.mgOptimalValue G.kernel G.reward G.γ
        (fun M ↦ entrRegMatrixValue (hetFAProjQ e₁₀ e₂₀ M) τ) := by
  refine ProbabilityTheory.eq_mgOptimalValue_of_fixedPt G.isMarkovGameKernel G.reward G.hγ_nonneg
    G.hγ_lt_one (fun M₁ M₂ ↦ (entrReg_val_sub_le_loc _ _ hτ).trans <| by
      rw [← hetFAProjQ_sub]; exact norm_hetFAProjQ_le e₁₀ e₂₀ _) <| funext fun s ↦ ?_
  rw [ProbabilityTheory.mgBellmanOp_apply, ← mgQMat_eq_horizon_mgQValue, ← mgFAHetOptQ_def]
  exact (mgFAHetOptValue_eq (fun _ ↦ e₁₀) (fun _ ↦ e₂₀) G hτ s).symm

end CanonicalBridge

end Papers.arxiv_2210_12812
