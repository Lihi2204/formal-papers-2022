module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v1, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesFAHetConv

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Tabular Recovery for Algorithm 7 and Joint Non-Vacuity Witness

Formalization of the remark in `Appendix.tex` lines 1578–1580 showing that specializing
`thm_Markov_game_convergence_func` and `cor_MG_relation_unreg_func` to `Φ_s = I`
(`R₁ s = R₂ s = Empty`, `M₁ s = M₂ s = 1`) recovers the tabular Markov-game convergence and
unregularized `ε`-Nash guarantees for `tabMGONPGIter`, together with a concrete non-vacuous
intended-domain witness mixing an active state (with non-identity feature blocks) and an inactive
state (`dCount 1 = 0`).

## Main declarations

* `leftInvBlock_mul_pTilde_mulVec_empty`, `matrixFrobSq_leftInvBlock_mul_pTilde_empty`: identity
  specializations when `R = Empty` and `M = 1`.
* `onpgFAIter_empty_eq_onpgIter`: exact equality between Algorithm 2 (`onpgFAIter`) and tabular
  Algorithm 1 (`onpgIter`) when `R₁ = R₂ = Empty` and `M₁ = M₂ = 1`.
* `thm_Markov_game_convergence_func_tabular`, `cor_MG_relation_unreg_func_tabular`: exact
  tabular recovery from `thm_Markov_game_convergence_func` and `cor_MG_relation_unreg_func`.
* `nonvacuous_markov_game_fa_conv`: joint intended-domain witness combining an active state with
  non-identity feature blocks and an inactive state where both active action sets are empty.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff l2Dist l2Dist_nonneg)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Shared private helpers -/

section PrivateHelpers

private lemma onpgFAIter_succ_loc {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [Fintype R₁]
    [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (t : ℕ) :
    onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1) =
      onpgFAStep (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ
        (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ t) := rfl

private lemma onpgFAStep_eq_loc {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [Fintype R₁]
    [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (s : ONPGState D₁ D₂) :
    onpgFAStep (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ s =
      let A₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q
      let A₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ
      let θBar' : D₁ → ℝ :=
        (1 - η * τ) • s.θ - η • (A₁ *ᵥ logLinearPolicy (R := R₂) M₂ s.νBar)
      let νBar' : D₂ → ℝ :=
        (1 - η * τ) • s.ν + η • (A₂ *ᵥ logLinearPolicy (R := R₁) M₁ s.θBar)
      let θ' : D₁ → ℝ := (1 - η * τ) • s.θ - η • (A₁ *ᵥ logLinearPolicy (R := R₂) M₂ νBar')
      let ν' : D₂ → ℝ := (1 - η * τ) • s.ν + η • (A₂ *ᵥ logLinearPolicy (R := R₁) M₁ θBar')
      ⟨θ', θBar', ν', νBar'⟩ := rfl

private lemma onpgStep_eq_loc {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) (η τ : ℝ) (s : ONPGState A B) :
    onpgStep Q η τ s =
      let θBar' : A → ℝ := (1 - η * τ) • s.θ - η • (Q *ᵥ softmax s.νBar)
      let νBar' : B → ℝ := (1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax s.θBar)
      let θ' : A → ℝ := (1 - η * τ) • s.θ - η • (Q *ᵥ softmax νBar')
      let ν' : B → ℝ := (1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax θBar')
      ⟨θ', θBar', ν', νBar'⟩ := rfl

private lemma tabMGONPGIter_succ_loc {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) :
    tabMGONPGIter G τ η T_inner (t + 1) =
      tabMGONPGStep G τ η T_inner (tabMGONPGIter G τ η T_inner t) := rfl

private lemma tabMGONPGStep_eq_loc {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ) (st : TabMGONPGState S A B) :
    tabMGONPGStep G τ η T_inner st =
      let θ' : S → A → ℝ := fun s ↦ (onpgIter (st.Q s) η τ 0 0 T_inner).θ
      let ν' : S → B → ℝ := fun s ↦ (onpgIter (st.Q s) η τ 0 0 T_inner).ν
      let V' : S → ℝ :=
        fun s ↦ entrRegMatrixPayoff (st.Q s) τ (softmax (θ' s)) (softmax (ν' s))
      ⟨mgQMat G V', θ', ν', V'⟩ := rfl

private lemma logLinearPolicy_empty_red_inl {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D]
    [IsEmpty R] (θ : D → ℝ) (i : D) :
    logLinearPolicy (R := R) (1 : Matrix D D ℝ) θ (Sum.inl i) = softmax θ i := by
  rw [logLinearPolicy_def, softmax_apply, softmax_apply]
  have hlin : ∀ j : D, ((featureMatrix (R := R) (1 : Matrix D D ℝ))ᵀ *ᵥ θ) (Sum.inl j) = θ j :=
    fun j ↦ by simp
  rw [hlin i]
  congr 1
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hlin j]

private lemma pTildeMatrix_inl_inl_loc {D R : Type*} [Fintype R] [DecidableEq D] (i j : D) :
    pTildeMatrix D R (.inl i) (.inl j) = if i = j then 1 else 0 := rfl

private lemma pTildeMatrix_inl_inr_loc {D R : Type*} [Fintype R] [DecidableEq D] (i : D) (r : R) :
    pTildeMatrix D R (.inl i) (.inr r) = -(Fintype.card R : ℝ)⁻¹ := rfl

private lemma leftInvBlock_inl_loc {D R : Type*} [Fintype D] [DecidableEq D] (M : Matrix D D ℝ)
    (i j : D) : leftInvBlock (R := R) M i (.inl j) = (Mᵀ)⁻¹ i j := rfl

private lemma leftInvBlock_inr_loc {D R : Type*} [Fintype D] [DecidableEq D] (M : Matrix D D ℝ)
    (i : D) (r : R) : leftInvBlock (R := R) M i (.inr r) = 0 := rfl

private lemma onpgLimitTheta_apply_loc {A B : Type*} [Fintype B]
    (Q : Matrix A B ℝ) (τ : ℝ) (hStar : B → ℝ) (a : A) :
    onpgLimitTheta Q τ hStar a = -(Q *ᵥ hStar) a / τ := rfl

private lemma onpgLimitNu_apply_loc {A B : Type*} [Fintype A]
    (Q : Matrix A B ℝ) (τ : ℝ) (gStar : A → ℝ) (b : B) :
    onpgLimitNu Q τ gStar b = (Qᵀ *ᵥ gStar) b / τ := rfl

end PrivateHelpers

/-! ### 2. Exact tabular recovery (`Appendix.tex` Remark lines 1578–1580) and witness -/

section TabularRecovery

/-- When `R` is empty and `M = 1`, `[(Mᵀ)⁻¹ | 0] P̃ *ᵥ v` restricts `v` to `D`. -/
theorem leftInvBlock_mul_pTilde_mulVec_empty {D R : Type*} [Fintype D] [Fintype R]
    [DecidableEq D] [IsEmpty R] (v : D ⊕ R → ℝ) (i : D) :
    ((leftInvBlock (R := R) (1 : Matrix D D ℝ) * pTildeMatrix D R) *ᵥ v) i = v (.inl i) := by
  have hinv : (1 : Matrix D D ℝ)⁻¹ = 1 := by
    rw [← Matrix.one_mul (1 : Matrix D D ℝ)⁻¹]
    exact Matrix.mul_nonsing_inv _ (by simp)
  rw [← Matrix.mulVec_mulVec]
  have hp : ∀ j : D, (pTildeMatrix D R *ᵥ v) (.inl j) = v (.inl j) := fun j ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_empty (ι := R), add_zero]
    simp_rw [pTildeMatrix_inl_inl_loc]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change ∑ a : D ⊕ R, leftInvBlock (R := R) (1 : Matrix D D ℝ) i a * (pTildeMatrix D R *ᵥ v) a =
    v (.inl i)
  rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := R), add_zero]
  simp_rw [leftInvBlock_inl_loc]
  simp only [Matrix.transpose_one, hinv, hp, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- When `R` is empty and `M = 1`, `‖[(Mᵀ)⁻¹ | 0] P̃‖_F² = |D|`. -/
theorem matrixFrobSq_leftInvBlock_mul_pTilde_empty {D R : Type*} [Fintype D] [Fintype R]
    [DecidableEq D] [IsEmpty R] :
    matrixFrobSq (leftInvBlock (R := R) (1 : Matrix D D ℝ) * pTildeMatrix D R) =
      (Fintype.card D : ℝ) := by
  have hinv : (1 : Matrix D D ℝ)⁻¹ = 1 := by
    rw [← Matrix.one_mul (1 : Matrix D D ℝ)⁻¹]
    exact Matrix.mul_nonsing_inv _ (by simp)
  have hentry : ∀ (i j : D),
      (leftInvBlock (R := R) (1 : Matrix D D ℝ) * pTildeMatrix D R) i (.inl j) =
        if i = j then 1 else 0 := fun i j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_empty (ι := R), add_zero]
    simp_rw [leftInvBlock_inl_loc, pTildeMatrix_inl_inl_loc]
    simp only [Matrix.transpose_one, hinv, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j (fun x ↦ if i = x then (1 : ℝ) else 0)]
    simp
  rw [matrixFrobSq_def]
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero, hentry]
  have hrow : ∀ i : D, (∑ j : D, (if i = j then (1 : ℝ) else 0) ^ 2) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp
  simp_rw [hrow]
  simp

/-- Exact equality of Algorithm 2 and tabular Algorithm 1 iterates under `R = Empty, M = 1`. -/
theorem onpgFAIter_empty_eq_onpgIter {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (Q : Matrix A B ℝ) (η τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (t : ℕ) :
    let eA : A ≃ A ⊕ Empty := (Equiv.sumEmpty A Empty).symm
    let eB : B ≃ B ⊕ Empty := (Equiv.sumEmpty B Empty).symm
    onpgFAIter (R₁ := Empty) (R₂ := Empty) (1 : Matrix A A ℝ) (1 : Matrix B B ℝ)
      (splitMat eA eB Q) η τ θ₀ ν₀ t = onpgIter Q η τ θ₀ ν₀ t := by
  intro eA eB
  induction t with
  | zero => simp [onpgFAIter_zero, onpgIter_zero]
  | succ t ih =>
    rw [onpgFAIter_succ_loc, ih, onpgIter_succ, onpgFAStep_eq_loc, onpgStep_eq_loc]
    set s := onpgIter Q η τ θ₀ ν₀ t
    have hmul₁ : ∀ v : B → ℝ,
        (leftInvBlock (R := Empty) (1 : Matrix A A ℝ) * pTildeMatrix A Empty *
          splitMat eA eB Q) *ᵥ logLinearPolicy (R := Empty) (1 : Matrix B B ℝ) v =
        Q *ᵥ softmax v := fun v ↦ by
      ext i
      rw [← Matrix.mulVec_mulVec, leftInvBlock_mul_pTilde_mulVec_empty]
      simp only [Matrix.mulVec, dotProduct, splitMat_apply, Fintype.sum_sum_type,
        Fintype.sum_empty, add_zero, logLinearPolicy_empty_red_inl]
      rfl
    have hmul₂ : ∀ u : A → ℝ,
        (leftInvBlock (R := Empty) (1 : Matrix B B ℝ) * pTildeMatrix B Empty *
          (splitMat eA eB Q)ᵀ) *ᵥ logLinearPolicy (R := Empty) (1 : Matrix A A ℝ) u =
        Qᵀ *ᵥ softmax u := fun u ↦ by
      ext j
      rw [← Matrix.mulVec_mulVec, leftInvBlock_mul_pTilde_mulVec_empty]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, splitMat_apply,
        Fintype.sum_sum_type, Fintype.sum_empty, add_zero, logLinearPolicy_empty_red_inl]
      rfl
    have hθB : (1 - η * τ) • s.θ - η • ((leftInvBlock (R := Empty) (1 : Matrix A A ℝ) *
          pTildeMatrix A Empty * splitMat eA eB Q) *ᵥ
          logLinearPolicy (R := Empty) (1 : Matrix B B ℝ) s.νBar) =
        (1 - η * τ) • s.θ - η • (Q *ᵥ softmax s.νBar) := by rw [hmul₁]
    have hνB : (1 - η * τ) • s.ν + η • ((leftInvBlock (R := Empty) (1 : Matrix B B ℝ) *
          pTildeMatrix B Empty * (splitMat eA eB Q)ᵀ) *ᵥ
          logLinearPolicy (R := Empty) (1 : Matrix A A ℝ) s.θBar) =
        (1 - η * τ) • s.ν + η • (Qᵀ *ᵥ softmax s.θBar) := by rw [hmul₂]
    dsimp only
    rw [hθB, hνB, hmul₁, hmul₂]

private lemma faHet_tabular_iter_eq {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [DecidableEq A] [DecidableEq B] (G : ZeroSumMarkovGame S A B)
    (τ η : ℝ) (T_inner t : ℕ) :
    let e₁ : ∀ _ : S, A ≃ A ⊕ Empty := fun _ ↦ (Equiv.sumEmpty A Empty).symm
    let e₂ : ∀ _ : S, B ≃ B ⊕ Empty := fun _ ↦ (Equiv.sumEmpty B Empty).symm
    let sFA := faHetMGONPGIter e₁ e₂ (fun _ ↦ 1) (fun _ ↦ 1) G τ η T_inner t
    let sTab := tabMGONPGIter G τ η T_inner t
    sFA.Q = sTab.Q ∧ sFA.θ = sTab.θ ∧ sFA.ν = sTab.ν ∧ sFA.V = sTab.V := by
  classical
  intro e₁ e₂
  induction t with
  | zero => simp [faHetMGONPGIter_zero, tabMGONPGIter_zero]
  | succ t ih =>
    obtain ⟨hQ, _, _, _⟩ := ih
    rw [faHetMGONPGIter_succ, faHetMGONPGStep_def, tabMGONPGIter_succ_loc, tabMGONPGStep_eq_loc]
    have hact : Nonempty A ∨ Nonempty B := Or.inl inferInstance
    have hpol₁ : ∀ (θ' : S → A → ℝ) (s : S),
        hetPolicyG e₁ (fun _ ↦ 1) θ' s = softmax (θ' s) := fun θ' s ↦ by
      ext a
      rw [hetPolicyG_def, unsplitVec_apply]
      exact logLinearPolicy_empty_red_inl (θ' s) a
    have hpol₂ : ∀ (ν' : S → B → ℝ) (s : S),
        hetPolicyH e₂ (fun _ ↦ 1) ν' s = softmax (ν' s) := fun ν' s ↦ by
      ext b
      rw [hetPolicyH_def, unsplitVec_apply]
      exact logLinearPolicy_empty_red_inl (ν' s) b
    have hθ_s : ∀ s : S,
        (onpgFAIter (R₁ := Empty) (R₂ := Empty) (1 : Matrix A A ℝ) (1 : Matrix B B ℝ)
          (splitMat (e₁ s) (e₂ s) ((tabMGONPGIter G τ η T_inner t).Q s)) η τ 0 0 T_inner).θ =
          (onpgIter ((tabMGONPGIter G τ η T_inner t).Q s) η τ 0 0 T_inner).θ := fun s ↦
      congrArg ONPGState.θ (onpgFAIter_empty_eq_onpgIter _ _ _ _ _ _)
    have hν_s : ∀ s : S,
        (onpgFAIter (R₁ := Empty) (R₂ := Empty) (1 : Matrix A A ℝ) (1 : Matrix B B ℝ)
          (splitMat (e₁ s) (e₂ s) ((tabMGONPGIter G τ η T_inner t).Q s)) η τ 0 0 T_inner).ν =
          (onpgIter ((tabMGONPGIter G τ η T_inner t).Q s) η τ 0 0 T_inner).ν := fun s ↦
      congrArg ONPGState.ν (onpgFAIter_empty_eq_onpgIter _ _ _ _ _ _)
    dsimp only
    simp only [hact, ↓reduceIte, hQ, hθ_s, hν_s, hpol₁, hpol₂, and_self]

private lemma faHet_tabular_opt_eq {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] (G : ZeroSumMarkovGame S A B)
    {τ : ℝ} (hτ : 0 < τ) :
    let e₁ : ∀ _ : S, A ≃ A ⊕ Empty := fun _ ↦ (Equiv.sumEmpty A Empty).symm
    let e₂ : ∀ _ : S, B ≃ B ⊕ Empty := fun _ ↦ (Equiv.sumEmpty B Empty).symm
    mgFAHetOptValue e₁ e₂ G τ = mgOptValue G τ ∧
      mgFAHetOptQ e₁ e₂ G τ = mgOptQ G τ ∧
      mgFAHetOptTheta e₁ e₂ (fun _ ↦ 1) G τ = mgOptTheta G τ ∧
      mgFAHetOptNu e₁ e₂ (fun _ ↦ 1) G τ = mgOptNu G τ := by
  intro e₁ e₂
  have hpsiA : psiMatrix A Empty = (1 : Matrix (A ⊕ Empty) (A ⊕ Empty) ℝ) := by
    convert psiMatrix_eq_one_of_isEmpty (D := A) (R := Empty)
  have hpsiB : psiMatrix B Empty = (1 : Matrix (B ⊕ Empty) (B ⊕ Empty) ℝ) := by
    convert psiMatrix_eq_one_of_isEmpty (D := B) (R := Empty)
  have hP : ∀ (Q : Matrix A B ℝ),
      hetFAProjQ (Equiv.sumEmpty A Empty).symm (Equiv.sumEmpty B Empty).symm Q = Q := fun Q ↦ by
    rw [hetFAProjQ_def, mgFAProjQ_def, hpsiA, hpsiB, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, unsplitMat_splitMat]
  have hV : mgFAHetOptValue e₁ e₂ G τ = mgOptValue G τ := by
    refine (mgFAHetOptValue_unique e₁ e₂ G hτ.le <| funext fun s ↦ ?_).symm
    rw [mgFAHetBellmanOp_apply, hP, ← mgOptQ_def, ← mgOptValue_eq G hτ.le s]
  have hQ : mgFAHetOptQ e₁ e₂ G τ = mgOptQ G τ := funext fun s ↦ by
    rw [mgFAHetOptQ_def, mgOptQ_def, hV]
  have hpol₁ : ∀ s, mgFAHetOptPolicyG e₁ e₂ G τ s = mgOptPolicyG G τ s := fun s ↦ by
    rw [mgFAHetOptPolicyG_def, mgOptPolicyG_def, hQ, hpsiA, Matrix.one_mulVec,
      mgFAProjQ_def, hpsiA, hpsiB, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      entrRegMatrixSaddle_splitMat _ _ _ hτ, unsplitVec_splitVec]
  have hpol₂ : ∀ s, mgFAHetOptPolicyH e₁ e₂ G τ s = mgOptPolicyH G τ s := fun s ↦ by
    rw [mgFAHetOptPolicyH_def, mgOptPolicyH_def, hQ, hpsiB, Matrix.one_mulVec,
      mgFAProjQ_def, hpsiA, hpsiB, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      entrRegMatrixSaddle_splitMat _ _ _ hτ, unsplitVec_splitVec]
  have hθ : mgFAHetOptTheta e₁ e₂ (fun _ ↦ 1) G τ = mgOptTheta G τ :=
    funext fun s ↦ funext fun a ↦ by
      rw [mgFAHetOptTheta_def, onpgFALimitTheta_apply, ← Matrix.mulVec_mulVec,
        leftInvBlock_mul_pTilde_mulVec_empty, splitMat_mulVec_splitVec, splitVec_apply, hQ, hpol₂,
        mgOptTheta_eq_matrixOpt, mgMatrixOptTheta_eq_onpgLimit, onpgLimitTheta_apply_loc,
        mgOptPolicyH_def]
      rfl
  have hν : mgFAHetOptNu e₁ e₂ (fun _ ↦ 1) G τ = mgOptNu G τ :=
    funext fun s ↦ funext fun b ↦ by
      rw [mgFAHetOptNu_def, onpgFALimitNu_apply, ← Matrix.mulVec_mulVec,
        leftInvBlock_mul_pTilde_mulVec_empty, splitMat_transpose_mulVec_splitVec, splitVec_apply,
        hQ, hpol₁, mgOptNu_eq_matrixOpt, mgMatrixOptNu_eq_onpgLimit, onpgLimitNu_apply_loc,
        mgOptPolicyG_def]
      rfl
  exact ⟨hV, hQ, hθ, hν⟩

/-- **Exact tabular recovery (`Appendix.tex` Remark lines 1578–1580)**: specializing
`thm_Markov_game_convergence_func` to `Φ = I` (`R₁ s = R₂ s = Empty`, `M₁ s = M₂ s = 1`) recovers
last-iterate `Q`-value and parameter convergence of tabular Algorithm 6 (`tabMGONPGIter`). -/
theorem thm_Markov_game_convergence_func_tabular {S A B : Type*} [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    let n_card := max (Fintype.card A) (Fintype.card B)
    let n : ℝ := (n_card : ℝ)
    let S_card : ℝ := (Fintype.card S : ℝ)
    let η := mgONPGStepsize G.γ τ n_card
    let U_opt := (1 + τ * Real.log n) / (1 - G.γ)
    let U := U_opt + τ / 2
    let L := Real.log (Fintype.card A) + Real.log (Fintype.card B)
    let B_val := U * (4 + 17 * L)
    let B_param := n * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ((2 + 16 * L) * U ^ 2 / τ ^ 2)
    let M_sens := 3 * S_card * n * n / τ * (1 + 2 * n * U_opt / τ)
    let ε_Q := ε / M_sens
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (4 * S_card * B_param / ε ^ 2)
    let R_out := 2 * U_opt / ε_Q
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (2 / (η * τ)) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        (∀ s, ‖(tabMGONPGIter G τ η t_in t_out).Q s - mgOptQ G τ s‖ ≤ ε) ∧
        (∑ s, l2NormSq (tabMGONPGTheta G τ η t_in t_out s - mgOptTheta G τ s) ≤ ε ^ 2) ∧
        (∑ s, l2NormSq (tabMGONPGNu G τ η t_in t_out s - mgOptNu G τ s) ≤ ε ^ 2) ∧
        (∀ s, max (l2Dist (tabMGONPGTheta G τ η t_in t_out s) (mgOptTheta G τ s))
            (l2Dist (tabMGONPGNu G τ η t_in t_out s) (mgOptNu G τ s)) ≤ ε) := by
  classical
  let e₁ : ∀ _ : S, A ≃ A ⊕ Empty := fun _ ↦ (Equiv.sumEmpty A Empty).symm
  let e₂ : ∀ _ : S, B ≃ B ⊕ Empty := fun _ ↦ (Equiv.sumEmpty B Empty).symm
  let F : ℝ := ((max (Fintype.card A) (Fintype.card B) : ℕ) : ℝ)
  have hF1 : 1 ≤ F := by
    dsimp only [F]
    exact Nat.one_le_cast.mpr
      (le_trans (Fintype.card_pos (α := A)) (le_max_left (Fintype.card A) (Fintype.card B)))
  have hF₁ : ∀ s : S, matrixFrobSq (leftInvBlock (R := Empty) (1 : Matrix A A ℝ) *
      pTildeMatrix A Empty) ≤ F := fun _ ↦ by
    rw [matrixFrobSq_leftInvBlock_mul_pTilde_empty]
    dsimp only [F]
    exact Nat.cast_le.mpr (le_max_left (Fintype.card A) (Fintype.card B))
  have hF₂ : ∀ s : S, matrixFrobSq (leftInvBlock (R := Empty) (1 : Matrix B B ℝ) *
      pTildeMatrix B Empty) ≤ F := fun _ ↦ by
    rw [matrixFrobSq_leftInvBlock_mul_pTilde_empty]
    dsimp only [F]
    exact Nat.cast_le.mpr (le_max_right (Fintype.card A) (Fintype.card B))
  have hD_eq : (faHetActiveCount S (fun _ ↦ A) (fun _ ↦ B) : ℝ) = (Fintype.card S : ℝ) := by
    rw [faHetActiveCount_eq_card (fun _ ↦ A) (fun _ ↦ B)
        ⟨Classical.arbitrary S, Or.inl inferInstance⟩,
      Nat.card_eq_fintype_card]
    congr 1
    exact Fintype.card_congr ⟨Subtype.val, fun s ↦ ⟨s, Or.inl inferInstance⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hth := thm_Markov_game_convergence_func e₁ e₂ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    G hτ0 hτ1 hF1 hε hF₁ hF₂
  dsimp only [F] at hth
  dsimp only
  rw [hD_eq] at hth
  rcases hth with ⟨T_in, T_out, hTin, hTout, hconv⟩
  refine ⟨T_in, T_out, hTin, hTout, fun t_in ht_in t_out ht_out ↦ ?_⟩
  obtain ⟨hQ, hθ, hν, hl2⟩ := hconv t_in ht_in t_out ht_out
  obtain ⟨_, hoptQ, hoptθ, hoptν⟩ := faHet_tabular_opt_eq G hτ0
  let n_card := max (Fintype.card A) (Fintype.card B)
  have hiterQ := (faHet_tabular_iter_eq G τ (mgONPGStepsize G.γ τ n_card) t_in t_out).1
  have hiterθ : faHetMGONPGTheta e₁ e₂ (fun _ ↦ 1) (fun _ ↦ 1) G τ
      (mgONPGStepsize G.γ τ n_card) t_in t_out =
      tabMGONPGTheta G τ (mgONPGStepsize G.γ τ n_card) t_in t_out :=
    (faHet_tabular_iter_eq G τ (mgONPGStepsize G.γ τ n_card) t_in (t_out + 1)).2.1
  have hiterν : faHetMGONPGNu e₁ e₂ (fun _ ↦ 1) (fun _ ↦ 1) G τ
      (mgONPGStepsize G.γ τ n_card) t_in t_out =
      tabMGONPGNu G τ (mgONPGStepsize G.γ τ n_card) t_in t_out :=
    (faHet_tabular_iter_eq G τ (mgONPGStepsize G.γ τ n_card) t_in (t_out + 1)).2.2.1
  dsimp only [n_card] at hiterQ hiterθ hiterν
  rw [hiterQ, hoptQ] at hQ
  rw [hiterθ, hoptθ] at hθ
  rw [hiterν, hoptν] at hν
  rw [hiterθ, hoptθ, hiterν, hoptν] at hl2
  exact ⟨hQ, hθ, hν, hl2⟩

/-- **Exact tabular unregularized corollary recovery**: specializing `cor_MG_relation_unreg_func`
to `Φ = I` (`R₁ s = R₂ s = Empty`, `M₁ s = M₂ s = 1`) yields `IsParamEpsNashMG G 0 ε` for
`tabMGONPGIter` without re-proving the policy-space reduction. -/
theorem cor_MG_relation_unreg_func_tabular {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : ZeroSumMarkovGame S A B) (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    {ε : ℝ} (hε : 0 < ε) :
    let n_card := max (Fintype.card A) (Fintype.card B)
    let n : ℝ := (n_card : ℝ)
    let τ := min 1 ((1 - G.γ) * ε / (4 * Real.log n))
    let η := mgONPGStepsize G.γ τ n_card
    let U_opt := (1 + τ * Real.log n) / (1 - G.γ)
    let U := U_opt + τ / 2
    let L := Real.log (Fintype.card A) + Real.log (Fintype.card B)
    let ε_Q := τ * (1 - G.γ) ^ 2 * ε / 24
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let B_val := U * (4 + 17 * L)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (2 * L / ((1 - G.γ) ^ 2 * ε / 12) ^ 2)
    let R_out := 2 * U_opt / ε_Q
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (4 / (1 - G.γ)) * (max 1 (4 * Real.log n / ((1 - G.γ) * ε)) +
        Real.log n + 1) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        IsParamEpsNashMG G 0 ε (tabMGONPGTheta G τ η t_in t_out)
          (tabMGONPGNu G τ η t_in t_out) := by
  classical
  intro n_card n τ η U_opt U L ε_Q ε_v B_val R_in R_out
  let e₁ : ∀ _ : S, A ≃ A ⊕ Empty := fun _ ↦ (Equiv.sumEmpty A Empty).symm
  let e₂ : ∀ _ : S, B ≃ B ⊕ Empty := fun _ ↦ (Equiv.sumEmpty B Empty).symm
  obtain ⟨T_in, T_out, hTin, hTout, hne⟩ :=
    cor_MG_relation_unreg_func e₁ e₂ (M₁ := fun _ ↦ (1 : Matrix A A ℝ))
      (M₂ := fun _ ↦ (1 : Matrix B B ℝ)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) G hcard hε
  refine ⟨T_in, T_out, hTin, hTout, fun t_in ht_in t_out ht_out s ↦ ?_⟩
  have hne_s := (isFAHetInClassEpsNashMG_iff e₁ e₂ _ _ G 0 ε _ _).mp (hne t_in ht_in t_out ht_out) s
  have hpol₁ : ∀ θ' : S → A → ℝ,
      hetPolicyG e₁ (fun _ ↦ 1) θ' = fun s' ↦ softmax (θ' s') := fun θ' ↦ funext fun s' ↦ by
    ext a
    rw [hetPolicyG_def, unsplitVec_apply]
    exact logLinearPolicy_empty_red_inl (θ' s') a
  have hpol₂ : ∀ ν' : S → B → ℝ,
      hetPolicyH e₂ (fun _ ↦ 1) ν' = fun s' ↦ softmax (ν' s') := fun ν' ↦ funext fun s' ↦ by
    ext b
    rw [hetPolicyH_def, unsplitVec_apply]
    exact logLinearPolicy_empty_red_inl (ν' s') b
  have hiterθ : faHetMGONPGTheta e₁ e₂ (fun _ ↦ 1) (fun _ ↦ 1) G τ η t_in t_out =
      tabMGONPGTheta G τ η t_in t_out :=
    (faHet_tabular_iter_eq G τ η t_in (t_out + 1)).2.1
  have hiterν : faHetMGONPGNu e₁ e₂ (fun _ ↦ 1) (fun _ ↦ 1) G τ η t_in t_out =
      tabMGONPGNu G τ η t_in t_out :=
    (faHet_tabular_iter_eq G τ η t_in (t_out + 1)).2.2.1
  dsimp only [n_card, n, τ, η] at hiterθ hiterν ⊢
  simp only [hpol₁, hpol₂, hiterθ, hiterν] at hne_s
  exact hne_s

/-- **Joint intended-domain non-vacuity witness for state-varying active-action FA Markov games**:
a 2-state 2-action discounted zero-sum Markov game (`γ = 1/2`, non-constant state/action rewards in
`[0, 1]`, distinct transition distributions `![3/4, 1/4]` and `![1/4, 3/4]`) with one active state
(`s = 0`: 1 active and 1 redundant action per player, non-identity blocks `M₁ 0 = !![2]`,
`M₂ 0 = !![3]`) and one inactive state (`s = 1`: 0 active and 2 redundant actions) jointly satisfies
`faHetActiveCount = 1`, `lemma_exist_para_NE_FA_het`, `thm_Markov_game_convergence_func`, and
`cor_MG_relation_unreg_func`. -/
theorem nonvacuous_markov_game_fa_conv :
    let pStay : PMF (Fin 2) :=
      PMF.ofFintype ![(3 / 4 : ℝ≥0∞), 1 / 4] (by
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
        exact ENNReal.div_self (by norm_num) (by norm_num))
    let pSwitch : PMF (Fin 2) :=
      PMF.ofFintype ![(1 / 4 : ℝ≥0∞), 3 / 4] (by
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
        exact ENNReal.div_self (by norm_num) (by norm_num))
    let G : ZeroSumMarkovGame (Fin 2) (Fin 2) (Fin 2) :=
      { reward := fun s a b ↦
          if s = 0 then (if a = b then (1 : ℝ) else 0) else (if a = b then 1 / 4 else 3 / 4)
        reward_nonneg := fun s a b ↦ by split_ifs <;> norm_num
        reward_le_one := fun s a b ↦ by split_ifs <;> norm_num
        trans := fun s a b ↦ if s = 0 ∧ a = b then pStay else pSwitch
        γ := 1 / 2
        hγ_nonneg := by norm_num
        hγ_lt_one := by norm_num }
    let dCount : Fin 2 → ℕ := fun s ↦ if s = 0 then 1 else 0
    let rCount : Fin 2 → ℕ := fun s ↦ if s = 0 then 1 else 2
    let D₁ : Fin 2 → Type := fun s ↦ Fin (dCount s)
    let R₁ : Fin 2 → Type := fun s ↦ Fin (rCount s)
    let e₁ : ∀ s, Fin 2 ≃ D₁ s ⊕ R₁ s := fun s ↦
      (finSumFinEquiv.trans (finCongr (by fin_cases s <;> norm_num [dCount, rCount]))).symm
    let M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ := fun s ↦ Matrix.of fun _ _ ↦ if s = 0 then 2 else 1
    let M₂ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ := fun s ↦ Matrix.of fun _ _ ↦ if s = 0 then 3 else 1
    let τ : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let η := mgONPGStepsize G.γ τ 2
    let τu := min 1 ((1 - G.γ) * ε / (4 * Real.log (2 : ℝ)))
    let ηu := mgONPGStepsize G.γ τu 2
    faHetActiveCount (Fin 2) D₁ D₁ = 1 ∧
      IsFAHetInClassNashMG e₁ e₁ M₁ M₂ G τ
        (mgFAHetOptTheta e₁ e₁ M₁ G τ) (mgFAHetOptNu e₁ e₁ M₂ G τ) ∧
      (∃ T_in T_out : ℕ, ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        (∀ s, ‖(faHetMGONPGIter e₁ e₁ M₁ M₂ G τ η t_in t_out).Q s -
            mgFAHetOptQ e₁ e₁ G τ s‖ ≤ ε) ∧
        (∑ s, l2NormSq (faHetMGONPGTheta e₁ e₁ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptTheta e₁ e₁ M₁ G τ s) ≤ ε ^ 2)) ∧
      (∃ T_in' T_out' : ℕ, ∀ t_in ≥ T_in', ∀ t_out ≥ T_out',
        IsFAHetInClassEpsNashMG e₁ e₁ M₁ M₂ G 0 ε
          (faHetMGONPGTheta e₁ e₁ M₁ M₂ G τu ηu t_in t_out)
          (faHetMGONPGNu e₁ e₁ M₁ M₂ G τu ηu t_in t_out)) := by
  intro pStay pSwitch G dCount rCount D₁ R₁ e₁ M₁ M₂ τ ε η τu ηu
  have hτ0 : 0 < τ := by norm_num [τ]
  have hτ1 : τ ≤ 1 := by norm_num [τ]
  have hε : 0 < ε := by norm_num [ε]
  let d₀ : D₁ 0 := ⟨0, by simp [dCount]⟩
  let r₀ : R₁ 0 := ⟨0, by simp [rCount]⟩
  have hD0_eq : ∀ x : D₁ 0, x = d₀ := fun ⟨x, hx⟩ ↦ Fin.ext (by simp [dCount] at hx; omega)
  have hR0_eq : ∀ x : R₁ 0, x = r₀ := fun ⟨x, hx⟩ ↦ Fin.ext (by simp [rCount] at hx; omega)
  let uD0 : Unique (D₁ 0) := ⟨⟨d₀⟩, hD0_eq⟩
  have hD1_empty : IsEmpty (D₁ 1) := ⟨fun ⟨x, hx⟩ ↦ by simp [dCount] at hx⟩
  have hM₁ : ∀ s : Fin 2, Nonempty (D₁ s) → IsUnit (M₁ s).det := fun s hs ↦ by
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> decide) with rfl | rfl
    · rw [@Matrix.det_unique ℝ _ (D₁ 0) uD0 _ _ (M₁ 0)]
      exact (show (M₁ 0) d₀ d₀ = (2 : ℝ) by simp [M₁]).symm ▸ IsUnit.mk0 (2 : ℝ) (by norm_num)
    · exact False.elim (hD1_empty.false hs.some)
  have hM₂ : ∀ s : Fin 2, Nonempty (D₁ s) → IsUnit (M₂ s).det := fun s hs ↦ by
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> decide) with rfl | rfl
    · rw [@Matrix.det_unique ℝ _ (D₁ 0) uD0 _ _ (M₂ 0)]
      exact (show (M₂ 0) d₀ d₀ = (3 : ℝ) by simp [M₂]).symm ▸ IsUnit.mk0 (3 : ℝ) (by norm_num)
    · exact False.elim (hD1_empty.false hs.some)
  have hinv1 : ((M₁ 0)ᵀ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) :=
    Matrix.inv_eq_left_inv (by
      ext i j
      rw [hD0_eq i, hD0_eq j, Matrix.mul_apply,
        Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx)]
      simp [M₁])
  have hinv2 : ((M₂ 0)ᵀ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) :=
    Matrix.inv_eq_left_inv (by
      ext i j
      rw [hD0_eq i, hD0_eq j, Matrix.mul_apply,
        Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx)]
      simp [M₂])
  have hcardR0 : Fintype.card (R₁ 0) = 1 := Fintype.card_eq_one_iff.mpr ⟨r₀, hR0_eq⟩
  have hF₁ : ∀ s : Fin 2, matrixFrobSq (leftInvBlock (R := R₁ s) (M₁ s) *
      pTildeMatrix (D₁ s) (R₁ s)) ≤ (1 : ℝ) := fun s ↦ by
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> decide) with rfl | rfl
    · rw [matrixFrobSq_def, Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_sum_type, Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_eq_single r₀ (fun x hx ↦ absurd (hR0_eq x) hx)]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      rw [Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_eq_single r₀ (fun x hx ↦ absurd (hR0_eq x) hx),
        Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_eq_single r₀ (fun x hx ↦ absurd (hR0_eq x) hx)]
      simp_rw [leftInvBlock_inl_loc, leftInvBlock_inr_loc, pTildeMatrix_inl_inl_loc,
        pTildeMatrix_inl_inr_loc]
      simp [hinv1, hcardR0]
      norm_num
    · rw [matrixFrobSq_def, Finset.sum_eq_zero fun x _ ↦ False.elim (hD1_empty.false x)]
      norm_num
  have hF₂ : ∀ s : Fin 2, matrixFrobSq (leftInvBlock (R := R₁ s) (M₂ s) *
      pTildeMatrix (D₁ s) (R₁ s)) ≤ (1 : ℝ) := fun s ↦ by
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> decide) with rfl | rfl
    · rw [matrixFrobSq_def, Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_sum_type, Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_eq_single r₀ (fun x hx ↦ absurd (hR0_eq x) hx)]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      rw [Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_eq_single r₀ (fun x hx ↦ absurd (hR0_eq x) hx),
        Fintype.sum_eq_single d₀ (fun x hx ↦ absurd (hD0_eq x) hx),
        Fintype.sum_eq_single r₀ (fun x hx ↦ absurd (hR0_eq x) hx)]
      simp_rw [leftInvBlock_inl_loc, leftInvBlock_inr_loc, pTildeMatrix_inl_inl_loc,
        pTildeMatrix_inl_inr_loc]
      simp [hinv2, hcardR0]
      norm_num
    · rw [matrixFrobSq_def, Finset.sum_eq_zero fun x _ ↦ False.elim (hD1_empty.false x)]
      norm_num
  have hact : faHetActiveCount (Fin 2) D₁ D₁ = 1 := by
    classical
    rw [faHetActiveCount_eq_card _ _ ⟨0, Or.inl ⟨⟨0, by simp [dCount]⟩⟩⟩,
      Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨⟨0, Or.inl ⟨⟨0, by simp [dCount]⟩⟩⟩, fun ⟨s, hs⟩ ↦ Subtype.ext ?_⟩
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> decide) with rfl | rfl
    · rfl
    · rcases hs with h | h <;> exact False.elim (hD1_empty.false h.some)
  obtain ⟨T_in, T_out, _, _, hconv⟩ :=
    thm_Markov_game_convergence_func e₁ e₁ hM₁ hM₂ G hτ0 hτ1 le_rfl hε hF₁ hF₂
  obtain ⟨T_in', T_out', _, _, hne⟩ :=
    cor_MG_relation_unreg_func e₁ e₁ hM₁ hM₂ G (by norm_num) hε
  refine ⟨hact, (lemma_exist_para_NE_FA_het e₁ e₁ hM₁ hM₂ G hτ0).1,
    ⟨T_in, T_out, fun t_in ht_in t_out ht_out ↦
      ⟨(hconv t_in ht_in t_out ht_out).1, (hconv t_in ht_in t_out ht_out).2.1⟩⟩,
    ⟨T_in', T_out', fun t_in ht_in t_out ht_out ↦ hne t_in ht_in t_out ht_out⟩⟩

end TabularRecovery

end Papers.arxiv_2210_12812
