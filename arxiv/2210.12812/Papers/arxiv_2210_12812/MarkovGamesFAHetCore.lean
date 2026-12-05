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

public import Papers.arxiv_2210_12812.MarkovGamesFAHetBridge

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State-Varying Function-Approximation Policies and Soft Bellman Optimality

Formalization of the state-varying heterogeneous active-action policy parameterization,
constrained simplexes `Δ̃_s`, projected stage matrices, and soft Bellman optimality operator from
Appendix E.2 (`Appendix.tex` lines 1505–1538 and 1655–1716) of Pattathil, Zhang, and Ozdaglar,
*Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v1`).

## Main declarations

* `hetPolicyG`, `hetPolicyH`, `tildeDeltaHet`, `IsFAHetMGPolicy`, `hetFAProjQ`: state-varying
  log-linear policies, constrained simplices `Δ̃_s` (collapsing to uniform singleton when `D_s` is
  empty), and projected stage matrices transported back to `A × B`.
* `hetFAProjQ_saddle_on_tildeDelta`: minimax saddle characterization on `tildeDeltaHet`.
* `mgFAHetBellmanOp`, `mgFAHetOptValue`, `mgFAHetOptQ`, `mgFAHetOptPolicyG`, `mgFAHetOptPolicyH`,
  `mgFAHetOptTheta`, `mgFAHetOptNu`: soft Bellman optimality operator and unique fixed point for
  state-varying active-action splits and possibly unequal action cardinalities `|A| ≠ |B|`.
* `mgFAHetOptValue_mem_Icc`, `mgFAHetOptQ_mem_Icc`, `mgFAHetOptPolicy_eq_saddle`,
  `mgValue_mgFAHetOptPolicy_eq`, `norm_mgQMat_sub_mgFAHetOptQ_le`: range bounds, saddle
  characterization, policy value attainment, and one-step Bellman Q-contraction.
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

private lemma negEnt_conv_loc {A : Type*} [Fintype A] :
    ConvexOn ℝ {p : A → ℝ | IsProbDist p} negShannonEntropy :=
  isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one

private lemma entrReg_val_mono_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {Q₁ Q₂ : Matrix A B ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hQ : ∀ a b, Q₁ a b ≤ Q₂ a b) :
    entrRegMatrixValue Q₁ τ ≤ entrRegMatrixValue Q₂ τ :=
  regMatrixValue_mono hτ continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv_loc negEnt_conv_loc hQ

private lemma entrReg_val_sub_le_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q₁ Q₂ : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |entrRegMatrixValue Q₁ τ - entrRegMatrixValue Q₂ τ| ≤ ‖Q₁ - Q₂‖ :=
  abs_regMatrixValue_sub_le hτ Q₁ Q₂ continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv_loc negEnt_conv_loc

private lemma entrReg_saddle_val_eq_loc {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixPayoff Q τ (entrRegMatrixSaddle Q τ).1 (entrRegMatrixSaddle Q τ).2 =
      entrRegMatrixValue Q τ := by
  rw [entrRegMatrixPayoff_eq_regMatrixPayoff, entrRegMatrixSaddle_def, entrRegMatrixValue_def]
  exact regMatrixSaddle_payoff_eq_regMatrixValue hτ Q continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn negEnt_conv_loc negEnt_conv_loc

private lemma contractingWith_of_norm_le_loc {S : Type*} [Fintype S] {γ : ℝ} (h0 : 0 ≤ γ)
    (h1 : γ < 1) {T : (S → ℝ) → (S → ℝ)} (hT : ∀ V₁ V₂, ‖T V₁ - T V₂‖ ≤ γ * ‖V₁ - V₂‖) :
    ContractingWith (⟨γ, h0⟩ : ℝ≥0) T :=
  ⟨Subtype.mk_lt_mk.mpr h1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ by
    change dist (T V₁) (T V₂) ≤ γ * dist V₁ V₂; simpa only [dist_eq_norm] using hT V₁ V₂⟩

end PrivateHelpers

/-! ### 2. State-varying FA policies, `tildeDeltaHet`, and projected stage matrices -/

section StateVaryingFAPolicies

/-- State-varying log-linear policy of Player 1 transported back to `A` via `e₁ s`. -/
@[expose] noncomputable def hetPolicyG {S A : Type*} {D₁ R₁ : S → Type*}
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ)
    (θ : ∀ s, D₁ s → ℝ) (s : S) : A → ℝ :=
  unsplitVec (e₁ s) (logLinearPolicy (R := R₁ s) (M₁ s) (θ s))

/-- State-varying log-linear policy of Player 2 transported back to `B` via `e₂ s`. -/
@[expose] noncomputable def hetPolicyH {S B : Type*} {D₂ R₂ : S → Type*}
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)]
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (ν : ∀ s, D₂ s → ℝ) (s : S) : B → ℝ :=
  unsplitVec (e₂ s) (logLinearPolicy (R := R₂ s) (M₂ s) (ν s))

/-- Definitional equality for `hetPolicyG`. -/
theorem hetPolicyG_def {S A : Type*} {D₁ R₁ : S → Type*}
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ)
    (θ : ∀ s, D₁ s → ℝ) (s : S) :
    hetPolicyG e₁ M₁ θ s = unsplitVec (e₁ s) (logLinearPolicy (R := R₁ s) (M₁ s) (θ s)) := rfl

/-- Definitional equality for `hetPolicyH`. -/
theorem hetPolicyH_def {S B : Type*} {D₂ R₂ : S → Type*}
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)]
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (ν : ∀ s, D₂ s → ℝ) (s : S) :
    hetPolicyH e₂ M₂ ν s = unsplitVec (e₂ s) (logLinearPolicy (R := R₂ s) (M₂ s) (ν s)) := rfl

/-- Splitting `hetPolicyG` yields `logLinearPolicy`. -/
@[simp] theorem splitVec_hetPolicyG {S A : Type*} {D₁ R₁ : S → Type*}
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ)
    (θ : ∀ s, D₁ s → ℝ) (s : S) :
    splitVec (e₁ s) (hetPolicyG e₁ M₁ θ s) = logLinearPolicy (R := R₁ s) (M₁ s) (θ s) := by
  simp [hetPolicyG_def]

/-- Splitting `hetPolicyH` yields `logLinearPolicy`. -/
@[simp] theorem splitVec_hetPolicyH {S B : Type*} {D₂ R₂ : S → Type*}
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)]
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (ν : ∀ s, D₂ s → ℝ) (s : S) :
    splitVec (e₂ s) (hetPolicyH e₂ M₂ ν s) = logLinearPolicy (R := R₂ s) (M₂ s) (ν s) := by
  simp [hetPolicyH_def]

/-- At an inactive state (`IsEmpty (D₁ s)`), `hetPolicyG` collapses to the uniform policy. -/
theorem hetPolicyG_empty {S A : Type*} {D₁ R₁ : S → Type*}
    [Fintype A] [Nonempty A] [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ)
    (θ : ∀ s, D₁ s → ℝ) {s : S} (hD : IsEmpty (D₁ s)) :
    hetPolicyG e₁ M₁ θ s = fun _ ↦ (Fintype.card A : ℝ)⁻¹ := by
  have hR : Nonempty (R₁ s) := by
    rcases e₁ s (Classical.arbitrary A) with d | r
    · exact False.elim (hD.false d)
    · exact ⟨r⟩
  rw [hetPolicyG_def, logLinearPolicy_empty (R := R₁ s) (M₁ s) (θ s)]
  ext a
  rw [unsplitVec_apply, Fintype.card_congr (e₁ s).symm]

/-- At an inactive state (`IsEmpty (D₂ s)`), `hetPolicyH` collapses to the uniform policy. -/
theorem hetPolicyH_empty {S B : Type*} {D₂ R₂ : S → Type*}
    [Fintype B] [Nonempty B] [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)]
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (ν : ∀ s, D₂ s → ℝ) {s : S} (hD : IsEmpty (D₂ s)) :
    hetPolicyH e₂ M₂ ν s = fun _ ↦ (Fintype.card B : ℝ)⁻¹ := by
  have hR : Nonempty (R₂ s) := by
    rcases e₂ s (Classical.arbitrary B) with d | r
    · exact False.elim (hD.false d)
    · exact ⟨r⟩
  rw [hetPolicyH_def, logLinearPolicy_empty (R := R₂ s) (M₂ s) (ν s)]
  ext b
  rw [unsplitVec_apply, Fintype.card_congr (e₂ s).symm]

/-- Admissible single-state policy set `Δ̃_s` transported to `A` via `e : A ≃ D ⊕ R`
(`Appendix.tex` line 1534). When `D` is empty, `tildeDeltaHet e` is the uniform singleton. -/
@[expose] def tildeDeltaHet {A D R : Type*} [Fintype D] [Fintype R] (e : A ≃ D ⊕ R) :
    Set (A → ℝ) :=
  {g | splitVec e g ∈ tildeDelta D R}

/-- Membership characterization for `tildeDeltaHet`. -/
@[simp] theorem mem_tildeDeltaHet_iff {A D R : Type*} [Fintype D] [Fintype R]
    (e : A ≃ D ⊕ R) (g : A → ℝ) :
    g ∈ tildeDeltaHet e ↔ splitVec e g ∈ tildeDelta D R := Iff.rfl

/-- State-varying realizable policy predicate `g s ∈ Δ̃_s` for all `s` (`Appendix.tex` line 1534).
-/
@[expose] def IsFAHetMGPolicy {S A : Type*} {D R : S → Type*}
    [∀ s, Fintype (D s)] [∀ s, Fintype (R s)] (e : ∀ s, A ≃ D s ⊕ R s) (g : S → A → ℝ) :
    Prop :=
  ∀ s : S, g s ∈ tildeDeltaHet (e s)

/-- Definitional equivalence for `IsFAHetMGPolicy`. -/
@[simp] theorem isFAHetMGPolicy_iff {S A : Type*} {D R : S → Type*}
    [∀ s, Fintype (D s)] [∀ s, Fintype (R s)] (e : ∀ s, A ≃ D s ⊕ R s) (g : S → A → ℝ) :
    IsFAHetMGPolicy e g ↔ ∀ s : S, g s ∈ tildeDeltaHet (e s) := Iff.rfl

/-- Every state-varying FA policy is a valid stationary Markov policy. -/
theorem isMGPolicy_of_isFAHetMGPolicy {S A : Type*} {D R : S → Type*}
    [Fintype A] [∀ s, Fintype (D s)] [∀ s, Fintype (R s)] {e : ∀ s, A ≃ D s ⊕ R s}
    {g : S → A → ℝ} (hg : IsFAHetMGPolicy e g) : IsMGPolicy g := fun s ↦
  (isProbDist_splitVec_iff (e s) (g s)).mp (hg s).1

/-- Every state-varying log-linear policy `hetPolicyG` belongs to `tildeDeltaHet`. -/
theorem hetPolicyG_mem_tildeDeltaHet {S A : Type*} {D₁ R₁ : S → Type*}
    [Nonempty A] [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ)
    (θ : ∀ s, D₁ s → ℝ) (s : S) :
    hetPolicyG e₁ M₁ θ s ∈ tildeDeltaHet (e₁ s) := by
  have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
  rw [mem_tildeDeltaHet_iff, splitVec_hetPolicyG]
  exact (logLinearPolicy_mem_tildeDeltaPos_gen (M₁ s) (θ s)).1

/-- Every state-varying log-linear policy `hetPolicyH` belongs to `tildeDeltaHet`. -/
theorem hetPolicyH_mem_tildeDeltaHet {S B : Type*} {D₂ R₂ : S → Type*}
    [Nonempty B] [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)]
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (ν : ∀ s, D₂ s → ℝ) (s : S) :
    hetPolicyH e₂ M₂ ν s ∈ tildeDeltaHet (e₂ s) :=
  hetPolicyG_mem_tildeDeltaHet e₂ M₂ ν s

/-- When `D` is empty, `tildeDeltaHet e` is the singleton `{uniform}`. -/
theorem eq_uniform_of_mem_tildeDeltaHet_empty {A D R : Type*} [Fintype A] [Nonempty A]
    [Fintype D] [Fintype R] [IsEmpty D] (e : A ≃ D ⊕ R) {g : A → ℝ}
    (hg : g ∈ tildeDeltaHet e) :
    g = fun _ ↦ (Fintype.card A : ℝ)⁻¹ := by
  have hR : Nonempty R := by
    rcases e (Classical.arbitrary A) with d | r
    · exact False.elim (‹IsEmpty D›.false d)
    · exact ⟨r⟩
  have hsum : ∑ r : R, (splitVec e g) (Sum.inr r) = 1 := by
    simpa [Fintype.sum_sum_type] using hg.1.sum_eq_one
  have hconst : ∀ r : R, (splitVec e g) (Sum.inr r) = (Fintype.card R : ℝ)⁻¹ := fun r ↦ by
    have hs : ∑ r' : R, (splitVec e g) (Sum.inr r') =
        (Fintype.card R : ℝ) * (splitVec e g) (Sum.inr r) := by
      rw [Finset.sum_congr rfl fun r' _ ↦ hg.2 r' r, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum] at hs
    exact eq_inv_of_mul_eq_one_right hs.symm
  ext a
  rw [← unsplitVec_splitVec e g, unsplitVec_apply]
  rcases h : e a with d | r
  · exact False.elim (‹IsEmpty D›.false d)
  · rw [hconst r, Fintype.card_congr e, Fintype.card_sum, Fintype.card_eq_zero (α := D),
      zero_add]

/-- Statewise FA-projected stage matrix transported back to `A × B`. -/
@[expose] noncomputable def hetFAProjQ {A B D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) : Matrix A B ℝ :=
  unsplitMat eA eB (mgFAProjQ (splitMat eA eB Q))

/-- Definitional equality for `hetFAProjQ`. -/
theorem hetFAProjQ_def {A B D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) :
    hetFAProjQ eA eB Q = unsplitMat eA eB (mgFAProjQ (splitMat eA eB Q)) := rfl

/-- Splitting `hetFAProjQ` gives `mgFAProjQ` on the split matrix. -/
@[simp] theorem splitMat_hetFAProjQ {A B D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) :
    splitMat eA eB (hetFAProjQ eA eB Q) = mgFAProjQ (splitMat eA eB Q) := by
  simp [hetFAProjQ_def]

/-- Linearity of `hetFAProjQ` under subtraction. -/
theorem hetFAProjQ_sub {A B D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q₁ Q₂ : Matrix A B ℝ) :
    hetFAProjQ eA eB (Q₁ - Q₂) = hetFAProjQ eA eB Q₁ - hetFAProjQ eA eB Q₂ := by
  simp only [hetFAProjQ_def, splitMat_sub, mgFAProjQ_sub, unsplitMat_sub]

/-- Entrywise monotonicity of `hetFAProjQ`. -/
theorem hetFAProjQ_mono {A B D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) {Q₁ Q₂ : Matrix A B ℝ}
    (hQ : ∀ a b, Q₁ a b ≤ Q₂ a b) (a : A) (b : B) :
    hetFAProjQ eA eB Q₁ a b ≤ hetFAProjQ eA eB Q₂ a b := by
  simp only [hetFAProjQ_def, unsplitMat_apply]
  exact mgFAProjQ_mono_gen (fun x y ↦ hQ _ _) (eA a) (eB b)

/-- Entrywise range preservation of `hetFAProjQ`. -/
theorem hetFAProjQ_mem_Icc {A B D₁ R₁ D₂ R₂ : Type*}
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) {Q : Matrix A B ℝ} {m M : ℝ}
    (hm : ∀ a b, m ≤ Q a b) (hM : ∀ a b, Q a b ≤ M) (a : A) (b : B) :
    m ≤ hetFAProjQ eA eB Q a b ∧ hetFAProjQ eA eB Q a b ≤ M := by
  simp only [hetFAProjQ_def, unsplitMat_apply]
  exact mgFAProjQ_mem_Icc_gen (fun x y ↦ hm _ _) (fun x y ↦ hM _ _) (eA a) (eB b)

/-- Entrywise max-norm contraction `‖hetFAProjQ eA eB Q‖ ≤ ‖Q‖`. -/
theorem norm_hetFAProjQ_le {A B D₁ R₁ D₂ R₂ : Type*} [Fintype A] [Fintype B]
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) :
    ‖hetFAProjQ eA eB Q‖ ≤ ‖Q‖ := by
  rw [hetFAProjQ_def, norm_unsplitMat]
  exact (norm_mgFAProjQ_le_gen (splitMat eA eB Q)).trans_eq (norm_splitMat eA eB Q)

/-- Value invariance `entrRegMatrixValue (hetFAProjQ eA eB Q) τ =
entrRegMatrixValue (mgFAProjQ (splitMat eA eB Q)) τ`. -/
theorem entrRegMatrixValue_hetFAProjQ_eq {A B D₁ R₁ D₂ R₂ : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixValue (hetFAProjQ eA eB Q) τ =
      entrRegMatrixValue (mgFAProjQ (splitMat eA eB Q)) τ := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨eA (Classical.arbitrary A)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨eB (Classical.arbitrary B)⟩
  rw [hetFAProjQ_def]
  exact entrRegMatrixValue_unsplitMat eA eB (mgFAProjQ (splitMat eA eB Q)) hτ

/-- Saddle-point invariance for `hetFAProjQ` when `τ > 0`. -/
theorem entrRegMatrixSaddle_hetFAProjQ_eq {A B D₁ R₁ D₂ R₂ : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) :
    entrRegMatrixSaddle (hetFAProjQ eA eB Q) τ =
      (unsplitVec eA (entrRegMatrixSaddle (mgFAProjQ (splitMat eA eB Q)) τ).1,
        unsplitVec eB (entrRegMatrixSaddle (mgFAProjQ (splitMat eA eB Q)) τ).2) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨eA (Classical.arbitrary A)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨eB (Classical.arbitrary B)⟩
  rw [hetFAProjQ_def]
  exact entrRegMatrixSaddle_unsplitMat eA eB (mgFAProjQ (splitMat eA eB Q)) hτ

/-- Payoff invariance of `hetFAProjQ` on `tildeDeltaHet eA × tildeDeltaHet eB`. -/
theorem entrRegMatrixPayoff_hetFAProjQ_eq {A B D₁ R₁ D₂ R₂ : Type*} [Fintype A] [Fintype B]
    [Fintype D₁] [Fintype R₁] [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) (τ : ℝ)
    {g : A → ℝ} {h : B → ℝ} (hg : g ∈ tildeDeltaHet eA) (hh : h ∈ tildeDeltaHet eB) :
    entrRegMatrixPayoff (hetFAProjQ eA eB Q) τ g h = entrRegMatrixPayoff Q τ g h := by
  simp only [entrRegMatrixPayoff_def, hetFAProjQ_def]
  have hg' : g = unsplitVec eA (splitVec eA g) := (unsplitVec_splitVec eA g).symm
  have hh' : h = unsplitVec eB (splitVec eB h) := (unsplitVec_splitVec eB h).symm
  nth_rw 1 [hg', hh']
  rw [matrixPayoff_unsplitMat, matrixPayoff_psi_eq_of_mem_tildeDelta_gen _ hg hh,
    matrixPayoff_splitMat]

/-- Saddle-point characterization on `tildeDeltaHet eA × tildeDeltaHet eB` for projected stage
matrices `hetFAProjQ eA eB Q`. -/
theorem hetFAProjQ_saddle_on_tildeDelta {A B D₁ R₁ D₂ R₂ : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype D₁] [Fintype R₁] [DecidableEq D₁]
    [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    (eA : A ≃ D₁ ⊕ R₁) (eB : B ≃ D₂ ⊕ R₂) (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let Qs := splitMat eA eB Q
    let p := unsplitVec eA (psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1)
    let q := unsplitVec eB (psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2)
    (p ∈ tildeDeltaHet eA ∧ q ∈ tildeDeltaHet eB) ∧
      IsSaddlePointOn (tildeDeltaHet eA) (tildeDeltaHet eB) (entrRegMatrixPayoff Q τ) p q ∧
      entrRegMatrixPayoff Q τ p q = entrRegMatrixValue (hetFAProjQ eA eB Q) τ := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨eA (Classical.arbitrary A)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨eB (Classical.arbitrary B)⟩
  intro Qs p q
  obtain ⟨hgS, hhS, hs⟩ := entrRegMatrixSaddle_spec (mgFAProjQ Qs) hτ
  have hvalS := entrReg_saddle_val_eq_loc (mgFAProjQ Qs) hτ
  have hp_mem : p ∈ tildeDeltaHet eA := by
    simp only [mem_tildeDeltaHet_iff, p, splitVec_unsplitVec]
    exact psiMatrix_mulVec_mem_tildeDelta_gen hgS
  have hq_mem : q ∈ tildeDeltaHet eB := by
    simp only [mem_tildeDeltaHet_iff, q, splitVec_unsplitVec]
    exact psiMatrix_mulVec_mem_tildeDelta_gen hhS
  refine ⟨⟨hp_mem, hq_mem⟩, ?_⟩
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · refine ⟨fun g hg h hh ↦ ?_, ?_⟩
    · have h0 := hs (splitVec eA g) hg.1 (splitVec eB h) hh.1
      simp only [entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero] at h0 ⊢
      have hL : matrixPayoff Q p h =
          matrixPayoff (mgFAProjQ Qs) (entrRegMatrixSaddle (mgFAProjQ Qs) 0).1 (splitVec eB h) :=
        calc matrixPayoff Q p h
            = matrixPayoff (unsplitMat eA eB Qs)
                (unsplitVec eA (psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).1))
                (unsplitVec eB (splitVec eB h)) := by
              rw [unsplitMat_splitMat, unsplitVec_splitVec]
          _ = matrixPayoff Qs
                (psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).1) (splitVec eB h) :=
              matrixPayoff_unsplitMat eA eB Qs _ _
          _ = matrixPayoff Qs (psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).1)
                (psiMatrix D₂ R₂ *ᵥ splitVec eB h) := by
              rw [psiMatrix_mulVec_of_mem_tildeDelta_gen hh]
          _ = matrixPayoff (mgFAProjQ Qs)
                (entrRegMatrixSaddle (mgFAProjQ Qs) 0).1 (splitVec eB h) := by
              rw [← matrixPayoff_psi_mul_eq, ← mgFAProjQ_def]
      have hR : matrixPayoff Q g q =
          matrixPayoff (mgFAProjQ Qs) (splitVec eA g) (entrRegMatrixSaddle (mgFAProjQ Qs) 0).2 :=
        calc matrixPayoff Q g q
            = matrixPayoff (unsplitMat eA eB Qs) (unsplitVec eA (splitVec eA g))
                (unsplitVec eB (psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).2)) := by
              rw [unsplitMat_splitMat, unsplitVec_splitVec]
          _ = matrixPayoff Qs (splitVec eA g)
                (psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).2) :=
              matrixPayoff_unsplitMat eA eB Qs _ _
          _ = matrixPayoff Qs (psiMatrix D₁ R₁ *ᵥ splitVec eA g)
                (psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).2) := by
              rw [psiMatrix_mulVec_of_mem_tildeDelta_gen hg]
          _ = matrixPayoff (mgFAProjQ Qs)
                (splitVec eA g) (entrRegMatrixSaddle (mgFAProjQ Qs) 0).2 := by
              rw [← matrixPayoff_psi_mul_eq, ← mgFAProjQ_def]
      rw [hL, hR]; exact h0
    · rw [entrRegMatrixValue_hetFAProjQ_eq eA eB Q le_rfl]
      simp only [entrRegMatrixPayoff_def, zero_mul, sub_zero, add_zero] at hvalS ⊢
      rw [show p = unsplitVec eA (psiMatrix D₁ R₁ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).1)
          from rfl,
        show q = unsplitVec eB (psiMatrix D₂ R₂ *ᵥ (entrRegMatrixSaddle (mgFAProjQ Qs) 0).2)
          from rfl]
      nth_rw 1 [show Q = unsplitMat eA eB Qs from (unsplitMat_splitMat eA eB Q).symm]
      rw [matrixPayoff_unsplitMat, ← matrixPayoff_psi_mul_eq, ← mgFAProjQ_def]
      exact hvalS
  · obtain ⟨hm1, hm2⟩ := (thm_Nash_char_func_approx_gen (R₁ := R₁) (R₂ := R₂)
      (M₁ := (1 : Matrix D₁ D₁ ℝ)) (M₂ := (1 : Matrix D₂ D₂ ℝ)) (by simp) (by simp) Qs hτ_pos).1
    have hp_eq : p = unsplitVec eA (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1 := by
      dsimp only [p]; rw [psiMatrix_mulVec_of_mem_tildeDelta_gen hm1.1]
    have hq_eq : q = unsplitVec eB (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2 := by
      dsimp only [q]; rw [psiMatrix_mulVec_of_mem_tildeDelta_gen hm2.1]
    rw [hp_eq, hq_eq, entrRegMatrixValue_hetFAProjQ_eq eA eB Q hτ]
    refine ⟨fun g hg h hh ↦ ?_, ?_⟩
    · rw [← entrRegMatrixPayoff_hetFAProjQ_eq eA eB Q τ (hp_eq ▸ hp_mem) hh,
        ← entrRegMatrixPayoff_hetFAProjQ_eq eA eB Q τ hg (hq_eq ▸ hq_mem)]
      have hg_s : entrRegMatrixPayoff (hetFAProjQ eA eB Q) τ
            (unsplitVec eA (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1) h =
          entrRegMatrixPayoff (mgFAProjQ Qs) τ
            (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1 (splitVec eB h) :=
        calc entrRegMatrixPayoff (hetFAProjQ eA eB Q) τ
              (unsplitVec eA (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1) h
            = entrRegMatrixPayoff (unsplitMat eA eB (mgFAProjQ Qs)) τ
                (unsplitVec eA (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1)
                (unsplitVec eB (splitVec eB h)) := by
              rw [hetFAProjQ_def, unsplitVec_splitVec]
          _ = entrRegMatrixPayoff (mgFAProjQ Qs) τ
                (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1 (splitVec eB h) :=
              entrRegMatrixPayoff_unsplitMat eA eB (mgFAProjQ Qs) τ _ _
      have hh_s : entrRegMatrixPayoff (hetFAProjQ eA eB Q) τ g
            (unsplitVec eB (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2) =
          entrRegMatrixPayoff (mgFAProjQ Qs) τ (splitVec eA g)
            (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2 :=
        calc entrRegMatrixPayoff (hetFAProjQ eA eB Q) τ g
              (unsplitVec eB (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2)
            = entrRegMatrixPayoff (unsplitMat eA eB (mgFAProjQ Qs)) τ
                (unsplitVec eA (splitVec eA g))
                (unsplitVec eB (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2) := by
              rw [hetFAProjQ_def, unsplitVec_splitVec]
          _ = entrRegMatrixPayoff (mgFAProjQ Qs) τ (splitVec eA g)
                (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2 :=
              entrRegMatrixPayoff_unsplitMat eA eB (mgFAProjQ Qs) τ _ _
      rw [hg_s, hh_s]
      exact hs (splitVec eA g) hg.1 (splitVec eB h) hh.1
    · rw [← entrRegMatrixPayoff_hetFAProjQ_eq eA eB Q τ
          (hp_eq ▸ hp_mem) (hq_eq ▸ hq_mem),
        hetFAProjQ_def, entrRegMatrixPayoff_unsplitMat, hvalS]

end StateVaryingFAPolicies

/-! ### 3. State-varying soft Bellman optimality -/

section StateVaryingFAMGBellman

variable {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
variable [Fintype S] [Fintype A] [Fintype B]
variable [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
variable [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]

/-- State-varying FA-projected soft Bellman optimality operator
(`Appendix.tex` `\eqref{eq:soft_bellman_func}`). -/
@[expose] noncomputable def mgFAHetBellmanOp (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  entrRegMatrixValue (hetFAProjQ (e₁ s) (e₂ s) (mgQMat G V s)) τ

/-- Pointwise evaluation formula for `mgFAHetBellmanOp`. -/
@[simp] theorem mgFAHetBellmanOp_apply (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (V : S → ℝ) (s : S) :
    mgFAHetBellmanOp e₁ e₂ G τ V s =
      entrRegMatrixValue (hetFAProjQ (e₁ s) (e₂ s) (mgQMat G V s)) τ := rfl

section BellmanAndOpt
variable [Nonempty A] [Nonempty B]

/-- Monotonicity of `mgFAHetBellmanOp e₁ e₂ G τ` for `τ ≥ 0`. -/
theorem mgFAHetBellmanOp_mono (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    Monotone (mgFAHetBellmanOp e₁ e₂ G τ) := fun _ _ hV s ↦
  entrReg_val_mono_loc hτ (hetFAProjQ_mono (e₁ s) (e₂ s) (mgQMat_mono G hV s))

/-- Sup-norm contraction
`‖mgFAHetBellmanOp e₁ e₂ G τ V₁ - mgFAHetBellmanOp e₁ e₂ G τ V₂‖ ≤ G.γ * ‖V₁ - V₂‖`. -/
theorem norm_mgFAHetBellmanOp_sub_le (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) (V₁ V₂ : S → ℝ) :
    ‖mgFAHetBellmanOp e₁ e₂ G τ V₁ - mgFAHetBellmanOp e₁ e₂ G τ V₂‖ ≤ G.γ * ‖V₁ - V₂‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg G.hγ_nonneg (norm_nonneg _))).mpr fun s ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs, mgFAHetBellmanOp_apply, mgFAHetBellmanOp_apply]
    exact ((entrReg_val_sub_le_loc _ _ hτ).trans
      (by rw [← hetFAProjQ_sub]; exact norm_hetFAProjQ_le (e₁ s) (e₂ s) _)).trans
        (norm_mgQMat_sub_le G V₁ V₂ s)

/-- `mgFAHetBellmanOp e₁ e₂ G τ` is a `G.γ`-contraction on `S → ℝ` for `τ ≥ 0`. -/
theorem contractingWith_mgFAHetBellmanOp (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    ContractingWith (⟨G.γ, G.hγ_nonneg⟩ : ℝ≥0) (mgFAHetBellmanOp e₁ e₂ G τ) :=
  contractingWith_of_norm_le_loc G.hγ_nonneg G.hγ_lt_one (norm_mgFAHetBellmanOp_sub_le e₁ e₂ G hτ)

/-- Optimal in-class regularized state-value `V*_τ` under state-varying linear FA. -/
noncomputable def mgFAHetOptValue (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) : S → ℝ :=
  if hτ : 0 ≤ τ then
    (contractingWith_mgFAHetBellmanOp e₁ e₂ G hτ).fixedPoint (mgFAHetBellmanOp e₁ e₂ G τ)
  else 0

private lemma mgFAHetOptValue_eq_fixedPoint (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    mgFAHetOptValue e₁ e₂ G τ =
      (contractingWith_mgFAHetBellmanOp e₁ e₂ G hτ).fixedPoint (mgFAHetBellmanOp e₁ e₂ G τ) := by
  unfold mgFAHetOptValue; split_ifs; rfl

/-- Optimal in-class Q-value matrix `Q*_τ(s) = Q_{V*_τ}(s)` under state-varying linear FA. -/
@[expose] noncomputable def mgFAHetOptQ (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : Matrix A B ℝ :=
  mgQMat G (mgFAHetOptValue e₁ e₂ G τ) s

/-- Optimal in-class Player 1 policy `g*_τ(·|s) ∈ tildeDeltaHet (e₁ s)`. -/
@[expose] noncomputable def mgFAHetOptPolicyG (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : A → ℝ :=
  unsplitVec (e₁ s) (psiMatrix (D₁ s) (R₁ s) *ᵥ
    (entrRegMatrixSaddle (mgFAProjQ (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s))) τ).1)

/-- Optimal in-class Player 2 policy `h*_τ(·|s) ∈ tildeDeltaHet (e₂ s)`. -/
@[expose] noncomputable def mgFAHetOptPolicyH (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : B → ℝ :=
  unsplitVec (e₂ s) (psiMatrix (D₂ s) (R₂ s) *ᵥ
    (entrRegMatrixSaddle (mgFAProjQ (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s))) τ).2)

/-- Canonical finite-parameter equilibrium `θ*(s)` of Player 1
(`Appendix.tex` `\eqref{eq:def_optimal_sol}`). -/
@[expose] noncomputable def mgFAHetOptTheta (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) : D₁ s → ℝ :=
  onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s)
    (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ
    (splitVec (e₂ s) (mgFAHetOptPolicyH e₁ e₂ G τ s))

/-- Canonical finite-parameter equilibrium `ν*(s)` of Player 2
(`Appendix.tex` `\eqref{eq:def_optimal_sol}`). -/
@[expose] noncomputable def mgFAHetOptNu (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    D₂ s → ℝ :=
  onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s)
    (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ
    (splitVec (e₁ s) (mgFAHetOptPolicyG e₁ e₂ G τ s))

/-- Definitional equality for `mgFAHetOptQ`. -/
theorem mgFAHetOptQ_def (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgFAHetOptQ e₁ e₂ G τ s = mgQMat G (mgFAHetOptValue e₁ e₂ G τ) s := rfl

/-- Definitional equality for `mgFAHetOptPolicyG`. -/
theorem mgFAHetOptPolicyG_def (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgFAHetOptPolicyG e₁ e₂ G τ s = unsplitVec (e₁ s) (psiMatrix (D₁ s) (R₁ s) *ᵥ
      (entrRegMatrixSaddle (mgFAProjQ (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s))) τ).1) :=
  rfl

/-- Definitional equality for `mgFAHetOptPolicyH`. -/
theorem mgFAHetOptPolicyH_def (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgFAHetOptPolicyH e₁ e₂ G τ s = unsplitVec (e₂ s) (psiMatrix (D₂ s) (R₂ s) *ᵥ
      (entrRegMatrixSaddle (mgFAProjQ (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s))) τ).2) :=
  rfl

/-- Definitional equality for `mgFAHetOptTheta`. -/
theorem mgFAHetOptTheta_def (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgFAHetOptTheta e₁ e₂ M₁ G τ s =
      onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s)
        (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ
        (splitVec (e₂ s) (mgFAHetOptPolicyH e₁ e₂ G τ s)) := rfl

/-- Definitional equality for `mgFAHetOptNu`. -/
theorem mgFAHetOptNu_def (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ) (G : ZeroSumMarkovGame S A B) (τ : ℝ) (s : S) :
    mgFAHetOptNu e₁ e₂ M₂ G τ s =
      onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s)
        (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ
        (splitVec (e₁ s) (mgFAHetOptPolicyG e₁ e₂ G τ s)) := rfl

/-- Soft Bellman optimality equation for `mgFAHetOptValue`. -/
theorem mgFAHetOptValue_eq (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) :
    mgFAHetOptValue e₁ e₂ G τ s =
      entrRegMatrixValue (hetFAProjQ (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ :=
  (congrFun (mgFAHetOptValue_eq_fixedPoint e₁ e₂ G hτ ▸
    (contractingWith_mgFAHetBellmanOp e₁ e₂ G hτ).fixedPoint_isFixedPt) s).symm

/-- Uniqueness of the state-varying FA soft Bellman fixed point `mgFAHetOptValue`. -/
theorem mgFAHetOptValue_unique (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) {V : S → ℝ}
    (hV : mgFAHetBellmanOp e₁ e₂ G τ V = V) : V = mgFAHetOptValue e₁ e₂ G τ :=
  mgFAHetOptValue_eq_fixedPoint e₁ e₂ G hτ ▸
    (contractingWith_mgFAHetBellmanOp e₁ e₂ G hτ).fixedPoint_unique hV

/-- Optimal regularized state-varying FA value bounds for possibly unequal `|A| ≤ n, |B| ≤ n`. -/
theorem mgFAHetOptValue_mem_Icc (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℕ) (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (s : S) :
    let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    a0 ≤ mgFAHetOptValue e₁ e₂ G τ s ∧ mgFAHetOptValue e₁ e₂ G τ s ≤ 1 / (1 - G.γ) + b0 ∧
      -(τ * Real.log (n : ℝ) / (1 - G.γ)) ≤ mgFAHetOptValue e₁ e₂ G τ s ∧
      mgFAHetOptValue e₁ e₂ G τ s ≤ (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by
  intro shiftAB a0 b0
  have h1γ := G.one_sub_gamma_pos
  obtain ⟨_, _, ha_lo, hb_hi, ha_step, hb_step, _⟩ :=
    mgHetShift_bounds (A := A) (B := B) G.hγ_lt_one hτ n hA hB
  have hc := contractingWith_mgFAHetBellmanOp e₁ e₂ G hτ
  have hfp : mgFAHetOptValue e₁ e₂ G τ = hc.fixedPoint (mgFAHetBellmanOp e₁ e₂ G τ) :=
    (mgFAHetOptValue_unique e₁ e₂ G hτ hc.fixedPoint_isFixedPt).symm
  let V_lo : S → ℝ := fun _ ↦ a0
  let V_hi : S → ℝ := fun _ ↦ 1 / (1 - G.γ) + b0
  have hV_lo : V_lo ≤ mgFAHetBellmanOp e₁ e₂ G τ V_lo := fun s' ↦ by
    have hQ_Icc : ∀ a b, G.γ * a0 ≤ mgQMat G V_lo s' a b ∧
        mgQMat G V_lo s' a b ≤ 1 + G.γ * a0 := fun a b ↦ by
      rw [mgQMat_apply]
      have hsum : ∑ s'' : S, (G.trans s' a b s'').toReal * V_lo s'' = a0 := by
        simp only [V_lo, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hsum]
      exact ⟨by linarith only [G.reward_nonneg s' a b], by linarith only [G.reward_le_one s' a b]⟩
    have hP_Icc : ∀ a b, G.γ * a0 ≤ hetFAProjQ (e₁ s') (e₂ s') (mgQMat G V_lo s') a b ∧
        hetFAProjQ (e₁ s') (e₂ s') (mgQMat G V_lo s') a b ≤ 1 + G.γ * a0 := fun a b ↦
      hetFAProjQ_mem_Icc (e₁ s') (e₂ s') (fun a' b' ↦ (hQ_Icc a' b').1)
        (fun a' b' ↦ (hQ_Icc a' b').2) a b
    have hval := (entrRegMatrixValue_mem_Icc_het (hetFAProjQ (e₁ s') (e₂ s') (mgQMat G V_lo s')) hτ
      (fun a b ↦ (hP_Icc a b).1) (fun a b ↦ (hP_Icc a b).2)).1
    exact ha_step.trans hval
  have hV_hi : mgFAHetBellmanOp e₁ e₂ G τ V_hi ≤ V_hi := fun s' ↦ by
    have h1_id : 1 + G.γ * (1 / (1 - G.γ)) = 1 / (1 - G.γ) := by field_simp [h1γ.ne']; ring
    have hQ_Icc : ∀ a b, G.γ * (1 / (1 - G.γ) + b0) ≤ mgQMat G V_hi s' a b ∧
        mgQMat G V_hi s' a b ≤ 1 / (1 - G.γ) + G.γ * b0 := fun a b ↦ by
      rw [mgQMat_apply]
      have hsum : ∑ s'' : S, (G.trans s' a b s'').toReal * V_hi s'' = 1 / (1 - G.γ) + b0 := by
        simp only [V_hi, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hsum]
      exact ⟨by linarith only [G.reward_nonneg s' a b],
        by linarith only [G.reward_le_one s' a b, h1_id]⟩
    have hP_Icc : ∀ a b,
        G.γ * (1 / (1 - G.γ) + b0) ≤ hetFAProjQ (e₁ s') (e₂ s') (mgQMat G V_hi s') a b ∧
        hetFAProjQ (e₁ s') (e₂ s') (mgQMat G V_hi s') a b ≤ 1 / (1 - G.γ) + G.γ * b0 := fun a b ↦
      hetFAProjQ_mem_Icc (e₁ s') (e₂ s') (fun a' b' ↦ (hQ_Icc a' b').1)
        (fun a' b' ↦ (hQ_Icc a' b').2) a b
    have hval := (entrRegMatrixValue_mem_Icc_het (hetFAProjQ (e₁ s') (e₂ s') (mgQMat G V_hi s')) hτ
      (fun a b ↦ (hP_Icc a b).1) (fun a b ↦ (hP_Icc a b).2)).2
    exact hval.trans (by linarith only [hb_step])
  have hlo : a0 ≤ mgFAHetOptValue e₁ e₂ G τ s := by
    rw [hfp]; exact mgLe_fixedPoint_of_mono hc (mgFAHetBellmanOp_mono e₁ e₂ G hτ) hV_lo s
  have hhi : mgFAHetOptValue e₁ e₂ G τ s ≤ 1 / (1 - G.γ) + b0 := by
    rw [hfp]; exact mgFixedPoint_le_of_mono hc (mgFAHetBellmanOp_mono e₁ e₂ G hτ) hV_hi s
  have hadd : 1 / (1 - G.γ) + τ * Real.log (n : ℝ) / (1 - G.γ) =
      (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by ring
  exact ⟨hlo, hhi, ha_lo.trans hlo, hhi.trans (by linarith only [hb_hi, hadd])⟩

/-- Optimal regularized state-varying FA `Q`-matrix bounds for possibly unequal
`|A| ≤ n, |B| ≤ n`. -/
theorem mgFAHetOptQ_mem_Icc (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℕ) (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (s : S) :
    let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    (∀ a b, G.γ * a0 ≤ mgFAHetOptQ e₁ e₂ G τ s a b ∧
        mgFAHetOptQ e₁ e₂ G τ s a b ≤ 1 / (1 - G.γ) + G.γ * b0) ∧
      ‖mgFAHetOptQ e₁ e₂ G τ s‖ ≤ (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by
  intro shiftAB a0 b0
  have h1γ := G.one_sub_gamma_pos
  have hn1 : 1 ≤ n := (Nat.succ_le_of_lt (Fintype.card_pos (α := A))).trans hA
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  obtain ⟨ha0, hb0, ha_lo, hb_hi, _, _, _⟩ :=
    mgHetShift_bounds (A := A) (B := B) G.hγ_lt_one hτ n hA hB
  have h1_id : 1 + G.γ * (1 / (1 - G.γ)) = 1 / (1 - G.γ) := by field_simp [h1γ.ne']; ring
  have hIcc : ∀ a b, G.γ * a0 ≤ mgFAHetOptQ e₁ e₂ G τ s a b ∧
      mgFAHetOptQ e₁ e₂ G τ s a b ≤ 1 / (1 - G.γ) + G.γ * b0 := fun a b ↦ by
    rw [mgFAHetOptQ_def, mgQMat_apply]
    have hlo_sum : a0 ≤ ∑ s' : S, (G.trans s a b s').toReal * mgFAHetOptValue e₁ e₂ G τ s' :=
      calc a0 = ∑ s' : S, (G.trans s a b s').toReal * a0 := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ ≤ ∑ s' : S, (G.trans s a b s').toReal * mgFAHetOptValue e₁ e₂ G τ s' :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (mgFAHetOptValue_mem_Icc e₁ e₂ G hτ n hA hB s').1 ENNReal.toReal_nonneg
    have hhi_sum : ∑ s' : S, (G.trans s a b s').toReal * mgFAHetOptValue e₁ e₂ G τ s' ≤
        1 / (1 - G.γ) + b0 :=
      calc ∑ s' : S, (G.trans s a b s').toReal * mgFAHetOptValue e₁ e₂ G τ s'
          ≤ ∑ s' : S, (G.trans s a b s').toReal * (1 / (1 - G.γ) + b0) :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (mgFAHetOptValue_mem_Icc e₁ e₂ G hτ n hA hB s').2.1 ENNReal.toReal_nonneg
        _ = 1 / (1 - G.γ) + b0 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hmul_lo := mul_le_mul_of_nonneg_left hlo_sum G.hγ_nonneg
    have hmul_hi := mul_le_mul_of_nonneg_left hhi_sum G.hγ_nonneg
    exact ⟨by linarith only [G.reward_nonneg s a b, hmul_lo],
      by linarith only [G.reward_le_one s a b, hmul_hi, h1_id]⟩
  refine ⟨hIcc, norm_matrix_le_of_Icc (by positivity) fun a b ↦ ?_⟩
  have hga : -(τ * Real.log (n : ℝ) / (1 - G.γ)) ≤ G.γ * a0 := by
    have h1 : a0 ≤ G.γ * a0 := by nlinarith only [ha0, G.hγ_lt_one]
    linarith only [ha_lo, h1]
  have hgb : G.γ * b0 ≤ τ * Real.log (n : ℝ) / (1 - G.γ) := by
    have h1 : G.γ * b0 ≤ b0 := by nlinarith only [hb0, G.hγ_lt_one]
    linarith only [hb_hi, h1]
  have h1pos : 0 ≤ 1 / (1 - G.γ) := div_nonneg zero_le_one h1γ.le
  have heq : 1 / (1 - G.γ) + τ * Real.log (n : ℝ) / (1 - G.γ) =
      (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by ring
  exact ⟨by linarith only [(hIcc a b).1, hga, h1pos, heq],
    by linarith only [(hIcc a b).2, hgb, heq]⟩

/-- `(mgFAHetOptPolicyG, mgFAHetOptPolicyH)` lie in `tildeDeltaHet` at every state for `τ ≥ 0`. -/
theorem isFAHetMGPolicy_mgFAHetOptPolicy (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s)
    (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s) (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFAHetMGPolicy e₁ (mgFAHetOptPolicyG e₁ e₂ G τ) ∧
      IsFAHetMGPolicy e₂ (mgFAHetOptPolicyH e₁ e₂ G τ) :=
  ⟨fun s ↦ (hetFAProjQ_saddle_on_tildeDelta (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s) hτ).1.1,
   fun s ↦ (hetFAProjQ_saddle_on_tildeDelta (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s) hτ).1.2⟩

/-- For `τ > 0`, `(splitVec (e₁ s) mgFAHetOptPolicyG, splitVec (e₂ s) mgFAHetOptPolicyH)` equals
the saddle point of `mgFAProjQ (splitMat (e₁ s) (e₂ s) (mgFAHetOptQ ... s))`. -/
theorem mgFAHetOptPolicy_eq_saddle (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 < τ) (s : S) :
    let Qs := splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)
    splitVec (e₁ s) (mgFAHetOptPolicyG e₁ e₂ G τ s) = (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1 ∧
      splitVec (e₂ s) (mgFAHetOptPolicyH e₁ e₂ G τ s) = (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2 ∧
      mgFAHetOptPolicyG e₁ e₂ G τ s =
        (entrRegMatrixSaddle (hetFAProjQ (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ).1 ∧
      mgFAHetOptPolicyH e₁ e₂ G τ s =
        (entrRegMatrixSaddle (hetFAProjQ (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)) τ).2 := by
  have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
  have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
  intro Qs
  obtain ⟨hm1, hm2⟩ := (thm_Nash_char_func_approx_gen (R₁ := R₁ s) (R₂ := R₂ s)
    (M₁ := (1 : Matrix (D₁ s) (D₁ s) ℝ)) (M₂ := (1 : Matrix (D₂ s) (D₂ s) ℝ))
    (by simp) (by simp) Qs hτ).1
  have h1 : splitVec (e₁ s) (mgFAHetOptPolicyG e₁ e₂ G τ s) =
      (entrRegMatrixSaddle (mgFAProjQ Qs) τ).1 := by
    rw [mgFAHetOptPolicyG_def, splitVec_unsplitVec]
    exact psiMatrix_mulVec_of_mem_tildeDelta_gen hm1.1
  have h2 : splitVec (e₂ s) (mgFAHetOptPolicyH e₁ e₂ G τ s) =
      (entrRegMatrixSaddle (mgFAProjQ Qs) τ).2 := by
    rw [mgFAHetOptPolicyH_def, splitVec_unsplitVec]
    exact psiMatrix_mulVec_of_mem_tildeDelta_gen hm2.1
  have h3 := entrRegMatrixSaddle_hetFAProjQ_eq (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s) hτ
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h3]; dsimp only
    rw [← h1, unsplitVec_splitVec]
  · rw [h3]; dsimp only
    rw [← h2, unsplitVec_splitVec]

/-- `(mgFAHetOptPolicyG, mgFAHetOptPolicyH)` attains value `mgFAHetOptValue` for all `τ ≥ 0`. -/
theorem mgValue_mgFAHetOptPolicy_eq (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    mgValue G τ (mgFAHetOptPolicyG e₁ e₂ G τ) (mgFAHetOptPolicyH e₁ e₂ G τ) =
      mgFAHetOptValue e₁ e₂ G τ :=
  (mgValue_unique G τ
    (isMGPolicy_of_isFAHetMGPolicy (isFAHetMGPolicy_mgFAHetOptPolicy e₁ e₂ G hτ).1)
    (isMGPolicy_of_isFAHetMGPolicy (isFAHetMGPolicy_mgFAHetOptPolicy e₁ e₂ G hτ).2) <|
    funext fun s ↦ by
      rw [mgEvalOp_apply_loc, mgFAHetOptValue_eq e₁ e₂ G hτ s]
      exact (hetFAProjQ_saddle_on_tildeDelta (e₁ s) (e₂ s)
        (mgFAHetOptQ e₁ e₂ G τ s) hτ).2.2).symm

/-- One-step approximate state-varying FA soft Bellman Q-contraction. -/
theorem norm_mgQMat_sub_mgFAHetOptQ_le (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    (Q : S → Matrix A B ℝ) (V' : S → ℝ) {εv εQ : ℝ} (hεv : 0 ≤ εv) (hεQ : 0 ≤ εQ)
    (hV' : ∀ s, |V' s - entrRegMatrixValue (hetFAProjQ (e₁ s) (e₂ s) (Q s)) τ| ≤ εv)
    (hQ : ∀ s, ‖Q s - mgFAHetOptQ e₁ e₂ G τ s‖ ≤ εQ) (s : S) :
    ‖mgQMat G V' s - mgFAHetOptQ e₁ e₂ G τ s‖ ≤ G.γ * (εv + εQ) := by
  have hdiff : ∀ s',
      |entrRegMatrixValue (hetFAProjQ (e₁ s') (e₂ s') (Q s')) τ -
          mgFAHetOptValue e₁ e₂ G τ s'| ≤ εQ := fun s' ↦ by
    rw [mgFAHetOptValue_eq e₁ e₂ G hτ s']
    exact ((entrReg_val_sub_le_loc _ _ hτ).trans
      (by rw [← hetFAProjQ_sub]; exact norm_hetFAProjQ_le (e₁ s') (e₂ s') _)).trans (hQ s')
  have h1 : ‖V' - mgFAHetOptValue e₁ e₂ G τ‖ ≤ εv + εQ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg hεv hεQ)).mpr fun s' ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      linarith [abs_sub_le (V' s') (entrRegMatrixValue (hetFAProjQ (e₁ s') (e₂ s') (Q s')) τ)
        (mgFAHetOptValue e₁ e₂ G τ s'), hV' s', hdiff s']
  exact (norm_mgQMat_sub_le G V' (mgFAHetOptValue e₁ e₂ G τ) s).trans
    (mul_le_mul_of_nonneg_left h1 G.hγ_nonneg)

end BellmanAndOpt

end StateVaryingFAMGBellman

end Papers.arxiv_2210_12812
