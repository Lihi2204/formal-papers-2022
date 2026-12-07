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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2210_12812.TabularMatrixONPG

/-!
# Symmetric Optimistic NPG for Matrix Games with Linear Function Approximation

Formalization of Section 4 and Appendix C of Pattathil, Zhang, and Ozdaglar, *Symmetric
(Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v2`).

## Main declarations

* `featureMatrix`, `logLinearPolicy`, `IsEpsInClassMatrixNE`, `IsInClassMatrixNE`,
  `IsRegInClassMatrixNE`: log-linear softmax policy parameterization under Assumption 4.1
  (`Φ = [M | 0]` with invertible `M`) and `ε`-in-class Nash equilibrium (Definition 4.3).
* `tildeDelta`, `tildeDeltaPos`, `convex_tildeDelta`, `isCompact_tildeDelta`,
  `lemma_char_func_approx_range`, `lemma_char_func_approx_closure`,
  `lemma_char_func_approx_saddle_equiv`: exact characterization of the realizable log-linear policy
  class and equivalence to the constrained minimax problem (Lemma 4.4).
* `psiMatrix`, `psiMatrix_transpose`, `psiMatrix_mul_self`, `psiMatrix_mulVec_of_mem_tildeDelta`,
  `norm_psi_mul_Q_mul_psi_le`, `thm_Nash_char_func_approx`: existence, uniqueness in policy space,
  softmax characterization, and full-simplex equivalence via `Ψᵀ Q Ψ` (Theorem 4.5).
* `pTildeMatrix`, `leftInvBlock`, `pinv_featureMatrix_eq_leftInvBlock`,
  `leftInvBlock_mul_psiMatrix_transpose`, `onpgFAStep`, `onpgFAIter`,
  `onpgFA_policy_eq_tabular_psi`: Algorithm 2 (Optimistic NPG with linear function approximation)
  and its exact policy-space equivalence to tabular ONPG on `Ψ₁ᵀ Q Ψ₂`.
* `onpgFALimitTheta`, `onpgFALimitNu`, `logLinearPolicy_onpgFALimit_eq`,
  `prop_algo_lin_func_approx_kl`, `prop_algo_lin_func_approx_frob`,
  `prop_algo_lin_func_approx_linf`: policy KL and last-iterate parameter convergence of Algorithm 2
  (Proposition 4.6, with the exact feature-inverse factor repaired).
* `cor_fa_matrix_connect_unreg`, `cor_fa_matrix_connect_unreg_log`: reduction and explicit
  logarithmic iteration complexity for an `ε`-in-class Nash equilibrium of the unregularized
  matrix game under linear function approximation (Corollary 4.7).

## Source correspondence

`FA_Matrix.tex` (Section 4: `ass:full_rank`,
`def:para_eps_NE_FA_matrix`, `lemma:char_func_approx`, `thm:Nash_char_func_approx`,
`eq:lemma:algo_lin_func_approx`, FA Matrix Corollary) and
`Appendix.tex` (Appendix C: `alg:optimistic_npg_func`, proofs of
`lemma:char_func_approx`, `thm:Nash_char_func_approx`, and `eq:lemma:algo_lin_func_approx`).

## Formalization Notes

Proposition 4.6 (`FA_Matrix.tex` lines 166–173; `Appendix.tex` lines 593–627) asserts that
Algorithm 2 inherits the exact parameter convergence constant `C` of Theorem 3.4, omitting the norm
of the feature-matrix left-inverse operator `[(Mᵀ)⁻¹ | 0] P̃`. Scaling `M ↦ c M` scales
`‖θ_t - θ*‖²` by `c⁻²`, so the convergence constant necessarily depends on `[(Mᵀ)⁻¹ | 0] P̃ Q`. We
prove the sharp repaired `ℓ²` and `ℓ∞` bounds (`prop_algo_lin_func_approx_frob`,
`prop_algo_lin_func_approx_linf`) incorporating `matrixFrobSq ([(Mᵀ)⁻¹ | 0] P̃ Q)` and
`‖[(Mᵀ)⁻¹ | 0] P̃ Q‖`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology ProbabilityTheory MeasureTheory InformationTheory GameTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Feature matrix, log-linear policies, and in-class Nash equilibrium -/

section Setup
variable {D R D₁ R₁ D₂ R₂ : Type*}
variable [Fintype D] [Fintype D₁] [Fintype R₁] [Fintype D₂] [Fintype R₂]

/-- Feature matrix `Φ = [M | 0] ∈ ℝ^{D × (D ⊕ R)}` of Assumption 4.1 (`ass:full_rank`,
`FA_Matrix.tex` lines 36–39), where the action space `D ⊕ R` splits into `|D|` essential actions
and `|R|` redundant actions. -/
@[expose] def featureMatrix (M : Matrix D D ℝ) : Matrix D (D ⊕ R) ℝ :=
  Matrix.of fun i a ↦ match a with
    | Sum.inl j => M i j
    | Sum.inr _ => 0

/-- Evaluation of `Φᵀ *ᵥ θ` on an essential action `Sum.inl j` equals `(Mᵀ *ᵥ θ) j`. -/
@[simp] theorem featureMatrix_transpose_mulVec_inl (M : Matrix D D ℝ) (θ : D → ℝ) (j : D) :
    ((featureMatrix (R := R) M)ᵀ *ᵥ θ) (Sum.inl j) = (Mᵀ *ᵥ θ) j := rfl

/-- Evaluation of `Φᵀ *ᵥ θ` on a redundant action `Sum.inr r` equals `0`. -/
@[simp] theorem featureMatrix_transpose_mulVec_inr (M : Matrix D D ℝ) (θ : D → ℝ) (r : R) :
    ((featureMatrix (R := R) M)ᵀ *ᵥ θ) (Sum.inr r) = 0 := by
  simp [featureMatrix, Matrix.mulVec, dotProduct]

/-- `Φ * Φᵀ = M * Mᵀ` for `Φ = [M | 0]` (`Appendix.tex` line 614). -/
theorem featureMatrix_mul_transpose [Fintype R] (M : Matrix D D ℝ) :
    featureMatrix (R := R) M * (featureMatrix (R := R) M)ᵀ = M * Mᵀ := by
  ext i k
  simp [featureMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

/-- When `M` is invertible (`IsUnit M.det`, Assumption 4.1), `Φᵀ *ᵥ ·` is injective (full column
rank of `Φᵀ`, equivalently full row rank of `Φ`). -/
theorem featureMatrix_transpose_mulVec_injective [DecidableEq D] {M : Matrix D D ℝ}
    (hM : IsUnit M.det) :
    Function.Injective (fun θ : D → ℝ ↦ (featureMatrix (R := R) M)ᵀ *ᵥ θ) := by
  intro θ₁ θ₂ h
  have hMT : IsUnit (Mᵀ).det := by rwa [Matrix.det_transpose]
  have h1 : Mᵀ *ᵥ θ₁ = Mᵀ *ᵥ θ₂ := by
    ext j
    simpa [featureMatrix_transpose_mulVec_inl] using congrFun h (Sum.inl j)
  have h2 := congrArg ((Mᵀ)⁻¹ *ᵥ ·) h1
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT] using h2

variable [Fintype R]

/-- Log-linear softmax policy `g_θ = softmax (Φᵀ *ᵥ θ)` under feature matrix `Φ = [M | 0]`
(`FA_Matrix.tex` line 20). -/
@[expose] noncomputable def logLinearPolicy (M : Matrix D D ℝ) (θ : D → ℝ) : D ⊕ R → ℝ :=
  softmax ((featureMatrix (R := R) M)ᵀ *ᵥ θ)

/-- Definitional equality for `logLinearPolicy`. -/
theorem logLinearPolicy_def (M : Matrix D D ℝ) (θ : D → ℝ) :
    logLinearPolicy (R := R) M θ = softmax ((featureMatrix (R := R) M)ᵀ *ᵥ θ) := rfl

/-- Definition 4.3 (`def:para_eps_NE_FA_matrix`, `FA_Matrix.tex` lines 69–75):
`(θ̃, ν̃)` is an `ε`-in-class Nash equilibrium of the unregularized matrix game `Q` under
log-linear function approximation iff
`g_{θ̃}ᵀ Q h_ν - ε ≤ g_{θ̃}ᵀ Q h_{ν̃} ≤ g_θᵀ Q h_{ν̃} + ε` for all `θ ∈ ℝ^{D₁}`, `ν ∈ ℝ^{D₂}`. -/
@[expose] def IsEpsInClassMatrixNE (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (ε : ℝ) (θTilde : D₁ → ℝ) (νTilde : D₂ → ℝ) : Prop :=
  ∀ (θ : D₁ → ℝ) (ν : D₂ → ℝ),
    matrixPayoff Q (logLinearPolicy (R := R₁) M₁ θTilde) (logLinearPolicy (R := R₂) M₂ ν) - ε ≤
        matrixPayoff Q (logLinearPolicy (R := R₁) M₁ θTilde) (logLinearPolicy (R := R₂) M₂ νTilde) ∧
      matrixPayoff Q (logLinearPolicy (R := R₁) M₁ θTilde) (logLinearPolicy (R := R₂) M₂ νTilde) ≤
        matrixPayoff Q (logLinearPolicy (R := R₁) M₁ θ) (logLinearPolicy (R := R₂) M₂ νTilde) + ε

/-- Exact (`ε = 0`) in-class Nash equilibrium of the unregularized matrix game (`FA_Matrix.tex`
Definition 4.3). -/
@[expose] def IsInClassMatrixNE (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (θStar : D₁ → ℝ) (νStar : D₂ → ℝ) : Prop :=
  IsEpsInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q 0 θStar νStar

/-- In-class Nash equilibrium of the entropy-regularized matrix game with function approximation
(`FA_Matrix.tex`, Eq. (4.3)). -/
@[expose] def IsRegInClassMatrixNE (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (θStar : D₁ → ℝ) (νStar : D₂ → ℝ) : Prop :=
  ∀ (θ : D₁ → ℝ) (ν : D₂ → ℝ),
    entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ θStar) (logLinearPolicy (R := R₂) M₂ ν) ≤
        entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ θStar)
          (logLinearPolicy (R := R₂) M₂ νStar) ∧
      entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ θStar)
          (logLinearPolicy (R := R₂) M₂ νStar) ≤
        entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ θ)
          (logLinearPolicy (R := R₂) M₂ νStar)

end Setup

/-! ### 2. Lemma 4.4: Characterization of the realizable policy set `Δ̃` -/

/-- Constrained simplex `Δ̃ = {μ ∈ Δ(D ⊕ R) | ∀ r₁ r₂, μ (inr r₁) = μ (inr r₂)}`
(`FA_Matrix.tex`, Eq. (4.5)). -/
@[expose] def tildeDelta (D R : Type*) [Fintype D] [Fintype R] : Set (D ⊕ R → ℝ) :=
  {μ | IsProbDist μ ∧ ∀ r₁ r₂ : R, μ (Sum.inr r₁) = μ (Sum.inr r₂)}

/-- Strictly positive relative interior `Δ̃₊ = {μ ∈ Δ̃ | ∀ a, 0 < μ a}` of `tildeDelta`. -/
@[expose] def tildeDeltaPos (D R : Type*) [Fintype D] [Fintype R] : Set (D ⊕ R → ℝ) :=
  {μ | μ ∈ tildeDelta D R ∧ ∀ a : D ⊕ R, 0 < μ a}

section RealizableClass
variable {D R D₁ R₁ D₂ R₂ : Type*}
variable [Fintype D] [Fintype R] [Fintype D₁] [Fintype R₁] [Fintype D₂] [Fintype R₂]

/-- `tildeDelta D R` is convex (`FA_Matrix.tex` Lemma 4.4). -/
theorem convex_tildeDelta : Convex ℝ (tildeDelta D R) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  refine ⟨GameTheory.convex_isProbDist hμ₁.1 hμ₂.1 ha hb hab, fun r₁ r₂ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ₁.2 r₁ r₂, hμ₂.2 r₁ r₂]

/-- `tildeDelta D R` is closed (`Appendix.tex` line 496). -/
theorem isClosed_tildeDelta : IsClosed (tildeDelta D R) := by
  have h1 : IsClosed {μ : D ⊕ R → ℝ | IsProbDist μ} := GameTheory.isClosed_isProbDist
  have h2 : IsClosed {μ : D ⊕ R → ℝ | ∀ r₁ r₂ : R, μ (Sum.inr r₁) = μ (Sum.inr r₂)} := by
    have heq : {μ : D ⊕ R → ℝ | ∀ r₁ r₂ : R, μ (Sum.inr r₁) = μ (Sum.inr r₂)} =
        ⋂ r₁ : R, ⋂ r₂ : R, {μ : D ⊕ R → ℝ | μ (Sum.inr r₁) = μ (Sum.inr r₂)} := by
      ext μ; simp
    rw [heq]
    exact isClosed_iInter fun r₁ ↦ isClosed_iInter fun r₂ ↦
      isClosed_eq (continuous_apply _) (continuous_apply _)
  exact h1.inter h2

/-- `tildeDelta D R` is compact. -/
theorem isCompact_tildeDelta : IsCompact (tildeDelta D R) :=
  GameTheory.isCompact_isProbDist.of_isClosed_subset isClosed_tildeDelta (fun _ h ↦ h.1)

/-- Every log-linear policy `logLinearPolicy M θ` lies in `tildeDeltaPos D R` (and hence in
`tildeDelta D R`). -/
theorem logLinearPolicy_mem_tildeDeltaPos [Nonempty R] (M : Matrix D D ℝ) (θ : D → ℝ) :
    logLinearPolicy (R := R) M θ ∈ tildeDeltaPos D R := by
  have : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  refine ⟨⟨isProbDist_softmax _, fun r₁ r₂ ↦ ?_⟩, softmax_pos _⟩
  simp [logLinearPolicy_def, softmax_apply]

/-- **Lemma 4.4 (`lemma:char_func_approx`, exact finite-parameter image)**: under Assumption 4.1
(`IsUnit M.det`) with `[Nonempty R]`, the finite-parameter log-linear policy class
`Set.range (logLinearPolicy M)` equals the strictly positive relative interior
`tildeDeltaPos D R`. -/
theorem lemma_char_func_approx_range [DecidableEq D] [Nonempty R] {M : Matrix D D ℝ}
    (hM : IsUnit M.det) :
    Set.range (logLinearPolicy (R := R) M) = tildeDeltaPos D R := by
  have : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  ext μ
  constructor
  · rintro ⟨θ, rfl⟩
    exact logLinearPolicy_mem_tildeDeltaPos M θ
  · rintro ⟨⟨hprob, heq⟩, hpos⟩
    have hMT : IsUnit (Mᵀ).det := by rwa [Matrix.det_transpose]
    let r₀ : R := Classical.arbitrary R
    let u : D → ℝ := fun j ↦ Real.log (μ (Sum.inl j)) - Real.log (μ (Sum.inr r₀))
    let θ : D → ℝ := (Mᵀ)⁻¹ *ᵥ u
    refine ⟨θ, ?_⟩
    have hvec : (featureMatrix (R := R) M)ᵀ *ᵥ θ =
        fun a ↦ Real.log (μ a) + (-Real.log (μ (Sum.inr r₀))) := by
      ext a
      cases a with
      | inl j =>
        have hmul : Mᵀ *ᵥ θ = u := by
          simp [θ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMT]
        simp only [featureMatrix_transpose_mulVec_inl, hmul, u]; ring
      | inr r =>
        simp only [featureMatrix_transpose_mulVec_inr, heq r r₀]; ring
    rw [logLinearPolicy_def, hvec, softmax_add_const, softmax_log_eq hprob hpos]

/-- **Lemma 4.4 (`lemma:char_func_approx`, closure)**: under Assumption 4.1 (`IsUnit M.det`) with
`[Nonempty R]`, the closure of `Set.range (logLinearPolicy M)` is the entire compact convex set
`tildeDelta D R`. -/
theorem lemma_char_func_approx_closure [DecidableEq D] [Nonempty R] {M : Matrix D D ℝ}
    (hM : IsUnit M.det) :
    closure (Set.range (logLinearPolicy (R := R) M)) = tildeDelta D R := by
  have : Nonempty (D ⊕ R) := ⟨Sum.inr (Classical.arbitrary R)⟩
  rw [lemma_char_func_approx_range hM]
  apply subset_antisymm
  · exact isClosed_tildeDelta.closure_subset_iff.mpr (fun _ h ↦ h.1)
  · intro μ hμ
    let u : D ⊕ R → ℝ := fun _ ↦ (Fintype.card (D ⊕ R) : ℝ)⁻¹
    have hu_prob : IsProbDist u := GameTheory.isProbDist_uniform
    have hu_pos : ∀ a : D ⊕ R, 0 < u a := fun _ ↦
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hu_mem : u ∈ tildeDelta D R := ⟨hu_prob, fun _ _ ↦ rfl⟩
    let seq : ℕ → D ⊕ R → ℝ := fun k ↦
      (1 - ((k : ℝ) + 2)⁻¹) • μ + ((k : ℝ) + 2)⁻¹ • u
    have hmem : ∀ k, seq k ∈ tildeDeltaPos D R := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have hk_lt1 : ((k : ℝ) + 2)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨convex_tildeDelta hμ hu_mem (by linarith) hk_pos.le (by ring), fun a ↦ ?_⟩
      simp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ (1 - ((k : ℝ) + 2)⁻¹) * μ a := mul_nonneg (by linarith) (hμ.1.nonneg a)
      have h2 : 0 < ((k : ℝ) + 2)⁻¹ * u a := mul_pos hk_pos (hu_pos a)
      linarith
    have hlim_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto seq atTop (𝓝 μ) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • μ) atTop
          (𝓝 (((1 : ℝ) - 0) • μ)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_inv).smul_const μ
      have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ • u) atTop (𝓝 ((0 : ℝ) • u)) :=
        hlim_inv.smul_const u
      simpa [seq] using h1.add h2
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr fun x ↦ by simp [Finset.sum_insert ha]

/-- Continuity of `entrRegMatrixPayoff Q τ` in the first argument. -/
private lemma continuous_entrRegMatrixPayoff_left (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ)
    (h : D₂ ⊕ R₂ → ℝ) :
    Continuous (fun g : D₁ ⊕ R₁ → ℝ ↦ entrRegMatrixPayoff Q τ g h) := by
  simp only [entrRegMatrixPayoff_def, matrixPayoff_def]
  have h1 : Continuous (fun g : D₁ ⊕ R₁ → ℝ ↦ ∑ a, ∑ b, g a * Q a b * h b) :=
    continuous_sum_real _ _ fun a _ ↦ continuous_sum_real _ _ fun b _ ↦
      ((continuous_apply a).mul continuous_const).mul continuous_const
  exact (h1.sub (continuous_const.mul continuous_shannonEntropy)).add continuous_const

/-- Continuity of `entrRegMatrixPayoff Q τ` in the second argument. -/
private lemma continuous_entrRegMatrixPayoff_right (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ)
    (g : D₁ ⊕ R₁ → ℝ) :
    Continuous (fun h : D₂ ⊕ R₂ → ℝ ↦ entrRegMatrixPayoff Q τ g h) := by
  simp only [entrRegMatrixPayoff_def, matrixPayoff_def]
  have h1 : Continuous (fun h : D₂ ⊕ R₂ → ℝ ↦ ∑ a, ∑ b, g a * Q a b * h b) :=
    continuous_sum_real _ _ fun a _ ↦ continuous_sum_real _ _ fun b _ ↦
      continuous_const.mul (continuous_apply b)
  exact (h1.sub continuous_const).add (continuous_const.mul continuous_shannonEntropy)

/-- **Lemma 4.4 (`lemma:char_func_approx`, saddle-point equivalence)**: under Assumption 4.1,
`(θ*, ν*)` is a regularized in-class NE (`IsRegInClassMatrixNE M₁ M₂ Q τ θ* ν*`) iff
`(logLinearPolicy M₁ θ*, logLinearPolicy M₂ ν*)` is a saddle point of `entrRegMatrixPayoff Q τ`
on `tildeDelta D₁ R₁ × tildeDelta D₂ R₂`. -/
theorem lemma_char_func_approx_saddle_equiv [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (θStar : D₁ → ℝ) (νStar : D₂ → ℝ) :
    IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θStar νStar ↔
      IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂) (entrRegMatrixPayoff Q τ)
        (logLinearPolicy (R := R₁) M₁ θStar) (logLinearPolicy (R := R₂) M₂ νStar) := by
  set gStar := logLinearPolicy (R := R₁) M₁ θStar
  set hStar := logLinearPolicy (R := R₂) M₂ νStar
  constructor
  · intro hne g hg h hh
    have hupper : entrRegMatrixPayoff Q τ gStar h ≤ entrRegMatrixPayoff Q τ gStar hStar := by
      have hsub : Set.range (logLinearPolicy (R := R₂) M₂) ⊆
          {q | entrRegMatrixPayoff Q τ gStar q ≤ entrRegMatrixPayoff Q τ gStar hStar} := by
        rintro _ ⟨ν, rfl⟩; exact (hne θStar ν).1
      have hcl : IsClosed
          {q | entrRegMatrixPayoff Q τ gStar q ≤ entrRegMatrixPayoff Q τ gStar hStar} :=
        isClosed_le (continuous_entrRegMatrixPayoff_right Q τ gStar) continuous_const
      have hmem : h ∈ closure (Set.range (logLinearPolicy (R := R₂) M₂)) := by
        rwa [lemma_char_func_approx_closure hM₂]
      exact hcl.closure_subset_iff.mpr hsub hmem
    have hlower : entrRegMatrixPayoff Q τ gStar hStar ≤ entrRegMatrixPayoff Q τ g hStar := by
      have hsub : Set.range (logLinearPolicy (R := R₁) M₁) ⊆
          {p | entrRegMatrixPayoff Q τ gStar hStar ≤ entrRegMatrixPayoff Q τ p hStar} := by
        rintro _ ⟨θ, rfl⟩; exact (hne θ νStar).2
      have hcl : IsClosed
          {p | entrRegMatrixPayoff Q τ gStar hStar ≤ entrRegMatrixPayoff Q τ p hStar} :=
        isClosed_le continuous_const (continuous_entrRegMatrixPayoff_left Q τ hStar)
      have hmem : g ∈ closure (Set.range (logLinearPolicy (R := R₁) M₁)) := by
        rwa [lemma_char_func_approx_closure hM₁]
      exact hcl.closure_subset_iff.mpr hsub hmem
    exact hupper.trans hlower
  · intro hs θ ν
    have hgS : gStar ∈ tildeDelta D₁ R₁ := (logLinearPolicy_mem_tildeDeltaPos M₁ θStar).1
    have hhS : hStar ∈ tildeDelta D₂ R₂ := (logLinearPolicy_mem_tildeDeltaPos M₂ νStar).1
    have hg : logLinearPolicy (R := R₁) M₁ θ ∈ tildeDelta D₁ R₁ :=
      (logLinearPolicy_mem_tildeDeltaPos M₁ θ).1
    have hh : logLinearPolicy (R := R₂) M₂ ν ∈ tildeDelta D₂ R₂ :=
      (logLinearPolicy_mem_tildeDeltaPos M₂ ν).1
    exact ⟨hs gStar hgS _ hh, hs _ hg hStar hhS⟩

end RealizableClass

/-! ### 3. Theorem 4.5: Invariant projector `Ψ` and in-class NE characterization -/

/-- Invariant averaging matrix `Ψ ∈ ℝ^{(D ⊕ R) × (D ⊕ R)}` (`FA_Matrix.tex`, Eq. (4.7)):
identity on `D × D`, uniform `(1 / |R|)` on `R × R`, and `0` elsewhere. -/
@[expose] noncomputable def psiMatrix (D R : Type*) [Fintype R] [DecidableEq D] :
    Matrix (D ⊕ R) (D ⊕ R) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inr _, Sum.inr _ => (Fintype.card R : ℝ)⁻¹
    | _, _ => 0

/-- `psiMatrix D R` is symmetric: `Ψᵀ = Ψ`. -/
@[simp] theorem psiMatrix_transpose {D R : Type*} [Fintype R] [DecidableEq D] :
    (psiMatrix D R)ᵀ = psiMatrix D R := by
  ext a b
  cases a <;> cases b <;> simp [psiMatrix, eq_comm]

section NashCharacterization
variable {D R D₁ R₁ D₂ R₂ : Type*}
variable [Fintype D] [Fintype R] [Fintype D₁] [Fintype R₁] [Fintype D₂] [Fintype R₂]

/-- `psiMatrix D R` is idempotent: `Ψ * Ψ = Ψ` when `[Nonempty R]`. -/
theorem psiMatrix_mul_self [DecidableEq D] [Nonempty R] :
    psiMatrix D R * psiMatrix D R = psiMatrix D R := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [psiMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
    | inr r => simp [psiMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  | inr r₁ =>
    cases b with
    | inl j => simp [psiMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
    | inr r₂ =>
      simp only [psiMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type, mul_zero,
        Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hR]

/-- Evaluation of `Ψ *ᵥ v` on `Sum.inl i` equals `v (Sum.inl i)`. -/
@[simp] theorem psiMatrix_mulVec_inl [DecidableEq D] (v : D ⊕ R → ℝ) (i : D) :
    (psiMatrix D R *ᵥ v) (Sum.inl i) = v (Sum.inl i) := by
  simp [psiMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Evaluation of `Ψ *ᵥ v` on `Sum.inr r` equals the average `(1 / |R|) ∑ r', v (Sum.inr r')`. -/
@[simp] theorem psiMatrix_mulVec_inr [DecidableEq D] (v : D ⊕ R → ℝ) (r : R) :
    (psiMatrix D R *ᵥ v) (Sum.inr r) = (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, v (Sum.inr r') := by
  simp [psiMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum]

/-- `Ψ` fixes every distribution `μ ∈ tildeDelta D R` (`FA_Matrix.tex` line 130). -/
theorem psiMatrix_mulVec_of_mem_tildeDelta [DecidableEq D] [Nonempty R]
    {μ : D ⊕ R → ℝ} (hμ : μ ∈ tildeDelta D R) :
    psiMatrix D R *ᵥ μ = μ := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext a
  cases a with
  | inl i => simp
  | inr r =>
    rw [psiMatrix_mulVec_inr]
    have hsum : ∑ r' : R, μ (Sum.inr r') = (Fintype.card R : ℝ) * μ (Sum.inr r) := by
      rw [Finset.sum_congr rfl fun r' _ ↦ hμ.2 r' r, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]

/-- Every row of `psiMatrix D R` is a probability distribution on `D ⊕ R`. -/
theorem isProbDist_psiMatrix_row [DecidableEq D] [Nonempty R] (a : D ⊕ R) :
    IsProbDist (psiMatrix D R a) := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  cases a with
  | inl i =>
    refine isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
    · cases b with
      | inl j => simp only [psiMatrix, Matrix.of_apply]; split_ifs <;> norm_num
      | inr _ => simp [psiMatrix]
    · simp [psiMatrix, Fintype.sum_sum_type]
  | inr r =>
    refine isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
    · cases b with
      | inl _ => simp [psiMatrix]
      | inr _ => exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · simp only [psiMatrix, Matrix.of_apply, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hR

/-- `matrixPayoff (Ψ₁ᵀ * Q * Ψ₂) g h = matrixPayoff Q (Ψ₁ *ᵥ g) (Ψ₂ *ᵥ h)`. -/
theorem matrixPayoff_psi_mul_eq [DecidableEq D₁] [DecidableEq D₂]
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (g : D₁ ⊕ R₁ → ℝ) (h : D₂ ⊕ R₂ → ℝ) :
    matrixPayoff ((psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂) g h =
      matrixPayoff Q (psiMatrix D₁ R₁ *ᵥ g) (psiMatrix D₂ R₂ *ᵥ h) := by
  rw [matrixPayoff_eq_vecInner_mulVec, matrixPayoff_eq_vecInner_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdot : ∀ (u v : D₁ ⊕ R₁ → ℝ), vecInner u v = u ⬝ᵥ v := fun _ _ ↦ rfl
  rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- On `tildeDelta D₁ R₁ × tildeDelta D₂ R₂`, the payoffs of `Q` and `Ψ₁ᵀ * Q * Ψ₂` coincide. -/
theorem matrixPayoff_psi_eq_of_mem_tildeDelta [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ)
    {g : D₁ ⊕ R₁ → ℝ} {h : D₂ ⊕ R₂ → ℝ}
    (hg : g ∈ tildeDelta D₁ R₁) (hh : h ∈ tildeDelta D₂ R₂) :
    matrixPayoff ((psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂) g h = matrixPayoff Q g h := by
  rw [matrixPayoff_psi_mul_eq, psiMatrix_mulVec_of_mem_tildeDelta hg,
    psiMatrix_mulVec_of_mem_tildeDelta hh]

/-- Entrywise sup-norm contraction `‖Ψ₁ᵀ * Q * Ψ₂‖ ≤ ‖Q‖`: averaging with `Ψ₁ᵀ` and `Ψ₂` never
increases the max entry norm of `Q`. -/
theorem norm_psi_mul_Q_mul_psi_le [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) :
    ‖(psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂‖ ≤ ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun b ↦ ?_
  rw [Real.norm_eq_abs, psiMatrix_transpose]
  have hentry : ((psiMatrix D₁ R₁ * Q * psiMatrix D₂ R₂) a b) =
      ∑ a' : D₁ ⊕ R₁, ∑ b' : D₂ ⊕ R₂,
        psiMatrix D₁ R₁ a a' * Q a' b' * psiMatrix D₂ R₂ b b' := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hsym : psiMatrix D₂ R₂ b' b = psiMatrix D₂ R₂ b b' := by
      have := congrFun (congrFun (psiMatrix_transpose (D := D₂) (R := R₂)) b) b'
      simpa using this
    rw [hsym]
  rw [hentry]
  exact GameTheory.abs_bilin_le_norm Q (isProbDist_psiMatrix_row a) (isProbDist_psiMatrix_row b)

/-- **Theorem 4.5 (`thm:Nash_char_func_approx`, `FA_Matrix.tex` lines 105–126)**:
under Assumption 4.1 (`IsUnit M₁.det`, `IsUnit M₂.det`) with `[Nonempty R₁] [Nonempty R₂]` and
`τ > 0`, let `Q̃ := Ψ₁ᵀ * Q * Ψ₂` and `(g*, h*) := entrRegMatrixSaddle Q̃ τ` be the unique full-
simplex saddle point of `entrRegMatrixPayoff Q̃ τ`. Then:
1. `(g*, h*) ∈ tildeDeltaPos D₁ R₁ × tildeDeltaPos D₂ R₂` is the unique saddle point of
   `entrRegMatrixPayoff Q τ` on `tildeDelta D₁ R₁ × tildeDelta D₂ R₂`.
2. An in-class NE `(θ*, ν*)` of `entrRegMatrixPayoff Q τ` exists.
3. Every in-class NE `(θ, ν)` of `entrRegMatrixPayoff Q τ` satisfies
   `logLinearPolicy M₁ θ = g*`, `logLinearPolicy M₂ ν = h*`, the softmax fixed-point equations
   `g_θ = softmax (-Q̃ *ᵥ h_ν / τ)` and `h_ν = softmax (Q̃ᵀ *ᵥ g_θ / τ)`, and attains the exact
   minimax value `entrRegMatrixValue Q̃ τ` of the full-simplex game with matrix `Q̃`. -/
theorem thm_Nash_char_func_approx [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let zStar := entrRegMatrixSaddle Qtilde τ
    (zStar.1 ∈ tildeDeltaPos D₁ R₁ ∧ zStar.2 ∈ tildeDeltaPos D₂ R₂) ∧
    (∃ θStar νStar, IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θStar νStar) ∧
    (∀ θ ν, IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θ ν →
      logLinearPolicy (R := R₁) M₁ θ = zStar.1 ∧
      logLinearPolicy (R := R₂) M₂ ν = zStar.2 ∧
      logLinearPolicy (R := R₁) M₁ θ =
        softmax (fun a ↦ -(Qtilde *ᵥ logLinearPolicy (R := R₂) M₂ ν) a / τ) ∧
      logLinearPolicy (R := R₂) M₂ ν =
        softmax (fun b ↦ (Qtildeᵀ *ᵥ logLinearPolicy (R := R₁) M₁ θ) b / τ) ∧
      entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) M₁ θ) (logLinearPolicy (R := R₂) M₂ ν) =
        entrRegMatrixValue Qtilde τ) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro Qtilde zStar
  obtain ⟨hgS_prob, hhS_prob, hs_full⟩ := entrRegMatrixSaddle_spec Qtilde hτ.le
  obtain ⟨hgS_sm, hhS_sm⟩ :=
    (entrRegMatrixPayoff_saddle_iff_softmax Qtilde hτ hgS_prob hhS_prob).mp hs_full
  have hgS_mem : zStar.1 ∈ tildeDeltaPos D₁ R₁ := by
    refine ⟨⟨hgS_prob, fun r₁ r₂ ↦ ?_⟩, fun a ↦ by rw [hgS_sm]; exact softmax_pos _ a⟩
    rw [hgS_sm, softmax_apply, softmax_apply]
    have hmul : (Qtilde *ᵥ zStar.2) (Sum.inr r₁) = (Qtilde *ᵥ zStar.2) (Sum.inr r₂) := by
      simp only [Qtilde, psiMatrix_transpose, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        psiMatrix_mulVec_inr]
    rw [hmul]
  have hhS_mem : zStar.2 ∈ tildeDeltaPos D₂ R₂ := by
    refine ⟨⟨hhS_prob, fun r₁ r₂ ↦ ?_⟩, fun b ↦ by rw [hhS_sm]; exact softmax_pos _ b⟩
    rw [hhS_sm, softmax_apply, softmax_apply]
    have hQT : Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * Qᵀ * psiMatrix D₁ R₁ := by
      simp [Qtilde, Matrix.mul_assoc]
    have hmul : (Qtildeᵀ *ᵥ zStar.1) (Sum.inr r₁) = (Qtildeᵀ *ᵥ zStar.1) (Sum.inr r₂) := by
      simp only [hQT, psiMatrix_transpose, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        psiMatrix_mulVec_inr]
    rw [hmul]
  have hpayoff_eq : ∀ g ∈ tildeDelta D₁ R₁, ∀ h ∈ tildeDelta D₂ R₂,
      entrRegMatrixPayoff Q τ g h = entrRegMatrixPayoff Qtilde τ g h := fun g hg h hh ↦ by
    simp only [entrRegMatrixPayoff_def, Qtilde, matrixPayoff_psi_eq_of_mem_tildeDelta Q hg hh]
  have hs_tilde : IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂)
      (entrRegMatrixPayoff Q τ) zStar.1 zStar.2 := by
    intro g hg h hh
    rw [hpayoff_eq zStar.1 hgS_mem.1 h hh, hpayoff_eq g hg zStar.2 hhS_mem.1]
    exact hs_full g hg.1 h hh.1
  have hex_θ : ∃ θStar, logLinearPolicy (R := R₁) M₁ θStar = zStar.1 := by
    rwa [← lemma_char_func_approx_range hM₁] at hgS_mem
  have hex_ν : ∃ νStar, logLinearPolicy (R := R₂) M₂ νStar = zStar.2 := by
    rwa [← lemma_char_func_approx_range hM₂] at hhS_mem
  obtain ⟨θStar, hθStar⟩ := hex_θ
  obtain ⟨νStar, hνStar⟩ := hex_ν
  have hex_ne : ∃ θ ν, IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θ ν := by
    refine ⟨θStar, νStar, ?_⟩
    rw [lemma_char_func_approx_saddle_equiv hM₁ hM₂, hθStar, hνStar]
    exact hs_tilde
  refine ⟨⟨hgS_mem, hhS_mem⟩, hex_ne, fun θ ν hne ↦ ?_⟩
  set g := logLinearPolicy (R := R₁) M₁ θ
  set h := logLinearPolicy (R := R₂) M₂ ν
  have hg_mem : g ∈ tildeDelta D₁ R₁ := (logLinearPolicy_mem_tildeDeltaPos M₁ θ).1
  have hh_mem : h ∈ tildeDelta D₂ R₂ := (logLinearPolicy_mem_tildeDeltaPos M₂ ν).1
  have hs_gh : IsSaddlePointOn (tildeDelta D₁ R₁) (tildeDelta D₂ R₂)
      (entrRegMatrixPayoff Q τ) g h :=
    (lemma_char_func_approx_saddle_equiv hM₁ hM₂ Q τ θ ν).mp hne
  have h2 : entrRegMatrixPayoff Qtilde τ g zStar.2 ≤ entrRegMatrixPayoff Qtilde τ g h := by
    rw [← hpayoff_eq g hg_mem zStar.2 hhS_mem.1, ← hpayoff_eq g hg_mem h hh_mem]
    exact hs_gh g hg_mem zStar.2 hhS_mem.1
  have h3 : entrRegMatrixPayoff Qtilde τ g h ≤ entrRegMatrixPayoff Qtilde τ zStar.1 h := by
    rw [← hpayoff_eq g hg_mem h hh_mem, ← hpayoff_eq zStar.1 hgS_mem.1 h hh_mem]
    exact hs_gh zStar.1 hgS_mem.1 h hh_mem
  have h4 : entrRegMatrixPayoff Qtilde τ zStar.1 zStar.2 ≤ entrRegMatrixPayoff Qtilde τ g zStar.2 :=
    hs_full g hg_mem.1 zStar.2 hhS_prob
  have h5 : entrRegMatrixPayoff Qtilde τ zStar.1 h ≤ entrRegMatrixPayoff Qtilde τ zStar.1 zStar.2 :=
    hs_full zStar.1 hgS_prob h hh_mem.1
  have hgap_g := entrRegMatrixPayoff_sub_saddle_eq Qtilde hτ hgS_prob hhS_prob
    hg_mem.1 hhS_prob hs_full
  have hgap_h := entrRegMatrixPayoff_sub_saddle_eq Qtilde hτ hgS_prob hhS_prob
    hgS_prob hh_mem.1 hs_full
  have hz1 : matrixPayoff Qtilde (g - zStar.1) (zStar.2 - zStar.2) = 0 := by
    simp [matrixPayoff_def]
  have hz2 : matrixPayoff Qtilde (zStar.1 - zStar.1) (h - zStar.2) = 0 := by
    simp [matrixPayoff_def]
  rw [hz1, discreteKLDiv_self, mul_zero, sub_zero, zero_add] at hgap_g
  rw [hz2, discreteKLDiv_self, mul_zero, zero_add, zero_sub] at hgap_h
  have hkl_g_nn : 0 ≤ discreteKLDiv g zStar.1 :=
    discreteKLDiv_nonneg hg_mem.1.nonneg hgS_prob.nonneg hg_mem.1.sum_eq_one hgS_prob.sum_eq_one
      (fun a ha ↦ absurd ha (hgS_mem.2 a).ne')
  have hkl_h_nn : 0 ≤ discreteKLDiv h zStar.2 :=
    discreteKLDiv_nonneg hh_mem.1.nonneg hhS_prob.nonneg hh_mem.1.sum_eq_one hhS_prob.sum_eq_one
      (fun b hb ↦ absurd hb (hhS_mem.2 b).ne')
  have hkl_sum0 : τ * discreteKLDiv g zStar.1 + τ * discreteKLDiv h zStar.2 ≤ 0 := by linarith
  have hkl_g0 : discreteKLDiv g zStar.1 = 0 := by nlinarith
  have hkl_h0 : discreteKLDiv h zStar.2 = 0 := by nlinarith
  have hg_eq : g = zStar.1 :=
    (discreteKLDiv_eq_zero_iff hg_mem.1 hgS_prob hgS_mem.2).mp hkl_g0
  have hh_eq : h = zStar.2 :=
    (discreteKLDiv_eq_zero_iff hh_mem.1 hhS_prob hhS_mem.2).mp hkl_h0
  have hval : entrRegMatrixPayoff Q τ g h = entrRegMatrixValue Qtilde τ := by
    rw [hpayoff_eq g hg_mem h hh_mem, hg_eq, hh_eq]
    dsimp only [zStar]
    rw [entrRegMatrixPayoff_eq_regMatrixPayoff]
    exact GameTheory.regMatrixSaddle_payoff_eq_regMatrixValue hτ.le Qtilde
      continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
      (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
      (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
  refine ⟨hg_eq, hh_eq, ?_, ?_, hval⟩
  · rw [hg_eq, hh_eq]; exact hgS_sm
  · rw [hg_eq, hh_eq]; exact hhS_sm

end NashCharacterization

/-! ### 4. Algorithm 2 (FA ONPG), Proposition 4.6, and Corollary 4.7 -/

/-- Centering projection matrix `P̃ ∈ ℝ^{(D ⊕ R) × (D ⊕ R)}` (`FA_Matrix.tex` lines 157–161):
top-left `I_D`, top-right `-(1 / |R|) · 1`, bottom rows `0`. -/
@[expose] noncomputable def pTildeMatrix (D R : Type*) [Fintype R] [DecidableEq D] :
    Matrix (D ⊕ R) (D ⊕ R) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inl _, Sum.inr _ => -(Fintype.card R : ℝ)⁻¹
    | Sum.inr _, _ => 0

section FAAlgorithm
variable {D R D₁ R₁ D₂ R₂ : Type*}
variable [Fintype D] [Fintype R] [Fintype D₁] [Fintype R₁] [Fintype D₂] [Fintype R₂]

/-- Left-inverse block matrix `[(Mᵀ)⁻¹ | 0] ∈ ℝ^{D × (D ⊕ R)}` (`FA_Matrix.tex` line 153,
`Appendix.tex` line 614). -/
@[expose] noncomputable def leftInvBlock [DecidableEq D] (M : Matrix D D ℝ) : Matrix D (D ⊕ R) ℝ :=
  Matrix.of fun i a ↦ match a with
    | Sum.inl j => (Mᵀ)⁻¹ i j
    | Sum.inr _ => 0

/-- Moore–Penrose left-inverse identity `(Φ Φᵀ)⁻¹ Φ = [(Mᵀ)⁻¹ | 0]` (`Appendix.tex` line 614). -/
theorem pinv_featureMatrix_eq_leftInvBlock [DecidableEq D] {M : Matrix D D ℝ} (hM : IsUnit M.det) :
    (featureMatrix (R := R) M * (featureMatrix (R := R) M)ᵀ)⁻¹ * featureMatrix (R := R) M =
      leftInvBlock (R := R) M := by
  rw [featureMatrix_mul_transpose]
  have hMT : IsUnit (Mᵀ).det := by rwa [Matrix.det_transpose]
  have hMMT_inv : (M * Mᵀ)⁻¹ * M = (Mᵀ)⁻¹ := by
    have hMMT_det : IsUnit (M * Mᵀ).det := by rw [Matrix.det_mul]; exact hM.mul hMT
    have hmul : (M * Mᵀ) * (Mᵀ)⁻¹ = M := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMT, Matrix.mul_one]
    calc (M * Mᵀ)⁻¹ * M = (M * Mᵀ)⁻¹ * ((M * Mᵀ) * (Mᵀ)⁻¹) := by rw [hmul]
      _ = ((M * Mᵀ)⁻¹ * (M * Mᵀ)) * (Mᵀ)⁻¹ := by rw [← Matrix.mul_assoc]
      _ = (Mᵀ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hMMT_det, Matrix.one_mul]
  ext i a
  cases a with
  | inl j =>
    have h := congrFun (congrFun hMMT_inv i) j
    simpa [featureMatrix, leftInvBlock, Matrix.mul_apply] using h
  | inr r =>
    simp [featureMatrix, leftInvBlock, Matrix.mul_apply]

/-- `[(Mᵀ)⁻¹ | 0] * Ψᵀ = [(Mᵀ)⁻¹ | 0]` (`Appendix.tex` line 619). -/
theorem leftInvBlock_mul_psiMatrix_transpose [DecidableEq D] (M : Matrix D D ℝ) :
    leftInvBlock (R := R) M * (psiMatrix D R)ᵀ = leftInvBlock (R := R) M := by
  ext i a
  cases a with
  | inl j => simp [leftInvBlock, psiMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  | inr r => simp [leftInvBlock, psiMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Fundamental lifting identity: for `IsUnit M.det` and any vector `v : D ⊕ R → ℝ`,
`Φᵀ *ᵥ ([(Mᵀ)⁻¹ | 0] *ᵥ (P̃ *ᵥ v))` differs from `Ψᵀ *ᵥ v` by a constant vector `c • 1`, where
`c = (1 / |R|) ∑ r, v (Sum.inr r)`. -/
theorem featureMatrix_transpose_mulVec_leftInvBlock_pTilde [DecidableEq D]
    {M : Matrix D D ℝ} (hM : IsUnit M.det) (v : D ⊕ R → ℝ) :
    let c : ℝ := (Fintype.card R : ℝ)⁻¹ * ∑ r : R, v (Sum.inr r)
    ∀ a : D ⊕ R,
      ((featureMatrix (R := R) M)ᵀ *ᵥ
        (leftInvBlock (R := R) M *ᵥ (pTildeMatrix D R *ᵥ v))) a =
      ((psiMatrix D R)ᵀ *ᵥ v) a - c := by
  intro c
  have hMT : IsUnit (Mᵀ).det := by rwa [Matrix.det_transpose]
  have hpTilde_inl : ∀ j : D, (pTildeMatrix D R *ᵥ v) (Sum.inl j) = v (Sum.inl j) - c := fun j ↦ by
    simp only [pTildeMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum, c]
    ring
  have hleft : leftInvBlock (R := R) M *ᵥ (pTildeMatrix D R *ᵥ v) =
      (Mᵀ)⁻¹ *ᵥ (fun j ↦ v (Sum.inl j) - c) := by
    ext i
    change ∑ a : D ⊕ R, leftInvBlock (R := R) M i a * (pTildeMatrix D R *ᵥ v) a =
      ∑ j : D, (Mᵀ)⁻¹ i j * (v (Sum.inl j) - c)
    simp only [Fintype.sum_sum_type, leftInvBlock, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      add_zero, hpTilde_inl]
  intro a
  cases a with
  | inl i =>
    rw [featureMatrix_transpose_mulVec_inl, hleft, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hMT, Matrix.one_mulVec, psiMatrix_transpose, psiMatrix_mulVec_inl]
  | inr r =>
    rw [featureMatrix_transpose_mulVec_inr, psiMatrix_transpose, psiMatrix_mulVec_inr]
    simp [c]

/-- One iteration of Algorithm 2 (`alg:optimistic_npg_func`, `FA_Matrix.tex` lines 153–155,
`Appendix.tex` lines 468–481):
```
θ̄_{t+1} = (1 - η τ) θ_t - η [(M₁ᵀ)⁻¹ | 0] P̃₁ Q h_{ν̄_t},
ν̄_{t+1} = (1 - η τ) ν_t + η [(M₂ᵀ)⁻¹ | 0] P̃₂ Qᵀ g_{θ̄_t},
θ_{t+1} = (1 - η τ) θ_t - η [(M₁ᵀ)⁻¹ | 0] P̃₁ Q h_{ν̄_{t+1}},
ν_{t+1} = (1 - η τ) ν_t + η [(M₂ᵀ)⁻¹ | 0] P̃₂ Qᵀ g_{θ̄_{t+1}}.
``` -/
@[expose] noncomputable def onpgFAStep [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (s : ONPGState D₁ D₂) : ONPGState D₁ D₂ :=
  let A₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q
  let A₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ
  let θBar' : D₁ → ℝ := (1 - η * τ) • s.θ - η • (A₁ *ᵥ logLinearPolicy (R := R₂) M₂ s.νBar)
  let νBar' : D₂ → ℝ := (1 - η * τ) • s.ν + η • (A₂ *ᵥ logLinearPolicy (R := R₁) M₁ s.θBar)
  let θ' : D₁ → ℝ := (1 - η * τ) • s.θ - η • (A₁ *ᵥ logLinearPolicy (R := R₂) M₂ νBar')
  let ν' : D₂ → ℝ := (1 - η * τ) • s.ν + η • (A₂ *ᵥ logLinearPolicy (R := R₁) M₁ θBar')
  ⟨θ', θBar', ν', νBar'⟩

/-- Iterates of Algorithm 2 initialized with `θ̄₀ = θ₀` and `ν̄₀ = ν₀`
(`alg:optimistic_npg_func`, `Appendix.tex` lines 468–481). -/
@[expose] noncomputable def onpgFAIter [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) :
    ℕ → ONPGState D₁ D₂
  | 0 => ⟨θ₀, θ₀, ν₀, ν₀⟩
  | t + 1 => onpgFAStep (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ
      (onpgFAIter M₁ M₂ Q η τ θ₀ ν₀ t)

/-- Main policy pair `(logLinearPolicy M₁ s.θ, logLinearPolicy M₂ s.ν)` of Algorithm 2. -/
@[expose]
noncomputable def onpgFAPolicy (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ) (s : ONPGState D₁ D₂) :
    (D₁ ⊕ R₁ → ℝ) × (D₂ ⊕ R₂ → ℝ) :=
  (logLinearPolicy (R := R₁) M₁ s.θ, logLinearPolicy (R := R₂) M₂ s.ν)

/-- Optimistic policy pair `(logLinearPolicy M₁ s.θBar, logLinearPolicy M₂ s.νBar)` of
Algorithm 2. -/
@[expose] noncomputable def onpgFABarPolicy (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (s : ONPGState D₁ D₂) : (D₁ ⊕ R₁ → ℝ) × (D₂ ⊕ R₂ → ℝ) :=
  (logLinearPolicy (R := R₁) M₁ s.θBar, logLinearPolicy (R := R₂) M₂ s.νBar)

/-- Initial state of `onpgFAIter`. -/
@[simp] theorem onpgFAIter_zero [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) :
    onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ 0 = ⟨θ₀, θ₀, ν₀, ν₀⟩ := rfl

/-- **Exact trajectory coupling between Algorithm 2 and tabular Algorithm 1 on `Q̃ = Ψ₁ᵀ Q Ψ₂`**:
at every step `t`, the lifted parameters `Φ₁ᵀ θ_t`, `Φ₁ᵀ θ̄_t`, `Φ₂ᵀ ν_t`, `Φ₂ᵀ ν̄_t` of
Algorithm 2 differ only by constant shifts from the tabular ONPG iterates on `Q̃ = Ψ₁ᵀ Q Ψ₂`, so
the induced policies are identical at every iteration `t`. -/
theorem onpgFA_policy_eq_tabular_psi [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (η τ : ℝ) (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (t : ℕ) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let sFA := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ t
    let sTab := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
        ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) t
    onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sFA = onpgPolicy sTab ∧
      onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ sFA = onpgBarPolicy sTab := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  set Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
  have hshift : ∀ k : ℕ,
      let sFA := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k
      let sTab := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) k
      (∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA.θ) a = sTab.θ a + c) ∧
      (∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA.θBar) a = sTab.θBar a + c) ∧
      (∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA.ν) b = sTab.ν b + c) ∧
      (∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA.νBar) b = sTab.νBar b + c) := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨0, fun a ↦ by simp⟩, ⟨0, fun a ↦ by simp⟩,
        ⟨0, fun b ↦ by simp⟩, ⟨0, fun b ↦ by simp⟩⟩
    | succ k ih =>
      obtain ⟨⟨cθ, hcθ⟩, ⟨cθB, hcθB⟩, ⟨cν, hcν⟩, ⟨cνB, hcνB⟩⟩ := ih
      set sFA := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k
      set sTab := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) k
      set sFA' := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (k + 1)
      set sTab' := onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) (k + 1)
      have hQT_eq : Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * Qᵀ * psiMatrix D₁ R₁ := by
        simp [Qtilde, Matrix.mul_assoc]
      have hsm_νB : logLinearPolicy (R := R₂) M₂ sFA.νBar = softmax sTab.νBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact ⟨cνB, hcνB⟩
      have hsm_θB : logLinearPolicy (R := R₁) M₁ sFA.θBar = softmax sTab.θBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact ⟨cθB, hcθB⟩
      have hlift1 : ∀ (v : D₂ ⊕ R₂ → ℝ), v ∈ tildeDelta D₂ R₂ →
          ∃ d : ℝ, ∀ a : D₁ ⊕ R₁,
            ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ
              ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ v)) a =
            (Qtilde *ᵥ v) a - d := fun v hv ↦ by
        refine ⟨(Fintype.card R₁ : ℝ)⁻¹ * ∑ r : R₁, (Q *ᵥ v) (Sum.inr r), fun a ↦ ?_⟩
        have h1 := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₁) hM₁ (Q *ᵥ v) a
        have h2 : (psiMatrix D₁ R₁)ᵀ *ᵥ (Q *ᵥ v) = Qtilde *ᵥ v := by
          rw [show Qtilde = (psiMatrix D₁ R₁)ᵀ * (Q * psiMatrix D₂ R₂) by
              simp [Qtilde, Matrix.mul_assoc],
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            psiMatrix_mulVec_of_mem_tildeDelta hv]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [h1, h2]
      have hlift2 : ∀ (u : D₁ ⊕ R₁ → ℝ), u ∈ tildeDelta D₁ R₁ →
          ∃ d : ℝ, ∀ b : D₂ ⊕ R₂,
            ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ
              ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ u)) b =
            (Qtildeᵀ *ᵥ u) b - d := fun u hu ↦ by
        refine ⟨(Fintype.card R₂ : ℝ)⁻¹ * ∑ r : R₂, (Qᵀ *ᵥ u) (Sum.inr r), fun b ↦ ?_⟩
        have h1 := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₂) hM₂ (Qᵀ *ᵥ u) b
        have h2 : (psiMatrix D₂ R₂)ᵀ *ᵥ (Qᵀ *ᵥ u) = Qtildeᵀ *ᵥ u := by
          rw [show Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * (Qᵀ * psiMatrix D₁ R₁) by
              simp [hQT_eq, Matrix.mul_assoc],
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            psiMatrix_mulVec_of_mem_tildeDelta hu]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [h1, h2]
      obtain ⟨d1, hd1⟩ := hlift1 _ (logLinearPolicy_mem_tildeDeltaPos M₂ sFA.νBar).1
      obtain ⟨d2, hd2⟩ := hlift2 _ (logLinearPolicy_mem_tildeDeltaPos M₁ sFA.θBar).1
      have hcθB' : ∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA'.θBar) a = sTab'.θBar a + c := by
        refine ⟨(1 - η * τ) * cθ + η * d1, fun a ↦ ?_⟩
        have hstep_fa : sFA'.θBar = (1 - η * τ) • sFA.θ -
            η • ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ
              logLinearPolicy (R := R₂) M₂ sFA.νBar) := rfl
        rw [hstep_fa, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcθ a, hd1 a, hsm_νB]
        dsimp only [sTab', sTab]
        rw [onpgIter_thetaBar_succ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hcνB' : ∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA'.νBar) b = sTab'.νBar b + c := by
        refine ⟨(1 - η * τ) * cν - η * d2, fun b ↦ ?_⟩
        have hstep_fa : sFA'.νBar = (1 - η * τ) • sFA.ν +
            η • ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ
              logLinearPolicy (R := R₁) M₁ sFA.θBar) := rfl
        rw [hstep_fa, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcν b, hd2 b, hsm_θB]
        dsimp only [sTab', sTab]
        rw [onpgIter_nuBar_succ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hsm_νB' : logLinearPolicy (R := R₂) M₂ sFA'.νBar = softmax sTab'.νBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact hcνB'
      have hsm_θB' : logLinearPolicy (R := R₁) M₁ sFA'.θBar = softmax sTab'.θBar := by
        rw [logLinearPolicy_def, softmax_eq_iff_exists_const]; exact hcθB'
      obtain ⟨d3, hd3⟩ := hlift1 _ (logLinearPolicy_mem_tildeDeltaPos M₂ sFA'.νBar).1
      obtain ⟨d4, hd4⟩ := hlift2 _ (logLinearPolicy_mem_tildeDeltaPos M₁ sFA'.θBar).1
      have hcθ' : ∃ c, ∀ a, ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ sFA'.θ) a = sTab'.θ a + c := by
        refine ⟨(1 - η * τ) * cθ + η * d3, fun a ↦ ?_⟩
        have hstep_fa : sFA'.θ = (1 - η * τ) • sFA.θ -
            η • ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ
              logLinearPolicy (R := R₂) M₂ sFA'.νBar) := rfl
        rw [hstep_fa, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcθ a, hd3 a, hsm_νB']
        dsimp only [sTab', sTab]
        rw [onpgIter_theta_succ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hcν' : ∃ c, ∀ b, ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ sFA'.ν) b = sTab'.ν b + c := by
        refine ⟨(1 - η * τ) * cν - η * d4, fun b ↦ ?_⟩
        have hstep_fa : sFA'.ν = (1 - η * τ) • sFA.ν +
            η • ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ
              logLinearPolicy (R := R₁) M₁ sFA'.θBar) := rfl
        rw [hstep_fa, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcν b, hd4 b, hsm_θB']
        dsimp only [sTab', sTab]
        rw [onpgIter_nu_succ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact ⟨hcθ', hcθB', hcν', hcνB'⟩
  obtain ⟨h1, h2, h3, h4⟩ := hshift t
  constructor
  · ext a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h1) a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h3) a
  · ext a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h2) a
    · exact congrFun ((softmax_eq_iff_exists_const).mpr h4) a

/-- Canonical limit parameter `θ* = -(1/τ) [(M₁ᵀ)⁻¹ | 0] P̃₁ Q h*` of Player 1 in Proposition 4.6
(`FA_Matrix.tex` line 171). -/
@[expose] noncomputable def onpgFALimitTheta [DecidableEq D₁] (M₁ : Matrix D₁ D₁ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (hStar : D₂ ⊕ R₂ → ℝ) : D₁ → ℝ :=
  fun i ↦ -((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ hStar) i / τ

/-- Pointwise evaluation formula for `onpgFALimitTheta`. -/
theorem onpgFALimitTheta_apply [DecidableEq D₁] (M₁ : Matrix D₁ D₁ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (hStar : D₂ ⊕ R₂ → ℝ) (i : D₁) :
    onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ hStar i =
      -((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ hStar) i / τ := rfl

/-- Canonical limit parameter `ν* = (1/τ) [(M₂ᵀ)⁻¹ | 0] P̃₂ Qᵀ g*` of Player 2 in Proposition 4.6
(`FA_Matrix.tex` line 171). -/
@[expose] noncomputable def onpgFALimitNu [DecidableEq D₂] (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (gStar : D₁ ⊕ R₁ → ℝ) : D₂ → ℝ :=
  fun j ↦ ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ gStar) j / τ

/-- Pointwise evaluation formula for `onpgFALimitNu`. -/
theorem onpgFALimitNu_apply [DecidableEq D₂] (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (τ : ℝ) (gStar : D₁ ⊕ R₁ → ℝ) (j : D₂) :
    onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ gStar j =
      ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ gStar) j / τ := rfl

/-- The canonical limit parameters `(θ*, ν*)` of Proposition 4.6 realize the unique regularized
in-class NE policy pair `(g*, h*) = entrRegMatrixSaddle (Ψ₁ᵀ Q Ψ₂) τ` and form an in-class NE. -/
theorem logLinearPolicy_onpgFALimit_eq [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let zStar := entrRegMatrixSaddle Qtilde τ
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ zStar.1
    logLinearPolicy (R := R₁) M₁ θStar = zStar.1 ∧
      logLinearPolicy (R := R₂) M₂ νStar = zStar.2 ∧
      IsRegInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q τ θStar νStar := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro Qtilde zStar θStar νStar
  obtain ⟨⟨hgS_mem, hhS_mem⟩, ⟨θ₀, ν₀, hne₀⟩, hchar⟩ :=
    thm_Nash_char_func_approx (R₁ := R₁) (R₂ := R₂) hM₁ hM₂ Q hτ
  obtain ⟨hg0, hh0, hg_sm, hh_sm, _⟩ := hchar θ₀ ν₀ hne₀
  rw [hg0, hh0] at hg_sm hh_sm
  have hθ_eq : logLinearPolicy (R := R₁) M₁ θStar = zStar.1 := by
    rw [hg_sm, logLinearPolicy_def, softmax_eq_iff_exists_const]
    let c := (Fintype.card R₁ : ℝ)⁻¹ * ∑ r : R₁, (Q *ᵥ zStar.2) (Sum.inr r)
    refine ⟨c / τ, fun a ↦ ?_⟩
    have hθ_smul : θStar =
        (-τ⁻¹) • ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ zStar.2) := by
      ext i; simp [θStar, onpgFALimitTheta, div_eq_inv_mul]
    rw [hθ_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hlift := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₁) hM₁ (Q *ᵥ zStar.2) a
    have hQeq : (psiMatrix D₁ R₁)ᵀ *ᵥ (Q *ᵥ zStar.2) = Qtilde *ᵥ zStar.2 := by
      rw [show Qtilde = (psiMatrix D₁ R₁)ᵀ * (Q * psiMatrix D₂ R₂) by
          simp [Qtilde, Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        psiMatrix_mulVec_of_mem_tildeDelta hhS_mem.1]
    have hlift' : ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ
        ((leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q) *ᵥ zStar.2)) a =
        (Qtilde *ᵥ zStar.2) a - c := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hlift, hQeq]
    rw [hlift']
    field_simp [hτ.ne']
    ring
  have hν_eq : logLinearPolicy (R := R₂) M₂ νStar = zStar.2 := by
    rw [hh_sm, logLinearPolicy_def, softmax_eq_iff_exists_const]
    let c := (Fintype.card R₂ : ℝ)⁻¹ * ∑ r : R₂, (Qᵀ *ᵥ zStar.1) (Sum.inr r)
    refine ⟨-(c / τ), fun b ↦ ?_⟩
    have hν_smul : νStar =
        (τ⁻¹) • ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ zStar.1) := by
      ext j; simp [νStar, onpgFALimitNu, div_eq_inv_mul]
    rw [hν_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hlift := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := R₂) hM₂ (Qᵀ *ᵥ zStar.1) b
    have hQT : Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * Qᵀ * psiMatrix D₁ R₁ := by
      simp [Qtilde, Matrix.mul_assoc]
    have hQeq : (psiMatrix D₂ R₂)ᵀ *ᵥ (Qᵀ *ᵥ zStar.1) = Qtildeᵀ *ᵥ zStar.1 := by
      rw [show Qtildeᵀ = (psiMatrix D₂ R₂)ᵀ * (Qᵀ * psiMatrix D₁ R₁) by
          simp [hQT, Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        psiMatrix_mulVec_of_mem_tildeDelta hgS_mem.1]
    have hlift' : ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ
        ((leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ) *ᵥ zStar.1)) b =
        (Qtildeᵀ *ᵥ zStar.1) b - c := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hlift, hQeq]
    rw [hlift']
    field_simp [hτ.ne']
    ring
  refine ⟨hθ_eq, hν_eq, ?_⟩
  rw [lemma_char_func_approx_saddle_equiv hM₁ hM₂, hθ_eq, hν_eq]
  have hne' := (lemma_char_func_approx_saddle_equiv hM₁ hM₂ Q τ θ₀ ν₀).mp hne₀
  rwa [hg0, hh0] at hne'

/-- **Proposition 4.6 (`eq:lemma:algo_lin_func_approx`, policy KL convergence)**:
under Assumption 4.1 and stepsize `0 < η`, `2 * η * (τ + ‖Q‖) ≤ 1`, `4 * η * ‖Q‖ ≤ 1`, the
policies of Algorithm 2 satisfy the exact linear KL decay
`max { pairKL z* z_t, (1/2) pairKL z* z̄_{t+1} } ≤ (1 - η τ)^t pairKL z* z₀`. -/
theorem prop_algo_lin_func_approx_kl [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (t : ℕ) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let zStar := entrRegMatrixSaddle Qtilde τ
    let z0 := onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
        (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ 0)
    max (pairKL zStar (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
          (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ t)))
        ((1 / 2 : ℝ) * pairKL zStar (onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
          (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)))) ≤
      (1 - η * τ) ^ t * pairKL zStar z0 := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro Qtilde zStar z0
  obtain ⟨hgS, hhS, hs⟩ := entrRegMatrixSaddle_spec Qtilde hτ.le
  have hQle : ‖Qtilde‖ ≤ ‖Q‖ := norm_psi_mul_Q_mul_psi_le Q
  have hstep1' : 2 * η * (τ + ‖Qtilde‖) ≤ 1 := by nlinarith
  have hstep2' : 4 * η * ‖Qtilde‖ ≤ 1 := by nlinarith
  have hcen := lemma_distribution_con_cen Qtilde hτ hη hstep1' hstep2'
    ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀) ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) hgS hhS hs t
  have hc0 := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ 0).1
  have hct := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ t).1
  have hct1 := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ (t + 1)).2
  rw [hct, hct1, show z0 = onpgPolicy (onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
    ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) 0) from hc0]
  exact hcen

/-- Exact one-step linear parameter error recursion for Algorithm 2. -/
theorem onpgFA_param_error_recursion [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (gStar : D₁ ⊕ R₁ → ℝ) (hStar : D₂ ⊕ R₂ → ℝ) (t : ℕ) :
    let A₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q
    let A₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ
    let s := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ t
    let s' := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ hStar
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ gStar
    s'.θ - θStar = (1 - η * τ) • (s.θ - θStar) +
        η • (A₁ *ᵥ (hStar - logLinearPolicy (R := R₂) M₂ s'.νBar)) ∧
    s'.ν - νStar = (1 - η * τ) • (s.ν - νStar) +
        η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - gStar)) := by
  intro A₁ A₂ s s' θStar νStar
  constructor
  · ext i
    change ((1 - η * τ) • s.θ - η • (A₁ *ᵥ logLinearPolicy (R := R₂) M₂ s'.νBar)) i -
        (-(A₁ *ᵥ hStar) i / τ) = _
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      θStar, onpgFALimitTheta]
    field_simp [hτ]
    ring
  · ext j
    change ((1 - η * τ) • s.ν + η • (A₂ *ᵥ logLinearPolicy (R := R₁) M₁ s'.θBar)) j -
        ((A₂ *ᵥ gStar) j / τ) = _
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      νStar, onpgFALimitNu]
    field_simp [hτ]
    ring

/-- **Proposition 4.6 (`eq:lemma:algo_lin_func_approx`, repaired `ℓ²` Frobenius form)**:
under Assumption 4.1 (`IsUnit M₁.det`, `IsUnit M₂.det`) and stepsize `0 < η`,
`2 * η * (τ + ‖Q‖) ≤ 1`, `4 * η * ‖Q‖ ≤ 1`, Algorithm 2 converges linearly in last-iterate `ℓ²`
parameter distance to `(θ*, ν*)` with feature-scaled constant
`K_F = max (matrixFrobSq ([(M₁ᵀ)⁻¹ | 0] P̃₁ Q)) (matrixFrobSq ([(M₂ᵀ)⁻¹ | 0] P̃₂ Qᵀ))` (repairing
the missing feature-inverse scaling factor in `FA_Matrix.tex` lines 166–173). -/
theorem prop_algo_lin_func_approx_frob [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (t : ℕ) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let zStar := entrRegMatrixSaddle Qtilde τ
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ zStar.1
    let z0 := onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
        (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ 0)
    let K_F := max (matrixFrobSq (leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q))
        (matrixFrobSq (leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ))
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K_F * pairKL zStar z0)
    let V0 := l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C / (η * τ)
    l2NormSq ((onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
        l2NormSq ((onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
      (1 - η * τ / 2) ^ t * V0 := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro Qtilde zStar θStar νStar z0 K_F C V0
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Qtilde hτ.le
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith [norm_nonneg Q]
  have hK_nn : 0 ≤ K_F := le_trans (matrixFrobSq_nonneg _) (le_max_left _ _)
  have hkl0_nn : 0 ≤ pairKL zStar z0 :=
    pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hC_nn : 0 ≤ C := by
    apply mul_nonneg
    · exact add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    · exact mul_nonneg (mul_nonneg (by positivity) hK_nn) hkl0_nn
  let A₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q
  let A₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ
  let a : ℕ → ℝ := fun k ↦
    l2NormSq ((onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k).θ - θStar) +
      l2NormSq ((onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k).ν - νStar)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ add_nonneg (l2NormSq_nonneg _) (l2NormSq_nonneg _)
  have hstep_a : ∀ k, a (k + 1) ≤ (1 - η * τ / 2) * a k + C * (1 - η * τ) ^ k := by
    intro k
    set s := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k
    set s' := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (k + 1)
    obtain ⟨hrec_θ, hrec_ν⟩ :=
      onpgFA_param_error_recursion (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q hτ.ne' η θ₀ ν₀ zStar.1 zStar.2 k
    have hly_θ := lyapunov_param_step_half hητ_pos (s.θ - θStar)
      (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)))
    have hly_ν := lyapunov_param_step_half hητ_pos (s.ν - νStar)
      (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)))
    rw [← hrec_θ] at hly_θ; rw [← hrec_ν] at hly_ν
    have herr_θ : l2NormSq (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))) ≤
        2 * η ^ 2 * K_F * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar) := by
      rw [l2NormSq_smul]
      have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 A₁
        (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)
      have h2 : GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar) ^ 2 ≤
          2 * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar) :=
        l1NormVec_sq_le_two_mul_discreteKLDiv hhS (isProbDist_softmax _)
          (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      have hK1 : matrixFrobSq A₁ ≤ K_F := le_max_left _ _
      calc η ^ 2 * l2NormSq (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))
          ≤ η ^ 2 * (matrixFrobSq A₁ *
              GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (K_F * (2 * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hK1 h2 (sq_nonneg _) hK_nn) (sq_nonneg η)
        _ = 2 * η ^ 2 * K_F * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar) := by
            ring
    have herr_ν : l2NormSq (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))) ≤
        2 * η ^ 2 * K_F * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) := by
      rw [l2NormSq_smul]
      have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 A₂
        (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)
      rw [GameTheory.l1NormVec_sub_comm] at h1
      have h2 : GameTheory.l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ s'.θBar) ^ 2 ≤
          2 * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) :=
        l1NormVec_sq_le_two_mul_discreteKLDiv hgS (isProbDist_softmax _)
          (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      have hK2 : matrixFrobSq A₂ ≤ K_F := le_max_right _ _
      calc η ^ 2 * l2NormSq (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))
          ≤ η ^ 2 * (matrixFrobSq A₂ *
              GameTheory.l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ s'.θBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (K_F * (2 * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hK2 h2 (sq_nonneg _) hK_nn) (sq_nonneg η)
        _ = 2 * η ^ 2 * K_F * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) := by
            ring
    have hkl := prop_algo_lin_func_approx_kl hM₁ hM₂ Q hτ hη hstep1 hstep2 θ₀ ν₀ k
    have hbar_kl : pairKL zStar (onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ s') ≤
        2 * (1 - η * τ) ^ k * pairKL zStar z0 := by
      have hle := (le_max_right _ _).trans hkl; linarith
    have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
      add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
    have hsum_err : l2NormSq (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))) +
        l2NormSq (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))) ≤
        4 * η ^ 2 * K_F * (1 - η * τ) ^ k * pairKL zStar z0 := by
      simp only [pairKL_def, onpgFABarPolicy] at hbar_kl
      calc l2NormSq (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))) +
            l2NormSq (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)))
          ≤ 2 * η ^ 2 * K_F * (discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) +
              discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar)) := by linarith
        _ ≤ 2 * η ^ 2 * K_F * (2 * (1 - η * τ) ^ k * pairKL zStar z0) :=
            mul_le_mul_of_nonneg_left hbar_kl (by positivity)
        _ = 4 * η ^ 2 * K_F * (1 - η * τ) ^ k * pairKL zStar z0 := by ring
    have hmul_err : (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (l2NormSq (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))) +
          l2NormSq (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)))) ≤
        C * (1 - η * τ) ^ k := by
      have := mul_le_mul_of_nonneg_left hsum_err hcoeff_nn
      linarith
    have ha_k_nn : 0 ≤ a k := ha_nn k
    dsimp only [a] at ha_k_nn ⊢
    nlinarith
  have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 2) (C := C)
    (half_pos hητ_pos) (by linarith) hC_nn ha_nn
    (fun k ↦ by simpa [show 2 * (η * τ / 2) = η * τ by ring] using hstep_a k) t).2
  have hV0_eq : a 0 + C / (η * τ / 2) = V0 := by
    simp only [a, onpgFAIter_zero, V0]; ring
  rw [hV0_eq] at hdec
  exact hdec

/-- **Proposition 4.6 (`eq:lemma:algo_lin_func_approx`, repaired `ℓ∞` form)**:
measuring parameter error in the sup norm `‖·‖` yields linear last-iterate parameter convergence
with feature-scaled constant
`K_∞ = max (‖[(M₁ᵀ)⁻¹ | 0] P̃₁ Q‖²) (‖[(M₂ᵀ)⁻¹ | 0] P̃₂ Qᵀ‖²)`. -/
theorem prop_algo_lin_func_approx_linf [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1) (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ) (t : ℕ) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let zStar := entrRegMatrixSaddle Qtilde τ
    let θStar := onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q τ zStar.1
    let z0 := onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
        (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ 0)
    let K_inf := max (‖leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q‖ ^ 2)
        (‖leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ‖ ^ 2)
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K_inf * pairKL zStar z0)
    let V0 := ‖θ₀ - θStar‖ ^ 2 + ‖ν₀ - νStar‖ ^ 2 + 2 * C / (η * τ)
    ‖(onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)).θ - θStar‖ ^ 2 +
        ‖(onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)).ν - νStar‖ ^ 2 ≤
      (1 - η * τ / 2) ^ t * V0 := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro Qtilde zStar θStar νStar z0 K_inf C V0
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Qtilde hτ.le
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith [norm_nonneg Q]
  have hK_nn : 0 ≤ K_inf := le_trans (sq_nonneg _) (le_max_left _ _)
  have hkl0_nn : 0 ≤ pairKL zStar z0 :=
    pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hC_nn : 0 ≤ C := by
    apply mul_nonneg
    · exact add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    · exact mul_nonneg (mul_nonneg (by positivity) hK_nn) hkl0_nn
  let A₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁ * Q
  let A₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂ * Qᵀ
  let a : ℕ → ℝ := fun k ↦
    ‖(onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k).θ - θStar‖ ^ 2 +
      ‖(onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k).ν - νStar‖ ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hstep_a : ∀ k, a (k + 1) ≤ (1 - η * τ / 2) * a k + C * (1 - η * τ) ^ k := by
    intro k
    set s := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ k
    set s' := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ (k + 1)
    obtain ⟨hrec_θ, hrec_ν⟩ :=
      onpgFA_param_error_recursion (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q hτ.ne' η θ₀ ν₀ zStar.1 zStar.2 k
    have hly_θ := lyapunov_linf_step hητ_pos (by linarith) (s.θ - θStar)
      (η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)))
    have hly_ν := lyapunov_linf_step hητ_pos (by linarith) (s.ν - νStar)
      (η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)))
    rw [← hrec_θ] at hly_θ; rw [← hrec_ν] at hly_ν
    have herr_θ : ‖η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))‖ ^ 2 ≤
        2 * η ^ 2 * K_inf * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
      have h1 : ‖A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)‖ ^ 2 ≤
          ‖A₁‖ ^ 2 * GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar) ^ 2 := by
        calc ‖A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)‖ ^ 2
            ≤ (‖A₁‖ * GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (pi_norm_mulVec_le A₁ _) 2
          _ = ‖A₁‖ ^ 2 *
              GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar) ^ 2 :=
              mul_pow _ _ 2
      have h2 : GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar) ^ 2 ≤
          2 * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar) :=
        l1NormVec_sq_le_two_mul_discreteKLDiv hhS (isProbDist_softmax _)
          (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      have hK1 : ‖A₁‖ ^ 2 ≤ K_inf := le_max_left _ _
      calc η ^ 2 * ‖A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar)‖ ^ 2
          ≤ η ^ 2 * (‖A₁‖ ^ 2 *
              GameTheory.l1NormVec (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (K_inf * (2 * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hK1 h2 (sq_nonneg _) hK_nn) (sq_nonneg η)
        _ = 2 * η ^ 2 * K_inf * discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar) := by
            ring
    have herr_ν : ‖η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))‖ ^ 2 ≤
        2 * η ^ 2 * K_inf * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
      have h1 : ‖A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)‖ ^ 2 ≤
          ‖A₂‖ ^ 2 * GameTheory.l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ s'.θBar) ^ 2 := by
        calc ‖A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)‖ ^ 2
            ≤ (‖A₂‖ * GameTheory.l1NormVec (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (pi_norm_mulVec_le A₂ _) 2
          _ = ‖A₂‖ ^ 2 *
              GameTheory.l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ s'.θBar) ^ 2 := by
              rw [GameTheory.l1NormVec_sub_comm, mul_pow]
      have h2 : GameTheory.l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ s'.θBar) ^ 2 ≤
          2 * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) :=
        l1NormVec_sq_le_two_mul_discreteKLDiv hgS (isProbDist_softmax _)
          (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      have hK2 : ‖A₂‖ ^ 2 ≤ K_inf := le_max_right _ _
      calc η ^ 2 * ‖A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1)‖ ^ 2
          ≤ η ^ 2 * (‖A₂‖ ^ 2 *
              GameTheory.l1NormVec (zStar.1 - logLinearPolicy (R := R₁) M₁ s'.θBar) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ ≤ η ^ 2 * (K_inf * (2 * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hK2 h2 (sq_nonneg _) hK_nn) (sq_nonneg η)
        _ = 2 * η ^ 2 * K_inf * discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) := by
            ring
    have hkl := prop_algo_lin_func_approx_kl hM₁ hM₂ Q hτ hη hstep1 hstep2 θ₀ ν₀ k
    have hbar_kl : pairKL zStar (onpgFABarPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂ s') ≤
        2 * (1 - η * τ) ^ k * pairKL zStar z0 := by
      have hle := (le_max_right _ _).trans hkl; linarith
    have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
      add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
    have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
    have hsum_err : ‖η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))‖ ^ 2 +
        ‖η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))‖ ^ 2 ≤
        4 * η ^ 2 * K_inf * (1 - η * τ) ^ k * pairKL zStar z0 := by
      simp only [pairKL_def, onpgFABarPolicy] at hbar_kl
      calc ‖η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))‖ ^ 2 +
            ‖η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))‖ ^ 2
          ≤ 2 * η ^ 2 * K_inf * (discreteKLDiv zStar.1 (logLinearPolicy (R := R₁) M₁ s'.θBar) +
              discreteKLDiv zStar.2 (logLinearPolicy (R := R₂) M₂ s'.νBar)) := by linarith
        _ ≤ 2 * η ^ 2 * K_inf * (2 * (1 - η * τ) ^ k * pairKL zStar z0) :=
            mul_le_mul_of_nonneg_left hbar_kl (by positivity)
        _ = 4 * η ^ 2 * K_inf * (1 - η * τ) ^ k * pairKL zStar z0 := by ring
    have hmul_err : (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (‖η • (A₁ *ᵥ (zStar.2 - logLinearPolicy (R := R₂) M₂ s'.νBar))‖ ^ 2 +
          ‖η • (A₂ *ᵥ (logLinearPolicy (R := R₁) M₁ s'.θBar - zStar.1))‖ ^ 2) ≤
        C * (1 - η * τ) ^ k := by
      have := mul_le_mul_of_nonneg_left hsum_err hcoeff_nn
      linarith
    have ha_k_nn : 0 ≤ a k := ha_nn k
    dsimp only [a] at ha_k_nn ⊢
    nlinarith
  have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 2) (C := C)
    (half_pos hητ_pos) (by linarith) hC_nn ha_nn
    (fun k ↦ by simpa [show 2 * (η * τ / 2) = η * τ by ring] using hstep_a k) t).2
  have hV0_eq : a 0 + C / (η * τ / 2) = V0 := by
    simp only [a, onpgFAIter_zero, V0]; ring
  rw [hV0_eq] at hdec
  exact hdec

private lemma isEpsInClassMatrixNE_of_tab_psi [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    {Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ} {ε : ℝ} {θT : D₁ → ℝ} {νT : D₂ → ℝ}
    {θTab : D₁ ⊕ R₁ → ℝ} {νTab : D₂ ⊕ R₂ → ℝ}
    (hθ : logLinearPolicy (R := R₁) M₁ θT = softmax θTab)
    (hν : logLinearPolicy (R := R₂) M₂ νT = softmax νTab)
    (htab : IsEpsMatrixNE ((psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂) ε
      (softmax θTab) (softmax νTab)) :
    IsEpsInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q ε θT νT := by
  intro θ ν
  have h1 := htab.2.2 (logLinearPolicy (R := R₁) M₁ θ) (isProbDist_softmax _)
    (logLinearPolicy (R := R₂) M₂ ν) (isProbDist_softmax _)
  rw [← hθ, ← hν] at h1
  rw [matrixPayoff_psi_eq_of_mem_tildeDelta Q (logLinearPolicy_mem_tildeDeltaPos M₁ θT).1
      (logLinearPolicy_mem_tildeDeltaPos M₂ ν).1,
    matrixPayoff_psi_eq_of_mem_tildeDelta Q (logLinearPolicy_mem_tildeDeltaPos M₁ θT).1
      (logLinearPolicy_mem_tildeDeltaPos M₂ νT).1,
    matrixPayoff_psi_eq_of_mem_tildeDelta Q (logLinearPolicy_mem_tildeDeltaPos M₁ θ).1
      (logLinearPolicy_mem_tildeDeltaPos M₂ νT).1] at h1
  exact h1

/-- **Corollary 4.7 (FA Matrix Corollary, `FA_Matrix.tex` lines 182–194)**:
setting `τ = ε / (8 * log n)` where `n = max(|D₁ ⊕ R₁|, |D₂ ⊕ R₂|) ≥ 2` and running Algorithm 2
for `T` iterations satisfying
`2 * ‖Q‖ * √((1 - η τ)^T * pairKL z* z₀) ≤ ε / 2` (which holds for
`T = O((log n / (η ε)) * log (1 / ε))` by `cor_fa_matrix_connect_unreg_log`) produces an
`ε`-in-class Nash equilibrium `(θ_T, ν_T)` (`IsEpsInClassMatrixNE`) of the unregularized matrix game
under linear function approximation. -/
theorem cor_fa_matrix_connect_unreg [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hcard : 2 ≤ max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂)))
    (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ)
    (hstep1 : 2 * η * (ε / (8 * Real.log (max (Fintype.card (D₁ ⊕ R₁))
      (Fintype.card (D₂ ⊕ R₂)) : ℕ)) + ‖Q‖) ≤ 1)
    (hstep2 : 4 * η * ‖Q‖ ≤ 1)
    {T : ℕ}
    (hT : 2 * ‖Q‖ * Real.sqrt ((1 - η * (ε / (8 * Real.log (max (Fintype.card (D₁ ⊕ R₁))
      (Fintype.card (D₂ ⊕ R₂)) : ℕ)))) ^ T *
      pairKL (entrRegMatrixSaddle ((psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂)
        (ε / (8 * Real.log (max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂)) : ℕ))))
        (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
          (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η
            (ε / (8 * Real.log (max (Fintype.card (D₁ ⊕ R₁))
              (Fintype.card (D₂ ⊕ R₂)) : ℕ))) θ₀ ν₀ 0))) ≤ ε / 2) :
    let τ := ε / (8 * Real.log (max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂)) : ℕ))
    let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ T
    IsEpsInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q ε sT.θ sT.ν := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  set Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
  set n : ℕ := max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂))
  set τ : ℝ := ε / (8 * Real.log (n : ℝ))
  have hQle : ‖Qtilde‖ ≤ ‖Q‖ := norm_psi_mul_Q_mul_psi_le Q
  have hstep1' : 2 * η * (τ + ‖Qtilde‖) ≤ 1 := by nlinarith
  have hstep2' : 4 * η * ‖Qtilde‖ ≤ 1 := by nlinarith
  have hc0 := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ 0).1
  have hcT := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ T).1
  have hT' : 2 * ‖Qtilde‖ * Real.sqrt ((1 - η * τ) ^ T *
      pairKL (entrRegMatrixSaddle Qtilde τ)
        (onpgPolicy (onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
          ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) 0))) ≤ ε / 2 := by
    rw [← hc0]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQle zero_le_two)
      (Real.sqrt_nonneg _)).trans hT
  have htab := (cor_tab_matrix_connect_unreg Qtilde hε hη hcard
    ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀) ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀)
    hstep1' hstep2' hT').1
  exact isEpsInClassMatrixNE_of_tab_psi (congrArg Prod.fst hcT) (congrArg Prod.snd hcT) htab

/-- **Corollary 4.7 (FA Matrix Corollary, explicit iteration bound, `FA_Matrix.tex` lines
182–194)**: setting `τ = ε / (8 * log n)` with `n = max(|D₁ ⊕ R₁|, |D₂ ⊕ R₂|) ≥ 2`, there exists
`T₀ ≤ (8 * log n / (η * ε)) * log (max 1 (16 * ‖Q‖² * kl₀ / ε²)) + 1` such that for all `T ≥ T₀`,
the Algorithm 2 output `(θ_T, ν_T)` is an `ε`-in-class Nash equilibrium (`IsEpsInClassMatrixNE`)
of the unregularized matrix game under linear function approximation. -/
theorem cor_fa_matrix_connect_unreg_log [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty R₁] [Nonempty R₂] {M₁ : Matrix D₁ D₁ ℝ} {M₂ : Matrix D₂ D₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hcard : 2 ≤ max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂)))
    (θ₀ : D₁ → ℝ) (ν₀ : D₂ → ℝ)
    (hstep1 : 2 * η * (ε / (8 * Real.log (max (Fintype.card (D₁ ⊕ R₁))
      (Fintype.card (D₂ ⊕ R₂)) : ℕ)) + ‖Q‖) ≤ 1)
    (hstep2 : 4 * η * ‖Q‖ ≤ 1) :
    let Qtilde := (psiMatrix D₁ R₁)ᵀ * Q * psiMatrix D₂ R₂
    let n : ℕ := max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂))
    let τ := ε / (8 * Real.log (n : ℝ))
    let kl0 := pairKL (entrRegMatrixSaddle Qtilde τ)
      (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) M₁ M₂
        (onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ 0))
    ∃ T₀ : ℕ,
      (T₀ : ℝ) ≤ (8 * Real.log (n : ℝ) / (η * ε)) *
          Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2)) + 1 ∧
      ∀ T ≥ T₀,
        let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q η τ θ₀ ν₀ T
        IsEpsInClassMatrixNE (R₁ := R₁) (R₂ := R₂) M₁ M₂ Q ε sT.θ sT.ν := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro Qtilde n τ kl0
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hcard)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hτ_pos : 0 < τ := div_pos hε (by positivity)
  have hQle : ‖Qtilde‖ ≤ ‖Q‖ := norm_psi_mul_Q_mul_psi_le Q
  have hstep1' : 2 * η * (τ + ‖Qtilde‖) ≤ 1 := by nlinarith
  have hstep2' : 4 * η * ‖Qtilde‖ ≤ 1 := by nlinarith
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Qtilde hτ_pos.le
  have hkl0_nn : 0 ≤ kl0 :=
    pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hc0 := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ 0).1
  obtain ⟨T₀, hT₀, hreach⟩ := cor_tab_matrix_connect_unreg_log Qtilde hε hη hcard
    ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀) ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) hstep1' hstep2'
  refine ⟨T₀, hT₀.trans ?_, fun T hT ↦ ?_⟩
  · have hlog_le : Real.log (max 1 (16 * ‖Qtilde‖ ^ 2 *
        pairKL (entrRegMatrixSaddle Qtilde τ)
          (onpgPolicy (onpgIter Qtilde η τ ((featureMatrix (R := R₁) M₁)ᵀ *ᵥ θ₀)
            ((featureMatrix (R := R₂) M₂)ᵀ *ᵥ ν₀) 0)) / ε ^ 2)) ≤
        Real.log (max 1 (16 * ‖Q‖ ^ 2 * kl0 / ε ^ 2)) := by
      rw [← hc0]
      refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le (le_max_left _ _) ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQle 2) (by norm_num))
            hkl0_nn)
          (sq_nonneg ε)).trans (le_max_right _ _)))
    nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hlog_pos) (mul_pos hη hε)]
  · have htab := (hreach T hT).1
    have hcT := (onpgFA_policy_eq_tabular_psi hM₁ hM₂ Q η τ θ₀ ν₀ T).1
    exact isEpsInClassMatrixNE_of_tab_psi (congrArg Prod.fst hcT) (congrArg Prod.snd hcT) htab

end FAAlgorithm

end Papers.arxiv_2210_12812
