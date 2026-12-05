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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regularized NPG and Multiplicative Weights Update for Tabular Matrix Games

Formalization of Section 3.1 and Appendix B.1 of Pattathil, Zhang, and Ozdaglar, *Symmetric
(Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v1`): modified symmetric NPG updates for entropy-regularized zero-sum matrix
games, policy-space equivalence to regularized multiplicative weights updates (MWU), mirror
descent and strong-monotonicity identities, uniform separation of iterates from the simplex
boundary, smoothness on interior sub-simplices, and last-iterate linear convergence in both
policy KL divergence and policy parameters.

## Main declarations

* `regNPGStep`, `regNPGSeq`, `regNPGPolicy`, `regNPGPolicy_succ_fst_eq_mwu`,
  `regNPGPolicy_succ_snd_eq_mwu`: modified NPG updates and policy-space equivalence to MWU.
* `regNPGStarTheta`, `regNPGStarNu`, `softmax_regNPGStarTheta`, `softmax_regNPGStarNu`,
  `regNPGStep_star_eq`, `regNPGSeq_sub_star_fst`, `regNPGSeq_sub_star_snd`: exact equilibrium
  parameter fixed point and error recursion.
* `negEntropyGrad`, `regGameOperator`, `lemma_MWU_a_eq`, `lemma_MWU_a`, `lemma_MWU_b_eq`,
  `lemma_MWU_b`, `regGameOperator_strongly_monotone_l1`: mirror descent three-point identity and
  strong monotonicity of the regularized game operator.
* `subSimplex`, `norm_regNPGSeq_fst_le`, `norm_regNPGSeq_snd_le`, `regNPG_kl_uniform_bound_fst`,
  `regNPG_coord_ge_kl_bound_fst`, `regNPGDelta`, `lemma_MWU_c`, `lemma_MWU_c_main`: uniform
  boundary separation of regularized MWU iterates (both parameter-ball and KL-based proofs).
* `IsRegGameOperatorLip`, `isRegGameOperatorLip_frob_add_div`,
  `two_mul_tau_le_of_isRegGameOperatorLip`: explicit smoothness constant and lower bound
  $2\tau \le L$ on interior sub-simplices.
* `thm_Policy_conv_MWU`, `thm_Policy_conv_MWU_iter`, `thm_Policy_conv_MWU_explicit`: last-iterate
  linear policy convergence in KL divergence.
* `mwuLyapConst`, `thm_Para_conv_MWU_frob`, `thm_Para_conv_MWU_card_maxNorm`,
  `thm_Para_conv_MWU_linf`, `thm_con_MWU`: last-iterate linear parameter convergence (sharp
  repaired $\ell^2$ bounds with Frobenius norm and $\max(|A|, |B|)\,\|Q\|_\infty^2$, and exact
  dimension-free $\ell^\infty$ bound).

## Source correspondence

`Tabular_Matrix.tex` (`\eqref{equ:new_NPG_1}`,
`\eqref{equ:new_NPG_2}`, `\eqref{eq:policy_evol_MWU}`,
`\eqref{eq:MWU_L_m}`) and
`Appendix.tex` (`\label{subsec:MWU_app}`, `\eqref{eq:KL_UB}`, `\eqref{eq:MWU_L}`).

## Formalization Notes

* In `Appendix.tex` (Section `\label{subsec:MWU_app}`), the regularized game operator is written
  as $Mz + \tau \nabla \mathcal{H}(z)$ even though `Formulation.tex` defines Shannon entropy
  $\mathcal{H}(p) = -\sum_a p(a) \log p(a)$; the monotone regularized operator uses
  $\nabla(-\mathcal{H})(p) = \mathbf{1} + \log p$ (`negEntropyGrad`), which makes
  `\label{lemma:MWU_a}`, and `\label{thm:Policy_conv_MWU}` hold cleanly.
* In `Appendix.tex` (proof of `\label{thm:Para_conv_MWU}`), the step
  $\|Q (h^\star - h_{\nu_t})\|_2^2 \le \|Q\|_\infty^2 \|h^\star - h_{\nu_t}\|_1^2$ omits a
  dimension factor in $\ell^2$. We formalize the sharp repaired $\ell^2$ convergence theorems
  (replacing $\|Q\|_\infty^2$ with $\|Q\|_F^2$ and with $\max(|A|, |B|) \|Q\|_\infty^2$) as well
  as the exact dimension-free $\ell^\infty$ parameter convergence theorem.
-/

@[expose] public section

open Filter Set Topology ProbabilityTheory InformationTheory GameTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Modified NPG updates, MWU equivalence, and equilibrium fixed point -/

section ModifiedNPG
variable {A B : Type*} [Fintype A] [Fintype B]

/-- One step of the modified symmetric NPG update (`Tabular_Matrix.tex` eqs.
`\eqref{equ:new_NPG_1}`–`\eqref{equ:new_NPG_2}`):
`θ_{t+1} = (1 - η τ) θ_t - η Q h_{ν_t}`, `ν_{t+1} = (1 - η τ) ν_t + η Qᵀ g_{θ_t}`. -/
noncomputable def regNPGStep (Q : Matrix A B ℝ) (τ η : ℝ)
    (θν : (A → ℝ) × (B → ℝ)) : (A → ℝ) × (B → ℝ) :=
  ((1 - η * τ) • θν.1 - η • (Q *ᵥ softmax θν.2),
   (1 - η * τ) • θν.2 + η • (Qᵀ *ᵥ softmax θν.1))

/-- Iterate sequence `(θ_t, ν_t)` of modified symmetric NPG initialized at `(θ₀, ν₀)`. -/
noncomputable def regNPGSeq (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) : ℕ → (A → ℝ) × (B → ℝ)
  | 0 => (θ₀, ν₀)
  | t + 1 => regNPGStep Q τ η (regNPGSeq Q τ η θ₀ ν₀ t)

/-- Softmax policy pair `z_t = (g_{θ_t}, h_{ν_t})` induced by `regNPGSeq`. -/
noncomputable def regNPGPolicy (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) : (A → ℝ) × (B → ℝ) :=
  (softmax (regNPGSeq Q τ η θ₀ ν₀ t).1, softmax (regNPGSeq Q τ η θ₀ ν₀ t).2)

/-- Definitional formula for `regNPGStep` first coordinate. -/
theorem regNPGStep_fst (Q : Matrix A B ℝ) (τ η : ℝ) (θν : (A → ℝ) × (B → ℝ)) :
    (regNPGStep Q τ η θν).1 = (1 - η * τ) • θν.1 - η • (Q *ᵥ softmax θν.2) := rfl
/-- Definitional formula for `regNPGStep` second coordinate. -/
theorem regNPGStep_snd (Q : Matrix A B ℝ) (τ η : ℝ) (θν : (A → ℝ) × (B → ℝ)) :
    (regNPGStep Q τ η θν).2 = (1 - η * τ) • θν.2 + η • (Qᵀ *ᵥ softmax θν.1) := rfl
/-- Initial value of `regNPGSeq`. -/
@[simp] theorem regNPGSeq_zero (Q : Matrix A B ℝ) (τ η : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) :
    regNPGSeq Q τ η θ₀ ν₀ 0 = (θ₀, ν₀) := rfl
/-- Recursive step of `regNPGSeq`. -/
theorem regNPGSeq_succ (Q : Matrix A B ℝ) (τ η : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    regNPGSeq Q τ η θ₀ ν₀ (t + 1) = regNPGStep Q τ η (regNPGSeq Q τ η θ₀ ν₀ t) := rfl
/-- First coordinate of `regNPGPolicy`. -/
theorem regNPGPolicy_fst (Q : Matrix A B ℝ) (τ η : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (regNPGPolicy Q τ η θ₀ ν₀ t).1 = softmax (regNPGSeq Q τ η θ₀ ν₀ t).1 := rfl
/-- Second coordinate of `regNPGPolicy`. -/
theorem regNPGPolicy_snd (Q : Matrix A B ℝ) (τ η : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (regNPGPolicy Q τ η θ₀ ν₀ t).2 = softmax (regNPGSeq Q τ η θ₀ ν₀ t).2 := rfl
/-- Player 1's policy iterate is a probability distribution. -/
theorem isProbDist_regNPGPolicy_fst [Nonempty A] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) : IsProbDist (regNPGPolicy Q τ η θ₀ ν₀ t).1 :=
  isProbDist_softmax _
/-- Player 2's policy iterate is a probability distribution. -/
theorem isProbDist_regNPGPolicy_snd [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) : IsProbDist (regNPGPolicy Q τ η θ₀ ν₀ t).2 :=
  isProbDist_softmax _
/-- Every coordinate of player 1's policy iterate is strictly positive. -/
theorem regNPGPolicy_fst_pos [Nonempty A] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) (a : A) : 0 < (regNPGPolicy Q τ η θ₀ ν₀ t).1 a :=
  softmax_pos _ a
/-- Every coordinate of player 2's policy iterate is strictly positive. -/
theorem regNPGPolicy_snd_pos [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) (b : B) : 0 < (regNPGPolicy Q τ η θ₀ ν₀ t).2 b :=
  softmax_pos _ b

private lemma softmax_affine_mwu {X : Type*} [Fintype X] [Nonempty X]
    (α : ℝ) (θ u : X → ℝ) (x : X) :
    softmax (α • θ + u) x = (softmax θ x ^ α * Real.exp (u x)) /
      ∑ y : X, softmax θ y ^ α * Real.exp (u y) := by
  have hrew : ∀ y : X, softmax θ y ^ α * Real.exp (u y) =
      Real.exp (-α * Real.log (∑ z : X, Real.exp (θ z))) * Real.exp ((α • θ + u) y) := fun y ↦ by
    rw [Real.rpow_def_of_pos (softmax_pos θ y), ← Real.exp_add, ← Real.exp_add, log_softmax]
    congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero _), softmax_apply]

/-- Policy-space equivalence of modified NPG to regularized MWU for player 1
(`Tabular_Matrix.tex` eq. `\eqref{eq:policy_evol_MWU}`):
`g_{t+1}(a) = g_t(a)^{1 - η τ} exp(-η (Q h_t)_a) / Z`. -/
theorem regNPGPolicy_succ_fst_eq_mwu [Nonempty A] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) (a : A) :
    (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)).1 a =
      ((regNPGPolicy Q τ η θ₀ ν₀ t).1 a ^ (1 - η * τ) *
        Real.exp (-η * (Q *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).2) a)) /
      ∑ a' : A, (regNPGPolicy Q τ η θ₀ ν₀ t).1 a' ^ (1 - η * τ) *
        Real.exp (-η * (Q *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).2) a') := by
  have h := softmax_affine_mwu (1 - η * τ) (regNPGSeq Q τ η θ₀ ν₀ t).1
    ((-η) • (Q *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).2)) a
  have heq : (1 - η * τ) • (regNPGSeq Q τ η θ₀ ν₀ t).1 +
      (-η) • (Q *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).2) = (regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 := by
    ext x; simp [regNPGSeq_succ, regNPGStep_fst, regNPGPolicy_snd]; ring
  simpa only [regNPGPolicy_fst, heq, Pi.smul_apply, smul_eq_mul] using h

/-- Policy-space equivalence of modified NPG to regularized MWU for player 2
(`Tabular_Matrix.tex` eq. `\eqref{eq:policy_evol_MWU}`):
`h_{t+1}(b) = h_t(b)^{1 - η τ} exp(η (Qᵀ g_t)_b) / Z`. -/
theorem regNPGPolicy_succ_snd_eq_mwu [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) (b : B) :
    (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)).2 b =
      ((regNPGPolicy Q τ η θ₀ ν₀ t).2 b ^ (1 - η * τ) *
        Real.exp (η * (Qᵀ *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).1) b)) /
      ∑ b' : B, (regNPGPolicy Q τ η θ₀ ν₀ t).2 b' ^ (1 - η * τ) *
        Real.exp (η * (Qᵀ *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).1) b') := by
  simpa only [regNPGPolicy_fst, regNPGPolicy_snd, regNPGSeq_succ, regNPGStep_snd, Pi.smul_apply,
    smul_eq_mul] using softmax_affine_mwu (1 - η * τ) (regNPGSeq Q τ η θ₀ ν₀ t).2
      (η • (Qᵀ *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).1)) b

/-- Equilibrium parameter `θ⋆ = -Q h⋆ / τ` (`Tabular_Matrix.tex` `\label{thm:con_MWU}`). -/
noncomputable def regNPGStarTheta (Q : Matrix A B ℝ) (τ : ℝ) : A → ℝ :=
  fun a ↦ -(Q *ᵥ (entrRegMatrixSaddle Q τ).2) a / τ

/-- Equilibrium parameter `ν⋆ = Qᵀ g⋆ / τ` (`Tabular_Matrix.tex` `\label{thm:con_MWU}`). -/
noncomputable def regNPGStarNu (Q : Matrix A B ℝ) (τ : ℝ) : B → ℝ :=
  fun b ↦ (Qᵀ *ᵥ (entrRegMatrixSaddle Q τ).1) b / τ

/-- `softmax (regNPGStarTheta Q τ) = g⋆` for `τ > 0`. -/
theorem softmax_regNPGStarTheta [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    softmax (regNPGStarTheta Q τ) = (entrRegMatrixSaddle Q τ).1 := by
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec Q hτ.le
  exact ((entrRegMatrixPayoff_saddle_iff_softmax Q hτ hg hh).mp hs).1.symm

/-- `softmax (regNPGStarNu Q τ) = h⋆` for `τ > 0`. -/
theorem softmax_regNPGStarNu [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    softmax (regNPGStarNu Q τ) = (entrRegMatrixSaddle Q τ).2 := by
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec Q hτ.le
  exact ((entrRegMatrixPayoff_saddle_iff_softmax Q hτ hg hh).mp hs).2.symm

/-- `(θ⋆, ν⋆)` is an exact fixed point of `regNPGStep Q τ η` for every `τ > 0` and `η`. -/
theorem regNPGStep_star_eq [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) (η : ℝ) :
    regNPGStep Q τ η (regNPGStarTheta Q τ, regNPGStarNu Q τ) =
      (regNPGStarTheta Q τ, regNPGStarNu Q τ) := by
  apply Prod.ext
  · ext a
    simp only [regNPGStep_fst, softmax_regNPGStarNu Q hτ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      regNPGStarTheta]
    field_simp [hτ.ne']; ring
  · ext b
    simp only [regNPGStep_snd, softmax_regNPGStarTheta Q hτ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, regNPGStarNu]
    field_simp [hτ.ne']; ring

/-- Single-player contraction when player 2 plays `h⋆` (`Appendix.tex` eq. (232)):
`‖((1 - η τ) θ - η Q h⋆) - θ⋆‖₂² = (1 - η τ)² ‖θ - θ⋆‖₂²`. -/
theorem l2NormSq_fixed_opponent_step (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) (η : ℝ)
    (θ : A → ℝ) :
    l2NormSq (((1 - η * τ) • θ - η • (Q *ᵥ (entrRegMatrixSaddle Q τ).2)) - regNPGStarTheta Q τ) =
      (1 - η * τ) ^ 2 * l2NormSq (θ - regNPGStarTheta Q τ) := by
  have hsub : ((1 - η * τ) • θ - η • (Q *ᵥ (entrRegMatrixSaddle Q τ).2)) - regNPGStarTheta Q τ =
      (1 - η * τ) • (θ - regNPGStarTheta Q τ) := by
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, regNPGStarTheta]
    field_simp [hτ.ne']; ring
  rw [hsub, l2NormSq_smul]

/-- Exact error recursion for player 1's parameter iterate:
`θ_{t+1} - θ⋆ = (1 - η τ) (θ_t - θ⋆) + η Q (h⋆ - h_t)` (`Appendix.tex` eq. (253)). -/
theorem regNPGSeq_sub_star_fst (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) (η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ =
      (1 - η * τ) • ((regNPGSeq Q τ η θ₀ ν₀ t).1 - regNPGStarTheta Q τ) +
        η • (Q *ᵥ ((entrRegMatrixSaddle Q τ).2 - (regNPGPolicy Q τ η θ₀ ν₀ t).2)) := by
  ext a
  simp only [regNPGSeq_succ, regNPGStep_fst, regNPGPolicy_snd, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, regNPGStarTheta]
  field_simp [hτ.ne']; ring

/-- Exact error recursion for player 2's parameter iterate:
`ν_{t+1} - ν⋆ = (1 - η τ) (ν_t - ν⋆) + η Qᵀ (g_t - g⋆)`. -/
theorem regNPGSeq_sub_star_snd (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) (η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ =
      (1 - η * τ) • ((regNPGSeq Q τ η θ₀ ν₀ t).2 - regNPGStarNu Q τ) +
        η • (Qᵀ *ᵥ ((regNPGPolicy Q τ η θ₀ ν₀ t).1 - (entrRegMatrixSaddle Q τ).1)) := by
  ext b
  simp only [regNPGSeq_succ, regNPGStep_snd, regNPGPolicy_fst, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, regNPGStarNu]
  field_simp [hτ.ne']; ring

end ModifiedNPG

/-! ### 2. Regularized game operator and Mirror Descent lemmas (`lemma:MWU_a`, `lemma:MWU_b`) -/

section MirrorDescentLemmas
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Joint inner product `⟨u₁, v₁⟩ + ⟨u₂, v₂⟩` on `(A → ℝ) × (B → ℝ)`. -/
def pairInner (u v : (A → ℝ) × (B → ℝ)) : ℝ := vecInner u.1 v.1 + vecInner u.2 v.2

/-- Squared joint Euclidean norm `‖u.1‖₂² + ‖u.2‖₂²` on `(A → ℝ) × (B → ℝ)`. -/
def pairL2NormSq (u : (A → ℝ) × (B → ℝ)) : ℝ := l2NormSq u.1 + l2NormSq u.2

/-- Joint Euclidean norm `√(‖u.1‖₂² + ‖u.2‖₂²)` on `(A → ℝ) × (B → ℝ)`. -/
noncomputable def pairL2Norm (u : (A → ℝ) × (B → ℝ)) : ℝ := Real.sqrt (pairL2NormSq u)

/-- `pairL2NormSq u` is nonnegative. -/
theorem pairL2NormSq_nonneg (u : (A → ℝ) × (B → ℝ)) : 0 ≤ pairL2NormSq u :=
  add_nonneg (l2NormSq_nonneg u.1) (l2NormSq_nonneg u.2)

/-- `pairL2Norm u` is nonnegative. -/
theorem pairL2Norm_nonneg (u : (A → ℝ) × (B → ℝ)) : 0 ≤ pairL2Norm u := Real.sqrt_nonneg _

/-- `pairL2Norm u ^ 2 = pairL2NormSq u`. -/
theorem pairL2Norm_sq (u : (A → ℝ) × (B → ℝ)) : pairL2Norm u ^ 2 = pairL2NormSq u :=
  Real.sq_sqrt (pairL2NormSq_nonneg u)

/-- Cauchy–Schwarz inequality on `(A → ℝ) × (B → ℝ)`. -/
theorem abs_pairInner_le_pairL2Norm_mul (u v : (A → ℝ) × (B → ℝ)) :
    |pairInner u v| ≤ pairL2Norm u * pairL2Norm v := by
  have h1 := abs_vecInner_le_sqrt_l2NormSq u.1 v.1
  have h2 := abs_vecInner_le_sqrt_l2NormSq u.2 v.2
  have hsq : (Real.sqrt (l2NormSq u.1) * Real.sqrt (l2NormSq v.1) +
      Real.sqrt (l2NormSq u.2) * Real.sqrt (l2NormSq v.2)) ^ 2 ≤
      pairL2NormSq u * pairL2NormSq v := by
    have hcs : 0 ≤ (Real.sqrt (l2NormSq u.1) * Real.sqrt (l2NormSq v.2) -
        Real.sqrt (l2NormSq u.2) * Real.sqrt (l2NormSq v.1)) ^ 2 := sq_nonneg _
    rw [pairL2NormSq, pairL2NormSq]
    nlinarith [Real.sq_sqrt (l2NormSq_nonneg u.1), Real.sq_sqrt (l2NormSq_nonneg u.2),
      Real.sq_sqrt (l2NormSq_nonneg v.1), Real.sq_sqrt (l2NormSq_nonneg v.2)]
  have hbound : Real.sqrt (l2NormSq u.1) * Real.sqrt (l2NormSq v.1) +
      Real.sqrt (l2NormSq u.2) * Real.sqrt (l2NormSq v.2) ≤ pairL2Norm u * pairL2Norm v := by
    rw [pairL2Norm, pairL2Norm, ← Real.sqrt_mul (pairL2NormSq_nonneg u),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (l2NormSq u.1) * Real.sqrt (l2NormSq v.1) +
        Real.sqrt (l2NormSq u.2) * Real.sqrt (l2NormSq v.2))]
    exact Real.sqrt_le_sqrt hsq
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans hbound)

/-- Triangle inequality for `pairL2Norm`. -/
theorem pairL2Norm_add_le (u v : (A → ℝ) × (B → ℝ)) :
    pairL2Norm (u + v) ≤ pairL2Norm u + pairL2Norm v := by
  have hsq : pairL2NormSq (u + v) ≤ (pairL2Norm u + pairL2Norm v) ^ 2 := by
    have hcs := (le_abs_self (pairInner u v)).trans (abs_pairInner_le_pairL2Norm_mul u v)
    have hexp : pairL2NormSq (u + v) = pairL2NormSq u + 2 * pairInner u v + pairL2NormSq v := by
      simp only [pairL2NormSq, Prod.fst_add, Prod.snd_add, l2NormSq_add, pairInner]; ring
    rw [hexp, add_sq, pairL2Norm_sq, pairL2Norm_sq]; linarith
  calc pairL2Norm (u + v) = Real.sqrt (pairL2NormSq (u + v)) := rfl
    _ ≤ Real.sqrt ((pairL2Norm u + pairL2Norm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = pairL2Norm u + pairL2Norm v :=
        Real.sqrt_sq (add_nonneg (pairL2Norm_nonneg u) (pairL2Norm_nonneg v))

/-- Joint Pinsker inequality `pairL2NormSq (z₁ - z₂) ≤ 2 * pairKL z₁ z₂`. -/
theorem pairL2NormSq_sub_le_two_mul_pairKL {z₁ z₂ : (A → ℝ) × (B → ℝ)}
    (h11 : IsProbDist z₁.1) (h12 : IsProbDist z₁.2)
    (h21 : IsProbDist z₂.1) (h22 : IsProbDist z₂.2)
    (hs1 : ∀ a, z₂.1 a = 0 → z₁.1 a = 0) (hs2 : ∀ b, z₂.2 b = 0 → z₁.2 b = 0) :
    pairL2NormSq (z₁ - z₂) ≤ 2 * pairKL z₁ z₂ := by
  have h1 := l2Dist_sq_le_two_mul_discreteKLDiv h11 h21 hs1
  have h2 := l2Dist_sq_le_two_mul_discreteKLDiv h12 h22 hs2
  rw [← l2NormSq_sub_eq_l2Dist_sq] at h1 h2
  simp only [pairL2NormSq, Prod.fst_sub, Prod.snd_sub, pairKL_def]; linarith

/-- Gradient of negative Shannon entropy `∇(-H)(p) = 1 + log p` on the positive orthant. -/
noncomputable def negEntropyGrad (p : A → ℝ) : A → ℝ := fun a ↦ 1 + Real.log (p a)

/-- Regularized zero-sum matrix-game monotone operator
`F_τ(g, h) = (Q h + τ (1 + log g), -Qᵀ g + τ (1 + log h))`
(`Appendix.tex` Section `\label{subsec:MWU_app}`, with the true negative-entropy gradient
`∇(-H)(p) = 1 + log p`). -/
noncomputable def regGameOperator (Q : Matrix A B ℝ) (τ : ℝ)
    (z : (A → ℝ) × (B → ℝ)) : (A → ℝ) × (B → ℝ) :=
  (Q *ᵥ z.2 + τ • negEntropyGrad z.1, -(Qᵀ *ᵥ z.1) + τ • negEntropyGrad z.2)

private lemma mirror_descent_one_player {X : Type*} [Fintype X] [Nonempty X]
    (τ η : ℝ) (θ θ' v p : X → ℝ) (hp : IsProbDist p)
    (hupd : θ' = (1 - η * τ) • θ - η • v) :
    η * vecInner (v + τ • negEntropyGrad (softmax θ)) (softmax θ' - p) =
      discreteKLDiv p (softmax θ) - discreteKLDiv p (softmax θ') -
        discreteKLDiv (softmax θ') (softmax θ) := by
  set c : ℝ := η * τ * (1 - Real.log (∑ x : X, Real.exp (θ x))) +
    Real.log (∑ x : X, Real.exp (θ x)) - Real.log (∑ x : X, Real.exp (θ' x))
  have hlog : ∀ x : X,
      η * (v + τ • negEntropyGrad (softmax θ)) x =
        (Real.log (softmax θ x) - Real.log (softmax θ' x)) + c := fun x ↦ by
    have hθ'x : θ' x = (1 - η * τ) * θ x - η * v x := by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hupd x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, negEntropyGrad, log_softmax, hθ'x, c]
    ring
  have hconst_zero : ∑ x : X, c * (softmax θ' x - p x) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_softmax, hp.sum_eq_one, sub_self, mul_zero]
  rw [vecInner_apply, Finset.mul_sum]
  have hrew : ∑ x : X, η * ((v + τ • negEntropyGrad (softmax θ)) x * (softmax θ' - p) x) =
      (∑ x : X, (Real.log (softmax θ x) - Real.log (softmax θ' x)) * (softmax θ' x - p x)) +
        ∑ x : X, c * (softmax θ' x - p x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.sub_apply]
    rw [← mul_assoc, hlog x]; ring
  rw [hrew, hconst_zero, add_zero, discreteKLDiv_eq_sum_log_sub (softmax_pos θ),
    discreteKLDiv_eq_sum_log_sub (softmax_pos θ'),
    discreteKLDiv_eq_sum_log_sub (softmax_pos θ)]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Exact three-point Mirror Descent identity for regularized MWU/NPG (`Appendix.tex`
`\label{lemma:MWU_a}`). -/
theorem lemma_MWU_a_eq [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) {z : (A → ℝ) × (B → ℝ)}
    (hz1 : IsProbDist z.1) (hz2 : IsProbDist z.2) :
    η * pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t))
        (regNPGPolicy Q τ η θ₀ ν₀ (t + 1) - z) =
      pairKL z (regNPGPolicy Q τ η θ₀ ν₀ t) -
        pairKL z (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) -
        pairKL (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) (regNPGPolicy Q τ η θ₀ ν₀ t) := by
  have h1 := mirror_descent_one_player τ η (regNPGSeq Q τ η θ₀ ν₀ t).1
    (regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 (Q *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).2) z.1 hz1 rfl
  have h2 := mirror_descent_one_player τ η (regNPGSeq Q τ η θ₀ ν₀ t).2
    (regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 (-(Qᵀ *ᵥ (regNPGPolicy Q τ η θ₀ ν₀ t).1)) z.2 hz2
    (by ext b; simp [regNPGSeq_succ, regNPGStep_snd, regNPGPolicy_fst])
  simp only [pairInner, regGameOperator, regNPGPolicy_fst, regNPGPolicy_snd, Prod.fst_sub,
    Prod.snd_sub, pairKL_def] at h1 h2 ⊢
  linarith

/-- **Lemma `lemma:MWU_a`**: Mirror Descent three-point inequality for regularized MWU/NPG
(`Appendix.tex` `\label{lemma:MWU_a}`). -/
theorem lemma_MWU_a [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) (τ η : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) {z : (A → ℝ) × (B → ℝ)}
    (hz1 : IsProbDist z.1) (hz2 : IsProbDist z.2) :
    η * pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t))
        (regNPGPolicy Q τ η θ₀ ν₀ (t + 1) - z) ≤
      pairKL z (regNPGPolicy Q τ η θ₀ ν₀ t) -
        pairKL z (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) -
        pairKL (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) (regNPGPolicy Q τ η θ₀ ν₀ t) :=
  (lemma_MWU_a_eq Q τ η θ₀ ν₀ t hz1 hz2).le

/-- Mirror Descent variational optimality of `z_{t+1}` (`Appendix.tex` eq. (80)). -/
theorem regNPGPolicy_is_mirror_descent_minimizer [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) (τ η : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ)
    {z : (A → ℝ) × (B → ℝ)} (hz1 : IsProbDist z.1) (hz2 : IsProbDist z.2) :
    η * pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t))
        (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) +
      pairKL (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) (regNPGPolicy Q τ η θ₀ ν₀ t) ≤
    η * pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t)) z +
      pairKL z (regNPGPolicy Q τ η θ₀ ν₀ t) := by
  have heq := lemma_MWU_a_eq Q τ η θ₀ ν₀ t hz1 hz2
  have hkl_nn : 0 ≤ pairKL z (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) :=
    pairKL_nonneg hz1 hz2 (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ (t + 1))
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ (t + 1))
      (fun a ha ↦ absurd ha (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ (t + 1) a).ne')
      (fun b hb ↦ absurd hb (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ (t + 1) b).ne')
  have hlin : pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t))
      (regNPGPolicy Q τ η θ₀ ν₀ (t + 1) - z) =
      pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t))
        (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) -
      pairInner (regGameOperator Q τ (regNPGPolicy Q τ η θ₀ ν₀ t)) z := by
    simp only [pairInner, Prod.fst_sub, Prod.snd_sub, vecInner_sub_right]; ring
  rw [hlin] at heq; linarith

private lemma l1NormVec_sub_comm {X : Type*} [Fintype X] (p q : X → ℝ) :
    GameTheory.l1NormVec (p - q) = GameTheory.l1NormVec (q - p) := by
  simp only [GameTheory.l1NormVec_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- Exact strong monotonicity identity of `regGameOperator Q τ` in terms of symmetrized KL
divergence on strictly positive probability policy pairs. -/
theorem regGameOperator_monotone_eq_kl (Q : Matrix A B ℝ) (τ : ℝ)
    {z₁ z₂ : (A → ℝ) × (B → ℝ)}
    (hp1 : ∀ a, 0 < z₁.1 a) (hp2 : ∀ b, 0 < z₁.2 b)
    (hq1 : ∀ a, 0 < z₂.1 a) (hq2 : ∀ b, 0 < z₂.2 b) :
    pairInner (regGameOperator Q τ z₁ - regGameOperator Q τ z₂) (z₁ - z₂) =
      τ * (pairKL z₁ z₂ + pairKL z₂ z₁) := by
  have hskew : vecInner (Q *ᵥ z₁.2 - Q *ᵥ z₂.2) (z₁.1 - z₂.1) +
      vecInner (-(Qᵀ *ᵥ z₁.1) - -(Qᵀ *ᵥ z₂.1)) (z₁.2 - z₂.2) = 0 := by
    rw [← Matrix.mulVec_sub, vecInner_comm, ← matrixPayoff_eq_vecInner_mulVec]
    have h2 : -(Qᵀ *ᵥ z₁.1) - -(Qᵀ *ᵥ z₂.1) = -(Qᵀ *ᵥ (z₁.1 - z₂.1)) := by
      ext b; simp [Matrix.mulVec_sub]; ring
    rw [h2, show vecInner (-(Qᵀ *ᵥ (z₁.1 - z₂.1))) (z₁.2 - z₂.2) =
        -vecInner (Qᵀ *ᵥ (z₁.1 - z₂.1)) (z₁.2 - z₂.2) by
      simp [vecInner_apply, Finset.sum_neg_distrib],
      ← matrixPayoff_eq_vecInner_transpose_mulVec]; ring
  have hent1 : vecInner (negEntropyGrad z₁.1 - negEntropyGrad z₂.1) (z₁.1 - z₂.1) =
      discreteKLDiv z₁.1 z₂.1 + discreteKLDiv z₂.1 z₁.1 := by
    rw [vecInner_apply, discreteKLDiv_eq_sum_log_sub hq1, discreteKLDiv_eq_sum_log_sub hp1,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply, negEntropyGrad]; ring
  have hent2 : vecInner (negEntropyGrad z₁.2 - negEntropyGrad z₂.2) (z₁.2 - z₂.2) =
      discreteKLDiv z₁.2 z₂.2 + discreteKLDiv z₂.2 z₁.2 := by
    rw [vecInner_apply, discreteKLDiv_eq_sum_log_sub hq2, discreteKLDiv_eq_sum_log_sub hp2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Pi.sub_apply, negEntropyGrad]; ring
  have hfst : vecInner (regGameOperator Q τ z₁ - regGameOperator Q τ z₂).1 (z₁.1 - z₂.1) =
      vecInner (Q *ᵥ z₁.2 - Q *ᵥ z₂.2) (z₁.1 - z₂.1) +
        τ * vecInner (negEntropyGrad z₁.1 - negEntropyGrad z₂.1) (z₁.1 - z₂.1) := by
    simp only [regGameOperator, Prod.fst_sub, vecInner_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hsnd : vecInner (regGameOperator Q τ z₁ - regGameOperator Q τ z₂).2 (z₁.2 - z₂.2) =
      vecInner (-(Qᵀ *ᵥ z₁.1) - -(Qᵀ *ᵥ z₂.1)) (z₁.2 - z₂.2) +
        τ * vecInner (negEntropyGrad z₁.2 - negEntropyGrad z₂.2) (z₁.2 - z₂.2) := by
    simp only [regGameOperator, Prod.snd_sub, vecInner_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  change vecInner (regGameOperator Q τ z₁ - regGameOperator Q τ z₂).1 (z₁.1 - z₂.1) +
      vecInner (regGameOperator Q τ z₁ - regGameOperator Q τ z₂).2 (z₁.2 - z₂.2) = _
  rw [hfst, hsnd, hent1, hent2, pairKL_def, pairKL_def]; linarith

/-- `ℓ¹` strong monotonicity of `regGameOperator Q τ` via Pinsker's inequality. -/
theorem regGameOperator_strongly_monotone_l1 (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {z₁ z₂ : (A → ℝ) × (B → ℝ)}
    (h11 : IsProbDist z₁.1) (h12 : IsProbDist z₁.2)
    (h21 : IsProbDist z₂.1) (h22 : IsProbDist z₂.2)
    (hp1 : ∀ a, 0 < z₁.1 a) (hp2 : ∀ b, 0 < z₁.2 b)
    (hq1 : ∀ a, 0 < z₂.1 a) (hq2 : ∀ b, 0 < z₂.2 b) :
    τ * (GameTheory.l1NormVec (z₁.1 - z₂.1) ^ 2 + GameTheory.l1NormVec (z₁.2 - z₂.2) ^ 2) ≤
      pairInner (regGameOperator Q τ z₁ - regGameOperator Q τ z₂) (z₁ - z₂) := by
  rw [regGameOperator_monotone_eq_kl Q τ hp1 hp2 hq1 hq2, pairKL_def, pairKL_def]
  have h1 := l1NormVec_sq_le_two_mul_discreteKLDiv h11 h21 (fun a ha ↦ absurd ha (hq1 a).ne')
  have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv h21 h11 (fun a ha ↦ absurd ha (hp1 a).ne')
  have h3 := l1NormVec_sq_le_two_mul_discreteKLDiv h12 h22 (fun b hb ↦ absurd hb (hq2 b).ne')
  have h4 := l1NormVec_sq_le_two_mul_discreteKLDiv h22 h12 (fun b hb ↦ absurd hb (hp2 b).ne')
  rw [l1NormVec_sub_comm] at h2 h4; nlinarith

/-- First-order variational optimality at the saddle point `z⋆ = entrRegMatrixSaddle Q τ`:
`⟨F_τ(z⋆), z⋆ - z⟩ = 0` for every probability pair `z`. -/
theorem pairInner_regGameOperator_saddle_eq_zero [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) {z : (A → ℝ) × (B → ℝ)}
    (hz1 : IsProbDist z.1) (hz2 : IsProbDist z.2) :
    pairInner (regGameOperator Q τ (entrRegMatrixSaddle Q τ))
      (entrRegMatrixSaddle Q τ - z) = 0 := by
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have h1 : vecInner (Q *ᵥ (entrRegMatrixSaddle Q τ).2 +
      τ • negEntropyGrad (entrRegMatrixSaddle Q τ).1) ((entrRegMatrixSaddle Q τ).1 - z.1) = 0 := by
    have hconst : Q *ᵥ (entrRegMatrixSaddle Q τ).2 +
        τ • negEntropyGrad (entrRegMatrixSaddle Q τ).1 =
        fun _ ↦ τ * (1 - Real.log (∑ a : A, Real.exp (regNPGStarTheta Q τ a))) := by
      ext a; rw [← softmax_regNPGStarTheta Q hτ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, negEntropyGrad, log_softmax,
        regNPGStarTheta]
      field_simp [hτ.ne']; ring
    rw [hconst]; exact vecInner_const_sub_eq_zero _ hgS hz1
  have h2 : vecInner (-(Qᵀ *ᵥ (entrRegMatrixSaddle Q τ).1) +
      τ • negEntropyGrad (entrRegMatrixSaddle Q τ).2) ((entrRegMatrixSaddle Q τ).2 - z.2) = 0 := by
    have hconst : -(Qᵀ *ᵥ (entrRegMatrixSaddle Q τ).1) +
        τ • negEntropyGrad (entrRegMatrixSaddle Q τ).2 =
        fun _ ↦ τ * (1 - Real.log (∑ b : B, Real.exp (regNPGStarNu Q τ b))) := by
      ext b; rw [← softmax_regNPGStarNu Q hτ]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, negEntropyGrad,
        log_softmax, regNPGStarNu]
      field_simp [hτ.ne']; ring
    rw [hconst]; exact vecInner_const_sub_eq_zero _ hhS hz2
  simp only [pairInner, regGameOperator, Prod.fst_sub, Prod.snd_sub, h1, h2, add_zero]

/-- Exact symmetrized-KL identity for `Appendix.tex` `\label{lemma:MWU_b}`:
`η ⟨F_τ(z), z⋆ - z⟩ = -η τ (KL(z ‖ z⋆) + KL(z⋆ ‖ z))`. -/
theorem lemma_MWU_b_eq [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) (η : ℝ) {z : (A → ℝ) × (B → ℝ)}
    (hz1 : IsProbDist z.1) (hz2 : IsProbDist z.2)
    (hp1 : ∀ a, 0 < z.1 a) (hp2 : ∀ b, 0 < z.2 b) :
    η * pairInner (regGameOperator Q τ z) (entrRegMatrixSaddle Q τ - z) =
      -(η * τ) * (pairKL z (entrRegMatrixSaddle Q τ) + pairKL (entrRegMatrixSaddle Q τ) z) := by
  have hS1_pos : ∀ a, 0 < (entrRegMatrixSaddle Q τ).1 a := fun a ↦ by
    rw [← softmax_regNPGStarTheta Q hτ]; exact softmax_pos _ a
  have hS2_pos : ∀ b, 0 < (entrRegMatrixSaddle Q τ).2 b := fun b ↦ by
    rw [← softmax_regNPGStarNu Q hτ]; exact softmax_pos _ b
  have hzero := pairInner_regGameOperator_saddle_eq_zero Q hτ hz1 hz2
  have hmon := regGameOperator_monotone_eq_kl Q τ hp1 hp2 hS1_pos hS2_pos
  have hrew : pairInner (regGameOperator Q τ z) (entrRegMatrixSaddle Q τ - z) =
      pairInner (regGameOperator Q τ (entrRegMatrixSaddle Q τ)) (entrRegMatrixSaddle Q τ - z) -
        pairInner (regGameOperator Q τ z - regGameOperator Q τ (entrRegMatrixSaddle Q τ))
          (z - entrRegMatrixSaddle Q τ) := by
    simp only [pairInner, Prod.fst_sub, Prod.snd_sub, vecInner_sub_left, vecInner_sub_right]; ring
  rw [hrew, hzero, zero_sub, hmon]; ring

/-- **Lemma `lemma:MWU_b`**: `η ⟨F_τ(z), z⋆ - z⟩ ≤ -η τ (KL(z ‖ z⋆) + KL(z⋆ ‖ z))`
(`Appendix.tex` `\label{lemma:MWU_b}`). -/
theorem lemma_MWU_b [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ : ℝ} (hτ : 0 < τ) (η : ℝ) {z : (A → ℝ) × (B → ℝ)}
    (hz1 : IsProbDist z.1) (hz2 : IsProbDist z.2)
    (hp1 : ∀ a, 0 < z.1 a) (hp2 : ∀ b, 0 < z.2 b) :
    η * pairInner (regGameOperator Q τ z) (entrRegMatrixSaddle Q τ - z) ≤
      -(η * τ) * (pairKL z (entrRegMatrixSaddle Q τ) + pairKL (entrRegMatrixSaddle Q τ) z) :=
  (lemma_MWU_b_eq Q hτ η hz1 hz2 hp1 hp2).le

end MirrorDescentLemmas

/-! ### 3. Boundary separation (`lemma:MWU_c`, `lemma:MWU_c_main`) and smoothness (`eq:MWU_L`) -/

section BoundarySeparationAndSmoothness
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Interior sub-simplex `Δ_δ = {p ∈ Δ | ∀ a, δ ≤ p a}` bounded away from the boundary by `δ`. -/
def subSimplex (δ : ℝ) : Set (A → ℝ) := {p : A → ℝ | IsProbDist p ∧ ∀ a : A, δ ≤ p a}

private lemma matrix_transpose_norm_eq (Q : Matrix A B ℝ) : ‖Qᵀ‖ = ‖Q‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun b ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun a ↦ ?_
    simpa [Real.norm_eq_abs, Matrix.transpose_apply] using abs_matrix_entry_le_norm Q a b
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg Qᵀ)).mpr fun a ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg Qᵀ)).mpr fun b ↦ ?_
    simpa [Real.norm_eq_abs, Matrix.transpose_apply] using abs_matrix_entry_le_norm Qᵀ b a

private lemma norm_mulVec_softmax_le [Nonempty B] (Q : Matrix A B ℝ) (ν : B → ℝ) :
    ‖Q *ᵥ softmax ν‖ ≤ ‖Q‖ := by
  have hl1 : GameTheory.l1NormVec (softmax ν) = 1 := by
    rw [GameTheory.l1NormVec_apply]
    simp_rw [abs_of_nonneg (softmax_nonneg ν _)]
    exact sum_softmax ν
  simpa [hl1] using pi_norm_mulVec_le Q (softmax ν)

private lemma norm_affine_step_le {X : Type*} [Fintype X] {τ η R M : ℝ}
    (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1) (hMR : M / τ ≤ R)
    {u v : X → ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ M) :
    ‖(1 - η * τ) • u + η • v‖ ≤ R := by
  have hM : M ≤ τ * R := by
    calc M = τ * (M / τ) := by field_simp [hτ.ne']
      _ ≤ τ * R := mul_le_mul_of_nonneg_left hMR hτ.le
  calc ‖(1 - η * τ) • u + η • v‖
      ≤ ‖(1 - η * τ) • u‖ + ‖η • v‖ := norm_add_le _ _
    _ = (1 - η * τ) * ‖u‖ + η * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hητ), abs_of_nonneg hη0]
    _ ≤ (1 - η * τ) * R + η * (τ * R) := add_le_add
          (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hητ))
          (mul_le_mul_of_nonneg_left (hv.trans hM) hη0)
    _ = R := by ring

/-- Uniform sup-norm bound on player 1's parameter iterates for all `0 ≤ η` with `η * τ ≤ 1`:
`‖θ_t‖_∞ ≤ max(‖θ₀‖_∞, ‖Q‖_∞ / τ)`. -/
theorem norm_regNPGSeq_fst_le [Nonempty B] (Q : Matrix A B ℝ) {τ η : ℝ}
    (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    ‖(regNPGSeq Q τ η θ₀ ν₀ t).1‖ ≤ max ‖θ₀‖ (‖Q‖ / τ) := by
  induction t with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [regNPGSeq_succ, regNPGStep_fst, sub_eq_add_neg, ← smul_neg]
    exact norm_affine_step_le hτ hη0 hητ (le_max_right _ _) ih
      (by rw [norm_neg]; exact norm_mulVec_softmax_le Q _)

/-- Uniform sup-norm bound on player 2's parameter iterates for all `0 ≤ η` with `η * τ ≤ 1`:
`‖ν_t‖_∞ ≤ max(‖ν₀‖_∞, ‖Q‖_∞ / τ)`. -/
theorem norm_regNPGSeq_snd_le [Nonempty A] (Q : Matrix A B ℝ) {τ η : ℝ}
    (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    ‖(regNPGSeq Q τ η θ₀ ν₀ t).2‖ ≤ max ‖ν₀‖ (‖Q‖ / τ) := by
  induction t with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [regNPGSeq_succ, regNPGStep_snd]
    refine norm_affine_step_le hτ hη0 hητ (le_max_right _ _) ih ?_
    rw [← matrix_transpose_norm_eq Q]; exact norm_mulVec_softmax_le Qᵀ _

private lemma softmax_ge_exp_neg_two_mul_norm [Nonempty A] {θ : A → ℝ} {R : ℝ}
    (hR : ‖θ‖ ≤ R) (a : A) :
    Real.exp (-2 * R) / (Fintype.card A : ℝ) ≤ softmax θ a := by
  have hcoord : ∀ b : A, -R ≤ θ b ∧ θ b ≤ R := fun b ↦
    abs_le.mp ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ b : |θ b| ≤ ‖θ‖).trans hR)
  have hden_pos : 0 < ∑ b : A, Real.exp (θ b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hden_le : ∑ b : A, Real.exp (θ b) ≤ (Fintype.card A : ℝ) * Real.exp R := by
    calc ∑ b : A, Real.exp (θ b)
        ≤ ∑ _b : A, Real.exp R := Finset.sum_le_sum fun b _ ↦ Real.exp_le_exp.mpr (hcoord b).2
      _ = (Fintype.card A : ℝ) * Real.exp R := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [softmax_apply]
  calc Real.exp (-2 * R) / (Fintype.card A : ℝ)
      = Real.exp (-R) / ((Fintype.card A : ℝ) * Real.exp R) := by
        rw [show (-2 * R : ℝ) = -R + (-R) by ring, Real.exp_add, Real.exp_neg]
        field_simp [hcard_pos.ne', (Real.exp_pos R).ne']
    _ ≤ Real.exp (θ a) / ((Fintype.card A : ℝ) * Real.exp R) :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hcoord a).1)
          (mul_nonneg hcard_pos.le (Real.exp_pos R).le)
    _ ≤ Real.exp (θ a) / ∑ b : A, Real.exp (θ b) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le

/-- One-step KL upper bound for player 1 (`Appendix.tex`, proof of `\label{lemma:MWU_c}`). -/
theorem regNPG_kl_one_step_fst [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)).1 ≤
      (1 - η * τ) * discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ t).1 +
        2 * η * τ * Real.log (Fintype.card A) + 2 * η * ‖Q‖ := by
  set gStar := (entrRegMatrixSaddle Q τ).1
  set g_t := (regNPGPolicy Q τ η θ₀ ν₀ t).1
  set g' := (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)).1
  set h_t := (regNPGPolicy Q τ η θ₀ ν₀ t).2
  have hgStar : IsProbDist gStar := (entrRegMatrixSaddle_spec Q hτ.le).1
  have hg' : IsProbDist g' := isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ (t + 1)
  have hh_t : IsProbDist h_t := isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ t
  have hmd : η * vecInner (Q *ᵥ h_t + τ • negEntropyGrad g_t) (g' - gStar) =
      discreteKLDiv gStar g_t - discreteKLDiv gStar g' - discreteKLDiv g' g_t :=
    mirror_descent_one_player τ η (regNPGSeq Q τ η θ₀ ν₀ t).1
      (regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 (Q *ᵥ h_t) gStar hgStar rfl
  have hlog_part : vecInner (negEntropyGrad g_t) (g' - gStar) =
      shannonEntropy gStar + discreteKLDiv gStar g_t -
        (shannonEntropy g' + discreteKLDiv g' g_t) := by
    have h1 := discreteKLDiv_eq_neg_shannonEntropy_sub (p := gStar)
      (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ t)
    have h2 := discreteKLDiv_eq_neg_shannonEntropy_sub (p := g')
      (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ t)
    have hconst : vecInner (fun _ : A ↦ (1 : ℝ)) (g' - gStar) = 0 :=
      vecInner_const_sub_eq_zero 1 hg' hgStar
    have hsplit : vecInner (negEntropyGrad g_t) (g' - gStar) =
        vecInner (fun _ : A ↦ (1 : ℝ)) (g' - gStar) +
          vecInner (fun a ↦ Real.log (g_t a)) (g' - gStar) := by
      simp only [vecInner_apply, negEntropyGrad, add_mul, Finset.sum_add_distrib]
    rw [hsplit, hconst, zero_add, vecInner_sub_right, vecInner_comm _ g', vecInner_comm _ gStar]
    linarith
  have hsplit_md : η * vecInner (Q *ᵥ h_t + τ • negEntropyGrad g_t) (g' - gStar) =
      η * vecInner (Q *ᵥ h_t) (g' - gStar) +
        η * τ * vecInner (negEntropyGrad g_t) (g' - gStar) := by
    rw [vecInner_add_left, vecInner_smul_left]; ring
  have hkl_nn : 0 ≤ discreteKLDiv g' g_t :=
    discreteKLDiv_nonneg hg'.nonneg (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ t).nonneg
      hg'.sum_eq_one (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ t).sum_eq_one
      fun a ha ↦ absurd ha (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ t a).ne'
  have hent_le : shannonEntropy g' ≤ Real.log (Fintype.card A) := shannonEntropy_le_log_card hg'
  have hent_nn : 0 ≤ shannonEntropy gStar := shannonEntropy_nonneg hgStar
  have hlog_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hQ_bound : -vecInner (Q *ᵥ h_t) (g' - gStar) ≤ 2 * ‖Q‖ := by
    have hmul : ∀ a : A, |(Q *ᵥ h_t) a| ≤ ‖Q‖ := fun a ↦ by
      have hl1 : GameTheory.l1NormVec h_t = 1 := by
        rw [GameTheory.l1NormVec_apply]
        simp_rw [abs_of_nonneg (hh_t.nonneg _)]; exact hh_t.sum_eq_one
      simpa [hl1] using abs_mulVec_apply_le Q h_t a
    have hl1_diff : ∑ a : A, |g' a - gStar a| ≤ 2 := by
      calc ∑ a : A, |g' a - gStar a|
          ≤ ∑ a : A, (g' a + gStar a) := Finset.sum_le_sum fun a _ ↦ by
            have := abs_sub (g' a) (gStar a)
            rwa [abs_of_nonneg (hg'.nonneg a), abs_of_nonneg (hgStar.nonneg a)] at this
        _ = 2 := by rw [Finset.sum_add_distrib, hg'.sum_eq_one, hgStar.sum_eq_one]; norm_num
    calc -vecInner (Q *ᵥ h_t) (g' - gStar)
        ≤ |vecInner (Q *ᵥ h_t) (g' - gStar)| := neg_le_abs _
      _ ≤ ∑ a : A, |(Q *ᵥ h_t) a * (g' a - gStar a)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, |(Q *ᵥ h_t) a| * |g' a - gStar a| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ a : A, ‖Q‖ * |g' a - gStar a| :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hmul a) (abs_nonneg _)
      _ = ‖Q‖ * ∑ a : A, |g' a - gStar a| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖Q‖ * 2 := mul_le_mul_of_nonneg_left hl1_diff (norm_nonneg Q)
      _ = 2 * ‖Q‖ := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hητ) hkl_nn, mul_nonneg hη0 hτ.le]

/-- Uniform KL upper bound (`Appendix.tex` eq. `\eqref{eq:KL_UB}`):
`KL(g⋆ ‖ g_t) ≤ 2 log |A| + 2 ‖Q‖_∞ / τ + KL(g⋆ ‖ g_0)` for all `t`. -/
theorem regNPG_kl_uniform_bound_fst [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ t).1 ≤
      2 * Real.log (Fintype.card A) + 2 * ‖Q‖ / τ +
        discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ 0).1 := by
  set M := 2 * Real.log (Fintype.card A) + 2 * ‖Q‖ / τ
  set kl0 := discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ 0).1
  have hkl0_nn : 0 ≤ kl0 :=
    discreteKLDiv_nonneg (entrRegMatrixSaddle_spec Q hτ.le).1.nonneg
      (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ 0).nonneg
      (entrRegMatrixSaddle_spec Q hτ.le).1.sum_eq_one
      (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ 0).sum_eq_one
      fun a ha ↦ absurd ha (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ 0 a).ne'
  have hM_nn : 0 ≤ M := add_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
    (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg Q)) hτ.le)
  induction t with
  | zero => linarith
  | succ k ih =>
    have hstep := regNPG_kl_one_step_fst Q hτ hη0 hητ θ₀ ν₀ k
    have hητ_M : η * τ * M = 2 * η * τ * Real.log (Fintype.card A) + 2 * η * ‖Q‖ := by
      simp only [M]; field_simp [hτ.ne']
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hητ)
    nlinarith [mul_nonneg (mul_nonneg hη0 hτ.le) hkl0_nn]

/-- KL-based coordinatewise lower bound (`Appendix.tex`, proof of `\label{lemma:MWU_c}`). -/
theorem regNPG_coord_ge_kl_bound_fst [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η gMin : ℝ} (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1)
    (hgMin_pos : 0 < gMin) (hgMin : ∀ a : A, gMin ≤ (entrRegMatrixSaddle Q τ).1 a)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) (a : A) :
    Real.exp ((-1 / gMin) * (2 * Real.log (Fintype.card A) + 2 * ‖Q‖ / τ +
        discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ 0).1 +
        shannonEntropy (entrRegMatrixSaddle Q τ).1)) ≤
      (regNPGPolicy Q τ η θ₀ ν₀ t).1 a := by
  set gStar := (entrRegMatrixSaddle Q τ).1
  set g_t := (regNPGPolicy Q τ η θ₀ ν₀ t).1
  have hgt_pos : ∀ x : A, 0 < g_t x := regNPGPolicy_fst_pos Q τ η θ₀ ν₀ t
  have hneg_log_nn : ∀ x : A, 0 ≤ -Real.log (g_t x) := fun x ↦
    neg_nonneg.mpr (Real.log_nonpos (hgt_pos x).le <|
      (Finset.single_le_sum (fun y _ ↦ (hgt_pos y).le) (Finset.mem_univ x)).trans_eq
        (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ t).sum_eq_one)
  have hkl_sum : discreteKLDiv gStar g_t + shannonEntropy gStar =
      ∑ x : A, gStar x * (-Real.log (g_t x)) := by
    rw [discreteKLDiv_eq_neg_shannonEntropy_sub hgt_pos, vecInner_apply]
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  have hterm : gMin * (-Real.log (g_t a)) ≤ discreteKLDiv gStar g_t + shannonEntropy gStar := by
    calc gMin * (-Real.log (g_t a))
        ≤ gStar a * (-Real.log (g_t a)) := mul_le_mul_of_nonneg_right (hgMin a) (hneg_log_nn a)
      _ ≤ ∑ x : A, gStar x * (-Real.log (g_t x)) :=
          Finset.single_le_sum (fun x _ ↦
            mul_nonneg ((entrRegMatrixSaddle_spec Q hτ.le).1.nonneg x) (hneg_log_nn x))
            (Finset.mem_univ a)
      _ = discreteKLDiv gStar g_t + shannonEntropy gStar := hkl_sum.symm
  have hkl_ub := regNPG_kl_uniform_bound_fst Q hτ hη0 hητ θ₀ ν₀ t
  set Bnd := 2 * Real.log (Fintype.card A) + 2 * ‖Q‖ / τ +
    discreteKLDiv gStar (regNPGPolicy Q τ η θ₀ ν₀ 0).1 + shannonEntropy gStar
  have hlog_ge : (-1 / gMin) * Bnd ≤ Real.log (g_t a) := by
    rw [show (-1 / gMin) * Bnd = -Bnd / gMin by ring, div_le_iff₀ hgMin_pos]; linarith
  calc Real.exp ((-1 / gMin) * Bnd) ≤ Real.exp (Real.log (g_t a)) := Real.exp_le_exp.mpr hlog_ge
    _ = g_t a := Real.exp_log (hgt_pos a)

/-- Explicit `η`-independent uniform boundary margin `δ > 0` for regularized MWU/NPG iterates. -/
noncomputable def regNPGDelta (Q : Matrix A B ℝ) (τ : ℝ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) : ℝ :=
  min (Real.exp (-2 * max ‖θ₀‖ (‖Q‖ / τ)) / (2 * (Fintype.card A : ℝ)))
    (Real.exp (-2 * max ‖ν₀‖ (‖Q‖ / τ)) / (2 * (Fintype.card B : ℝ)))

/-- `regNPGDelta` is strictly positive on nonempty finite action spaces. -/
theorem regNPGDelta_pos [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) :
    0 < regNPGDelta Q τ θ₀ ν₀ := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  exact lt_min (div_pos (Real.exp_pos _) (by positivity)) (div_pos (Real.exp_pos _) (by positivity))

/-- `regNPGDelta Q τ θ₀ ν₀ < |A|⁻¹`. -/
theorem regNPGDelta_lt_inv_card_fst [Nonempty A] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) : regNPGDelta Q τ θ₀ ν₀ < (Fintype.card A : ℝ)⁻¹ := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : Real.exp (-2 * max ‖θ₀‖ (‖Q‖ / τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_trans (norm_nonneg θ₀) (le_max_left ‖θ₀‖ (‖Q‖ / τ))])
  exact ((min_le_left _ _).trans (div_le_div_of_nonneg_right hexp (by positivity))).trans_lt
    (by rw [one_div, inv_lt_inv₀ (by positivity) hA]; linarith)

/-- `regNPGDelta Q τ θ₀ ν₀ < |B|⁻¹`. -/
theorem regNPGDelta_lt_inv_card_snd [Nonempty B] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) : regNPGDelta Q τ θ₀ ν₀ < (Fintype.card B : ℝ)⁻¹ := by
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : Real.exp (-2 * max ‖ν₀‖ (‖Q‖ / τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_trans (norm_nonneg ν₀) (le_max_left ‖ν₀‖ (‖Q‖ / τ))])
  exact ((min_le_right _ _).trans (div_le_div_of_nonneg_right hexp (by positivity))).trans_lt
    (by rw [one_div, inv_lt_inv₀ (by positivity) hB]; linarith)

/-- `regNPGDelta Q τ θ₀ ν₀ ≤ 1 / 2`. -/
theorem regNPGDelta_le_half [Nonempty A] (Q : Matrix A B ℝ) (τ : ℝ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) : regNPGDelta Q τ θ₀ ν₀ ≤ 1 / 2 := by
  have hA : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hexp : Real.exp (-2 * max ‖θ₀‖ (‖Q‖ / τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_trans (norm_nonneg θ₀) (le_max_left ‖θ₀‖ (‖Q‖ / τ))])
  exact ((min_le_left _ _).trans (div_le_div_of_nonneg_right hexp (by positivity))).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))

/-- **Lemma `lemma:MWU_c`**: for every stepsize `0 ≤ η` with `η * τ ≤ 1`, all policy iterates of
regularized MWU/NPG stay inside `subSimplex (regNPGDelta Q τ θ₀ ν₀)`. -/
theorem lemma_MWU_c [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {τ η : ℝ}
    (hτ : 0 < τ) (hη0 : 0 ≤ η) (hητ : η * τ ≤ 1) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (t : ℕ) :
    (regNPGPolicy Q τ η θ₀ ν₀ t).1 ∈ subSimplex (regNPGDelta Q τ θ₀ ν₀) ∧
      (regNPGPolicy Q τ η θ₀ ν₀ t).2 ∈ subSimplex (regNPGDelta Q τ θ₀ ν₀) := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨⟨isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ t, fun a ↦ ?_⟩,
    ⟨isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ t, fun b ↦ ?_⟩⟩
  · exact ((min_le_left _ _).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hA (by linarith))).trans
      (softmax_ge_exp_neg_two_mul_norm (norm_regNPGSeq_fst_le Q hτ hη0 hητ θ₀ ν₀ t) a)
  · exact ((min_le_right _ _).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hB (by linarith))).trans
      (softmax_ge_exp_neg_two_mul_norm (norm_regNPGSeq_snd_le Q hτ hη0 hητ θ₀ ν₀ t) b)

/-- **Lemma `lemma:MWU_c_main`** (`Tabular_Matrix.tex`): there exists an `η`-independent margin
`δ > 0` such that for all `0 < η < 1 / τ` and all `t : ℕ`, both policies stay in `subSimplex δ`. -/
theorem lemma_MWU_c_main [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {η : ℝ}, 0 < η → η < 1 / τ → ∀ t : ℕ,
      (regNPGPolicy Q τ η θ₀ ν₀ t).1 ∈ subSimplex δ ∧
        (regNPGPolicy Q τ η θ₀ ν₀ t).2 ∈ subSimplex δ :=
  ⟨regNPGDelta Q τ θ₀ ν₀, regNPGDelta_pos Q τ θ₀ ν₀, fun hη0 hη1 t ↦
    lemma_MWU_c Q hτ hη0.le ((lt_div_iff₀ hτ).mp hη1).le θ₀ ν₀ t⟩

/-- Smoothness (Lipschitz continuity) predicate for `regGameOperator Q τ` on
`subSimplex δ × subSimplex δ` with respect to the joint Euclidean norm (`eq:MWU_L`). -/
def IsRegGameOperatorLip (Q : Matrix A B ℝ) (τ δ L : ℝ) : Prop :=
  ∀ z₁ z₂ : (A → ℝ) × (B → ℝ),
    z₁.1 ∈ subSimplex δ → z₁.2 ∈ subSimplex δ →
    z₂.1 ∈ subSimplex δ → z₂.2 ∈ subSimplex δ →
    pairL2Norm (regGameOperator Q τ z₁ - regGameOperator Q τ z₂) ≤ L * pairL2Norm (z₁ - z₂)

private lemma abs_log_sub_le_div {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have h1 : ∀ u v : ℝ, δ ≤ u → u ≤ v → Real.log v - Real.log u ≤ (v - u) / δ := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le hδ hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    rw [← Real.log_div hv_pos.ne' hu_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show v / u - 1 = (v - u) / u by field_simp [hu_pos.ne']] at hlog
    exact hlog.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hδ hu)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hδ hx) hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact h1 x y hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hδ hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]; exact h1 y x hy hyx

private lemma l2NormSq_negEntropyGrad_sub_le {X : Type*} [Fintype X] {τ δ : ℝ}
    (hδ : 0 < δ) {p q : X → ℝ} (hp : p ∈ subSimplex δ) (hq : q ∈ subSimplex δ) :
    l2NormSq (τ • (negEntropyGrad p - negEntropyGrad q)) ≤ (τ / δ) ^ 2 * l2NormSq (p - q) := by
  rw [l2NormSq_smul, l2NormSq_apply, l2NormSq_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hdiff : negEntropyGrad p x - negEntropyGrad q x = Real.log (p x) - Real.log (q x) := by
    simp [negEntropyGrad]
  simp only [Pi.sub_apply]
  rw [hdiff, ← sq_abs (Real.log (p x) - Real.log (q x)), ← sq_abs (p x - q x)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_log_sub_le_div hδ (hp.2 x) (hq.2 x)) 2
  rw [div_pow] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg τ)
  convert hmul using 1; ring

/-- Explicit Lipschitz constant `L = ‖Q‖_F + τ / δ` for `regGameOperator Q τ` on
`subSimplex δ × subSimplex δ` (`Appendix.tex` eq. `\eqref{eq:MWU_L}`). -/
theorem isRegGameOperatorLip_frob_add_div (Q : Matrix A B ℝ) {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) :
    IsRegGameOperatorLip Q τ δ (matrixFrobNorm Q + τ / δ) := by
  intro z₁ z₂ hz11 hz12 hz21 hz22
  set linPart : (A → ℝ) × (B → ℝ) := (Q *ᵥ (z₁.2 - z₂.2), -(Qᵀ *ᵥ (z₁.1 - z₂.1)))
  set entPart : (A → ℝ) × (B → ℝ) :=
    (τ • (negEntropyGrad z₁.1 - negEntropyGrad z₂.1),
     τ • (negEntropyGrad z₁.2 - negEntropyGrad z₂.2))
  have hsplit : regGameOperator Q τ z₁ - regGameOperator Q τ z₂ = linPart + entPart := by
    apply Prod.ext <;> ext _ <;>
      simp only [regGameOperator, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_sub, linPart, entPart] <;> ring
  have hlin_sq : pairL2NormSq linPart ≤ matrixFrobSq Q * pairL2NormSq (z₁ - z₂) := by
    have h1 := l2NormSq_mulVec_le_frobSq Q (z₁.2 - z₂.2)
    have h2 : l2NormSq (-(Qᵀ *ᵥ (z₁.1 - z₂.1))) ≤ matrixFrobSq Q * l2NormSq (z₁.1 - z₂.1) := by
      have hneg : l2NormSq (-(Qᵀ *ᵥ (z₁.1 - z₂.1))) = l2NormSq (Qᵀ *ᵥ (z₁.1 - z₂.1)) := by
        simp [l2NormSq_apply]
      rw [hneg, ← matrixFrobSq_transpose Q]; exact l2NormSq_mulVec_le_frobSq Qᵀ (z₁.1 - z₂.1)
    simp only [pairL2NormSq, Prod.fst_sub, Prod.snd_sub, linPart]; linarith
  have hlin : pairL2Norm linPart ≤ matrixFrobNorm Q * pairL2Norm (z₁ - z₂) := by
    rw [pairL2Norm, matrixFrobNorm_def, pairL2Norm, ← Real.sqrt_mul (matrixFrobSq_nonneg Q)]
    exact Real.sqrt_le_sqrt hlin_sq
  have hent_sq : pairL2NormSq entPart ≤ (τ / δ) ^ 2 * pairL2NormSq (z₁ - z₂) := by
    have h1 := l2NormSq_negEntropyGrad_sub_le (τ := τ) hδ hz11 hz21
    have h2 := l2NormSq_negEntropyGrad_sub_le (τ := τ) hδ hz12 hz22
    simp only [pairL2NormSq, Prod.fst_sub, Prod.snd_sub, entPart]; linarith
  have hent : pairL2Norm entPart ≤ (τ / δ) * pairL2Norm (z₁ - z₂) := by
    rw [pairL2Norm, pairL2Norm, ← Real.sqrt_sq (div_nonneg hτ.le hδ.le),
      ← Real.sqrt_mul (sq_nonneg (τ / δ))]
    exact Real.sqrt_le_sqrt hent_sq
  calc pairL2Norm (regGameOperator Q τ z₁ - regGameOperator Q τ z₂)
      = pairL2Norm (linPart + entPart) := by rw [hsplit]
    _ ≤ pairL2Norm linPart + pairL2Norm entPart := pairL2Norm_add_le linPart entPart
    _ ≤ matrixFrobNorm Q * pairL2Norm (z₁ - z₂) + (τ / δ) * pairL2Norm (z₁ - z₂) :=
        add_le_add hlin hent
    _ = (matrixFrobNorm Q + τ / δ) * pairL2Norm (z₁ - z₂) := by ring

private lemma two_mul_le_log_one_add_sub_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hmono : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · refine ((ContinuousOn.log (continuous_const.add continuous_id).continuousOn
          fun x hx ↦ by simp only [Pi.add_apply, id_eq]; linarith [hx.1]).sub
        (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
          fun x hx ↦ by simp only [Pi.sub_apply, id_eq]; linarith [hx.2])).sub
        (continuous_const.mul continuous_id).continuousOn
    · intro x hx; rw [interior_Icc] at hx
      exact (((((hasDerivAt_id x).const_add 1).log (by dsimp; linarith [hx.1])).sub
        (((hasDerivAt_id x).const_sub 1).log (by dsimp; linarith [hx.2]))).sub
        ((hasDerivAt_id x).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hx2 : 0 < 1 - x := by linarith [hx.2]
      have hd : HasDerivAt f (1 / (1 + x) - (-1) / (1 - x) - 2) x :=
        ((by simpa [id_eq] using ((hasDerivAt_id x).const_add 1).log hx1.ne' :
          HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x).sub
          (by simpa [id_eq] using ((hasDerivAt_id x).const_sub 1).log hx2.ne' :
          HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1) / (1 - x)) x)).sub
          (by simpa [id_eq] using (hasDerivAt_id x).const_mul 2 :
          HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x)
      rw [hd.deriv, show 1 / (1 + x) - (-1) / (1 - x) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) by
        field_simp [hx1.ne', hx2.ne']; ring]
      positivity
  have h0 := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  simp only [f, add_zero, sub_zero, Real.log_one, mul_zero] at h0; linarith

/-- Any Lipschitz constant `L` of `regGameOperator Q τ` on `subSimplex δ × subSimplex δ` satisfies
`2 * τ ≤ L` whenever `|A| ≥ 2`, `0 < δ < |A|⁻¹`, and `δ ≤ |B|⁻¹`. In particular, `0 < η ≤ τ / L²`
automatically entails `η * τ ≤ 1 / 4 < 1 / 2 < 1` (`Appendix.tex` proof of
`\label{thm:Policy_conv_MWU}`). -/
theorem two_mul_tau_le_of_isRegGameOperatorLip [Nontrivial A] [Nonempty B]
    (Q : Matrix A B ℝ) {τ δ L : ℝ} (hτ : 0 < τ) (hδ0 : 0 < δ)
    (hδA : δ < (Fintype.card A : ℝ)⁻¹) (hδB : δ ≤ (Fintype.card B : ℝ)⁻¹)
    (hL : IsRegGameOperatorLip Q τ δ L) : 2 * τ ≤ L := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  set n : ℝ := (Fintype.card A : ℝ)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  set ε : ℝ := (n⁻¹ - δ) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hδA)
  set g₁ : A → ℝ := fun a ↦ n⁻¹ + (if a = a₀ then ε else 0) - (if a = a₁ then ε else 0)
  set g₂ : A → ℝ := fun a ↦ n⁻¹ - (if a = a₀ then ε else 0) + (if a = a₁ then ε else 0)
  set h : B → ℝ := fun _ ↦ (Fintype.card B : ℝ)⁻¹
  have hg_sub : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (fun a : A ↦ n⁻¹ + s * (if a = a₀ then ε else 0) - s * (if a = a₁ then ε else 0)) ∈
        subSimplex δ := by
    intro s hs
    have hge : ∀ a : A, δ ≤ n⁻¹ + s * (if a = a₀ then ε else 0) -
        s * (if a = a₁ then ε else 0) := fun a ↦ by
      by_cases h0 : a = a₀
      · subst h0; rcases hs with rfl | rfl <;> simp [hne, ε] <;> linarith
      · by_cases h1 : a = a₁
        · subst h1; rcases hs with rfl | rfl <;> simp [hne.symm, ε] <;> linarith
        · simp [h0, h1]; linarith
    refine ⟨isProbDist_iff.mpr ⟨fun a ↦ hδ0.le.trans (hge a), ?_⟩, hge⟩
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hn_pos.ne']; ring
  have hg1_sub : g₁ ∈ subSimplex δ := by simpa [g₁] using hg_sub 1 (Or.inl rfl)
  have hg2_sub : g₂ ∈ subSimplex δ := by
    convert hg_sub (-1) (Or.inr rfl) using 1; ext a; simp only [g₂]; ring
  have hlip := hL (g₁, h) (g₂, h) hg1_sub ⟨GameTheory.isProbDist_uniform, fun _ ↦ hδB⟩
    hg2_sub ⟨GameTheory.isProbDist_uniform, fun _ ↦ hδB⟩
  have hdiff_sq : pairL2NormSq ((g₁, h) - (g₂, h)) = 8 * ε ^ 2 := by
    simp only [pairL2NormSq, Prod.fst_sub, Prod.snd_sub, sub_self, l2NormSq_zero, add_zero]
    rw [l2NormSq_apply]
    have hpt : ∀ a : A, (g₁ - g₂) a ^ 2 =
        (if a = a₀ then 4 * ε ^ 2 else 0) + (if a = a₁ then 4 * ε ^ 2 else 0) := fun a ↦ by
      simp only [Pi.sub_apply, g₁, g₂]
      by_cases h0 : a = a₀
      · subst h0; simp [hne]; ring
      · by_cases h1 : a = a₁
        · subst h1; simp [hne.symm]; ring
        · simp [h0, h1]
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  set t : ℝ := n * ε
  have ht0 : 0 ≤ t := mul_nonneg hn_pos.le hε_pos.le
  have ht1 : t < 1 := by
    have := mul_lt_mul_of_pos_left (show ε < n⁻¹ by simp only [ε]; linarith) hn_pos
    rwa [mul_inv_cancel₀ hn_pos.ne'] at this
  have hlog0 : 2 * t ≤ Real.log (g₁ a₀) - Real.log (g₂ a₀) := by
    have h1 : g₁ a₀ = n⁻¹ * (1 + t) := by
      simp only [g₁, hne, ↓reduceIte, sub_zero, t]; field_simp [hn_pos.ne']
    have h2 : g₂ a₀ = n⁻¹ * (1 - t) := by
      simp only [g₂, hne, ↓reduceIte, add_zero, t]; field_simp [hn_pos.ne']
    rw [h1, h2, Real.log_mul (inv_pos.mpr hn_pos).ne' (by linarith),
      Real.log_mul (inv_pos.mpr hn_pos).ne' (by linarith)]
    linarith [two_mul_le_log_one_add_sub_log_one_sub ht0 ht1]
  have hlog1 : 2 * t ≤ Real.log (g₂ a₁) - Real.log (g₁ a₁) := by
    have h1 : g₂ a₁ = n⁻¹ * (1 + t) := by
      simp only [g₂, hne.symm, ↓reduceIte, sub_zero, t]; field_simp [hn_pos.ne']
    have h2 : g₁ a₁ = n⁻¹ * (1 - t) := by
      simp only [g₁, hne.symm, ↓reduceIte, add_zero, t]; field_simp [hn_pos.ne']
    rw [h1, h2, Real.log_mul (inv_pos.mpr hn_pos).ne' (by linarith),
      Real.log_mul (inv_pos.mpr hn_pos).ne' (by linarith)]
    linarith [two_mul_le_log_one_add_sub_log_one_sub ht0 ht1]
  have hop_sq : (n * τ) ^ 2 * (8 * ε ^ 2) ≤
      pairL2NormSq (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)) := by
    have hfst : (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)).1 =
        fun a ↦ τ * (Real.log (g₁ a) - Real.log (g₂ a)) := by
      ext a; simp only [regGameOperator, Prod.fst_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, negEntropyGrad]; ring
    have hpair_ge : l2NormSq (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)).1 ≤
        pairL2NormSq (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)) := by
      simp only [pairL2NormSq]
      linarith [l2NormSq_nonneg (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)).2]
    have htwo : (τ * (Real.log (g₁ a₀) - Real.log (g₂ a₀))) ^ 2 +
        (τ * (Real.log (g₁ a₁) - Real.log (g₂ a₁))) ^ 2 ≤
        l2NormSq (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)).1 := by
      rw [hfst, l2NormSq_apply, ← Finset.sum_pair
        (f := fun a : A ↦ (τ * (Real.log (g₁ a) - Real.log (g₂ a))) ^ 2) hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hsq0 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * τ * t) (by nlinarith : 2 * τ * t ≤
      τ * (Real.log (g₁ a₀) - Real.log (g₂ a₀))) 2
    have hsq1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * τ * t) (by nlinarith : 2 * τ * t ≤
      τ * (Real.log (g₂ a₁) - Real.log (g₁ a₁))) 2
    have hid : (n * τ) ^ 2 * (8 * ε ^ 2) = (2 * τ * t) ^ 2 + (2 * τ * t) ^ 2 := by
      simp only [t]; ring
    have hsq1' : (τ * (Real.log (g₁ a₁) - Real.log (g₂ a₁))) ^ 2 =
        (τ * (Real.log (g₂ a₁) - Real.log (g₁ a₁))) ^ 2 := by ring
    linarith
  have hnorm_pos : 0 < pairL2Norm ((g₁, h) - (g₂, h)) := by
    rw [pairL2Norm, hdiff_sq]; exact Real.sqrt_pos.mpr (by positivity)
  have hL_ge_nτ : n * τ ≤ L := by
    have hle : n * τ * pairL2Norm ((g₁, h) - (g₂, h)) ≤
        pairL2Norm (regGameOperator Q τ (g₁, h) - regGameOperator Q τ (g₂, h)) := by
      rw [pairL2Norm, pairL2Norm, hdiff_sq, ← Real.sqrt_sq (mul_nonneg hn_pos.le hτ.le),
        ← Real.sqrt_mul (sq_nonneg (n * τ))]
      exact Real.sqrt_le_sqrt hop_sq
    exact le_of_mul_le_mul_right (hle.trans hlip) hnorm_pos
  nlinarith

end BoundarySeparationAndSmoothness

/-! ### 4. Last-iterate policy convergence (`thm:Policy_conv_MWU`) -/

section PolicyConvergence
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma eta_tau_le_quarter {τ L η : ℝ} (hτ : 0 < τ) (hL_ge : 2 * τ ≤ L)
    (hη : η ≤ τ / L ^ 2) : η * τ ≤ 1 / 4 := by
  have hL_pos : 0 < L := by linarith
  calc η * τ ≤ (τ / L ^ 2) * τ := mul_le_mul_of_nonneg_right hη hτ.le
    _ = τ ^ 2 / L ^ 2 := by ring
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num : (0 : ℝ) < 4)]; nlinarith

private lemma pairL2NormSq_sub_comm (u v : (A → ℝ) × (B → ℝ)) :
    pairL2NormSq (u - v) = pairL2NormSq (v - u) := by
  simp only [pairL2NormSq, Prod.fst_sub, Prod.snd_sub, l2NormSq_apply, Pi.sub_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Core one-step KL contraction of regularized MWU/NPG given a smoothness constant `L ≥ 2 τ` on
`subSimplex (regNPGDelta Q τ θ₀ ν₀)` (`Appendix.tex` proof of `\label{thm:Policy_conv_MWU}`). -/
theorem thm_Policy_conv_MWU_of_lip_ge [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (hL_ge : 2 * τ ≤ L)
    (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) (t : ℕ) :
    pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) ≤
      (1 / (1 + η * τ)) * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ t) ∧
    pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) ≤
      (1 - η * τ / 2) * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ t) := by
  have hL_pos : 0 < L := by linarith
  have hητ_q := eta_tau_le_quarter hτ hL_ge hη
  set zStar := entrRegMatrixSaddle Q τ
  set z_t := regNPGPolicy Q τ η θ₀ ν₀ t
  set z' := regNPGPolicy Q τ η θ₀ ν₀ (t + 1)
  have hsub_t := lemma_MWU_c Q hτ hη0.le (by linarith) θ₀ ν₀ t
  have hsub_next := lemma_MWU_c Q hτ hη0.le (by linarith) θ₀ ν₀ (t + 1)
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hS1_pos : ∀ a, 0 < zStar.1 a := fun a ↦ by
    rw [← softmax_regNPGStarTheta Q hτ]; exact softmax_pos _ a
  have hS2_pos : ∀ b, 0 < zStar.2 b := fun b ↦ by
    rw [← softmax_regNPGStarNu Q hτ]; exact softmax_pos _ b
  have ha := lemma_MWU_a_eq Q τ η θ₀ ν₀ t hgS hhS
  have hb : η * pairInner (regGameOperator Q τ z') (zStar - z') =
      -(η * τ * pairKL z' zStar) - η * τ * pairKL zStar z' := by
    have := lemma_MWU_b_eq Q hτ η (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ (t + 1))
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ (t + 1))
      (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ (t + 1)) (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ (t + 1))
    linarith [show -(η * τ) * (pairKL z' zStar + pairKL zStar z') =
      -(η * τ * pairKL z' zStar) - η * τ * pairKL zStar z' by ring]
  have hcomb : -(η * pairInner (regGameOperator Q τ z_t) (z' - zStar)) =
      η * pairInner (regGameOperator Q τ z') (zStar - z') +
        η * pairInner (regGameOperator Q τ z_t - regGameOperator Q τ z') (zStar - z') := by
    have hlin : -pairInner (regGameOperator Q τ z_t) (z' - zStar) =
        pairInner (regGameOperator Q τ z') (zStar - z') +
          pairInner (regGameOperator Q τ z_t - regGameOperator Q τ z') (zStar - z') := by
      simp only [pairInner, Prod.fst_sub, Prod.snd_sub, vecInner_sub_left, vecInner_sub_right]
      ring
    calc -(η * pairInner (regGameOperator Q τ z_t) (z' - zStar))
        = η * (-pairInner (regGameOperator Q τ z_t) (z' - zStar)) := by ring
      _ = _ := by rw [hlin]; ring
  have hcs : pairInner (regGameOperator Q τ z_t - regGameOperator Q τ z') (zStar - z') ≤
      L * pairL2Norm (z_t - z') * pairL2Norm (zStar - z') :=
    (le_abs_self _).trans ((abs_pairInner_le_pairL2Norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hL z_t z' hsub_t.1 hsub_t.2 hsub_next.1 hsub_next.2)
        (pairL2Norm_nonneg _)))
  have hyoung : η * (L * pairL2Norm (z_t - z') * pairL2Norm (zStar - z')) ≤
      (1 / 2) * pairL2NormSq (z' - z_t) + (η ^ 2 * L ^ 2 / 2) * pairL2NormSq (z' - zStar) := by
    have hsq : 0 ≤ (pairL2Norm (z_t - z') - η * L * pairL2Norm (zStar - z')) ^ 2 := sq_nonneg _
    have hexp : (pairL2Norm (z_t - z') - η * L * pairL2Norm (zStar - z')) ^ 2 =
        pairL2NormSq (z' - z_t) - 2 * (η * (L * pairL2Norm (z_t - z') * pairL2Norm (zStar - z'))) +
        (η ^ 2 * L ^ 2) * pairL2NormSq (z' - zStar) := by
      rw [← pairL2NormSq_sub_comm z_t z', ← pairL2NormSq_sub_comm zStar z',
        ← pairL2Norm_sq (z_t - z'), ← pairL2Norm_sq (zStar - z')]; ring
    linarith
  have hpin1 : pairL2NormSq (z' - z_t) ≤ 2 * pairKL z' z_t :=
    pairL2NormSq_sub_le_two_mul_pairKL (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ (t + 1))
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ (t + 1))
      (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ t) (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ t)
      (fun a ha ↦ absurd ha (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ t a).ne')
      (fun b hb ↦ absurd hb (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ t b).ne')
  have hpin2 : pairL2NormSq (z' - zStar) ≤ 2 * pairKL z' zStar :=
    pairL2NormSq_sub_le_two_mul_pairKL (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ (t + 1))
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ (t + 1)) hgS hhS
      (fun a ha ↦ absurd ha (hS1_pos a).ne') (fun b hb ↦ absurd hb (hS2_pos b).ne')
  have hkl_z'S_nn : 0 ≤ pairKL z' zStar :=
    pairKL_nonneg (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ (t + 1))
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ (t + 1)) hgS hhS
      (fun a ha ↦ absurd ha (hS1_pos a).ne') (fun b hb ↦ absurd hb (hS2_pos b).ne')
  have hkl_t_nn : 0 ≤ pairKL zStar z_t :=
    pairKL_nonneg hgS hhS (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ t)
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ t)
      (fun a ha ↦ absurd ha (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ t a).ne')
      (fun b hb ↦ absurd hb (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ t b).ne')
  have hηL_le : η ^ 2 * L ^ 2 ≤ η * τ := by
    have hmul := mul_le_mul_of_nonneg_right hη (sq_nonneg L)
    rw [div_mul_cancel₀ τ (sq_pos_of_pos hL_pos).ne'] at hmul; nlinarith
  have hmain : (1 + η * τ) * pairKL zStar z' ≤ pairKL zStar z_t := by
    have hcs_η := mul_le_mul_of_nonneg_left hcs hη0.le
    have hpin2_η : (η ^ 2 * L ^ 2 / 2) * pairL2NormSq (z' - zStar) ≤
        η ^ 2 * L ^ 2 * pairKL z' zStar := by
      linarith [mul_le_mul_of_nonneg_left hpin2 (show 0 ≤ η ^ 2 * L ^ 2 / 2 by positivity)]
    have hcancel : η ^ 2 * L ^ 2 * pairKL z' zStar ≤ η * τ * pairKL z' zStar :=
      mul_le_mul_of_nonneg_right hηL_le hkl_z'S_nn
    linarith [show (1 + η * τ) * pairKL zStar z' =
      pairKL zStar z' + η * τ * pairKL zStar z' by ring]
  have hpos1 : 0 < 1 + η * τ := by nlinarith
  have hbound1 : pairKL zStar z' ≤ (1 / (1 + η * τ)) * pairKL zStar z_t := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos1, mul_comm]; exact hmain
  have hinv_le : 1 / (1 + η * τ) ≤ 1 - η * τ / 2 := by
    rw [div_le_iff₀ hpos1,
      show (1 - η * τ / 2) * (1 + η * τ) = 1 + η * τ * (1 - η * τ) / 2 by ring]
    nlinarith [mul_pos hη0 hτ]
  exact ⟨hbound1, hbound1.trans (mul_le_mul_of_nonneg_right hinv_le hkl_t_nn)⟩

/-- **Theorem `thm:Policy_conv_MWU`**: for a nontrivial matrix game (`|A| ≥ 2`) and any smoothness
constant `L` of `regGameOperator Q τ` on `subSimplex (regNPGDelta Q τ θ₀ ν₀)`, regularized MWU /
modified NPG with `0 < η ≤ τ / L²` contracts KL divergence linearly at rate `1 - η τ / 2`
(`Appendix.tex` `\label{thm:Policy_conv_MWU}`). -/
theorem thm_Policy_conv_MWU [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) (t : ℕ) :
    pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) ≤
      (1 - η * τ / 2) * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ t) :=
  (thm_Policy_conv_MWU_of_lip_ge Q hτ
    (two_mul_tau_le_of_isRegGameOperatorLip Q hτ (regNPGDelta_pos Q τ θ₀ ν₀)
      (regNPGDelta_lt_inv_card_fst Q τ θ₀ ν₀) (regNPGDelta_lt_inv_card_snd Q τ θ₀ ν₀).le hL)
    θ₀ ν₀ hL hη0 hη t).2

/-- Iterated last-iterate KL decay `KL(z⋆ ‖ z_t) ≤ (1 - η τ / 2)^t KL(z⋆ ‖ z₀)`. -/
theorem thm_Policy_conv_MWU_iter [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (hL_ge : 2 * τ ≤ L) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) (t : ℕ) :
    pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ t) ≤
      (1 - η * τ / 2) ^ t * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0) := by
  have hητ := eta_tau_le_quarter hτ hL_ge hη
  induction t with
  | zero => simp
  | succ k ih =>
    have h1 := (thm_Policy_conv_MWU_of_lip_ge Q hτ hL_ge θ₀ ν₀ hL hη0 hη k).2
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * τ / 2)
    exact h1.trans (h2.trans_eq (by rw [pow_succ]; ring))

/-- Explicit-constant last-iterate policy convergence (valid for all nonempty finite `A, B` with
`L = ‖Q‖_F + τ / regNPGDelta Q τ θ₀ ν₀`). -/
theorem thm_Policy_conv_MWU_explicit [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ η : ℝ} (hτ : 0 < τ) (θ₀ : A → ℝ) (ν₀ : B → ℝ) (hη0 : 0 < η)
    (hη : η ≤ τ / (matrixFrobNorm Q + τ / regNPGDelta Q τ θ₀ ν₀) ^ 2) (t : ℕ) :
    pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) ≤
      (1 - η * τ / 2) * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ t) := by
  have hδ_pos := regNPGDelta_pos Q τ θ₀ ν₀
  have hL_ge : 2 * τ ≤ matrixFrobNorm Q + τ / regNPGDelta Q τ θ₀ ν₀ := by
    have hdiv : 2 * τ ≤ τ / regNPGDelta Q τ θ₀ ν₀ := by
      rw [le_div_iff₀ hδ_pos]; nlinarith [regNPGDelta_le_half Q τ θ₀ ν₀]
    linarith [matrixFrobNorm_nonneg Q]
  exact (thm_Policy_conv_MWU_of_lip_ge Q hτ hL_ge θ₀ ν₀
    (isRegGameOperatorLip_frob_add_div Q hτ hδ_pos) hη0 hη t).2

end PolicyConvergence

/-! ### 5. Last-iterate parameter convergence (`thm:Para_conv_MWU`, `thm:con_MWU`) -/

section ParameterConvergence
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Lyapunov perturbation constant `(1 + (1 - η τ)² / (η τ)) * (2 η² K KL₀)` appearing in the
last-iterate parameter convergence theorems (`thm:Para_conv_MWU`, `thm:con_MWU`). -/
noncomputable def mwuLyapConst (τ η K kl₀ : ℝ) : ℝ :=
  (1 + (1 - η * τ) ^ 2 / (η * τ)) * (2 * η ^ 2 * K * kl₀)

/-- `mwuLyapConst` is nonnegative whenever `η, τ > 0` and `K, kl₀ ≥ 0`. -/
theorem mwuLyapConst_nonneg {τ η K kl₀ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hK : 0 ≤ K) (hkl : 0 ≤ kl₀) :
    0 ≤ mwuLyapConst τ η K kl₀ :=
  mul_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (mul_pos hη hτ).le)) (by positivity)

private lemma regNPG_lyapunov_decay [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η K : ℝ} (hτ : 0 < τ) (hK_nn : 0 ≤ K) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (hrec : ∀ k, a (k + 1) ≤ (1 - η * τ + (η * τ) ^ 2) * a k +
      (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (2 * η ^ 2 * K * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ k)))
    (t : ℕ) :
    a (t + 1) ≤ (1 - η * τ / 4) ^ t *
      (a 0 + 4 * mwuLyapConst τ η K
        (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ)) := by
  have hL_ge : 2 * τ ≤ L := two_mul_tau_le_of_isRegGameOperatorLip Q hτ
    (regNPGDelta_pos Q τ θ₀ ν₀) (regNPGDelta_lt_inv_card_fst Q τ θ₀ ν₀)
    (regNPGDelta_lt_inv_card_snd Q τ θ₀ ν₀).le hL
  have hητ := eta_tau_le_quarter hτ hL_ge hη
  have hr : 0 < η * τ := mul_pos hη0 hτ
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  set kl₀ := pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)
  have hkl₀_nn : 0 ≤ kl₀ :=
    pairKL_nonneg hgS hhS (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ 0)
      (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ 0)
      (fun a ha ↦ absurd ha (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ 0 a).ne')
      (fun b hb ↦ absurd hb (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ 0 b).ne')
  set C := mwuLyapConst τ η K kl₀
  have hC_nn : 0 ≤ C := mwuLyapConst_nonneg hτ hη0 hK_nn hkl₀_nn
  have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
    add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hr.le)
  have hstep : ∀ k, a (k + 1) ≤ (1 - η * τ / 4) * a k + C * (1 - 2 * (η * τ / 4)) ^ k := by
    intro k
    have hquad : (1 - η * τ + (η * τ) ^ 2) * a k ≤ (1 - η * τ / 4) * a k :=
      mul_le_mul_of_nonneg_right (by nlinarith) (ha_nn k)
    have hkl := mul_le_mul_of_nonneg_left
      (thm_Policy_conv_MWU_iter Q hτ hL_ge θ₀ ν₀ hL hη0 hη k)
      (mul_nonneg hcoeff_nn (by positivity : 0 ≤ 2 * η ^ 2 * K))
    have hrew1 : (1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (2 * η ^ 2 * K * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ k)) =
        (1 + (1 - η * τ) ^ 2 / (η * τ)) * (2 * η ^ 2 * K) *
          pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ k) := by ring
    have hrew2 : (1 + (1 - η * τ) ^ 2 / (η * τ)) * (2 * η ^ 2 * K) *
        ((1 - η * τ / 2) ^ k * kl₀) = C * (1 - 2 * (η * τ / 4)) ^ k := by
      simp only [C, mwuLyapConst]; ring_nf
    calc a (k + 1)
        ≤ (1 - η * τ + (η * τ) ^ 2) * a k + (1 + (1 - η * τ) ^ 2 / (η * τ)) *
            (2 * η ^ 2 * K * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ k)) :=
          hrec k
      _ ≤ (1 - η * τ / 4) * a k + C * (1 - 2 * (η * τ / 4)) ^ k :=
          add_le_add hquad (by rw [hrew1, ← hrew2]; exact hkl)
  have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 4) (C := C)
    (by positivity) (by linarith) hC_nn ha_nn hstep t).2
  have hdiv : C / (η * τ / 4) = 4 * C / (η * τ) := by ring
  simpa only [hdiv] using hdec

private lemma thm_Para_conv_MWU_l2_of_op_bound [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η K : ℝ} (hτ : 0 < τ) (hK_nn : 0 ≤ K) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2)
    (hQ : ∀ v : B → ℝ, l2NormSq (Q *ᵥ v) ≤ K * GameTheory.l1NormVec v ^ 2)
    (hQt : ∀ u : A → ℝ, l2NormSq (Qᵀ *ᵥ u) ≤ K * GameTheory.l1NormVec u ^ 2)
    (t : ℕ) :
    l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ) +
      l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ) ≤
      (1 - η * τ / 4) ^ t *
        (l2NormSq (θ₀ - regNPGStarTheta Q τ) + l2NormSq (ν₀ - regNPGStarNu Q τ) +
          4 * mwuLyapConst τ η K
            (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ)) := by
  have hr : 0 < η * τ := mul_pos hη0 hτ
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  set a : ℕ → ℝ := fun k ↦
    l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ k).1 - regNPGStarTheta Q τ) +
      l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ k).2 - regNPGStarNu Q τ)
  refine regNPG_lyapunov_decay Q hτ hK_nn θ₀ ν₀ hL hη0 hη (a := a)
    (fun _ ↦ add_nonneg (l2NormSq_nonneg _) (l2NormSq_nonneg _)) (fun k ↦ ?_) t
  set d1 := (entrRegMatrixSaddle Q τ).2 - (regNPGPolicy Q τ η θ₀ ν₀ k).2
  set d2 := (regNPGPolicy Q τ η θ₀ ν₀ k).1 - (entrRegMatrixSaddle Q τ).1
  have h1 := lyapunov_param_step_half hr
    ((regNPGSeq Q τ η θ₀ ν₀ k).1 - regNPGStarTheta Q τ) (η • (Q *ᵥ d1))
  have h2 := lyapunov_param_step_half hr
    ((regNPGSeq Q τ η θ₀ ν₀ k).2 - regNPGStarNu Q τ) (η • (Qᵀ *ᵥ d2))
  rw [← regNPGSeq_sub_star_fst Q hτ η θ₀ ν₀ k, l2NormSq_smul] at h1
  rw [← regNPGSeq_sub_star_snd Q hτ η θ₀ ν₀ k, l2NormSq_smul] at h2
  have hp1 := l1NormVec_sq_le_two_mul_discreteKLDiv hgS (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ k)
    fun x hx ↦ absurd hx (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ k x).ne'
  have hp2 := l1NormVec_sq_le_two_mul_discreteKLDiv hhS (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ k)
    fun y hy ↦ absurd hy (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ k y).ne'
  have hQ1 := hQ d1; have hQ2 := hQt d2; rw [l1NormVec_sub_comm] at hQ2
  have herr : η ^ 2 * l2NormSq (Q *ᵥ d1) + η ^ 2 * l2NormSq (Qᵀ *ᵥ d2) ≤
      2 * η ^ 2 * K * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ k) := by
    rw [pairKL_def]
    nlinarith [sq_nonneg η, mul_le_mul_of_nonneg_left hp1 hK_nn,
      mul_le_mul_of_nonneg_left hp2 hK_nn]
  have hmul := mul_le_mul_of_nonneg_left herr
    (add_nonneg zero_le_one (div_nonneg (sq_nonneg (1 - η * τ)) hr.le))
  refine (show a (k + 1) ≤ (1 - η * τ + (η * τ) ^ 2) * a k + (1 + (1 - η * τ) ^ 2 / (η * τ)) *
      (η ^ 2 * l2NormSq (Q *ᵥ d1) + η ^ 2 * l2NormSq (Qᵀ *ᵥ d2)) by
    simp only [a]; linarith [mul_add (1 - η * τ + (η * τ) ^ 2)
      (l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ k).1 - regNPGStarTheta Q τ))
      (l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ k).2 - regNPGStarNu Q τ)),
      mul_add (1 + (1 - η * τ) ^ 2 / (η * τ))
        (η ^ 2 * l2NormSq (Q *ᵥ d1)) (η ^ 2 * l2NormSq (Qᵀ *ᵥ d2))]).trans
    (add_le_add le_rfl hmul)

/-- **Theorem `thm:Para_conv_MWU` (sharp repaired `ℓ²` Frobenius bound)**: last-iterate linear
parameter convergence of modified symmetric NPG with `K = matrixFrobSq Q`, replacing the
unscaled `‖Q‖_∞²` in `Appendix.tex` eq. (263). -/
theorem thm_Para_conv_MWU_frob [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) (t : ℕ) :
    l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ) +
      l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ) ≤
      (1 - η * τ / 4) ^ t * (l2NormSq (θ₀ - regNPGStarTheta Q τ) +
        l2NormSq (ν₀ - regNPGStarNu Q τ) + 4 * mwuLyapConst τ η (matrixFrobSq Q)
          (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ)) :=
  thm_Para_conv_MWU_l2_of_op_bound Q hτ (matrixFrobSq_nonneg Q) θ₀ ν₀ hL hη0 hη
    (fun v ↦ l2NormSq_mulVec_le_frobSq_mul_l1 Q v)
    (fun u ↦ by rw [← matrixFrobSq_transpose Q]; exact l2NormSq_mulVec_le_frobSq_mul_l1 Qᵀ u) t

/-- **Theorem `thm:Para_conv_MWU` (sharp repaired `ℓ²` dimension-scaled max-norm bound)**:
last-iterate linear `ℓ²` parameter convergence with `K = max(|A|, |B|) * ‖Q‖_∞²`. -/
theorem thm_Para_conv_MWU_card_maxNorm [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) (t : ℕ) :
    l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ) +
      l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ) ≤
      (1 - η * τ / 4) ^ t * (l2NormSq (θ₀ - regNPGStarTheta Q τ) +
        l2NormSq (ν₀ - regNPGStarNu Q τ) +
        4 * mwuLyapConst τ η (max (Fintype.card A : ℝ) (Fintype.card B : ℝ) * ‖Q‖ ^ 2)
          (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ)) :=
  thm_Para_conv_MWU_l2_of_op_bound Q hτ
    (mul_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _)) (sq_nonneg _)) θ₀ ν₀ hL hη0 hη
    (fun v ↦ (l2NormSq_mulVec_le_card_mul_maxNorm_sq Q v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (sq_nonneg _)))
    (fun u ↦ (l2NormSq_mulVec_le_card_mul_maxNorm_sq Qᵀ u).trans <| by
      rw [matrix_transpose_norm_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _)) t

private lemma norm_smul_mulVec_sq_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {η : ℝ} (hη : 0 < η) {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ y, 0 < q y) :
    ‖η • (M *ᵥ (p - q))‖ ^ 2 ≤ 2 * η ^ 2 * ‖M‖ ^ 2 * discreteKLDiv p q := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
  have hmv := pow_le_pow_left₀ (norm_nonneg _) (pi_norm_mulVec_le M (p - q)) 2
  rw [mul_pow] at hmv
  have hpin := l1NormVec_sq_le_two_mul_discreteKLDiv hp hq fun y hy ↦ absurd hy (hq_pos y).ne'
  linarith [mul_le_mul_of_nonneg_left
    (hmv.trans (mul_le_mul_of_nonneg_left hpin (sq_nonneg ‖M‖))) (sq_nonneg η)]

/-- **Theorem `thm:Para_conv_MWU` (dimension-free `ℓ∞` bound)**: in the `ℓ∞` norm, last-iterate
parameter convergence holds with the exact dimension-free constant `K = ‖Q‖_∞²`. -/
theorem thm_Para_conv_MWU_linf [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) (t : ℕ) :
    ‖(regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ‖ ^ 2 +
      ‖(regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ‖ ^ 2 ≤
      (1 - η * τ / 4) ^ t * (‖θ₀ - regNPGStarTheta Q τ‖ ^ 2 + ‖ν₀ - regNPGStarNu Q τ‖ ^ 2 +
        4 * mwuLyapConst τ η (‖Q‖ ^ 2)
          (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ)) := by
  have hητ := eta_tau_le_quarter hτ (two_mul_tau_le_of_isRegGameOperatorLip Q hτ
    (regNPGDelta_pos Q τ θ₀ ν₀) (regNPGDelta_lt_inv_card_fst Q τ θ₀ ν₀)
    (regNPGDelta_lt_inv_card_snd Q τ θ₀ ν₀).le hL) hη
  have hr : 0 < η * τ := mul_pos hη0 hτ
  obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec Q hτ.le
  set a : ℕ → ℝ := fun k ↦ ‖(regNPGSeq Q τ η θ₀ ν₀ k).1 - regNPGStarTheta Q τ‖ ^ 2 +
    ‖(regNPGSeq Q τ η θ₀ ν₀ k).2 - regNPGStarNu Q τ‖ ^ 2
  refine regNPG_lyapunov_decay Q hτ (sq_nonneg _) θ₀ ν₀ hL hη0 hη (a := a)
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_) t
  set e1 := η • (Q *ᵥ ((entrRegMatrixSaddle Q τ).2 - (regNPGPolicy Q τ η θ₀ ν₀ k).2))
  set e2 := η • (Qᵀ *ᵥ ((regNPGPolicy Q τ η θ₀ ν₀ k).1 - (entrRegMatrixSaddle Q τ).1))
  have h1 := lyapunov_linf_step hr (by linarith)
    ((regNPGSeq Q τ η θ₀ ν₀ k).1 - regNPGStarTheta Q τ) e1
  have h2 := lyapunov_linf_step hr (by linarith)
    ((regNPGSeq Q τ η θ₀ ν₀ k).2 - regNPGStarNu Q τ) e2
  rw [← regNPGSeq_sub_star_fst Q hτ η θ₀ ν₀ k] at h1
  rw [← regNPGSeq_sub_star_snd Q hτ η θ₀ ν₀ k] at h2
  have he1 := norm_smul_mulVec_sq_le Q hη0 hhS (isProbDist_regNPGPolicy_snd Q τ η θ₀ ν₀ k)
    (regNPGPolicy_snd_pos Q τ η θ₀ ν₀ k)
  have he2 : ‖e2‖ ^ 2 ≤ 2 * η ^ 2 * ‖Q‖ ^ 2 *
      discreteKLDiv (entrRegMatrixSaddle Q τ).1 (regNPGPolicy Q τ η θ₀ ν₀ k).1 := by
    have hneg : e2 = -(η • (Qᵀ *ᵥ ((entrRegMatrixSaddle Q τ).1 -
        (regNPGPolicy Q τ η θ₀ ν₀ k).1))) := by
      ext b; simp only [e2, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub,
        Pi.sub_apply]; ring
    rw [hneg, norm_neg, ← matrix_transpose_norm_eq Q]
    exact norm_smul_mulVec_sq_le Qᵀ hη0 hgS (isProbDist_regNPGPolicy_fst Q τ η θ₀ ν₀ k)
      (regNPGPolicy_fst_pos Q τ η θ₀ ν₀ k)
  have hsum_err : ‖e1‖ ^ 2 + ‖e2‖ ^ 2 ≤
      2 * η ^ 2 * ‖Q‖ ^ 2 * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ k) := by
    rw [pairKL_def]; linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_err
    (add_nonneg zero_le_one (div_nonneg (sq_nonneg (1 - η * τ)) hr.le))
  refine (show a (k + 1) ≤ (1 - η * τ + (η * τ) ^ 2) * a k +
      (1 + (1 - η * τ) ^ 2 / (η * τ)) * (‖e1‖ ^ 2 + ‖e2‖ ^ 2) by
    simp only [a]; linarith [mul_add (1 - η * τ + (η * τ) ^ 2)
      (‖(regNPGSeq Q τ η θ₀ ν₀ k).1 - regNPGStarTheta Q τ‖ ^ 2)
      (‖(regNPGSeq Q τ η θ₀ ν₀ k).2 - regNPGStarNu Q τ‖ ^ 2),
      mul_add (1 + (1 - η * τ) ^ 2 / (η * τ)) (‖e1‖ ^ 2) (‖e2‖ ^ 2)]).trans
    (add_le_add le_rfl hmul)

/-- **Theorem `thm:con_MWU`** (`Tabular_Matrix.tex`): unified convergence guarantee for modified
symmetric NPG / regularized MWU on tabular zero-sum matrix games:
1. Existence and uniqueness of the regularized saddle point `(g⋆, h⋆)`,
2. Equilibrium parameter representation `softmax θ⋆ = g⋆`, `softmax ν⋆ = h⋆`,
3. Last-iterate linear KL convergence `KL(z⋆ ‖ z_{t+1}) ≤ (1 - η τ / 2) KL(z⋆ ‖ z_t)`,
4. Last-iterate linear `ℓ²` parameter convergence (with sharp Frobenius constant `matrixFrobSq Q`
   and dimension-scaled max-norm constant `max(|A|, |B|) ‖Q‖_∞²`),
5. Last-iterate linear `ℓ∞` parameter convergence (dimension-free constant `‖Q‖_∞²`). -/
theorem thm_con_MWU [Nontrivial A] [Nonempty B] (Q : Matrix A B ℝ)
    {τ L η : ℝ} (hτ : 0 < τ) (θ₀ : A → ℝ) (ν₀ : B → ℝ)
    (hL : IsRegGameOperatorLip Q τ (regNPGDelta Q τ θ₀ ν₀) L)
    (hη0 : 0 < η) (hη : η ≤ τ / L ^ 2) :
    (∃! gh : (A → ℝ) × (B → ℝ), IsProbDist gh.1 ∧ IsProbDist gh.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (entrRegMatrixPayoff Q τ) gh.1 gh.2) ∧
    (softmax (regNPGStarTheta Q τ) = (entrRegMatrixSaddle Q τ).1 ∧
      softmax (regNPGStarNu Q τ) = (entrRegMatrixSaddle Q τ).2) ∧
    (∀ t : ℕ, pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ (t + 1)) ≤
      (1 - η * τ / 2) * pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ t)) ∧
    (∀ t : ℕ, l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ) +
        l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ) ≤
      (1 - η * τ / 4) ^ t * (l2NormSq (θ₀ - regNPGStarTheta Q τ) +
        l2NormSq (ν₀ - regNPGStarNu Q τ) + 4 * mwuLyapConst τ η (matrixFrobSq Q)
          (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ))) ∧
    (∀ t : ℕ, l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ) +
        l2NormSq ((regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ) ≤
      (1 - η * τ / 4) ^ t * (l2NormSq (θ₀ - regNPGStarTheta Q τ) +
        l2NormSq (ν₀ - regNPGStarNu Q τ) +
        4 * mwuLyapConst τ η (max (Fintype.card A : ℝ) (Fintype.card B : ℝ) * ‖Q‖ ^ 2)
          (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ))) ∧
    (∀ t : ℕ, ‖(regNPGSeq Q τ η θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ‖ ^ 2 +
        ‖(regNPGSeq Q τ η θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ‖ ^ 2 ≤
      (1 - η * τ / 4) ^ t * (‖θ₀ - regNPGStarTheta Q τ‖ ^ 2 + ‖ν₀ - regNPGStarNu Q τ‖ ^ 2 +
        4 * mwuLyapConst τ η (‖Q‖ ^ 2)
          (pairKL (entrRegMatrixSaddle Q τ) (regNPGPolicy Q τ η θ₀ ν₀ 0)) / (η * τ))) :=
  ⟨existsUnique_entrRegMatrixSaddle Q hτ,
   ⟨softmax_regNPGStarTheta Q hτ, softmax_regNPGStarNu Q hτ⟩,
   fun t ↦ thm_Policy_conv_MWU Q hτ θ₀ ν₀ hL hη0 hη t,
   fun t ↦ thm_Para_conv_MWU_frob Q hτ θ₀ ν₀ hL hη0 hη t,
   fun t ↦ thm_Para_conv_MWU_card_maxNorm Q hτ θ₀ ν₀ hL hη0 hη t,
   fun t ↦ thm_Para_conv_MWU_linf Q hτ θ₀ ν₀ hL hη0 hη t⟩

end ParameterConvergence

end Papers.arxiv_2210_12812
