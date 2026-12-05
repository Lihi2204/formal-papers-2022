module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded
public import Papers.arxiv_2208_08633.PisierSpace

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lifting Projections to $\tilde{E}$ and $X_E$, and Failure of SOT Convergence

This module formalizes the projection-lifting machinery on Pisier's Kisljakov extension
`PisierStep E` ($\tilde{E}$) and iterated inductive limit `PisierInductiveLimit E` ($X_E$), together
with the strong-operator-topology divergence of lifted increasing projection sequences on
$\tilde{E}$, under standard Lean axioms:

1. **One-step operator and projection extension (`pisierBProj`, `pisierStepProj`)**: Given any
   continuous linear endomorphism $P : E \to_L[\mathbb{C}] E$, we construct the weighted
   coordinate-coalescing operator $Q_P : B(E) \to_L[\mathbb{C}] B(E)$ of norm $\|Q_P\| \le \|P\|$,
   prove its single-coordinate and dual-space adjoint formula, establish full multiplicative
   functoriality $Q_{P_1 \circ P_2} = Q_{P_1} \circ Q_{P_2}$, prove invariance of $S(E)$ and
   intertwining $u_E \circ Q_P = P \circ u_E$, and descend $Q_P \oplus P$ to
   $\tilde{P} : \tilde{E} \to_L[\mathbb{C}] \tilde{E}$ satisfying
   $\tilde{P} \circ j_E = j_E \circ P$ and $\|\tilde{P}\| = \|P\|$.
2. **Inductive-limit projection lift (`pisierIterProj`, `pisierIndProj`)**: By iterating
   `pisierStepProj` across all stages $E_n$ (`PisierIter E n`), we lift $P$ to a norm-preserving
   endomorphism $\hat{P} : X_E \to_L[\mathbb{C}] X_E$ intertwining every canonical stage embedding
   $i_n : E_n \to X_E$, preserving composition and idempotence.
3. **Lifting increasing projection sequences (`exists_lift_increasingProjSeq_pisierStep`,
   `exists_lift_increasingProjSeq_pisierInd`)**: Any uniformly bounded increasing sequence of
   projections $\{P_k\}$ on $E$ lifts to uniformly bounded increasing sequences of projections
   $\{Q_{P_k}\}$ on $B(E)$, $\{\tilde{P}_k\}$ on $\tilde{E}$, and $\{\hat{P}_k\}$ on $X_E$ with
   identical norm supremum.
4. **Failure of SOT convergence on $\tilde{E}$ (`exists_not_tendsto_pisierStepProj`,
   `not_exists_sot_limit_pisierStepProj`)**: For any increasing sequence of projections $\{P_k\}$ on
   $E$, the lifted sequence $\{\tilde{P}_k\}$ fails to converge in the strong operator topology on
   $\tilde{E}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.08633v1`), Section 3:
- : `pisierBProj`, `norm_pisierBProj_le`, `pisierBProj_comp`,
  `isIdempotentElem_pisierBProj`, `pisierOp_pisierSProj`, `pisierStepProj`,
  `pisierStepProj_embed`, `norm_pisierStepProj`, `exists_pisierStep_proj_ext`.
- `\eqref{eq-adj-formula}`: `pisierBProj_dual_singleLI`, `pisierBProj_dual_comp_single`.
- : `pisierIterProj`, `pisierIndProj`, `pisierIndProj_toInd`,
  `isIdempotentElem_pisierIndProj`, `norm_pisierIndProj`, `exists_pisierInd_proj_lift`.
- : `isIncreasingProjSeq_pisierBProj`,
  `isIncreasingProjSeq_pisierStepProj`, `bddAbove_norm_pisierStepProj`,
  `ciSup_norm_pisierStepProj`, `exists_lift_increasingProjSeq_pisierStep`.
- : `isIncreasingProjSeq_pisierIndProj`,
  `bddAbove_norm_pisierIndProj`, `ciSup_norm_pisierIndProj`,
  `exists_lift_increasingProjSeq_pisierInd`.
- : `exists_not_tendsto_pisierStepProj`,
  `not_exists_sot_limit_pisierStepProj`.

## Formalization Notes

None.
-/

public section

open Filter Function Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_08633

universe u

/-! ### Part 1: Lifting Operators and Projections from $E$ to $B(E)$ and $\tilde{E}$ -/

section StepLift

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Composing a finite-rank operator `T : pisierBlockS i →L[ℂ] E` on the left with `P : E →L[ℂ] E`
preserves finite-dimensionality of the range. -/
theorem finiteDimensional_range_comp_pisierBlockS {i : Fin 3} (P : E →L[ℂ] E)
    (T : pisierBlockS i →L[ℂ] E)
    (hfd : FiniteDimensional ℂ (LinearMap.range (T : pisierBlockS i →ₗ[ℂ] E))) :
    FiniteDimensional ℂ (LinearMap.range ((P.comp T) : pisierBlockS i →ₗ[ℂ] E)) := by
  let R := LinearMap.range (T : pisierBlockS i →ₗ[ℂ] E)
  have _ : FiniteDimensional ℂ R := hfd
  let f : R →ₗ[ℂ] E := (P : E →ₗ[ℂ] E).comp R.subtype
  have hle : LinearMap.range ((P.comp T) : pisierBlockS i →ₗ[ℂ] E) ≤ LinearMap.range f := by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨T s, ⟨s, rfl⟩⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- Left composition of an index $\alpha \in A(E)$ with $P : E \to_L[\mathbb{C}] E$ when
$P \circ \alpha \neq 0$, preserving the block index $\alpha.1$. -/
@[expose]
noncomputable def pisierIndexComp (P : E →L[ℂ] E) (α : PisierIndex E) (h : P.comp α.op ≠ 0) :
    PisierIndex E :=
  PisierIndex.mk' α.1 (P.comp α.op) h
    (finiteDimensional_range_comp_pisierBlockS P α.op α.finiteDimensional_range)

theorem pisierIndexComp_def (P : E →L[ℂ] E) (α : PisierIndex E) (h : P.comp α.op ≠ 0) :
    pisierIndexComp P α h =
      PisierIndex.mk' α.1 (P.comp α.op) h
        (finiteDimensional_range_comp_pisierBlockS P α.op α.finiteDimensional_range) := by
  rfl

@[simp, grind =]
theorem pisierIndexComp_fst (P : E →L[ℂ] E) (α : PisierIndex E) (h : P.comp α.op ≠ 0) :
    (pisierIndexComp P α h).1 = α.1 := by rfl

@[simp, grind =]
theorem pisierIndexComp_block (P : E →L[ℂ] E) (α : PisierIndex E) (h : P.comp α.op ≠ 0) :
    (pisierIndexComp P α h).block = α.block := by rfl

@[simp, grind =]
theorem pisierIndexComp_op (P : E →L[ℂ] E) (α : PisierIndex E) (h : P.comp α.op ≠ 0) :
    (pisierIndexComp P α h).op = P.comp α.op := by rfl

/-- Partial action of `P : E →L[ℂ] E` on `PisierIndex E`, returning `some (pisierIndexComp P γ h)`
when `P.comp γ.op ≠ 0` and `none` otherwise. -/
private noncomputable def pisierIndexMap (P : E →L[ℂ] E) (γ : PisierIndex E) :
    Option (PisierIndex E) :=
  let _ := Classical.propDecidable
  if h : P.comp γ.op ≠ 0 then some (pisierIndexComp P γ h) else none

private theorem pisierIndexMap_mk_eq_some_iff (P : E →L[ℂ] E) (α : PisierIndex E)
    (β : PisierBlockIndex α.1 E) :
    pisierIndexMap P ⟨α.1, β⟩ = some α ↔ P.comp β.1 = α.op := by
  classical
  dsimp only [pisierIndexMap]
  constructor
  · intro hmap
    split_ifs at hmap with hne
    · injection hmap with heq
      have hT : (pisierIndexComp P ⟨α.1, β⟩ hne).2 = α.2 := by
        have h1 : (⟨α.1, (pisierIndexComp P ⟨α.1, β⟩ hne).2⟩ : PisierIndex E) = ⟨α.1, α.2⟩ :=
          heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      exact congrArg Subtype.val hT
  · intro heq
    have hne : P.comp (PisierIndex.op ⟨α.1, β⟩) ≠ 0 := by
      change P.comp β.1 ≠ 0
      rw [heq]
      exact α.op_ne_zero
    rw [dite_eq_left hne]
    congr 1
    exact PisierIndex.ext_same_block heq

private theorem pisierIndexMap_ne_some_of_fst_ne (P : E →L[ℂ] E) {γ α : PisierIndex E}
    (hne : γ.1 ≠ α.1) : pisierIndexMap P γ ≠ some α := by
  classical
  dsimp only [pisierIndexMap]
  split_ifs with h
  · intro heq
    injection heq with hα
    exact hne (by simpa using congrArg Sigma.fst hα)
  · simp

/-- Individual summand in the coordinate series defining `pisierBProj P x α`. -/
noncomputable def pisierBProjTerm (P : E →L[ℂ] E) (x : PisierBSpace E) (α : PisierIndex E)
    (β : PisierBlockIndex α.1 E) : pisierFiberB E α :=
  let _ := Classical.propDecidable
  if P.comp β.1 = α.op then ((‖α.op‖ / ‖β.1‖ : ℝ) : ℂ) • x ⟨α.1, β⟩ else 0

theorem pisierBProjTerm_def (P : E →L[ℂ] E) (x : PisierBSpace E) (α : PisierIndex E)
    (β : PisierBlockIndex α.1 E) :
    pisierBProjTerm P x α β =
      let _ := Classical.propDecidable
      if P.comp β.1 = α.op then ((‖α.op‖ / ‖β.1‖ : ℝ) : ℂ) • x ⟨α.1, β⟩ else 0 := by
  rfl

private theorem norm_pisierBProjTerm_le_ite (P : E →L[ℂ] E) (x : PisierBSpace E)
    (α : PisierIndex E) (β : PisierBlockIndex α.1 E) :
    ‖pisierBProjTerm P x α β‖ ≤
      let _ := Classical.propDecidable
      if pisierIndexMap P ⟨α.1, β⟩ = some α then ‖P‖ * ‖x ⟨α.1, β⟩‖ else 0 := by
  classical
  rw [pisierBProjTerm_def]
  dsimp only
  have hiff := pisierIndexMap_mk_eq_some_iff P α β
  let nx : ℝ := ‖x ⟨α.1, β⟩‖
  change ‖if P.comp β.1 = α.op then ((‖α.op‖ / ‖β.1‖ : ℝ) : ℂ) • x ⟨α.1, β⟩ else 0‖ ≤
    @ite ℝ (pisierIndexMap P ⟨α.1, β⟩ = some α) (Classical.propDecidable _) (‖P‖ * nx) 0
  by_cases h1 : P.comp β.1 = α.op
  · have h2 : pisierIndexMap P ⟨α.1, β⟩ = some α := hiff.mpr h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hr : @ite ℝ (pisierIndexMap P ⟨α.1, β⟩ = some α) (Classical.propDecidable _)
        (‖P‖ * nx) 0 = ‖P‖ * nx :=
      @ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h2 h
    rw [hr]
    have hβ_pos : 0 < ‖β.1‖ := lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg β.1)
      (Ne.symm ((ContinuousLinearMap.opNorm_zero_iff β.1).not.mpr β.2.1))
    have hdiv_nonneg : 0 ≤ ‖α.op‖ / ‖β.1‖ := div_nonneg (norm_nonneg _) hβ_pos.le
    have hdiv_le : ‖α.op‖ / ‖β.1‖ ≤ ‖P‖ := by
      rw [div_le_iff₀ hβ_pos, ← h1]
      exact ContinuousLinearMap.opNorm_comp_le P β.1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg]
    exact mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
  · have h2 : pisierIndexMap P ⟨α.1, β⟩ ≠ some α := fun h ↦ h1 (hiff.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hr : @ite ℝ (pisierIndexMap P ⟨α.1, β⟩ = some α) (Classical.propDecidable _)
        (‖P‖ * nx) 0 = 0 :=
      @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h h2
    rw [hr, norm_zero]

private theorem norm_pisierBProjTerm_le (P : E →L[ℂ] E) (x : PisierBSpace E)
    (α : PisierIndex E) (β : PisierBlockIndex α.1 E) :
    ‖pisierBProjTerm P x α β‖ ≤ ‖P‖ * ‖x ⟨α.1, β⟩‖ := by
  classical
  refine (norm_pisierBProjTerm_le_ite P x α β).trans ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (norm_nonneg P) (norm_nonneg _)

private theorem summable_norm_pisierBProjTerm (P : E →L[ℂ] E) (x : PisierBSpace E)
    (α : PisierIndex E) :
    Summable (fun β : PisierBlockIndex α.1 E ↦ ‖pisierBProjTerm P x α β‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_pisierBProjTerm_le P x α)
    (((lp_one_summable_norm x).comp_injective sigma_mk_injective).mul_left ‖P‖)

private theorem summable_pisierBProjTerm (P : E →L[ℂ] E) (x : PisierBSpace E)
    (α : PisierIndex E) :
    Summable (pisierBProjTerm P x α) :=
  (summable_norm_pisierBProjTerm P x α).of_norm

private theorem sum_norm_tsum_pisierBProjTerm_le (P : E →L[ℂ] E) (x : PisierBSpace E)
    (F : Finset (PisierIndex E)) :
    ∑ α ∈ F, ‖∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P x α β‖ ≤ ‖P‖ * ‖x‖ := by
  classical
  let r : PisierIndex E → ℝ := fun γ ↦ ‖P‖ * ‖x γ‖
  have hr_nonneg : ∀ γ, 0 ≤ r γ := fun γ ↦ mul_nonneg (norm_nonneg P) (norm_nonneg _)
  have hr_sum : Summable r := (lp_one_summable_norm x).mul_left ‖P‖
  let g : PisierIndex E → PisierIndex E → ℝ :=
    fun α γ ↦ if pisierIndexMap P γ = some α then r γ else 0
  have hg_sum : ∀ α, Summable (g α) := fun α ↦
    Summable.of_nonneg_of_le (fun γ ↦ by dsimp only [g]; split_ifs <;> [exact hr_nonneg γ; rfl])
      (fun γ ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact hr_nonneg γ]) hr_sum
  have hcoord : ∀ α : PisierIndex E,
      ‖∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P x α β‖ ≤ ∑' γ : PisierIndex E, g α γ := by
    intro α
    have hsigma : ∑' γ : PisierIndex E, g α γ =
        ∑' β : PisierBlockIndex α.1 E, g α ⟨α.1, β⟩ := by
      rw [(hg_sum α).tsum_sigma, tsum_eq_single α.1]
      intro j hj
      have hzero : ∀ β : PisierBlockIndex j E, g α ⟨j, β⟩ = 0 := fun β ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (pisierIndexMap_ne_some_of_fst_ne P hj)
      simp [hzero]
    rw [hsigma]
    refine (norm_tsum_le_tsum_norm (summable_norm_pisierBProjTerm P x α)).trans ?_
    refine (summable_norm_pisierBProjTerm P x α).tsum_le_tsum (fun β ↦ ?_)
      ((hg_sum α).comp_injective sigma_mk_injective)
    refine (norm_pisierBProjTerm_le_ite P x α β).trans ?_
    dsimp only [g]
    by_cases h1 : pisierIndexMap P ⟨α.1, β⟩ = some α
    · have hl : @ite ℝ (pisierIndexMap P ⟨α.1, β⟩ = some α) (Classical.propDecidable _)
          (‖P‖ * ‖x ⟨α.1, β⟩‖) 0 = r ⟨α.1, β⟩ :=
        @ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h1 h
      have hr : (if pisierIndexMap P ⟨α.1, β⟩ = some α then r ⟨α.1, β⟩ else 0) = r ⟨α.1, β⟩ :=
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h
      exact (hl.trans hr.symm).le
    · have hl : @ite ℝ (pisierIndexMap P ⟨α.1, β⟩ = some α) (Classical.propDecidable _)
          (‖P‖ * ‖x ⟨α.1, β⟩‖) 0 = 0 :=
        @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h h1
      have hr : (if pisierIndexMap P ⟨α.1, β⟩ = some α then r ⟨α.1, β⟩ else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h h1
      exact (hl.trans hr.symm).le
  calc
    ∑ α ∈ F, ‖∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P x α β‖
      ≤ ∑ α ∈ F, ∑' γ : PisierIndex E, g α γ := Finset.sum_le_sum fun α _ ↦ hcoord α
    _ = ∑' γ : PisierIndex E, ∑ α ∈ F, g α γ :=
        (Summable.tsum_finsetSum fun α _ ↦ hg_sum α).symm
    _ ≤ ∑' γ : PisierIndex E, r γ := by
        refine Summable.tsum_le_tsum (fun γ ↦ ?_)
          (summable_sum fun α _ ↦ hg_sum α) hr_sum
        dsimp only [g]
        cases hopt : pisierIndexMap P γ with
        | none => simp [hr_nonneg γ]
        | some α₀ =>
          have hsimp : ∀ α, (if some α₀ = some α then r γ else 0) =
              if α₀ = α then r γ else 0 := fun α ↦ by simp
          simp_rw [hsimp, Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact hr_nonneg γ
    _ = ‖P‖ * ‖x‖ := by
        dsimp only [r]
        rw [tsum_mul_left, ← lp_one_norm_eq_tsum]

private noncomputable def pisierBProjRaw (P : E →L[ℂ] E) (x : PisierBSpace E) :
    PisierBSpace E :=
  ⟨fun α ↦ ∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P x α β,
    memℓp_gen' fun F ↦ by simpa using sum_norm_tsum_pisierBProjTerm_le P x F⟩

/-- Weighted coordinate-coalescing operator $Q_P : B(E) \to_L[\mathbb{C}] B(E)$ associated with
$P : E \to_L[\mathbb{C}] E$, given at coordinate $\alpha \in A(E)$ by
$(Q_P x)_\alpha = \sum_{\beta : P \circ \beta = \alpha} \frac{\|\alpha\|}{\|\beta\|} x_\beta$. -/
noncomputable def pisierBProj (P : E →L[ℂ] E) : PisierBSpace E →L[ℂ] PisierBSpace E :=
  LinearMap.mkContinuous
    { toFun := pisierBProjRaw P
      map_add' := fun x₁ x₂ ↦ by
        classical
        ext α
        change (∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P (x₁ + x₂) α β) =
          (∑' β, pisierBProjTerm P x₁ α β) + ∑' β, pisierBProjTerm P x₂ α β
        have hterm : ∀ β : PisierBlockIndex α.1 E,
            pisierBProjTerm P (x₁ + x₂) α β =
              pisierBProjTerm P x₁ α β + pisierBProjTerm P x₂ α β := fun β ↦ by
          simp only [pisierBProjTerm_def, lp.coeFn_add, Pi.add_apply]
          split_ifs <;> simp [smul_add]
        simp_rw [hterm]
        exact (summable_pisierBProjTerm P x₁ α).tsum_add (summable_pisierBProjTerm P x₂ α)
      map_smul' := fun c x ↦ by
        classical
        ext α
        change (∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P (c • x) α β) =
          c • ∑' β, pisierBProjTerm P x α β
        have hterm : ∀ β : PisierBlockIndex α.1 E,
            pisierBProjTerm P (c • x) α β = c • pisierBProjTerm P x α β := fun β ↦ by
          simp only [pisierBProjTerm_def, lp.coeFn_smul, Pi.smul_apply]
          split_ifs <;> simp [smul_comm c]
        simp_rw [hterm]
        exact (summable_pisierBProjTerm P x α).tsum_const_smul c }
    ‖P‖ (fun x ↦ by
      change ‖pisierBProjRaw P x‖ ≤ ‖P‖ * ‖x‖
      rw [lp_one_norm_eq_tsum]
      exact Summable.tsum_le_of_sum_le (lp_one_summable_norm (pisierBProjRaw P x))
        (sum_norm_tsum_pisierBProjTerm_le P x))

theorem pisierBProj_apply (P : E →L[ℂ] E) (x : PisierBSpace E) (α : PisierIndex E) :
    pisierBProj P x α = ∑' β : PisierBlockIndex α.1 E, pisierBProjTerm P x α β := by rfl

/-- The operator norm of `pisierBProj P` is at most `‖P‖`. -/
theorem norm_pisierBProj_le (P : E →L[ℂ] E) : ‖pisierBProj P‖ ≤ ‖P‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg P) _

/-- Two continuous linear maps out of an $\ell^1$-direct sum `lp B 1` into a Hausdorff topological
module coincide whenever they agree on all single-coordinate vectors `lp.singleLI i b`. -/
private theorem lp_one_clm_ext {ι : Type*} {B : ι → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℂ (B i)]
    {Y : Type*} [AddCommMonoid Y] [TopologicalSpace Y] [T2Space Y] [Module ℂ Y]
    {T₁ T₂ : lp B 1 →L[ℂ] Y}
    (h : ∀ (i : ι) (b : B i), T₁ (lp.singleLI (𝕜 := ℂ) i b) = T₂ (lp.singleLI (𝕜 := ℂ) i b)) :
    T₁ = T₂ := by
  classical
  ext x
  have hsingle : ∀ i : ι, lp.single 1 i (x i) = lp.singleLI (𝕜 := ℂ) i (x i) := fun i ↦ by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hx : HasSum (fun i : ι ↦ lp.singleLI (𝕜 := ℂ) i (x i)) x := by
    simpa [hsingle] using lp.hasSum_single ENNReal.one_ne_top x
  have h₁ : HasSum (fun i : ι ↦ T₁ (lp.singleLI (𝕜 := ℂ) i (x i))) (T₁ x) :=
    hx.map T₁ T₁.continuous
  have h₂ : HasSum (fun i : ι ↦ T₂ (lp.singleLI (𝕜 := ℂ) i (x i))) (T₂ x) :=
    hx.map T₂ T₂.continuous
  simp_rw [h] at h₁
  exact h₁.unique h₂

/-- Equality of single-coordinate vectors in `lp B 1` when indices coincide. -/
private theorem lp_singleLI_congr {ι : Type*} {B : ι → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℂ (B i)]
    {i₁ i₂ : ι} (hi : i₁ = i₂) (b₁ : B i₁) (b₂ : B i₂) (hb : hi ▸ b₁ = b₂) :
    lp.singleLI (𝕜 := ℂ) i₁ b₁ = lp.singleLI (𝕜 := ℂ) i₂ b₂ := by
  subst hi
  subst hb
  rfl

/-- Action of `pisierBProj P` on a single-coordinate vector `lp.singleLI γ b` when
`P.comp γ.op ≠ 0`. -/
theorem pisierBProj_singleLI_of_ne_zero (P : E →L[ℂ] E) (γ : PisierIndex E)
    (b : pisierFiberB E γ) (h : P.comp γ.op ≠ 0) :
    pisierBProj P (lp.singleLI (𝕜 := ℂ) γ b) =
      ((‖P.comp γ.op‖ / ‖γ.op‖ : ℝ) : ℂ) •
        lp.singleLI (𝕜 := ℂ) (pisierIndexComp P γ h) b := by
  classical
  let α₀ : PisierIndex E := pisierIndexComp P γ h
  let b₀ : pisierFiberB E α₀ := b
  let β₀ : PisierBlockIndex α₀.1 E := γ.2
  ext α
  rw [pisierBProj_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hα : α = α₀
  · subst hα
    have htsum : (∑' β : PisierBlockIndex α₀.1 E,
        pisierBProjTerm P (lp.singleLI (𝕜 := ℂ) γ b) α₀ β) =
        pisierBProjTerm P (lp.singleLI (𝕜 := ℂ) γ b) α₀ β₀ := by
      refine tsum_eq_single β₀ fun β hβ ↦ ?_
      rw [pisierBProjTerm_def]
      have hne : (⟨α₀.1, β⟩ : PisierIndex E) ≠ γ := fun hEq ↦
        hβ (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
      simp [lp.singleLI_apply_ne γ b hne]
    have hrhs : (lp.singleLI (𝕜 := ℂ) α₀ b₀ : PisierBSpace E) α₀ = b₀ :=
      lp.singleLI_apply_self α₀ b₀
    rw [htsum, hrhs, pisierBProjTerm_def]
    dsimp only
    have heq : P.comp β₀.1 = α₀.op := rfl
    have hself : (lp.singleLI (𝕜 := ℂ) γ b : PisierBSpace E) ⟨α₀.1, β₀⟩ = b₀ := by
      rcases γ with ⟨i, Tγ⟩
      exact lp.singleLI_apply_self (⟨i, Tγ⟩ : PisierIndex E) b
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd heq hnot, hself, pisierIndexComp_op]
    rfl
  · have hrhs : (lp.singleLI (𝕜 := ℂ) α₀ b₀ : PisierBSpace E) α = 0 :=
      lp.singleLI_apply_ne α₀ b₀ hα
    rw [hrhs, smul_zero]
    have hzero : ∀ β : PisierBlockIndex α.1 E,
        pisierBProjTerm P (lp.singleLI (𝕜 := ℂ) γ b) α β = 0 := fun β ↦ by
      rw [pisierBProjTerm_def]
      by_cases hγ : (⟨α.1, β⟩ : PisierIndex E) = γ
      · rcases γ with ⟨i, Tγ⟩
        rcases Sigma.mk.inj_iff.mp hγ.symm with ⟨hi, hT⟩
        cases hi
        cases eq_of_heq hT
        have hop_ne : P.comp β.1 ≠ α.op := fun hop ↦
          hα (PisierIndex.ext_same_block hop.symm)
        simp [hop_ne]
      · simp [lp.singleLI_apply_ne γ b hγ]
    simp [hzero]

/-- Action of `pisierBProj P` on a single-coordinate vector `lp.singleLI γ b` when
`P.comp γ.op = 0`. -/
theorem pisierBProj_singleLI_of_eq_zero (P : E →L[ℂ] E) (γ : PisierIndex E)
    (b : pisierFiberB E γ) (h : P.comp γ.op = 0) :
    pisierBProj P (lp.singleLI (𝕜 := ℂ) γ b) = 0 := by
  classical
  ext α
  rw [pisierBProj_apply, lp.coeFn_zero, Pi.zero_apply]
  have hzero : ∀ β : PisierBlockIndex α.1 E,
      pisierBProjTerm P (lp.singleLI (𝕜 := ℂ) γ b) α β = 0 := fun β ↦ by
    rw [pisierBProjTerm_def]
    by_cases hγ : (⟨α.1, β⟩ : PisierIndex E) = γ
    · rcases γ with ⟨i, Tγ⟩
      rcases Sigma.mk.inj_iff.mp hγ.symm with ⟨hi, hT⟩
      cases hi
      cases eq_of_heq hT
      have hop : P.comp β.1 = 0 := h
      have hne : P.comp β.1 ≠ α.op := by
        rw [hop]
        exact α.op_ne_zero.symm
      simp [hne]
    · simp [lp.singleLI_apply_ne γ b hγ]
  simp [hzero]

@[simp]
theorem pisierBProj_singleLI_apply_comp (P : E →L[ℂ] E) (γ : PisierIndex E)
    (b : pisierFiberB E γ) (h : P.comp γ.op ≠ 0) :
    pisierBProj P (lp.singleLI (𝕜 := ℂ) γ b) (pisierIndexComp P γ h) =
      ((‖P.comp γ.op‖ / ‖γ.op‖ : ℝ) : ℂ) • (b : pisierFiberB E γ) := by
  let α₀ : PisierIndex E := pisierIndexComp P γ h
  let b₀ : pisierFiberB E α₀ := b
  have h1 := congrArg (fun u : PisierBSpace E ↦ u α₀)
    (pisierBProj_singleLI_of_ne_zero P γ b h)
  have h2 : (((‖P.comp γ.op‖ / ‖γ.op‖ : ℝ) : ℂ) • lp.singleLI (𝕜 := ℂ) α₀ b₀ :
      PisierBSpace E) α₀ = ((‖P.comp γ.op‖ / ‖γ.op‖ : ℝ) : ℂ) • b₀ := by
    rw [lp.coeFn_smul, Pi.smul_apply, lp.singleLI_apply_self]
  exact h1.trans h2

theorem pisierBProj_singleLI_apply_of_ne (P : E →L[ℂ] E) (γ α : PisierIndex E)
    (b : pisierFiberB E γ) (hα : ∀ h : P.comp γ.op ≠ 0, α ≠ pisierIndexComp P γ h) :
    pisierBProj P (lp.singleLI (𝕜 := ℂ) γ b) α = 0 := by
  by_cases h : P.comp γ.op ≠ 0
  · let α₀ : PisierIndex E := pisierIndexComp P γ h
    let b₀ : pisierFiberB E α₀ := b
    have h1 := congrArg (fun u : PisierBSpace E ↦ u α)
      (pisierBProj_singleLI_of_ne_zero P γ b h)
    have h2 : (((‖P.comp γ.op‖ / ‖γ.op‖ : ℝ) : ℂ) • lp.singleLI (𝕜 := ℂ) α₀ b₀ :
        PisierBSpace E) α = 0 := by
      rw [lp.coeFn_smul, Pi.smul_apply, lp.singleLI_apply_ne α₀ b₀ (hα h), smul_zero]
    exact h1.trans h2
  · exact congrArg (fun u : PisierBSpace E ↦ u α)
      (pisierBProj_singleLI_of_eq_zero P γ b (not_ne_iff.mp h))

/-- Adjoint formula for $Q_P^*$ evaluated on coordinate vectors: for $\psi \in B(E)^*$ and
$\alpha \in A(E)$, $(Q_P^* \psi)_\alpha(b)$ equals
$\frac{\|P \alpha\|}{\|\alpha\|} \psi_{P\alpha}(b)$ when $P \alpha \neq 0$ and $0$ when
$P \alpha = 0$. -/
theorem pisierBProj_dual_singleLI (P : E →L[ℂ] E) (ψ : StrongDual ℂ (PisierBSpace E))
    (α : PisierIndex E) (b : pisierFiberB E α) :
    let _ := Classical.propDecidable
    ψ (pisierBProj P (lp.singleLI (𝕜 := ℂ) α b)) =
      if h : P.comp α.op ≠ 0 then
        ((‖P.comp α.op‖ / ‖α.op‖ : ℝ) : ℂ) *
          ψ (lp.singleLI (𝕜 := ℂ) (pisierIndexComp P α h) b)
      else 0 := by
  dsimp only
  by_cases h : P.comp α.op ≠ 0
  · rw [pisierBProj_singleLI_of_ne_zero P α b h, map_smul, smul_eq_mul, dite_eq_left h]
  · have h0 : P.comp α.op = 0 := not_ne_iff.mp h
    rw [pisierBProj_singleLI_of_eq_zero P α b h0, map_zero, dite_eq_right h]

/-- Coordinate functional version of the adjoint formula in `StrongDual ℂ (pisierFiberB E α)`. -/
theorem pisierBProj_dual_comp_single (P : E →L[ℂ] E) (ψ : StrongDual ℂ (PisierBSpace E))
    (α : PisierIndex E) :
    let _ := Classical.propDecidable
    (ψ.comp (pisierBProj P)).comp (lp.singleLI (𝕜 := ℂ) α).toContinuousLinearMap =
      if h : P.comp α.op ≠ 0 then
        ((‖P.comp α.op‖ / ‖α.op‖ : ℝ) : ℂ) •
          (ψ.comp (lp.singleLI (𝕜 := ℂ) (pisierIndexComp P α h)).toContinuousLinearMap)
      else 0 := by
  dsimp only
  let thenBr : ∀ h : P.comp α.op ≠ 0, StrongDual ℂ (pisierFiberB E α) := fun h ↦
    ((‖P.comp α.op‖ / ‖α.op‖ : ℝ) : ℂ) •
      (ψ.comp (lp.singleLI (𝕜 := ℂ) (pisierIndexComp P α h)).toContinuousLinearMap)
  change (ψ.comp (pisierBProj P)).comp (lp.singleLI (𝕜 := ℂ) α).toContinuousLinearMap =
    @dite _ (P.comp α.op ≠ 0) (Classical.propDecidable _) thenBr (fun _ ↦ 0)
  by_cases h : P.comp α.op ≠ 0
  · rw [dite_eq_left h]
    ext b
    dsimp only [thenBr, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [pisierBProj_singleLI_of_ne_zero P α b h, map_smul]
    rfl
  · rw [dite_eq_right h]
    ext b
    dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    have h0 : P.comp α.op = 0 := not_ne_iff.mp h
    rw [pisierBProj_singleLI_of_eq_zero P α b h0, map_zero, zero_apply]

@[simp]
theorem pisierBProj_zero : pisierBProj (0 : E →L[ℂ] E) = 0 := by
  refine lp_one_clm_ext fun γ b ↦ ?_
  simpa using pisierBProj_singleLI_of_eq_zero (0 : E →L[ℂ] E) γ b (by simp)

@[simp]
theorem pisierBProj_id :
    pisierBProj (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ (PisierBSpace E) := by
  refine lp_one_clm_ext fun γ b ↦ ?_
  have h : (ContinuousLinearMap.id ℂ E).comp γ.op ≠ 0 := by simpa using γ.op_ne_zero
  rw [pisierBProj_singleLI_of_ne_zero _ γ b h]
  have hcomp : pisierIndexComp (ContinuousLinearMap.id ℂ E) γ h = γ := by
    rcases γ with ⟨i, T⟩
    exact PisierIndex.ext_same_block (ContinuousLinearMap.id_comp T.1)
  have hdiv : ‖(ContinuousLinearMap.id ℂ E).comp γ.op‖ / ‖γ.op‖ = 1 := by
    rw [ContinuousLinearMap.id_comp, div_self γ.norm_ne_zero]
  have hsingle : lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E)
      (pisierIndexComp (ContinuousLinearMap.id ℂ E) γ h) b =
      lp.singleLI (𝕜 := ℂ) γ b :=
    lp_singleLI_congr hcomp b b (by cases hcomp; rfl)
  rw [hdiv, hsingle]
  simp

/-- Functoriality of `pisierBProj`: $Q_{P_1} \circ Q_{P_2} = Q_{P_1 \circ P_2}$ for all continuous
linear operators $P_1, P_2 : E \to_L[\mathbb{C}] E$. -/
@[simp]
theorem pisierBProj_comp (P₁ P₂ : E →L[ℂ] E) :
    (pisierBProj P₁).comp (pisierBProj P₂) = pisierBProj (P₁.comp P₂) := by
  refine lp_one_clm_ext fun γ b ↦ ?_
  change pisierBProj P₁ (pisierBProj P₂ (lp.singleLI (𝕜 := ℂ) γ b)) =
    pisierBProj (P₁.comp P₂) (lp.singleLI (𝕜 := ℂ) γ b)
  by_cases h₁₂ : (P₁.comp P₂).comp γ.op ≠ 0
  · have h₂ : P₂.comp γ.op ≠ 0 := fun h0 ↦ h₁₂ (by rw [ContinuousLinearMap.comp_assoc, h0]; simp)
    let γ₂ : PisierIndex E := pisierIndexComp P₂ γ h₂
    have hop_eq : P₁.comp γ₂.op = (P₁.comp P₂).comp γ.op := rfl
    have h₁ : P₁.comp γ₂.op ≠ 0 := h₁₂
    have hidx : pisierIndexComp P₁ γ₂ h₁ = pisierIndexComp (P₁.comp P₂) γ h₁₂ :=
      PisierIndex.ext_same_block rfl
    let b₁ : pisierFiberB E (pisierIndexComp P₁ γ₂ h₁) := b
    let b₁₂ : pisierFiberB E (pisierIndexComp (P₁.comp P₂) γ h₁₂) := b
    have hsingle : lp.singleLI (𝕜 := ℂ) (pisierIndexComp P₁ γ₂ h₁) b₁ =
        lp.singleLI (𝕜 := ℂ) (pisierIndexComp (P₁.comp P₂) γ h₁₂) b₁₂ :=
      lp_singleLI_congr hidx b₁ b₁₂ (by cases hidx; rfl)
    rw [pisierBProj_singleLI_of_ne_zero P₂ γ b h₂, map_smul,
      pisierBProj_singleLI_of_ne_zero P₁ γ₂ b h₁,
      pisierBProj_singleLI_of_ne_zero (P₁.comp P₂) γ b h₁₂, hsingle, smul_smul]
    congr 1
    have hnorm₂ : ‖P₂.comp γ.op‖ ≠ 0 := (ContinuousLinearMap.opNorm_zero_iff _).not.mpr h₂
    have hnorm_eq1 : ‖P₁.comp γ₂.op‖ = ‖(P₁.comp P₂).comp γ.op‖ := rfl
    have hnorm_eq2 : ‖γ₂.op‖ = ‖P₂.comp γ.op‖ := rfl
    rw [← Complex.ofReal_mul, hnorm_eq1, hnorm_eq2]
    congr 1
    rw [mul_comm, div_mul_div_cancel₀ hnorm₂]
  · have h₁₂_0 : (P₁.comp P₂).comp γ.op = 0 := not_ne_iff.mp h₁₂
    rw [pisierBProj_singleLI_of_eq_zero (P₁.comp P₂) γ b h₁₂_0]
    by_cases h₂ : P₂.comp γ.op ≠ 0
    · let γ₂ : PisierIndex E := pisierIndexComp P₂ γ h₂
      have h₁_0 : P₁.comp γ₂.op = 0 := h₁₂_0
      rw [pisierBProj_singleLI_of_ne_zero P₂ γ b h₂, map_smul,
        pisierBProj_singleLI_of_eq_zero P₁ γ₂ b h₁_0, smul_zero]
    · have h₂_0 : P₂.comp γ.op = 0 := not_ne_iff.mp h₂
      rw [pisierBProj_singleLI_of_eq_zero P₂ γ b h₂_0, map_zero]

/-- If $P$ is idempotent ($P^2 = P$), then $Q_P$ is idempotent ($Q_P^2 = Q_P$). -/
theorem isIdempotentElem_pisierBProj {P : E →L[ℂ] E} (hP : IsIdempotentElem P) :
    IsIdempotentElem (pisierBProj P) := by
  have hPP : P.comp P = P := by rw [← ContinuousLinearMap.mul_def]; exact hP.eq
  change (pisierBProj P).comp (pisierBProj P) = pisierBProj P
  rw [pisierBProj_comp, hPP]

/-- `pisierBProj P` leaves the closed subspace `pisierSSubmodule E` invariant. -/
theorem pisierBProj_mem_pisierSSubmodule (P : E →L[ℂ] E) (s : pisierSSubmodule E) :
    pisierBProj P (s : PisierBSpace E) ∈ pisierSSubmodule E := by
  classical
  rw [mem_lpSubmodule_iff]
  intro α
  rw [pisierBProj_apply]
  refine tsum_mem (s := pisierFiberS E α) (instIsClosedPisierBlockS α.1) fun β ↦ ?_
  rw [pisierBProjTerm_def]
  dsimp only
  split_ifs
  · exact (pisierFiberS E α).smul_mem _ (mem_lpSubmodule_iff.mp s.2 ⟨α.1, β⟩)
  · exact (pisierFiberS E α).zero_mem

/-- Restriction of `pisierBProj P` to the invariant closed subspace `pisierSSubmodule E`. -/
noncomputable def pisierSProj (P : E →L[ℂ] E) : pisierSSubmodule E →L[ℂ] pisierSSubmodule E :=
  ((pisierBProj P).comp (pisierSSubmodule E).subtypeL).codRestrict (pisierSSubmodule E)
    (pisierBProj_mem_pisierSSubmodule P)

@[simp, grind =]
theorem coe_pisierSProj_apply (P : E →L[ℂ] E) (s : pisierSSubmodule E) :
    (pisierSProj P s : PisierBSpace E) = pisierBProj P (s : PisierBSpace E) := by rfl

/-- Intertwining identity $u_E(Q_P s) = P(u_E s)$ for all $s \in S(E)$. -/
theorem pisierOp_pisierSProj [CompleteSpace E] (P : E →L[ℂ] E) (s : pisierSSubmodule E) :
    pisierOp E (pisierSProj P s) = P (pisierOp E s) := by
  let Sfam : PisierIndex E → Type := fun i ↦ pisierFiberS E i
  let eqv := (lpSubmoduleEquiv (pisierFiberS E)).toContinuousLinearEquiv
  let T₁ : lp Sfam 1 →L[ℂ] E :=
    ((pisierOp E).comp (pisierSProj P)).comp (eqv : lp Sfam 1 →L[ℂ] _)
  let T₂ : lp Sfam 1 →L[ℂ] E :=
    (P.comp (pisierOp E)).comp (eqv : lp Sfam 1 →L[ℂ] _)
  have hclm : T₁ = T₂ := by
    refine lp_one_clm_ext fun γ s₀ ↦ ?_
    dsimp only [T₁, T₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eqv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have hcoe_single :
        (lpSubmoduleEquiv (pisierFiberS E) (lp.singleLI (𝕜 := ℂ) (E := Sfam) γ s₀) :
          PisierBSpace E) = lp.singleLI (𝕜 := ℂ) γ (s₀ : pisierFiberB E γ) := by
      ext α
      rw [lpSubmoduleEquiv_apply_coe_apply]
      by_cases hα : α = γ
      · subst hα
        rw [lp.singleLI_apply_self (E := Sfam), lp.singleLI_apply_self]
      · rw [lp.singleLI_apply_ne (E := Sfam) γ s₀ hα, lp.singleLI_apply_ne γ _ hα,
          ZeroMemClass.coe_zero]
    have hop_single : ∀ (δ : PisierIndex E) (t₀ : Sfam δ),
        pisierOp E (lpSubmoduleEquiv (pisierFiberS E) (lp.singleLI (𝕜 := ℂ) (E := Sfam) δ t₀)) =
          ((‖δ.op‖⁻¹ : ℝ) : ℂ) • δ.op t₀ := by
      intro δ t₀
      let vδ := lpSubmoduleEquiv (pisierFiberS E) (lp.singleLI (𝕜 := ℂ) (E := Sfam) δ t₀)
      rw [pisierOp_apply, tsum_eq_single δ]
      · rw [Complex.coe_smul]
        refine congrArg (fun x : pisierFiberS E δ ↦ (‖δ.op‖⁻¹ : ℝ) • δ.op x) ?_
        apply Subtype.ext
        change (vδ : PisierBSpace E) δ = (t₀ : pisierFiberB E δ)
        rw [lpSubmoduleEquiv_apply_coe_apply, lp.singleLI_apply_self (E := Sfam)]
      · intro α hα
        let xα : pisierBlockS α.block := ⟨(vδ : PisierBSpace E) α, mem_lpSubmodule_iff.mp vδ.2 α⟩
        have h0 : xα = 0 := by
          apply Subtype.ext
          change (vδ : PisierBSpace E) α = 0
          rw [lpSubmoduleEquiv_apply_coe_apply, lp.singleLI_apply_ne (E := Sfam) δ t₀ hα,
            ZeroMemClass.coe_zero]
        change (‖α.op‖⁻¹ : ℝ) • α.op xα = 0
        rw [h0, map_zero, smul_zero]
    rw [hop_single γ s₀]
    by_cases h : P.comp γ.op ≠ 0
    · let α₀ : PisierIndex E := pisierIndexComp P γ h
      let s₀' : Sfam α₀ := s₀
      let b₀' : pisierFiberB E α₀ := (s₀ : pisierFiberB E γ)
      have hsproj :
          pisierSProj P (lpSubmoduleEquiv (pisierFiberS E)
            (lp.singleLI (𝕜 := ℂ) (E := Sfam) γ s₀)) =
            ((‖P.comp γ.op‖ / ‖γ.op‖ : ℝ) : ℂ) •
              lpSubmoduleEquiv (pisierFiberS E) (lp.singleLI (𝕜 := ℂ) (E := Sfam) α₀ s₀') := by
        apply Subtype.ext
        rw [coe_pisierSProj_apply, hcoe_single, pisierBProj_singleLI_of_ne_zero P γ _ h,
          Submodule.coe_smul_of_tower]
        congr 1
        ext α
        rw [lpSubmoduleEquiv_apply_coe_apply]
        by_cases hα : α = α₀
        · subst hα
          have h1 : (lp.singleLI (𝕜 := ℂ) α₀ b₀' : PisierBSpace E) α₀ = b₀' :=
            lp.singleLI_apply_self α₀ b₀'
          have h2 : (lp.singleLI (𝕜 := ℂ) (E := Sfam) α₀ s₀' : lp Sfam 1) α₀ = s₀' :=
            lp.singleLI_apply_self (E := Sfam) α₀ s₀'
          rw [h1, h2]
        · have h1 : (lp.singleLI (𝕜 := ℂ) α₀ b₀' : PisierBSpace E) α = 0 :=
            lp.singleLI_apply_ne α₀ b₀' hα
          have h2 : (lp.singleLI (𝕜 := ℂ) (E := Sfam) α₀ s₀' : lp Sfam 1) α = 0 :=
            lp.singleLI_apply_ne (E := Sfam) α₀ s₀' hα
          rw [h1, h2, ZeroMemClass.coe_zero]
      rw [hsproj, map_smul, hop_single α₀ s₀']
      have hnorm : ‖P.comp γ.op‖ ≠ 0 := (ContinuousLinearMap.opNorm_zero_iff _).not.mpr h
      have hα₀_norm : ‖α₀.op‖ = ‖P.comp γ.op‖ := rfl
      have hα₀_val : α₀.op s₀' = P (γ.op s₀) := rfl
      rw [hα₀_norm, hα₀_val, map_smul, smul_smul, ← Complex.ofReal_mul, div_eq_mul_inv,
        mul_right_comm, mul_inv_cancel₀ hnorm, one_mul]
    · have h0 : P.comp γ.op = 0 := not_ne_iff.mp h
      have hsproj :
          pisierSProj P (lpSubmoduleEquiv (pisierFiberS E)
            (lp.singleLI (𝕜 := ℂ) (E := Sfam) γ s₀)) = 0 := by
        apply Subtype.ext
        rw [coe_pisierSProj_apply, hcoe_single, pisierBProj_singleLI_of_eq_zero P γ _ h0,
          Submodule.coe_zero]
      have hPs₀ : P (γ.op s₀) = 0 := by
        let s₀b : pisierBlockS γ.block := s₀
        have h1 := DFunLike.congr_fun h0 s₀b
        rw [ContinuousLinearMap.comp_apply, zero_apply] at h1
        exact h1
      rw [hsproj, map_zero, map_smul, hPs₀, smul_zero]
  have hs := congrArg (fun T : lp Sfam 1 →L[ℂ] E ↦ T (eqv.symm s)) hclm
  simpa [T₁, T₂, eqv] using hs

/-- Intertwining identity stated directly on `pisierBProj P`. -/
theorem pisierOp_pisierBProj [CompleteSpace E] (P : E →L[ℂ] E) (s : pisierSSubmodule E) :
    pisierOp E ⟨pisierBProj P (s : PisierBSpace E), pisierBProj_mem_pisierSSubmodule P s⟩ =
      P (pisierOp E s) :=
  pisierOp_pisierSProj P s

/-- Quotient lift $\tilde{P} : \tilde{E} \to_L[\mathbb{C}] \tilde{E}$ of $P : E \to_L[\mathbb{C}] E$
induced by $Q_P \oplus P$ on `PisierStep E`. -/
noncomputable def pisierStepProj [CompleteSpace E] (P : E →L[ℂ] E) :
    PisierStep E →L[ℂ] PisierStep E :=
  kisljakovMap (pisierSSubmodule E) (pisierOp E) (pisierBProj P) P
    (fun s ↦ ⟨pisierSProj P s, (coe_pisierSProj_apply P s).symm, (pisierOp_pisierSProj P s).symm⟩)

theorem pisierStepProj_def [CompleteSpace E] (P : E →L[ℂ] E) :
    pisierStepProj P =
      kisljakovMap (pisierSSubmodule E) (pisierOp E) (pisierBProj P) P
        (fun s ↦ ⟨pisierSProj P s, (coe_pisierSProj_apply P s).symm,
          (pisierOp_pisierSProj P s).symm⟩) := by
  rfl

theorem pisierStepProj_quot [CompleteSpace E] (P : E →L[ℂ] E) (b : PisierBSpace E) (e : E) :
    pisierStepProj P (pisierQuot E (WithLp.toLp 1 (b, e))) =
      pisierQuot E (WithLp.toLp 1 (pisierBProj P b, P e)) := by
  rw [pisierStepProj_def, pisierQuot_def, kisljakovMap_quot]

@[simp, grind =]
theorem pisierStepProj_mk [CompleteSpace E] (P : E →L[ℂ] E) (b : PisierBSpace E) (e : E) :
    pisierStepProj P (Submodule.Quotient.mk (WithLp.toLp 1 (b, e))) =
      Submodule.Quotient.mk (WithLp.toLp 1 (pisierBProj P b, P e)) := by
  rw [← pisierQuot_apply, pisierStepProj_quot, pisierQuot_apply]

@[simp, grind =]
theorem pisierStepProj_ext [CompleteSpace E] (P : E →L[ℂ] E) (b : PisierBSpace E) :
    pisierStepProj P (pisierExt E b) = pisierExt E (pisierBProj P b) := by
  rw [pisierStepProj_def, pisierExt_def, kisljakovMap_ext]

@[simp, grind =]
theorem pisierStepProj_embed [CompleteSpace E] (P : E →L[ℂ] E) (e : E) :
    pisierStepProj P (pisierEmbed E e) = pisierEmbed E (P e) := by
  rw [pisierStepProj_def, pisierEmbed_def, kisljakovMap_embed]

@[simp]
theorem pisierStepProj_zero [CompleteSpace E] : pisierStepProj (0 : E →L[ℂ] E) = 0 := by
  ext w
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective (kisljakovKernel (pisierSSubmodule E) (pisierOp E)) w
  have hz : z = WithLp.toLp 1 (z.fst, z.snd) := rfl
  rw [hz, ← pisierQuot_apply, pisierStepProj_quot, pisierBProj_zero]
  simp

@[simp]
theorem pisierStepProj_id [CompleteSpace E] :
    pisierStepProj (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ (PisierStep E) := by
  ext w
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective (kisljakovKernel (pisierSSubmodule E) (pisierOp E)) w
  have hz : z = WithLp.toLp 1 (z.fst, z.snd) := rfl
  rw [hz, ← pisierQuot_apply, pisierStepProj_quot, pisierBProj_id]
  rfl

@[simp]
theorem pisierStepProj_comp [CompleteSpace E] (P₁ P₂ : E →L[ℂ] E) :
    (pisierStepProj P₁).comp (pisierStepProj P₂) = pisierStepProj (P₁.comp P₂) := by
  ext w
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective (kisljakovKernel (pisierSSubmodule E) (pisierOp E)) w
  have hz : z = WithLp.toLp 1 (z.fst, z.snd) := rfl
  rw [ContinuousLinearMap.comp_apply, hz, ← pisierQuot_apply, pisierStepProj_quot,
    pisierStepProj_quot, pisierStepProj_quot]
  have hQ : pisierBProj P₁ (pisierBProj P₂ z.fst) = pisierBProj (P₁.comp P₂) z.fst :=
    congrArg (fun T : PisierBSpace E →L[ℂ] PisierBSpace E ↦ T z.fst) (pisierBProj_comp P₁ P₂)
  rw [hQ, ContinuousLinearMap.comp_apply]

/-- If $P$ is a bounded projection on $E$, then $\tilde{P}$ (`pisierStepProj P`) is a bounded
projection on $\tilde{E}$. -/
theorem isIdempotentElem_pisierStepProj [CompleteSpace E] {P : E →L[ℂ] E}
    (hP : IsIdempotentElem P) : IsIdempotentElem (pisierStepProj P) := by
  have hPP : P.comp P = P := by rw [← ContinuousLinearMap.mul_def]; exact hP.eq
  change (pisierStepProj P).comp (pisierStepProj P) = pisierStepProj P
  rw [pisierStepProj_comp, hPP]

/-- `pisierStepProj` preserves the operator norm: $\|\tilde{P}\| = \|P\|$. -/
@[simp]
theorem norm_pisierStepProj [CompleteSpace E] (P : E →L[ℂ] E) :
    ‖pisierStepProj P‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · rw [pisierStepProj_def]
    exact (norm_kisljakovMap_le _ _ _ _ _).trans (max_le (norm_pisierBProj_le P) le_rfl)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun e ↦ ?_
    calc
      ‖P e‖ = ‖pisierEmbed E (P e)‖ := (LinearIsometry.norm_map (pisierEmbed E) (P e)).symm
      _ = ‖pisierStepProj P (pisierEmbed E e)‖ := by rw [pisierStepProj_embed]
      _ ≤ ‖pisierStepProj P‖ * ‖pisierEmbed E e‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖pisierStepProj P‖ * ‖e‖ := by rw [LinearIsometry.norm_map]

/-- One-step projection extension theorem: every bounded projection $P$ on a Banach space $E$
extends to a bounded projection $\tilde{P}$ on $\tilde{E}$ with $\tilde{P}|_{j(E)} = j \circ P$ and
$\|\tilde{P}\| = \|P\|$. -/
theorem exists_pisierStep_proj_ext [CompleteSpace E] {P : E →L[ℂ] E}
    (hP : IsIdempotentElem P) :
    ∃ P_tilde : PisierStep E →L[ℂ] PisierStep E,
      IsIdempotentElem P_tilde ∧
      (∀ e : E, P_tilde (pisierEmbed E e) = pisierEmbed E (P e)) ∧
      ‖P_tilde‖ = ‖P‖ :=
  ⟨pisierStepProj P, isIdempotentElem_pisierStepProj hP, pisierStepProj_embed P,
    norm_pisierStepProj P⟩

end StepLift

/-! ### Part 2: Lifting Operators and Projections to $X_E$ -/

section InductiveLimitLift

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Iterated sequence of operators $P_n : E_n \to_L[\mathbb{C}] E_n$ on `PisierIter E n` defined by
$P_0 = P$ and $P_{n+1} = \widetilde{P_n}$. -/
noncomputable def pisierIterProj (P : E →L[ℂ] E) :
    ∀ n : ℕ, PisierIter E n →L[ℂ] PisierIter E n
  | 0 => P
  | n + 1 =>
    @pisierStepProj (PisierIter E n) (instNormedAddCommGroupPisierIter E n)
      (instNormedSpacePisierIter E n) (instCompleteSpacePisierIter E n)
      (pisierIterProj P n)

@[simp, grind =]
theorem pisierIterProj_zero (P : E →L[ℂ] E) : pisierIterProj P 0 = P := by rfl

theorem pisierIterProj_succ (P : E →L[ℂ] E) (n : ℕ) :
    pisierIterProj P (n + 1) =
      @pisierStepProj (PisierIter E n) (instNormedAddCommGroupPisierIter E n)
        (instNormedSpacePisierIter E n) (instCompleteSpacePisierIter E n)
        (pisierIterProj P n) := by rfl

@[simp]
theorem pisierIterProj_comp (P₁ P₂ : E →L[ℂ] E) (n : ℕ) :
    (pisierIterProj P₁ n).comp (pisierIterProj P₂ n) = pisierIterProj (P₁.comp P₂) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pisierIterProj_succ, pisierIterProj_succ, pisierIterProj_succ]
    let _ := instNormedAddCommGroupPisierIter E n
    let _ := instNormedSpacePisierIter E n
    let _ := instCompleteSpacePisierIter E n
    exact (pisierStepProj_comp (pisierIterProj P₁ n) (pisierIterProj P₂ n)).trans
      (congrArg pisierStepProj ih)

theorem isIdempotentElem_pisierIterProj {P : E →L[ℂ] E} (hP : IsIdempotentElem P) (n : ℕ) :
    IsIdempotentElem (pisierIterProj P n) := by
  have hPP : P.comp P = P := by rw [← ContinuousLinearMap.mul_def]; exact hP.eq
  change (pisierIterProj P n).comp (pisierIterProj P n) = pisierIterProj P n
  rw [pisierIterProj_comp, hPP]

@[simp, grind =]
theorem pisierIterProj_embed (P : E →L[ℂ] E) (n : ℕ) (x : PisierIter E n) :
    pisierIterProj P (n + 1) (pisierIterEmbed E n x) =
      pisierIterEmbed E n (pisierIterProj P n x) := by
  rw [pisierIterProj_succ, pisierIterEmbed_def]
  let _ := instNormedAddCommGroupPisierIter E n
  let _ := instNormedSpacePisierIter E n
  let _ := instCompleteSpacePisierIter E n
  exact pisierStepProj_embed (pisierIterProj P n) x

@[simp]
theorem norm_pisierIterProj (P : E →L[ℂ] E) (n : ℕ) :
    ‖pisierIterProj P n‖ = ‖P‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pisierIterProj_succ]
    let _ := instNormedAddCommGroupPisierIter E n
    let _ := instNormedSpacePisierIter E n
    let _ := instCompleteSpacePisierIter E n
    exact (norm_pisierStepProj (pisierIterProj P n)).trans ih

/-- Inductive-limit lift $\hat{P} : X_E \to_L[\mathbb{C}] X_E$ of $P : E \to_L[\mathbb{C}] E$ across
the tower `PisierIter E`. -/
noncomputable def pisierIndProj (P : E →L[ℂ] E) :
    PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E :=
  indLiftOp (pisierIterEmbed E) (pisierIterProj P) (pisierIterProj_embed P)
    ⟨‖P‖, norm_nonneg P, fun n ↦ (norm_pisierIterProj P n).le⟩

theorem pisierIndProj_def (P : E →L[ℂ] E) :
    pisierIndProj P =
      indLiftOp (pisierIterEmbed E) (pisierIterProj P) (pisierIterProj_embed P)
        ⟨‖P‖, norm_nonneg P, fun n ↦ (norm_pisierIterProj P n).le⟩ := by
  rfl

@[simp, grind =]
theorem pisierIndProj_toInd (P : E →L[ℂ] E) (n : ℕ) (x : PisierIter E n) :
    pisierIndProj P (pisierToInd E n x) = pisierToInd E n (pisierIterProj P n x) := by
  rw [pisierIndProj_def, pisierToInd_def, indLiftOp_indMap]

theorem pisierIndProj_toInd_zero (P : E →L[ℂ] E) (e : E) :
    pisierIndProj P (pisierToInd E 0 e) = pisierToInd E 0 (P e) :=
  pisierIndProj_toInd P 0 e

@[simp]
theorem pisierIndProj_comp (P₁ P₂ : E →L[ℂ] E) :
    (pisierIndProj P₁).comp (pisierIndProj P₂) = pisierIndProj (P₁.comp P₂) := by
  rw [pisierIndProj_def (P₁.comp P₂)]
  refine eq_indLiftOp_of_indMap fun n x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← pisierToInd_def, pisierIndProj_toInd,
    pisierIndProj_toInd, ← pisierIterProj_comp, ContinuousLinearMap.comp_apply]

/-- If $P$ is a bounded projection on $E$, then $\hat{P}$ (`pisierIndProj P`) is a bounded
projection on $X_E$. -/
theorem isIdempotentElem_pisierIndProj {P : E →L[ℂ] E} (hP : IsIdempotentElem P) :
    IsIdempotentElem (pisierIndProj P) := by
  have hPP : P.comp P = P := by rw [← ContinuousLinearMap.mul_def]; exact hP.eq
  change (pisierIndProj P).comp (pisierIndProj P) = pisierIndProj P
  rw [pisierIndProj_comp, hPP]

/-- `pisierIndProj` preserves the operator norm: $\|\hat{P}\| = \|P\|$. -/
@[simp]
theorem norm_pisierIndProj (P : E →L[ℂ] E) :
    ‖pisierIndProj P‖ = ‖P‖ := by
  rw [pisierIndProj_def]
  exact norm_indLiftOp_eq_zero_level (pisierIterEmbed E) (pisierIterProj P)
    (pisierIterProj_embed P) _ (norm_pisierIterProj P)

/-- Inductive-limit projection lifting theorem: every bounded projection $P$ on $E$ lifts to a
bounded projection $\hat{P}$ on $X_E$ with $\|\hat{P}\| = \|P\|$ intertwining every canonical stage
isometry $i_n : E_n \to X_E$ with $P_n$. -/
theorem exists_pisierInd_proj_lift {P : E →L[ℂ] E} (hP : IsIdempotentElem P) :
    ∃ P_hat : PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E,
      IsIdempotentElem P_hat ∧
      ‖P_hat‖ = ‖P‖ ∧
      (∀ (n : ℕ) (x : PisierIter E n),
        P_hat (pisierToInd E n x) = pisierToInd E n (pisierIterProj P n x)) ∧
      (∀ e : E, P_hat (pisierToInd E 0 e) = pisierToInd E 0 (P e)) :=
  ⟨pisierIndProj P, isIdempotentElem_pisierIndProj hP, norm_pisierIndProj P,
    pisierIndProj_toInd P, pisierIndProj_toInd_zero P⟩

end InductiveLimitLift

/-! ### Part 3: Lifting Increasing Sequences of Projections -/

section SequenceLift

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Canonical unit-norm rank-1 operator in block $1$ ($S_2 = H^1(\mathbb{T})$) sending the $0$-th
Fourier mode to `((‖e‖⁻¹ : ℝ) : ℂ) • e` for any nonzero `e : E`. -/
private noncomputable def rankOneBlock1Op (e : E) : pisierBlockS 1 →L[ℂ] E :=
  ((circleFourierCLM 0).comp pisierS2.subtypeL).smulRight (((‖e‖⁻¹ : ℝ) : ℂ) • e)

private theorem rankOneBlock1Op_fourierZero (e : E) :
    rankOneBlock1Op e (fourierModeInS2 0 : pisierBlockS 1) = ((‖e‖⁻¹ : ℝ) : ℂ) • e := by
  change (circleFourierCLM 0 (fourierModeInS2 0 : pisierB2)) • (((‖e‖⁻¹ : ℝ) : ℂ) • e) =
    ((‖e‖⁻¹ : ℝ) : ℂ) • e
  rw [circleFourierCLM_fourierModeInS2]
  simp

private theorem norm_rankOneBlock1Op {e : E} (he : e ≠ 0) :
    ‖rankOneBlock1Op e‖ = 1 := by
  have he_norm : ‖((‖e‖⁻¹ : ℝ) : ℂ) • e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  let s₀ : pisierBlockS 1 := fourierModeInS2 0
  have hs₀_norm : ‖s₀‖ = 1 := norm_fourierModeInS2 0
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
    let s2 : pisierS2 := s
    change ‖(circleFourierCLM 0 (s2 : pisierB2)) • (((‖e‖⁻¹ : ℝ) : ℂ) • e)‖ ≤ 1 * ‖s‖
    rw [norm_smul, he_norm, mul_one, one_mul]
    calc
      ‖circleFourierCLM 0 (s2 : pisierB2)‖
        ≤ ‖circleFourierCLM 0‖ * ‖(s2 : pisierB2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(s2 : pisierB2)‖ :=
          mul_le_mul_of_nonneg_right (norm_circleFourierCLM_le 0) (norm_nonneg _)
      _ = ‖s‖ := one_mul _
  · calc
      (1 : ℝ) = ‖((‖e‖⁻¹ : ℝ) : ℂ) • e‖ := he_norm.symm
      _ = ‖rankOneBlock1Op e s₀‖ := (congrArg Norm.norm (rankOneBlock1Op_fourierZero e)).symm
      _ ≤ ‖rankOneBlock1Op e‖ * ‖s₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖rankOneBlock1Op e‖ := by rw [hs₀_norm, mul_one]

private theorem finiteDimensional_range_rankOneBlock1Op (e : E) :
    FiniteDimensional ℂ (LinearMap.range (rankOneBlock1Op e : pisierBlockS 1 →ₗ[ℂ] E)) := by
  let u : E := ((‖e‖⁻¹ : ℝ) : ℂ) • e
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({u} : Set E)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton u)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ({u} : Set E)) ?_
  rintro _ ⟨s, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))

private noncomputable abbrev rankOnePisierIndex {e : E} (he : e ≠ 0) : PisierIndex E :=
  ⟨1, ⟨rankOneBlock1Op e,
    fun h0 ↦ by
      let s₀ : pisierBlockS 1 := fourierModeInS2 0
      have hval := DFunLike.congr_fun h0 s₀
      have hval' : ((‖e‖⁻¹ : ℝ) : ℂ) • e = 0 :=
        (rankOneBlock1Op_fourierZero e).symm.trans (by simpa only [zero_apply] using hval)
      exact smul_ne_zero
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr he))) he hval',
    finiteDimensional_range_rankOneBlock1Op e⟩⟩

/-- Lifting an increasing sequence of projections $\{P_k\}$ on $E$ to $B(E)$ via `pisierBProj`
yields an increasing sequence of projections $\{Q_{P_k}\}$. -/
theorem isIncreasingProjSeq_pisierBProj {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P) :
    ContinuousLinearMap.IsIncreasingProjSeq (fun k ↦ pisierBProj (P k)) := by
  rw [ContinuousLinearMap.isIncreasingProjSeq_iff]
  refine ⟨fun k ↦ isIdempotentElem_pisierBProj (hinc.isIdempotentElem k), fun k l ↦ ?_, ?_⟩
  · rw [pisierBProj_comp, hinc.comp_eq_min]
  · intro k l hQ
    by_contra hne
    wlog hkl : k < l generalizing k l
    · exact this hQ.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hkl) (Ne.symm hne))
    have hPne : P l ≠ P k := hinc.ne_of_ne hkl.ne'
    have hex : ∃ y : E, P l y ≠ P k y := by
      by_contra hall
      push Not at hall
      exact hPne (ContinuousLinearMap.ext hall)
    obtain ⟨y, hy⟩ := hex
    let v : E := P l y - P k y
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hy
    have hPl_v : P l v = v := by
      dsimp only [v]
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        hinc.comp_eq_min, hinc.comp_eq_min, min_self, min_eq_right hkl.le]
    have hPk_v : P k v = 0 := by
      dsimp only [v]
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        hinc.comp_eq_min, hinc.comp_eq_min, min_self, min_eq_left hkl.le, sub_self]
    let α : PisierIndex E := rankOnePisierIndex hv_ne
    let s₀ : pisierBlockS α.block := fourierModeInS2 0
    let b₀ : pisierFiberB E α := negOneMode
    have hb₀_norm : ‖b₀‖ = 1 := norm_negOneMode
    have hc_ne : ((‖v‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne))
    have hPl_op : ((P l).comp α.op) s₀ = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
      change P l (rankOneBlock1Op v (fourierModeInS2 0 : pisierBlockS 1)) = ((‖v‖⁻¹ : ℝ) : ℂ) • v
      rw [rankOneBlock1Op_fourierZero, map_smul, hPl_v]
    have hl_ne : (P l).comp α.op ≠ 0 := fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 s₀
      rw [hPl_op, zero_apply] at h1
      exact smul_ne_zero hc_ne hv_ne h1
    have hk_eq : (P k).comp α.op = 0 := by
      ext s
      let s2 : pisierS2 := s
      change P k ((circleFourierCLM 0 (s2 : pisierB2)) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)) = 0
      rw [map_smul, map_smul, hPk_v, smul_zero, smul_zero]
    let x : PisierBSpace E := lp.singleLI (𝕜 := ℂ) α b₀
    have hQx := congrArg (fun T : PisierBSpace E →L[ℂ] PisierBSpace E ↦ T x) hQ
    dsimp only [x] at hQx
    rw [pisierBProj_singleLI_of_eq_zero (P k) α b₀ hk_eq,
      pisierBProj_singleLI_of_ne_zero (P l) α b₀ hl_ne] at hQx
    have hnorm := congrArg Norm.norm hQx.symm
    let b₀' : pisierFiberB E (pisierIndexComp (P l) α hl_ne) := b₀
    have hsingle_norm : ‖lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E)
        (pisierIndexComp (P l) α hl_ne) b₀'‖ = 1 := by
      rw [LinearIsometry.norm_map]
      exact hb₀_norm
    rw [norm_smul, norm_zero] at hnorm
    change ‖((‖(P l).comp α.op‖ / ‖α.op‖ : ℝ) : ℂ)‖ *
        ‖lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E)
          (pisierIndexComp (P l) α hl_ne) b₀'‖ = 0 at hnorm
    rw [hsingle_norm, mul_one, Complex.norm_real] at hnorm
    have hpos_op : 0 < ‖(P l).comp α.op‖ := by
      have h1 : 0 < ‖((P l).comp α.op) s₀‖ := by
        rw [hPl_op]
        exact norm_pos_iff.mpr (smul_ne_zero hc_ne hv_ne)
      exact lt_of_lt_of_le h1
        ((ContinuousLinearMap.le_opNorm _ s₀).trans_eq
          (by
            have hs₀ : ‖s₀‖ = 1 := norm_fourierModeInS2 0
            rw [hs₀, mul_one]))
    exact div_ne_zero hpos_op.ne' α.norm_ne_zero (norm_eq_zero.mp hnorm)

variable [CompleteSpace E]

/-- Lifting an increasing sequence of projections $\{P_k\}$ on $E$ to $\tilde{E}$ via
`pisierStepProj` yields an increasing sequence of projections $\{\tilde{P}_k\}$. -/
theorem isIncreasingProjSeq_pisierStepProj {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P) :
    ContinuousLinearMap.IsIncreasingProjSeq (fun k ↦ pisierStepProj (P k)) := by
  rw [ContinuousLinearMap.isIncreasingProjSeq_iff]
  refine ⟨fun k ↦ isIdempotentElem_pisierStepProj (hinc.isIdempotentElem k), fun k l ↦ ?_, ?_⟩
  · rw [pisierStepProj_comp, hinc.comp_eq_min]
  · intro k l h
    refine hinc.injective (ContinuousLinearMap.ext fun e ↦ (pisierEmbed E).injective ?_)
    have he := congrArg (fun T : PisierStep E →L[ℂ] PisierStep E ↦ T (pisierEmbed E e)) h
    simpa only [pisierStepProj_embed] using he

/-- Uniform norm boundedness of `pisierStepProj (P k)` from uniform norm boundedness of `P k`. -/
theorem bddAbove_norm_pisierStepProj {P : ℕ → E →L[ℂ] E}
    (hbdd : BddAbove (Set.range fun k ↦ ‖P k‖)) :
    BddAbove (Set.range fun k ↦ ‖pisierStepProj (P k)‖) := by
  simpa only [norm_pisierStepProj] using hbdd

/-- Preservation of the supremum norm: $\sup_k \|\tilde{P}_k\| = \sup_k \|P_k\|$. -/
theorem ciSup_norm_pisierStepProj (P : ℕ → E →L[ℂ] E) :
    (⨆ k, ‖pisierStepProj (P k)‖) = ⨆ k, ‖P k‖ := by
  simp only [norm_pisierStepProj]

/-- Sequence-lifting theorem on $\tilde{E}$: any uniformly bounded increasing sequence of
projections $\{P_k\}$ on $E$ lifts to a uniformly bounded increasing sequence of projections
$\{\tilde{P}_k\}$ on $\tilde{E}$ with $\sup_k \|\tilde{P}_k\| = \sup_k \|P_k\|$ and
$\tilde{P}_k|_{j(E)} = j \circ P_k$. -/
theorem exists_lift_increasingProjSeq_pisierStep {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun k ↦ ‖P k‖)) :
    ∃ P_tilde : ℕ → PisierStep E →L[ℂ] PisierStep E,
      ContinuousLinearMap.IsIncreasingProjSeq P_tilde ∧
      BddAbove (Set.range fun k ↦ ‖P_tilde k‖) ∧
      (⨆ k, ‖P_tilde k‖) = (⨆ k, ‖P k‖) ∧
      (∀ (k : ℕ) (e : E), P_tilde k (pisierEmbed E e) = pisierEmbed E (P k e)) :=
  ⟨fun k ↦ pisierStepProj (P k), isIncreasingProjSeq_pisierStepProj hinc,
    bddAbove_norm_pisierStepProj hbdd, ciSup_norm_pisierStepProj P,
    fun k e ↦ pisierStepProj_embed (P k) e⟩

/-- Lifting an increasing sequence of projections $\{P_k\}$ on $E$ to $X_E$ via `pisierIndProj`
yields an increasing sequence of projections $\{\hat{P}_k\}$. -/
theorem isIncreasingProjSeq_pisierIndProj {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P) :
    ContinuousLinearMap.IsIncreasingProjSeq (fun k ↦ pisierIndProj (P k)) := by
  rw [ContinuousLinearMap.isIncreasingProjSeq_iff]
  refine ⟨fun k ↦ isIdempotentElem_pisierIndProj (hinc.isIdempotentElem k), fun k l ↦ ?_, ?_⟩
  · rw [pisierIndProj_comp, hinc.comp_eq_min]
  · intro k l h
    have h0 : pisierIterProj (P k) 0 = pisierIterProj (P l) 0 := by
      ext x
      apply (pisierToInd E 0).injective
      have hx := DFunLike.congr_fun h (pisierToInd E 0 x)
      dsimp only at hx
      rwa [pisierIndProj_toInd, pisierIndProj_toInd] at hx
    exact hinc.injective h0

/-- Uniform norm boundedness of `pisierIndProj (P k)` from uniform norm boundedness of `P k`. -/
theorem bddAbove_norm_pisierIndProj {P : ℕ → E →L[ℂ] E}
    (hbdd : BddAbove (Set.range fun k ↦ ‖P k‖)) :
    BddAbove (Set.range fun k ↦ ‖pisierIndProj (P k)‖) := by
  simpa only [norm_pisierIndProj] using hbdd

/-- Preservation of the supremum norm on $X_E$: $\sup_k \|\hat{P}_k\| = \sup_k \|P_k\|$. -/
theorem ciSup_norm_pisierIndProj (P : ℕ → E →L[ℂ] E) :
    (⨆ k, ‖pisierIndProj (P k)‖) = ⨆ k, ‖P k‖ := by
  simp only [norm_pisierIndProj]

/-- Sequence-lifting theorem on $X_E$: any uniformly bounded increasing sequence of projections
$\{P_k\}$ on $E$ lifts to a uniformly bounded increasing sequence of projections $\{\hat{P}_k\}$ on
$X_E$ with $\sup_k \|\hat{P}_k\| = \sup_k \|P_k\|$. -/
theorem exists_lift_increasingProjSeq_pisierInd {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun k ↦ ‖P k‖)) :
    ∃ P_hat : ℕ → PisierInductiveLimit E →L[ℂ] PisierInductiveLimit E,
      ContinuousLinearMap.IsIncreasingProjSeq P_hat ∧
      BddAbove (Set.range fun k ↦ ‖P_hat k‖) ∧
      (⨆ k, ‖P_hat k‖) = (⨆ k, ‖P k‖) ∧
      (∀ (k n : ℕ) (x : PisierIter E n),
        P_hat k (pisierToInd E n x) = pisierToInd E n (pisierIterProj (P k) n x)) :=
  ⟨fun k ↦ pisierIndProj (P k), isIncreasingProjSeq_pisierIndProj hinc,
    bddAbove_norm_pisierIndProj hbdd, ciSup_norm_pisierIndProj P,
    fun k n x ↦ pisierIndProj_toInd (P k) n x⟩

end SequenceLift

/-! ### Part 4: Failure of Strong Operator Topology Convergence of $\tilde{P}_k$ on $\tilde{E}$ -/

section SOTDivergence

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Lower bound on `‖pisierExt E y‖` from the quotient distance of a single coordinate `y α` to
`pisierFiberS E α`. -/
private theorem le_norm_pisierExt_of_forall_sub_mem (y : PisierBSpace E) (α : PisierIndex E)
    {c : ℝ} (hc : ∀ sα : pisierFiberS E α, c ≤ ‖y α - (sα : pisierFiberB E α)‖) :
    c ≤ ‖pisierExt E y‖ := by
  rw [pisierExt_apply, pisierQuot_apply]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨w, hw, hnorm⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk (WithLp.toLp 1 (y, 0)) : PisierStep E) hε
  obtain ⟨s, hs⟩ := mem_kisljakovKernel_iff.mp
    ((Submodule.Quotient.eq (kisljakovKernel (pisierSSubmodule E) (pisierOp E))).mp hw)
  have hfst : (s : PisierBSpace E) = w.fst - y := by simpa using congrArg WithLp.fst hs
  have hwfst : w.fst = y + (s : PisierBSpace E) := by
    calc
      w.fst = y + (w.fst - y) := by abel
      _ = y + (s : PisierBSpace E) := by rw [← hfst]
  let sα : pisierFiberS E α := ⟨-(s : PisierBSpace E) α,
    (pisierFiberS E α).neg_mem (mem_lpSubmodule_iff.mp s.2 α)⟩
  have hcoord : y α - (sα : pisierFiberB E α) = w.fst α := by
    rw [hwfst]
    change y α - -(s : PisierBSpace E) α = y α + (s : PisierBSpace E) α
    abel
  have hlp : ‖w.fst α‖ ≤ ‖w.fst‖ := lp.norm_apply_le_norm (by simp) w.fst α
  calc
    c ≤ ‖y α - (sα : pisierFiberB E α)‖ := hc sα
    _ = ‖w.fst α‖ := by rw [hcoord]
    _ ≤ ‖w.fst‖ := hlp
    _ ≤ ‖w.fst‖ + ‖w.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
    _ = ‖w‖ := (norm_withLp_one w).symm
    _ < ‖(Submodule.Quotient.mk (WithLp.toLp 1 (y, 0)) : PisierStep E)‖ + ε := hnorm

/-- Given any increasing sequence of projections $\{P_k\}$ on $E$ (even without assuming uniform
norm boundedness), there exists a vector $z \in \tilde{E}$ along which $\{\tilde{P}_k z\}$ fails to
converge in norm. -/
theorem exists_not_tendsto_pisierStepProj {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P) :
    ∃ z : PisierStep E, ¬ ∃ w : PisierStep E,
      Filter.Tendsto (fun k ↦ pisierStepProj (P k) z) Filter.atTop (nhds w) := by
  have hex_diff : ∀ k : ℕ, ∃ y : E, P (k + 1) y ≠ P k y := fun k ↦ by
    by_contra hall
    push Not at hall
    exact hinc.ne_of_ne (Nat.succ_ne_self k) (ContinuousLinearMap.ext hall)
  choose y hy using hex_diff
  let v : ℕ → E := fun k ↦ P (k + 1) (y k) - P k (y k)
  have hv_ne : ∀ k : ℕ, v k ≠ 0 := fun k ↦ sub_ne_zero.mpr (hy k)
  let eSeq : ℕ → E := fun k ↦ ((‖v k‖⁻¹ : ℝ) : ℂ) • v k
  have heSeq_norm : ∀ k : ℕ, ‖eSeq k‖ = 1 := fun k ↦ by
    dsimp only [eSeq]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne k))]
  have hP_succ_v : ∀ k : ℕ, P (k + 1) (v k) = v k := fun k ↦ by
    dsimp only [v]
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      hinc.comp_eq_min, hinc.comp_eq_min, min_self, min_eq_right (Nat.le_succ k)]
  have hP_self_v : ∀ k : ℕ, P k (v k) = 0 := fun k ↦ by
    dsimp only [v]
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      hinc.comp_eq_min, hinc.comp_eq_min, min_self, min_eq_left (Nat.le_succ k), sub_self]
  have hP_eSeq : ∀ n k : ℕ, P n (eSeq k) = if k < n then eSeq k else 0 := fun n k ↦ by
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceIte]
      have hle : k + 1 ≤ n := hkn
      have hsucc : P (k + 1) (eSeq k) = eSeq k := by
        dsimp only [eSeq]; rw [map_smul, hP_succ_v]
      calc
        P n (eSeq k) = P n (P (k + 1) (eSeq k)) := by rw [hsucc]
        _ = ((P n).comp (P (k + 1))) (eSeq k) := rfl
        _ = P (min n (k + 1)) (eSeq k) := by rw [hinc.comp_eq_min]
        _ = eSeq k := by rw [min_eq_right hle, hsucc]
    · simp only [hkn, ↓reduceIte]
      have hle : n ≤ k := not_lt.mp hkn
      have hself : P k (eSeq k) = 0 := by
        dsimp only [eSeq]; rw [map_smul, hP_self_v, smul_zero]
      calc
        P n (eSeq k) = P (min n k) (eSeq k) := by rw [min_eq_left hle]
        _ = ((P n).comp (P k)) (eSeq k) := by rw [hinc.comp_eq_min]
        _ = P n (P k (eSeq k)) := rfl
        _ = 0 := by rw [hself, map_zero]
  let term : ℕ → E := fun k ↦ (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) • eSeq k
  have hterm_norm : ∀ k : ℕ, ‖term k‖ = (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [term]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), heSeq_norm, mul_one]
  have hterm_sum : Summable term := by
    refine Summable.of_norm ?_
    simp_rw [hterm_norm, pow_succ']
    exact summable_geometric_two.mul_left (1 / 2)
  let e : E := ∑' k : ℕ, term k
  have hP_e : ∀ n : ℕ, P n e = ∑ k ∈ Finset.range n, term k := fun n ↦ by
    dsimp only [e]
    rw [(P n).map_tsum hterm_sum, tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      dsimp only [term]
      rw [map_smul, hP_eSeq n k]
      simp [hkn]
    · intro k hk
      have hkn : ¬ k < n := by simpa using hk
      dsimp only [term]
      rw [map_smul, hP_eSeq n k]
      simp [hkn]
  have htendsto_Pe : Tendsto (fun n ↦ P n e) atTop (𝓝 e) := by
    simp_rw [hP_e]
    exact hterm_sum.hasSum.tendsto_sum_nat
  have hP1_norm : ‖P 1 e‖ = 1 / 2 := by
    rw [hP_e 1, Finset.sum_range_one, hterm_norm 0, pow_one]
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have h1 := hP1_norm
    rw [h0, map_zero, norm_zero] at h1
    norm_num at h1
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have hPe_ne_of_lt : ∀ {k l : ℕ}, k < l → P l e ≠ P k e := fun {k l} hkl hEq ↦ by
    have hstep : P (k + 1) e = P k e := by
      calc
        P (k + 1) e = P (min (k + 1) l) e := by rw [min_eq_left hkl]
        _ = ((P (k + 1)).comp (P l)) e := by rw [hinc.comp_eq_min]
        _ = P (k + 1) (P l e) := rfl
        _ = P (k + 1) (P k e) := by rw [hEq]
        _ = ((P (k + 1)).comp (P k)) e := rfl
        _ = P (min (k + 1) k) e := by rw [hinc.comp_eq_min]
        _ = P k e := by rw [min_eq_right (Nat.le_succ k)]
    have hdiff : term k = 0 := by
      have hsum := Finset.sum_range_succ term k
      rw [← hP_e (k + 1), ← hP_e k, hstep] at hsum
      calc
        term k = (P k e + term k) - P k e := by abel
        _ = P k e - P k e := by rw [← hsum]
        _ = 0 := sub_self _
    have hn := hterm_norm k
    rw [hdiff, norm_zero] at hn
    exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)).ne' hn.symm
  have hPe_ne : ∀ {k l : ℕ}, k ≠ l → P l e ≠ P k e := fun {k l} hne ↦ by
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact hPe_ne_of_lt hkl
    · exact absurd rfl hne
    · exact Ne.symm (hPe_ne_of_lt hlk)
  have hPe_ne_zero : ∀ {l : ℕ}, 1 ≤ l → P l e ≠ 0 := fun {l} hl h0 ↦ by
    have h1 : P 1 e = 0 := by
      calc
        P 1 e = P (min 1 l) e := by rw [min_eq_left hl]
        _ = ((P 1).comp (P l)) e := by rw [hinc.comp_eq_min]
        _ = P 1 (P l e) := rfl
        _ = 0 := by rw [h0, map_zero]
    rw [h1, norm_zero] at hP1_norm
    norm_num at hP1_norm
  let γ : PisierIndex E := rankOnePisierIndex he_ne
  let s₀ : pisierBlockS γ.block := fourierModeInS2 0
  let b₀ : pisierFiberB E γ := negOneMode
  have hs₀_norm : ‖s₀‖ = 1 := norm_fourierModeInS2 0
  have hγ_norm : ‖γ.op‖ = 1 := norm_rankOneBlock1Op he_ne
  have hc_e_ne : ((‖e‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero he_pos.ne')
  have hPγ_s0 : ∀ n : ℕ, ((P n).comp γ.op) s₀ = ((‖e‖⁻¹ : ℝ) : ℂ) • P n e := fun n ↦ by
    change P n (rankOneBlock1Op e (fourierModeInS2 0 : pisierBlockS 1)) =
      ((‖e‖⁻¹ : ℝ) : ℂ) • P n e
    rw [rankOneBlock1Op_fourierZero, map_smul]
  have hPγ_ne : ∀ {k l : ℕ}, k ≠ l → (P l).comp γ.op ≠ (P k).comp γ.op := fun {k l} hne hEq ↦ by
    have hs0 := DFunLike.congr_fun hEq s₀
    rw [hPγ_s0 l, hPγ_s0 k] at hs0
    have hmul := congrArg (fun w : E ↦ (‖e‖ : ℂ) • w) hs0
    simp only [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ he_pos.ne',
      Complex.ofReal_one, one_smul] at hmul
    exact hPe_ne hne hmul
  have hPγ_pos : ∀ {l : ℕ}, 1 ≤ l → 0 < ‖(P l).comp γ.op‖ := fun {l} hl ↦ by
    have h1 : 0 < ‖((P l).comp γ.op) s₀‖ := by
      rw [hPγ_s0 l]
      exact norm_pos_iff.mpr (smul_ne_zero hc_e_ne (hPe_ne_zero hl))
    exact lt_of_lt_of_le h1
      ((ContinuousLinearMap.le_opNorm _ s₀).trans_eq (by rw [hs₀_norm, mul_one]))
  have hPγ_ne_zero : ∀ {l : ℕ}, 1 ≤ l → (P l).comp γ.op ≠ 0 := fun {l} hl h0 ↦ by
    have hs0 := DFunLike.congr_fun h0 s₀
    rw [hPγ_s0 l, zero_apply] at hs0
    exact smul_ne_zero hc_e_ne (hPe_ne_zero hl) hs0
  let x : PisierBSpace E := lp.singleLI (𝕜 := ℂ) γ b₀
  let z : PisierStep E := pisierExt E x
  refine ⟨z, ?_⟩
  rintro ⟨w, hw⟩
  have hbound : ∀ {k l : ℕ}, k ≠ l → 1 ≤ l →
      ‖(P l).comp γ.op‖ ≤ ‖pisierStepProj (P l) z - pisierStepProj (P k) z‖ := by
    intro k l hne hl
    have hl_ne : (P l).comp γ.op ≠ 0 := hPγ_ne_zero hl
    let α_l : PisierIndex E := pisierIndexComp (P l) γ hl_ne
    have hstep_eq :
        pisierStepProj (P l) z - pisierStepProj (P k) z =
          pisierExt E (pisierBProj (P l) x - pisierBProj (P k) x) := by
      dsimp only [z]
      rw [pisierStepProj_ext, pisierStepProj_ext, ← map_sub]
    rw [hstep_eq]
    refine le_norm_pisierExt_of_forall_sub_mem (pisierBProj (P l) x - pisierBProj (P k) x) α_l
      fun sα ↦ ?_
    let b₀' : pisierFiberB E α_l := b₀
    have hQl_coord : (pisierBProj (P l) x) α_l =
        ((‖(P l).comp γ.op‖ : ℝ) : ℂ) • b₀' := by
      have h1 := pisierBProj_singleLI_apply_comp (P l) γ b₀ hl_ne
      rw [hγ_norm, div_one] at h1
      exact h1
    have hQk_coord : (pisierBProj (P k) x) α_l = 0 :=
      pisierBProj_singleLI_apply_of_ne (P k) γ α_l b₀ fun hk_ne hEq_idx ↦
        hPγ_ne hne (by
          have hop : α_l.2 = (pisierIndexComp (P k) γ hk_ne).2 :=
            eq_of_heq (Sigma.mk.inj_iff.mp hEq_idx).2
          exact congrArg Subtype.val hop)
    have hsub_coord :
        (pisierBProj (P l) x - pisierBProj (P k) x) α_l =
          ((‖(P l).comp γ.op‖ : ℝ) : ℂ) • b₀' := by
      change (pisierBProj (P l) x) α_l - (pisierBProj (P k) x) α_l = _
      rw [hQl_coord, hQk_coord, sub_zero]
    rw [hsub_coord]
    have hrl_pos : 0 < ‖(P l).comp γ.op‖ := hPγ_pos hl
    let rl : ℝ := ‖(P l).comp γ.op‖
    let sα2 : pisierS2 := sα
    let tα : pisierS2 := ((rl⁻¹ : ℝ) : ℂ) • sα2
    have hfactor :
        ((rl : ℝ) : ℂ) • negOneMode - (sα2 : pisierB2) =
          ((rl : ℝ) : ℂ) • (negOneMode - (tα : pisierB2)) := by
      rw [smul_sub]
      congr 1
      change (sα2 : pisierB2) = ((rl : ℝ) : ℂ) • (((rl⁻¹ : ℝ) : ℂ) • (sα2 : pisierB2))
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hrl_pos.ne', Complex.ofReal_one,
        one_smul]
    have hgoal_eq :
        ‖((rl : ℝ) : ℂ) • b₀' - (sα : pisierFiberB E α_l)‖ =
          ‖((rl : ℝ) : ℂ) • negOneMode - (sα2 : pisierB2)‖ := rfl
    rw [hgoal_eq, hfactor, norm_smul, Complex.norm_real, Real.norm_of_nonneg hrl_pos.le]
    calc
      rl = rl * 1 := (mul_one rl).symm
      _ ≤ rl * ‖negOneMode - (tα : pisierB2)‖ :=
          mul_le_mul_of_nonneg_left (one_le_norm_negOneMode_sub_pisierS2 tα) hrl_pos.le
  have hev_norm : ∀ᶠ n in atTop, ‖e‖ / 2 < ‖P n e‖ :=
    htendsto_Pe.norm.eventually (Ioi_mem_nhds (half_lt_self he_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_norm
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (1 / 2) (by norm_num)
  let k : ℕ := max M (max 1 N)
  let l : ℕ := k + 1
  have hkM : M ≤ k := le_max_left _ _
  have hlM : M ≤ l := hkM.trans (Nat.le_succ k)
  have hl1 : 1 ≤ l := ((le_max_left 1 N).trans (le_max_right M _)).trans (Nat.le_succ k)
  have hlN : N ≤ l := ((le_max_right 1 N).trans (le_max_right M _)).trans (Nat.le_succ k)
  have hdist_lt : ‖pisierStepProj (P l) z - pisierStepProj (P k) z‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hM l hlM k hkM
  have hPl_ge : 1 / 2 ≤ ‖(P l).comp γ.op‖ := by
    have hPe_gt : ‖e‖ / 2 < ‖P l e‖ := hN l hlN
    calc
      (1 / 2 : ℝ) = ‖e‖⁻¹ * (‖e‖ / 2) := by field_simp [he_pos.ne']
      _ ≤ ‖e‖⁻¹ * ‖P l e‖ := mul_le_mul_of_nonneg_left hPe_gt.le (inv_nonneg.mpr he_pos.le)
      _ = ‖((‖e‖⁻¹ : ℝ) : ℂ) • P l e‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le)]
      _ = ‖((P l).comp γ.op) s₀‖ := by rw [hPγ_s0 l]
      _ ≤ ‖(P l).comp γ.op‖ * ‖s₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(P l).comp γ.op‖ := by rw [hs₀_norm, mul_one]
  exact lt_irrefl (1 / 2 : ℝ)
    ((hPl_ge.trans (hbound (Nat.ne_of_lt (Nat.lt_succ_self k)) hl1)).trans_lt hdist_lt)

/-- For any increasing sequence of projections $\{P_k\}$ on $E$, the lifted sequence
$\{\tilde{P}_k\}$ on $\tilde{E}$ does not converge in the strong operator topology to any
continuous linear operator. -/
theorem not_exists_sot_limit_pisierStepProj {P : ℕ → E →L[ℂ] E}
    (hinc : ContinuousLinearMap.IsIncreasingProjSeq P) :
    ¬ ∃ L : PisierStep E →L[ℂ] PisierStep E, ∀ z : PisierStep E,
      Filter.Tendsto (fun k ↦ pisierStepProj (P k) z) Filter.atTop (nhds (L z)) := by
  rintro ⟨L, hL⟩
  obtain ⟨z, hz⟩ := exists_not_tendsto_pisierStepProj hinc
  exact hz ⟨L z, hL z⟩

end SOTDivergence

end Papers.arxiv_2208_08633
