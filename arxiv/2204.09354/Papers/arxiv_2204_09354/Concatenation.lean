module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.DisjointUnion
public import Papers.arxiv_2204_09354.FellerBoundary

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Concatenation of `N` Feller Processes via Exit Laws

Formalizes Sections 5.3–5.8 (, `konkusarchiv.tex`, ll. 653–843) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`, under standard Lean axioms:

1. **Consistency system & concatenated resolvent (Lemma 5.1 , `\eqref{concb}`,
   `\eqref{bttd:1}`)**: `concatConsistencyOp`, strict contraction `‖N_λ‖ < 1`
   (`norm_concatConsistencyOp_lt_one`), Neumann inverse `concatConsistencyInv`, unique nonnegative
   solution (`existsUnique_concatConsistency`), `concatRHS`, `concatCoeff`, `concatResolvent`, and
   self-consistency `integral_concatResolvent_eq_concatCoeff`.
2. **Main concatenation theorem (Lemma 5.2 , Lemma 5.3 ,
   Theorem 5.4 )**: `sub_smul_concatCoeff_eq`, `smul_concatCoeff_one_le`,
   `smul_concatCoeff_one_eq_one_of_prob`, `isFellerResolvent_concatResolvent`,
   `isConservative_concatResolvent_of_prob`, and `isFellerResolvent_concatResolvent_of_boundary`.
3. **Necessity of exit laws (Section 5.8 , `\eqref{claimik}`)**:
   `must_be_exit_law_of_concatResolvent` and non-exit-law counterexample
   `exists_nonExitLaw_concatResolvent_not_pseudoresolvent`.

## Source correspondence

* Lemma 5.1, , `\eqref{mapka}` (ll. 688–706): `concatConsistencyOp`,
  `norm_concatConsistencyOp_lt_one`, `concatConsistencyInv`, `existsUnique_concatConsistency`.
* Section 5.5, , `\eqref{concb}`, `\eqref{bttd:1}` (ll. 707–726): `concatRHS`,
  `concatCoeff`, `concatResolvent`, `integral_concatResolvent_eq_concatCoeff`.
* Lemma 5.2,  (ll. 731–752): `sub_smul_concatCoeff_eq`,
  `sub_smul_integral_concatResolvent_eq`.
* Lemma 5.3,  (ll. 755–781): `smul_concatCoeff_one_le`,
  `smul_concatCoeff_one_eq_one_of_prob`.
* Theorem 5.4,  (ll. 786–812): `isFellerResolvent_concatResolvent`,
  `isConservative_concatResolvent_of_prob`, `isFellerResolvent_concatResolvent_of_boundary`.
* Section 5.8, , `\eqref{claimik}` (ll. 818–843):
  `must_be_exit_law_of_concatResolvent`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

private lemma sum_sigmaExtend_eq_lifetimeExitLaw {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)) (lam : ℝ)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    ∑ b : Σ i : ι, Fin (κ i), sigmaExtend S b.1 (ℓ b.1 b.2 lam) =
      lifetimeExitLaw (disjointUnionResolvent R) lam := by
  rw [Fintype.sum_sigma]
  have hcomp : ∀ i : ι, ∑ j : Fin (κ i), sigmaExtend S i (ℓ i j lam) =
      sigmaExtend S i (lifetimeExitLaw (R i) lam) := fun i ↦ by
    rw [← map_sum, hℓ_sum i]
  simp_rw [hcomp]
  exact (lifetimeExitLaw_disjointUnionResolvent R lam).symm

/-! ### 1. Consistency operator, concatenated resolvent, and `Theorem thm5` -/

section Concatenation

variable {ι : Type*} [Fintype ι] (S : ι → Type*)
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, OpensMeasurableSpace (S i)]

/-- Linear consistency operator `N_λ` on `((i : ι) × Fin (κ i)) → ℝ` for the concatenation
system `\eqref{feller-concat-matrix}`. -/
def concatConsistencyOp {κ : ι → ℕ}
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) : ((Σ i : ι, Fin (κ i)) → ℝ) →L[ℝ] ((Σ i : ι, Fin (κ i)) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w c ↦
        ∑ b : Σ i : ι, Fin (κ i), w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)
      map_add' := fun w₁ w₂ ↦ by
        ext c
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        ext c
        simp [Finset.mul_sum, smul_eq_mul, mul_assoc] }
    (∑ b : Σ i : ι, Fin (κ i),
      ‖ℓ b.1 b.2 lam‖ * ‖(fun c : Σ i : ι, Fin (κ i) ↦ (μ c).real Set.univ)‖)
    (fun w ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg w))]
      intro c
      rw [Real.norm_eq_abs]
      have htri : |∑ b : Σ i : ι, Fin (κ i),
          w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)| ≤
          ∑ b : Σ i : ι, Fin (κ i),
            |w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)| :=
        Finset.abs_sum_le_sum_abs _ _
      refine htri.trans ?_
      have hterm : ∀ b : Σ i : ι, Fin (κ i),
          |w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)| ≤
            ‖ℓ b.1 b.2 lam‖ * ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ *
              ‖w‖ := fun b ↦ by
        have hint : Integrable (sigmaExtend S b.1 (ℓ b.1 b.2 lam)) (μ c) :=
          integrable_continuous_sigma S (μ c) _
        have hI : |∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)| ≤
            ‖ℓ b.1 b.2 lam‖ * (μ c).real Set.univ := by
          have h1 := norm_integral_le_integral_norm
            (fun p ↦ sigmaExtend S b.1 (ℓ b.1 b.2 lam) p) (μ := μ c)
          have h2 : ∫ p, ‖sigmaExtend S b.1 (ℓ b.1 b.2 lam) p‖ ∂(μ c) ≤
              ∫ _, ‖ℓ b.1 b.2 lam‖ ∂(μ c) := by
            refine integral_mono hint.norm (integrable_const _) fun p ↦ ?_
            rw [← norm_sigmaExtend S b.1 (ℓ b.1 b.2 lam)]
            exact (sigmaExtend S b.1 (ℓ b.1 b.2 lam)).norm_coe_le_norm p
          simpa only [Real.norm_eq_abs, integral_const, smul_eq_mul, Measure.real_def,
            mul_comm (‖ℓ b.1 b.2 lam‖)] using h1.trans h2
        have hmu_le : (μ c).real Set.univ ≤
            ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
            norm_le_pi_norm (fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ) c
        have hw_le : |w b| ≤ ‖w‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm w b
        calc |w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)|
            = |w b| * |∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)| := abs_mul _ _
          _ ≤ ‖w‖ * (‖ℓ b.1 b.2 lam‖ *
                ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖) :=
              mul_le_mul hw_le (hI.trans (mul_le_mul_of_nonneg_left hmu_le (norm_nonneg _)))
                (abs_nonneg _) (norm_nonneg w)
          _ = ‖ℓ b.1 b.2 lam‖ *
                ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ * ‖w‖ := by ring
      exact (Finset.sum_le_sum fun b _ ↦ hterm b).trans_eq (Finset.sum_mul _ _ _).symm)

/-- Definitional evaluation of `concatConsistencyOp`. -/
@[simp]
theorem concatConsistencyOp_apply {κ : ι → ℕ}
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) (w : (Σ i : ι, Fin (κ i)) → ℝ) (c : Σ i : ι, Fin (κ i)) :
    concatConsistencyOp S ℓ μ lam w c =
      ∑ b : Σ i : ι, Fin (κ i), w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c) :=
  rfl

/-- Positivity preservation of `concatConsistencyOp`: when `0 ≤ ℓ` and `0 ≤ w`, `0 ≤ N_λ w`. -/
theorem concatConsistencyOp_nonneg {κ : ι → ℕ}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    {lam : ℝ} (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    {w : (Σ i : ι, Fin (κ i)) → ℝ} (hw : 0 ≤ w) :
    0 ≤ concatConsistencyOp S ℓ μ lam w := by
  intro c
  rw [concatConsistencyOp_apply]
  refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw b) (integral_nonneg fun p ↦ ?_)
  exact ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr (hℓ_nn b.1 b.2)) p

private lemma measureReal_univ_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ Set.univ ≤ 1) :
    μ.real Set.univ ≤ 1 := by
  simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top hμ

/-- Contraction bound `‖N_λ‖ ≤ ‖lifetimeExitLaw (disjointUnionResolvent R) lam‖` (`Lemma cnp:lem1`)
when `∑ j, ℓ i j lam = lifetimeExitLaw (R i) lam` and each `μ c` is a sub-probability measure. -/
theorem norm_concatConsistencyOp_le {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    ‖concatConsistencyOp S ℓ μ lam‖ ≤ ‖lifetimeExitLaw (disjointUnionResolvent R) lam‖ := by
  let δ := lifetimeExitLaw (disjointUnionResolvent R) lam
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg δ) fun w ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg δ) (norm_nonneg w))]
  intro c
  rw [concatConsistencyOp_apply, Real.norm_eq_abs]
  have hint_b : ∀ b : Σ i : ι, Fin (κ i),
      Integrable (fun p ↦ sigmaExtend S b.1 (ℓ b.1 b.2 lam) p) (μ c) :=
    fun b ↦ integrable_continuous_sigma S (μ c) _
  have hI_nn : ∀ b : Σ i : ι, Fin (κ i),
      0 ≤ ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c) := fun b ↦
    integral_nonneg fun p ↦
      ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr (hℓ_nn _ _)) p
  have h1 : |∑ b : Σ i : ι, Fin (κ i),
      w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)| ≤
      ‖w‖ * ∑ b : Σ i : ι, Fin (κ i),
        ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hI_nn b)]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w b) (hI_nn b)
  have hsum_fn : (fun p : Σ i, S i ↦ ∑ b : Σ i : ι, Fin (κ i),
      sigmaExtend S b.1 (ℓ b.1 b.2 lam) p) = δ := by
    ext p
    dsimp only [δ]
    rw [← sum_sigmaExtend_eq_lifetimeExitLaw S R ℓ lam hℓ_sum,
      ContinuousMap.coe_sum, Finset.sum_apply]
  have hsum_int : (∑ b : Σ i : ι, Fin (κ i),
      ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)) = ∫ p, δ p ∂(μ c) := by
    rw [← integral_finsetSum Finset.univ fun b _ ↦ hint_b b, hsum_fn]
  have hδ_int : ∫ p, δ p ∂(μ c) ≤ ‖δ‖ * (μ c).real Set.univ := by
    have hint_δ : Integrable δ (μ c) := integrable_continuous_sigma S (μ c) δ
    have hle := integral_mono hint_δ (integrable_const ‖δ‖) fun p ↦ δ.apply_le_norm p
    simpa only [integral_const, smul_eq_mul, Measure.real_def, mul_comm ‖δ‖] using hle
  have hmu_le : (μ c).real Set.univ ≤ 1 := measureReal_univ_le_one (hμ c)
  calc |∑ b, w b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)|
      ≤ ‖w‖ * ∫ p, δ p ∂(μ c) := by rwa [hsum_int] at h1
    _ ≤ ‖w‖ * (‖δ‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (hδ_int.trans (mul_le_mul_of_nonneg_left hmu_le (norm_nonneg δ))) (norm_nonneg w)
    _ = ‖δ‖ * ‖w‖ := by ring

/-- Strict contraction `‖N_λ‖ < 1` (`Lemma cnp:lem1`). -/
theorem norm_concatConsistencyOp_lt_one {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i))
    (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    ‖concatConsistencyOp S ℓ μ lam‖ < 1 :=
  (norm_concatConsistencyOp_le S hμ hℓ_nn hℓ_sum).trans_lt
    (IsFellerResolvent.norm_lifetimeExitLaw_lt_one
      (isFellerResolvent_disjointUnionResolvent hR) hlam)

/-- `1 - concatConsistencyOp S ℓ μ lam` is a unit in `((i : ι) × Fin (κ i) → ℝ) →L[ℝ] ...`. -/
theorem isUnit_one_sub_concatConsistencyOp {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i))
    (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    IsUnit (1 - concatConsistencyOp S ℓ μ lam) :=
  isUnit_one_sub_of_norm_lt_one
    (norm_concatConsistencyOp_lt_one S hR hμ hlam hℓ_nn hℓ_sum)

/-- Neumann-series inverse `(I - N_λ)⁻¹` on `((i : ι) × Fin (κ i)) → ℝ`. -/
def concatConsistencyInv {κ : ι → ℕ}
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) : ((Σ i : ι, Fin (κ i)) → ℝ) →L[ℝ] ((Σ i : ι, Fin (κ i)) → ℝ) :=
  Ring.inverse (1 - concatConsistencyOp S ℓ μ lam)

/-- Definitional unfolding of `concatConsistencyInv`. -/
theorem concatConsistencyInv_def {κ : ι → ℕ}
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) :
    concatConsistencyInv S ℓ μ lam = Ring.inverse (1 - concatConsistencyOp S ℓ μ lam) := rfl

private lemma one_sub_mul_concatConsistencyInv {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    (1 - concatConsistencyOp S ℓ μ lam) * concatConsistencyInv S ℓ μ lam = 1 :=
  Ring.mul_inverse_cancel _
    (isUnit_one_sub_concatConsistencyOp S hR hμ hlam hℓ_nn hℓ_sum)

private lemma concatConsistencyInv_mul_one_sub {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    concatConsistencyInv S ℓ μ lam * (1 - concatConsistencyOp S ℓ μ lam) = 1 :=
  Ring.inverse_mul_cancel _
    (isUnit_one_sub_concatConsistencyOp S hR hμ hlam hℓ_nn hℓ_sum)

/-- **Lemma (`cnp:lem1`)**: for any `v : ((i : ι) × Fin (κ i)) → ℝ`, there exists a unique `u`
solving `u = v + concatConsistencyOp S ℓ μ lam u`, namely `u = concatConsistencyInv S ℓ μ lam v`;
moreover `0 ≤ v` implies `0 ≤ u`. -/
theorem existsUnique_concatConsistency {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam)
    (v : (Σ i : ι, Fin (κ i)) → ℝ) :
    ∃! u : (Σ i : ι, Fin (κ i)) → ℝ, u = v + concatConsistencyOp S ℓ μ lam u ∧
      u = concatConsistencyInv S ℓ μ lam v ∧ (0 ≤ v → 0 ≤ u) := by
  let N := concatConsistencyOp S ℓ μ lam
  let M_inv := concatConsistencyInv S ℓ μ lam
  have hnorm : ‖N‖ < 1 := norm_concatConsistencyOp_lt_one S hR hμ hlam hℓ_nn hℓ_sum
  have hleft : M_inv * (1 - N) = 1 :=
    concatConsistencyInv_mul_one_sub S hR hμ hlam hℓ_nn hℓ_sum
  have hright : (1 - N) * M_inv = 1 :=
    one_sub_mul_concatConsistencyInv S hR hμ hlam hℓ_nn hℓ_sum
  have hsol : M_inv v = v + N (M_inv v) := by
    have h1 := congrArg (fun L ↦ L v) hright
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sub_apply] at h1
    exact eq_add_of_sub_eq h1
  have hnonneg : 0 ≤ v → 0 ≤ M_inv v := fun hv ↦ by
    have hsum := hasSum_geom_series_inverse N hnorm
    have hsum_v : HasSum (fun n : ℕ ↦ (N ^ n) v) (M_inv v) := by
      have hev := hsum.map (ContinuousLinearMap.apply ℝ _ v)
        (ContinuousLinearMap.apply ℝ _ v).continuous
      change HasSum (fun n : ℕ ↦ (N ^ n) v) ((Ring.inverse (1 - N)) v)
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using hev
    have hpow_nn : ∀ n : ℕ, 0 ≤ (N ^ n) v := fun n ↦ by
      induction n with
      | zero =>
          simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hv
      | succ n ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          exact concatConsistencyOp_nonneg S μ hℓ_nn ih
    intro c
    have hsum_c : HasSum (fun n : ℕ ↦ (N ^ n) v c) (M_inv v c) := by
      have hev := hsum_v.map (ContinuousLinearMap.proj (R := ℝ) c) (continuous_apply c)
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hev
    exact hsum_c.nonneg fun n ↦ hpow_nn n c
  refine ⟨M_inv v, ⟨hsol, rfl, hnonneg⟩, fun u ⟨hu, _, _⟩ ↦ ?_⟩
  have hsub : (1 - N) u = v := by
    simp only [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact sub_eq_of_eq_add hu
  have h1 := congrArg M_inv hsub
  have h2 := congrArg (fun L ↦ L u) hleft
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h2
  exact h2.symm.trans h1

/-- Right-hand side vector `v(f, λ)_c = ∫ R_λ^{du} f dμ_c` of `\eqref{feller-concat-uv}` as a
bounded linear operator `C(Σ i, S i, ℝ) →L[ℝ] ((i : ι) × Fin (κ i) → ℝ)`. -/
def concatRHS {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) : C(Σ i, S i, ℝ) →L[ℝ] ((Σ i : ι, Fin (κ i)) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f c ↦ ∫ p, disjointUnionResolvent R lam f p ∂(μ c)
      map_add' := fun f g ↦ by
        ext c
        simp only [map_add, ContinuousMap.add_apply, Pi.add_apply]
        exact integral_add (integrable_continuous_sigma S (μ c) _)
          (integrable_continuous_sigma S (μ c) _)
      map_smul' := fun r f ↦ by
        ext c
        simp only [map_smul, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        exact integral_smul r _ }
    (‖disjointUnionResolvent R lam‖ *
      ‖(fun c : Σ i : ι, Fin (κ i) ↦ (μ c).real Set.univ)‖)
    (fun f ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg f))]
      intro c
      rw [Real.norm_eq_abs]
      have hint : Integrable (disjointUnionResolvent R lam f) (μ c) :=
        integrable_continuous_sigma S (μ c) _
      have h1 := norm_integral_le_integral_norm
        (fun p ↦ disjointUnionResolvent R lam f p) (μ := μ c)
      have h2 : ∫ p, ‖disjointUnionResolvent R lam f p‖ ∂(μ c) ≤
          ∫ _, ‖disjointUnionResolvent R lam f‖ ∂(μ c) :=
        integral_mono hint.norm (integrable_const _) fun p ↦
          (disjointUnionResolvent R lam f).norm_coe_le_norm p
      have h3 : ‖disjointUnionResolvent R lam f‖ * (μ c).real Set.univ ≤
          ‖disjointUnionResolvent R lam‖ *
            ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ * ‖f‖ := by
        have hmu_le : (μ c).real Set.univ ≤
            ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
            norm_le_pi_norm (fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ) c
        calc ‖disjointUnionResolvent R lam f‖ * (μ c).real Set.univ
            ≤ (‖disjointUnionResolvent R lam‖ * ‖f‖) *
                ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ :=
              mul_le_mul ((disjointUnionResolvent R lam).le_opNorm f) hmu_le
                measureReal_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖disjointUnionResolvent R lam‖ *
                ‖(fun d : Σ i : ι, Fin (κ i) ↦ (μ d).real Set.univ)‖ * ‖f‖ := by ring
      rw [integral_const, smul_eq_mul, mul_comm _ ‖disjointUnionResolvent R lam f‖] at h2
      rw [Real.norm_eq_abs] at h1
      exact (h1.trans h2).trans h3)

/-- Definitional evaluation of `concatRHS`. -/
@[simp]
theorem concatRHS_apply {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) (f : C(Σ i, S i, ℝ)) (c : Σ i : ι, Fin (κ i)) :
    concatRHS S R μ lam f c = ∫ p, disjointUnionResolvent R lam f p ∂(μ c) := rfl

/-- Coefficient vector `u(f, λ) = (I - N_λ)⁻¹ v(f, λ)` of `\eqref{feller-concat-uv}` as a
bounded linear operator `C(Σ i, S i, ℝ) →L[ℝ] ((i : ι) × Fin (κ i) → ℝ)`. -/
def concatCoeff {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) : C(Σ i, S i, ℝ) →L[ℝ] ((Σ i : ι, Fin (κ i)) → ℝ) :=
  (concatConsistencyInv S ℓ μ lam).comp (concatRHS S R μ lam)

/-- Definitional unfolding of `concatCoeff`. -/
theorem concatCoeff_def {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) (f : C(Σ i, S i, ℝ)) :
    concatCoeff S R ℓ μ lam f =
      concatConsistencyInv S ℓ μ lam (concatRHS S R μ lam f) := rfl

/-- The **concatenated resolvent** `R_λ^{co}` defined by `\eqref{feller-concat-def}` on
`C(Σ i, S i, ℝ)`. -/
def concatResolvent {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) : C(Σ i, S i, ℝ) →L[ℝ] C(Σ i, S i, ℝ) :=
  disjointUnionResolvent R lam +
    ∑ c : Σ i : ι, Fin (κ i),
      ((ContinuousLinearMap.proj (R := ℝ) c).comp (concatCoeff S R ℓ μ lam)).smulRight
        (sigmaExtend S c.1 (ℓ c.1 c.2 lam))

/-- Definitional unfolding of `concatResolvent`. -/
theorem concatResolvent_def {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) :
    concatResolvent S R ℓ μ lam =
      disjointUnionResolvent R lam +
        ∑ c : Σ i : ι, Fin (κ i),
          ((ContinuousLinearMap.proj (R := ℝ) c).comp (concatCoeff S R ℓ μ lam)).smulRight
            (sigmaExtend S c.1 (ℓ c.1 c.2 lam)) := rfl

/-- Explicit evaluation formula `\eqref{feller-concat-def}` for `concatResolvent`. -/
@[simp]
theorem concatResolvent_apply {κ : ι → ℕ}
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (lam : ℝ) (f : C(Σ i, S i, ℝ)) :
    concatResolvent S R ℓ μ lam f =
      disjointUnionResolvent R lam f +
        ∑ c : Σ i : ι, Fin (κ i),
          concatCoeff S R ℓ μ lam f c • sigmaExtend S c.1 (ℓ c.1 c.2 lam) := by
  simp [concatResolvent_def]

/-- **Integral self-consistency (`\eqref{bttd:1}`)**: integrating `concatResolvent S R ℓ μ lam f`
against `μ c` recovers `concatCoeff S R ℓ μ lam f c`. -/
theorem integral_concatResolvent_eq_concatCoeff {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam)
    (f : C(Σ i, S i, ℝ)) (c : Σ i : ι, Fin (κ i)) :
    ∫ p, concatResolvent S R ℓ μ lam f p ∂(μ c) = concatCoeff S R ℓ μ lam f c := by
  obtain ⟨u, ⟨hu_eq, hu_inv, _⟩, _⟩ :=
    existsUnique_concatConsistency S hR hμ hlam hℓ_nn hℓ_sum (concatRHS S R μ lam f)
  have hco_eq : concatCoeff S R ℓ μ lam f = u := concatCoeff_def S R ℓ μ lam f |>.trans hu_inv.symm
  rw [hco_eq, concatResolvent_apply, hco_eq]
  have hint_du : Integrable (fun p ↦ disjointUnionResolvent R lam f p) (μ c) :=
    integrable_continuous_sigma S (μ c) _
  have hint_sum : Integrable
      (fun p ↦ ∑ b : Σ i : ι, Fin (κ i),
        u b * sigmaExtend S b.1 (ℓ b.1 b.2 lam) p) (μ c) :=
    integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_continuous_sigma S (μ c) (sigmaExtend S b.1 (ℓ b.1 b.2 lam))).const_mul (u b)
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_add hint_du hint_sum,
    integral_finsetSum Finset.univ fun b _ ↦
      (integrable_continuous_sigma S (μ c) (sigmaExtend S b.1 (ℓ b.1 b.2 lam))).const_mul (u b)]
  have hmul : ∀ b : Σ i : ι, Fin (κ i),
      (∫ p, u b * sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c)) =
        u b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ c) := fun b ↦
    MeasureTheory.integral_const_mul (u b) _
  simp_rw [hmul]
  change concatRHS S R μ lam f c + concatConsistencyOp S ℓ μ lam u c = u c
  exact (congrFun hu_eq c).symm

/-- **Lemma (`cbnrl2`)**: `(lam - mu) • concatCoeff S R ℓ μ mu (concatResolvent S R ℓ μ lam f) =
concatCoeff S R ℓ μ mu f - concatCoeff S R ℓ μ lam f`. -/
theorem sub_smul_concatCoeff_eq {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    (hℓ : ∀ i j, IsExitLaw (R i) (ℓ i j))
    (hℓ_sum : ∀ i : ι, ∀ lam : ℝ, 0 < lam →
      ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (f : C(Σ i, S i, ℝ)) :
    (lam - mu) • concatCoeff S R ℓ μ mu (concatResolvent S R ℓ μ lam f) =
      concatCoeff S R ℓ μ mu f - concatCoeff S R ℓ μ lam f := by
  have hℓ_nn_lam : ∀ i j, 0 ≤ ℓ i j lam := fun i j ↦ (hℓ i j).nonneg hlam
  have hℓ_nn_mu : ∀ i j, 0 ≤ ℓ i j mu := fun i j ↦ (hℓ i j).nonneg hmu
  let Mmu := 1 - concatConsistencyOp S ℓ μ mu
  have hMmu_inj : ∀ {a b}, Mmu a = Mmu b → a = b := fun {a b} hab ↦ by
    have hleft := concatConsistencyInv_mul_one_sub S hR hμ hmu hℓ_nn_mu (fun i ↦ hℓ_sum i mu hmu)
    have h1 := congrArg (fun L ↦ L a) hleft
    have h2 := congrArg (fun L ↦ L b) hleft
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h1 h2
    exact h1.symm.trans ((congrArg (concatConsistencyInv S ℓ μ mu) hab).trans h2)
  have hMmu_lhs : Mmu ((lam - mu) • concatCoeff S R ℓ μ mu (concatResolvent S R ℓ μ lam f)) =
      (lam - mu) • concatRHS S R μ mu (concatResolvent S R ℓ μ lam f) := by
    rw [map_smul, concatCoeff_def]
    have h1 := one_sub_mul_concatConsistencyInv S hR hμ hmu hℓ_nn_mu (fun i ↦ hℓ_sum i mu hmu)
    have h2 := congrArg (fun L ↦ L (concatRHS S R μ mu (concatResolvent S R ℓ μ lam f))) h1
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h2
    change Mmu (concatConsistencyInv S ℓ μ mu
      (concatRHS S R μ mu (concatResolvent S R ℓ μ lam f))) = _ at h2
    rw [h2]
  have hMmu_mu : Mmu (concatCoeff S R ℓ μ mu f) = concatRHS S R μ mu f := by
    rw [concatCoeff_def]
    have h1 := one_sub_mul_concatConsistencyInv S hR hμ hmu hℓ_nn_mu (fun i ↦ hℓ_sum i mu hmu)
    have h2 := congrArg (fun L ↦ L (concatRHS S R μ mu f)) h1
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h2
    exact h2
  have hR_exit : ∀ b : Σ i : ι, Fin (κ i),
      (lam - mu) • disjointUnionResolvent R mu (sigmaExtend S b.1 (ℓ b.1 b.2 lam)) =
        sigmaExtend S b.1 (ℓ b.1 b.2 mu) - sigmaExtend S b.1 (ℓ b.1 b.2 lam) := fun b ↦ by
    rw [disjointUnionResolvent_sigmaExtend, ← map_smul, ← map_sub]
    congr 1
    have h_ex := (hℓ b.1 b.2).exit_eq hmu hlam
    have h_neg := congrArg (-·) h_ex
    rw [← neg_smul, neg_sub, neg_sub] at h_neg
    exact h_neg
  have hdu_id : (lam - mu) • disjointUnionResolvent R mu (disjointUnionResolvent R lam f) =
      disjointUnionResolvent R mu f - disjointUnionResolvent R lam f :=
    congrArg (fun L : C(Σ i, S i, ℝ) →L[ℝ] C(Σ i, S i, ℝ) ↦ L f)
      ((isFellerResolvent_disjointUnionResolvent hR).pseudoresolvent hlam hmu)
  have hfn_eq : (lam - mu) • disjointUnionResolvent R mu (concatResolvent S R ℓ μ lam f) =
      disjointUnionResolvent R mu f - concatResolvent S R ℓ μ lam f +
        ∑ b : Σ i : ι, Fin (κ i),
          concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 mu) := by
    rw [concatResolvent_apply, map_add, map_sum, smul_add, Finset.smul_sum, hdu_id]
    have hsum_term : ∑ b : Σ i : ι, Fin (κ i),
        (lam - mu) • disjointUnionResolvent R mu
          (concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 lam)) =
        ∑ b : Σ i : ι, Fin (κ i),
          concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 mu) -
        ∑ b : Σ i : ι, Fin (κ i),
          concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 lam) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_comm, hR_exit b, smul_sub]
    rw [hsum_term]
    abel
  refine hMmu_inj ?_
  rw [hMmu_lhs, map_sub, hMmu_mu]
  ext c
  have hRHS_eq : ((lam - mu) • concatRHS S R μ mu (concatResolvent S R ℓ μ lam f)) c =
      ∫ p, ((lam - mu) • disjointUnionResolvent R mu (concatResolvent S R ℓ μ lam f)) p ∂(μ c) := by
    simp only [Pi.smul_apply, concatRHS_apply, smul_eq_mul, ContinuousMap.smul_apply]
    exact (MeasureTheory.integral_const_mul (lam - mu) _).symm
  rw [hRHS_eq, hfn_eq]
  have hint_sub : Integrable
      (disjointUnionResolvent R mu f - concatResolvent S R ℓ μ lam f) (μ c) :=
    integrable_continuous_sigma S (μ c) _
  have hint_sum : Integrable
      ⇑(∑ b : Σ i : ι, Fin (κ i),
        concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 mu)) (μ c) :=
    integrable_continuous_sigma S (μ c)
      (∑ b : Σ i : ι, Fin (κ i),
        concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 mu))
  have hint_du := integrable_continuous_sigma S (μ c) (disjointUnionResolvent R mu f)
  have hint_co := integrable_continuous_sigma S (μ c) (concatResolvent S R ℓ μ lam f)
  change ∫ p, (disjointUnionResolvent R mu f - concatResolvent S R ℓ μ lam f) p +
      (∑ b : Σ i : ι, Fin (κ i),
        concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 mu)) p ∂(μ c) =
      concatRHS S R μ mu f c - Mmu (concatCoeff S R ℓ μ lam f) c
  rw [integral_add hint_sub hint_sum]
  have h1 : ∫ p, (disjointUnionResolvent R mu f - concatResolvent S R ℓ μ lam f) p ∂(μ c) =
      concatRHS S R μ mu f c - concatCoeff S R ℓ μ lam f c := by
    rw [show (fun p ↦ (disjointUnionResolvent R mu f - concatResolvent S R ℓ μ lam f) p) =
        fun p ↦ disjointUnionResolvent R mu f p - concatResolvent S R ℓ μ lam f p from rfl,
      integral_sub hint_du hint_co,
      integral_concatResolvent_eq_concatCoeff S hR hμ hlam hℓ_nn_lam (fun i ↦ hℓ_sum i lam hlam)]
    rfl
  have h2 : ∫ p, (∑ b : Σ i : ι, Fin (κ i),
      concatCoeff S R ℓ μ lam f b • sigmaExtend S b.1 (ℓ b.1 b.2 mu)) p ∂(μ c) =
      concatConsistencyOp S ℓ μ mu (concatCoeff S R ℓ μ lam f) c := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_finsetSum Finset.univ fun b _ ↦
      (integrable_continuous_sigma S (μ c) (sigmaExtend S b.1 (ℓ b.1 b.2 mu))).const_mul _]
    rw [concatConsistencyOp_apply]
    refine Finset.sum_congr rfl fun b _ ↦ MeasureTheory.integral_const_mul _ _
  rw [h1, h2]
  simp only [Mmu, sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    Pi.sub_apply]
  ring

/-- **Lemma (`pdojs`)**: `(lam • concatCoeff S R ℓ μ lam 1) c ≤ (μ c).real Set.univ` (and hence
`≤ 1`), and when every `μ c` is a probability measure (`μ c Set.univ = 1`),
`lam * concatCoeff S R ℓ μ lam 1 c = 1`. -/
theorem smul_concatCoeff_one_le {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam)
    (c : Σ i : ι, Fin (κ i)) :
    lam * concatCoeff S R ℓ μ lam 1 c ≤ (μ c).real Set.univ := by
  let N := concatConsistencyOp S ℓ μ lam
  let v := concatRHS S R μ lam 1
  let iter : ℕ → (Σ i : ι, Fin (κ i)) → ℝ := Nat.rec v fun _ u ↦ v + N u
  have hint_du : ∀ d : Σ i : ι, Fin (κ i),
      Integrable (disjointUnionResolvent R lam 1) (μ d) :=
    fun d ↦ integrable_continuous_sigma S (μ d) _
  have hint_δ : ∀ d : Σ i : ι, Fin (κ i),
      Integrable (lifetimeExitLaw (disjointUnionResolvent R) lam) (μ d) :=
    fun d ↦ integrable_continuous_sigma S (μ d) _
  have hsum_lam : ∀ d : Σ i : ι, Fin (κ i),
      lam * v d + ∑ b : Σ i : ι, Fin (κ i),
        ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) = (μ d).real Set.univ := fun d ↦ by
    have hsum_fn : (fun p : Σ i, S i ↦ ∑ b : Σ i : ι, Fin (κ i),
        sigmaExtend S b.1 (ℓ b.1 b.2 lam) p) =
        lifetimeExitLaw (disjointUnionResolvent R) lam := by
      ext p
      rw [← sum_sigmaExtend_eq_lifetimeExitLaw S R ℓ lam hℓ_sum,
        ContinuousMap.coe_sum, Finset.sum_apply]
    rw [← integral_finsetSum Finset.univ fun b _ ↦
        integrable_continuous_sigma S (μ d) (sigmaExtend S b.1 (ℓ b.1 b.2 lam)),
      hsum_fn]
    change lam * ∫ p, disjointUnionResolvent R lam 1 p ∂(μ d) +
        ∫ p, lifetimeExitLaw (disjointUnionResolvent R) lam p ∂(μ d) = (μ d).real Set.univ
    rw [← MeasureTheory.integral_const_mul lam _,
      ← integral_add ((hint_du d).const_mul lam) (hint_δ d)]
    have h1 : ∀ p : Σ i, S i,
        lam * disjointUnionResolvent R lam 1 p +
          lifetimeExitLaw (disjointUnionResolvent R) lam p = 1 := fun p ↦ by
      rw [lifetimeExitLaw_apply]
      ring
    simp_rw [h1]
    simp [Measure.real_def]
  have hiter_le : ∀ n : ℕ, ∀ d : Σ i : ι, Fin (κ i),
      lam * iter n d ≤ (μ d).real Set.univ := fun n ↦ by
    induction n with
    | zero =>
        intro d
        change lam * v d ≤ (μ d).real Set.univ
        rw [← hsum_lam d]
        have hnonneg : 0 ≤ ∑ b : Σ i : ι, Fin (κ i),
            ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) :=
          Finset.sum_nonneg fun b _ ↦ integral_nonneg fun p ↦
            ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr (hℓ_nn _ _)) p
        linarith
    | succ n ih =>
        intro d
        change lam * (v d + N (iter n) d) ≤ (μ d).real Set.univ
        rw [mul_add, concatConsistencyOp_apply, Finset.mul_sum, ← hsum_lam d]
        refine add_le_add le_rfl (Finset.sum_le_sum fun b _ ↦ ?_)
        have hI_nn : 0 ≤ ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) :=
          integral_nonneg fun p ↦
            ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr (hℓ_nn _ _)) p
        have hmu_le : (μ b).real Set.univ ≤ 1 := measureReal_univ_le_one (hμ b)
        have hprod : lam * (iter n b * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d)) =
            (lam * iter n b) * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) := by ring
        rw [hprod]
        calc (lam * iter n b) * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d)
            ≤ 1 * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) :=
              mul_le_mul_of_nonneg_right ((ih b).trans hmu_le) hI_nn
          _ = ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) := one_mul _
  have hiter_sum : ∀ n : ℕ, iter n = (∑ k ∈ Finset.range (n + 1), N ^ k) v := fun n ↦ by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
        change v + N (iter n) = (∑ k ∈ Finset.range (n + 2), N ^ k) v
        rw [ih, sum_apply, map_sum, Finset.sum_range_succ' (fun k ↦ N ^ k) (n + 1), pow_zero,
          add_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sum_apply,
          add_comm v]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hsum := hasSum_geom_series_inverse N
    (norm_concatConsistencyOp_lt_one S hR hμ hlam hℓ_nn hℓ_sum)
  have hsum_v : HasSum (fun n : ℕ ↦ (N ^ n) v) (concatCoeff S R ℓ μ lam 1) := by
    have hev := hsum.map (ContinuousLinearMap.apply ℝ _ v)
      (ContinuousLinearMap.apply ℝ _ v).continuous
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      concatCoeff_def, concatConsistencyInv_def] using hev
  have htend : Tendsto (fun n : ℕ ↦ lam * iter n c) atTop
      (𝓝 (lam * concatCoeff S R ℓ μ lam 1 c)) := by
    have hiter_c : ∀ n : ℕ, iter n c = ∑ k ∈ Finset.range (n + 1), (N ^ k) v c := fun n ↦ by
      rw [hiter_sum n, sum_apply, Finset.sum_apply]
    simp_rw [hiter_c]
    have hsum_c : HasSum (fun n : ℕ ↦ (N ^ n) v c) (concatCoeff S R ℓ μ lam 1 c) := by
      have hev := hsum_v.map (ContinuousLinearMap.proj (R := ℝ) c) (continuous_apply c)
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hev
    exact tendsto_const_nhds.mul (hsum_c.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hiter_le n c)

/-- Equality case of `Lemma pdojs`: when every jump measure `μ c` is a probability measure,
`lam * concatCoeff S R ℓ μ lam 1 c = 1`. -/
theorem smul_concatCoeff_one_eq_one_of_prob {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsProbabilityMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i))
    {lam : ℝ} (hlam : 0 < lam) (hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam)
    (hℓ_sum : ∀ i : ι, ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam)
    (c : Σ i : ι, Fin (κ i)) :
    lam * concatCoeff S R ℓ μ lam 1 c = 1 := by
  have hμ : ∀ d, μ d Set.univ ≤ 1 := fun d ↦ by rw [measure_univ]
  let uconst : (Σ i : ι, Fin (κ i)) → ℝ := fun _ ↦ lam⁻¹
  have hconst_sol : uconst = concatRHS S R μ lam 1 + concatConsistencyOp S ℓ μ lam uconst := by
    ext d
    have hsum_fn : (fun p : Σ i, S i ↦ ∑ b : Σ i : ι, Fin (κ i),
        sigmaExtend S b.1 (ℓ b.1 b.2 lam) p) =
        lifetimeExitLaw (disjointUnionResolvent R) lam := by
      ext p
      rw [← sum_sigmaExtend_eq_lifetimeExitLaw S R ℓ lam hℓ_sum,
        ContinuousMap.coe_sum, Finset.sum_apply]
    have hsum_int : concatConsistencyOp S ℓ μ lam uconst d =
        lam⁻¹ * ∫ p, lifetimeExitLaw (disjointUnionResolvent R) lam p ∂(μ d) := by
      rw [concatConsistencyOp_apply]
      have hfac : (∑ b : Σ i : ι, Fin (κ i),
          lam⁻¹ * ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d)) =
          lam⁻¹ * ∑ b : Σ i : ι, Fin (κ i),
            ∫ p, sigmaExtend S b.1 (ℓ b.1 b.2 lam) p ∂(μ d) := by
        rw [Finset.mul_sum]
      rw [hfac, ← integral_finsetSum Finset.univ fun b _ ↦
          integrable_continuous_sigma S (μ d) (sigmaExtend S b.1 (ℓ b.1 b.2 lam)),
        hsum_fn]
    have hint_du := integrable_continuous_sigma S (μ d) (disjointUnionResolvent R lam 1)
    have hint_δ := integrable_continuous_sigma S (μ d)
      (lifetimeExitLaw (disjointUnionResolvent R) lam)
    rw [Pi.add_apply, concatRHS_apply, hsum_int, ← MeasureTheory.integral_const_mul lam⁻¹ _,
      ← integral_add hint_du (hint_δ.const_mul lam⁻¹)]
    have hpt : ∀ p : Σ i, S i,
        disjointUnionResolvent R lam 1 p +
          lam⁻¹ * lifetimeExitLaw (disjointUnionResolvent R) lam p = lam⁻¹ := fun p ↦ by
      rw [lifetimeExitLaw_apply]
      field_simp [hlam.ne']
      ring
    simp_rw [hpt]
    simp [uconst]
  have huconst_eq : uconst = concatCoeff S R ℓ μ lam 1 := by
    have hsub : (1 - concatConsistencyOp S ℓ μ lam) uconst = concatRHS S R μ lam 1 := by
      simp only [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      exact sub_eq_of_eq_add hconst_sol
    have hleft := concatConsistencyInv_mul_one_sub S hR hμ hlam hℓ_nn hℓ_sum
    have h2 := congrArg (fun L ↦ L uconst) hleft
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h2
    exact h2.symm.trans (congrArg (concatConsistencyInv S ℓ μ lam) hsub)
  rw [← huconst_eq]
  exact mul_inv_cancel₀ hlam.ne'

/-- **Theorem (`thm5`)**: the concatenated resolvent `concatResolvent S R ℓ μ` is a Feller
resolvent on `C(Σ i, S i, ℝ)` whenever every component `R i` is a Feller resolvent, every
`ℓ i j` is an exit law for `R i` partitioning `lifetimeExitLaw (R i)`, and every jump measure
`μ c` is a Borel sub-probability measure. -/
theorem isFellerResolvent_concatResolvent {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i))
    (hμ : ∀ c, μ c Set.univ ≤ 1)
    (hℓ : ∀ i j, IsExitLaw (R i) (ℓ i j))
    (hℓ_sum : ∀ i : ι, ∀ lam : ℝ, 0 < lam →
      ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    IsFellerResolvent (concatResolvent S R ℓ μ) := by
  have hdu := isFellerResolvent_disjointUnionResolvent hR
  have hnonneg : ∀ lam : ℝ, 0 < lam → IsNonnegativeOp (concatResolvent S R ℓ μ lam) :=
    fun lam hlam f hf ↦ by
      have hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam := fun i j ↦ (hℓ i j).nonneg hlam
      have hv_nn : 0 ≤ concatRHS S R μ lam f := fun c ↦
        integral_nonneg fun p ↦ ContinuousMap.zero_le_iff.mp (hdu.isNonnegativeOp hlam f hf) p
      obtain ⟨u, ⟨_, hu_inv, hu_nn⟩, _⟩ :=
        existsUnique_concatConsistency S hR hμ hlam hℓ_nn (fun i ↦ hℓ_sum i lam hlam)
          (concatRHS S R μ lam f)
      have hcoeff_nn : 0 ≤ concatCoeff S R ℓ μ lam f := by
        rw [concatCoeff_def, ← hu_inv]
        exact hu_nn hv_nn
      rw [concatResolvent_apply, ContinuousMap.zero_le_iff]
      intro p
      rw [ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply]
      refine add_nonneg (ContinuousMap.zero_le_iff.mp (hdu.isNonnegativeOp hlam f hf) p)
        (Finset.sum_nonneg fun c _ ↦ ?_)
      rw [ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (hcoeff_nn c)
        (ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr (hℓ_nn c.1 c.2)) p)
  have hle_one : ∀ lam : ℝ, 0 < lam → lam • concatResolvent S R ℓ μ lam 1 ≤ 1 :=
    fun lam hlam ↦ by
      have hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam := fun i j ↦ (hℓ i j).nonneg hlam
      have hsum_fn := sum_sigmaExtend_eq_lifetimeExitLaw S R ℓ lam (fun i ↦ hℓ_sum i lam hlam)
      rw [concatResolvent_apply, smul_add, Finset.smul_sum]
      refine ContinuousMap.le_def.mpr fun p ↦ ?_
      have hsum_p : (∑ b : Σ i : ι, Fin (κ i),
            lam * (concatCoeff S R ℓ μ lam 1 b * sigmaExtend S b.1 (ℓ b.1 b.2 lam) p)) ≤
          ∑ b : Σ i : ι, Fin (κ i), sigmaExtend S b.1 (ℓ b.1 b.2 lam) p := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [← mul_assoc]
        have hle1 : lam * concatCoeff S R ℓ μ lam 1 b ≤ 1 :=
          (smul_concatCoeff_one_le S hR hμ hlam hℓ_nn (fun i ↦ hℓ_sum i lam hlam) b).trans
            (measureReal_univ_le_one (hμ b))
        exact mul_le_of_le_one_left
          (ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr (hℓ_nn b.1 b.2)) p) hle1
      have hp_sum : ∑ b : Σ i : ι, Fin (κ i), sigmaExtend S b.1 (ℓ b.1 b.2 lam) p =
          lifetimeExitLaw (disjointUnionResolvent R) lam p := by
        rw [← hsum_fn, ContinuousMap.coe_sum, Finset.sum_apply]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
        Finset.sum_apply, smul_eq_mul, ContinuousMap.one_apply]
      have hlt := add_le_add (le_refl (lam * disjointUnionResolvent R lam 1 p)) hsum_p
      rw [hp_sum, lifetimeExitLaw_apply] at hlt
      linarith
  refine ⟨hnonneg, fun lam mu hlam hmu ↦ ?_, fun f ↦ ?_, hle_one⟩
  · apply ContinuousLinearMap.ext
    intro f
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply]
    have hR_exit : ∀ b : Σ i : ι, Fin (κ i),
        (lam - mu) • disjointUnionResolvent R mu (sigmaExtend S b.1 (ℓ b.1 b.2 lam)) =
          sigmaExtend S b.1 (ℓ b.1 b.2 mu) - sigmaExtend S b.1 (ℓ b.1 b.2 lam) := fun b ↦ by
      rw [disjointUnionResolvent_sigmaExtend, ← map_smul, ← map_sub]
      congr 1
      have h_ex := (hℓ b.1 b.2).exit_eq hmu hlam
      have h_neg := congrArg (-·) h_ex
      rw [← neg_smul, neg_sub, neg_sub] at h_neg
      exact h_neg
    have hdu_id : (lam - mu) • disjointUnionResolvent R mu (disjointUnionResolvent R lam f) =
        disjointUnionResolvent R mu f - disjointUnionResolvent R lam f :=
      congrArg (fun L : C(Σ i, S i, ℝ) →L[ℝ] C(Σ i, S i, ℝ) ↦ L f)
        (hdu.pseudoresolvent hlam hmu)
    have hcoeff_id := sub_smul_concatCoeff_eq S hR hμ hℓ hℓ_sum hlam hmu f
    calc (lam - mu) • concatResolvent S R ℓ μ mu (concatResolvent S R ℓ μ lam f)
        = (lam - mu) • disjointUnionResolvent R mu (concatResolvent S R ℓ μ lam f) +
            ∑ b : Σ i : ι, Fin (κ i),
              ((lam - mu) * concatCoeff S R ℓ μ mu (concatResolvent S R ℓ μ lam f) b) •
                sigmaExtend S b.1 (ℓ b.1 b.2 mu) := by
          rw [concatResolvent_apply S R ℓ μ mu _, smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [smul_smul]
      _ = (disjointUnionResolvent R mu f - disjointUnionResolvent R lam f) +
            ∑ b : Σ i : ι, Fin (κ i),
              concatCoeff S R ℓ μ lam f b •
                (sigmaExtend S b.1 (ℓ b.1 b.2 mu) - sigmaExtend S b.1 (ℓ b.1 b.2 lam)) +
            ∑ b : Σ i : ι, Fin (κ i),
              (concatCoeff S R ℓ μ mu f b - concatCoeff S R ℓ μ lam f b) •
                sigmaExtend S b.1 (ℓ b.1 b.2 mu) := by
          nth_rw 1 [concatResolvent_apply S R ℓ μ lam f]
          rw [map_add, map_sum, smul_add, Finset.smul_sum, hdu_id]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [map_smul, smul_comm, hR_exit b]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hb := congrFun hcoeff_id b
            rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hb
            rw [hb]
      _ = concatResolvent S R ℓ μ mu f - concatResolvent S R ℓ μ lam f := by
          simp_rw [smul_sub, sub_smul, Finset.sum_sub_distrib, concatResolvent_apply]
          abel
  · have hbound : ∀ᶠ lam : ℝ in atTop,
        ‖lam • concatResolvent S R ℓ μ lam f - f‖ ≤
          ‖lam • disjointUnionResolvent R lam f - f‖ +
            ‖f‖ * ∑ b : Σ i : ι, Fin (κ i), ‖ℓ b.1 b.2 lam‖ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam := fun i j ↦ (hℓ i j).nonneg hlam
      have hres_one := hle_one lam hlam
      have hlam_nonneg : IsNonnegativeOp (lam • concatResolvent S R ℓ μ lam) :=
        (hnonneg lam hlam).smul hlam.le
      have hnorm_lam : ‖lam • concatResolvent S R ℓ μ lam‖ ≤ 1 :=
        hlam_nonneg.norm_le_one_of_apply_one_le hres_one
      have hnorm_coeff : ∀ b : Σ i : ι, Fin (κ i),
          |lam * concatCoeff S R ℓ μ lam f b| ≤ ‖f‖ := fun b ↦ by
        rw [← integral_concatResolvent_eq_concatCoeff S hR hμ hlam hℓ_nn (fun i ↦ hℓ_sum i lam hlam)
          f b]
        have h1 : |lam * ∫ p, concatResolvent S R ℓ μ lam f p ∂(μ b)| =
            |∫ p, (lam • concatResolvent S R ℓ μ lam f) p ∂(μ b)| := by
          rw [← MeasureTheory.integral_const_mul lam _]
          rfl
        have h2 := norm_integral_le_integral_norm
          (fun p ↦ (lam • concatResolvent S R ℓ μ lam f) p) (μ := μ b)
        have h3 : ∫ p, ‖(lam • concatResolvent S R ℓ μ lam f) p‖ ∂(μ b) ≤
            ∫ _, ‖(lam • concatResolvent S R ℓ μ lam) f‖ ∂(μ b) :=
          integral_mono
            (integrable_continuous_sigma S (μ b) (lam • concatResolvent S R ℓ μ lam f)).norm
            (integrable_const _) fun p ↦ by
              simpa only [smul_apply] using
                ((lam • concatResolvent S R ℓ μ lam) f).norm_coe_le_norm p
        have h4 : ‖(lam • concatResolvent S R ℓ μ lam) f‖ * (μ b).real Set.univ ≤ ‖f‖ := by
          have hmu_le : (μ b).real Set.univ ≤ 1 := measureReal_univ_le_one (hμ b)
          have hf_le : ‖(lam • concatResolvent S R ℓ μ lam) f‖ ≤ ‖f‖ :=
            ((lam • concatResolvent S R ℓ μ lam).le_opNorm f).trans
              (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm_lam (norm_nonneg f))
          exact (mul_le_mul_of_nonneg_left hmu_le (norm_nonneg _)).trans
            (by rw [mul_one]; exact hf_le)
        rw [integral_const, smul_eq_mul, mul_comm ((μ b).real Set.univ)] at h3
        rw [h1]
        exact (Real.norm_eq_abs _ ▸ h2).trans (h3.trans h4)
      have hsplit : lam • concatResolvent S R ℓ μ lam f - f =
          (lam • disjointUnionResolvent R lam f - f) +
            ∑ b : Σ i : ι, Fin (κ i),
              (lam * concatCoeff S R ℓ μ lam f b) • sigmaExtend S b.1 (ℓ b.1 b.2 lam) := by
        rw [concatResolvent_apply, smul_add, Finset.smul_sum]
        simp_rw [smul_smul]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, norm_sigmaExtend]
      exact mul_le_mul_of_nonneg_right (hnorm_coeff b) (norm_nonneg _)
    have htail : Tendsto
        (fun lam : ℝ ↦ ‖lam • disjointUnionResolvent R lam f - f‖ +
          ‖f‖ * ∑ b : Σ i : ι, Fin (κ i), ‖ℓ b.1 b.2 lam‖)
        atTop (𝓝 (0 + ‖f‖ * ∑ b : Σ i : ι, Fin (κ i), 0)) := by
      refine Tendsto.add
        (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_sub_nhds_zero_iff.mpr (hdu.tendsto_smul f)))
        (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun b _ ↦ ?_))
      exact tendsto_zero_iff_norm_tendsto_zero.mp ((hℓ b.1 b.2).tendsto_atTop (hR b.1))
    rw [Finset.sum_const_zero, mul_zero, add_zero] at htail
    exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htail))

/-- **Conservativity clause of `Theorem thm5`**: if every jump measure `μ c` is a probability
measure, then `concatResolvent S R ℓ μ` is conservative. -/
theorem isConservative_concatResolvent_of_prob {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsProbabilityMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i))
    (hℓ : ∀ i j, IsExitLaw (R i) (ℓ i j))
    (hℓ_sum : ∀ i : ι, ∀ lam : ℝ, 0 < lam →
      ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam) :
    IsFellerResolvent.isConservative (concatResolvent S R ℓ μ) := by
  intro lam hlam
  have hℓ_nn : ∀ i j, 0 ≤ ℓ i j lam := fun i j ↦ (hℓ i j).nonneg hlam
  have hsum_fn := sum_sigmaExtend_eq_lifetimeExitLaw S R ℓ lam (fun i ↦ hℓ_sum i lam hlam)
  rw [concatResolvent_apply, smul_add, Finset.smul_sum]
  have heq : ∑ b : Σ i : ι, Fin (κ i),
      lam • (concatCoeff S R ℓ μ lam 1 b • sigmaExtend S b.1 (ℓ b.1 b.2 lam)) =
      ∑ b : Σ i : ι, Fin (κ i), sigmaExtend S b.1 (ℓ b.1 b.2 lam) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul,
      smul_concatCoeff_one_eq_one_of_prob S hR hlam hℓ_nn (fun i ↦ hℓ_sum i lam hlam) b,
      one_smul]
  rw [heq, hsum_fn, lifetimeExitLaw_def]
  abel

/-- **Regular-boundary specialization of `Theorem thm5`**: given a family of Feller resolvents `R i`
where each component is either conservative (`κ i = 0`) or carries a `HasRegularFellerBoundary`
(`IsFellerBoundaryFamily (R i) (nad i)`), concatenating via sub-probability measures `μ` produces a
Feller resolvent `concatResolvent` (and conservative when every `μ c` is a probability measure),
corresponding to a unique Feller contraction semigroup. -/
theorem isFellerResolvent_concatResolvent_of_boundary {κ : ι → ℕ}
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    (nad : (i : ι) → Fin (κ i) → C(S i, ℝ))
    {μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)} [∀ c, IsFiniteMeasure (μ c)]
    (hR : ∀ i : ι, IsFellerResolvent (R i)) (hμ : ∀ c, μ c Set.univ ≤ 1)
    (hbound : ∀ i : ι, (κ i = 0 ∧ IsFellerResolvent.isConservative (R i)) ∨
      IsFellerBoundaryFamily (R i) (nad i)) :
    let ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ) := fun i j ↦ excessiveExitLaw (R i) (nad i j)
    IsFellerResolvent (concatResolvent S R ℓ μ) ∧
      ∃! T : ContractionSemigroup C(Σ i, S i, ℝ),
        IsFellerSemigroupC T ∧ ∀ lam : ℝ, 0 < lam →
          T.resolventFun lam = concatResolvent S R ℓ μ lam := by
  intro ℓ
  have hℓ : ∀ i j, IsExitLaw (R i) (ℓ i j) := fun i j ↦ by
    rcases hbound i with ⟨hκ, _⟩ | hfb
    · exact Fin.elim0 (hκ ▸ j)
    · exact hfb.isExitLaw_excessiveExitLaw (hR i) j
  have hℓ_sum : ∀ i : ι, ∀ lam : ℝ, 0 < lam →
      ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam := fun i lam hlam ↦ by
    rcases hbound i with ⟨hκ, hcons⟩ | hfb
    · have h0 : ∑ j : Fin (κ i), ℓ i j lam = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hκ ▸ j)
      rw [h0, lifetimeExitLaw_def, hcons lam hlam, sub_self]
    · exact hfb.sum_excessiveExitLaw_eq_lifetimeExitLaw lam
  have hres := isFellerResolvent_concatResolvent S hR hμ hℓ hℓ_sum
  exact ⟨hres, (IsFellerResolvent.existsUnique_isFellerSemigroupC hres)⟩

end Concatenation

/-! ### 2. Pure-resolvent converse (`Section must`) -/

section Converse

private lemma concatResolvent_single_dirac {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, OpensMeasurableSpace (S i)]
    {κ : ι → ℕ} (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ))
    (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)]
    (c₀ : Σ i : ι, Fin (κ i)) {k : ι} (hk : k ≠ c₀.1) (x : S k)
    (hc₀ : μ c₀ = Measure.dirac ⟨k, x⟩) (hoff : ∀ c, c ≠ c₀ → μ c = 0)
    (nu : ℝ) (f : C(Σ a, S a, ℝ)) :
    concatResolvent S R ℓ μ nu f =
      disjointUnionResolvent R nu f +
        R k nu (sigmaRestrict S k f) x • sigmaExtend S c₀.1 (ℓ c₀.1 c₀.2 nu) := by
  classical
  have : OpensMeasurableSpace (Σ a, S a) := opensMeasurableSpace_sigma S
  let N := concatConsistencyOp S ℓ μ nu
  have hN_off : ∀ w c, c ≠ c₀ → N w c = 0 := fun w c hc ↦ by
    rw [concatConsistencyOp_apply]
    simp [hoff c hc]
  have hv_off : ∀ c, c ≠ c₀ → concatRHS S R μ nu f c = 0 := fun c hc ↦ by
    rw [concatRHS_apply, hoff c hc, integral_zero_measure]
  have hN_zero_on : ∀ w : (Σ a : ι, Fin (κ a)) → ℝ, (∀ b ≠ c₀, w b = 0) → N w = 0 := by
    intro w hw
    ext c
    by_cases hc : c = c₀
    · rw [hc, Pi.zero_apply, concatConsistencyOp_apply, Finset.sum_eq_single c₀]
      · have hsm : StronglyMeasurable
            (fun p ↦ sigmaExtend S c₀.1 (ℓ c₀.1 c₀.2 nu) p) :=
          (sigmaExtend S c₀.1 (ℓ c₀.1 c₀.2 nu)).continuous.stronglyMeasurable
        rw [hc₀, integral_dirac' _ ⟨k, x⟩ hsm, sigmaExtend_apply_ne S _ x hk, mul_zero]
      · intro b _ hb
        rw [hw b hb, zero_mul]
      · intro hc₀'
        exact absurd (Finset.mem_univ c₀) hc₀'
    · exact hN_off w c hc
  have hN_sq : N * N = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    exact hN_zero_on (N w) fun b hb ↦ hN_off w b hb
  have h1 : (1 - N) * (1 + N) = 1 := by
    calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN_sq, sub_zero]
  have h2 : (1 + N) * (1 - N) = 1 := by
    calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN_sq, sub_zero]
  let u : (((Σ a : ι, Fin (κ a)) → ℝ) →L[ℝ] ((Σ a : ι, Fin (κ a)) → ℝ))ˣ := ⟨1 - N, 1 + N, h1, h2⟩
  have hinv : concatConsistencyInv S ℓ μ nu = 1 + N := by
    rw [concatConsistencyInv_def]
    change Ring.inverse (u : _ →L[ℝ] _) = 1 + N
    rw [Ring.inverse_unit u]
    rfl
  have hNv : N (concatRHS S R μ nu f) = 0 := hN_zero_on _ hv_off
  have hcoeff : concatCoeff S R ℓ μ nu f = concatRHS S R μ nu f := by
    rw [concatCoeff_def, hinv, add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, hNv, add_zero]
  have hc₀_val : concatRHS S R μ nu f c₀ = R k nu (sigmaRestrict S k f) x := by
    rw [concatRHS_apply, hc₀,
      integral_dirac' _ ⟨k, x⟩ (disjointUnionResolvent R nu f).continuous.stronglyMeasurable,
      disjointUnionResolvent_apply_sigmaMk]
  rw [concatResolvent_apply, hcoeff, Finset.sum_eq_single c₀]
  · rw [hc₀_val]
  · intro c _ hc
    rw [hv_off c hc, zero_smul]
  · intro hc₀'
    exact absurd (Finset.mem_univ c₀) hc₀'

/-- **Pure-resolvent converse (`Section must`)**: suppose `|ι| ≥ 2` (`Nontrivial ι`) and each
`S i` is nonempty compact Hausdorff with a Feller resolvent `R i`. If `concatResolvent S R ℓ μ`
defines a pseudoresolvent on `C(Σ i, S i, ℝ)` for every single-Dirac sub-probability family `μ`
(one `μ c₀ = Measure.dirac ⟨k, x⟩` with `k ≠ c₀.1` and `0` elsewhere), then every `ℓ i j`
satisfies `(lam - mu) • R i lam (ℓ i j mu) = ℓ i j mu - ℓ i j lam` on `(0, ∞)`. -/
theorem must_be_exit_law_of_concatResolvent {ι : Type*} [Fintype ι] [Nontrivial ι]
    (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, OpensMeasurableSpace (S i)]
    [∀ i, Nonempty (S i)]
    {κ : ι → ℕ} {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)}
    (hR : ∀ i : ι, IsFellerResolvent (R i))
    {ℓ : (i : ι) → Fin (κ i) → ℝ → C(S i, ℝ)}
    (hpseudo : ∀ (c₀ : Σ i : ι, Fin (κ i)) (k : ι) (_hk : k ≠ c₀.1) (x : S k)
      (μ : (Σ i : ι, Fin (κ i)) → Measure (Σ i, S i)) [∀ c, IsFiniteMeasure (μ c)],
      μ c₀ = Measure.dirac ⟨k, x⟩ → (∀ c, c ≠ c₀ → μ c = 0) →
      IsPseudoresolvent (concatResolvent S R ℓ μ)) :
    ∀ (i : ι) (j : Fin (κ i)) {lam mu : ℝ}, 0 < lam → 0 < mu →
      (lam - mu) • R i lam (ℓ i j mu) = ℓ i j mu - ℓ i j lam := by
  classical
  have : OpensMeasurableSpace (Σ a, S a) := opensMeasurableSpace_sigma S
  have hswap : ∀ (i : ι) (j : Fin (κ i)) {a b : ℝ}, 0 < a → 0 < b →
      (a - b) • R i b (ℓ i j a) = ℓ i j b - ℓ i j a := by
    intro i j a b ha hb
    obtain ⟨k, hki⟩ := exists_ne i
    let x : S k := Classical.arbitrary (S k)
    let c₀ : Σ p : ι, Fin (κ p) := ⟨i, j⟩
    let μ : (Σ p : ι, Fin (κ p)) → Measure (Σ p, S p) :=
      fun c ↦ (if c = c₀ then (1 : ℝ≥0) else 0) • Measure.dirac ⟨k, x⟩
    have hc₀ : μ c₀ = Measure.dirac ⟨k, x⟩ := by simp [μ]
    have hoff : ∀ c, c ≠ c₀ → μ c = 0 := fun c hc ↦ by simp [μ, hc]
    have hp := hpseudo c₀ k hki x μ hc₀ hoff
    have hform := fun nu f ↦ concatResolvent_single_dirac S R ℓ μ c₀ hki x hc₀ hoff nu f
    have hpid := congrArg (fun L : C(Σ p, S p, ℝ) →L[ℝ] C(Σ p, S p, ℝ) ↦ L 1)
      (hp.hilbert_eq a b ha hb)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply] at hpid
    have hco_a := hform a (1 : C(Σ p, S p, ℝ))
    have hco_b := hform b (1 : C(Σ p, S p, ℝ))
    have hco_ba := hform b (concatResolvent S R ℓ μ a (1 : C(Σ p, S p, ℝ)))
    dsimp only [c₀] at hco_a hco_b hco_ba
    have hrest_ba : sigmaRestrict S k (concatResolvent S R ℓ μ a 1) = R k a 1 := by
      rw [hco_a, map_add, map_smul, sigmaRestrict_disjointUnionResolvent,
        sigmaRestrict_sigmaExtend_ne S _ hki, smul_zero, add_zero, sigmaRestrict_one]
    have hRk_ba : R k b (sigmaRestrict S k (concatResolvent S R ℓ μ a 1)) x =
        R k b (R k a 1) x := by
      rw [hrest_ba]
    have hRk_id : (a - b) * R k b (R k a 1) x = R k b 1 x - R k a 1 x := by
      have hid := congrArg (fun L : C(S k, ℝ) →L[ℝ] C(S k, ℝ) ↦ (L 1) x)
        ((hR k).pseudoresolvent ha hb)
      simpa only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] using hid
    have hdu_ba : disjointUnionResolvent R b (concatResolvent S R ℓ μ a 1) =
        disjointUnionResolvent R b (disjointUnionResolvent R a 1) +
          R k a 1 x • sigmaExtend S i (R i b (ℓ i j a)) := by
      rw [hco_a, map_add, map_smul, disjointUnionResolvent_sigmaExtend, sigmaRestrict_one]
    have hdu_id : (a - b) • disjointUnionResolvent R b (disjointUnionResolvent R a 1) =
        disjointUnionResolvent R b 1 - disjointUnionResolvent R a 1 := by
      have hid := congrArg (fun L : C(Σ p, S p, ℝ) →L[ℝ] C(Σ p, S p, ℝ) ↦ L 1)
        ((isFellerResolvent_disjointUnionResolvent hR).pseudoresolvent ha hb)
      simpa only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply] using hid
    rw [hco_ba, hRk_ba, hdu_ba, smul_add, smul_add, hdu_id, hco_b, hco_a, sigmaRestrict_one]
      at hpid
    have hscalar : (a - b) • (R k b (R k a 1) x • sigmaExtend S i (ℓ i j b)) =
        R k b 1 x • sigmaExtend S i (ℓ i j b) - R k a 1 x • sigmaExtend S i (ℓ i j b) := by
      rw [smul_smul, hRk_id, sub_smul]
    rw [hscalar] at hpid
    have hsmul_eq : R k a 1 x • ((a - b) • sigmaExtend S i (R i b (ℓ i j a))) =
        R k a 1 x • (sigmaExtend S i (ℓ i j b) - sigmaExtend S i (ℓ i j a)) := by
      rw [smul_comm (R k a 1 x) (a - b)]
      have heq_sub : R k a 1 x • sigmaExtend S i (ℓ i j b) -
          R k a 1 x • sigmaExtend S i (ℓ i j a) =
          R k a 1 x • (sigmaExtend S i (ℓ i j b) - sigmaExtend S i (ℓ i j a)) :=
        (smul_sub _ _ _).symm
      rw [← heq_sub]
      clear heq_sub
      have hsub1 :=
        congrArg (· - (disjointUnionResolvent R b 1 - disjointUnionResolvent R a 1)) hpid
      have hsub2 := congrArg (· - (R k b 1 x • sigmaExtend S i (ℓ i j b) -
        R k a 1 x • sigmaExtend S i (ℓ i j b))) hsub1
      convert hsub2 using 1 <;> abel
    have hpos : 0 < R k a 1 x := by
      have htend : Tendsto (fun nu : ℝ ↦ nu * R k nu 1 x) atTop (𝓝 1) := by
        have ht := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto 1).comp
          ((hR k).tendsto_smul (1 : C(S k, ℝ)))
        simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul] using ht
      have hev : ∀ᶠ nu : ℝ in atTop, a ≤ nu ∧ (1 / 2 : ℝ) < nu * R k nu 1 x :=
        (eventually_ge_atTop a).and
          (htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      obtain ⟨nu, hnu_ge, hnu_half⟩ := hev.exists
      have hnu : 0 < nu := lt_of_lt_of_le ha hnu_ge
      have hnu_pos : 0 < R k nu 1 x :=
        pos_of_mul_pos_right (by linarith : 0 < nu * R k nu 1 x) hnu.le
      have hdiff := congrArg (fun L : C(S k, ℝ) →L[ℝ] C(S k, ℝ) ↦ (L 1) x)
        ((hR k).pseudoresolvent ha hnu)
      have hneg := congrArg (-·) hdiff
      simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] at hneg
      have hnn : 0 ≤ (nu - a) * R k nu (R k a 1) x := mul_nonneg (sub_nonneg.mpr hnu_ge)
        (ContinuousMap.zero_le_iff.mp ((hR k).isNonnegativeOp hnu _
          ((hR k).isNonnegativeOp ha 1 (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one))) x)
      linarith
    have hcancel : (a - b) • sigmaExtend S i (R i b (ℓ i j a)) =
        sigmaExtend S i (ℓ i j b) - sigmaExtend S i (ℓ i j a) :=
      smul_right_injective (C(Σ p, S p, ℝ)) hpos.ne' hsmul_eq
    have hres := congrArg (sigmaRestrict S i) hcancel
    simpa only [map_smul, map_sub, sigmaRestrict_sigmaExtend_self] using hres
  intro i j lam mu hlam hmu
  have hneg := congrArg (-·) (hswap i j hmu hlam)
  rw [← neg_smul, neg_sub, neg_sub] at hneg
  exact hneg

end Converse

/-! ### 3. Domain-authentic concatenation witnesses -/

section Witnesses

/-- **Positive conservative cyclic concatenation witness (`Set.Icc (0 : ℝ) 1`)**: concatenating
two copies of the non-conservative `killedIdentitySemigroup` on `[0, 1]` via cyclic Dirac jump
measures `μ ⟨0, 0⟩ = δ_{⟨1, 0⟩}` and `μ ⟨1, 0⟩ = δ_{⟨0, 0⟩}` produces a **conservative** Feller
resolvent strictly distinct from `disjointUnionResolvent`, admitting a unique conservative Feller
contraction semigroup on `C(Σ i : Fin 2, Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem exists_cyclic_killed_Icc_concatResolvent_witness :
    let S₁ := Set.Icc (0 : ℝ) 1
    let S : Fin 2 → Type := fun _ ↦ S₁
    let κ : Fin 2 → ℕ := fun _ ↦ 1
    let R : ∀ i : Fin 2, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ) :=
      fun i ↦ (killedIdentitySemigroup (S i)).resolventFun
    let nad : (i : Fin 2) → Fin (κ i) → C(S i, ℝ) := fun _ _ ↦ 1
    let ℓ : (i : Fin 2) → Fin (κ i) → ℝ → C(S i, ℝ) :=
      fun i j ↦ excessiveExitLaw (R i) (nad i j)
    let x₀ : S₁ := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let μ : (Σ i : Fin 2, Fin (κ i)) → Measure (Σ i : Fin 2, S i) :=
      fun c ↦ if c.1 = 0 then Measure.dirac ⟨1, x₀⟩ else Measure.dirac ⟨0, x₀⟩
    (∀ i : Fin 2, IsFellerResolvent (R i) ∧ IsFellerBoundaryFamily (R i) (nad i) ∧
        ¬ IsFellerResolvent.isConservative (R i)) ∧
      (∀ c, IsProbabilityMeasure (μ c)) ∧
      IsFellerResolvent (concatResolvent S R ℓ μ) ∧
      IsFellerResolvent.isConservative (concatResolvent S R ℓ μ) ∧
      concatResolvent S R ℓ μ 1 ≠ disjointUnionResolvent R 1 ∧
      ∃! T : ContractionSemigroup C(Σ i : Fin 2, S i, ℝ),
        IsFellerSemigroupC T ∧ IsFellerSemigroupC.isConservative T ∧
          ∀ lam : ℝ, 0 < lam → T.resolventFun lam = concatResolvent S R ℓ μ lam := by
  intro S₁ S κ R nad ℓ x₀ μ
  have hprob : ∀ c, IsProbabilityMeasure (μ c) := fun c ↦ by
    dsimp only [μ]; split_ifs <;> infer_instance
  have hcomp : ∀ i : Fin 2, IsFellerResolvent (R i) ∧ IsFellerBoundaryFamily (R i) (nad i) ∧
      ¬ IsFellerResolvent.isConservative (R i) := fun i ↦ by
    have hF : IsFellerSemigroupC (killedIdentitySemigroup (S i)) :=
      isFellerSemigroupC_killedIdentitySemigroup (S i)
    have hRi : IsFellerResolvent (R i) := IsFellerResolvent.of_semigroup hF
    have hfb : IsFellerBoundaryFamily (R i) (nad i) := by
      refine ⟨fun _ hf ↦ eq_zero_of_smul_resolventFun_killedIdentitySemigroup (S i) hf,
        fun _ ↦ (IsFellerResolvent.isExcessive_one hRi), fun _ ↦ ⟨1, one_pos, ?_⟩, by simp [nad]⟩
      dsimp only [R, nad]
      rw [resolventFun_killedIdentitySemigroup (S i) one_pos]
      intro h
      have hval := congrArg (fun g : C(S i, ℝ) ↦ g x₀) h
      simp at hval
    exact ⟨hRi, hfb, hfb.not_isConservative⟩
  have hR : ∀ i : Fin 2, IsFellerResolvent (R i) := fun i ↦ (hcomp i).1
  have hℓ : ∀ i j, IsExitLaw (R i) (ℓ i j) := fun i j ↦
    (hcomp i).2.1.isExitLaw_excessiveExitLaw (hR i) j
  have hℓ_sum : ∀ i : Fin 2, ∀ lam : ℝ, 0 < lam →
      ∑ j : Fin (κ i), ℓ i j lam = lifetimeExitLaw (R i) lam := fun i lam _ ↦
    (hcomp i).2.1.sum_excessiveExitLaw_eq_lifetimeExitLaw lam
  have hμ : ∀ c, μ c Set.univ ≤ 1 := fun c ↦ by rw [measure_univ]
  have hres : IsFellerResolvent (concatResolvent S R ℓ μ) :=
    isFellerResolvent_concatResolvent S hR hμ hℓ hℓ_sum
  have hcons : IsFellerResolvent.isConservative (concatResolvent S R ℓ μ) :=
    isConservative_concatResolvent_of_prob S hR hℓ hℓ_sum
  have hne : concatResolvent S R ℓ μ 1 ≠ disjointUnionResolvent R 1 := by
    intro heq
    have h1 := congrArg (fun L : C(Σ i : Fin 2, S i, ℝ) →L[ℝ] C(Σ i : Fin 2, S i, ℝ) ↦
      L 1 ⟨0, x₀⟩) heq
    have hlhs : concatResolvent S R ℓ μ 1 1 ⟨0, x₀⟩ = 1 := by
      have hc := congrArg (fun g : C(Σ i : Fin 2, S i, ℝ) ↦ g ⟨0, x₀⟩) (hcons 1 one_pos)
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, one_mul, ContinuousMap.one_apply] using hc
    have hrhs : disjointUnionResolvent R 1 1 ⟨0, x₀⟩ = (2 : ℝ)⁻¹ := by
      rw [disjointUnionResolvent_apply_sigmaMk, sigmaRestrict_one]
      dsimp only [R]
      rw [resolventFun_killedIdentitySemigroup (S 0) one_pos]
      norm_num
    linarith
  obtain ⟨T, ⟨hFT, hT_res⟩, hT_uniq⟩ := (IsFellerResolvent.existsUnique_isFellerSemigroupC hres)
  have hT_cons : IsFellerSemigroupC.isConservative T :=
    ((IsFellerResolvent.isConservative_iff_semigroup_isConservative hres) hT_res).mp hcons
  refine ⟨hcomp, hprob, hres, hcons, hne, ⟨T, ⟨hFT, hT_cons, hT_res⟩, ?_⟩⟩
  rintro T' ⟨hFT', -, hT'_res⟩
  exact hT_uniq T' ⟨hFT', hT'_res⟩

/-- **Sharpness witness (`must_be_exit_law_of_concatResolvent`)**: feeding the non-exit-law
constant `ℓ _ _ _ = 1` into `concatResolvent` for `killedIdentitySemigroup` on `Fin 2 → Bool`
with a single Dirac jump measure violates the Hilbert identity (`¬ IsPseudoresolvent`), so
`concatResolvent` fails to be a Feller resolvent. -/
theorem exists_nonExitLaw_concatResolvent_not_pseudoresolvent :
    let S : Fin 2 → Type := fun _ ↦ Bool
    let κ : Fin 2 → ℕ := fun _ ↦ 1
    let R : ∀ i : Fin 2, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ) :=
      fun i ↦ (killedIdentitySemigroup (S i)).resolventFun
    let ℓ : (i : Fin 2) → Fin (κ i) → ℝ → C(S i, ℝ) := fun _ _ _ ↦ 1
    let c₀ : Σ i : Fin 2, Fin (κ i) := ⟨0, 0⟩
    let μ : (Σ i : Fin 2, Fin (κ i)) → Measure (Σ i : Fin 2, S i) :=
      fun c ↦ (if c = c₀ then (1 : ℝ≥0) else 0) • Measure.dirac ⟨1, true⟩
    (∀ i : Fin 2, IsFellerResolvent (R i)) ∧
      (∀ c, μ c Set.univ ≤ 1) ∧
      (∀ i j, ¬ IsExitLaw (R i) (ℓ i j)) ∧
      ¬ IsPseudoresolvent (concatResolvent S R ℓ μ) ∧
      ¬ IsFellerResolvent (concatResolvent S R ℓ μ) := by
  intro S κ R ℓ c₀ μ
  have hR : ∀ i : Fin 2, IsFellerResolvent (R i) := fun i ↦
    IsFellerResolvent.of_semigroup (isFellerSemigroupC_killedIdentitySemigroup (S i))
  have hμ : ∀ c, μ c Set.univ ≤ 1 := fun c ↦ by
    dsimp only [μ]; split_ifs <;> simp
  have hnot_exit : ∀ i j, ¬ IsExitLaw (R i) (ℓ i j) := fun i j hex ↦ by
    have heq := congrArg (fun g : C(S i, ℝ) ↦ g true) (hex.exit_eq one_pos zero_lt_two)
    dsimp only [R, ℓ] at heq
    rw [resolventFun_killedIdentitySemigroup (S i) one_pos] at heq
    norm_num at heq
  have hnot_pseudo : ¬ IsPseudoresolvent (concatResolvent S R ℓ μ) := by
    intro hp
    have hki : (1 : Fin 2) ≠ c₀.1 := by decide
    have hc₀ : μ c₀ = Measure.dirac ⟨1, true⟩ := by simp [μ]
    have hoff : ∀ c, c ≠ c₀ → μ c = 0 := fun c hc ↦ by simp [μ, hc]
    have hform := fun nu f ↦ concatResolvent_single_dirac S R ℓ μ c₀ hki true hc₀ hoff nu f
    have hpid := congrArg (fun L : C(Σ i : Fin 2, S i, ℝ) →L[ℝ] C(Σ i : Fin 2, S i, ℝ) ↦
      L 1 ⟨0, true⟩) (hp.hilbert_eq 2 1 zero_lt_two one_pos)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] at hpid
    have h2 : concatResolvent S R ℓ μ 2 1 =
        disjointUnionResolvent R 2 1 + R 1 2 1 true • sigmaExtend S 0 1 := by
      simpa only [sigmaRestrict_one] using hform 2 (1 : C(Σ i : Fin 2, S i, ℝ))
    have h1 : concatResolvent S R ℓ μ 1 1 =
        disjointUnionResolvent R 1 1 + R 1 1 1 true • sigmaExtend S 0 1 := by
      simpa only [sigmaRestrict_one] using hform 1 (1 : C(Σ i : Fin 2, S i, ℝ))
    have h12 : concatResolvent S R ℓ μ 1 (concatResolvent S R ℓ μ 2 1) =
        disjointUnionResolvent R 1 (concatResolvent S R ℓ μ 2 1) +
          R 1 1 (sigmaRestrict S 1 (concatResolvent S R ℓ μ 2 1)) true • sigmaExtend S 0 1 :=
      hform 1 (concatResolvent S R ℓ μ 2 1)
    have hr12 : sigmaRestrict S 1 (concatResolvent S R ℓ μ 2 1) = R 1 2 1 := by
      rw [h2, map_add, map_smul, sigmaRestrict_disjointUnionResolvent,
        sigmaRestrict_sigmaExtend_ne S _ hki, smul_zero, add_zero, sigmaRestrict_one]
    rw [h12, hr12, h2, h1] at hpid
    simp only [map_add, map_smul, disjointUnionResolvent_sigmaExtend,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, disjointUnionResolvent_apply_sigmaMk,
      sigmaRestrict_disjointUnionResolvent, sigmaRestrict_one, sigmaExtend_apply_same,
      ContinuousMap.one_apply, smul_eq_mul, mul_one] at hpid
    dsimp only [R, S] at hpid
    rw [resolventFun_killedIdentitySemigroup Bool one_pos,
      resolventFun_killedIdentitySemigroup Bool zero_lt_two] at hpid
    simp only [smul_apply, ContinuousLinearMap.id_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one] at hpid
    norm_num at hpid
  exact ⟨hR, hμ, hnot_exit, hnot_pseudo,
    fun hres ↦ hnot_pseudo ⟨fun _ _ hlam hmu ↦ hres.pseudoresolvent hlam hmu⟩⟩

end Witnesses

end Papers.arxiv_2204_09354

end
