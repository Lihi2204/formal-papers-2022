module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohyun Kim, Hansol Park, Woojoo Shim,
   "Higher-order interaction model from geometric measurements", arXiv:2211.13001v1,
   https://arxiv.org/abs/2211.13001. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2211_13001.Emergent
public import Papers.arxiv_2211_13001.ReducedFlow

import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Reduced Flow Convergence, Affine Subspace Collapse, and Orbit Combinatorics

Formalizes the polynomial representation and Łojasiewicz finite-arc-length convergence for both
reduced flows, the four-point collinearity lemma, asymptotic affine collapse for simplices in `S`,
global `(n - 1)`-affine alignment under basepoint nondegeneracy, unconditional `n = 1` reduced
consensus, and permutation-orbit / basepoint-closure combinatorics from Section 4
of Dohyun Kim, Hansol Park, and Woojoo Shim (`arXiv:2211.13001v1`), under standard Lean axioms.

## Main declarations

* `reducedPotentialPoly`, `reducedPotential_eq_eval_poly`, `scaledReducedPotentialPoly`,
  `scaledReducedPotential_eq_eval_poly`,
  `integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedGradientFlowSolution`,
  `integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedWeightedFlowSolution`:
  polynomial representations and finite-arc-length Łojasiewicz convergence.
* `collinear_four_of_simplexVol_two_eq_zero_of_ne`,
  `exists_affineSubspace_tendsto_of_isReducedGradientFlowSolution`,
  `exists_affineSubspace_tendsto_of_isReducedWeightedFlowSolution`:
  four-point collinearity (`x₂ ≠ x₃`) and per-simplex `(n - 1)`-affine collapse (`1 ≤ n`,
  `n ≤ d + 1`, `0 < κ`).
* `exists_affineSubspace_tendsto_of_basepoint_nondeg_gradient`,
  `exists_affineSubspace_tendsto_of_basepoint_nondeg_weighted`,
  `exists_consensus_tendsto_of_isReducedGradientFlowSolution_one`,
  `exists_consensus_tendsto_of_isReducedWeightedFlowSolution_one`:
  global `(n - 1)`-affine collapse under limit basepoint nondegeneracy (`1 ≤ n`, `n ≤ d + 1`,
  `0 < κ`) and unconditional `n = 1` consensus.
* `orbitFinset`, `orbitFinset_def`, `mem_orbitFinset_iff`, `orbitFinset_isPermSymmetric`,
  `card_orbitFinset_le`, `card_orbitFinset_of_injective`, `basepointClosureSimplices`,
  `basepointClosureSimplices_def`, `mem_basepointClosureSimplices_iff`,
  `basepointClosureSimplices_isPermSymmetric`, `snoc_mem_basepointClosureSimplices`,
  `card_basepointClosureSimplices_le`, `card_basepointClosureSimplices_singleton`,
  `simplicialFiber_basepointClosureSimplices_nonempty`:
  combinatorial closure bounds `B * (n + 1)! * (N - n)` and fiber coverage.

## Source correspondence & formalization notes

* Section 4 (`\label{sec:5}`, `arXiv:2211.13001v1`): Theorem 4.1 (`\label{T5.1}`, with explicit
  `1 ≤ n`, `n ≤ d + 1`, `0 < κ`), Corollary 4.1 (`\label{C5.1}`, citing `\eqref{E-2}` rather than
  `\eqref{E-1}` and requiring limit basepoint nondegeneracy; see `## Formalization Notes` in
  `Papers/arxiv_2211_13001/README.md` for the open-ball generic-initial-data counterexample),
  four-point collinearity (`x₂ ≠ x₃`), and exact orbit bound `B * (n + 1)! * (N - n)`.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2211_13001

/-! ### 1. Polynomial representations and Łojasiewicz convergence -/

section LojasiewiczConvergence

/-- Multivariate polynomial on `Fin (N * d)` representing `reducedPotential n κ S`. -/
noncomputable def reducedPotentialPoly (n : ℕ) (κ : ℝ) (d N : ℕ)
    (S : Finset (Fin (n + 1) → Fin N)) : MvPolynomial (Fin (N * d)) ℝ :=
  MvPolynomial.C (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) * ∑ j ∈ S, MvPolynomial.rename
    (fun ik : Fin (n + 1) × Fin d ↦ finProdFinEquiv (j ik.1, ik.2))
    (Affine.cayleyMengerVolumeSqPoly n d)

/-- Definitional unfolding of `reducedPotentialPoly`. -/
theorem reducedPotentialPoly_def (n : ℕ) (κ : ℝ) (d N : ℕ)
    (S : Finset (Fin (n + 1) → Fin N)) :
    reducedPotentialPoly n κ d N S = MvPolynomial.C (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) *
      ∑ j ∈ S, MvPolynomial.rename
        (fun ik : Fin (n + 1) × Fin d ↦ finProdFinEquiv (j ik.1, ik.2))
        (Affine.cayleyMengerVolumeSqPoly n d) :=
  rfl

/-- Evaluating `reducedPotentialPoly` at flattened coordinates recovers `reducedPotential`. -/
theorem reducedPotential_eq_eval_poly (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) :
    reducedPotential n κ S X = MvPolynomial.eval (WithLp.ofLp (configEquivEuclidean d N X))
      (reducedPotentialPoly n κ d N S) := by
  rw [reducedPotential_def, reducedPotentialPoly_def, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.eval_rename, Affine.simplexVol_sq_eq_eval_cayleyMengerVolumeSqPoly]
  congr 2
  funext ik
  exact (configEquivEuclidean_apply_finProdFinEquiv d N X (j ik.1) ik.2).symm

/-- Multivariate polynomial on `Fin (N * d)` representing `scaledReducedPotential`. -/
noncomputable def scaledReducedPotentialPoly (n : ℕ) (κ : ℝ) (d N : ℕ)
    (S : Finset (Fin (n + 1) → Fin N)) : MvPolynomial (Fin (N * d)) ℝ :=
  MvPolynomial.C (S.card : ℝ) * MvPolynomial.bind₁
    (fun m : Fin (N * d) ↦ MvPolynomial.C
      ((Real.sqrt ((simplicialFiber S (finProdFinEquiv.symm m).1).card : ℝ))⁻¹) * MvPolynomial.X m)
    (reducedPotentialPoly n κ d N S)

/-- Definitional unfolding of `scaledReducedPotentialPoly`. -/
theorem scaledReducedPotentialPoly_def (n : ℕ) (κ : ℝ) (d N : ℕ)
    (S : Finset (Fin (n + 1) → Fin N)) :
    scaledReducedPotentialPoly n κ d N S = MvPolynomial.C (S.card : ℝ) * MvPolynomial.bind₁
      (fun m : Fin (N * d) ↦ MvPolynomial.C
        ((Real.sqrt ((simplicialFiber S (finProdFinEquiv.symm m).1).card : ℝ))⁻¹) *
        MvPolynomial.X m) (reducedPotentialPoly n κ d N S) :=
  rfl

/-- Evaluating `scaledReducedPotentialPoly` at flattened coordinates recovers
`scaledReducedPotential`. -/
theorem scaledReducedPotential_eq_eval_poly (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    (Y : Config d N) :
    scaledReducedPotential n κ S hcov Y =
      MvPolynomial.eval (WithLp.ofLp (configEquivEuclidean d N Y))
        (scaledReducedPotentialPoly n κ d N S) := by
  rw [scaledReducedPotential_def, scaledReducedPotentialPoly_def, map_mul, MvPolynomial.eval_C,
    reducedPotential_eq_eval_poly]
  congr 1
  let f : Fin (N * d) → MvPolynomial (Fin (N * d)) ℝ := fun m ↦ MvPolynomial.C
    ((Real.sqrt ((simplicialFiber S (finProdFinEquiv.symm m).1).card : ℝ))⁻¹) * MvPolynomial.X m
  suffices hbind : ∀ Q : MvPolynomial (Fin (N * d)) ℝ,
      MvPolynomial.eval
          (WithLp.ofLp (configEquivEuclidean d N ((reducedWeightEquiv S hcov).symm Y))) Q =
        MvPolynomial.eval (WithLp.ofLp (configEquivEuclidean d N Y)) (MvPolynomial.bind₁ f Q) from
    hbind _
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, ← hp]
    congr 1
    rw [show configEquivEuclidean d N ((reducedWeightEquiv S hcov).symm Y) m =
        (Real.sqrt ((simplicialFiber S (finProdFinEquiv.symm m).1).card : ℝ))⁻¹ *
          configEquivEuclidean d N Y m from by
      rw [configEquivEuclidean_apply, reducedWeightEquiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
        ← configEquivEuclidean_apply], map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma contDiff_gradient_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (∇ f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    (contDiff_succ_iff_fderiv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2

private lemma integrableOn_Ioi_head_union_tail {d N : ℕ} {X : ℝ → Config d N}
    {F : Config d N → Config d N} (hX_cont : ContinuousOn X (Set.Ici 0)) (hF_cont : Continuous F)
    (hX_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt X (F (X t)) t)
    (htail : IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 1)) :
    IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (((hF_cont.norm.comp_continuousOn
      (hX_cont.mono Icc_subset_Ici_self)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun t ht ↦ by dsimp only [Function.comp_def]; rw [(hX_deriv t ht.1).deriv])
    measurableSet_Ioc).union htail

/-- Finite-arc-length Łojasiewicz convergence for every `IsReducedGradientFlowSolution`. -/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedGradientFlowSolution {n : ℕ}
    {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    {X : ℝ → Config d N} (hX : IsReducedGradientFlowSolution n κ S X) :
    IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 0) ∧ ∃ X_inf : Config d N,
      ∇ (reducedPotential n κ S) X_inf = 0 ∧
      2 * (n : ℝ) * reducedPotential n κ S X_inf = 0 ∧ Tendsto X atTop (𝓝 X_inf) := by
  let e := configEquivEuclidean d N
  let P := reducedPotentialPoly n κ d N S
  have hfun : reducedPotential n κ S (d := d) (N := N) =
      fun Y : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e Y)) P :=
    funext (reducedPotential_eq_eval_poly n κ S)
  obtain ⟨hint_tail, X_inf, hcrit, hlim⟩ :=
    EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_isometry_gradientFlow
      e P (t₀ := 1) (fun t ht ↦ by rw [← hfun]; exact hX.2 t (lt_of_lt_of_le zero_lt_one ht))
      ⟨‖X 0‖, fun t ht ↦ norm_antitoneOn_of_isReducedGradientFlowSolution hκ hX self_mem_Ici
        (le_trans zero_le_one ht) (le_trans zero_le_one ht)⟩
  rw [← hfun] at hcrit
  exact ⟨integrableOn_Ioi_head_union_tail hX.1
    (contDiff_gradient_of_contDiff_two (contDiff_reducedPotential n κ S 2)).continuous.neg hX.2
    hint_tail, X_inf, hcrit,
    by rw [← inner_gradient_reducedPotential_self, hcrit, inner_zero_right], hlim⟩

/-- Finite-arc-length Łojasiewicz convergence for every `IsReducedWeightedFlowSolution`. -/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedWeightedFlowSolution {n : ℕ}
    {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    (hS : IsPermSymmetricSimplices S) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution n κ S X) :
    IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 0) ∧ ∃ X_inf : Config d N,
      reducedWeightedField n κ S X_inf = 0 ∧
      2 * (n : ℝ) * reducedPotential n κ S X_inf = 0 ∧ Tendsto X atTop (𝓝 X_inf) := by
  let W : Config d N ≃L[ℝ] Config d N := reducedWeightEquiv S hcov
  let e := configEquivEuclidean d N
  let P := scaledReducedPotentialPoly n κ d N S
  let Y : ℝ → Config d N := fun t ↦ W (X t)
  have hfun : scaledReducedPotential n κ S hcov (d := d) =
      fun Z : Config d N ↦ MvPolynomial.eval (WithLp.ofLp (e Z)) P :=
    funext (scaledReducedPotential_eq_eval_poly n κ S hcov)
  have hY_deriv : ∀ t ∈ Set.Ioi 0,
      HasDerivAt Y (-∇ (scaledReducedPotential n κ S hcov) (Y t)) t := fun t ht ↦ by
    rw [show -∇ (scaledReducedPotential n κ S hcov) (Y t) =
      W (-reducedWeightedField n κ S (X t)) from by
        dsimp [Y]; rw [map_neg, gradient_scaledReducedPotential κ hS hcov (X t)]]
    exact (W : Config d N →L[ℝ] Config d N).hasFDerivAt.comp_hasDerivAt t (hX.2 t ht)
  obtain ⟨hintY_tail, Y_inf, hcritY, hlimY⟩ :=
    EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_isometry_gradientFlow
      e P (t₀ := 1) (fun t ht ↦ by rw [← hfun]; exact hY_deriv t (lt_of_lt_of_le zero_lt_one ht))
      ⟨‖Y 0‖, fun t ht ↦ reducedWeightEquiv_norm_antitoneOn_of_isReducedWeightedFlowSolution
        hκ hS hcov hX self_mem_Ici (le_trans zero_le_one ht) (le_trans zero_le_one ht)⟩
  rw [← hfun] at hcritY
  let X_inf : Config d N := W.symm Y_inf
  have hlimX : Tendsto X atTop (𝓝 X_inf) := by
    rw [← show (fun t ↦ W.symm (W (X t))) = X from funext fun t ↦ W.symm_apply_apply (X t)]
    exact (W.symm.continuous.tendsto Y_inf).comp hlimY
  have hfield_cont : Continuous (reducedWeightedField n κ S (d := d) (N := N)) := by
    rw [show (reducedWeightedField n κ S (d := d) (N := N)) =
        fun Z ↦ W.symm (∇ (scaledReducedPotential n κ S hcov) (W Z)) from funext fun Z ↦ by
      rw [gradient_scaledReducedPotential κ hS hcov Z]; simp [W]]
    exact W.symm.continuous.comp ((contDiff_gradient_of_contDiff_two
      (contDiff_scaledReducedPotential n κ S hcov 2)).continuous.comp W.continuous)
  have hint_tail : IntegrableOn (fun t ↦ ‖deriv X t‖) (Set.Ioi 1) := by
    refine (hintY_tail.const_mul ‖(W.symm : Config d N →L[ℝ] Config d N)‖).mono'
      (((hfield_cont.neg.norm.comp_continuousOn (hX.1.mono fun _ ht ↦ le_trans zero_le_one
        (Set.mem_Ioi.mp ht).le)).aestronglyMeasurable measurableSet_Ioi).congr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          dsimp only [Function.comp_def]
          rw [(hX.2 t (lt_trans zero_lt_one ht)).deriv]
          rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : t ∈ Set.Ioi 0 := lt_trans zero_lt_one ht
    have hdX : HasDerivAt X (W.symm (deriv Y t)) t := by
      rw [(hY_deriv t ht_pos).deriv]
      have hcomp : HasDerivAt (fun s ↦ W.symm (Y s))
          (W.symm (-∇ (scaledReducedPotential n κ S hcov) (Y t))) t :=
        (W.symm : Config d N →L[ℝ] Config d N).hasFDerivAt.comp_hasDerivAt t
          (hY_deriv t ht_pos)
      rw [show (fun s ↦ W.symm (Y s)) = X from funext fun s ↦ W.symm_apply_apply (X s)] at hcomp
      exact hcomp
    rw [hdX.deriv, Real.norm_of_nonneg (norm_nonneg _)]
    exact (W.symm : Config d N →L[ℝ] Config d N).le_opNorm (deriv Y t)
  have hcrit_field : reducedWeightedField n κ S X_inf = 0 := W.injective (by
    rw [map_zero, ← gradient_scaledReducedPotential κ hS hcov X_inf]
    simpa [X_inf, W] using hcritY)
  have hcrit_grad : ∇ (reducedPotential n κ S) X_inf = 0 := by
    by_cases hN : N = 0
    · subst hN; ext i; exact Fin.elim0 i
    have hSne := nonempty_of_simplicialFiber_nonempty (hcov ⟨0, Nat.pos_of_ne_zero hN⟩)
    ext i c
    have hfi := hcov i
    have hi_eq := congrArg (fun Z : Config d N ↦ Z i) hcrit_field
    rw [reducedWeightedField_apply_eq_gradient_div hS hSne hfi X_inf, PiLp.zero_apply] at hi_eq
    simp [(smul_eq_zero.mp hi_eq).resolve_left (div_ne_zero (Nat.cast_ne_zero.mpr hSne.card_pos.ne')
      (Nat.cast_ne_zero.mpr hfi.card_pos.ne'))]
  exact ⟨integrableOn_Ioi_head_union_tail hX.1 hfield_cont.neg hX.2 hint_tail, X_inf, hcrit_field,
    by rw [← inner_gradient_reducedPotential_self, hcrit_grad, inner_zero_right], hlimX⟩

end LojasiewiczConvergence

/-! ### 2. Four-point collinearity and reduced affine subspace collapse -/

section ReducedAffineCollapse

private lemma mem_affineSpan_of_simplexVol_snoc_eq_zero {m d : ℕ}
    {base : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hbase : Affine.simplexVol base ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : Affine.simplexVol (Fin.snoc base x) = 0) :
    x ∈ affineSpan ℝ (Set.range base) := by
  let P := affineSpan ℝ (Set.range base)
  have hsq := Affine.simplexVol_snoc_sq_eq_base_mul_dist_sq base x
  rw [hx, zero_pow two_ne_zero] at hsq
  have hdist_sq : dist x
      (EuclideanGeometry.orthProj P ⟨base 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ x) ^ 2 = 0 :=
    (mul_eq_zero.mp (by simpa [P] using hsq.symm)).resolve_left
      (mul_ne_zero (inv_ne_zero (by positivity)) (pow_ne_zero 2 hbase))
  rw [dist_eq_zero.mp (sq_eq_zero_iff.mp hdist_sq)]
  exact SetLike.coe_mem _

/-- Four points `x₁, x₂, x₃, x₄` with `x₂ ≠ x₃` and `Vol_2(x₁, x₂, x₃) = Vol_2(x₂, x₃, x₄) = 0`
are collinear. -/
theorem collinear_four_of_simplexVol_two_eq_zero_of_ne {d : ℕ}
    {x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin d)}
    (h123 : Affine.simplexVol ![x₁, x₂, x₃] = 0) (h234 : Affine.simplexVol ![x₂, x₃, x₄] = 0)
    (hne : x₂ ≠ x₃) : Collinear ℝ ({x₁, x₂, x₃, x₄} : Set (EuclideanSpace ℝ (Fin d))) := by
  let base : Fin 2 → EuclideanSpace ℝ (Fin d) := ![x₂, x₃]
  have hbase_ne : Affine.simplexVol base ≠ 0 := by
    rw [Affine.simplexVol_one]
    exact dist_ne_zero.mpr hne
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hx1 : Affine.simplexVol (Fin.snoc base x₁) = 0 := by
    rw [show Fin.snoc base x₁ = ![x₁, x₂, x₃] ∘ σ from by ext k c; fin_cases k <;> rfl,
      Affine.simplexVol_comp_equiv, h123]
  have hx4 : Affine.simplexVol (Fin.snoc base x₄) = 0 := by
    rw [show Fin.snoc base x₄ = ![x₂, x₃, x₄] from by ext k c; fin_cases k <;> rfl, h234]
  have hrange : Set.range base = {x₂, x₃} := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, base]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
      fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  refine (collinear_insert_insert_of_mem_affineSpan_pair
    (by simpa [hrange] using mem_affineSpan_of_simplexVol_snoc_eq_zero hbase_ne hx1)
    (by simpa [hrange] using mem_affineSpan_of_simplexVol_snoc_eq_zero hbase_ne hx4)).subset ?_
  intro y hy
  rcases hy with rfl | rfl | rfl | rfl <;> simp

private lemma exists_submodule_le_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (p : Submodule ℝ V) {k : ℕ}
    (hle : Module.finrank ℝ p ≤ k) (hdim : k ≤ Module.finrank ℝ V) :
    ∃ q : Submodule ℝ V, p ≤ q ∧ Module.finrank ℝ q = k := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  induction r generalizing p with
  | zero => exact ⟨p, le_rfl, by omega⟩
  | succ r ih =>
    have hlt : Module.finrank ℝ p < Module.finrank ℝ V := by omega
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ p := by
      by_contra hnot
      push Not at hnot
      rw [Submodule.eq_top_iff'.mpr hnot, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have hrank' := Submodule.finrank_sup_span_singleton hv
    obtain ⟨q, hp'q, hq_rank⟩ := ih (p ⊔ Submodule.span ℝ {v}) (by omega) (by omega)
    exact ⟨q, le_trans le_sup_left hp'q, hq_rank⟩

private lemma exists_affineSubspace_of_simplexVol_eq_zero {n d : ℕ} (hn : 1 ≤ n) (hd : n ≤ d + 1)
    {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hvol : Affine.simplexVol p = 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ k : Fin (n + 1), p k ∈ P := by
  have hnot := (Affine.simplexVol_eq_zero_iff p).mp hvol
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨W, hW_le, hW_rank⟩ := exists_submodule_le_finrank_eq (vectorSpan ℝ (Set.range p))
    ((finrank_vectorSpan_le_iff_not_affineIndependent ℝ p (Fintype.card_fin (m + 2))).mpr hnot)
    (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨AffineSubspace.mk' (p 0) W, ?_, fun k ↦ by
    rw [AffineSubspace.mem_mk']
    exact hW_le (vsub_mem_vectorSpan ℝ (Set.mem_range_self k) (Set.mem_range_self 0))⟩
  rw [mem_affineSubspaces_iff]
  exact ⟨⟨p 0, AffineSubspace.self_mem_mk' (p 0) W⟩, by
    rw [AffineSubspace.direction_mk', hW_rank]; omega⟩

private lemma simplexVol_eq_zero_of_reducedPotential_eq_zero {n d N : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 < κ) {S : Finset (Fin (n + 1) → Fin N)} {X_inf : Config d N}
    (hpot_zero : 2 * (n : ℝ) * reducedPotential n κ S X_inf = 0)
    {j : Fin (n + 1) → Fin N} (hj : j ∈ S) : Affine.simplexVol (fun a ↦ X_inf (j a)) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpot : reducedPotential n κ S X_inf = 0 := by nlinarith
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨j, hj⟩)
  have hcoeff : 0 < κ / (2 * (n + 1 : ℝ) * (S.card : ℝ)) := by positivity
  rw [reducedPotential_def] at hpot
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sq_nonneg (Affine.simplexVol (fun a ↦ X_inf (k a)))).mp
    ((mul_eq_zero.mp hpot).resolve_left hcoeff.ne') j hj)

/-- Under `1 ≤ n`, `n ≤ d + 1`, and `0 < κ`, every `IsReducedGradientFlowSolution` converges to a
limit configuration in which every simplex tuple `j ∈ S` lies in an `(n - 1)`-dimensional affine
subspace. -/
theorem exists_affineSubspace_tendsto_of_isReducedGradientFlowSolution {n d N : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ)
    {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      ∀ j ∈ S, ∃ P ∈ affineSubspaces d (n - 1), ∀ k : Fin (n + 1), X_inf (j k) ∈ P :=
  let ⟨_, X_inf, _, hpot_zero, hlim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedGradientFlowSolution hκ.le hX
  ⟨X_inf, hlim, fun _ hj ↦ exists_affineSubspace_of_simplexVol_eq_zero hn hd
    (simplexVol_eq_zero_of_reducedPotential_eq_zero hn hκ hpot_zero hj)⟩

/-- Under `1 ≤ n`, `n ≤ d + 1`, `0 < κ`, permutation symmetry, and nonempty fibers, every
`IsReducedWeightedFlowSolution` converges to a limit configuration in which every simplex tuple
`j ∈ S` lies in an `(n - 1)`-dimensional affine subspace. -/
theorem exists_affineSubspace_tendsto_of_isReducedWeightedFlowSolution {n d N : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ)
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution n κ S X) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      ∀ j ∈ S, ∃ P ∈ affineSubspaces d (n - 1), ∀ k : Fin (n + 1), X_inf (j k) ∈ P :=
  let ⟨_, X_inf, _, hpot_zero, hlim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedWeightedFlowSolution hκ.le hS hcov hX
  ⟨X_inf, hlim, fun _ hj ↦ exists_affineSubspace_of_simplexVol_eq_zero hn hd
    (simplexVol_eq_zero_of_reducedPotential_eq_zero hn hκ hpot_zero hj)⟩

private lemma exists_affineSubspace_of_basepoint_nondeg {n d N : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 < κ) {S : Finset (Fin (n + 1) → Fin N)} {X_inf : Config d N}
    (hpot_zero : 2 * (n : ℝ) * reducedPotential n κ S X_inf = 0)
    (j : Fin n → Fin N) (hj : ∀ i : Fin N, i ∉ Set.range j → Fin.snoc j i ∈ S)
    (hnd : Affine.simplexVol (fun a : Fin ((n - 1) + 1) ↦
      X_inf (j (finCongr (Nat.sub_add_cancel hn) a))) ≠ 0) :
    ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X_inf i ∈ P := by
  let base : Fin ((n - 1) + 1) → EuclideanSpace ℝ (Fin d) :=
    fun a ↦ X_inf (j (finCongr (Nat.sub_add_cancel hn) a))
  have hbase_indep := (Affine.simplexVol_pos_iff base).mp
    (lt_of_le_of_ne (Affine.simplexVol_nonneg base) hnd.symm)
  refine ⟨affineSpan ℝ (Set.range base), ?_, fun i ↦ ?_⟩
  · rw [mem_affineSubspaces_iff]
    exact ⟨⟨base 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩, by
      rw [direction_affineSpan]; exact hbase_indep.finrank_vectorSpan (Fintype.card_fin _)⟩
  · by_cases hi : i ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hi
      exact subset_affineSpan ℝ _ ⟨finCongr (Nat.sub_add_cancel hn).symm b, by dsimp [base]; simp⟩
    · have hvol_snoc := simplexVol_eq_zero_of_reducedPotential_eq_zero hn hκ hpot_zero (hj i hi)
      let e : Fin (((n - 1) + 1) + 1) ≃ Fin (n + 1) :=
        finCongr (by omega : ((n - 1) + 1) + 1 = n + 1)
      have hcomp : (Fin.snoc base (X_inf i) :
          Fin (((n - 1) + 1) + 1) → EuclideanSpace ℝ (Fin d)) =
          (fun a : Fin (n + 1) ↦ X_inf ((Fin.snoc j i : Fin (n + 1) → Fin N) a)) ∘ e := by
        ext a c
        rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
        · simp [base, show e b.castSucc = (finCongr (Nat.sub_add_cancel hn) b).castSucc from by
            ext; simp [e]]
        · simp [show e (Fin.last ((n - 1) + 1)) = Fin.last n from by ext; simp [e]]
      exact mem_affineSpan_of_simplexVol_snoc_eq_zero hnd
        (by rw [hcomp, Affine.simplexVol_comp_equiv, hvol_snoc])

/-- Under `1 ≤ n`, `n ≤ d + 1`, `0 < κ`, and basepoint coverage `hj`, every
`IsReducedGradientFlowSolution` converges to a limit `X_inf` in which every `k ∈ S` lies in an
`(n - 1)`-dimensional affine subspace, and whenever the basepoint `(n - 1)`-simplex at `X_inf` has
nonzero volume all limit particles lie in a common `(n - 1)`-dimensional affine subspace. -/
theorem exists_affineSubspace_tendsto_of_basepoint_nondeg_gradient {n d N : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) {S : Finset (Fin (n + 1) → Fin N)}
    {X : ℝ → Config d N} (hX : IsReducedGradientFlowSolution n κ S X)
    (j : Fin n → Fin N) (hj : ∀ i : Fin N, i ∉ Set.range j → Fin.snoc j i ∈ S) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      (∀ k ∈ S, ∃ P ∈ affineSubspaces d (n - 1), ∀ a : Fin (n + 1), X_inf (k a) ∈ P) ∧
      (Affine.simplexVol (fun a : Fin ((n - 1) + 1) ↦
          X_inf (j (finCongr (Nat.sub_add_cancel hn) a))) ≠ 0 →
        ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X_inf i ∈ P) :=
  let ⟨_, X_inf, _, hpot_zero, hlim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedGradientFlowSolution hκ.le hX
  ⟨X_inf, hlim,
    fun _ hk ↦ exists_affineSubspace_of_simplexVol_eq_zero hn hd
      (simplexVol_eq_zero_of_reducedPotential_eq_zero hn hκ hpot_zero hk),
    fun hnd ↦ exists_affineSubspace_of_basepoint_nondeg hn hκ hpot_zero j hj hnd⟩

/-- Under `1 ≤ n`, `n ≤ d + 1`, `0 < κ`, permutation symmetry, nonempty fibers, and basepoint
coverage `hj`, every `IsReducedWeightedFlowSolution` converges to a limit `X_inf` in which every
`k ∈ S` lies in an `(n - 1)`-dimensional affine subspace, and whenever the basepoint `(n - 1)`-
simplex at `X_inf` has nonzero volume all limit particles lie in a common `(n - 1)`-dimensional
affine subspace. -/
theorem exists_affineSubspace_tendsto_of_basepoint_nondeg_weighted {n d N : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ d + 1) {κ : ℝ} (hκ : 0 < κ) {S : Finset (Fin (n + 1) → Fin N)}
    (hS : IsPermSymmetricSimplices S) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution n κ S X)
    (j : Fin n → Fin N) (hj : ∀ i : Fin N, i ∉ Set.range j → Fin.snoc j i ∈ S) :
    ∃ X_inf : Config d N, Tendsto X atTop (𝓝 X_inf) ∧
      (∀ k ∈ S, ∃ P ∈ affineSubspaces d (n - 1), ∀ a : Fin (n + 1), X_inf (k a) ∈ P) ∧
      (Affine.simplexVol (fun a : Fin ((n - 1) + 1) ↦
          X_inf (j (finCongr (Nat.sub_add_cancel hn) a))) ≠ 0 →
        ∃ P ∈ affineSubspaces d (n - 1), ∀ i : Fin N, X_inf i ∈ P) :=
  let ⟨_, X_inf, _, hpot_zero, hlim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedWeightedFlowSolution hκ.le hS hcov hX
  ⟨X_inf, hlim,
    fun _ hk ↦ exists_affineSubspace_of_simplexVol_eq_zero hn hd
      (simplexVol_eq_zero_of_reducedPotential_eq_zero hn hκ hpot_zero hk),
    fun hnd ↦ exists_affineSubspace_of_basepoint_nondeg hn hκ hpot_zero j hj hnd⟩

private lemma consensus_tendsto_of_n_eq_one {d N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {S : Finset (Fin 2 → Fin N)} {X : ℝ → Config d N} {X_inf : Config d N}
    (hlim : Tendsto X atTop (𝓝 X_inf))
    (hpot_zero : 2 * (1 : ℕ) * reducedPotential 1 κ S X_inf = 0)
    (j₀ : Fin N) (hj₀ : ∀ i : Fin N, i ≠ j₀ → ![j₀, i] ∈ S) :
    ∃ x_inf : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin N, Tendsto (fun t ↦ X t i) atTop (𝓝 x_inf)) ∧
        ∃ P ∈ affineSubspaces d 0, x_inf ∈ P := by
  have hcons : ∀ i : Fin N, X_inf i = X_inf j₀ := fun i ↦ by
    by_cases hi : i = j₀
    · rw [hi]
    · have hvol := simplexVol_eq_zero_of_reducedPotential_eq_zero le_rfl hκ hpot_zero (hj₀ i hi)
      rw [Affine.simplexVol_one] at hvol
      exact (dist_eq_zero.mp hvol).symm
  refine ⟨X_inf j₀, fun i ↦ ?_, AffineSubspace.mk' (X_inf j₀) ⊥, ?_,
    AffineSubspace.self_mem_mk' _ _⟩
  · have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
      i).continuous.tendsto X_inf |>.comp hlim
    simpa only [Function.comp_def, PiLp.proj_apply, hcons i] using hproj
  · rw [mem_affineSubspaces_iff]
    exact ⟨⟨X_inf j₀, AffineSubspace.self_mem_mk' _ _⟩, by simp [AffineSubspace.direction_mk']⟩

/-- Unconditional global consensus for `n = 1` reduced gradient flows under star coverage from a
base vertex `j₀`. -/
theorem exists_consensus_tendsto_of_isReducedGradientFlowSolution_one {d N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {S : Finset (Fin 2 → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution 1 κ S X)
    (j₀ : Fin N) (hj₀ : ∀ i : Fin N, i ≠ j₀ → ![j₀, i] ∈ S) :
    ∃ x_inf : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin N, Tendsto (fun t ↦ X t i) atTop (𝓝 x_inf)) ∧
        ∃ P ∈ affineSubspaces d 0, x_inf ∈ P :=
  let ⟨_, _, _, hpot_zero, hlim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedGradientFlowSolution hκ.le hX
  consensus_tendsto_of_n_eq_one hκ hlim hpot_zero j₀ hj₀

/-- Unconditional global consensus for `n = 1` fiber-weighted reduced flows under star coverage from
a base vertex `j₀`. -/
theorem exists_consensus_tendsto_of_isReducedWeightedFlowSolution_one {d N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {S : Finset (Fin 2 → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution 1 κ S X)
    (j₀ : Fin N) (hj₀ : ∀ i : Fin N, i ≠ j₀ → ![j₀, i] ∈ S) :
    ∃ x_inf : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin N, Tendsto (fun t ↦ X t i) atTop (𝓝 x_inf)) ∧
        ∃ P ∈ affineSubspaces d 0, x_inf ∈ P :=
  let ⟨_, _, _, hpot_zero, hlim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_isReducedWeightedFlowSolution hκ.le hS hcov hX
  consensus_tendsto_of_n_eq_one hκ hlim hpot_zero j₀ hj₀

end ReducedAffineCollapse

/-! ### 3. Permutation orbits and basepoint-closure combinatorics -/

section BasepointOrbitCombinatorics

/-- The permutation orbit of an `m`-tuple `j : Fin m → Fin N`. -/
def orbitFinset {m N : ℕ} (j : Fin m → Fin N) : Finset (Fin m → Fin N) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin m) ↦ j ∘ σ

/-- Definitional unfolding of `orbitFinset`. -/
theorem orbitFinset_def {m N : ℕ} (j : Fin m → Fin N) :
    orbitFinset j = Finset.univ.image fun σ : Equiv.Perm (Fin m) ↦ j ∘ σ :=
  rfl

/-- Membership characterization for `orbitFinset`. -/
@[simp, grind =]
theorem mem_orbitFinset_iff {m N : ℕ} {j k : Fin m → Fin N} :
    k ∈ orbitFinset j ↔ ∃ σ : Equiv.Perm (Fin m), j ∘ σ = k := by
  simp [orbitFinset_def]

/-- Every permutation orbit `orbitFinset j` of an `(n + 1)`-tuple is permutation-symmetric. -/
theorem orbitFinset_isPermSymmetric {n N : ℕ} (j : Fin (n + 1) → Fin N) :
    IsPermSymmetricSimplices (orbitFinset j) := fun k τ hk ↦ by
  rw [mem_orbitFinset_iff] at hk ⊢
  obtain ⟨σ, rfl⟩ := hk
  exact ⟨σ * τ, rfl⟩

/-- Every permutation orbit `orbitFinset j` has cardinality at most `m!`. -/
theorem card_orbitFinset_le {m N : ℕ} (j : Fin m → Fin N) : (orbitFinset j).card ≤ m.factorial := by
  rw [orbitFinset_def]
  exact Finset.card_image_le.trans (by simp [Fintype.card_perm])

/-- When `j : Fin m → Fin N` is injective, `(orbitFinset j).card = m!`. -/
theorem card_orbitFinset_of_injective {m N : ℕ} {j : Fin m → Fin N} (hj : Function.Injective j) :
    (orbitFinset j).card = m.factorial := by
  rw [orbitFinset_def, Finset.card_image_of_injective
    (f := fun σ : Equiv.Perm (Fin m) ↦ j ∘ σ)
    (Finset.univ : Finset (Equiv.Perm (Fin m)))
    fun (σ₁ σ₂ : Equiv.Perm (Fin m)) h ↦ Equiv.ext fun a ↦ hj (congrFun h a)]
  simp [Fintype.card_perm]

/-- The permutation-closed simplex set generated by extending each `j ∈ B` with `i ∉ range j`. -/
def basepointClosureSimplices {n N : ℕ} (B : Finset (Fin n → Fin N)) :
    Finset (Fin (n + 1) → Fin N) :=
  B.biUnion fun j ↦ (Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j).biUnion fun i ↦
    orbitFinset (Fin.snoc j i)

/-- Definitional unfolding of `basepointClosureSimplices`. -/
theorem basepointClosureSimplices_def {n N : ℕ} (B : Finset (Fin n → Fin N)) :
    basepointClosureSimplices B =
      B.biUnion fun j ↦ (Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j).biUnion fun i ↦
        orbitFinset (Fin.snoc j i) :=
  rfl

/-- Membership characterization for `basepointClosureSimplices`. -/
@[simp, grind =]
theorem mem_basepointClosureSimplices_iff {n N : ℕ} {B : Finset (Fin n → Fin N)}
    {k : Fin (n + 1) → Fin N} : k ∈ basepointClosureSimplices B ↔
      ∃ j ∈ B, ∃ i : Fin N, i ∉ Set.range j ∧ k ∈ orbitFinset (Fin.snoc j i) := by
  simp [basepointClosureSimplices_def]

/-- `basepointClosureSimplices B` is always permutation-symmetric. -/
theorem basepointClosureSimplices_isPermSymmetric {n N : ℕ} (B : Finset (Fin n → Fin N)) :
    IsPermSymmetricSimplices (basepointClosureSimplices B) := fun k σ hk ↦ by
  rw [mem_basepointClosureSimplices_iff] at hk ⊢
  obtain ⟨j, hj, i, hi, hk_orb⟩ := hk
  exact ⟨j, hj, i, hi, orbitFinset_isPermSymmetric (Fin.snoc j i) k σ hk_orb⟩

/-- Extending `j ∈ B` by `i ∉ Set.range j` lies in `basepointClosureSimplices B`. -/
theorem snoc_mem_basepointClosureSimplices {n N : ℕ} {B : Finset (Fin n → Fin N)}
    {j : Fin n → Fin N} (hj : j ∈ B) {i : Fin N} (hi : i ∉ Set.range j) :
    Fin.snoc j i ∈ basepointClosureSimplices B :=
  mem_basepointClosureSimplices_iff.mpr ⟨j, hj, i, hi, mem_orbitFinset_iff.mpr ⟨1, rfl⟩⟩

private lemma card_filter_notMem_range_of_injective {n N : ℕ} {j : Fin n → Fin N}
    (hj : Function.Injective j) :
    (Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j).card = N - n := by
  rw [show (Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j) = (Finset.univ.image j)ᶜ from by
    ext i; simp, Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hj,
    Finset.card_univ, Fintype.card_fin]

private lemma injective_snoc {n N : ℕ} {j : Fin n → Fin N} (hj : Function.Injective j)
    {i : Fin N} (hi : i ∉ Set.range j) : Function.Injective (Fin.snoc j i) := fun a b hab ↦ by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc] at hab; rw [hj hab]
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact False.elim (hi ⟨a', hab⟩)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact False.elim (hi ⟨b', hab.symm⟩)
  · rfl

/-- Cardinality bound `(basepointClosureSimplices B).card ≤ B.card * (n + 1)! * (N - n)`. -/
theorem card_basepointClosureSimplices_le {n N : ℕ} {B : Finset (Fin n → Fin N)}
    (hB : ∀ j ∈ B, Function.Injective j) :
    (basepointClosureSimplices B).card ≤ B.card * (n + 1).factorial * (N - n) := by
  rw [basepointClosureSimplices_def]
  calc
    (B.biUnion fun j ↦ (Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j).biUnion fun i ↦
        orbitFinset (Fin.snoc j i)).card
        ≤ ∑ j ∈ B, ((Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j).biUnion fun i ↦
            orbitFinset (Fin.snoc j i)).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ B, (N - n) * (n + 1).factorial := Finset.sum_le_sum fun j hj ↦
          Finset.card_biUnion_le.trans <|
            (Finset.sum_le_sum fun i _ ↦ card_orbitFinset_le _).trans_eq
              (by
                rw [Finset.sum_const, smul_eq_mul,
                  card_filter_notMem_range_of_injective (hB j hj)])
    _ = B.card * (n + 1).factorial * (N - n) := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- Exact cardinality `(basepointClosureSimplices {j₀}).card = (n + 1)! * (N - n)`. -/
theorem card_basepointClosureSimplices_singleton {n N : ℕ} {j₀ : Fin n → Fin N}
    (hj₀ : Function.Injective j₀) :
    (basepointClosureSimplices ({j₀} : Finset (Fin n → Fin N))).card =
      (n + 1).factorial * (N - n) := by
  let I : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i ∉ Set.range j₀
  have hdisj : Set.PairwiseDisjoint (I : Set (Fin N)) fun i ↦ orbitFinset (Fin.snoc j₀ i) := by
    intro i₁ hi₁ i₂ _ hne
    change Disjoint (orbitFinset (Fin.snoc j₀ i₁)) (orbitFinset (Fin.snoc j₀ i₂))
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_orbitFinset_iff] at hk₁ hk₂
    obtain ⟨σ₁, rfl⟩ := hk₁
    obtain ⟨σ₂, hσ⟩ := hk₂
    obtain ⟨a, ha⟩ : i₁ ∈ Set.range (Fin.snoc j₀ i₂ ∘ σ₂) := by
      rw [hσ]
      exact ⟨σ₁⁻¹ (Fin.last n), by simp⟩
    rcases Fin.eq_castSucc_or_eq_last (σ₂ a) with ⟨b, hb⟩ | hb
    · rw [Function.comp_apply, hb, Fin.snoc_castSucc] at ha
      exact (Finset.mem_filter.mp hi₁).2 ⟨b, ha⟩
    · rw [Function.comp_apply, hb, Fin.snoc_last] at ha
      exact hne ha.symm
  rw [show basepointClosureSimplices ({j₀} : Finset (Fin n → Fin N)) =
      I.biUnion fun i ↦ orbitFinset (Fin.snoc j₀ i) from by ext k; simp [I],
    Finset.card_biUnion hdisj, Finset.sum_congr rfl fun i hi ↦
      card_orbitFinset_of_injective (injective_snoc hj₀ (Finset.mem_filter.mp hi).2),
    Finset.sum_const, smul_eq_mul, card_filter_notMem_range_of_injective hj₀, mul_comm]

/-- When `B` contains `j₀` avoiding `i₀`, every fiber of `basepointClosureSimplices B` is
nonempty. -/
theorem simplicialFiber_basepointClosureSimplices_nonempty {n N : ℕ}
    {B : Finset (Fin n → Fin N)} (hmem : ∃ j₀ ∈ B, ∃ i₀ : Fin N, i₀ ∉ Set.range j₀)
    (i : Fin N) : (simplicialFiber (basepointClosureSimplices B) i).Nonempty := by
  obtain ⟨j₀, hj₀, i₀, hi₀⟩ := hmem
  by_cases hi : i ∈ Set.range j₀
  · obtain ⟨a, rfl⟩ := hi
    let σ := Equiv.swap a.castSucc (Fin.last n)
    let k := Fin.snoc j₀ i₀ ∘ σ
    have hk_mem : k ∈ basepointClosureSimplices B :=
      basepointClosureSimplices_isPermSymmetric B _ σ (snoc_mem_basepointClosureSimplices hj₀ hi₀)
    rw [← show Fin.snoc (Fin.init k) (j₀ a) = k from by
      ext b; rcases Fin.eq_castSucc_or_eq_last b with ⟨c, rfl⟩ | rfl <;> simp [Fin.init, k, σ]]
      at hk_mem
    exact ⟨Fin.init k, mem_simplicialFiber_iff.mpr hk_mem⟩
  · exact ⟨j₀, mem_simplicialFiber_iff.mpr (snoc_mem_basepointClosureSimplices hj₀ hi)⟩

end BasepointOrbitCombinatorics

end Papers.arxiv_2211_13001
