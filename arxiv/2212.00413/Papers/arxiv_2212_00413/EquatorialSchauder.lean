/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.EquatorialGreenSolver
public import Papers.arxiv_2212_00413.HolderBanachSpace
import PaperLib.Analysis.NonlinearPotentialPDE.BallDirichletSolver
import PaperLib.Analysis.NonlinearPotentialPDE.BallSchauderEstimate
import PaperLib.Analysis.NonlinearPotentialPDE.BallHolderSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.Holder.Normed

/-!
# Global Equatorial $C^{2+\alpha}$ Schauder Solvability and Pullback Estimates for $Z_2$

This module establishes global zero-boundary $C^{2+\alpha}(\overline{D})$ Schauder solvability and
a priori estimates on the equatorial unit ball $D = B_1(0) \subset \mathbb{R}^{N-1}$, sharp
pullback and restriction bounds between $C^{k+\alpha}(\overline{D})$ and
$C^{k+\alpha}(\overline{B})$ via `liftEquatorialFn` and `restrictEquatorialFn`, and the weighted
equatorial Hessian estimate for $Z_2$ in Section 3 of Kan–Magnanini–Onodera.

## Main declarations

* `Papers.arxiv_2212_00413.exists_zeroBdry_poisson_ckHolder_two`: global zero-Dirichlet
  $C^{2+\alpha}(\overline{B}_1)$ solvability and Schauder estimate for $-\Delta Z_2 = f$ on
  $\mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 1)$).
* `Papers.arxiv_2212_00413.exists_equatorialPoisson_zero_ckHolder_two`,
  `Papers.arxiv_2212_00413.exists_equatorialPoisson_zero_ckHolderNorm_two_le`: existence and
  uniqueness-transferred $C^{2+\alpha}(\overline{D})$ estimate for `IsEquatorialPoissonSolution f 0`
  ($N \ge 2$).
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_liftEquatorialFn`,
  `Papers.arxiv_2212_00413.memCkHolderClosedBall_one_liftEquatorialFn`,
  `Papers.arxiv_2212_00413.ckHolderNorm_liftEquatorialFn`,
  `Papers.arxiv_2212_00413.memCkHolderClosedBall_restrictEquatorialFn`: isometric pullback and
  contractive restriction on closed-ball Hölder spaces.
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_zero_partialLastClosedBall`: normal-derivative
  $C^\alpha(\overline{B})$ bound $|\partial_{x_N} w|_{\alpha,\overline{B}} \le
  |w|_{1+\alpha,\overline{B}}$.
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_weightedEqHessExt_of_two`,
  `Papers.arxiv_2212_00413.exists_weightedEqHessHolderNorm_liftEquatorialFn_le`,
  `Papers.arxiv_2212_00413.exists_equatorialPoisson_Z2_le`: weighted equatorial Hessian bound and
  combined $Z_2$ estimate (3.4).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 3
 (lines 1144–1145 and 1186–1193).

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Laplacian NNReal

/-! ### Private Bridge Helpers to Ball Schauder Spaces -/

private def negClosedBallHolder {n : ℕ} {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemCkHolderClosedBall 1 0 (α : ℝ) f) :
    TauCeti.HolderSpace α
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ := by
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hneg : MemCkHolderClosedBall 1 0 (α : ℝ) (fun x ↦ -f x) := memCkHolderClosedBall_neg hf
  have hcont : ContinuousOn (fun x ↦ -f x) S :=
    ((memCkHolderClosedBall_def 1 0 (α : ℝ) _).mp hneg).2.2.1.continuousOn
  let gC : C(S, ℝ) :=
    ⟨fun x : S ↦ -f x.1, hcont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  let gB : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact gC
  refine TauCeti.HolderSpace.ofBoundedContinuousFunction gB
    (show MemHolder α gB from ⟨(holderSeminormOn (α : ℝ) S (fun x ↦ -f x)).toNNReal, fun x y ↦ ?_⟩)
  obtain ⟨K, hK⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hneg
  have hK' : HolderOnWith K α (fun x ↦ -f x) S :=
    (Subtype.ext rfl : (⟨(α : ℝ), hα0.le⟩ : ℝ≥0) = α) ▸ hK
  have hH := holderOnWith_holderSeminormOn hα0 ⟨K, hK'⟩
  rw [BoundedContinuousFunction.mkOfCompact_apply, BoundedContinuousFunction.mkOfCompact_apply]
  change edist (-f x.1) (-f y.1) ≤ _
  rw [Subtype.edist_eq]
  exact hH x.1 x.2 y.1 y.2

private theorem negClosedBallHolder_apply {n : ℕ} {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemCkHolderClosedBall 1 0 (α : ℝ) f)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    negClosedBallHolder hα0 hα1 hf x = -f x.1 := by
  dsimp only [negClosedBallHolder]
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.mkOfCompact_apply]
  rfl

private theorem norm_negClosedBallHolder_le {n : ℕ} {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemCkHolderClosedBall 1 0 (α : ℝ) f) :
    ‖negClosedBallHolder hα0 hα1 hf‖ ≤ holderNormOn (α : ℝ) (Metric.closedBall 0 1) f := by
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hf_cont : ContinuousOn f S :=
    ((memCkHolderClosedBall_def 1 0 (α : ℝ) f).mp hf).2.2.1.continuousOn
  have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hf_cont
  obtain ⟨K, hK₀⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp (memCkHolderClosedBall_neg hf)
  have hK₀' : HolderOnWith K α (fun x ↦ -f x) S :=
    (Subtype.ext rfl : (⟨(α : ℝ), hα0.le⟩ : ℝ≥0) = α) ▸ hK₀
  have hH := holderOnWith_holderSeminormOn hα0 ⟨K, hK₀'⟩
  have hK : HolderWith (holderSeminormOn (α : ℝ) S f).toNNReal α
      (negClosedBallHolder hα0 hα1 hf : S → ℝ) := fun x y ↦ by
    rw [negClosedBallHolder_apply, negClosedBallHolder_apply, Subtype.edist_eq,
      ← holderSeminormOn_neg (α : ℝ) S f]
    exact hH x.1 x.2 y.1 y.2
  refine (TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
    (M := supNormOn S f) (supNormOn_nonneg S f) (fun x ↦ ?_) hK).trans ?_
  · rw [negClosedBallHolder_apply, Real.norm_eq_abs, abs_neg]
    exact abs_le_supNormOn hbdd x.2
  · rw [Real.coe_toNNReal _ (holderSeminormOn_nonneg (α : ℝ) S f), holderNormOn_def]

private theorem memCkHolderClosedBall_two_ballC2Extend {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (u₀ : TauCeti.PDE.BallC2HolderSpace α n) :
    MemCkHolderClosedBall 1 2 (α : ℝ) u₀.extend ∧
      ckHolderNorm 1 2 (α : ℝ) u₀.extend ≤
        ((multiIndicesLe (n + 1) 2).card + (multiIndicesEq (n + 1) 2).card : ℝ) * ‖u₀‖ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.closedBall (0 : E) 1
  let B := Metric.ball (0 : E) 1
  let J : E → FormalMultilinearSeries ℝ E ℝ := fun x m ↦
    match m with
    | 0 => (continuousMultilinearCurryFin0 ℝ E ℝ).symm (u₀.extend x)
    | 1 => (continuousMultilinearCurryFin1 ℝ E ℝ).symm (u₀.extendFDeriv x)
    | 2 => (TauCeti.continuousMultilinearCurryFin2 ℝ E ℝ).symm (u₀.extendSecondFDeriv x)
    | _ + 3 => 0
  have hJ_c : ∀ m ≤ 2, ContinuousOn (fun x ↦ J x m) S := fun m hm ↦ by
    rcases m with _ | _ | _ | m
    · exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp
        u₀.continuous_extend).continuousOn
    · exact ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.continuous.comp
        u₀.continuous_extendFDeriv).continuousOn
    · exact ((TauCeti.continuousMultilinearCurryFin2 ℝ E ℝ).symm.continuous.comp
        u₀.continuous_extendSecondFDeriv).continuousOn
    · omega
  have hJ_eq : ∀ m ≤ 2, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u₀.extend) B :=
    fun m hm x hx ↦ by
      have hx_cl : x ∈ S := ball_subset_closedBall hx
      rcases m with _ | _ | _ | m
      · ext v; simp [J, iteratedFDeriv_zero_apply]
      · ext v; dsimp only [J]
        rw [continuousMultilinearCurryFin1_symm_apply, iteratedFDeriv_one_apply,
          u₀.fderiv_extend_eq hx, u₀.extendFDeriv_of_mem hx_cl]
      · ext v; dsimp only [J]
        rw [TauCeti.continuousMultilinearCurryFin2_symm_apply, iteratedFDeriv_two_apply,
          u₀.fderiv_fderiv_extend_eq hx, u₀.extendSecondFDeriv_of_mem hx_cl]
      · omega
  have hcd : ContDiffOn ℝ 2 u₀.extend S :=
    (hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn one_pos u₀.contDiffOn_extend
      u₀.continuous_extend.continuousOn hJ_c hJ_eq).contDiffOn
  have hiter_eq : ∀ {m : ℕ} (hm : m ≤ 2) {x : E} (hx : x ∈ S),
      iteratedFDerivWithin ℝ m u₀.extend S x = J x m := fun {_} hm {_} hx ↦
    iteratedFDerivWithin_closedBall_eq_of_continuous_jet one_pos u₀.contDiffOn_extend
      u₀.continuous_extend.continuousOn hJ_c hJ_eq hm hx
  have hJ_norm : ∀ {m : ℕ} (hm : m ≤ 2) {x : E} (hx : x ∈ S), ‖J x m‖ ≤ ‖u₀‖ := by
    intro m hm x hx
    rcases m with _ | _ | _ | m
    · dsimp only [J]; rw [LinearIsometryEquiv.norm_map, u₀.extend_of_mem hx]
      exact (u₀.toBCF.norm_coe_le_norm ⟨x, hx⟩).trans u₀.norm_toBCF_le
    · dsimp only [J]; rw [LinearIsometryEquiv.norm_map, u₀.extendFDeriv_of_mem hx]
      exact (u₀.fderivBCF.norm_coe_le_norm ⟨x, hx⟩).trans u₀.norm_fderivBCF_le
    · dsimp only [J]; rw [LinearIsometryEquiv.norm_map, u₀.extendSecondFDeriv_of_mem hx]
      exact (TauCeti.HolderSpace.norm_apply_le u₀.secondFDeriv ⟨x, hx⟩).trans
        u₀.norm_secondFDeriv_le
    · omega
  have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : E) (w : Fin m₁ → E),
      iteratedFDerivWithin ℝ m₁ u₀.extend S x w =
        iteratedFDerivWithin ℝ m₂ u₀.extend S x (w ∘ Fin.cast hm.symm) := by
    rintro m₁ _ rfl x w; rfl
  have hHold_two : ∀ γ ∈ multiIndicesEq (n + 1) 2,
      HolderOnWith ‖u₀‖.toNNReal α (multiDerivWithin γ u₀.extend S) S := fun γ hγ ↦ by
    have hord : multiOrder γ = 2 := mem_multiIndicesEq.mp hγ
    let v : Fin 2 → E := multiIndexTuple γ ∘ Fin.cast hord.symm
    have hv0 : ‖v 0‖ = 1 := norm_multiIndexTuple γ _
    have hv1 : ‖v 1‖ = 1 := norm_multiIndexTuple γ _
    have hval : ∀ {x : E} (hx : x ∈ S),
        multiDerivWithin γ u₀.extend S x = u₀.secondFDeriv ⟨x, hx⟩ (v 0) (v 1) := fun hx ↦ by
      rw [multiDerivWithin_def, hcast hord _ (multiIndexTuple γ), hiter_eq le_rfl hx]
      dsimp only [J]
      rw [TauCeti.continuousMultilinearCurryFin2_symm_apply, u₀.extendSecondFDeriv_of_mem hx]
    refine holderOnWith_of_forall_abs_sub_le (norm_nonneg u₀) fun x hx y hy ↦ ?_
    rw [hval hx, hval hy]
    have hsub : u₀.secondFDeriv ⟨x, hx⟩ (v 0) (v 1) - u₀.secondFDeriv ⟨y, hy⟩ (v 0) (v 1) =
        (u₀.secondFDeriv ⟨x, hx⟩ - u₀.secondFDeriv ⟨y, hy⟩) (v 0) (v 1) := by simp
    rw [hsub, ← Real.norm_eq_abs]
    have hop1 := ((u₀.secondFDeriv ⟨x, hx⟩ - u₀.secondFDeriv ⟨y, hy⟩) (v 0)).le_opNorm (v 1)
    have hop0 := (u₀.secondFDeriv ⟨x, hx⟩ - u₀.secondFDeriv ⟨y, hy⟩).le_opNorm (v 0)
    rw [hv1, mul_one] at hop1
    rw [hv0, mul_one] at hop0
    have hdist_le : dist (u₀.secondFDeriv ⟨x, hx⟩) (u₀.secondFDeriv ⟨y, hy⟩) ≤
        ‖u₀.secondFDeriv‖ * dist x y ^ (α : ℝ) := by
      simpa only [Subtype.dist_eq, coe_nnNorm] using
        (TauCeti.HolderSpace.holderWith_nnnorm u₀.secondFDeriv).dist_le ⟨x, hx⟩ ⟨y, hy⟩
    calc ‖(u₀.secondFDeriv ⟨x, hx⟩ - u₀.secondFDeriv ⟨y, hy⟩) (v 0) (v 1)‖
        ≤ ‖u₀.secondFDeriv ⟨x, hx⟩ - u₀.secondFDeriv ⟨y, hy⟩‖ := hop1.trans hop0
      _ = dist (u₀.secondFDeriv ⟨x, hx⟩) (u₀.secondFDeriv ⟨y, hy⟩) := (dist_eq_norm _ _).symm
      _ ≤ ‖u₀.secondFDeriv‖ * dist x y ^ (α : ℝ) := hdist_le
      _ ≤ ‖u₀‖ * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right u₀.norm_secondFDeriv_le (Real.rpow_nonneg dist_nonneg _)
  refine ⟨(memCkHolderClosedBall_def 1 2 (α : ℝ) u₀.extend).mpr
    ⟨hα0.le, hα1, hcd, fun hα' γ hγ ↦
      ⟨‖u₀‖.toNNReal, (Subtype.ext rfl : α = ⟨(α : ℝ), hα'.le⟩) ▸ hHold_two γ hγ⟩⟩, ?_⟩
  rw [ckHolderNorm_def]
  simp only [hα0, ↓reduceIte]
  have hsup_sum : ∑ γ ∈ multiIndicesLe (n + 1) 2, supNormOn S (multiDerivWithin γ u₀.extend S) ≤
      (multiIndicesLe (n + 1) 2).card * ‖u₀‖ := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (multiIndicesLe (n + 1) 2) _ ‖u₀‖
      fun γ hγ ↦ supNormOn_le_of_forall (norm_nonneg u₀) fun x hx ↦
        (abs_multiDerivWithin_le_iteratedFDerivWithin γ u₀.extend S x).trans
          ((hiter_eq (mem_multiIndicesLe.mp hγ) hx).symm ▸ hJ_norm (mem_multiIndicesLe.mp hγ) hx)
  have hsemi_sum : ∑ γ ∈ multiIndicesEq (n + 1) 2,
        holderSeminormOn (α : ℝ) S (multiDerivWithin γ u₀.extend S) ≤
      (multiIndicesEq (n + 1) 2).card * ‖u₀‖ := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (multiIndicesEq (n + 1) 2) _ ‖u₀‖
      fun γ hγ ↦ (holderSeminormOn_le_of_holderOnWith (hHold_two γ hγ)).trans_eq
        (Real.coe_toNNReal _ (norm_nonneg u₀))
  linarith

end Papers.arxiv_2212_00413

end

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Laplacian NNReal

variable {N : ℕ}

/-! ### Global Zero-Boundary $C^{2+\alpha}$ Schauder Solvability and Estimate on $D$ -/

/-- **Global zero-Dirichlet $C^{2+\alpha}(\overline{B}_1)$ Schauder solvability and a priori
estimate**: for $d \ge 1$ and $\alpha \in (0, 1)$, there exists $C > 0$ depending only on $d$ and
$\alpha$ such that every $f \in C^\alpha(\overline{B}_1)$ admits a solution
$Z_2 \in C^{2+\alpha}(\overline{B}_1)$ of $-\Delta Z_2 = f$ in $B_1$, $Z_2 = 0$ on $\partial B_1$,
with $|Z_2|_{2+\alpha,\overline{B}_1} \le C\, |f|_{\alpha,\overline{B}_1}$. -/
theorem exists_zeroBdry_poisson_ckHolder_two {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      MemCkHolderClosedBall 1 0 α f →
        ∃ Z₂ : EuclideanSpace ℝ (Fin d) → ℝ,
          MemCkHolderClosedBall 1 2 α Z₂ ∧
            (∀ x' ∈ Metric.ball 0 1, -Δ Z₂ x' = f x') ∧
            (∀ x' ∈ Metric.sphere 0 1, Z₂ x' = 0) ∧
            ckHolderNorm 1 2 α Z₂ ≤ C * holderNormOn α (Metric.closedBall 0 1) f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let α_nn : ℝ≥0 := ⟨α, hα0.le⟩
  have hα_nn : (0 : ℝ≥0) < α_nn := by exact_mod_cast hα0
  have hα1_nn : α_nn < 1 := by exact_mod_cast hα1
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.closedBall (0 : E) 1
  obtain ⟨C_ap, hC_ap0, hap⟩ := TauCeti.PDE.exists_ballSchauder_zeroOrder_apriori
    (n := n) (α := α_nn) hα_nn hα1_nn zero_lt_one zero_lt_one
  set K_card : ℝ := (multiIndicesLe (n + 1) 2).card + (multiIndicesEq (n + 1) 2).card + 1
  set C : ℝ := K_card * (C_ap + 1)
  refine ⟨C, by positivity, fun {f} hf ↦ ?_⟩
  let f_H := negClosedBallHolder (α := α_nn) hα0 hα1 hf
  obtain ⟨u, hu_eq⟩ := TauCeti.PDE.ballLaplacianZeroOpCLM_surjective
    (n := n) (α := α_nn) hα_nn hα1_nn f_H
  have hId : ∀ (x : S) (ξ : E),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun i j : Fin (n + 1) ↦
          (if i = j then (1 : TauCeti.HolderSpace α_nn S ℝ) else 0) x).toQuadraticForm' ξ :=
    fun x ξ ↦ by
      rw [one_mul, Matrix.toQuadraticForm'_apply, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have h0_le : ‖(0 : TauCeti.HolderSpace α_nn S ℝ)‖ ≤ 1 := norm_zero.trans_le zero_le_one
  have hLapEq : TauCeti.PDE.ballEllipticZeroOpCLM hα1_nn.le
      (fun i j ↦ if i = j then (1 : TauCeti.HolderSpace α_nn S ℝ) else 0)
      (fun _ ↦ 0) 0 u = TauCeti.PDE.ballLaplacianZeroOpCLM hα1_nn.le u := by
    refine TauCeti.HolderSpace.ext fun x ↦ ?_
    rw [TauCeti.PDE.ballEllipticZeroOpCLM_apply, TauCeti.PDE.ballLaplacianZeroOpCLM_apply]
    have hdiag : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1),
          (if i = j then (1 : TauCeti.HolderSpace α_nn S ℝ) else 0) x *
            u.toBallC2.secondFDeriv x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        u.toBallC2.secondFDeriv x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hdiag]
  have hu_norm : ‖u‖ ≤ C_ap * ‖f_H‖ := by
    have h := hap hId (fun i j ↦ by by_cases hij : i = j <;> simp [hij])
      (fun _ ↦ h0_le) h0_le (fun _ ↦ by simp) u
    rwa [hLapEq, hu_eq] at h
  obtain ⟨hZ₂_mem, hZ₂_norm⟩ :=
    memCkHolderClosedBall_two_ballC2Extend (α := α_nn) hα0 hα1 u.toBallC2
  rw [u.norm_toBallC2] at hZ₂_norm
  refine ⟨u.toBallC2.extend, hZ₂_mem, ?_, ?_, ?_⟩
  · intro x' hx'
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) x']
    have hsum : (∑ i : Fin (n + 1),
        iteratedFDeriv ℝ 2 u.toBallC2.extend x'
          ![(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i,
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i]) =
        TauCeti.PDE.ballLaplacianZeroOpCLM hα1_nn.le u ⟨x', ball_subset_closedBall hx'⟩ := by
      rw [TauCeti.PDE.ballLaplacianZeroOpCLM_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [EuclideanSpace.basisFun_apply]
      rw [iteratedFDeriv_two_apply, u.toBallC2.fderiv_fderiv_extend_eq hx']
      rfl
    have hval : f_H ⟨x', ball_subset_closedBall hx'⟩ = -f x' :=
      negClosedBallHolder_apply (α := α_nn) hα0 hα1 hf ⟨x', ball_subset_closedBall hx'⟩
    rw [hsum, hu_eq, hval, neg_neg]
  · intro x' hx'
    have hx_cl : x' ∈ S := sphere_subset_closedBall hx'
    rw [u.toBallC2.extend_of_mem hx_cl]
    exact u.eq_zero_of_norm_eq_one ⟨x', hx_cl⟩ (mem_sphere_zero_iff_norm.mp hx')
  · have hfH_le := norm_negClosedBallHolder_le (α := α_nn) hα0 hα1 hf
    have hu_le : ‖u‖ ≤ (C_ap + 1) * holderNormOn α S f := calc
      ‖u‖ ≤ C_ap * ‖f_H‖ := hu_norm
      _ ≤ (C_ap + 1) * ‖f_H‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f_H)
      _ ≤ (C_ap + 1) * holderNormOn α S f :=
          mul_le_mul_of_nonneg_left hfH_le (by positivity)
    have hK_le : ((multiIndicesLe (n + 1) 2).card + (multiIndicesEq (n + 1) 2).card : ℝ) ≤
        K_card := by dsimp only [K_card]; linarith
    calc ckHolderNorm 1 2 α u.toBallC2.extend
        ≤ K_card * ‖u‖ := hZ₂_norm.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg u))
      _ ≤ K_card * ((C_ap + 1) * holderNormOn α S f) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = C * holderNormOn α S f := by dsimp only [C]; ring

/-- Zero-boundary equatorial Poisson solvability in $C^{2+\alpha}(\overline{D})$ ($N \ge 2$,
$\alpha \in (0, 1)$). -/
theorem exists_equatorialPoisson_zero_ckHolder_two (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemCkHolderClosedBall 1 0 α f →
        ∃ Z₂ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ,
          IsEquatorialPoissonSolution f 0 Z₂ ∧
            MemCkHolderClosedBall 1 2 α Z₂ ∧
            ckHolderNorm 1 2 α Z₂ ≤ C * holderNormOn α (Metric.closedBall 0 1) f := by
  obtain ⟨C, hC, hsol⟩ := exists_zeroBdry_poisson_ckHolder_two (d := N - 1) (by omega) hα0 hα1
  refine ⟨C, hC, fun {f} hf ↦ ?_⟩
  obtain ⟨Z₂, hmem, hlap, hsph, hbd⟩ := hsol hf
  have hcd := ((memCkHolderClosedBall_def 1 2 α Z₂).mp hmem).2.2.1
  exact ⟨Z₂, (isEquatorialPoissonSolution_def f 0 Z₂).mpr
    ⟨hcd.continuousOn, hcd.mono ball_subset_closedBall, hlap, hsph⟩, hmem, hbd⟩

/-- **Uniqueness-transferred $C^{2+\alpha}(\overline{D})$ Schauder estimate**: for $N \ge 2$ and
$\alpha \in (0, 1)$, there exists $C > 0$ depending only on $N$ and $\alpha$ such that any solution
$Z_2$ of `IsEquatorialPoissonSolution f 0 Z₂` with $f \in C^\alpha(\overline{D})$ belongs to
$C^{2+\alpha}(\overline{D})$ and satisfies $|Z_2|_{2+\alpha,\overline{D}} \le C\,
|f|_{\alpha,\overline{D}}$. -/
theorem exists_equatorialPoisson_zero_ckHolderNorm_two_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {f Z₂ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemCkHolderClosedBall 1 0 α f →
      IsEquatorialPoissonSolution f 0 Z₂ →
        MemCkHolderClosedBall 1 2 α Z₂ ∧
          ckHolderNorm 1 2 α Z₂ ≤ C * holderNormOn α (Metric.closedBall 0 1) f := by
  obtain ⟨C, hC, hsol⟩ := exists_equatorialPoisson_zero_ckHolder_two hN hα0 hα1
  refine ⟨C, hC, fun {f Z₂} hf hZ₂ ↦ ?_⟩
  obtain ⟨Z₂₀, hZ₂₀_sol, hZ₂₀_mem, hZ₂₀_bd⟩ := hsol hf
  have heq : Set.EqOn Z₂₀ Z₂ (Metric.closedBall 0 1) :=
    eqOn_of_isEquatorialPoissonSolution hN hZ₂₀_sol hZ₂
  exact ⟨(memCkHolderClosedBall_congr heq).mp hZ₂₀_mem,
    (ckHolderNorm_congr heq).symm.trans_le hZ₂₀_bd⟩

/-! ### Equatorial Pullback (`liftEquatorialFn`) and Restriction (`restrictEquatorialFn`) -/

private def extendEqMultiIndex (γ' : Fin (N - 1) → ℕ) : Fin N → ℕ :=
  fun i ↦ if h : i.1 < N - 1 then γ' ⟨i.1, h⟩ else 0

private theorem extendEqMultiIndex_zero :
    extendEqMultiIndex (0 : Fin (N - 1) → ℕ) = (0 : Fin N → ℕ) := by
  ext i; simp [extendEqMultiIndex]

private theorem extendEqMultiIndex_add_single (γ' : Fin (N - 1) → ℕ) (j : Fin (N - 1)) :
    extendEqMultiIndex (N := N) (γ' + Pi.single j 1) =
      extendEqMultiIndex (N := N) γ' + Pi.single ⟨j.1, by omega⟩ 1 := by
  ext i
  by_cases hi : i.1 < N - 1
  · simp only [extendEqMultiIndex, hi, ↓reduceDIte, Pi.add_apply, Pi.single_apply]
    by_cases hij : i.1 = j.1
    · have h2 : i = ⟨j.1, by omega⟩ := Fin.ext hij
      simp [h2]
    · have h1 : (⟨i.1, hi⟩ : Fin (N - 1)) ≠ j := fun h ↦ hij (congrArg Fin.val h)
      have h2 : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp [h1, h2]
  · have hne : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hi (by rw [h]; exact j.2)
    simp [extendEqMultiIndex, hi, hne]

private theorem multiOrder_extendEqMultiIndex (γ' : Fin (N - 1) → ℕ) :
    multiOrder (extendEqMultiIndex (N := N) γ') = multiOrder γ' := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [multiOrder_def]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [multiOrder_def, Fin.sum_univ_castSucc]
    have hlast : extendEqMultiIndex (N := m + 1) γ' (Fin.last m) = 0 := by
      simp [extendEqMultiIndex]
    have hinit : ∑ j : Fin m, extendEqMultiIndex (N := m + 1) γ' j.castSucc = multiOrder γ' := by
      rw [multiOrder_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [extendEqMultiIndex]
    rw [hinit, hlast, add_zero]

private theorem extendEqMultiIndex_injective :
    Function.Injective (extendEqMultiIndex (N := N)) := fun γ₁ γ₂ h ↦ by
  ext j
  have hj := congrFun h ⟨j.1, by omega⟩
  simpa [extendEqMultiIndex, j.2] using hj

private def embedEqCLM : EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (equatorialJoinCLM (N := N)).comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (N - 1))) ℝ)

private theorem embedEqCLM_apply (x' : EuclideanSpace ℝ (Fin (N - 1))) :
    embedEqCLM (N := N) x' = equatorialJoin x' 0 := by
  simp [embedEqCLM]

private theorem norm_equatorialJoin_zero (x' : EuclideanSpace ℝ (Fin (N - 1))) :
    ‖equatorialJoin (N := N) x' 0‖ = ‖x'‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : equatorialJoin (N := 0) x' 0 = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    have h2 : x' = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    rw [h1, h2]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_equatorialJoin hN]
    ring

private theorem dist_equatorialJoin_zero (x' y' : EuclideanSpace ℝ (Fin (N - 1))) :
    dist (equatorialJoin (N := N) x' 0) (equatorialJoin (N := N) y' 0) = dist x' y' := by
  rw [dist_eq_norm, dist_eq_norm, ← embedEqCLM_apply, ← embedEqCLM_apply,
    ← map_sub, embedEqCLM_apply, norm_equatorialJoin_zero]

private theorem equatorialProj_single (i : Fin N) :
    equatorialProj (EuclideanSpace.single i (1 : ℝ)) =
      if hi : i.1 < N - 1 then EuclideanSpace.single ⟨i.1, hi⟩ (1 : ℝ) else 0 := by
  split_ifs with hi
  · refine PiLp.ext fun j ↦ ?_
    rw [equatorialProj_apply]
    change (Pi.single i (1 : ℝ) : Fin N → ℝ) ⟨j.1, by omega⟩ =
      (Pi.single ⟨i.1, hi⟩ (1 : ℝ) : Fin (N - 1) → ℝ) j
    by_cases hji : j.1 = i.1
    · have h1 : (⟨j.1, by omega⟩ : Fin N) = i := Fin.ext hji
      have h2 : j = ⟨i.1, hi⟩ := Fin.ext hji
      rw [h1, h2]; simp
    · have h1 : (⟨j.1, by omega⟩ : Fin N) ≠ i := fun h ↦ hji (congrArg Fin.val h)
      have h2 : j ≠ ⟨i.1, hi⟩ := fun h ↦ hji (congrArg Fin.val h)
      simp [h1, h2]
  · refine PiLp.ext fun j ↦ ?_
    rw [equatorialProj_apply]
    have hne : (⟨j.1, by omega⟩ : Fin N) ≠ i := fun h ↦ hi (by rw [← h]; exact j.2)
    change (Pi.single i (1 : ℝ) : Fin N → ℝ) ⟨j.1, by omega⟩ = 0
    simp [hne]

private theorem embedEqCLM_single (j : Fin (N - 1)) :
    embedEqCLM (N := N) (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_
  rw [embedEqCLM_apply, equatorialJoin_def]
  change (if h : i.1 < N - 1 then (Pi.single j (1 : ℝ) : Fin (N - 1) → ℝ) ⟨i.1, h⟩ else 0) =
    (Pi.single ⟨j.1, by omega⟩ (1 : ℝ) : Fin N → ℝ) i
  split_ifs with hi
  · by_cases hij : i.1 = j.1
    · have h1 : (⟨i.1, hi⟩ : Fin (N - 1)) = j := Fin.ext hij
      have h2 : i = ⟨j.1, by omega⟩ := Fin.ext hij
      rw [h1, h2]; simp
    · have h1 : (⟨i.1, hi⟩ : Fin (N - 1)) ≠ j := fun h ↦ hij (congrArg Fin.val h)
      have h2 : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp [h1, h2]
  · have hne : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hi (by rw [h]; exact j.2)
    simp [hne]

private theorem liftEquatorialFn_eq_comp (G : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) :
    liftEquatorialFn (N := N) G = G ∘ equatorialProjCLM (N := N) :=
  funext fun x ↦ by simp

private theorem restrictEquatorialFn_eq_comp (G : EuclideanSpace ℝ (Fin N) → ℝ) :
    restrictEquatorialFn G = G ∘ embedEqCLM (N := N) :=
  funext fun x' ↦ by simp [embedEqCLM_apply]

private theorem mapsTo_equatorialProjCLM :
    MapsTo (equatorialProjCLM (N := N)) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
  fun y hy ↦ mem_closedBall_zero_iff.mpr <| by
    rw [equatorialProjCLM_apply]
    exact (norm_equatorialProj_le y).trans (mem_closedBall_zero_iff.mp hy)

private theorem mapsTo_embedEqCLM :
    MapsTo (embedEqCLM (N := N)) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
  fun y' hy' ↦ mem_closedBall_zero_iff.mpr <| by
    rw [embedEqCLM_apply, norm_equatorialJoin_zero]
    exact mem_closedBall_zero_iff.mp hy'

private theorem fderivWithin_liftEquatorialFn_single
    {G : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hG : ContDiffOn ℝ 1 G (Metric.closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) (i : Fin N) :
    fderivWithin ℝ (liftEquatorialFn G) (Metric.closedBall 0 1) x (EuclideanSpace.single i 1) =
      if hi : i.1 < N - 1 then
        multiDerivWithin (Pi.single ⟨i.1, hi⟩ 1) G (Metric.closedBall 0 1) (equatorialProj x)
      else 0 := by
  have hx' : equatorialProjCLM (N := N) x ∈ Metric.closedBall 0 1 := mapsTo_equatorialProjCLM hx
  have hcomp : HasFDerivWithinAt (G ∘ equatorialProjCLM (N := N))
      ((fderivWithin ℝ G (Metric.closedBall 0 1) (equatorialProjCLM x)).comp
        (equatorialProjCLM (N := N))) (Metric.closedBall 0 1) x :=
    (hG.differentiableOn one_ne_zero _ hx').hasFDerivWithinAt.comp x
      (equatorialProjCLM (N := N)).hasFDerivAt.hasFDerivWithinAt mapsTo_equatorialProjCLM
  rw [liftEquatorialFn_eq_comp G, hcomp.fderivWithin (uniqueDiffOn_closedBall one_pos x hx),
    ContinuousLinearMap.comp_apply, equatorialProjCLM_apply, equatorialProjCLM_apply,
    equatorialProj_single]
  rw [equatorialProjCLM_apply] at hx'
  split_ifs with hi
  · exact (multiDerivWithin_closedBall_single ⟨i.1, hi⟩ one_pos hG hx').symm
  · simp

private theorem fderivWithin_restrictEquatorialFn_single
    {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ 1 G (Metric.closedBall 0 1))
    {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈ Metric.closedBall 0 1)
    (j : Fin (N - 1)) :
    fderivWithin ℝ (restrictEquatorialFn G) (Metric.closedBall 0 1) x'
        (EuclideanSpace.single j 1) =
      multiDerivWithin (Pi.single ⟨j.1, by omega⟩ 1) G (Metric.closedBall 0 1)
        (equatorialJoin x' 0) := by
  have hx : embedEqCLM (N := N) x' ∈ Metric.closedBall 0 1 := mapsTo_embedEqCLM hx'
  have hcomp : HasFDerivWithinAt (G ∘ embedEqCLM (N := N))
      ((fderivWithin ℝ G (Metric.closedBall 0 1) (embedEqCLM x')).comp (embedEqCLM (N := N)))
      (Metric.closedBall 0 1) x' :=
    (hG.differentiableOn one_ne_zero _ hx).hasFDerivWithinAt.comp x'
      (embedEqCLM (N := N)).hasFDerivAt.hasFDerivWithinAt mapsTo_embedEqCLM
  rw [restrictEquatorialFn_eq_comp G,
    hcomp.fderivWithin (uniqueDiffOn_closedBall one_pos x' hx'),
    ContinuousLinearMap.comp_apply, embedEqCLM_apply, embedEqCLM_single]
  rw [embedEqCLM_apply] at hx
  exact (multiDerivWithin_closedBall_single ⟨j.1, by omega⟩ one_pos hG hx).symm

private theorem contDiffOn_liftEquatorialFn {k : ℕ}
    {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hZ : ContDiffOn ℝ k Z (Metric.closedBall 0 1)) :
    ContDiffOn ℝ k (liftEquatorialFn (N := N) Z) (Metric.closedBall 0 1) := by
  rw [liftEquatorialFn_eq_comp Z]
  exact hZ.comp (equatorialProjCLM (N := N)).contDiff.contDiffOn mapsTo_equatorialProjCLM

private theorem contDiffOn_restrictEquatorialFn {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ k u (Metric.closedBall 0 1)) :
    ContDiffOn ℝ k (restrictEquatorialFn u) (Metric.closedBall 0 1) := by
  rw [restrictEquatorialFn_eq_comp u]
  exact hu.comp (embedEqCLM (N := N)).contDiff.contDiffOn mapsTo_embedEqCLM

private def isEqSupported (γ : Fin N → ℕ) : Bool :=
  decide (∀ i : Fin N, ¬ i.1 < N - 1 → γ i = 0)

private theorem isEqSupported_iff {γ : Fin N → ℕ} :
    isEqSupported γ = true ↔ ∀ i : Fin N, ¬ i.1 < N - 1 → γ i = 0 :=
  decide_eq_true_iff

private theorem isEqSupported_extendEqMultiIndex (γ' : Fin (N - 1) → ℕ) :
    isEqSupported (extendEqMultiIndex (N := N) γ') = true :=
  isEqSupported_iff.mpr fun i hi ↦ by simp [extendEqMultiIndex, hi]

private theorem extendEqMultiIndex_of_isEqSupported {γ : Fin N → ℕ}
    (h : isEqSupported γ = true) :
    extendEqMultiIndex (fun j : Fin (N - 1) ↦ γ ⟨j.1, by omega⟩) = γ := by
  have hc := isEqSupported_iff.mp h
  ext i
  by_cases hi : i.1 < N - 1 <;> simp [extendEqMultiIndex, hi, hc i]

private theorem multiDerivWithin_liftEquatorialFn_eq {k : ℕ}
    {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hZ : ContDiffOn ℝ k Z (Metric.closedBall 0 1)) {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    multiDerivWithin γ (liftEquatorialFn (N := N) Z) (Metric.closedBall 0 1) x =
      if isEqSupported γ then
        multiDerivWithin (fun j : Fin (N - 1) ↦ γ ⟨j.1, by omega⟩) Z (Metric.closedBall 0 1)
          (equatorialProj x)
      else 0 := by
  have hind : ∀ m ≤ k, ∀ γ' : Fin N → ℕ, multiOrder γ' = m →
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
        multiDerivWithin γ' (liftEquatorialFn (N := N) Z) (Metric.closedBall 0 1) y =
          if isEqSupported γ' then
            multiDerivWithin (fun j : Fin (N - 1) ↦ γ' ⟨j.1, by omega⟩) Z (Metric.closedBall 0 1)
              (equatorialProj y)
          else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ γ' hγ' y _
      have h0 : γ' = 0 := Finset.mem_singleton.mp
        (multiIndicesEq_zero N ▸ mem_multiIndicesEq.mpr hγ')
      subst h0
      have hs0 : isEqSupported (0 : Fin N → ℕ) = true := isEqSupported_iff.mpr fun _ _ ↦ rfl
      simp [hs0, show (fun _ : Fin (N - 1) ↦ (0 : ℕ)) = 0 from rfl]
    | succ m ih =>
      intro hm γ' hγ' y hy
      have hex : ∃ i : Fin N, 0 < γ' i := by
        by_contra! h
        have hz : multiOrder γ' = 0 := by
          rw [multiOrder_def]
          exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
        omega
      obtain ⟨i, hi_pos⟩ := hex
      let γ₀ : Fin N → ℕ := Function.update γ' i (γ' i - 1)
      let e_i : Fin N → ℕ := Pi.single i 1
      have hsplit : γ' = γ₀ + e_i := by
        ext r; by_cases hr : r = i <;> simp [γ₀, e_i, hr]; omega
      have hord₀ : multiOrder γ₀ = m := by
        have := congrArg multiOrder hsplit
        rw [multiOrder_add, multiOrder_single, hγ'] at this
        omega
      have hLift_cd : ContDiffOn ℝ (multiOrder γ₀ + 1) (liftEquatorialFn (N := N) Z)
          (Metric.closedBall 0 1) :=
        (contDiffOn_liftEquatorialFn hZ).of_le
          (by exact_mod_cast (by omega : multiOrder γ₀ + 1 ≤ k))
      rw [hsplit, multiDerivWithin_closedBall_add_single γ₀ i one_pos hLift_cd hy]
      by_cases hγ₀_eq : isEqSupported γ₀ = true
      · let δ₀ : Fin (N - 1) → ℕ := fun j ↦ γ₀ ⟨j.1, by omega⟩
        have hδ₀_ord : multiOrder δ₀ = m := by
          rw [← multiOrder_extendEqMultiIndex (N := N) δ₀,
            extendEqMultiIndex_of_isEqSupported hγ₀_eq, hord₀]
        have hG_cd : ContDiffOn ℝ 1 (multiDerivWithin δ₀ Z (Metric.closedBall 0 1))
            (Metric.closedBall 0 1) := by
          have hcd_iter : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ (multiOrder δ₀) Z
              (Metric.closedBall 0 1)) (Metric.closedBall 0 1) := fun z hz ↦
            (hZ z hz).iteratedFDerivWithin_right (uniqueDiffOn_closedBall one_pos)
              (i := multiOrder δ₀) (m := 1)
              (by exact_mod_cast (by omega : 1 + multiOrder δ₀ ≤ k)) hz
          exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
            (multiIndexTuple δ₀)).contDiff.comp_contDiffOn hcd_iter).congr
            fun _ _ ↦ by rw [multiDerivWithin_def]; rfl
        have hcongr : Set.EqOn
            (multiDerivWithin γ₀ (liftEquatorialFn (N := N) Z) (Metric.closedBall 0 1))
            (liftEquatorialFn (multiDerivWithin δ₀ Z (Metric.closedBall 0 1)))
            (Metric.closedBall 0 1) := fun z hz ↦ by
          rw [ih (by omega) γ₀ hord₀ z hz]
          simp only [hγ₀_eq, ↓reduceIte, liftEquatorialFn_apply, δ₀]
        rw [fderivWithin_congr hcongr (hcongr hy),
          fderivWithin_liftEquatorialFn_single hG_cd hy i]
        by_cases hi_lt : i.1 < N - 1
        · have hcond : isEqSupported (γ₀ + e_i) = true :=
            isEqSupported_iff.mpr fun r hr ↦ by
              have hri : r ≠ i := fun h ↦ hr (h ▸ hi_lt)
              rw [Pi.add_apply, isEqSupported_iff.mp hγ₀_eq r hr]
              dsimp only [e_i]
              rw [Pi.single_eq_of_ne hri, add_zero]
          simp only [hi_lt, ↓reduceDIte, hcond, ↓reduceIte]
          have hy' : equatorialProj y ∈ Metric.closedBall 0 1 := by
            simpa only [equatorialProjCLM_apply] using mapsTo_equatorialProjCLM hy
          have hZ_sub : ContDiffOn ℝ (multiOrder δ₀ + 1) Z (Metric.closedBall 0 1) :=
            hZ.of_le (by exact_mod_cast (by omega : multiOrder δ₀ + 1 ≤ k))
          rw [multiDerivWithin_closedBall_single ⟨i.1, hi_lt⟩ one_pos hG_cd hy',
            ← multiDerivWithin_closedBall_add_single δ₀ ⟨i.1, hi_lt⟩ one_pos hZ_sub hy']
          have hidx : (fun j : Fin (N - 1) ↦ (γ₀ + e_i) ⟨j.1, by omega⟩) =
              δ₀ + Pi.single ⟨i.1, hi_lt⟩ 1 := by
            ext j
            simp only [Pi.add_apply, δ₀, e_i]
            by_cases hji : j.1 = i.1
            · rw [show (⟨j.1, by omega⟩ : Fin N) = i from Fin.ext hji,
                show j = ⟨i.1, hi_lt⟩ from Fin.ext hji, Pi.single_eq_same, Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne (fun h ↦ hji (congrArg Fin.val h)),
                Pi.single_eq_of_ne (fun h ↦ hji (congrArg Fin.val h))]
          rw [hidx]
        · have hcond : ¬ isEqSupported (γ₀ + e_i) = true := fun hc ↦ by
            have := isEqSupported_iff.mp hc i hi_lt
            simp only [Pi.add_apply, e_i, Pi.single_eq_same] at this
            omega
          simp only [hi_lt, ↓reduceDIte, hcond, Bool.false_eq_true, ↓reduceIte]
      · have hcond : ¬ isEqSupported (γ₀ + e_i) = true := fun hc ↦
          hγ₀_eq (isEqSupported_iff.mpr fun r hr ↦ by
            have := isEqSupported_iff.mp hc r hr
            rw [Pi.add_apply] at this
            omega)
        have hcongr0 : Set.EqOn
            (multiDerivWithin γ₀ (liftEquatorialFn (N := N) Z) (Metric.closedBall 0 1))
            (fun _ ↦ 0) (Metric.closedBall 0 1) := fun z hz ↦ by
          rw [ih (by omega) γ₀ hord₀ z hz]
          simp only [hγ₀_eq, Bool.false_eq_true, ↓reduceIte]
        rw [fderivWithin_congr hcongr0 (hcongr0 hy)]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, fderivWithin_const_apply, zero_apply]
  exact hind (multiOrder γ) hγ γ rfl x hx

private theorem multiDerivWithin_restrictEquatorialFn_eq {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ k u (Metric.closedBall 0 1)) {γ' : Fin (N - 1) → ℕ}
    (hγ' : multiOrder γ' ≤ k) {x' : EuclideanSpace ℝ (Fin (N - 1))}
    (hx' : x' ∈ Metric.closedBall 0 1) :
    multiDerivWithin γ' (restrictEquatorialFn u) (Metric.closedBall 0 1) x' =
      multiDerivWithin (extendEqMultiIndex γ') u (Metric.closedBall 0 1)
        (equatorialJoin x' 0) := by
  have hind : ∀ m ≤ k, ∀ δ : Fin (N - 1) → ℕ, multiOrder δ = m →
      ∀ y' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) 1,
        multiDerivWithin δ (restrictEquatorialFn u) (Metric.closedBall 0 1) y' =
          multiDerivWithin (extendEqMultiIndex δ) u (Metric.closedBall 0 1)
            (equatorialJoin y' 0) := by
    intro m
    induction m with
    | zero =>
      intro _ δ hδ y' _
      have h0 : δ = 0 := Finset.mem_singleton.mp
        (multiIndicesEq_zero (N - 1) ▸ mem_multiIndicesEq.mpr hδ)
      subst h0
      simp [extendEqMultiIndex_zero]
    | succ m ih =>
      intro hm δ hδ y' hy'
      have hex : ∃ j : Fin (N - 1), 0 < δ j := by
        by_contra! h
        have hz : multiOrder δ = 0 := by
          rw [multiOrder_def]
          exact Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (h j)
        omega
      obtain ⟨j, hj_pos⟩ := hex
      let δ₀ : Fin (N - 1) → ℕ := Function.update δ j (δ j - 1)
      have hsplit : δ = δ₀ + Pi.single j (1 : ℕ) := by
        ext r; by_cases hr : r = j <;> simp [δ₀, hr]; omega
      have hord₀ : multiOrder δ₀ = m := by
        have := congrArg multiOrder hsplit
        rw [multiOrder_add, multiOrder_single, hδ] at this
        omega
      have hRest_cd : ContDiffOn ℝ (multiOrder δ₀ + 1) (restrictEquatorialFn u)
          (Metric.closedBall 0 1) :=
        (contDiffOn_restrictEquatorialFn hu).of_le
          (by exact_mod_cast (by omega : multiOrder δ₀ + 1 ≤ k))
      let γ₀ : Fin N → ℕ := extendEqMultiIndex δ₀
      have hγ₀_ord : multiOrder γ₀ = m := (multiOrder_extendEqMultiIndex δ₀).trans hord₀
      have hG_cd : ContDiffOn ℝ 1 (multiDerivWithin γ₀ u (Metric.closedBall 0 1))
          (Metric.closedBall 0 1) := by
        have hcd_iter : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ (multiOrder γ₀) u
            (Metric.closedBall 0 1)) (Metric.closedBall 0 1) := fun z hz ↦
          (hu z hz).iteratedFDerivWithin_right (uniqueDiffOn_closedBall one_pos)
            (i := multiOrder γ₀) (m := 1)
            (by exact_mod_cast (by omega : 1 + multiOrder γ₀ ≤ k)) hz
        exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
          (multiIndexTuple γ₀)).contDiff.comp_contDiffOn hcd_iter).congr
          fun _ _ ↦ by rw [multiDerivWithin_def]; rfl
      have hcongr : Set.EqOn
          (multiDerivWithin δ₀ (restrictEquatorialFn u) (Metric.closedBall 0 1))
          (restrictEquatorialFn (multiDerivWithin γ₀ u (Metric.closedBall 0 1)))
          (Metric.closedBall 0 1) := fun z' hz' ↦ by
        rw [ih (by omega) δ₀ hord₀ z' hz', restrictEquatorialFn_apply]
      have hy : equatorialJoin (N := N) y' 0 ∈ Metric.closedBall 0 1 := by
        simpa only [embedEqCLM_apply] using mapsTo_embedEqCLM hy'
      have hu_sub : ContDiffOn ℝ (multiOrder γ₀ + 1) u (Metric.closedBall 0 1) :=
        hu.of_le (by exact_mod_cast (by omega : multiOrder γ₀ + 1 ≤ k))
      rw [hsplit, multiDerivWithin_closedBall_add_single δ₀ j one_pos hRest_cd hy',
        fderivWithin_congr hcongr (hcongr hy'),
        fderivWithin_restrictEquatorialFn_single hG_cd hy' j,
        multiDerivWithin_closedBall_single ⟨j.1, by omega⟩ one_pos hG_cd hy,
        ← multiDerivWithin_closedBall_add_single γ₀ ⟨j.1, by omega⟩ one_pos hu_sub hy,
        extendEqMultiIndex_add_single]
  exact hind (multiOrder γ') hγ' γ' rfl x' hx'

/-- Pulling back $Z \in C^{k+\alpha}(\overline{D})$ to $\overline{B} \subset \mathbb{R}^N$ via
`liftEquatorialFn` preserves $C^{k+\alpha}$ regularity with norm at most
$|Z|_{k+\alpha,\overline{D}}$. -/
theorem memCkHolderClosedBall_liftEquatorialFn {k : ℕ} {α : ℝ}
    {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hZ : MemCkHolderClosedBall 1 k α Z) :
    MemCkHolderClosedBall 1 k α (liftEquatorialFn (N := N) Z) ∧
      ckHolderNorm 1 k α (liftEquatorialFn (N := N) Z) ≤ ckHolderNorm 1 k α Z := by
  set S_N := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  set S_D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) 1
  obtain ⟨hα0, hα1, hcd, hH⟩ := (memCkHolderClosedBall_def 1 k α Z).mp hZ
  have hmaps : ∀ x ∈ S_N, equatorialProj x ∈ S_D := fun x hx ↦ by
    simpa only [equatorialProjCLM_apply] using mapsTo_equatorialProjCLM hx
  have hdist_proj : ∀ x y : EuclideanSpace ℝ (Fin N),
      dist (equatorialProj x) (equatorialProj y) ≤ dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← equatorialProjCLM_apply, ← equatorialProjCLM_apply,
      ← map_sub, equatorialProjCLM_apply]
    exact norm_equatorialProj_le (x - y)
  have hHold : ∀ hα : 0 < α, ∀ γ ∈ multiIndicesEq N k, ∃ K : ℝ≥0,
      HolderOnWith K ⟨α, hα.le⟩ (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N) S_N :=
    fun hα γ hγ ↦ by
      let α_nn : ℝ≥0 := ⟨α, hα.le⟩
      have hord : multiOrder γ ≤ k := (mem_multiIndicesEq.mp hγ).le
      by_cases hcond : isEqSupported γ = true
      · let γ' : Fin (N - 1) → ℕ := fun j ↦ γ ⟨j.1, by omega⟩
        have hγ'_mem : γ' ∈ multiIndicesEq (N - 1) k := mem_multiIndicesEq.mpr <| by
          rw [← multiOrder_extendEqMultiIndex (N := N) γ',
            extendEqMultiIndex_of_isEqSupported hcond]
          exact mem_multiIndicesEq.mp hγ
        obtain ⟨K, hK⟩ := hH hα γ' hγ'_mem
        have hK' : HolderOnWith K α_nn (multiDerivWithin γ' Z S_D) S_D :=
          (Subtype.ext rfl : (⟨α, hα.le⟩ : ℝ≥0) = α_nn) ▸ hK
        have h1 : HolderOnWith (K : ℝ).toNNReal α_nn
            (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N) S_N :=
          holderOnWith_of_forall_abs_sub_le K.coe_nonneg fun x hx y hy ↦ by
            rw [multiDerivWithin_liftEquatorialFn_eq hcd hord hx,
              multiDerivWithin_liftEquatorialFn_eq hcd hord hy]
            simp only [hcond, ↓reduceIte, ← Real.dist_eq]
            exact (hK'.dist_le (hmaps x hx) (hmaps y hy)).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow dist_nonneg (hdist_proj x y) hα.le) K.coe_nonneg)
        exact ⟨(K : ℝ).toNNReal, (Subtype.ext rfl : α_nn = ⟨α, hα.le⟩) ▸ h1⟩
      · have h0 : HolderOnWith (0 : ℝ).toNNReal α_nn
            (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N) S_N :=
          holderOnWith_of_forall_abs_sub_le le_rfl fun x hx y hy ↦ by
            rw [multiDerivWithin_liftEquatorialFn_eq hcd hord hx,
              multiDerivWithin_liftEquatorialFn_eq hcd hord hy]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero, zero_mul, le_rfl]
        exact ⟨(0 : ℝ).toNNReal, (Subtype.ext rfl : α_nn = ⟨α, hα.le⟩) ▸ h0⟩
  refine ⟨(memCkHolderClosedBall_def 1 k α _).mpr
    ⟨hα0, hα1, contDiffOn_liftEquatorialFn hcd, hHold⟩, ?_⟩
  rw [ckHolderNorm_def, ckHolderNorm_def]
  have himg_le : (multiIndicesLe N k).filter (fun γ ↦ isEqSupported γ = true) =
      (multiIndicesLe (N - 1) k).image extendEqMultiIndex := by
    ext γ
    simp only [Finset.mem_filter, mem_multiIndicesLe, Finset.mem_image]
    refine ⟨fun ⟨hle, hc⟩ ↦ ⟨fun j ↦ γ ⟨j.1, by omega⟩, ?_,
      extendEqMultiIndex_of_isEqSupported hc⟩, ?_⟩
    · rwa [← multiOrder_extendEqMultiIndex (N := N), extendEqMultiIndex_of_isEqSupported hc]
    · rintro ⟨γ', hle', rfl⟩
      exact ⟨by rwa [multiOrder_extendEqMultiIndex], isEqSupported_extendEqMultiIndex γ'⟩
  have himg_eq : (multiIndicesEq N k).filter (fun γ ↦ isEqSupported γ = true) =
      (multiIndicesEq (N - 1) k).image extendEqMultiIndex := by
    ext γ
    simp only [Finset.mem_filter, mem_multiIndicesEq, Finset.mem_image]
    refine ⟨fun ⟨heq_ord, hc⟩ ↦ ⟨fun j ↦ γ ⟨j.1, by omega⟩, ?_,
      extendEqMultiIndex_of_isEqSupported hc⟩, ?_⟩
    · rwa [← multiOrder_extendEqMultiIndex (N := N), extendEqMultiIndex_of_isEqSupported hc]
    · rintro ⟨γ', heq', rfl⟩
      exact ⟨by rwa [multiOrder_extendEqMultiIndex], isEqSupported_extendEqMultiIndex γ'⟩
  have hidx_ext : ∀ γ' : Fin (N - 1) → ℕ,
      (fun j : Fin (N - 1) ↦ extendEqMultiIndex γ' ⟨j.1, by omega⟩) = γ' := fun γ' ↦ by
    ext j; simp [extendEqMultiIndex, j.2]
  have hsup_le : ∑ γ ∈ multiIndicesLe N k,
        supNormOn S_N (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N) ≤
      ∑ γ' ∈ multiIndicesLe (N - 1) k, supNormOn S_D (multiDerivWithin γ' Z S_D) := by
    rw [← Finset.sum_filter_add_sum_filter_not (multiIndicesLe N k)
      (fun γ ↦ isEqSupported γ = true)]
    have hz : ∑ γ ∈ (multiIndicesLe N k).filter (fun γ ↦ ¬ isEqSupported γ = true),
        supNormOn S_N (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N) = 0 :=
      Finset.sum_eq_zero fun γ hγ ↦ by
        obtain ⟨hγ_le, hnot⟩ := Finset.mem_filter.mp hγ
        rw [supNormOn_congr (u₂ := fun _ ↦ 0) fun x hx ↦ by
          rw [multiDerivWithin_liftEquatorialFn_eq hcd (mem_multiIndicesLe.mp hγ_le) hx]
          simp only [hnot, Bool.false_eq_true, ↓reduceIte]]
        exact supNormOn_zero S_N
    rw [hz, add_zero, himg_le, Finset.sum_image fun _ _ _ _ h ↦ extendEqMultiIndex_injective h]
    refine Finset.sum_le_sum fun γ' hγ' ↦ ?_
    have hle' : multiOrder γ' ≤ k := mem_multiIndicesLe.mp hγ'
    have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
      (continuousOn_multiDerivWithin γ' hle' one_pos hcd)
    refine supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x hx ↦ ?_
    rw [multiDerivWithin_liftEquatorialFn_eq hcd (by rwa [multiOrder_extendEqMultiIndex]) hx]
    simp only [isEqSupported_extendEqMultiIndex γ', ↓reduceIte, hidx_ext γ']
    exact abs_le_supNormOn hbdd (hmaps x hx)
  have hsemi_le : (if 0 < α then
        ∑ γ ∈ multiIndicesEq N k,
          holderSeminormOn α S_N (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N)
        else 0) ≤
      if 0 < α then
        ∑ γ' ∈ multiIndicesEq (N - 1) k, holderSeminormOn α S_D (multiDerivWithin γ' Z S_D)
      else 0 := by
    split_ifs with hα
    · rw [← Finset.sum_filter_add_sum_filter_not (multiIndicesEq N k)
        (fun γ ↦ isEqSupported γ = true)]
      have hz : ∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ ¬ isEqSupported γ = true),
          holderSeminormOn α S_N (multiDerivWithin γ (liftEquatorialFn (N := N) Z) S_N) = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by
          obtain ⟨hγ_eq, hnot⟩ := Finset.mem_filter.mp hγ
          rw [holderSeminormOn_congr (u₂ := fun _ ↦ 0) fun x hx ↦ by
            rw [multiDerivWithin_liftEquatorialFn_eq hcd (mem_multiIndicesEq.mp hγ_eq).le hx]
            simp only [hnot, Bool.false_eq_true, ↓reduceIte]]
          exact holderSeminormOn_const α S_N 0
      rw [hz, add_zero, himg_eq, Finset.sum_image fun _ _ _ _ h ↦ extendEqMultiIndex_injective h]
      refine Finset.sum_le_sum fun γ' hγ' ↦ ?_
      refine holderSeminormOn_le_of_forall (holderSeminormOn_nonneg _ _ _) fun x hx y hy hxy ↦ ?_
      rw [multiDerivWithin_liftEquatorialFn_eq hcd
          (by rw [multiOrder_extendEqMultiIndex]; exact (mem_multiIndicesEq.mp hγ').le) hx,
        multiDerivWithin_liftEquatorialFn_eq hcd
          (by rw [multiOrder_extendEqMultiIndex]; exact (mem_multiIndicesEq.mp hγ').le) hy]
      simp only [isEqSupported_extendEqMultiIndex γ', ↓reduceIte, hidx_ext γ']
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)]
      calc |multiDerivWithin γ' Z S_D (equatorialProj x) -
              multiDerivWithin γ' Z S_D (equatorialProj y)|
          ≤ holderSeminormOn α S_D (multiDerivWithin γ' Z S_D) *
              dist (equatorialProj x) (equatorialProj y) ^ α :=
            abs_sub_le_holderSeminormOn (α := ⟨α, hα.le⟩) hα (hH hα γ' hγ')
              (hmaps x hx) (hmaps y hy)
        _ ≤ holderSeminormOn α S_D (multiDerivWithin γ' Z S_D) * dist x y ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg (hdist_proj x y) hα.le)
              (holderSeminormOn_nonneg _ _ _)
    · exact le_rfl
  exact add_le_add hsup_le hsemi_le

/-- First-order $C^{1+\alpha}$ pullback bound for `liftEquatorialFn`: if
$Z \in C^{1+\alpha}(\overline{D})$, then `liftEquatorialFn Z` belongs to
$C^{1+\alpha}(\overline{B})$ with
$|\mathrm{liftEquatorialFn}\,Z|_{1+\alpha,\overline{B}} \le |Z|_{1+\alpha,\overline{D}}$. -/
theorem memCkHolderClosedBall_one_liftEquatorialFn {α : ℝ}
    {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hZ : MemCkHolderClosedBall 1 1 α Z) :
    MemCkHolderClosedBall 1 1 α (liftEquatorialFn (N := N) Z) ∧
      ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z) ≤ ckHolderNorm 1 1 α Z :=
  memCkHolderClosedBall_liftEquatorialFn hZ

/-- Restricting $u \in C^{k+\alpha}(\overline{B})$ to the equatorial ball $\overline{D}$ via
`restrictEquatorialFn` preserves $C^{k+\alpha}$ regularity with norm at most
$|u|_{k+\alpha,\overline{B}}$. -/
theorem memCkHolderClosedBall_restrictEquatorialFn {k : ℕ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) :
    MemCkHolderClosedBall 1 k α (restrictEquatorialFn u) ∧
      ckHolderNorm 1 k α (restrictEquatorialFn u) ≤ ckHolderNorm 1 k α u := by
  set S_N := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  set S_D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) 1
  obtain ⟨hα0, hα1, hcd, hH⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  have hmaps : ∀ x' ∈ S_D, equatorialJoin (N := N) x' 0 ∈ S_N := fun x' hx' ↦ by
    simpa only [embedEqCLM_apply] using mapsTo_embedEqCLM hx'
  have hHold : ∀ hα : 0 < α, ∀ γ' ∈ multiIndicesEq (N - 1) k, ∃ K : ℝ≥0,
      HolderOnWith K ⟨α, hα.le⟩ (multiDerivWithin γ' (restrictEquatorialFn u) S_D) S_D :=
    fun hα γ' hγ' ↦ by
      have hγ_mem : extendEqMultiIndex (N := N) γ' ∈ multiIndicesEq N k :=
        mem_multiIndicesEq.mpr
          ((multiOrder_extendEqMultiIndex γ').trans (mem_multiIndicesEq.mp hγ'))
      obtain ⟨K, hK⟩ := hH hα _ hγ_mem
      refine ⟨K, fun x' hx' y' hy' ↦ ?_⟩
      rw [multiDerivWithin_restrictEquatorialFn_eq hcd (mem_multiIndicesEq.mp hγ').le hx',
        multiDerivWithin_restrictEquatorialFn_eq hcd (mem_multiIndicesEq.mp hγ').le hy']
      have h := hK _ (hmaps x' hx') _ (hmaps y' hy')
      rwa [edist_dist, edist_dist, dist_equatorialJoin_zero, ← edist_dist, ← edist_dist] at h
  refine ⟨(memCkHolderClosedBall_def 1 k α _).mpr
    ⟨hα0, hα1, contDiffOn_restrictEquatorialFn hcd, hHold⟩, ?_⟩
  rw [ckHolderNorm_def, ckHolderNorm_def]
  have hsup_le : ∑ γ' ∈ multiIndicesLe (N - 1) k,
        supNormOn S_D (multiDerivWithin γ' (restrictEquatorialFn u) S_D) ≤
      ∑ γ ∈ multiIndicesLe N k, supNormOn S_N (multiDerivWithin γ u S_N) := by
    have hpt : ∑ γ' ∈ multiIndicesLe (N - 1) k,
          supNormOn S_D (multiDerivWithin γ' (restrictEquatorialFn u) S_D) ≤
        ∑ γ' ∈ multiIndicesLe (N - 1) k,
          supNormOn S_N (multiDerivWithin (extendEqMultiIndex γ') u S_N) :=
      Finset.sum_le_sum fun γ' hγ' ↦ by
        have hle := mem_multiIndicesLe.mp hγ'
        have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
          (continuousOn_multiDerivWithin (extendEqMultiIndex γ')
            (by rwa [multiOrder_extendEqMultiIndex]) one_pos hcd)
        refine supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x' hx' ↦ ?_
        rw [multiDerivWithin_restrictEquatorialFn_eq hcd hle hx']
        exact abs_le_supNormOn hbdd (hmaps x' hx')
    refine hpt.trans ?_
    rw [← Finset.sum_image (f := fun γ ↦ supNormOn S_N (multiDerivWithin γ u S_N))
      (fun _ _ _ _ h ↦ extendEqMultiIndex_injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hγ ↦ by
        obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
        exact mem_multiIndicesLe.mpr
          ((multiOrder_extendEqMultiIndex γ').trans_le (mem_multiIndicesLe.mp hγ')))
      fun _ _ _ ↦ supNormOn_nonneg _ _
  have hsemi_le : (if 0 < α then
        ∑ γ' ∈ multiIndicesEq (N - 1) k,
          holderSeminormOn α S_D (multiDerivWithin γ' (restrictEquatorialFn u) S_D)
        else 0) ≤
      if 0 < α then
        ∑ γ ∈ multiIndicesEq N k, holderSeminormOn α S_N (multiDerivWithin γ u S_N)
      else 0 := by
    split_ifs with hα
    · have hpt : ∑ γ' ∈ multiIndicesEq (N - 1) k,
            holderSeminormOn α S_D (multiDerivWithin γ' (restrictEquatorialFn u) S_D) ≤
          ∑ γ' ∈ multiIndicesEq (N - 1) k,
            holderSeminormOn α S_N (multiDerivWithin (extendEqMultiIndex γ') u S_N) :=
        Finset.sum_le_sum fun γ' hγ' ↦ by
          have hγ_mem : extendEqMultiIndex (N := N) γ' ∈ multiIndicesEq N k :=
            mem_multiIndicesEq.mpr
              ((multiOrder_extendEqMultiIndex γ').trans (mem_multiIndicesEq.mp hγ'))
          refine holderSeminormOn_le_of_forall (holderSeminormOn_nonneg _ _ _)
            fun x' hx' y' hy' hxy ↦ ?_
          rw [multiDerivWithin_restrictEquatorialFn_eq hcd (mem_multiIndicesEq.mp hγ').le hx',
            multiDerivWithin_restrictEquatorialFn_eq hcd (mem_multiIndicesEq.mp hγ').le hy',
            div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α),
            ← dist_equatorialJoin_zero (N := N) x' y']
          exact abs_sub_le_holderSeminormOn (α := ⟨α, hα.le⟩) hα (hH hα _ hγ_mem)
            (hmaps x' hx') (hmaps y' hy')
      refine hpt.trans ?_
      rw [← Finset.sum_image (f := fun γ ↦ holderSeminormOn α S_N (multiDerivWithin γ u S_N))
        (fun _ _ _ _ h ↦ extendEqMultiIndex_injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hγ ↦ by
          obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
          exact mem_multiIndicesEq.mpr
            ((multiOrder_extendEqMultiIndex γ').trans (mem_multiIndicesEq.mp hγ')))
        fun _ _ _ ↦ holderSeminormOn_nonneg _ _ _
    · exact le_rfl
  exact add_le_add hsup_le hsemi_le

/-- Isometric $C^{k+\alpha}$ norm preservation under `liftEquatorialFn` for
$Z \in C^{k+\alpha}(\overline{D})$. -/
theorem ckHolderNorm_liftEquatorialFn {k : ℕ} {α : ℝ}
    {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hZ : MemCkHolderClosedBall 1 k α Z) :
    ckHolderNorm 1 k α (liftEquatorialFn (N := N) Z) = ckHolderNorm 1 k α Z := by
  obtain ⟨hLift, hle1⟩ := memCkHolderClosedBall_liftEquatorialFn (N := N) hZ
  have hle2 := (memCkHolderClosedBall_restrictEquatorialFn hLift).2
  have hret : restrictEquatorialFn (liftEquatorialFn (N := N) Z) = Z :=
    funext (restrictEquatorialFn_liftEquatorialFn Z)
  rw [hret] at hle2
  exact le_antisymm hle1 hle2

/-! ### Normal-Derivative and Weighted Equatorial Hessian Bounds; Combined $Z_2$ Estimate -/

/-- If $w \in C^{1+\alpha}(\overline{B})$ ($N \ge 1$, $\alpha \in (0, 1)$), then
$\partial_{x_N} w \in C^\alpha(\overline{B})$ with
$|\partial_{x_N} w|_{\alpha,\overline{B}} \le |w|_{1+\alpha,\overline{B}}$. -/
theorem memCkHolderClosedBall_zero_partialLastClosedBall (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : MemCkHolderClosedBall 1 1 α w) :
    MemCkHolderClosedBall 1 0 α (partialLastClosedBall hN w) ∧
      holderNormOn α (Metric.closedBall 0 1) (partialLastClosedBall hN w) ≤
        ckHolderNorm 1 1 α w := by
  set S_N := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  obtain ⟨_, _, hw_cd, hw_H⟩ := (memCkHolderClosedBall_def 1 1 α w).mp hw
  have heq_md : Set.EqOn (partialLastClosedBall hN w)
      (multiDerivWithin (Pi.single (lastIdx hN) 1) w S_N) S_N := fun x hx ↦ by
    rw [(memC1LastClosedBall_of_contDiffOn hN hw_cd).2 hx, partialLastExt_def, eLast_def,
      ← multiDerivWithin_closedBall_single (lastIdx hN) one_pos hw_cd hx]
  have hH_last := hw_H hα0 (Pi.single (lastIdx hN) 1)
    (mem_multiIndicesEq.mpr (multiOrder_single _ 1))
  have hmem_md : MemCkHolderClosedBall 1 0 α
      (multiDerivWithin (Pi.single (lastIdx hN) 1) w S_N) :=
    (memCkHolderClosedBall_zero_iff hα0 hα1).mpr hH_last
  refine ⟨(memCkHolderClosedBall_congr heq_md.symm).mp hmem_md, ?_⟩
  rw [holderNormOn_congr heq_md, ckHolderNorm_one_order_of_pos 1 hα0 w]
  have hterm : holderNormOn α S_N (multiDerivWithin (Pi.single (lastIdx hN) 1) w S_N) ≤
      ∑ i : Fin N, holderNormOn α S_N (multiDerivWithin (Pi.single i 1) w S_N) :=
    Finset.single_le_sum (f := fun i : Fin N ↦
        holderNormOn α S_N (multiDerivWithin (Pi.single i 1) w S_N))
      (fun _ _ ↦ holderNormOn_nonneg _ _ _) (Finset.mem_univ (lastIdx hN))
  exact hterm.trans (le_add_of_nonneg_left (supNormOn_nonneg S_N w))

/-- Any $v \in C^{2+\alpha}(\overline{B})$ ($N \ge 1$, $\alpha \in (0, 1)$) has weighted equatorial
second partial derivatives `weightedEqHessExt hN v i j` in $C^\alpha(\overline{B})$ with
$|x_N D^2_{x'} v|_{\alpha,\overline{B}} \le 3 (N - 1)^2 |v|_{2+\alpha,\overline{B}}$. -/
theorem memCkHolderClosedBall_weightedEqHessExt_of_two (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemCkHolderClosedBall 1 2 α v) :
    (∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN v i j)) ∧
      weightedEqHessHolderNorm hN α v ≤
        3 * ((N - 1 : ℕ) : ℝ) ^ 2 * ckHolderNorm 1 2 α v := by
  set S_N := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  obtain ⟨_, _, hv_cd, hv_H⟩ := (memCkHolderClosedBall_def 1 2 α v).mp hv
  have hlast_cont : Continuous (lastCoord hN) := by
    have hfn : lastCoord hN = lastCoordCLM hN := funext fun x ↦ (lastCoordCLM_apply hN x).symm
    rw [hfn]; exact (lastCoordCLM hN).continuous
  have hlast_H : HolderOnWith 2 ⟨α, hα0.le⟩ (lastCoord hN) S_N := by
    have h2 : (2 : ℝ).toNNReal = 2 := by norm_num
    rw [← h2]
    refine holderOnWith_of_forall_abs_sub_le zero_le_two fun x hx y hy ↦ ?_
    have hd_pow : dist x y ≤ 2 ^ (1 - α) * dist x y ^ α := by
      have h1 : (2 : ℝ) ^ (1 - α) * dist x y ^ α = 2 * (dist x y / 2) ^ α := by
        rw [Real.div_rpow dist_nonneg zero_le_two, show (2 : ℝ) ^ (1 - α) = 2 / 2 ^ α by
          rw [Real.rpow_sub two_pos, Real.rpow_one]]
        ring
      have hd2 : dist x y ≤ 2 := by
        rw [dist_eq_norm]
        linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
      · simp [← hd0, Real.zero_rpow hα0.ne']
      · have hq : dist x y / 2 ≤ (dist x y / 2) ^ α := by
          conv_lhs => rw [← Real.rpow_one (dist x y / 2)]
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hα1.le
        linarith
    have h2pow : (2 : ℝ) ^ (1 - α) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    have hlin : |lastCoord hN x - lastCoord hN y| ≤ dist x y := by
      rw [← lastCoordCLM_apply, ← lastCoordCLM_apply, ← map_sub, lastCoordCLM_apply, dist_eq_norm]
      exact abs_lastCoord_le_norm hN (x - y)
    exact hlin.trans
      (hd_pow.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg dist_nonneg α)))
  have hlast_bdd : BddAbove ((fun x ↦ |lastCoord hN x|) '' S_N) :=
    bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hlast_cont.continuousOn
  have hlast_norm : holderNormOn α S_N (lastCoord hN) ≤ 3 := by
    rw [holderNormOn_def]
    have hs1 : supNormOn S_N (lastCoord hN) ≤ 1 :=
      supNormOn_le_of_forall zero_le_one fun x hx ↦
        (abs_lastCoord_le_norm hN x).trans (mem_closedBall_zero_iff.mp hx)
    have hs2 : holderSeminormOn α S_N (lastCoord hN) ≤ 2 :=
      holderSeminormOn_le_of_holderOnWith hlast_H
    linarith
  have hpt : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN v i j) ∧
        holderNormOn α S_N (weightedEqHessExt hN v i j) ≤ 3 * ckHolderNorm 1 2 α v := by
    intro i j
    let γ : Fin N → ℕ := Pi.single ⟨i.1, by omega⟩ 1 + Pi.single ⟨j.1, by omega⟩ 1
    have hγ_ord : multiOrder γ = 2 := by
      simp [γ, multiOrder_add, multiOrder_single]
    have hγ_eq : γ ∈ multiIndicesEq N 2 := mem_multiIndicesEq.mpr hγ_ord
    have hγ_le : γ ∈ multiIndicesLe N 2 := mem_multiIndicesLe.mpr hγ_ord.le
    let g := multiDerivWithin γ v S_N
    have hg_cont : ContinuousOn g S_N := continuousOn_multiDerivWithin γ hγ_ord.le one_pos hv_cd
    have hg_bdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hg_cont
    obtain ⟨Kg, hKg⟩ := hv_H hα0 γ hγ_eq
    have heq : Set.EqOn (weightedEqHessExt hN v i j) (fun x ↦ lastCoord hN x * g x) S_N := by
      rw [weightedEqHessExt_def]
      exact eqOn_closedBallExt_of_continuousOn (hlast_cont.continuousOn.mul hg_cont) fun y hy ↦ by
        dsimp only [g, γ]
        rw [multiDerivWithin_closedBall_eq_multiDeriv _ v hy]
    set C_ij : ℝ := supNormOn S_N (lastCoord hN) * Kg + 2 * supNormOn S_N g
    have hC_ij : 0 ≤ C_ij := by
      dsimp only [C_ij]
      positivity [supNormOn_nonneg S_N (lastCoord hN), supNormOn_nonneg S_N g, Kg.coe_nonneg]
    have hprod_H : HolderOnWith C_ij.toNNReal ⟨α, hα0.le⟩ (fun x ↦ lastCoord hN x * g x) S_N :=
      holderOnWith_of_forall_abs_sub_le hC_ij fun x hx y hy ↦ by
        rw [show lastCoord hN x * g x - lastCoord hN y * g y =
          lastCoord hN x * (g x - g y) + (lastCoord hN x - lastCoord hN y) * g y by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        dsimp only [C_ij]
        rw [add_mul, mul_assoc, mul_assoc]
        refine add_le_add ?_ ?_
        · exact mul_le_mul (abs_le_supNormOn hlast_bdd hx)
            (by simpa [Real.dist_eq] using hKg.dist_le hx hy)
            (abs_nonneg _) (supNormOn_nonneg _ _)
        · rw [mul_comm (supNormOn S_N g), ← mul_assoc]
          exact mul_le_mul (by simpa [Real.dist_eq] using hlast_H.dist_le hx hy)
            (abs_le_supNormOn hg_bdd hy) (abs_nonneg _)
            (mul_nonneg zero_le_two (Real.rpow_nonneg dist_nonneg α))
    have hmem_ij : MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN v i j) :=
      (memCkHolderClosedBall_congr heq.symm).mp
        ((memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hprod_H⟩)
    have hg_norm : holderNormOn α S_N g ≤ ckHolderNorm 1 2 α v := by
      rw [holderNormOn_def, ckHolderNorm_def]
      simp only [hα0, ↓reduceIte]
      exact add_le_add
        (Finset.single_le_sum (f := fun δ ↦ supNormOn S_N (multiDerivWithin δ v S_N))
          (fun _ _ ↦ supNormOn_nonneg _ _) hγ_le)
        (Finset.single_le_sum (f := fun δ ↦ holderSeminormOn α S_N (multiDerivWithin δ v S_N))
          (fun _ _ ↦ holderSeminormOn_nonneg _ _ _) hγ_eq)
    have hbd_ij : holderNormOn α S_N (weightedEqHessExt hN v i j) ≤ 3 * ckHolderNorm 1 2 α v := by
      rw [holderNormOn_congr heq]
      exact (holderNormOn_mul_le (α := ⟨α, hα0.le⟩) hα0 hlast_bdd hg_bdd ⟨2, hlast_H⟩ ⟨Kg, hKg⟩
        ).trans (mul_le_mul hlast_norm hg_norm (holderNormOn_nonneg _ _ _) zero_le_three)
    exact ⟨hmem_ij, hbd_ij⟩
  refine ⟨fun i j ↦ (hpt i j).1, ?_⟩
  rw [weightedEqHessHolderNorm_def]
  have hinner : ∀ i : Fin (N - 1),
      ∑ j : Fin (N - 1), holderNormOn α S_N (weightedEqHessExt hN v i j) ≤
        ((N - 1 : ℕ) : ℝ) * (3 * ckHolderNorm 1 2 α v) := fun i ↦ by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _
      (3 * ckHolderNorm 1 2 α v) fun j _ ↦ (hpt i j).2
  have houter : ∑ i : Fin (N - 1),
        ∑ j : Fin (N - 1), holderNormOn α S_N (weightedEqHessExt hN v i j) ≤
      ((N - 1 : ℕ) : ℝ) * (((N - 1 : ℕ) : ℝ) * (3 * ckHolderNorm 1 2 α v)) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _
      (((N - 1 : ℕ) : ℝ) * (3 * ckHolderNorm 1 2 α v)) fun i _ ↦ hinner i
  exact houter.trans_eq (by ring)

/-- Weighted equatorial Hessian estimate for `liftEquatorialFn Z` when
$Z \in C^{2+\alpha}(\overline{D})$ ($N \ge 1$, $\alpha \in (0, 1)$). -/
theorem exists_weightedEqHessHolderNorm_liftEquatorialFn_le (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemCkHolderClosedBall 1 2 α Z →
        (∀ i j : Fin (N - 1),
          MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN (liftEquatorialFn Z) i j)) ∧
        weightedEqHessHolderNorm hN α (liftEquatorialFn Z) ≤ C * ckHolderNorm 1 2 α Z := by
  set C : ℝ := 3 * ((N - 1 : ℕ) : ℝ) ^ 2 + 1
  refine ⟨C, by positivity, fun {Z} hZ ↦ ?_⟩
  obtain ⟨hLift, hLift_le⟩ := memCkHolderClosedBall_liftEquatorialFn (N := N) hZ
  obtain ⟨hmem, hbd⟩ := memCkHolderClosedBall_weightedEqHessExt_of_two hN hα0 hα1 hLift
  refine ⟨hmem, ?_⟩
  calc weightedEqHessHolderNorm hN α (liftEquatorialFn Z)
      ≤ 3 * ((N - 1 : ℕ) : ℝ) ^ 2 * ckHolderNorm 1 2 α (liftEquatorialFn Z) := hbd
    _ ≤ 3 * ((N - 1 : ℕ) : ℝ) ^ 2 * ckHolderNorm 1 2 α Z :=
        mul_le_mul_of_nonneg_left hLift_le (by positivity)
    _ ≤ C * ckHolderNorm 1 2 α Z :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (ckHolderNorm_nonneg 1 2 α Z)

/-- **Combined $Z_2$ regularity and weighted Schauder estimate**: for $N \ge 2$ and
$\alpha \in (0, 1)$, there exists $C > 0$ depending only on $N$ and $\alpha$ such that whenever
$w \in C^{1+\alpha}(\overline{B})$ and $Z_2$ solves
`IsEquatorialPoissonSolution (restrictEquatorialFn (partialLastClosedBall _ w)) 0 Z₂` on $D$, one
has $Z_2 \in C^{2+\alpha}(\overline{D})$, $\mathrm{liftEquatorialFn}\,Z_2 \in
C^{1+\alpha}(\overline{B})$, $x_N \partial^2_{x_i x_j}(\mathrm{liftEquatorialFn}\,Z_2) \in
C^\alpha(\overline{B})$, and
$|\mathrm{liftEquatorialFn}\,Z_2|_{1+\alpha,\overline{B}} +
|x_N D^2_{x'}(\mathrm{liftEquatorialFn}\,Z_2)|_{\alpha,\overline{B}} \le C\,
|w|_{1+\alpha,\overline{B}}$. -/
theorem exists_equatorialPoisson_Z2_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
      {Z₂ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemCkHolderClosedBall 1 1 α w →
      IsEquatorialPoissonSolution
        (restrictEquatorialFn (partialLastClosedBall (by omega) w)) 0 Z₂ →
        MemCkHolderClosedBall 1 2 α Z₂ ∧
          MemCkHolderClosedBall 1 1 α (liftEquatorialFn Z₂) ∧
          (∀ i j : Fin (N - 1),
            MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) (liftEquatorialFn Z₂) i j)) ∧
          ckHolderNorm 1 1 α (liftEquatorialFn Z₂) +
            weightedEqHessHolderNorm (by omega) α (liftEquatorialFn Z₂) ≤
              C * ckHolderNorm 1 1 α w := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C_sch, hC_sch, hsch⟩ := exists_equatorialPoisson_zero_ckHolderNorm_two_le hN hα0 hα1
  obtain ⟨C_emb, hC_emb, hemb⟩ := exists_ckHolderNorm_le_of_le (N := N - 1)
    (k₁ := 1) (k₂ := 2) (α₁ := α) (α₂ := α) hα0.le hα1 hα1 (by push_cast; linarith)
  obtain ⟨C_hess, hC_hess, hhess⟩ := exists_weightedEqHessHolderNorm_liftEquatorialFn_le
    hN1 hα0 hα1
  refine ⟨(C_emb + C_hess) * C_sch, by positivity, fun {w Z₂} hw hZ₂ ↦ ?_⟩
  obtain ⟨hdw_mem, hdw_norm⟩ := memCkHolderClosedBall_zero_partialLastClosedBall hN1 hα0 hα1 hw
  obtain ⟨hf_mem, hf_norm⟩ := memCkHolderClosedBall_restrictEquatorialFn hdw_mem
  rw [ckHolderNorm_zero_order_of_pos 1 hα0, ckHolderNorm_zero_order_of_pos 1 hα0] at hf_norm
  obtain ⟨hZ₂_two, hZ₂_two_norm⟩ := hsch hf_mem hZ₂
  obtain ⟨hZ₂_one, hZ₂_one_norm⟩ := hemb Z₂ hZ₂_two
  obtain ⟨hLift_one, hLift_one_norm⟩ := memCkHolderClosedBall_one_liftEquatorialFn (N := N) hZ₂_one
  obtain ⟨hHess_mem, hHess_norm⟩ := hhess hZ₂_two
  have hf_le_w : holderNormOn α (Metric.closedBall 0 1)
      (restrictEquatorialFn (partialLastClosedBall hN1 w)) ≤ ckHolderNorm 1 1 α w :=
    hf_norm.trans hdw_norm
  have hZ₂_le_w : ckHolderNorm 1 2 α Z₂ ≤ C_sch * ckHolderNorm 1 1 α w :=
    hZ₂_two_norm.trans (mul_le_mul_of_nonneg_left hf_le_w hC_sch.le)
  refine ⟨hZ₂_two, hLift_one, hHess_mem, ?_⟩
  calc ckHolderNorm 1 1 α (liftEquatorialFn Z₂) +
        weightedEqHessHolderNorm hN1 α (liftEquatorialFn Z₂)
      ≤ C_emb * ckHolderNorm 1 2 α Z₂ + C_hess * ckHolderNorm 1 2 α Z₂ :=
        add_le_add (hLift_one_norm.trans hZ₂_one_norm) hHess_norm
    _ = (C_emb + C_hess) * ckHolderNorm 1 2 α Z₂ := by ring
    _ ≤ (C_emb + C_hess) * (C_sch * ckHolderNorm 1 1 α w) :=
        mul_le_mul_of_nonneg_left hZ₂_le_w (by positivity)
    _ = (C_emb + C_hess) * C_sch * ckHolderNorm 1 1 α w := by ring

end Papers.arxiv_2212_00413
