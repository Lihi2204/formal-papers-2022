module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16686.SaddleEquivalence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Primal Box Radii, Minimum-Norm Dual Bounds, and Lemma 1

Formalization of Section 6.1 (`eq:zerograd_1`, `eq:zerograd_2`, Lemma 1, and `eq:ry-sf`) of
D. Yarmoshik, A. Rogozin, O. O. Khamisov, P. Dvurechensky, and A. Gasnikov, *Decentralized convex
optimization under affine constraints for power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Primal box radii and objective gradient supremum norms**: `privateRadius`,
  `stackedPrivateRadius`, `sharedRadius`, `sharedCopiesRadius`, `primalCombinedRadius`,
  `maxGradNormBx`, `maxGradNormTx`, `maxLocalGradNormTx`.
- **Section 6.1 dual bounds and Lemma 1**: `dualRadiusY`, `dualRadiusTildeY`,
  `dualCombinedRadius`, `privateSpaceEquivFlat`, `norm_coupledConMatrix_transpose_toEuclideanLin`,
  interior stationarity (`eq:zerograd_1`, `eq:zerograd_2`), minimum-norm dual bounds,
  equality-only orthogonal projection lift, `ballDistDualSet`, Lemma 1 forward and strict-slack
  converse, `exists_ball_distSaddlePoint_of_interior_centralSaddlePoint`, and
  `lemma1_active_box_counterexample`.

## Source correspondence

- Section 6.1 (`eq:zerograd_1`, `eq:zerograd_2`, Lemma 1, `eq:ry-sf`, `main.tex:486-526`) of
  `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

In Section 6.1 (`eq:zerograd_1`, `eq:zerograd_2`, Lemma 1), `∇_x L = 0` and `∇_{x̃} L = 0` omit the
normal-cone multipliers of the box constraints `X` and `X̃`. They hold when `(x*, x̃*)` lies in
`interior X × interior X̃`, whereas when a box bound is active `‖y*‖` can exceed `R_{by}` and the
ball-constrained problem need not recover the unconstrained saddle point
(`lemma1_active_box_counterexample`).
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Primal Box Radii and Objective Gradient Supremum Norms -/

section PrimalRadiiAndGradNorms

/-- Compactness of the replicated shared box `sharedCopiesBox P`. -/
theorem isCompact_sharedCopiesBox {l : ℕ} (P : DistributedProgram l) :
    IsCompact (sharedCopiesBox P) := by
  have himg : sharedCopiesBox P =
      (PiLp.homeomorph 2 (fun _ : Fin l ↦ SharedSpace P)).symm ''
        {v : Fin l → SharedSpace P | ∀ k, v k ∈ sharedBox P} := by
    ext x; simp only [mem_sharedCopiesBox_iff, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv⟩
  rw [himg]
  exact (isCompact_pi_infinite fun _ ↦ isCompact_sharedBox P).image
    (PiLp.homeomorph 2 _).symm.continuous

/-- Compactness of the centralized primal box `centralPrimalSet P`. -/
theorem isCompact_centralPrimalSet {l : ℕ} (P : DistributedProgram l) :
    IsCompact (centralPrimalSet P) := by
  exact (isCompact_privateBoxSet P).prod (isCompact_sharedBox P)

/-- Radius `R_{x^k} = sup_{x ∈ X^k} ‖x‖` of agent `k`'s private box (`main.tex:560`). -/
noncomputable def privateRadius {l : ℕ} (P : DistributedProgram l) (k : Fin l) : ℝ :=
  sSup (norm '' privateBox P k)

theorem privateRadius_def {l : ℕ} (P : DistributedProgram l) (k : Fin l) :
    privateRadius P k = sSup (norm '' privateBox P k) := by rfl

/-- Radius `R_x = sup_{bx ∈ X} ‖bx‖` of the stacked private box `privateBoxSet P`. -/
noncomputable def stackedPrivateRadius {l : ℕ} (P : DistributedProgram l) : ℝ :=
  sSup (norm '' privateBoxSet P)

theorem stackedPrivateRadius_def {l : ℕ} (P : DistributedProgram l) :
    stackedPrivateRadius P = sSup (norm '' privateBoxSet P) := by rfl

/-- Radius `R_{x̃} = sup_{tx ∈ X̃} ‖tx‖` of the shared box `sharedBox P`. -/
noncomputable def sharedRadius {l : ℕ} (P : DistributedProgram l) : ℝ :=
  sSup (norm '' sharedBox P)

theorem sharedRadius_def {l : ℕ} (P : DistributedProgram l) :
    sharedRadius P = sSup (norm '' sharedBox P) := by rfl

/-- Radius `R_{tbx} = sup_{tbx ∈ X̃^l} ‖tbx‖` of the replicated shared box `sharedCopiesBox P`. -/
noncomputable def sharedCopiesRadius {l : ℕ} (P : DistributedProgram l) : ℝ :=
  sSup (norm '' sharedCopiesBox P)

theorem sharedCopiesRadius_def {l : ℕ} (P : DistributedProgram l) :
    sharedCopiesRadius P = sSup (norm '' sharedCopiesBox P) := by rfl

/-- Combined primal domain radius `R_{x x̃} = √(R_x² + R_{tbx}²)` (`main.tex:691-693`). -/
noncomputable def primalCombinedRadius {l : ℕ} (P : DistributedProgram l) : ℝ :=
  Real.sqrt (stackedPrivateRadius P ^ 2 + sharedCopiesRadius P ^ 2)

theorem primalCombinedRadius_def {l : ℕ} (P : DistributedProgram l) :
    primalCombinedRadius P =
      Real.sqrt (stackedPrivateRadius P ^ 2 + sharedCopiesRadius P ^ 2) := by rfl

theorem privateRadius_nonneg {l : ℕ} (P : DistributedProgram l) (k : Fin l) :
    0 ≤ privateRadius P k := by
  exact Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x

theorem stackedPrivateRadius_nonneg {l : ℕ} (P : DistributedProgram l) :
    0 ≤ stackedPrivateRadius P := by
  exact Real.sSup_nonneg <| by rintro _ ⟨bx, _, rfl⟩; exact norm_nonneg bx

theorem sharedRadius_nonneg {l : ℕ} (P : DistributedProgram l) :
    0 ≤ sharedRadius P := by
  exact Real.sSup_nonneg <| by rintro _ ⟨tx, _, rfl⟩; exact norm_nonneg tx

theorem sharedCopiesRadius_nonneg {l : ℕ} (P : DistributedProgram l) :
    0 ≤ sharedCopiesRadius P := by
  exact Real.sSup_nonneg <| by rintro _ ⟨tbx, _, rfl⟩; exact norm_nonneg tbx

theorem primalCombinedRadius_nonneg {l : ℕ} (P : DistributedProgram l) :
    0 ≤ primalCombinedRadius P := by
  exact Real.sqrt_nonneg _

theorem norm_le_privateRadius {l : ℕ} {P : DistributedProgram l} {k : Fin l}
    {x : EuclideanSpace ℝ (Fin (P.n k))} (hx : x ∈ privateBox P k) :
    ‖x‖ ≤ privateRadius P k := by
  exact le_csSup ((isCompact_privateBox P k).image continuous_norm).bddAbove ⟨x, hx, rfl⟩

theorem norm_le_stackedPrivateRadius {l : ℕ} {P : DistributedProgram l}
    {bx : PrivateSpace P} (hbx : bx ∈ privateBoxSet P) :
    ‖bx‖ ≤ stackedPrivateRadius P := by
  exact le_csSup ((isCompact_privateBoxSet P).image continuous_norm).bddAbove ⟨bx, hbx, rfl⟩

theorem norm_le_sharedRadius {l : ℕ} {P : DistributedProgram l}
    {tx : SharedSpace P} (htx : tx ∈ sharedBox P) :
    ‖tx‖ ≤ sharedRadius P := by
  exact le_csSup ((isCompact_sharedBox P).image continuous_norm).bddAbove ⟨tx, htx, rfl⟩

theorem norm_le_sharedCopiesRadius {l : ℕ} {P : DistributedProgram l}
    {tbx : SharedCopies P} (htbx : tbx ∈ sharedCopiesBox P) :
    ‖tbx‖ ≤ sharedCopiesRadius P := by
  exact le_csSup ((isCompact_sharedCopiesBox P).image continuous_norm).bddAbove ⟨tbx, htbx, rfl⟩

/-- When `sharedBox P` is nonempty, `sharedCopiesRadius P = √l * sharedRadius P`. -/
theorem sharedCopiesRadius_eq_sqrt_mul_sharedRadius {l : ℕ} {P : DistributedProgram l}
    (hne : (sharedBox P).Nonempty) :
    sharedCopiesRadius P = Real.sqrt l * sharedRadius P := by
  obtain ⟨tx₀, htx₀⟩ := hne
  have hne_copies : (norm '' sharedCopiesBox P).Nonempty :=
    ⟨‖constSharedCopies P tx₀‖, constSharedCopies P tx₀, fun _ ↦ htx₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_copies ?_
    rintro _ ⟨tbx, htbx, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (sharedRadius_nonneg P)),
      PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
    calc ∑ k : Fin l, ‖tbx k‖ ^ 2
        ≤ ∑ _ : Fin l, sharedRadius P ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_sharedRadius (htbx k)) 2
      _ = (l : ℝ) * sharedRadius P ^ 2 := by simp
  · rcases eq_or_ne l 0 with rfl | hl
    · simp [sharedCopiesRadius_def, show sharedCopiesBox P = {0} from
        Set.eq_singleton_iff_unique_mem.mpr ⟨fun k ↦ Fin.elim0 k, fun x _ ↦ Subsingleton.elim x 0⟩]
    · have hl_pos : (0 : ℝ) < Real.sqrt l :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl))
      rw [← le_div_iff₀' hl_pos]
      refine csSup_le ⟨‖tx₀‖, tx₀, htx₀, rfl⟩ ?_
      rintro _ ⟨tx, htx, rfl⟩
      rw [le_div_iff₀' hl_pos, ← norm_constSharedCopies]
      exact norm_le_sharedCopiesRadius fun _ ↦ htx

/-- Supremum norm `max_{(bx, tx) ∈ X × X̃} ‖∇_{bx} f(bx, tx)‖` (`eq:ry-sf`). -/
noncomputable def maxGradNormBx {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))) : ℝ :=
  sSup ((fun p : PrivateSpace P × SharedSpace P ↦
    ‖WithLp.toLp 2 (fun k ↦ gX k (p.1 k) p.2)‖) '' centralPrimalSet P)

theorem maxGradNormBx_def {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))) :
    maxGradNormBx P gX = sSup ((fun p : PrivateSpace P × SharedSpace P ↦
      ‖WithLp.toLp 2 (fun k ↦ gX k (p.1 k) p.2)‖) '' centralPrimalSet P) := by rfl

/-- Supremum norm `max_{(bx, tx) ∈ X × X̃} ‖∑_k ∇_{x̃} f^k(x^k, x̃)‖` (`eq:ry-sf`). -/
noncomputable def maxGradNormTx {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  sSup ((fun p : PrivateSpace P × SharedSpace P ↦
    ‖∑ k : Fin l, gTx k (p.1 k) p.2‖) '' centralPrimalSet P)

theorem maxGradNormTx_def {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    maxGradNormTx P gTx = sSup ((fun p : PrivateSpace P × SharedSpace P ↦
      ‖∑ k : Fin l, gTx k (p.1 k) p.2‖) '' centralPrimalSet P) := by rfl

/-- Maximum single-agent shared gradient norm
`max_{k, x ∈ X^k, tx ∈ X̃} ‖∇_{x̃} f^k(x, tx)‖`. -/
noncomputable def maxLocalGradNormTx {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  sSup {r : ℝ | ∃ k : Fin l, ∃ x ∈ privateBox P k, ∃ tx ∈ sharedBox P, r = ‖gTx k x tx‖}

theorem maxLocalGradNormTx_def {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    maxLocalGradNormTx P gTx =
      sSup {r : ℝ | ∃ k : Fin l, ∃ x ∈ privateBox P k, ∃ tx ∈ sharedBox P,
        r = ‖gTx k x tx‖} := by rfl

theorem maxGradNormBx_nonneg {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))) :
    0 ≤ maxGradNormBx P gX := by
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

theorem maxGradNormTx_nonneg {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ maxGradNormTx P gTx := by
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

theorem maxLocalGradNormTx_nonneg {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ maxLocalGradNormTx P gTx := by
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _

/-- Continuity of `gX k` on `privateBox P k ×ˢ sharedBox P` under `HasSmoothConvexObj`. -/
theorem HasSmoothConvexObj.continuousOn_gX {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) (k : Fin l) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P ↦ gX k q.1 q.2)
      (privateBox P k ×ˢ sharedBox P) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, tx₀⟩ ⟨hx₀, htx₀⟩ ε hε
  have hL1 : 0 < L k + 1 := by linarith [hObj.nonneg_L k]
  have hLpos : 0 < 2 * (L k + 1) := by linarith
  refine ⟨ε / (2 * (L k + 1)), div_pos hε hLpos, ?_⟩
  rintro ⟨x, tx⟩ ⟨hx, htx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  rw [dist_eq_norm]
  have hlip := hObj.grad_lipschitz k x tx x₀ tx₀ hx htx hx₀ htx₀
  have hfst : ‖gX k x tx - gX k x₀ tx₀‖ ≤
      ‖WithLp.toLp 2 (gX k x tx - gX k x₀ tx₀, gTx k x tx - gTx k x₀ tx₀)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖gX k x tx - gX k x₀ tx₀‖ ^ 2 ≤
      ‖gX k x tx - gX k x₀ tx₀‖ ^ 2 + ‖gTx k x tx - gTx k x₀ tx₀‖ ^ 2
    linarith [sq_nonneg ‖gTx k x tx - gTx k x₀ tx₀‖]
  have hprod : ‖WithLp.toLp 2 (x - x₀, tx - tx₀)‖ ≤ ‖x - x₀‖ + ‖tx - tx₀‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖x - x₀‖ ^ 2 + ‖tx - tx₀‖ ^ 2 ≤ (‖x - x₀‖ + ‖tx - tx₀‖) ^ 2
    nlinarith [norm_nonneg (x - x₀), norm_nonneg (tx - tx₀)]
  have hd : ‖x - x₀‖ + ‖tx - tx₀‖ < 2 * (ε / (2 * (L k + 1))) := by linarith [hdist.1, hdist.2]
  have hbound : L k * ‖WithLp.toLp 2 (x - x₀, tx - tx₀)‖ < ε := calc
    L k * ‖WithLp.toLp 2 (x - x₀, tx - tx₀)‖
        ≤ (L k + 1) * (‖x - x₀‖ + ‖tx - tx₀‖) := by
          nlinarith [hObj.nonneg_L k, norm_nonneg (WithLp.toLp 2 (x - x₀, tx - tx₀)), hprod]
      _ < (L k + 1) * (2 * (ε / (2 * (L k + 1)))) := mul_lt_mul_of_pos_left hd hL1
      _ = ε := by field_simp [hL1.ne']
  exact (hfst.trans hlip).trans_lt hbound

/-- Continuity of `gTx k` on `privateBox P k ×ˢ sharedBox P` under `HasSmoothConvexObj`. -/
theorem HasSmoothConvexObj.continuousOn_gTx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) (k : Fin l) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P ↦ gTx k q.1 q.2)
      (privateBox P k ×ˢ sharedBox P) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, tx₀⟩ ⟨hx₀, htx₀⟩ ε hε
  have hL1 : 0 < L k + 1 := by linarith [hObj.nonneg_L k]
  have hLpos : 0 < 2 * (L k + 1) := by linarith
  refine ⟨ε / (2 * (L k + 1)), div_pos hε hLpos, ?_⟩
  rintro ⟨x, tx⟩ ⟨hx, htx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  rw [dist_eq_norm]
  have hlip := hObj.grad_lipschitz k x tx x₀ tx₀ hx htx hx₀ htx₀
  have hsnd : ‖gTx k x tx - gTx k x₀ tx₀‖ ≤
      ‖WithLp.toLp 2 (gX k x tx - gX k x₀ tx₀, gTx k x tx - gTx k x₀ tx₀)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖gTx k x tx - gTx k x₀ tx₀‖ ^ 2 ≤
      ‖gX k x tx - gX k x₀ tx₀‖ ^ 2 + ‖gTx k x tx - gTx k x₀ tx₀‖ ^ 2
    linarith [sq_nonneg ‖gX k x tx - gX k x₀ tx₀‖]
  have hprod : ‖WithLp.toLp 2 (x - x₀, tx - tx₀)‖ ≤ ‖x - x₀‖ + ‖tx - tx₀‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖x - x₀‖ ^ 2 + ‖tx - tx₀‖ ^ 2 ≤ (‖x - x₀‖ + ‖tx - tx₀‖) ^ 2
    nlinarith [norm_nonneg (x - x₀), norm_nonneg (tx - tx₀)]
  have hd : ‖x - x₀‖ + ‖tx - tx₀‖ < 2 * (ε / (2 * (L k + 1))) := by linarith [hdist.1, hdist.2]
  have hbound : L k * ‖WithLp.toLp 2 (x - x₀, tx - tx₀)‖ < ε := calc
    L k * ‖WithLp.toLp 2 (x - x₀, tx - tx₀)‖
        ≤ (L k + 1) * (‖x - x₀‖ + ‖tx - tx₀‖) := by
          nlinarith [hObj.nonneg_L k, norm_nonneg (WithLp.toLp 2 (x - x₀, tx - tx₀)), hprod]
      _ < (L k + 1) * (2 * (ε / (2 * (L k + 1)))) := mul_lt_mul_of_pos_left hd hL1
      _ = ε := by field_simp [hL1.ne']
  exact (hsnd.trans hlip).trans_lt hbound

private lemma bddAbove_gradBx_image {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) :
    BddAbove ((fun p : PrivateSpace P × SharedSpace P ↦
      ‖WithLp.toLp 2 (fun k ↦ gX k (p.1 k) p.2)‖) '' centralPrimalSet P) := by
  have hmaps (k : Fin l) :
      Set.MapsTo (fun p : PrivateSpace P × SharedSpace P ↦ (p.1 k, p.2))
        (centralPrimalSet P) (privateBox P k ×ˢ sharedBox P) :=
    fun _ hp ↦ ⟨hp.1 k, hp.2⟩
  have hcont_coord (k : Fin l) :
      ContinuousOn (fun p : PrivateSpace P × SharedSpace P ↦ gX k (p.1 k) p.2)
        (centralPrimalSet P) :=
    (hObj.continuousOn_gX k).comp
      (((PiLp.continuous_apply 2 _ k).comp continuous_fst).prodMk continuous_snd).continuousOn
      (hmaps k)
  have hcont_stack : ContinuousOn (fun p : PrivateSpace P × SharedSpace P ↦
      (PiLp.homeomorph 2 (fun k ↦ EuclideanSpace ℝ (Fin (P.n k)))).symm
        (fun k ↦ gX k (p.1 k) p.2)) (centralPrimalSet P) :=
    (PiLp.homeomorph 2 _).symm.continuous.comp_continuousOn (continuousOn_pi.mpr hcont_coord)
  exact ((isCompact_centralPrimalSet P).image_of_continuousOn
    (continuous_norm.comp_continuousOn hcont_stack)).bddAbove

private lemma bddAbove_sum_gradTx_image {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) :
    BddAbove ((fun p : PrivateSpace P × SharedSpace P ↦
      ‖∑ k : Fin l, gTx k (p.1 k) p.2‖) '' centralPrimalSet P) := by
  have hmaps (k : Fin l) :
      Set.MapsTo (fun p : PrivateSpace P × SharedSpace P ↦ (p.1 k, p.2))
        (centralPrimalSet P) (privateBox P k ×ˢ sharedBox P) :=
    fun _ hp ↦ ⟨hp.1 k, hp.2⟩
  have hcont_coord (k : Fin l) :
      ContinuousOn (fun p : PrivateSpace P × SharedSpace P ↦ gTx k (p.1 k) p.2)
        (centralPrimalSet P) :=
    (hObj.continuousOn_gTx k).comp
      (((PiLp.continuous_apply 2 _ k).comp continuous_fst).prodMk continuous_snd).continuousOn
      (hmaps k)
  have hcont_sum : ∀ s : Finset (Fin l),
      ContinuousOn (fun p : PrivateSpace P × SharedSpace P ↦
        ∑ k ∈ s, gTx k (p.1 k) p.2) (centralPrimalSet P) := by
    intro s; classical
    refine Finset.induction_on s continuousOn_const fun k t hkt ih ↦ ?_
    rw [show (fun p : PrivateSpace P × SharedSpace P ↦ ∑ j ∈ insert k t, gTx j (p.1 j) p.2) =
      fun p ↦ gTx k (p.1 k) p.2 + ∑ j ∈ t, gTx j (p.1 j) p.2 from
      funext fun p ↦ Finset.sum_insert hkt]
    exact (hcont_coord k).add ih
  exact ((isCompact_centralPrimalSet P).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hcont_sum Finset.univ))).bddAbove

private lemma bddAbove_localGradTx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) :
    BddAbove {r : ℝ | ∃ k : Fin l, ∃ x ∈ privateBox P k, ∃ tx ∈ sharedBox P,
      r = ‖gTx k x tx‖} := by
  have hset : {r : ℝ | ∃ k : Fin l, ∃ x ∈ privateBox P k, ∃ tx ∈ sharedBox P,
      r = ‖gTx k x tx‖} = ⋃ k : Fin l,
        (fun q : EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P ↦ ‖gTx k q.1 q.2‖) ''
          (privateBox P k ×ˢ sharedBox P) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨k, x, hx, tx, htx, hr⟩ ↦ ⟨k, x, tx, ⟨hx, htx⟩, hr.symm⟩,
      fun ⟨k, x, tx, ⟨hx, htx⟩, hr⟩ ↦ ⟨k, x, hx, tx, htx, hr.symm⟩⟩
  rw [hset]
  exact (isCompact_iUnion fun k ↦
    ((isCompact_privateBox P k).prod (isCompact_sharedBox P)).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hObj.continuousOn_gTx k))).bddAbove

/-- Pointwise bound `‖∇_{bx} f(bx, tx)‖ ≤ maxGradNormBx P gX` on `centralPrimalSet P`. -/
theorem norm_gradBx_le_maxGradNormBx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    (hbx : bx ∈ privateBoxSet P) (htx : tx ∈ sharedBox P) :
    ‖WithLp.toLp 2 (fun k ↦ gX k (bx k) tx)‖ ≤ maxGradNormBx P gX := by
  exact le_csSup (bddAbove_gradBx_image hObj) ⟨(bx, tx), ⟨hbx, htx⟩, rfl⟩

/-- Pointwise bound `‖∑_k ∇_{x̃} f^k(bx k, tx)‖ ≤ maxGradNormTx P gTx` on `centralPrimalSet P`. -/
theorem norm_sum_gradTx_le_maxGradNormTx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    (hbx : bx ∈ privateBoxSet P) (htx : tx ∈ sharedBox P) :
    ‖∑ k : Fin l, gTx k (bx k) tx‖ ≤ maxGradNormTx P gTx := by
  exact le_csSup (bddAbove_sum_gradTx_image hObj) ⟨(bx, tx), ⟨hbx, htx⟩, rfl⟩

/-- Pointwise bound `‖∇_{x̃} f^k(x, tx)‖ ≤ maxLocalGradNormTx P gTx` on `privateBox P k × X̃`. -/
theorem norm_gTx_le_maxLocalGradNormTx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) {k : Fin l}
    {x : EuclideanSpace ℝ (Fin (P.n k))} {tx : SharedSpace P}
    (hx : x ∈ privateBox P k) (htx : tx ∈ sharedBox P) :
    ‖gTx k x tx‖ ≤ maxLocalGradNormTx P gTx := by
  exact le_csSup (bddAbove_localGradTx hObj) ⟨k, x, hx, tx, htx, rfl⟩

end PrimalRadiiAndGradNorms

/-! ### 2. Section 6.1: Dual Bounds, Lemma 1, and Active-Box Counterexample -/

section DualBoundsAndLemma1

/-- Coupled dual radius `R_{by} = √l * maxGradNormBx / σ_min^+((Aᵀ, Cᵀ))` (`eq:ry-sf`). -/
noncomputable def dualRadiusY {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))) : ℝ :=
  Real.sqrt l * maxGradNormBx P gX / ((coupledConMatrix P)ᵀ).minPosSingularValue

theorem dualRadiusY_def {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))) :
    dualRadiusY P gX =
      Real.sqrt l * maxGradNormBx P gX / ((coupledConMatrix P)ᵀ).minPosSingularValue := by rfl

theorem dualRadiusY_nonneg {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))) :
    0 ≤ dualRadiusY P gX := by
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (maxGradNormBx_nonneg P gX))
    (Matrix.minPosSingularValue_nonneg _)

/-- Shared dual radius `R_{tby} = √l * maxGradNormTx / σ_min^+((Ãᵀ, C̃ᵀ))` (`eq:ry-sf`). -/
noncomputable def dualRadiusTildeY {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  Real.sqrt l * maxGradNormTx P gTx / ((sharedConMatrix P)ᵀ).minPosSingularValue

theorem dualRadiusTildeY_def {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    dualRadiusTildeY P gTx =
      Real.sqrt l * maxGradNormTx P gTx / ((sharedConMatrix P)ᵀ).minPosSingularValue := by rfl

theorem dualRadiusTildeY_nonneg {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ dualRadiusTildeY P gTx := by
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (maxGradNormTx_nonneg P gTx))
    (Matrix.minPosSingularValue_nonneg _)

/-- Combined dual radius `R_{by tby} = √(R_{by}² + R_{tby}²)` (`main.tex:692-693`). -/
noncomputable def dualCombinedRadius {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  Real.sqrt (dualRadiusY P gX ^ 2 + dualRadiusTildeY P gTx ^ 2)

theorem dualCombinedRadius_def {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    dualCombinedRadius P gX gTx =
      Real.sqrt (dualRadiusY P gX ^ 2 + dualRadiusTildeY P gTx ^ 2) := by rfl

theorem dualCombinedRadius_nonneg {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ dualCombinedRadius P gX gTx := by
  exact Real.sqrt_nonneg _

/-- Isometric flattening equivalence between `PrivateSpace P` and
`EuclideanSpace ℝ (Σ k : Fin l, Fin (P.n k))`. -/
noncomputable def privateSpaceEquivFlat {l : ℕ} (P : DistributedProgram l) :
    PrivateSpace P ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Σ k : Fin l, Fin (P.n k)) where
  toFun bx := WithLp.toLp 2 fun p ↦ bx p.1 p.2
  invFun v := WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun i ↦ v ⟨k, i⟩
  left_inv bx := by ext k i; rfl
  right_inv v := by ext ⟨k, i⟩; rfl
  map_add' _ _ := by ext ⟨k, i⟩; rfl
  map_smul' _ _ := by ext ⟨k, i⟩; rfl
  norm_map' bx := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ (PiLp.norm_sq_eq_of_L2 _ (bx k)).symm

@[simp]
theorem privateSpaceEquivFlat_apply {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (p : Σ k : Fin l, Fin (P.n k)) :
    privateSpaceEquivFlat P bx p = bx p.1 p.2 := by rfl

/-- Identification of `(coupledConMatrix P)ᵀ.toEuclideanLin y` with the flattened tuple of
agent-local adjoints `localAdjoint P k y`. -/
theorem coupledConMatrix_transpose_toEuclideanLin_eq {l : ℕ} (P : DistributedProgram l)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) :
    (coupledConMatrix P)ᵀ.toEuclideanLin y =
      privateSpaceEquivFlat P (WithLp.toLp 2 fun k ↦ localAdjoint P k y) := by
  ext ⟨k, j⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    coupledConMatrix_apply, localAdjoint_def]
  rfl

/-- Isometric identity `‖(coupledConMatrix P)ᵀ y‖ = ‖(localAdjoint P k y)_k‖`. -/
theorem norm_coupledConMatrix_transpose_toEuclideanLin {l : ℕ} (P : DistributedProgram l)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) :
    ‖(coupledConMatrix P)ᵀ.toEuclideanLin y‖ =
      ‖WithLp.toLp 2 fun k ↦ localAdjoint P k y‖ := by
  rw [coupledConMatrix_transpose_toEuclideanLin_eq, LinearIsometryEquiv.norm_map]

private lemma hasGradientAt_sum_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {l : ℕ} {f : Fin l → E → ℝ} {g : Fin l → E} {x : E}
    (h : ∀ k : Fin l, HasGradientAt (f k) (g k) x) :
    HasGradientAt (fun y ↦ ∑ k : Fin l, f k y) (∑ k : Fin l, g k) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (h k).hasFDerivAt
  simp [Finset.sum_apply]

private lemma grad_eq_zero_of_interior_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} {φ : E → ℝ} {x₀ g : E}
    (hconv : Convex ℝ S) (hint : x₀ ∈ interior S) (hmin : ∀ x ∈ S, φ x₀ ≤ φ x)
    (hgrad : HasGradientAt φ g x₀) : g = 0 := by
  have hx₀ : x₀ ∈ S := interior_subset hint
  have hdir (d : E) : 0 ≤ ⟪g, d⟫_ℝ := by
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hevt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x₀ + t • d ∈ S :=
      ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (by simpa using mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨t, htS, ht0⟩ := (hevt.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
      hx₀ hconv (eventually_nhdsWithin_of_forall hmin) hgrad d ⟨t, ht0, htS⟩
  have hpos := hdir g
  have hneg := hdir (-g)
  rw [inner_neg_right] at hneg
  have h0 : ⟪g, g⟫_ℝ = 0 := by linarith
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0

private lemma hasGradientAt_centralLagrangian_bx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    (bx : PrivateSpace P) (tx : SharedSpace P)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    HasGradientAt (fun u : PrivateSpace P ↦ centralLagrangian P (u, tx) (y, ty))
      (WithLp.toLp 2 fun k ↦ gX k (bx k) tx + localAdjoint P k y) bx := by
  have hgrad_part (k : Fin l) : HasGradientAt
      (fun u : PrivateSpace P ↦ P.f k (u k) tx + ⟪y, localResidual P k (u k)⟫_ℝ)
      (WithLp.toLp 2 fun j ↦
        if hj : j = k then hj ▸ (gX k (bx k) tx + localAdjoint P k y) else 0) bx := by
    let πkL : PrivateSpace P →ₗ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨⟨fun u ↦ WithLp.toLp 2 (u k, 0),
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by simp))⟩,
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by simp))⟩
    let πk : PrivateSpace P →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨πkL, πkL.continuous_of_finiteDimensional⟩
    have hpt : πk bx + WithLp.toLp 2 (0, tx) = WithLp.toLp 2 (bx k, tx) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [πk, πkL]) (by simp [πk, πkL]))
    have hcomp := (hpt ▸ (hObj.hasGradientAt k (bx k) tx).hasFDerivAt).comp bx
      (πk.hasFDerivAt.add_const (WithLp.toLp 2 (0, tx)))
    have hfun : ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) ↦
        P.f k z.fst z.snd) ∘ fun u ↦ πk u + WithLp.toLp 2 (0, tx)) =
        fun u ↦ P.f k (u k) tx := funext fun u ↦ by simp [πk, πkL]
    rw [hfun] at hcomp
    let gk : PrivateSpace P :=
      WithLp.toLp 2 fun j ↦ if hj : j = k then hj ▸ localAdjoint P k y else 0
    have hlin : HasFDerivAt (fun u : PrivateSpace P ↦ ⟪y, localResidual P k (u k)⟫_ℝ)
        (InnerProductSpace.toDual ℝ (PrivateSpace P) gk) bx := by
      have hrew : (fun u : PrivateSpace P ↦ ⟪y, localResidual P k (u k)⟫_ℝ) =
          fun u ↦ ⟪gk, u⟫_ℝ + (⟪y, localResidual P k (bx k)⟫_ℝ - ⟪gk, bx⟫_ℝ) := by
        funext u
        have hv := localResidual_inner_sub P y k (u k) (bx k)
        have hgu : ⟪gk, u - bx⟫_ℝ = ⟪localAdjoint P k y, u k - bx k⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single k
            (fun j _ hj ↦ by
              change ⟪if h : j = k then h ▸ localAdjoint P k y else 0, u j - bx j⟫_ℝ = 0
              simp only [hj, ↓reduceDIte, inner_zero_left])
            (by simp)]
          change ⟪if h : k = k then h ▸ localAdjoint P k y else 0, u k - bx k⟫_ℝ = _
          simp only [↓reduceDIte]
        rw [inner_sub_right] at hgu; linarith
      rw [hrew]; exact (innerSL ℝ gk).hasFDerivAt.add_const _
    have hderiv : InnerProductSpace.toDual ℝ (PrivateSpace P)
        (WithLp.toLp 2 fun j ↦
          if hj : j = k then hj ▸ (gX k (bx k) tx + localAdjoint P k y) else 0) =
        ((InnerProductSpace.toDual ℝ _
          (WithLp.toLp 2 (gX k (bx k) tx, gTx k (bx k) tx))).comp πk) +
          InnerProductSpace.toDual ℝ (PrivateSpace P) gk := by
      ext u
      change ⟪WithLp.toLp 2 fun j ↦
          if hj : j = k then hj ▸ (gX k (bx k) tx + localAdjoint P k y) else 0, u⟫_ℝ =
        ⟪WithLp.toLp 2 (gX k (bx k) tx, gTx k (bx k) tx),
          WithLp.toLp 2 (u k, (0 : SharedSpace P))⟫_ℝ + ⟪gk, u⟫_ℝ
      rw [WithLp.prod_inner_apply, inner_zero_right, add_zero, PiLp.inner_apply,
        Finset.sum_eq_single k
          (fun j _ hj ↦ by
            change ⟪if h : j = k then h ▸ (gX k (bx k) tx + localAdjoint P k y) else 0,
              u j⟫_ℝ = 0
            simp only [hj, ↓reduceDIte, inner_zero_left])
          (by simp)]
      have hgk_u : ⟪gk, u⟫_ℝ = ⟪localAdjoint P k y, u k⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single k
          (fun j _ hj ↦ by
            change ⟪if h : j = k then h ▸ localAdjoint P k y else 0, u j⟫_ℝ = 0
            simp only [hj, ↓reduceDIte, inner_zero_left])
          (by simp)]
        change ⟪if h : k = k then h ▸ localAdjoint P k y else 0, u k⟫_ℝ = _
        simp only [↓reduceDIte]
      rw [hgk_u]
      change ⟪if h : k = k then h ▸ (gX k (bx k) tx + localAdjoint P k y) else 0, u k⟫_ℝ =
        ⟪gX k (bx k) tx, u k⟫_ℝ + ⟪localAdjoint P k y, u k⟫_ℝ
      simp only [↓reduceDIte, inner_add_left]
    rw [hasGradientAt_iff_hasFDerivAt, hderiv]; exact hcomp.add hlin
  have hsum := hasGradientAt_sum_fin hgrad_part
  have hφ_eq : (fun u : PrivateSpace P ↦ centralLagrangian P (u, tx) (y, ty)) =
      fun u ↦ (∑ k : Fin l, (P.f k (u k) tx + ⟪y, localResidual P k (u k)⟫_ℝ)) +
        ⟪ty, sharedResidual P tx⟫_ℝ := by
    funext u
    simp [centralLagrangian_def, primalObj_def, coupledResidual_def, inner_sum,
      Finset.sum_add_distrib]
  have hg_eq : (∑ k : Fin l, WithLp.toLp 2 (fun j ↦
      if hj : j = k then hj ▸ (gX k (bx k) tx + localAdjoint P k y) else 0)) =
      WithLp.toLp 2 fun k ↦ gX k (bx k) tx + localAdjoint P k y := by
    ext k i; simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k
      (fun j _ hj ↦ by
        change (if h : k = j then h ▸ (gX j (bx j) tx + localAdjoint P j y) else 0) i = 0
        simp only [hj.symm, ↓reduceDIte, PiLp.zero_apply])
      (by simp)]
    change (if h : k = k then h ▸ (gX k (bx k) tx + localAdjoint P k y) else 0) i = _
    simp only [↓reduceDIte]
  rw [hφ_eq, ← hg_eq, hasGradientAt_iff_hasFDerivAt]
  exact hsum.hasFDerivAt.add_const _

private lemma hasGradientAt_centralLagrangian_tx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    (bx : PrivateSpace P) (tx : SharedSpace P)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    HasGradientAt (fun w : SharedSpace P ↦ centralLagrangian P (bx, w) (y, ty))
      ((∑ k : Fin l, gTx k (bx k) tx) + sharedAdjoint P ty) tx := by
  have hgrad_fk (k : Fin l) : HasGradientAt (fun w : SharedSpace P ↦ P.f k (bx k) w)
      (gTx k (bx k) tx) tx := by
    let πkL : SharedSpace P →ₗ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨⟨fun w ↦ WithLp.toLp 2 (0, w),
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)⟩,
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)⟩
    let πk : SharedSpace P →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨πkL, πkL.continuous_of_finiteDimensional⟩
    have hpt : πk tx + WithLp.toLp 2 (bx k, 0) = WithLp.toLp 2 (bx k, tx) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [πk, πkL]) (by simp [πk, πkL]))
    have hcomp := (hpt ▸ (hObj.hasGradientAt k (bx k) tx).hasFDerivAt).comp tx
      (πk.hasFDerivAt.add_const (WithLp.toLp 2 (bx k, 0)))
    have hfun : ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) ↦
        P.f k z.fst z.snd) ∘ fun w ↦ πk w + WithLp.toLp 2 (bx k, 0)) =
        fun w ↦ P.f k (bx k) w := funext fun w ↦ by simp [πk, πkL]
    rw [hfun] at hcomp; rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1; ext w; simp [πk, πkL]
  have hgrad_res : HasGradientAt (fun w : SharedSpace P ↦ ⟪ty, sharedResidual P w⟫_ℝ)
      (sharedAdjoint P ty) tx := by
    have hrew : (fun w : SharedSpace P ↦ ⟪ty, sharedResidual P w⟫_ℝ) =
        fun w ↦ ⟪sharedAdjoint P ty, w⟫_ℝ +
          (⟪ty, sharedResidual P tx⟫_ℝ - ⟪sharedAdjoint P ty, tx⟫_ℝ) := by
      funext w
      have hv := sharedResidual_inner_sub P ty w tx
      rw [inner_sub_right] at hv; linarith
    rw [hrew, hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ (sharedAdjoint P ty)).hasFDerivAt.add_const _
  have hsum := hasGradientAt_sum_fin hgrad_fk
  have hφ_eq : (fun w : SharedSpace P ↦ centralLagrangian P (bx, w) (y, ty)) =
      fun w ↦ ((∑ k : Fin l, P.f k (bx k) w) + ⟪ty, sharedResidual P w⟫_ℝ) +
        ⟪y, coupledResidual P bx⟫_ℝ := by
    funext w; simp [centralLagrangian_def, primalObj_def]; ring
  rw [hφ_eq, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hsum.hasFDerivAt.add hgrad_res.hasFDerivAt).add_const _

/-- Interior private stationarity (`eq:zerograd_1`, `main.tex:491-493`): at an interior point
`bx ∈ interior (privateBoxSet P)` of a centralized saddle point,
`gX k (bx k) tx + localAdjoint P k y = 0` for every agent `k`. -/
theorem centralSaddlePoint_interior_stationarity_bx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) (hbx_int : bx ∈ interior (privateBoxSet P)) :
    ∀ k : Fin l, gX k (bx k) tx + localAdjoint P k y = 0 := by
  have h0 := grad_eq_zero_of_interior_min (convex_privateBoxSet P) hbx_int
    (fun u hu ↦ hsp.2.2 (u, tx) ⟨hu, hsp.1.2⟩ (y, ty) hsp.2.1)
    (hasGradientAt_centralLagrangian_bx hObj bx tx y ty)
  intro k
  exact congr_fun (congrArg WithLp.ofLp h0) k

/-- Interior shared stationarity (`eq:zerograd_2`, `main.tex:494-496`): at an interior point
`tx ∈ interior (sharedBox P)` of a centralized saddle point,
`(∑_k gTx k (bx k) tx) + sharedAdjoint P ty = 0`. -/
theorem centralSaddlePoint_interior_stationarity_tx {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) (htx_int : tx ∈ interior (sharedBox P)) :
    (∑ k : Fin l, gTx k (bx k) tx) + sharedAdjoint P ty = 0 := by
  exact grad_eq_zero_of_interior_min (convex_sharedBox P) htx_int
    (fun w hw ↦ hsp.2.2 (bx, w) ⟨hsp.1.1, hw⟩ (y, ty) hsp.2.1)
    (hasGradientAt_centralLagrangian_tx hObj bx tx y ty)

/-- Combined interior stationarity (`eq:zerograd_1`, `eq:zerograd_2`). -/
theorem centralSaddlePoint_interior_stationarity {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty)
    (hbx_int : bx ∈ interior (privateBoxSet P)) (htx_int : tx ∈ interior (sharedBox P)) :
    (∀ k : Fin l, gX k (bx k) tx + localAdjoint P k y = 0) ∧
      (∑ k : Fin l, gTx k (bx k) tx) + sharedAdjoint P ty = 0 := by
  exact ⟨centralSaddlePoint_interior_stationarity_bx hObj hsp hbx_int,
    centralSaddlePoint_interior_stationarity_tx hObj hsp htx_int⟩

/-- Minimum-norm coupled dual bound (`main.tex:506-508`, `eq:ry-sf`): under interior private
stationarity and `y ∈ (ker (Aᵀ, Cᵀ))ᗮ`, `‖y‖` and `‖constDistDual l y‖` are bounded by
`maxGradNormBx / σ_min^+((Aᵀ, Cᵀ))` and `dualRadiusY P gX`. -/
theorem norm_dualY_le_of_interior {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) (hbx_int : bx ∈ interior (privateBoxSet P))
    (hy_orth : y ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ) :
    ‖y‖ ≤ maxGradNormBx P gX / ((coupledConMatrix P)ᵀ).minPosSingularValue ∧
      ‖constDistDual l y‖ ≤ dualRadiusY P gX := by
  have hstat := centralSaddlePoint_interior_stationarity_bx hObj hsp hbx_int
  have hadj_norm : ‖(coupledConMatrix P)ᵀ.toEuclideanLin y‖ =
      ‖WithLp.toLp 2 fun k ↦ gX k (bx k) tx‖ := by
    rw [norm_coupledConMatrix_transpose_toEuclideanLin]
    have heq : (WithLp.toLp 2 fun k ↦ localAdjoint P k y) =
        -(WithLp.toLp 2 fun k ↦ gX k (bx k) tx) := by
      ext k i
      have hk := congr_fun (congrArg WithLp.ofLp (hstat k)) i
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at hk ⊢
      linarith
    rw [heq, norm_neg]
  obtain ⟨-, -, -, hy_le⟩ := Matrix.norm_le_of_toEuclideanLin_eq_of_mem_orthogonal_ker rfl hy_orth
  have hgrad_le := norm_gradBx_le_maxGradNormBx hObj hsp.1.1 hsp.1.2
  have hy_bound : ‖y‖ ≤ maxGradNormBx P gX / ((coupledConMatrix P)ᵀ).minPosSingularValue := by
    rw [hadj_norm] at hy_le
    calc ‖y‖ ≤ (((coupledConMatrix P)ᵀ).minPosSingularValue)⁻¹ * maxGradNormBx P gX :=
          hy_le.trans (mul_le_mul_of_nonneg_left hgrad_le
            (inv_nonneg.mpr (Matrix.minPosSingularValue_nonneg _)))
      _ = maxGradNormBx P gX / ((coupledConMatrix P)ᵀ).minPosSingularValue := by
          rw [div_eq_inv_mul]
  refine ⟨hy_bound, ?_⟩
  rw [norm_constDistDual, dualRadiusY_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hy_bound (Real.sqrt_nonneg _)

/-- Minimum-norm shared dual bound (`main.tex:510-512`, `eq:ry-sf`): under interior shared
stationarity and `ty ∈ (ker (Ãᵀ, C̃ᵀ))ᗮ`, `‖ty‖` and `‖constDistDual l ty‖` are bounded by
`maxGradNormTx / σ_min^+((Ãᵀ, C̃ᵀ))` and `dualRadiusTildeY P gTx`. -/
theorem norm_dualTildeY_le_of_interior {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) (htx_int : tx ∈ interior (sharedBox P))
    (hty_orth : ty ∈ (LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin)ᗮ) :
    ‖ty‖ ≤ maxGradNormTx P gTx / ((sharedConMatrix P)ᵀ).minPosSingularValue ∧
      ‖constDistDual l ty‖ ≤ dualRadiusTildeY P gTx := by
  have hstat := centralSaddlePoint_interior_stationarity_tx hObj hsp htx_int
  have hadj : (sharedConMatrix P)ᵀ.toEuclideanLin ty = -∑ k : Fin l, gTx k (bx k) tx := by
    rw [← sharedAdjoint_def]
    exact eq_neg_of_add_eq_zero_right hstat
  obtain ⟨-, -, -, hty_le⟩ :=
    Matrix.norm_le_of_toEuclideanLin_eq_of_mem_orthogonal_ker hadj hty_orth
  rw [norm_neg] at hty_le
  have hgrad_le := norm_sum_gradTx_le_maxGradNormTx hObj hsp.1.1 hsp.1.2
  have hty_bound : ‖ty‖ ≤ maxGradNormTx P gTx / ((sharedConMatrix P)ᵀ).minPosSingularValue := by
    calc ‖ty‖ ≤ (((sharedConMatrix P)ᵀ).minPosSingularValue)⁻¹ * maxGradNormTx P gTx :=
          hty_le.trans (mul_le_mul_of_nonneg_left hgrad_le
            (inv_nonneg.mpr (Matrix.minPosSingularValue_nonneg _)))
      _ = maxGradNormTx P gTx / ((sharedConMatrix P)ᵀ).minPosSingularValue := by
          rw [div_eq_inv_mul]
  refine ⟨hty_bound, ?_⟩
  rw [norm_constDistDual, dualRadiusTildeY_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hty_bound (Real.sqrt_nonneg _)

/-- Scaled shared dual bounds for `[NeZero l]`: under interior shared stationarity and
`ty ∈ (ker (Ãᵀ, C̃ᵀ))ᗮ`, both `‖constDistDual l ((l : ℝ)⁻¹ • ty)‖` and `‖(l : ℝ)⁻¹ • ty‖` are
at most `dualRadiusTildeY P gTx`. -/
theorem norm_scaled_dualTildeY_le_of_interior {l : ℕ} [NeZero l] {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) (htx_int : tx ∈ interior (sharedBox P))
    (hty_orth : ty ∈ (LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin)ᗮ) :
    ‖constDistDual l ((l : ℝ)⁻¹ • ty)‖ ≤ dualRadiusTildeY P gTx ∧
      ‖(l : ℝ)⁻¹ • ty‖ ≤ dualRadiusTildeY P gTx := by
  obtain ⟨hty_le, hconst_le⟩ := norm_dualTildeY_le_of_interior hObj hsp htx_int hty_orth
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  have hinv_le : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have h1_sqrt : (1 : ℝ) ≤ Real.sqrt l := Real.one_le_sqrt.mpr hl1
  have hsmul_le : ‖(l : ℝ)⁻¹ • ty‖ ≤ ‖ty‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg l))]
    exact mul_le_of_le_one_left (norm_nonneg ty) hinv_le
  refine ⟨?_, ?_⟩
  · rw [norm_constDistDual]
    calc Real.sqrt l * ‖(l : ℝ)⁻¹ • ty‖
        ≤ Real.sqrt l * ‖ty‖ := mul_le_mul_of_nonneg_left hsmul_le (Real.sqrt_nonneg _)
      _ = ‖constDistDual l ty‖ := (norm_constDistDual l ty).symm
      _ ≤ dualRadiusTildeY P gTx := hconst_le
  · calc ‖(l : ℝ)⁻¹ • ty‖ ≤ 1 * ‖ty‖ := by rwa [one_mul]
      _ ≤ Real.sqrt l * ‖ty‖ := mul_le_mul_of_nonneg_right h1_sqrt (norm_nonneg ty)
      _ = ‖constDistDual l ty‖ := (norm_constDistDual l ty).symm
      _ ≤ dualRadiusTildeY P gTx := hconst_le

/-- Equality-only orthogonal projection (`main.tex:497-500`): when `P.h = 0` and `P.hShared = 0`,
any interior centralized saddle point `(bx, tx, y0, ty0)` projects orthogonally onto
`(ker (Aᵀ, Cᵀ))ᗮ × (ker (Ãᵀ, C̃ᵀ))ᗮ` to give a centralized saddle point `(bx, tx, y*, ty*)`
satisfying both `dualRadiusY` and `dualRadiusTildeY` bounds unconditionally. -/
theorem exists_centralSaddlePoint_dualRadius_of_eqOnly {l : ℕ} {P : DistributedProgram l}
    (hh : P.h = 0) (hhS : P.hShared = 0)
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y0 : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty0 : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y0 ty0)
    (hbx_int : bx ∈ interior (privateBoxSet P)) (htx_int : tx ∈ interior (sharedBox P)) :
    ∃ (yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
      (tyStar : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)),
      IsCentralSaddlePoint P bx tx yStar tyStar ∧
      yStar ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ ∧
      tyStar ∈ (LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin)ᗮ ∧
      ‖yStar‖ ≤ maxGradNormBx P gX / ((coupledConMatrix P)ᵀ).minPosSingularValue ∧
      ‖constDistDual l yStar‖ ≤ dualRadiusY P gX ∧
      ‖tyStar‖ ≤ maxGradNormTx P gTx / ((sharedConMatrix P)ᵀ).minPosSingularValue ∧
      ‖constDistDual l tyStar‖ ≤ dualRadiusTildeY P gTx := by
  have : IsEmpty (Fin P.h) := ⟨fun j ↦ by have := j.isLt; omega⟩
  have : IsEmpty (Fin P.hShared) := ⟨fun j ↦ by have := j.isLt; omega⟩
  have hfeas := (centralSaddlePoint_to_isCentralizedOpt hsp).1
  have hres_bx : coupledResidual P bx = 0 := by
    ext (i | j)
    · simp [hfeas.2.2.1]
    · exact isEmptyElim j
  have hres_tx : sharedResidual P tx = 0 := by
    ext (i | j)
    · simp [hfeas.2.2.2.2.1]
    · exact isEmptyElim j
  let Ky := LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin
  let Kty := LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin
  let yStar := y0 - Ky.starProjection y0
  let tyStar := ty0 - Kty.starProjection ty0
  have hy_orth : yStar ∈ Kyᗮ := Submodule.sub_starProjection_mem_orthogonal y0
  have hty_orth : tyStar ∈ Ktyᗮ := Submodule.sub_starProjection_mem_orthogonal ty0
  have hy_ker : Ky.starProjection y0 ∈ Ky := Submodule.starProjection_apply_mem Ky y0
  have hty_ker : Kty.starProjection ty0 ∈ Kty := Submodule.starProjection_apply_mem Kty ty0
  have hinner_y (bx' : PrivateSpace P) :
      ⟪yStar, coupledResidual P bx'⟫_ℝ = ⟪y0, coupledResidual P bx'⟫_ℝ := by
    have hker0 : ‖WithLp.toLp 2 fun k ↦ localAdjoint P k (Ky.starProjection y0)‖ = 0 := by
      rw [← norm_coupledConMatrix_transpose_toEuclideanLin, LinearMap.mem_ker.mp hy_ker, norm_zero]
    have hadj0 (k : Fin l) : localAdjoint P k (Ky.starProjection y0) = 0 :=
      congr_fun (congrArg WithLp.ofLp (norm_eq_zero.mp hker0)) k
    have hproj0 : ⟪Ky.starProjection y0, coupledResidual P bx'⟫_ℝ = 0 := by
      calc ⟪Ky.starProjection y0, coupledResidual P bx'⟫_ℝ
          = ⟪Ky.starProjection y0, coupledResidual P bx'⟫_ℝ -
              ⟪Ky.starProjection y0, coupledResidual P bx⟫_ℝ := by
            rw [hres_bx, inner_zero_right, sub_zero]
        _ = ∑ k : Fin l, (⟪Ky.starProjection y0, localResidual P k (bx' k)⟫_ℝ -
              ⟪Ky.starProjection y0, localResidual P k (bx k)⟫_ℝ) := by
            simp only [coupledResidual_def, inner_sum, Finset.sum_sub_distrib]
        _ = ∑ k : Fin l, ⟪localAdjoint P k (Ky.starProjection y0), bx' k - bx k⟫_ℝ :=
            Finset.sum_congr rfl fun k _ ↦ localResidual_inner_sub P _ k (bx' k) (bx k)
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hadj0 k, inner_zero_left]
    simp [yStar, inner_sub_left, hproj0]
  have hinner_ty (tx' : SharedSpace P) :
      ⟪tyStar, sharedResidual P tx'⟫_ℝ = ⟪ty0, sharedResidual P tx'⟫_ℝ := by
    have hadj0 : sharedAdjoint P (Kty.starProjection ty0) = 0 :=
      LinearMap.mem_ker.mp hty_ker
    have hproj0 : ⟪Kty.starProjection ty0, sharedResidual P tx'⟫_ℝ = 0 := by
      have hv := sharedResidual_inner_sub P (Kty.starProjection ty0) tx' tx
      rw [hres_tx, inner_zero_right, sub_zero, hadj0, inner_zero_left] at hv
      exact hv
    simp [tyStar, inner_sub_left, hproj0]
  have hsp_star : IsCentralSaddlePoint P bx tx yStar tyStar := by
    refine ⟨hsp.1, ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩,
      fun ⟨bx', tx'⟩ hp' ⟨y', ty'⟩ hd' ↦ ?_⟩
    have hbase := hsp.2.2 (bx', tx') hp' (y', ty') hd'
    simpa only [centralLagrangian_def, hinner_y bx', hinner_ty tx'] using hbase
  obtain ⟨hy1, hy2⟩ := norm_dualY_le_of_interior hObj hsp_star hbx_int hy_orth
  obtain ⟨hty1, hty2⟩ := norm_dualTildeY_le_of_interior hObj hsp_star htx_int hty_orth
  exact ⟨yStar, tyStar, hsp_star, hy_orth, hty_orth, hy1, hy2, hty1, hty2⟩

/-- Ball-localized distributed dual domain `{d ∈ distDualSet P | ‖d.1‖ ≤ R_y ∧ ‖d.2.1‖ ≤ R_ty}`
(`main.tex:518-525`). -/
def ballDistDualSet {l : ℕ} (P : DistributedProgram l) (R_y R_ty : ℝ) :
    Set (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P) :=
  {d ∈ distDualSet P | ‖d.1‖ ≤ R_y ∧ ‖d.2.1‖ ≤ R_ty}

theorem ballDistDualSet_def {l : ℕ} (P : DistributedProgram l) (R_y R_ty : ℝ) :
    ballDistDualSet P R_y R_ty = {d ∈ distDualSet P | ‖d.1‖ ≤ R_y ∧ ‖d.2.1‖ ≤ R_ty} := by rfl

@[simp, grind =]
theorem mem_ballDistDualSet_iff {l : ℕ} {P : DistributedProgram l} {R_y R_ty : ℝ}
    {d : DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P} :
    d ∈ ballDistDualSet P R_y R_ty ↔
      d ∈ distDualSet P ∧ ‖d.1‖ ≤ R_y ∧ ‖d.2.1‖ ≤ R_ty := by rfl

/-- **Lemma 1 (forward)**: any distributed saddle point `(bx, tbx, bz, by_, tby, tbz)` satisfying
`‖by_‖ ≤ R_y` and `‖tby‖ ≤ R_ty` is a saddle point on
`distPrimalSet P × ballDistDualSet P R_y R_ty`. -/
theorem isDistSaddlePoint_to_ballDistDualSet {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} {R_y R_ty : ℝ}
    {bx : PrivateSpace P} {tbx : SharedCopies P} {bz : DistDualSpace l P.m P.h}
    {by_ : DistDualSpace l P.m P.h} {tby : DistDualSpace l P.mShared P.hShared}
    {tbz : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bx tbx bz by_ tby tbz)
    (hby : ‖by_‖ ≤ R_y) (htby : ‖tby‖ ≤ R_ty) :
    (by_, tby, tbz) ∈ ballDistDualSet P R_y R_ty ∧
      IsSaddlePointOn (distPrimalSet P) (ballDistDualSet P R_y R_ty)
        (distLagrangian P W) (bx, tbx, bz) (by_, tby, tbz) := by
  exact ⟨⟨hsp.2.1, hby, htby⟩, fun p' hp' d' hd' ↦ hsp.2.2 p' hp' d' hd'.1⟩

private lemma distLagrangian_dual_affine {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (p : PrivateSpace P × SharedCopies P × DistDualSpace l P.m P.h)
    (by₁ by₂ : DistDualSpace l P.m P.h)
    (tby₁ tby₂ : DistDualSpace l P.mShared P.hShared)
    (tbz₁ tbz₂ : SharedCopies P) (t : ℝ) :
    distLagrangian P W p
        ((1 - t) • by₁ + t • by₂, (1 - t) • tby₁ + t • tby₂, (1 - t) • tbz₁ + t • tbz₂) =
      (1 - t) * distLagrangian P W p (by₁, tby₁, tbz₁) +
        t * distLagrangian P W p (by₂, tby₂, tbz₂) := by
  simp only [distLagrangian_def, PiLp.add_apply, PiLp.smul_apply, inner_add_left,
    real_inner_smul_left, commAction_add, commAction_smul, inner_add_right,
    real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ k : Fin l, ((1 - t) * P.f k (p.1 k) (p.2.1 k) + t * P.f k (p.1 k) (p.2.1 k)) =
      ∑ k : Fin l, P.f k (p.1 k) (p.2.1 k) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Lemma 1 (strict-slack converse)**: any saddle point on
`distPrimalSet P × ballDistDualSet P R_y R_ty` with strict slack `‖by_‖ < R_y` and
`‖tby‖ < R_ty` is an unconstrained distributed saddle point (`IsDistSaddlePoint`). -/
theorem isDistSaddlePoint_of_ballDistDualSet_lt {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} {R_y R_ty : ℝ}
    {bx : PrivateSpace P} {tbx : SharedCopies P} {bz : DistDualSpace l P.m P.h}
    {by_ : DistDualSpace l P.m P.h} {tby : DistDualSpace l P.mShared P.hShared}
    {tbz : SharedCopies P}
    (hp : (bx, tbx, bz) ∈ distPrimalSet P)
    (hd : (by_, tby, tbz) ∈ ballDistDualSet P R_y R_ty)
    (hsaddle : IsSaddlePointOn (distPrimalSet P) (ballDistDualSet P R_y R_ty)
      (distLagrangian P W) (bx, tbx, bz) (by_, tby, tbz))
    (hby_lt : ‖by_‖ < R_y) (htby_lt : ‖tby‖ < R_ty) :
    IsDistSaddlePoint P W bx tbx bz by_ tby tbz := by
  refine ⟨hp, hd.1, fun p' hp' ⟨by', tby', tbz'⟩ hd' ↦ ?_⟩
  have hmin : distLagrangian P W (bx, tbx, bz) (by_, tby, tbz) ≤
      distLagrangian P W p' (by_, tby, tbz) := hsaddle p' hp' (by_, tby, tbz) hd
  have hmax : distLagrangian P W (bx, tbx, bz) (by', tby', tbz') ≤
      distLagrangian P W (bx, tbx, bz) (by_, tby, tbz) := by
    let t₁ := (R_y - ‖by_‖) / (‖by' - by_‖ + 1)
    let t₂ := (R_ty - ‖tby‖) / (‖tby' - tby‖ + 1)
    let t := min 1 (min t₁ t₂)
    have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hby_lt) (by positivity)
    have ht₂_pos : 0 < t₂ := div_pos (sub_pos.mpr htby_lt) (by positivity)
    have ht_pos : 0 < t := lt_min zero_lt_one (lt_min ht₁_pos ht₂_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_t₁ : t ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
    have ht_le_t₂ : t ≤ t₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hcone_y : (1 - t) • by_ + t • by' ∈ distDualCone l P.m P.h :=
      convex_distDualCone l P.m P.h hd.1.1 hd'.1 (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hcone_ty : (1 - t) • tby + t • tby' ∈ distDualCone l P.mShared P.hShared :=
      convex_distDualCone l P.mShared P.hShared hd.1.2.1 hd'.2.1
        (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hnorm_y : ‖(1 - t) • by_ + t • by'‖ ≤ R_y := by
      have heq : (1 - t) • by_ + t • by' = by_ + t • (by' - by_) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      have hmul : t * ‖by' - by_‖ ≤ R_y - ‖by_‖ := by
        have hd1 : (0 : ℝ) < ‖by' - by_‖ + 1 := by positivity
        calc t * ‖by' - by_‖ ≤ t * (‖by' - by_‖ + 1) := by nlinarith [ht_pos.le]
          _ ≤ t₁ * (‖by' - by_‖ + 1) := mul_le_mul_of_nonneg_right ht_le_t₁ hd1.le
          _ = R_y - ‖by_‖ := div_mul_cancel₀ _ hd1.ne'
      calc ‖by_ + t • (by' - by_)‖ ≤ ‖by_‖ + ‖t • (by' - by_)‖ := norm_add_le _ _
        _ = ‖by_‖ + t * ‖by' - by_‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ R_y := by linarith
    have hnorm_ty : ‖(1 - t) • tby + t • tby'‖ ≤ R_ty := by
      have heq : (1 - t) • tby + t • tby' = tby + t • (tby' - tby) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      have hmul : t * ‖tby' - tby‖ ≤ R_ty - ‖tby‖ := by
        have hd2 : (0 : ℝ) < ‖tby' - tby‖ + 1 := by positivity
        calc t * ‖tby' - tby‖ ≤ t * (‖tby' - tby‖ + 1) := by nlinarith [ht_pos.le]
          _ ≤ t₂ * (‖tby' - tby‖ + 1) := mul_le_mul_of_nonneg_right ht_le_t₂ hd2.le
          _ = R_ty - ‖tby‖ := div_mul_cancel₀ _ hd2.ne'
      calc ‖tby + t • (tby' - tby)‖ ≤ ‖tby‖ + ‖t • (tby' - tby)‖ := norm_add_le _ _
        _ = ‖tby‖ + t * ‖tby' - tby‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ R_ty := by linarith
    have hmem : ((1 - t) • by_ + t • by', (1 - t) • tby + t • tby',
        (1 - t) • tbz + t • tbz') ∈ ballDistDualSet P R_y R_ty :=
      ⟨⟨hcone_y, hcone_ty, Set.mem_univ _⟩, hnorm_y, hnorm_ty⟩
    have hineq := hsaddle (bx, tbx, bz) hp _ hmem
    rw [distLagrangian_dual_affine] at hineq
    nlinarith
  exact hmax.trans hmin

/-- Existence of a ball-localized distributed saddle point on
`distPrimalSet P × ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx)` from any
interior centralized saddle point with kernel-orthogonal multipliers. -/
theorem exists_ball_distSaddlePoint_of_interior_centralSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty)
    (hbx_int : bx ∈ interior (privateBoxSet P)) (htx_int : tx ∈ interior (sharedBox P))
    (hy_orth : y ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ)
    (hty_orth : ty ∈ (LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin)ᗮ) :
    ∃ (bz : DistDualSpace l P.m P.h) (tbz : SharedCopies P),
      IsDistSaddlePoint P W bx (constSharedCopies P tx) bz
        (constDistDual l y) (constDistDual l ((l : ℝ)⁻¹ • ty)) tbz ∧
      (constDistDual l y, constDistDual l ((l : ℝ)⁻¹ • ty), tbz) ∈
        ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx) ∧
      IsSaddlePointOn (distPrimalSet P)
        (ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx))
        (distLagrangian P W) (bx, constSharedCopies P tx, bz)
        (constDistDual l y, constDistDual l ((l : ℝ)⁻¹ • ty), tbz) := by
  obtain ⟨bz, tbz, hsp_d, -⟩ := centralSaddlePoint_to_distSaddlePoint hW hObj hsp
  have hy_b := (norm_dualY_le_of_interior hObj hsp hbx_int hy_orth).2
  have hty_b := (norm_scaled_dualTildeY_le_of_interior hObj hsp htx_int hty_orth).1
  obtain ⟨hmem, hball⟩ := isDistSaddlePoint_to_ballDistDualSet hsp_d hy_b hty_b
  exact ⟨bz, tbz, hsp_d, hmem, hball⟩

/-- **Source-discrepancy counterexample (`lemma1_active_box_counterexample`, `main.tex:491-526`)**:
on a concrete two-agent smooth strongly convex program (`l = 2`, `X^k = [0, 1]²`,
`f^k(x) = ((x₀ - 2)² + x₁²) / 2`, coupled equality `(1/10)(x⁰₀ + x¹₀) + (x⁰₁ + x¹₁) = 0`)
satisfying all standing assumptions (`IsCommMatrix`, `HasSmoothConvexObj`, nonempty boxes, unique
feasible and optimal primal solution `bx* = 0` with `primalObj = 4` and existing unconstrained
`IsDistSaddlePoint`), `dualRadiusY P gX < 4` and `dualRadiusTildeY P gTx = 0`, yet on
`distPrimalSet P × ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx)` every
ball-constrained saddle point has value strictly `< 2` (vs. `4`) and fails both distributed
feasibility and `IsDistSaddlePoint`. -/
theorem lemma1_active_box_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (P : DistributedProgram 2)
      (gX : ∀ k : Fin 2, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
        EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k : Fin 2, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 2 → ℝ),
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      IsCentralizedOpt P 0 0 ∧ primalObj P 0 0 = 4 ∧
      (∃ bz by_ tby tbz, IsDistSaddlePoint P W 0 0 bz by_ tby tbz) ∧
      dualRadiusY P gX < 4 ∧ dualRadiusTildeY P gTx = 0 ∧
      (∀ bx tbx bz by_ tby tbz,
        (bx, tbx, bz) ∈ distPrimalSet P →
        (by_, tby, tbz) ∈ ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx) →
        IsSaddlePointOn (distPrimalSet P)
          (ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx))
          (distLagrangian P W) (bx, tbx, bz) (by_, tby, tbz) →
        distLagrangian P W (bx, tbx, bz) (by_, tby, tbz) < 2 ∧
          ¬ IsDistributedFeasible P bx tbx ∧
          ¬ IsDistSaddlePoint P W bx tbx bz by_ tby tbz) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected :=
    ⟨fun i j ↦ by
      by_cases h : i = j
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h⟩
  let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  let P : DistributedProgram 2 :=
    { n := fun _ ↦ 2
      nShared := 0
      m := 1
      h := 0
      mShared := 0
      hShared := 0
      f := fun _ x _ ↦ ((x 0 - 2) ^ 2 + x 1 ^ 2) / 2
      A := fun _ ↦ Matrix.of ![![(1 : ℝ) / 10, 1]]
      b := fun _ _ ↦ 0
      C := fun _ ↦ 0
      d := fun _ ↦ isEmptyElim
      ATilde := 0
      bTilde := isEmptyElim
      CTilde := 0
      dTilde := isEmptyElim
      xLo := fun _ _ ↦ 0
      xHi := fun _ _ ↦ 1
      xTildeLo := isEmptyElim
      xTildeHi := isEmptyElim }
  let gX : ∀ k : Fin 2, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)) :=
    fun _ x _ ↦ WithLp.toLp 2 ![x 0 - 2, x 1]
  let gTx : ∀ k : Fin 2, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P :=
    fun _ _ _ ↦ 0
  let L : Fin 2 → ℝ := fun _ ↦ 1
  have hObj : HasSmoothConvexObj P gX gTx L := by
    refine ⟨fun _ ↦ zero_le_one, fun k ↦ ⟨?_, ?_⟩, fun k x tx ↦ ?_,
      fun k x₁ tx₁ x₂ tx₂ _ _ _ _ ↦ ?_⟩
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      exact ⟨convex_privateBox P k hz₁.1 hz₂.1 ha hb hab,
        convex_sharedBox P hz₁.2 hz₂.2 ha hb hab⟩
    · intro z₁ _ z₂ _ a b ha hb hab
      change (((a • z₁ + b • z₂).fst 0 - 2) ^ 2 + ((a • z₁ + b • z₂).fst 1) ^ 2) / 2 ≤
        a * (((z₁.fst 0 - 2) ^ 2 + (z₁.fst 1) ^ 2) / 2) +
          b * (((z₂.fst 0 - 2) ^ 2 + (z₂.fst 1) ^ 2) / 2)
      have hb' : b = 1 - a := by linarith
      have h0 : (a • z₁ + b • z₂).fst 0 = a * z₁.fst 0 + b * z₂.fst 0 := rfl
      have h1 : (a • z₁ + b • z₂).fst 1 = a * z₁.fst 1 + b * z₂.fst 1 := rfl
      rw [h0, h1, hb']
      have hprod : 0 ≤ a * (1 - a) := by rw [← hb']; exact mul_nonneg ha hb
      nlinarith [sq_nonneg (z₁.fst 0 - z₂.fst 0), sq_nonneg (z₁.fst 1 - z₂.fst 1),
        mul_nonneg hprod (sq_nonneg (z₁.fst 0 - z₂.fst 0)),
        mul_nonneg hprod (sq_nonneg (z₁.fst 1 - z₂.fst 1))]
    · let Z := WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P)
      let c0L : Z →ₗ[ℝ] ℝ := ⟨⟨fun z ↦ z.fst 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      let c1L : Z →ₗ[ℝ] ℝ := ⟨⟨fun z ↦ z.fst 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      let c0 : Z →L[ℝ] ℝ := ⟨c0L, c0L.continuous_of_finiteDimensional⟩
      let c1 : Z →L[ℝ] ℝ := ⟨c1L, c1L.continuous_of_finiteDimensional⟩
      let z₀ : Z := WithLp.toLp 2 (x, tx)
      have hd0 := ((c0.hasFDerivAt (x := z₀)).sub_const 2).pow 2
      have hd1 := (c1.hasFDerivAt (x := z₀)).pow 2
      have hd := (hd0.fun_add hd1).mul_const ((1 : ℝ) / 2)
      have hfun : (fun z : Z ↦ P.f k z.fst z.snd) =
          fun z : Z ↦ ((c0 z - 2) ^ 2 + (c1 z) ^ 2) * ((1 : ℝ) / 2) :=
        funext fun z ↦ by
          change ((z.fst 0 - 2) ^ 2 + (z.fst 1) ^ 2) / 2 =
            ((z.fst 0 - 2) ^ 2 + (z.fst 1) ^ 2) * (1 / 2)
          ring
      rw [hasGradientAt_iff_hasFDerivAt, hfun]
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
      rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_zero_left,
        add_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, add_apply, smul_apply, smul_eq_mul,
        nsmul_eq_mul]
      change 1 / 2 * (2 * (x 0 - 2) ^ 1 * z.fst 0 + 2 * (x 1) ^ 1 * z.fst 1) =
        z.fst 0 * (x 0 - 2) + z.fst 1 * x 1
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _)),
        WithLp.prod_norm_sq_eq_of_L2, one_mul, WithLp.prod_norm_sq_eq_of_L2]
      have htx0 : tx₁ - tx₂ = 0 := Subsingleton.elim _ _
      change ‖gX k x₁ tx₁ - gX k x₂ tx₂‖ ^ 2 + ‖(0 : SharedSpace P) - 0‖ ^ 2 ≤
        ‖x₁ - x₂‖ ^ 2 + ‖tx₁ - tx₂‖ ^ 2
      rw [sub_self, htx0, norm_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [gX, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      change ((x₁ 0 - 2) - (x₂ 0 - 2)) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 + 0 ^ 2 ≤
        (x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 + 0 ^ 2
      linarith
  have hres_formula (bx : PrivateSpace P) :
      coupledEqResidual P bx 0 =
        (1 / 10) * bx 0 0 + bx 0 1 + ((1 / 10) * bx 1 0 + bx 1 1) := by
    simp only [coupledEqResidual_def, localEqResidual_def, Fin.sum_univ_two, Pi.add_apply,
      Pi.sub_apply, Matrix.mulVec, dotProduct, P, sub_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hfeas0 : IsCentralizedFeasible P 0 0 := by
    refine ⟨fun k i ↦ ⟨le_rfl, zero_le_one⟩, fun i ↦ isEmptyElim i, ?_,
      fun j ↦ isEmptyElim j, Subsingleton.elim _ _, fun j ↦ isEmptyElim j⟩
    ext i; fin_cases i; simp [hres_formula]
  have huniq_feas {bx : PrivateSpace P} {tx : SharedSpace P}
      (hf : IsCentralizedFeasible P bx tx) : bx = 0 ∧ tx = 0 := by
    refine ⟨?_, Subsingleton.elim _ _⟩
    have h0 := congr_fun hf.2.2.1 0
    rw [hres_formula, Pi.zero_apply] at h0
    have hb00 : 0 ≤ bx 0 0 := (hf.1 0 0).1
    have hb01 : 0 ≤ bx 0 1 := (hf.1 0 1).1
    have hb10 : 0 ≤ bx 1 0 := (hf.1 1 0).1
    have hb11 : 0 ≤ bx 1 1 := (hf.1 1 1).1
    ext k i
    fin_cases k <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.zero_apply] <;> linarith
  have hopt0 : IsCentralizedOpt P 0 0 :=
    ⟨hfeas0, fun bx' tx' hf' ↦ by obtain ⟨rfl, rfl⟩ := huniq_feas hf'; exact le_rfl⟩
  have hval0 : primalObj P 0 0 = 4 := by
    simp [primalObj_def, P]; norm_num
  have hex_dist : ∃ bz by_ tby tbz, IsDistSaddlePoint P W 0 0 bz by_ tby tbz := by
    have hconst0 : constSharedCopies P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
    rw [← hconst0]
    exact (isCentralizedOpt_iff_exists_distSaddlePoint hW hObj).mp hopt0
  have hmax_bx : maxGradNormBx P gX ≤ Real.sqrt 10 := by
    rw [maxGradNormBx_def]
    refine csSup_le ⟨_, ⟨(0, 0), ⟨hfeas0.1, hfeas0.2.1⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨bx, tx⟩, ⟨hbx, _⟩, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖gX 0 (bx 0) tx‖ ^ 2 + ‖gX 1 (bx 1) tx‖ ^ 2 ≤ 10
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [gX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    have h00 := hbx 0 0; have h01 := hbx 0 1; have h10 := hbx 1 0; have h11 := hbx 1 1
    simp only [P] at h00 h01 h10 h11
    nlinarith
  have hσ_pos : ((coupledConMatrix P)ᵀ).minPosSingularValue = Real.sqrt (202 / 100) := by
    let M := (coupledConMatrix P)ᵀ
    have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := by
      intro h0
      let e₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0) := WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
      have hev : (M.toEuclideanLin e₀).ofLp ⟨0, 1⟩ = 0 := by
        have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) ⟨0, 1⟩
        simpa only [LinearMap.coe_toContinuousLinearMap', zero_apply, PiLp.zero_apply] using h0'
      have hval : (M.toEuclideanLin e₀).ofLp ⟨0, 1⟩ = 1 := by
        simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl, e₀]
        simp [P]
      linarith
    obtain ⟨v, -, hv_norm, hv_app⟩ :=
      M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
        hM_ne
    rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hv_app
    change ‖M.toEuclideanLin v‖ = M.minPosSingularValue at hv_app
    have hv_sq : v (Sum.inl 0) ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hMv_sq : ‖M.toEuclideanLin v‖ ^ 2 = 202 / 100 := by
      have hm (k : Fin 2) :
          (M.toEuclideanLin v) ⟨k, 0⟩ = (1 / 10) * v (Sum.inl 0) ∧
            (M.toEuclideanLin v) ⟨k, 1⟩ = v (Sum.inl 0) := by
        constructor
        · simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl]
          simp [P]
        · simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl]
          simp [P]
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, Fin.sum_univ_two]
      change (∑ j : Fin 2, ‖(M.toEuclideanLin v) ⟨0, j⟩‖ ^ 2) +
        (∑ j : Fin 2, ‖(M.toEuclideanLin v) ⟨1, j⟩‖ ^ 2) = 202 / 100
      rw [Fin.sum_univ_two, Fin.sum_univ_two, (hm 0).1, (hm 0).2, (hm 1).1, (hm 1).2]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hv_sq]
    rw [← hv_app, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hMv_sq,
      Real.sq_sqrt (by norm_num)]
  have hRy_lt : dualRadiusY P gX < 4 ∧ Real.sqrt 2 * dualRadiusY P gX < 5 := by
    have hden_pos : (0 : ℝ) < Real.sqrt (202 / 100) := Real.sqrt_pos.mpr (by norm_num)
    have hRy_le : dualRadiusY P gX ≤ Real.sqrt 2 * Real.sqrt 10 / Real.sqrt (202 / 100) := by
      rw [dualRadiusY_def, hσ_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa using hmax_bx) (Real.sqrt_nonneg _)) hden_pos.le
    have hsq1 : (Real.sqrt 2 * Real.sqrt 10) ^ 2 < (7 / 2 * Real.sqrt (202 / 100)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
    have hlt35 : Real.sqrt 2 * Real.sqrt 10 / Real.sqrt (202 / 100) < 7 / 2 := by
      rw [div_lt_iff₀ hden_pos]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq1
    have hrt2_Ry_le :
        Real.sqrt 2 * dualRadiusY P gX ≤ 2 * Real.sqrt 10 / Real.sqrt (202 / 100) := by
      calc Real.sqrt 2 * dualRadiusY P gX
          ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 10 / Real.sqrt (202 / 100)) :=
            mul_le_mul_of_nonneg_left hRy_le (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 10 / Real.sqrt (202 / 100) := by ring
        _ = 2 * Real.sqrt 10 / Real.sqrt (202 / 100) := by
            rw [Real.mul_self_sqrt (by norm_num)]
    have hsq2 : (2 * Real.sqrt 10) ^ 2 < (5 * Real.sqrt (202 / 100)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have hlt5 : 2 * Real.sqrt 10 / Real.sqrt (202 / 100) < 5 := by
      rw [div_lt_iff₀ hden_pos]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq2
    exact ⟨by linarith, hrt2_Ry_le.trans_lt hlt5⟩
  have hRty_zero : dualRadiusTildeY P gTx = 0 := by
    have h0 : maxGradNormTx P gTx = 0 := by
      rw [maxGradNormTx_def]
      refine le_antisymm (csSup_le ⟨_, ⟨(0, 0), ⟨hfeas0.1, hfeas0.2.1⟩, rfl⟩⟩ ?_)
        (maxGradNormTx_nonneg P gTx)
      rintro _ ⟨_, _, rfl⟩
      simp [gTx]
    simp [dualRadiusTildeY_def, h0]
  refine ⟨G, W, P, gX, gTx, L, hG, hW, hObj, hopt0, hval0, hex_dist, hRy_lt.1, hRty_zero, ?_⟩
  intro bx tbx bz by_ tby tbz hp hd hsaddle
  let bxTest : PrivateSpace P := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1, 0]
  have hbxTest_mem : (bxTest, (0 : SharedCopies P), (0 : DistDualSpace 2 P.m P.h)) ∈
      distPrimalSet P :=
    ⟨fun k i ↦ by fin_cases i <;> simp [bxTest, P], fun _ i ↦ isEmptyElim i, Set.mem_univ _⟩
  have htest_val : distLagrangian P W (bxTest, 0, 0) (by_, tby, tbz) < 2 := by
    have htby0 : tby = 0 := Subsingleton.elim _ _
    rw [distLagrangian_def, htby0]
    simp only [PiLp.zero_apply, commAction_zero, inner_zero_left, inner_zero_right, add_zero,
      Fin.sum_univ_two]
    have hf_test : P.f 0 (bxTest.ofLp 0) 0 = 1 / 2 := by
      change (((1 : ℝ) - 2) ^ 2 + 0 ^ 2) / 2 = 1 / 2; norm_num
    have hres_test (k : Fin 2) : ⟪by_.ofLp k, localResidual P k (bxTest.ofLp k)⟫_ℝ =
        (1 / 10) * by_ k (Sum.inl 0) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      simp only [RCLike.inner_apply, conj_trivial]
      have hlr : (localResidual P k (bxTest.ofLp k)).ofLp (Sum.inl 0) = 1 / 10 := by
        change ((P.A k *ᵥ ![1, 0]) - P.b k) 0 = 1 / 10
        simp [P]
      rw [hlr]
    rw [hf_test, hres_test 0, hres_test 1]
    have hcs : (by_ 0 (Sum.inl 0) + by_ 1 (Sum.inl 0)) ^ 2 ≤ 2 * ‖by_‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
      change (by_ 0 (Sum.inl 0) + by_ 1 (Sum.inl 0)) ^ 2 ≤
        2 * ((∑ i : Fin P.m, (by_ 0 (Sum.inl i)) ^ 2 + ∑ j : Fin P.h, (by_ 0 (Sum.inr j)) ^ 2) +
          (∑ i : Fin P.m, (by_ 1 (Sum.inl i)) ^ 2 + ∑ j : Fin P.h, (by_ 1 (Sum.inr j)) ^ 2))
      dsimp only [P]
      simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      nlinarith [sq_nonneg (by_ 0 (Sum.inl 0) - by_ 1 (Sum.inl 0))]
    have hsum_le : by_ 0 (Sum.inl 0) + by_ 1 (Sum.inl 0) ≤ Real.sqrt 2 * ‖by_‖ := by
      by_cases hneg : by_ 0 (Sum.inl 0) + by_ 1 (Sum.inl 0) ≤ 0
      · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      · push Not at hneg
        exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg by_))
          (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hcs)
    have hby_le : Real.sqrt 2 * ‖by_‖ < 5 :=
      (mul_le_mul_of_nonneg_left hd.2.1 (Real.sqrt_nonneg _)).trans_lt hRy_lt.2
    linarith
  have hsaddle_val_lt : distLagrangian P W (bx, tbx, bz) (by_, tby, tbz) < 2 :=
    (hsaddle (bxTest, 0, 0) hbxTest_mem (by_, tby, tbz) hd).trans_lt htest_val
  have hnot_feas : ¬ IsDistributedFeasible P bx tbx := by
    intro hf_d
    obtain ⟨_, hf_c⟩ := (isDistributedFeasible_iff_const_isCentralizedFeasible P bx tbx).mp hf_d
    obtain ⟨rfl, -⟩ := huniq_feas hf_c
    have htbx0 : tbx = 0 := Subsingleton.elim _ _
    subst htbx0
    have h0_ball : ((0 : DistDualSpace 2 P.m P.h), (0 : DistDualSpace 2 P.mShared P.hShared),
        (0 : SharedCopies P)) ∈ ballDistDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx) :=
      ⟨⟨fun _ j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩,
        by simpa using dualRadiusY_nonneg P gX, by simp [hRty_zero]⟩
    have hge4 : 4 ≤ distLagrangian P W (0, 0, bz) (by_, tby, tbz) := by
      have h := hsaddle (0, 0, bz) hp (0, 0, 0) h0_ball
      rw [distLagrangian_zero_dual, show (0 : SharedCopies P) = constSharedCopies P 0 from
        Subsingleton.elim _ _, distPrimalObj_constSharedCopies, hval0] at h
      exact h
    linarith
  have hnot_dist : ¬ IsDistSaddlePoint P W bx tbx bz by_ tby tbz := by
    intro hsp_d
    obtain ⟨htbx_c, -, hsp_c⟩ := distSaddlePoint_to_centralSaddlePoint hW hsp_d
    have hf_c := (centralSaddlePoint_to_isCentralizedOpt hsp_c).1
    exact hnot_feas ((isDistributedFeasible_iff_const_isCentralizedFeasible P bx tbx).mpr
      ⟨htbx_c, hf_c⟩)
  exact ⟨hsaddle_val_lt, hnot_feas, hnot_dist⟩

end DualBoundsAndLemma1

end Papers.arxiv_2203_16686
