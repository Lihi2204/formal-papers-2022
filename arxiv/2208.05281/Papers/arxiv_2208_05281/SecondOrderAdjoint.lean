module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2208_05281.Defs
public import Papers.arxiv_2208_05281.VariationalTools

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Second-Order Backward Adjoint System

Well-posedness of the corrected backward adjoint system `(2.8)` on `[0, T]` and Hilbert-space
phase-bundle linearized operator infrastructure for Hui Huang and Hansol Park, *Optimal consensus
control models on the sphere* (`arXiv:2208.05281`, Section 2.1).

## Main declarations

* `Papers.arxiv_2208_05281.PhaseHilbert`, `Papers.arxiv_2208_05281.toPhase`: `L²`-product
  phase Hilbert space `(ℝ^d)^N × (ℝ^d)^N` and continuous linear equivalence.
* `Papers.arxiv_2208_05281.secondOrderLinVelMap`, `Papers.arxiv_2208_05281.secondOrderLinCLM`:
  linearized velocity operator and phase-space Carathéodory operator `A(t)` with explicit adjoint
  `adjoint_secondOrderLinCLM_apply`.
* `Papers.arxiv_2208_05281.IsSecondOrderAdjointSol`,
  `Papers.arxiv_2208_05281.secondOrder_adjoint_existsUnique`: Carathéodory backward adjoint
  predicate and global existence/uniqueness on `[0, T]` for `(2.8)` under standard Lean axioms.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Section 2.1):
  - Eq. `(2.8)`: `IsSecondOrderAdjointSol`,
    `secondOrder_adjoint_existsUnique`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Phase Hilbert space and equivalence -/

section PhaseSpace

/-- `L²`-product phase Hilbert space `(ℝ^d)^N × (ℝ^d)^N` for position–velocity pairs. -/
abbrev PhaseHilbert (N d : ℕ) :=
  PiLp 2 (fun _ : Fin 2 ↦ StateHilbert N d)

/-- Continuous linear equivalence between `(StateVec N d × StateVec N d)` and `PhaseHilbert`. -/
noncomputable def toPhase {N d : ℕ} :
    (StateVec N d × StateVec N d) ≃L[ℝ] PhaseHilbert N d :=
  let e : StateVec N d ≃L[ℝ] StateHilbert N d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm
  ((e.prodCongr e).trans
    (ContinuousLinearEquiv.piFinTwo ℝ fun _ : Fin 2 ↦ StateHilbert N d).symm).trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ StateHilbert N d).symm

lemma toPhase_symm_fst_apply {N d : ℕ} (z : PhaseHilbert N d) (i : Fin N) :
    (toPhase.symm z).1 i = z.ofLp 0 i := by
  dsimp only [toPhase]
  simp [PiLp.coe_continuousLinearEquiv]

lemma toPhase_symm_snd_apply {N d : ℕ} (z : PhaseHilbert N d) (i : Fin N) :
    (toPhase.symm z).2 i = z.ofLp 1 i := by
  dsimp only [toPhase]
  simp [PiLp.coe_continuousLinearEquiv]

lemma inner_toPhase {N d : ℕ} (p q y w : StateVec N d) :
    inner ℝ (toPhase (p, q)) (toPhase (y, w)) =
      (∑ i : Fin N, ⟪p i, y i⟫_ℝ) + ∑ i : Fin N, ⟪q i, w i⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply]
  rfl

lemma hasDerivAt_toPhase {N d : ℕ} {p : ℝ → StateVec N d × StateVec N d}
    {dp : StateVec N d × StateVec N d} {t : ℝ} (hp : HasDerivAt p dp t) :
    HasDerivAt (fun s ↦ toPhase (p s)) (toPhase dp) t :=
  toPhase.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

lemma hasDerivAt_toPhase_symm {N d : ℕ} {p : ℝ → PhaseHilbert N d} {dp : PhaseHilbert N d}
    {t : ℝ} (hp : HasDerivAt p dp t) :
    HasDerivAt (fun s ↦ toPhase.symm (p s)) (toPhase.symm dp) t :=
  toPhase.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

lemma norm_toPhase_le {N d : ℕ} (x v : StateVec N d) :
    ‖toPhase (x, v)‖ ≤ Real.sqrt N * (‖x‖ + ‖v‖) := by
  have hsq : ‖toPhase (x, v)‖ ^ 2 ≤ (Real.sqrt N * (‖x‖ + ‖v‖)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toPhase]
    have hx : (∑ i : Fin N, ⟪x i, x i⟫_ℝ) ≤ (Real.sqrt N * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc ∑ i : Fin N, ⟪x i, x i⟫_ℝ
        _ = ∑ i : Fin N, ‖x i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (x i)
        _ ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := by gcongr with i _; exact norm_le_pi_norm x i
        _ = (N : ℝ) * ‖x‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hv : (∑ i : Fin N, ⟪v i, v i⟫_ℝ) ≤ (Real.sqrt N * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc ∑ i : Fin N, ⟪v i, v i⟫_ℝ
        _ = ∑ i : Fin N, ‖v i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (v i)
        _ ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by gcongr with i _; exact norm_le_pi_norm v i
        _ = (N : ℝ) * ‖v‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (Real.sqrt N * ‖x‖) ^ 2 + (Real.sqrt N * ‖v‖) ^ 2 ≤
        (Real.sqrt N * (‖x‖ + ‖v‖)) ^ 2 := by
      have hxy : 0 ≤ 2 * (Real.sqrt N) ^ 2 * ‖x‖ * ‖v‖ := by positivity
      linarith [show (Real.sqrt N * (‖x‖ + ‖v‖)) ^ 2 =
        (Real.sqrt N * ‖x‖) ^ 2 + (Real.sqrt N * ‖v‖) ^ 2 +
          2 * (Real.sqrt N) ^ 2 * ‖x‖ * ‖v‖ by ring]
    exact (add_le_add hx hv).trans hmul
  nlinarith [norm_nonneg (toPhase (x, v)),
    mul_nonneg (Real.sqrt_nonneg N) (add_nonneg (norm_nonneg x) (norm_nonneg v))]

lemma norm_toPhase_symm_fst_le {N d : ℕ} (z : PhaseHilbert N d) :
    ‖(toPhase.symm z).1‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  rw [toPhase_symm_fst_apply]
  exact (PiLp.norm_apply_le (z.ofLp 0) i).trans (PiLp.norm_apply_le z 0)

lemma norm_toPhase_symm_snd_le {N d : ℕ} (z : PhaseHilbert N d) :
    ‖(toPhase.symm z).2‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  rw [toPhase_symm_snd_apply]
  exact (PiLp.norm_apply_le (z.ofLp 1) i).trans (PiLp.norm_apply_le z 1)

lemma lipschitzWith_toPhase (N d : ℕ) :
    LipschitzWith ⟨2 * Real.sqrt N, by positivity⟩ (toPhase (N := N) (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  calc ‖toPhase (a - b)‖
    _ ≤ Real.sqrt N * (‖(a - b).1‖ + ‖(a - b).2‖) := norm_toPhase_le _ _
    _ ≤ Real.sqrt N * (‖a - b‖ + ‖a - b‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le _) (norm_snd_le _))
          (Real.sqrt_nonneg N)
    _ = (2 * Real.sqrt N) * ‖a - b‖ := by ring

end PhaseSpace

/-! ### Linearized dynamics and adjoint operator on `PhaseHilbert` -/

section LinearizedAdjointOp

/-- Linearized velocity right-hand side `D_{(x,v)} (secondOrderVelRHS m γ κ u t)(x t, v t)[y, w]`
restricted to `‖x_i(t)‖ = 1`. -/
noncomputable def secondOrderLinVelMap {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y w : StateVec N d) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -(‖v t i‖ ^ 2) • y i - (2 * ⟪v t i, w i⟫_ℝ) • x t i - (γ / m) • w i +
    (κ / (m * N)) • ∑ j : Fin N,
      (y j - ⟪y i, x t j⟫_ℝ • x t i - ⟪x t i, y j⟫_ℝ • x t i - ⟪x t i, x t j⟫_ℝ • y i) -
    ⟪u i t, y i⟫_ℝ • x t i - ⟪u i t, x t i⟫_ℝ • y i

theorem secondOrderLinVelMap_def {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y w : StateVec N d) (i : Fin N) :
    secondOrderLinVelMap m γ κ x v u t y w i =
      -(‖v t i‖ ^ 2) • y i - (2 * ⟪v t i, w i⟫_ℝ) • x t i - (γ / m) • w i +
        (κ / (m * N)) • ∑ j : Fin N,
          (y j - ⟪y i, x t j⟫_ℝ • x t i - ⟪x t i, y j⟫_ℝ • x t i -
            ⟪x t i, x t j⟫_ℝ • y i) -
        ⟪u i t, y i⟫_ℝ • x t i - ⟪u i t, x t i⟫_ℝ • y i := by
  rfl

/-- Homogeneous adjoint position component `(A(t)^* (p, q))_1` for the second-order system. -/
noncomputable def secondOrderAdjointNegPosLin {N d : ℕ} (m κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : StateVec N d) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -(‖v t i‖ ^ 2) • q i +
    (κ / (m * N)) • ∑ j : Fin N,
      (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j - ⟪x t j, q j⟫_ℝ • x t j) -
    ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t

theorem secondOrderAdjointNegPosLin_def {N d : ℕ} (m κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : StateVec N d) (i : Fin N) :
    secondOrderAdjointNegPosLin m κ x v u t q i =
      -(‖v t i‖ ^ 2) • q i +
        (κ / (m * N)) • ∑ j : Fin N,
          (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j -
            ⟪x t j, q j⟫_ℝ • x t j) -
        ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t := by
  rfl

/-- Running-cost position gradient `- (2 / N) • (meanPos (x t) - x t i)` in `(2.8)`. -/
noncomputable def secondOrderCostGradX {N d : ℕ}
    (x : ℝ → StateVec N d) (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -((2 : ℝ) / N) • (meanPos (x t) - x t i)

theorem secondOrderCostGradX_def {N d : ℕ}
    (x : ℝ → StateVec N d) (t : ℝ) (i : Fin N) :
    secondOrderCostGradX x t i = -((2 : ℝ) / N) • (meanPos (x t) - x t i) := by
  rfl

lemma secondOrderAdjointNegPosRHS_eq_add {N d : ℕ} (m κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : StateVec N d) :
    secondOrderAdjointNegPosRHS m κ x v u t q =
      fun i ↦ secondOrderAdjointNegPosLin m κ x v u t q i + secondOrderCostGradX x t i := by
  funext i
  rw [secondOrderAdjointNegPosRHS_def]
  dsimp only [secondOrderAdjointNegPosLin, secondOrderCostGradX]
  simp only [sub_eq_add_neg, neg_smul]

private lemma inner_secondOrderLin_eq {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p q y w : StateVec N d) :
    inner ℝ (toPhase (p, q)) (toPhase (w, secondOrderLinVelMap m γ κ x v u t y w)) =
      inner ℝ (toPhase (secondOrderAdjointNegPosLin m κ x v u t q,
        secondOrderAdjointNegVelRHS m γ x v t p q)) (toPhase (y, w)) := by
  simp only [inner_toPhase, secondOrderLinVelMap, secondOrderAdjointNegPosLin,
    secondOrderAdjointNegVelRHS_def]
  have h1 : (∑ i : Fin N, ∑ j : Fin N, ⟪q i, y j⟫_ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ⟪q j, y i⟫_ℝ :=
    Finset.sum_comm
  have h3 : (∑ i : Fin N, ∑ j : Fin N, ⟪x t i, y j⟫_ℝ * ⟪q i, x t i⟫_ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ⟪x t j, q j⟫_ℝ * ⟪x t j, y i⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (q j) (x t j), mul_comm]
  have h_sum : (∑ i : Fin N,
      (κ / (m * N)) * ∑ j : Fin N,
        (⟪q i, y j⟫_ℝ - ⟪y i, x t j⟫_ℝ * ⟪q i, x t i⟫_ℝ -
          ⟪x t i, y j⟫_ℝ * ⟪q i, x t i⟫_ℝ - ⟪x t i, x t j⟫_ℝ * ⟪q i, y i⟫_ℝ)) =
      ∑ i : Fin N,
        (κ / (m * N)) * ∑ j : Fin N,
          (⟪q j, y i⟫_ℝ - ⟪x t i, x t j⟫_ℝ * ⟪q i, y i⟫_ℝ -
            ⟪x t i, q i⟫_ℝ * ⟪x t j, y i⟫_ℝ - ⟪x t j, q j⟫_ℝ * ⟪x t j, y i⟫_ℝ) := by
    simp_rw [← Finset.mul_sum]
    refine congrArg ((κ / (m * N)) * ·) ?_
    simp_rw [Finset.sum_sub_distrib]
    have h2 : (∑ i : Fin N, ∑ j : Fin N, ⟪y i, x t j⟫_ℝ * ⟪q i, x t i⟫_ℝ) =
        ∑ i : Fin N, ∑ j : Fin N, ⟪x t i, q i⟫_ℝ * ⟪x t j, y i⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (y i) (x t j), real_inner_comm (q i) (x t i), mul_comm]
    rw [h1, h2, h3]
    ring
  simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_sum, sum_inner,
    inner_add_left, inner_sub_left, inner_smul_left, conj_trivial,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_sub_distrib] at h_sum
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h_sum ⊢
  have hv_sym : (∑ i : Fin N, 2 * ⟪v t i, w i⟫_ℝ * ⟪q i, x t i⟫_ℝ) =
      ∑ i : Fin N, 2 * ⟪x t i, q i⟫_ℝ * ⟪v t i, w i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (q i) (x t i)]; ring
  have hu_sym : (∑ i : Fin N, ⟪u i t, y i⟫_ℝ * ⟪q i, x t i⟫_ℝ) =
      ∑ i : Fin N, ⟪x t i, q i⟫_ℝ * ⟪u i t, y i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (q i) (x t i), mul_comm]
  linarith [h_sum, hv_sym, hu_sym]

private noncomputable def velTermLinCLM {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) :
    (StateVec N d × StateVec N d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let projE (j : Fin N) : StateVec N d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j
  let fstL := ContinuousLinearMap.fst ℝ (StateVec N d) (StateVec N d)
  let sndL := ContinuousLinearMap.snd ℝ (StateVec N d) (StateVec N d)
  let idE := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  ((-(‖v t i‖ ^ 2) • idE).comp ((projE i).comp fstL)) -
    (((2 : ℝ) • ((innerSL ℝ (v t i)).smulRight (x t i))).comp ((projE i).comp sndL)) -
    (((γ / m) • idE).comp ((projE i).comp sndL)) +
    ((κ / (m * N)) • ∑ j : Fin N,
      ((projE j).comp fstL -
        (((innerSL ℝ (x t j)).smulRight (x t i)).comp ((projE i).comp fstL)) -
        (((innerSL ℝ (x t i)).smulRight (x t i)).comp ((projE j).comp fstL)) -
        ((⟪x t i, x t j⟫_ℝ • idE).comp ((projE i).comp fstL)))) -
    (((innerSL ℝ (u i t)).smulRight (x t i)).comp ((projE i).comp fstL)) -
    ((⟪u i t, x t i⟫_ℝ • idE).comp ((projE i).comp fstL))

/-- Linearized second-order phase-space dynamics operator `A(t) : PhaseHilbert →L[ℝ] PhaseHilbert`
mapping `(y, w) ↦ (w, secondOrderLinVelMap m γ κ x v u t y w)`. -/
noncomputable def secondOrderLinCLM {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    PhaseHilbert N d →L[ℝ] PhaseHilbert N d :=
  let singleE (i : Fin N) : EuclideanSpace ℝ (Fin d) →L[ℝ] StateVec N d :=
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  let velOp : (StateVec N d × StateVec N d) →L[ℝ] StateVec N d :=
    ∑ i : Fin N, (singleE i).comp (velTermLinCLM m γ κ x v u t i)
  let fullOp : (StateVec N d × StateVec N d) →L[ℝ] (StateVec N d × StateVec N d) :=
    (ContinuousLinearMap.snd ℝ (StateVec N d) (StateVec N d)).prod velOp
  toPhase.toContinuousLinearMap.comp (fullOp.comp toPhase.symm.toContinuousLinearMap)

lemma secondOrderLinCLM_apply {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (z : PhaseHilbert N d) :
    secondOrderLinCLM m γ κ x v u t z =
      toPhase ((toPhase.symm z).2,
        secondOrderLinVelMap m γ κ x v u t (toPhase.symm z).1 (toPhase.symm z).2) := by
  dsimp only [secondOrderLinCLM]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
  congr 2
  funext i
  simp only [sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  let singleE (j : Fin N) : EuclideanSpace ℝ (Fin d) →L[ℝ] StateVec N d :=
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j
  let projE (j : Fin N) : StateVec N d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j
  have hsum :
      (∑ j : Fin N, singleE j (velTermLinCLM m γ κ x v u t j (toPhase.symm z))) i =
        ∑ j : Fin N,
          (singleE j (velTermLinCLM m γ κ x v u t j (toPhase.symm z))) i := by
    change projE i (∑ j : Fin N, singleE j _) = _
    rw [map_sum]; rfl
  rw [hsum]
  have hterm : ∀ j : Fin N,
      (singleE j (velTermLinCLM m γ κ x v u t j (toPhase.symm z))) i =
        if i = j then velTermLinCLM m γ κ x v u t j (toPhase.symm z) else 0 := fun j ↦ by
    dsimp only [singleE, ContinuousLinearMap.single_apply]
    simp [Pi.single_apply]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  dsimp only [velTermLinCLM, secondOrderLinVelMap]
  simp [ContinuousLinearMap.smulRight_apply, real_inner_comm]
  module

lemma adjoint_secondOrderLinCLM_apply {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (z : PhaseHilbert N d) :
    (secondOrderLinCLM m γ κ x v u t).adjoint z =
      toPhase (secondOrderAdjointNegPosLin m κ x v u t (toPhase.symm z).2,
        secondOrderAdjointNegVelRHS m γ x v t (toPhase.symm z).1 (toPhase.symm z).2) := by
  have hinner : ∀ w : PhaseHilbert N d,
      inner ℝ ((secondOrderLinCLM m γ κ x v u t).adjoint z -
        toPhase (secondOrderAdjointNegPosLin m κ x v u t (toPhase.symm z).2,
          secondOrderAdjointNegVelRHS m γ x v t (toPhase.symm z).1 (toPhase.symm z).2)) w =
        0 := by
    intro w
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, secondOrderLinCLM_apply]
    have h1 := inner_secondOrderLin_eq m γ κ x v u t
      (toPhase.symm z).1 (toPhase.symm z).2 (toPhase.symm w).1 (toPhase.symm w).2
    rw [toPhase.apply_symm_apply z, toPhase.apply_symm_apply w] at h1
    linarith
  have hself := hinner ((secondOrderLinCLM m γ κ x v u t).adjoint z -
    toPhase (secondOrderAdjointNegPosLin m κ x v u t (toPhase.symm z).2,
      secondOrderAdjointNegVelRHS m γ x v t (toPhase.symm z).1 (toPhase.symm z).2))
  rw [real_inner_self_eq_norm_sq] at hself
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))

lemma aestronglyMeasurable_secondOrderLinCLM {N d : ℕ} (m γ κ : ℝ) {T : ℝ}
    {x v : ℝ → StateVec N d} (hx : ContinuousOn x (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    AEStronglyMeasurable (secondOrderLinCLM m γ κ x v u) (volume.restrict (Icc 0 T)) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hxm : ∀ i : Fin N, AEStronglyMeasurable (fun t ↦ x t i) μ := fun i ↦
    ((continuous_apply i).comp_continuousOn hx).aestronglyMeasurable measurableSet_Icc
  have hvm : ∀ i : Fin N, AEStronglyMeasurable (fun t ↦ v t i) μ := fun i ↦
    ((continuous_apply i).comp_continuousOn hv).aestronglyMeasurable measurableSet_Icc
  let E := EuclideanSpace ℝ (Fin d)
  let P := StateVec N d × StateVec N d
  let smulOp := ContinuousLinearMap.smulRightL ℝ E E
  have hsr : ∀ {f g : ℝ → E}, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun t ↦ (innerSL ℝ (f t)).smulRight (g t)) μ := fun {f g} hf hg ↦
    smulOp.continuous₂.comp_aestronglyMeasurable₂
      ((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable hf) hg
  have hcomp_r : ∀ {B : P →L[ℝ] E} {F : ℝ → E →L[ℝ] E},
      AEStronglyMeasurable F μ → AEStronglyMeasurable (fun t ↦ (F t).comp B) μ :=
    fun {B F} hF ↦
      ((ContinuousLinearMap.compL ℝ P E E).flip B).continuous.comp_aestronglyMeasurable hF
  have hcomp_l : ∀ {B : E →L[ℝ] StateVec N d} {F : ℝ → P →L[ℝ] E},
      AEStronglyMeasurable F μ → AEStronglyMeasurable (fun t ↦ B.comp (F t)) μ :=
    fun {B F} hF ↦
      ((ContinuousLinearMap.compL ℝ P E (StateVec N d)) B).continuous.comp_aestronglyMeasurable hF
  let projE (j : Fin N) : StateVec N d →L[ℝ] E :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) j
  let singleE (i : Fin N) : E →L[ℝ] StateVec N d :=
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i
  let fstL := ContinuousLinearMap.fst ℝ (StateVec N d) (StateVec N d)
  let sndL := ContinuousLinearMap.snd ℝ (StateVec N d) (StateVec N d)
  let idE := ContinuousLinearMap.id ℝ E
  let cidE : AEStronglyMeasurable (fun _ : ℝ ↦ idE) μ := aestronglyMeasurable_const
  have hterm : ∀ i : Fin N,
      AEStronglyMeasurable (fun t ↦ velTermLinCLM m γ κ x v u t i) μ := by
    intro i
    have h1 := hcomp_r (B := (projE i).comp fstL) (((hvm i).norm.pow 2).neg.smul cidE)
    have h2 := hcomp_r (B := (projE i).comp sndL) ((hsr (hvm i) (hxm i)).const_smul (2 : ℝ))
    have h3 : AEStronglyMeasurable
        (fun _ : ℝ ↦ ((γ / m) • idE).comp ((projE i).comp sndL)) μ :=
      aestronglyMeasurable_const
    have h4 : AEStronglyMeasurable (fun t ↦ ∑ j : Fin N,
        ((projE j).comp fstL -
          (((innerSL ℝ (x t j)).smulRight (x t i)).comp ((projE i).comp fstL)) -
          (((innerSL ℝ (x t i)).smulRight (x t i)).comp ((projE j).comp fstL)) -
          ((⟪x t i, x t j⟫_ℝ • idE).comp ((projE i).comp fstL)))) μ := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have a1 : AEStronglyMeasurable (fun _ : ℝ ↦ (projE j).comp fstL) μ :=
        aestronglyMeasurable_const
      have a2 := hcomp_r (B := (projE i).comp fstL) (hsr (hxm j) (hxm i))
      have a3 := hcomp_r (B := (projE j).comp fstL) (hsr (hxm i) (hxm i))
      have a4 := hcomp_r (B := (projE i).comp fstL)
        (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂ (hxm i) (hxm j)).smul cidE)
      exact ((a1.sub a2).sub a3).sub a4
    have h5 := hcomp_r (B := (projE i).comp fstL) (hsr (hu' i).aestronglyMeasurable (hxm i))
    have h6 := hcomp_r (B := (projE i).comp fstL)
      (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂
        (hu' i).aestronglyMeasurable (hxm i)).smul cidE)
    exact ((((h1.sub h2).sub h3).add (h4.const_smul (κ / (m * N)))).sub h5).sub h6
  have hvel : AEStronglyMeasurable
      (fun t ↦ ∑ i : Fin N, (singleE i).comp (velTermLinCLM m γ κ x v u t i)) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hcomp_l (hterm i)
  have hfull : AEStronglyMeasurable
      (fun t ↦ sndL.prod (∑ i : Fin N, (singleE i).comp (velTermLinCLM m γ κ x v u t i))) μ := by
    have heq : (fun t ↦ sndL.prod
        (∑ i : Fin N, (singleE i).comp (velTermLinCLM m γ κ x v u t i))) =
        fun t ↦ (ContinuousLinearMap.inl ℝ (StateVec N d) (StateVec N d)).comp sndL +
          (ContinuousLinearMap.inr ℝ (StateVec N d) (StateVec N d)).comp
            (∑ i : Fin N, (singleE i).comp (velTermLinCLM m γ κ x v u t i)) := by
      funext t
      refine ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_ <;>
        simp [Prod.fst_sum, Prod.snd_sum]
    rw [heq]
    have hcomp_inr := ((ContinuousLinearMap.compL ℝ P (StateVec N d) P)
      (ContinuousLinearMap.inr ℝ (StateVec N d) (StateVec N d))).continuous
    exact aestronglyMeasurable_const.add (hcomp_inr.comp_aestronglyMeasurable hvel)
  have hpre := ((ContinuousLinearMap.compL ℝ (PhaseHilbert N d) P P).flip
    toPhase.symm.toContinuousLinearMap).continuous.comp_aestronglyMeasurable hfull
  exact ((ContinuousLinearMap.compL ℝ (PhaseHilbert N d) P (PhaseHilbert N d))
    toPhase.toContinuousLinearMap).continuous.comp_aestronglyMeasurable hpre

lemma norm_secondOrderLinVelMap_le {N d : ℕ} {m γ κ Mx Mv : ℝ}
    (hm : 0 < m) (hMx : 0 ≤ Mx) (hMv : 0 ≤ Mv)
    {x v : StateVec N d} (hx : ∀ i : Fin N, ‖x i‖ ≤ Mx) (hv : ∀ i : Fin N, ‖v i‖ ≤ Mv)
    (ut y w : StateVec N d) :
    ‖secondOrderLinVelMap m γ κ (fun _ ↦ x) (fun _ ↦ v) (fun i _ ↦ ut i) 0 y w‖ ≤
      (Mv ^ 2 + (1 + 3 * Mx ^ 2) * (|κ| / m) + 2 * Mx * ∑ j : Fin N, ‖ut j‖) * ‖y‖ +
        (2 * Mv * Mx + |γ| / m) * ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [secondOrderLinVelMap]
  have hN_mul : |κ / (m * (N : ℝ))| * (N : ℝ) ≤ |κ| / m := abs_div_mul_nat_mul_le hm κ N
  have t1 : ‖-(‖v i‖ ^ 2) • y i‖ ≤ Mv ^ 2 * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (norm_le_pi_norm y i)
      (norm_nonneg _) (sq_nonneg Mv)
  have t2 : ‖(2 * ⟪v i, w i⟫_ℝ) • x i‖ ≤ 2 * Mv * Mx * ‖w‖ := by
    rw [mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := norm_inner_smul_le (v i) (w i) (x i) (hv i) (norm_le_pi_norm w i) (hx i)
    linarith
  have t3 : ‖(γ / m) • w i‖ ≤ (|γ| / m) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (by positivity)
  have hk_term : ∀ j : Fin N,
      ‖y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i‖ ≤
        (1 + 3 * Mx ^ 2) * ‖y‖ := fun j ↦ by
    have s1 := norm_inner_smul_le (y i) (x j) (x i) (norm_le_pi_norm y i) (hx j) (hx i)
    have s2 := norm_inner_smul_le (x i) (y j) (x i) (hx i) (norm_le_pi_norm y j) (hx i)
    have s3 := norm_inner_smul_le (x i) (x j) (y i) (hx i) (hx j) (norm_le_pi_norm y i)
    calc ‖y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i‖
      _ ≤ ‖y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i‖ + ‖⟪x i, x j⟫_ℝ • y i‖ :=
          norm_sub_le _ _
      _ ≤ ‖y j - ⟪y i, x j⟫_ℝ • x i‖ + ‖⟪x i, y j⟫_ℝ • x i‖ + ‖⟪x i, x j⟫_ℝ • y i‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖y j‖ + ‖⟪y i, x j⟫_ℝ • x i‖ + ‖⟪x i, y j⟫_ℝ • x i‖ + ‖⟪x i, x j⟫_ℝ • y i‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖y‖ + ‖y‖ * Mx * Mx + Mx * ‖y‖ * Mx + Mx * Mx * ‖y‖ := by
          have := norm_le_pi_norm y j; linarith
      _ = (1 + 3 * Mx ^ 2) * ‖y‖ := by ring
  have t4 :
      ‖(κ / (m * N)) • ∑ j : Fin N,
          (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i)‖ ≤
        (1 + 3 * Mx ^ 2) * (|κ| / m) * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ / (m * (N : ℝ))| * ‖∑ j : Fin N, _‖
      _ ≤ |κ / (m * (N : ℝ))| * ∑ j : Fin N,
            ‖y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ ≤ |κ / (m * (N : ℝ))| * ∑ _j : Fin N, ((1 + 3 * Mx ^ 2) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hk_term j) (abs_nonneg _)
      _ = (|κ / (m * (N : ℝ))| * (N : ℝ)) * ((1 + 3 * Mx ^ 2) * ‖y‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (|κ| / m) * ((1 + 3 * Mx ^ 2) * ‖y‖) :=
          mul_le_mul_of_nonneg_right hN_mul (by positivity)
      _ = (1 + 3 * Mx ^ 2) * (|κ| / m) * ‖y‖ := by ring
  have hui_sum : ‖ut i‖ ≤ ∑ j : Fin N, ‖ut j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (ut j)) (Finset.mem_univ i)
  have t5 : ‖⟪ut i, y i⟫_ℝ • x i‖ ≤ Mx * (∑ j : Fin N, ‖ut j‖) * ‖y‖ := by
    have h := norm_inner_smul_le (ut i) (y i) (x i) hui_sum (norm_le_pi_norm y i) (hx i)
    linarith
  have t6 : ‖⟪ut i, x i⟫_ℝ • y i‖ ≤ Mx * (∑ j : Fin N, ‖ut j‖) * ‖y‖ := by
    have h := norm_inner_smul_le (ut i) (x i) (y i) hui_sum (hx i) (norm_le_pi_norm y i)
    linarith
  calc ‖-(‖v i‖ ^ 2) • y i - (2 * ⟪v i, w i⟫_ℝ) • x i - (γ / m) • w i +
          (κ / (m * N)) • ∑ j : Fin N,
            (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i) -
          ⟪ut i, y i⟫_ℝ • x i - ⟪ut i, x i⟫_ℝ • y i‖
    _ ≤ ‖-(‖v i‖ ^ 2) • y i - (2 * ⟪v i, w i⟫_ℝ) • x i - (γ / m) • w i +
          (κ / (m * N)) • ∑ j : Fin N,
            (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i) -
          ⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := norm_sub_le _ _
    _ ≤ ‖-(‖v i‖ ^ 2) • y i - (2 * ⟪v i, w i⟫_ℝ) • x i - (γ / m) • w i +
          (κ / (m * N)) • ∑ j : Fin N,
            (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i)‖ +
          ‖⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖-(‖v i‖ ^ 2) • y i - (2 * ⟪v i, w i⟫_ℝ) • x i - (γ / m) • w i‖ +
          ‖(κ / (m * N)) • ∑ j : Fin N,
            (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i)‖ +
          ‖⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖-(‖v i‖ ^ 2) • y i - (2 * ⟪v i, w i⟫_ℝ) • x i‖ + ‖(γ / m) • w i‖ +
          ‖(κ / (m * N)) • ∑ j : Fin N,
            (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i)‖ +
          ‖⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖-(‖v i‖ ^ 2) • y i‖ + ‖(2 * ⟪v i, w i⟫_ℝ) • x i‖ + ‖(γ / m) • w i‖ +
          ‖(κ / (m * N)) • ∑ j : Fin N,
            (y j - ⟪y i, x j⟫_ℝ • x i - ⟪x i, y j⟫_ℝ • x i - ⟪x i, x j⟫_ℝ • y i)‖ +
          ‖⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (Mv ^ 2 + (1 + 3 * Mx ^ 2) * (|κ| / m) + 2 * Mx * ∑ j : Fin N, ‖ut j‖) * ‖y‖ +
          (2 * Mv * Mx + |γ| / m) * ‖w‖ := by linarith

lemma integrableOn_norm_secondOrderLinCLM {N d : ℕ} {m γ κ T : ℝ}
    (hm : 0 < m) (_hT : 0 ≤ T)
    {x v : ℝ → StateVec N d} (hx : ContinuousOn x (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    IntegrableOn (fun t ↦ ‖secondOrderLinCLM m γ κ x v u t‖) (Icc 0 T) := by
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  set Mx : ℝ := max Rx 0
  set Mv : ℝ := max Rv 0
  have hMx : 0 ≤ Mx := le_max_right Rx 0
  have hMv : 0 ≤ Mv := le_max_right Rv 0
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (hu' j).integrable one_le_two
  let C₀ : ℝ := 1 + Mv ^ 2 + (1 + 3 * Mx ^ 2) * (|κ| / m) + 2 * Mv * Mx + |γ| / m
  let dom : ℝ → ℝ := fun t ↦ Real.sqrt N * (C₀ + 2 * Mx * ∑ j : Fin N, ‖u j t‖)
  have hdom_int : IntegrableOn dom (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul (2 * Mx))).const_mul
      (Real.sqrt N)
  refine hdom_int.mono' (aestronglyMeasurable_secondOrderLinCLM m γ κ hx hv hu).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [secondOrderLinCLM_apply]
  have hy := norm_toPhase_symm_fst_le z
  have hw := norm_toPhase_symm_snd_le z
  have hvel := norm_secondOrderLinVelMap_le (γ := γ) (κ := κ) hm hMx hMv
    (fun i ↦ (norm_le_pi_norm (x t) i).trans ((hRx t ht).trans (le_max_left Rx 0)))
    (fun i ↦ (norm_le_pi_norm (v t) i).trans ((hRv t ht).trans (le_max_left Rv 0)))
    (fun i ↦ u i t) (toPhase.symm z).1 (toPhase.symm z).2
  change ‖secondOrderLinVelMap m γ κ x v u t (toPhase.symm z).1 (toPhase.symm z).2‖ ≤ _ at hvel
  have h1 := mul_le_mul_of_nonneg_left hy
    (by positivity :
      0 ≤ Mv ^ 2 + (1 + 3 * Mx ^ 2) * (|κ| / m) + 2 * Mx * ∑ j : Fin N, ‖u j t‖)
  have h2 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * Mv * Mx + |γ| / m)
  have htot : ‖(toPhase.symm z).2‖ +
      ‖secondOrderLinVelMap m γ κ x v u t (toPhase.symm z).1 (toPhase.symm z).2‖ ≤
      (C₀ + 2 * Mx * ∑ j : Fin N, ‖u j t‖) * ‖z‖ := by
    dsimp only [C₀]; linarith
  calc ‖toPhase ((toPhase.symm z).2,
          secondOrderLinVelMap m γ κ x v u t (toPhase.symm z).1 (toPhase.symm z).2)‖
    _ ≤ Real.sqrt N * (‖(toPhase.symm z).2‖ +
          ‖secondOrderLinVelMap m γ κ x v u t (toPhase.symm z).1 (toPhase.symm z).2‖) :=
        norm_toPhase_le _ _
    _ ≤ Real.sqrt N * ((C₀ + 2 * Mx * ∑ j : Fin N, ‖u j t‖) * ‖z‖) :=
        mul_le_mul_of_nonneg_left htot (Real.sqrt_nonneg N)
    _ = dom t * ‖z‖ := by dsimp only [dom]; ring

lemma continuousOn_secondOrderCostGrad_phase {N d : ℕ} {T : ℝ}
    {x : ℝ → StateVec N d} (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (fun t ↦ toPhase (secondOrderCostGradX x t, (0 : StateVec N d))) (Icc 0 T) := by
  have hmean : Continuous (meanPos (N := N) (d := d)) := by
    rw [show (meanPos (N := N) (d := d)) = fun y ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, y j by
      ext y; rw [meanPos_def]]
    exact (continuous_const (y := (N : ℝ)⁻¹)).smul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j)
  have hgrad : ContinuousOn (secondOrderCostGradX x) (Icc 0 T) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hc : ContinuousOn (fun _ : ℝ ↦ -((2 : ℝ) / N)) (Icc 0 T) := continuousOn_const
    exact hc.smul ((hmean.comp_continuousOn hx).sub ((continuous_apply i).comp_continuousOn hx))
  exact toPhase.continuous.comp_continuousOn (hgrad.prodMk continuousOn_const)

lemma adjoint_rhs_toPhase {N d : ℕ} (m γ κ : ℝ)
    (x v : ℝ → StateVec N d) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p q : StateVec N d) :
    -(secondOrderLinCLM m γ κ x v u t).adjoint (toPhase (p, q)) -
      toPhase (secondOrderCostGradX x t, (0 : StateVec N d)) =
      toPhase (-secondOrderAdjointNegPosRHS m κ x v u t q,
        -secondOrderAdjointNegVelRHS m γ x v t p q) := by
  rw [adjoint_secondOrderLinCLM_apply, toPhase.symm_apply_apply, ← map_neg, ← map_sub]
  congr 1
  ext i <;>
    simp [secondOrderAdjointNegPosRHS_eq_add, sub_eq_add_neg, add_comm]

end LinearizedAdjointOp

/-! ### Second-order backward adjoint system `(2.8)` well-posedness -/

section SecondOrderAdjointWellPosedness

/-- Carathéodory backward adjoint solution `(p, q)` to `(2.8)` on `[0, T]` with terminal
conditions `p(T) = 0`, `q(T) = 0`. -/
def IsSecondOrderAdjointSol {N d : ℕ} (m γ κ T : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (p q : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval p 0 T ∧
  AbsolutelyContinuousOnInterval q 0 T ∧
  p T = 0 ∧ q T = 0 ∧
  ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    HasDerivAt p (-secondOrderAdjointNegPosRHS m κ x v u t (q t)) t ∧
    HasDerivAt q (-secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) t

theorem isSecondOrderAdjointSol_def {N d : ℕ} (m γ κ T : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (p q : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderAdjointSol m γ κ T x v u p q =
      (AbsolutelyContinuousOnInterval p 0 T ∧
       AbsolutelyContinuousOnInterval q 0 T ∧
       p T = 0 ∧ q T = 0 ∧
       ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
         HasDerivAt p (-secondOrderAdjointNegPosRHS m κ x v u t (q t)) t ∧
         HasDerivAt q (-secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) t) := by
  rfl

@[simp]
theorem isSecondOrderAdjointSol_iff {N d : ℕ} (m γ κ T : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (p q : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderAdjointSol m γ κ T x v u p q ↔
      AbsolutelyContinuousOnInterval p 0 T ∧
      AbsolutelyContinuousOnInterval q 0 T ∧
      p T = 0 ∧ q T = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt p (-secondOrderAdjointNegPosRHS m κ x v u t (q t)) t ∧
        HasDerivAt q (-secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) t := by
  rfl

/-- Global existence and pathwise uniqueness on `[0, T]` for the corrected backward adjoint
system `(2.8)` with terminal conditions `p(T) = 0`, `q(T) = 0`. -/
theorem secondOrder_adjoint_existsUnique {N d : ℕ} {m γ κ T : ℝ}
    (hm : 0 < m) (hT : 0 ≤ T)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ContinuousOn x (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    ∃ p q : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsSecondOrderAdjointSol m γ κ T x v u p q ∧
      ∀ p' q' : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
        IsSecondOrderAdjointSol m γ κ T x v u p' q' →
        EqOn p' p (Icc (0 : ℝ) T) ∧ EqOn q' q (Icc (0 : ℝ) T) := by
  let A : ℝ → PhaseHilbert N d →L[ℝ] PhaseHilbert N d := secondOrderLinCLM m γ κ x v u
  let gH : ℝ → PhaseHilbert N d := fun t ↦ toPhase (secondOrderCostGradX x t, (0 : StateVec N d))
  have hA_meas := aestronglyMeasurable_secondOrderLinCLM m γ κ hx hv hu
  have hA_norm := integrableOn_norm_secondOrderLinCLM (γ := γ) (κ := κ) hm hT hx hv hu
  have hg_int : IntegrableOn gH (Icc 0 T) :=
    (continuousOn_secondOrderCostGrad_phase hx).integrableOn_Icc
  obtain ⟨zH, hzH_ac, hzHT, _, hzH_deriv, hzH_uniq⟩ :=
    ODE.existsUnique_backwardAdjointSol (A := A) (g := gH) hT hA_meas hA_norm hg_int
      (0 : PhaseHilbert N d)
  let p : ℝ → StateVec N d := fun t ↦ (toPhase.symm (zH t)).1
  let q : ℝ → StateVec N d := fun t ↦ (toPhase.symm (zH t)).2
  have hL_fst : LipschitzWith 1 (fun z : PhaseHilbert N d ↦ (toPhase.symm z).1) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Prod.fst_sub, ← map_sub]
      exact norm_toPhase_symm_fst_le (a - b)
  have hL_snd : LipschitzWith 1 (fun z : PhaseHilbert N d ↦ (toPhase.symm z).2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Prod.snd_sub, ← map_sub]
      exact norm_toPhase_symm_snd_le (a - b)
  have hp_ac : AbsolutelyContinuousOnInterval p 0 T :=
    hL_fst.comp_absolutelyContinuousOnInterval hzH_ac
  have hq_ac : AbsolutelyContinuousOnInterval q 0 T :=
    hL_snd.comp_absolutelyContinuousOnInterval hzH_ac
  have hpT : p T = 0 := by dsimp only [p]; rw [hzHT, map_zero, Prod.fst_zero]
  have hqT : q T = 0 := by dsimp only [q]; rw [hzHT, map_zero, Prod.snd_zero]
  have hpq_deriv :
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p (-secondOrderAdjointNegPosRHS m κ x v u t (q t)) t ∧
        HasDerivAt q (-secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) t := by
    filter_upwards [hzH_deriv] with t ht
    have hd := hasDerivAt_toPhase_symm ht
    have hzH_eq : zH t = toPhase (p t, q t) := (toPhase.apply_symm_apply (zH t)).symm
    have hrhs : toPhase.symm (-(A t).adjoint (zH t) - gH t) =
        (-secondOrderAdjointNegPosRHS m κ x v u t (q t),
          -secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) := by
      dsimp only [A, gH]
      rw [hzH_eq, adjoint_rhs_toPhase, toPhase.symm_apply_apply]
    rw [hrhs] at hd
    exact ⟨hd.fst, hd.snd⟩
  refine ⟨p, q, (isSecondOrderAdjointSol_iff m γ κ T x v u p q).mpr
    ⟨hp_ac, hq_ac, hpT, hqT, hpq_deriv⟩, fun p' q' hpq' ↦ ?_⟩
  obtain ⟨hp'_ac, hq'_ac, hp'T, hq'T, hpq'_deriv⟩ :=
    (isSecondOrderAdjointSol_iff m γ κ T x v u p' q').mp hpq'
  let wH : ℝ → PhaseHilbert N d := fun t ↦ toPhase (p' t, q' t)
  have hwH_ac : AbsolutelyContinuousOnInterval wH 0 T :=
    (lipschitzWith_toPhase N d).comp_absolutelyContinuousOnInterval (hp'_ac.prodMk hq'_ac)
  have hwH_cont : ContinuousOn wH (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hwH_ac
    rwa [uIcc_of_le hT] at h
  have hwH_deriv :
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt wH (-(A t).adjoint (wH t) - gH t) t := by
    let L₁ : StateVec N d →L[ℝ] PhaseHilbert N d :=
      toPhase.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (StateVec N d) (StateVec N d))
    let L₂ : StateVec N d →L[ℝ] PhaseHilbert N d :=
      toPhase.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (StateVec N d) (StateVec N d))
    have hwH_eq : wH = ⇑L₁ ∘ p' + ⇑L₂ ∘ q' := by
      funext s
      dsimp only [wH, L₁, L₂, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    filter_upwards [hpq'_deriv] with t ht
    have hd := (L₁.hasFDerivAt.comp_hasDerivAt t ht.1).add (L₂.hasFDerivAt.comp_hasDerivAt t ht.2)
    have hdp : L₁ (-secondOrderAdjointNegPosRHS m κ x v u t (q' t)) +
        L₂ (-secondOrderAdjointNegVelRHS m γ x v t (p' t) (q' t)) =
        toPhase (-secondOrderAdjointNegPosRHS m κ x v u t (q' t),
          -secondOrderAdjointNegVelRHS m γ x v t (p' t) (q' t)) := by
      dsimp only [L₁, L₂, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [← hwH_eq, hdp] at hd
    have hrhs : toPhase (-secondOrderAdjointNegPosRHS m κ x v u t (q' t),
          -secondOrderAdjointNegVelRHS m γ x v t (p' t) (q' t)) =
        -(A t).adjoint (wH t) - gH t := by
      dsimp only [A, gH, wH]
      exact (adjoint_rhs_toPhase m γ κ x v u t (p' t) (q' t)).symm
    rwa [hrhs] at hd
  have hneg_lip := ODE.isCaratheodoryLipschitzOn_neg_adjoint (A := A) (g := gH)
    hT hA_meas hA_norm hg_int
  have hwH_sol : ∀ t ∈ Icc 0 T,
      wH t = 0 + ∫ s in t..T, ((A s).adjoint (wH s) + gH s) := by
    have hiff :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hT (hneg_lip.integrableOn_comp hwH_cont)).mp ⟨hwH_ac, hwH_deriv⟩
    intro t ht
    have h1 := hiff t ht
    have hwHT : wH T = 0 := by
      dsimp only [wH]; rw [hp'T, hq'T, Prod.mk_zero_zero, map_zero]
    have hneg : -(∫ s in t..T, (-(A s).adjoint (wH s) - gH s)) =
        ∫ s in t..T, ((A s).adjoint (wH s) + gH s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by abel
    rw [hwHT] at h1
    rw [h1, sub_eq_add_neg, hneg]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact congrArg Prod.fst (toPhase.injective
      ((hzH_uniq wH hwH_cont hwH_sol ht).trans (toPhase.apply_symm_apply (zH t)).symm))
  · exact congrArg Prod.snd (toPhase.injective
      ((hzH_uniq wH hwH_cont hwH_sol ht).trans (toPhase.apply_symm_apply (zH t)).symm))

end SecondOrderAdjointWellPosedness

end Papers.arxiv_2208_05281
