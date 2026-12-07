module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2203_09871.ObserverRORP

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Observer-Based Robust Controller Design

Formalization of Section 3 of Paunonen and Humaloja (2022),
*On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v2`):
- Internal model state space $Z_0 = \mathbb{C}^{p(2q+1)}$, block matrix $\Omega_p$, internal model
  operators $(G_1, G_2)$, frequency-response operators $B_1^k, B_1$ and $H_K^k, H_K$, and feedback
  gains $K_1 = -B_1^*$ and $K_2 = K_0 + K_1 H_K$ (`Definition 3.1`).
- Unconditional proofs from `ExosystemFrequencies` and `NoTransmissionZeros` that $G_1$ is
  skew-adjoint ($G_1^* = -G_1$), $(G_1, B_1)$ satisfies the Hautus controllability condition at
  every $\lambda \in \mathbb{C}$, and every eigenvalue of $G_1 + B_1 K_1$ with $K_1 = -B_1^*$
  satisfies $\mathrm{Re} \lambda < 0$.
- Abstract dynamic error feedback controller Eq. (5) and closed-loop system
  `(A_e, B_e, C_e, D_e)` (Eq. (6)).
- Closed-loop mild trajectory structure and $\Lambda$-extension regularity
  $Q_\Lambda z(\cdot) \in L^2_{\mathrm{loc}}(0, \infty; V)$
  (`Lemma 3.4`).
- Concrete observer-based controller Eq. (4) on $Z = Z_0 \oplus_2 X$, operator
  splitting of $\mathcal{G}_1$, $L^2_{\mathrm{loc}}$-regularity of $u$, $e$, and $\hat{y}$, weak PDE
  observer integral identity Eq. (4), solution of the Robust Output Regulation
  Problem (`Theorem 3.2`), and parameter dependency structure
  (`Remark 3.3`).

## Main declarations

- `InternalModelSpace`, `omegaBlockMatrix`, `G1Matrix`, `G1Op`, `G2Matrix`, `G2Op`, `B1BlockOp`,
  `HKBlockOp`, `B1Op`, `HKOp`, `K1Op`, `K2Op`.
- `G1Op_adjoint`, `hautus_dual_G1_B1`, `hautus_controllable_G1_B1`,
  `eigenvalue_re_neg_G1_add_B1_K1`, `spectrum_re_neg_G1_add_B1_K1`.
- `closedLoopFeedthrough`, `closedLoopObsLambda`, `closedLoopDistControlAdj`,
  `closedLoopGeneratorWeakRHS`, `closedLoopError_eq_obsLambda_add_feedthrough`,
  `isClosedLoopWeakTrajectory_of_trajectories`.
- `AdmissibleControllerOutput`, `closedLoop_trajectory_unique`,
  `closedLoop_controller_mild_and_admissible_output`.
- `observerControllerInputOp`, `observerControllerOutputOp`, `observerQOp`,
  `observerGenerator_splitting_weak`, `observerController`, `observerClosedLoop`,
  `observerController_solvesRORP_of_hurwitz`, `observerController_K1Op_solvesRORP`,
  `observerBasedController_main`, `observerBasedController_K1Op_main`,
  `observerBasedController_sinusoidal`, `observerBasedController_K1Op_sinusoidal`,
  `remark_controller_parameter_structure`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Definition 3.1 (lines 371–413): `InternalModelSpace`,
  `omegaBlockMatrix`, `G1Matrix`, `G1Op`, `G2Matrix`, `G2Op`, `B1BlockOp`, `HKBlockOp`, `B1Op`,
  `HKOp`, `K1Op`, `K2Op`, `G1Op_adjoint`, `hautus_dual_G1_B1`, `hautus_controllable_G1_B1`,
  `eigenvalue_re_neg_G1_add_B1_K1`.
- Abstract controller and closed-loop system (Eqs. (5)–(6),
  lines 463–491): `closedLoopFeedthrough`, `closedLoopObsLambda`, `closedLoopDistControlAdj`,
  `closedLoopGeneratorWeakRHS`, `closedLoopError_eq_obsLambda_add_feedthrough`,
  `isClosedLoopWeakTrajectory_of_trajectories`.
- Lemma 3.4 (lines 495–518): `AdmissibleControllerOutput`,
  `closedLoop_controller_mild_and_admissible_output`.
- Theorem 3.2 (Eq. (4), lines 427–451, 521–591): `observerControllerInputOp`,
  `observerControllerOutputOp`, `observerQOp`, `observerGenerator_splitting_weak`,
  `observerController`, `observerClosedLoop`, `observerController_solvesRORP_of_hurwitz`,
  `observerController_K1Op_solvesRORP`, `observerBasedController_main`,
  `observerBasedController_K1Op_main`, `observerBasedController_sinusoidal`,
  `observerBasedController_K1Op_sinusoidal`.
- Remark 3.3 (lines 453–460): `remark_controller_parameter_structure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Internal Model State Space and Controller Parameters (`Definition 3.1`) -/

/-- Internal model state space $Z_0 = \mathbb{C}^{p(2q + 1)}$ (`Definition 3.1`). -/
abbrev InternalModelSpace (p q : ℕ) :=
  EuclideanSpace ℂ (Fin (p * (2 * q + 1)))

/-- Index embedding for the zero-frequency block $0, \dots, p - 1$ inside
$\mathrm{Fin}(p(2q + 1))$. -/
def zeroBlockIdx {p q : ℕ} (r : Fin p) : Fin (p * (2 * q + 1)) :=
  ⟨r.1, by nlinarith [r.2]⟩

/-- Index embedding for the first $p$-subblock of frequency $\omega_{k+1}$
($k \in \mathrm{Fin} q$) inside $\mathrm{Fin}(p(2q + 1))$. -/
def cosBlockIdx {p q : ℕ} (k : Fin q) (r : Fin p) : Fin (p * (2 * q + 1)) :=
  ⟨(2 * k.1 + 1) * p + r.1, by nlinarith [k.2, r.2]⟩

/-- Index embedding for the second $p$-subblock of frequency $\omega_{k+1}$
($k \in \mathrm{Fin} q$) inside $\mathrm{Fin}(p(2q + 1))$. -/
def sinBlockIdx {p q : ℕ} (k : Fin q) (r : Fin p) : Fin (p * (2 * q + 1)) :=
  ⟨(2 * k.1 + 2) * p + r.1, by nlinarith [k.2, r.2]⟩

private theorem cosBlockIdx_not_lt {p q : ℕ} (k : Fin q) (r : Fin p) :
    ¬ ((cosBlockIdx k r).1 < p) := by
  simp only [cosBlockIdx, not_lt]; nlinarith [r.2]

private theorem sinBlockIdx_not_lt {p q : ℕ} (k : Fin q) (r : Fin p) :
    ¬ ((sinBlockIdx k r).1 < p) := by
  simp only [sinBlockIdx, not_lt]; nlinarith [r.2]

private theorem cosBlockIdx_div {p q : ℕ} (k : Fin q) (r : Fin p) :
    (cosBlockIdx k r).1 / p = 2 * k.1 + 1 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
  simp only [cosBlockIdx, mul_comm (2 * k.1 + 1) p]
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt r.2, add_zero]

private theorem cosBlockIdx_mod {p q : ℕ} (k : Fin q) (r : Fin p) :
    (cosBlockIdx k r).1 % p = r.1 := by
  simp only [cosBlockIdx, mul_comm (2 * k.1 + 1) p]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

private theorem sinBlockIdx_div {p q : ℕ} (k : Fin q) (r : Fin p) :
    (sinBlockIdx k r).1 / p = 2 * k.1 + 2 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
  simp only [sinBlockIdx, mul_comm (2 * k.1 + 2) p]
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt r.2, add_zero]

private theorem sinBlockIdx_mod {p q : ℕ} (k : Fin q) (r : Fin p) :
    (sinBlockIdx k r).1 % p = r.1 := by
  simp only [sinBlockIdx, mul_comm (2 * k.1 + 2) p]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

/-- Canonical equivalence between the block decomposition
$\mathrm{Fin} p \oplus (\mathrm{Fin} q \times \mathrm{Fin} p \oplus
\mathrm{Fin} q \times \mathrm{Fin} p)$ and $\mathrm{Fin}(p(2q + 1))$. -/
def blockIdxEquiv (p q : ℕ) :
    (Fin p ⊕ (Fin q × Fin p ⊕ Fin q × Fin p)) ≃ Fin (p * (2 * q + 1)) where
  toFun := fun s ↦ match s with
    | Sum.inl r => zeroBlockIdx r
    | Sum.inr (Sum.inl (k, r)) => cosBlockIdx k r
    | Sum.inr (Sum.inr (k, r)) => sinBlockIdx k r
  invFun := fun i ↦
    if h0 : i.1 < p then Sum.inl ⟨i.1, h0⟩
    else
      have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦
        Nat.not_lt_zero i.1 (by simpa [hp0] using i.2)
      let blk := i.1 / p
      let r : Fin p := ⟨i.1 % p, Nat.mod_lt _ hp⟩
      have hblk_pos : 1 ≤ blk := Nat.div_pos (not_lt.mp h0) hp
      have hblk : blk < 2 * q + 1 :=
        Nat.div_lt_of_lt_mul (by linarith [i.2, mul_comm p (2 * q + 1)])
      let k : Fin q := ⟨(blk - 1) / 2, by omega⟩
      if (blk - 1) % 2 = 0 then Sum.inr (Sum.inl (k, r)) else Sum.inr (Sum.inr (k, r))
  left_inv := fun s ↦ by
    rcases s with r | ⟨k, r⟩ | ⟨k, r⟩
    · simp [zeroBlockIdx, r.2]
    · simp only [cosBlockIdx_not_lt, ↓reduceDIte, cosBlockIdx_div, cosBlockIdx_mod]
      split_ifs with hpar
      · refine congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Fin.ext ?_) rfl))
        dsimp only; omega
      · exfalso; omega
    · simp only [sinBlockIdx_not_lt, ↓reduceDIte, sinBlockIdx_div, sinBlockIdx_mod]
      split_ifs with hpar
      · exfalso; omega
      · refine congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Fin.ext ?_) rfl))
        dsimp only; omega
  right_inv := fun i ↦ by
    by_cases h0 : i.1 < p
    · simp [zeroBlockIdx, h0]
    · have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦
        Nat.not_lt_zero i.1 (by simpa [hp0] using i.2)
      have hblk_pos : 1 ≤ i.1 / p := Nat.div_pos (not_lt.mp h0) hp
      have hblk : i.1 / p < 2 * q + 1 :=
        Nat.div_lt_of_lt_mul (by linarith [i.2, mul_comm p (2 * q + 1)])
      have hdiv : (i.1 / p) * p + i.1 % p = i.1 := Nat.div_add_mod' i.1 p
      simp only [h0, ↓reduceDIte]
      split_ifs with hpar
      · ext; simp only [cosBlockIdx]
        have : 2 * ((i.1 / p - 1) / 2) + 1 = i.1 / p := by omega
        rw [this, hdiv]
      · ext; simp only [sinBlockIdx]
        have : 2 * ((i.1 / p - 1) / 2) + 2 = i.1 / p := by omega
        rw [this, hdiv]

/-- Every index in $\mathrm{Fin}(p(2q + 1))$ belongs to the zero-frequency block or
to the first or second $p$-subblock of some positive frequency $\omega_{k+1}$. -/
theorem exists_unique_blockIdx {p q : ℕ} (i : Fin (p * (2 * q + 1))) :
    (∃ r : Fin p, i = zeroBlockIdx r) ∨
      (∃ (k : Fin q) (r : Fin p), i = cosBlockIdx k r ∨ i = sinBlockIdx k r) := by
  have hi : blockIdxEquiv p q ((blockIdxEquiv p q).symm i) = i :=
    (blockIdxEquiv p q).apply_symm_apply i
  rcases hsym : (blockIdxEquiv p q).symm i with r | ⟨k, r⟩ | ⟨k, r⟩
  · rw [hsym] at hi; exact Or.inl ⟨r, hi.symm⟩
  · rw [hsym] at hi; exact Or.inr ⟨k, r, Or.inl hi.symm⟩
  · rw [hsym] at hi; exact Or.inr ⟨k, r, Or.inr hi.symm⟩

/-- Extensionality on `InternalModelSpace p q` by frequency blocks. -/
theorem ext_internalModelSpace {p q : ℕ} {z w : InternalModelSpace p q}
    (h0 : ∀ r : Fin p, z (zeroBlockIdx r) = w (zeroBlockIdx r))
    (hcos : ∀ (k : Fin q) (r : Fin p), z (cosBlockIdx k r) = w (cosBlockIdx k r))
    (hsin : ∀ (k : Fin q) (r : Fin p), z (sinBlockIdx k r) = w (sinBlockIdx k r)) :
    z = w := by
  ext i
  rcases exists_unique_blockIdx i with ⟨r, rfl⟩ | ⟨k, r, rfl | rfl⟩
  · exact h0 r
  · exact hcos k r
  · exact hsin k r

/-- Block decomposition of the Hilbert inner product on $Z_0 = \mathbb{C}^{p(2q + 1)}$. -/
theorem inner_internalModelSpace_eq {p q : ℕ} (z v : InternalModelSpace p q) :
    ⟪z, v⟫_ℂ =
      (∑ r : Fin p, v (zeroBlockIdx r) * starRingEnd ℂ (z (zeroBlockIdx r))) +
        ∑ k : Fin q, ∑ r : Fin p,
          (v (cosBlockIdx k r) * starRingEnd ℂ (z (cosBlockIdx k r)) +
            v (sinBlockIdx k r) * starRingEnd ℂ (z (sinBlockIdx k r))) := by
  rw [PiLp.inner_apply]
  have hsum := Equiv.sum_comp (blockIdxEquiv p q) (fun i ↦ v i * starRingEnd ℂ (z i))
  simp only [blockIdxEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum
  have hadd :
      (∑ x : Fin q, ∑ x_1 : Fin p,
        (v (cosBlockIdx x x_1) * starRingEnd ℂ (z (cosBlockIdx x x_1)) +
          v (sinBlockIdx x x_1) * starRingEnd ℂ (z (sinBlockIdx x x_1)))) =
      (∑ x : Fin q, ∑ x_1 : Fin p,
        v (cosBlockIdx x x_1) * starRingEnd ℂ (z (cosBlockIdx x x_1))) +
      ∑ x : Fin q, ∑ x_1 : Fin p,
        v (sinBlockIdx x x_1) * starRingEnd ℂ (z (sinBlockIdx x x_1)) := by
    simp_rw [Finset.sum_add_distrib]
  have hinner : (∑ i, ⟪z i, v i⟫_ℂ) = ∑ i, v i * starRingEnd ℂ (z i) :=
    Finset.sum_congr rfl fun i _ ↦ RCLike.inner_apply (z i) (v i)
  rw [hinner, ← hsum, hadd]
  rfl

/-- Construct a bounded complex-linear map into `EuclideanSpace ℂ (Fin N)` directly from its
coordinate functionals with definitional coordinate evaluation. -/
def piCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}
    (f : Fin N → (E →L[ℂ] ℂ)) : E →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ f i x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    (Real.sqrt (∑ i : Fin N, ‖f i‖ ^ 2))
    (fun x ↦ by
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖f i x‖ ^ 2 ≤ ‖f i‖ ^ 2 * ‖x‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm (f i) x) 2)

@[simp]
theorem piCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}
    (f : Fin N → (E →L[ℂ] ℂ)) (x : E) (j : Fin N) :
    piCLM f x j = f j x := by
  unfold piCLM; rfl

/-- Skew-symmetric $2p \times 2p$ oscillator block $\Omega_p = \begin{bmatrix} 0_p & I_p \\
-I_p & 0_p \end{bmatrix}$ (`Definition 3.1`). -/
def omegaBlockMatrix (p : ℕ) : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < p ∧ p ≤ j.1 ∧ i.1 + p = j.1 then 1
    else if p ≤ i.1 ∧ j.1 < p ∧ i.1 = j.1 + p then -1
    else 0

theorem omegaBlockMatrix_transpose (p : ℕ) :
    (omegaBlockMatrix p)ᵀ = -omegaBlockMatrix p := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, omegaBlockMatrix, Matrix.of_apply]
  by_cases h1 : j < p ∧ p ≤ i ∧ j + p = i
  · have h2 : ¬ (i < p ∧ p ≤ j ∧ i + p = j) := by omega
    have h3 : p ≤ i ∧ j < p ∧ i = j + p := ⟨h1.2.1, h1.1, h1.2.2.symm⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), neg_neg]
  · by_cases h2 : p ≤ j ∧ i < p ∧ j = i + p
    · have h3 : i < p ∧ p ≤ j ∧ i + p = j := ⟨h2.2.1, h2.1, h2.2.2.symm⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
    · have h3 : ¬ (i < p ∧ p ≤ j ∧ i + p = j) := fun h ↦ h2 ⟨h.2.1, h.1, h.2.2.symm⟩
      have h4 : ¬ (p ≤ i ∧ j < p ∧ i = j + p) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3), ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
        neg_zero]

/-- Internal model matrix $G_1 = \mathrm{diag}(0_p, \omega_1 \Omega_p, \dots,
\omega_q \Omega_p) \in \mathbb{R}^{p(2q+1) \times p(2q+1)}$ (`Definition 3.1`). -/
def G1Matrix {q : ℕ} (ω : ExosystemFrequencies q) (p : ℕ) :
    Matrix (Fin (p * (2 * q + 1))) (Fin (p * (2 * q + 1))) ℝ :=
  Matrix.of fun i j ↦
    match (blockIdxEquiv p q).symm i, (blockIdxEquiv p q).symm j with
    | Sum.inr (Sum.inl (k, r)), Sum.inr (Sum.inr (k', r')) =>
        if k = k' ∧ r = r' then ω.freq k.succ else 0
    | Sum.inr (Sum.inr (k, r)), Sum.inr (Sum.inl (k', r')) =>
        if k = k' ∧ r = r' then -ω.freq k.succ else 0
    | _, _ => 0

/-- Internal model operator $G_1 \in \mathcal{L}(Z_0)$ acting on $Z_0 = \mathbb{C}^{p(2q+1)}$
(`Definition 3.1`). -/
def G1Op {q : ℕ} (ω : ExosystemFrequencies q) (p : ℕ) :
    InternalModelSpace p q →L[ℂ] InternalModelSpace p q :=
  piCLM fun i ↦
    match (blockIdxEquiv p q).symm i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (k, r)) =>
        ((ω.freq k.succ : ℂ)) • (EuclideanSpace.proj (sinBlockIdx k r) :
          InternalModelSpace p q →L[ℂ] ℂ)
    | Sum.inr (Sum.inr (k, r)) =>
        (-((ω.freq k.succ : ℂ))) • (EuclideanSpace.proj (cosBlockIdx k r) :
          InternalModelSpace p q →L[ℂ] ℂ)

@[simp]
theorem G1Op_apply_zeroBlock {q : ℕ} (ω : ExosystemFrequencies q) {p : ℕ}
    (z : InternalModelSpace p q) (r : Fin p) :
    G1Op ω p z (zeroBlockIdx r) = 0 := by
  have hidx : zeroBlockIdx (p := p) (q := q) r = blockIdxEquiv p q (Sum.inl r) := rfl
  rw [hidx, G1Op, piCLM_apply, Equiv.symm_apply_apply]
  simp

@[simp]
theorem G1Op_apply_cosBlock {q : ℕ} (ω : ExosystemFrequencies q) {p : ℕ}
    (z : InternalModelSpace p q) (k : Fin q) (r : Fin p) :
    G1Op ω p z (cosBlockIdx k r) = (ω.freq k.succ : ℂ) * z (sinBlockIdx k r) := by
  have hidx : cosBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inl (k, r))) := rfl
  rw [hidx, G1Op, piCLM_apply, Equiv.symm_apply_apply]
  simp

@[simp]
theorem G1Op_apply_sinBlock {q : ℕ} (ω : ExosystemFrequencies q) {p : ℕ}
    (z : InternalModelSpace p q) (k : Fin q) (r : Fin p) :
    G1Op ω p z (sinBlockIdx k r) = -((ω.freq k.succ : ℂ) * z (cosBlockIdx k r)) := by
  have hidx : sinBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inr (k, r))) := rfl
  rw [hidx, G1Op, piCLM_apply, Equiv.symm_apply_apply]
  simp only [smul_apply, smul_eq_mul]
  change -(ω.freq k.succ : ℂ) * z (cosBlockIdx k r) = _
  ring

/-- Input matrix $G_2 = [I_p, I_p, 0_p, \dots, I_p, 0_p]^T \in \mathbb{R}^{p(2q + 1) \times p}$
(`Definition 3.1`). -/
def G2Matrix (p q : ℕ) : Matrix (Fin (p * (2 * q + 1))) (Fin p) ℝ :=
  Matrix.of fun i s ↦
    match (blockIdxEquiv p q).symm i with
    | Sum.inl r => if r = s then 1 else 0
    | Sum.inr (Sum.inl (_, r)) => if r = s then 1 else 0
    | Sum.inr (Sum.inr _) => 0

/-- Error input operator $G_2 \in \mathcal{L}(Y, Z_0)$ (`Definition 3.1`). -/
def G2Op (p q : ℕ) : EuclideanSpace ℂ (Fin p) →L[ℂ] InternalModelSpace p q :=
  piCLM fun i ↦
    match (blockIdxEquiv p q).symm i with
    | Sum.inl r => EuclideanSpace.proj r
    | Sum.inr (Sum.inl (_, r)) => EuclideanSpace.proj r
    | Sum.inr (Sum.inr _) => 0

@[simp]
theorem G2Op_apply_zeroBlock {p q : ℕ} (e : EuclideanSpace ℂ (Fin p)) (r : Fin p) :
    G2Op p q e (zeroBlockIdx r) = e r := by
  have hidx : zeroBlockIdx (p := p) (q := q) r = blockIdxEquiv p q (Sum.inl r) := rfl
  rw [hidx, G2Op, piCLM_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem G2Op_apply_cosBlock {p q : ℕ} (e : EuclideanSpace ℂ (Fin p)) (k : Fin q) (r : Fin p) :
    G2Op p q e (cosBlockIdx k r) = e r := by
  have hidx : cosBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inl (k, r))) := rfl
  rw [hidx, G2Op, piCLM_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem G2Op_apply_sinBlock {p q : ℕ} (e : EuclideanSpace ℂ (Fin p)) (k : Fin q) (r : Fin p) :
    G2Op p q e (sinBlockIdx k r) = 0 := by
  have hidx : sinBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inr (k, r))) := rfl
  rw [hidx, G2Op, piCLM_apply, Equiv.symm_apply_apply]
  simp

section ControllerParameters

variable {X : Type*} {m p q : ℕ}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
  (stab : FeedbackStabilizable sys) (ω : ExosystemFrequencies q)

/-- Frequency-response matrix block
$B_1^k = \frac{1}{2} \begin{bmatrix} P_K(i\omega_k) + P_K(-i\omega_k) \\
i P_K(i\omega_k) - i P_K(-i\omega_k) \end{bmatrix} \in \mathcal{L}(U, Y \times Y)$
(`Section 3`, lines 373–375). -/
def B1BlockOp (k : Fin q) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin p) × EuclideanSpace ℂ (Fin p) :=
  let pkPos := stab.transferFunPK ((ω.freq k.succ : ℂ) * Complex.I)
  let pkNeg := stab.transferFunPK (-((ω.freq k.succ : ℂ) * Complex.I))
  ((1 / 2 : ℂ) • (pkPos + pkNeg)).prod ((1 / 2 : ℂ) • (Complex.I • pkPos - Complex.I • pkNeg))

/-- Resolvent-output operator block
$H_K^k = \frac{1}{2} \begin{bmatrix} P_{KI}(i\omega_k) + P_{KI}(-i\omega_k) \\
i P_{KI}(i\omega_k) - i P_{KI}(-i\omega_k) \end{bmatrix} \in \mathcal{L}(X, Y \times Y)$
(`Section 3`, lines 376–378). -/
def HKBlockOp (k : Fin q) :
    X →L[ℂ] EuclideanSpace ℂ (Fin p) × EuclideanSpace ℂ (Fin p) :=
  let pkiPos := stab.transferFunPKI ((ω.freq k.succ : ℂ) * Complex.I)
  let pkiNeg := stab.transferFunPKI (-((ω.freq k.succ : ℂ) * Complex.I))
  ((1 / 2 : ℂ) • (pkiPos + pkiNeg)).prod ((1 / 2 : ℂ) • (Complex.I • pkiPos - Complex.I • pkiNeg))

/-- Stacked frequency-response operator $B_1 = [P_K(0), B_1^1, \dots, B_1^q]^T \in
\mathcal{L}(U, Z_0)$ (`Definition 3.1`, lines 404–406). -/
def B1Op : EuclideanSpace ℂ (Fin m) →L[ℂ] InternalModelSpace p q :=
  piCLM fun i ↦
    match (blockIdxEquiv p q).symm i with
    | Sum.inl r => (EuclideanSpace.proj r).comp (stab.transferFunPK 0)
    | Sum.inr (Sum.inl (k, r)) =>
        (EuclideanSpace.proj r).comp
          ((ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p))).comp
            (B1BlockOp stab ω k))
    | Sum.inr (Sum.inr (k, r)) =>
        (EuclideanSpace.proj r).comp
          ((ContinuousLinearMap.snd ℂ (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p))).comp
            (B1BlockOp stab ω k))

@[simp]
theorem B1Op_apply_zeroBlock (u : EuclideanSpace ℂ (Fin m)) (r : Fin p) :
    B1Op stab ω u (zeroBlockIdx r) = stab.transferFunPK 0 u r := by
  have hidx : zeroBlockIdx (p := p) (q := q) r = blockIdxEquiv p q (Sum.inl r) := rfl
  rw [hidx, B1Op, piCLM_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem B1Op_apply_cosBlock (u : EuclideanSpace ℂ (Fin m)) (k : Fin q) (r : Fin p) :
    B1Op stab ω u (cosBlockIdx k r) = (B1BlockOp stab ω k u).1 r := by
  have hidx : cosBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inl (k, r))) := rfl
  rw [hidx, B1Op, piCLM_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem B1Op_apply_sinBlock (u : EuclideanSpace ℂ (Fin m)) (k : Fin q) (r : Fin p) :
    B1Op stab ω u (sinBlockIdx k r) = (B1BlockOp stab ω k u).2 r := by
  have hidx : sinBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inr (k, r))) := rfl
  rw [hidx, B1Op, piCLM_apply, Equiv.symm_apply_apply]
  rfl

/-- Stacked resolvent-output operator $H_K = [P_{KI}(0), H_K^1, \dots, H_K^q]^T \in
\mathcal{L}(X, Z_0)$ (`Definition 3.1`, lines 408–410). -/
def HKOp : X →L[ℂ] InternalModelSpace p q :=
  piCLM fun i ↦
    match (blockIdxEquiv p q).symm i with
    | Sum.inl r => (EuclideanSpace.proj r).comp (stab.transferFunPKI 0)
    | Sum.inr (Sum.inl (k, r)) =>
        (EuclideanSpace.proj r).comp
          ((ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p))).comp
            (HKBlockOp stab ω k))
    | Sum.inr (Sum.inr (k, r)) =>
        (EuclideanSpace.proj r).comp
          ((ContinuousLinearMap.snd ℂ (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p))).comp
            (HKBlockOp stab ω k))

@[simp]
theorem HKOp_apply_zeroBlock (x : X) (r : Fin p) :
    HKOp stab ω x (zeroBlockIdx r) = stab.transferFunPKI 0 x r := by
  have hidx : zeroBlockIdx (p := p) (q := q) r = blockIdxEquiv p q (Sum.inl r) := rfl
  rw [hidx, HKOp, piCLM_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem HKOp_apply_cosBlock (x : X) (k : Fin q) (r : Fin p) :
    HKOp stab ω x (cosBlockIdx k r) = (HKBlockOp stab ω k x).1 r := by
  have hidx : cosBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inl (k, r))) := rfl
  rw [hidx, HKOp, piCLM_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem HKOp_apply_sinBlock (x : X) (k : Fin q) (r : Fin p) :
    HKOp stab ω x (sinBlockIdx k r) = (HKBlockOp stab ω k x).2 r := by
  have hidx : sinBlockIdx (p := p) (q := q) k r =
      blockIdxEquiv p q (Sum.inr (Sum.inr (k, r))) := rfl
  rw [hidx, HKOp, piCLM_apply, Equiv.symm_apply_apply]
  rfl

/-- Canonical stabilizing internal-model gain $K_1 = -B_1^* \in \mathcal{L}(Z_0, U)$
(`Definition 3.1`, line 411). -/
def K1Op : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  -(B1Op stab ω).adjoint

/-- Observer state-feedback gain $K_2 = K_0 + K_1 H_K \in \mathcal{L}(X, U)$
(`Definition 3.1`, line 412). -/
def K2Op (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    X →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  stab.K0 + K1.comp (HKOp stab ω)

theorem K2Op_def (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    K2Op stab ω K1 = stab.K0 + K1.comp (HKOp stab ω) := by
  unfold K2Op; rfl

theorem K2Op_apply (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) (x : X) :
    K2Op stab ω K1 x = stab.K0 x + K1 (HKOp stab ω x) := by
  unfold K2Op; rfl

end ControllerParameters

/-! ### 2. Skew-Adjointness, Hautus Controllability, and Hurwitz Stabilization -/

/-- The internal model operator $G_1 \in \mathcal{L}(Z_0)$ is skew-adjoint: $G_1^* = -G_1$. -/
theorem G1Op_adjoint {q : ℕ} (ω : ExosystemFrequencies q) (p : ℕ) :
    (G1Op ω p).adjoint = -G1Op ω p := by
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right,
    inner_internalModelSpace_eq, inner_internalModelSpace_eq]
  simp only [G1Op_apply_zeroBlock, G1Op_apply_cosBlock, G1Op_apply_sinBlock,
    zero_mul, mul_zero, map_zero, map_mul, map_neg, conj_ofReal, Finset.sum_const_zero]
  rw [zero_add, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Because $G_1^* = -G_1$, the quadratic form $\langle G_1 v, v \rangle$ is purely imaginary
for every $v \in Z_0$. -/
theorem inner_G1Op_re_eq_zero {q : ℕ} (ω : ExosystemFrequencies q) (p : ℕ)
    (v : InternalModelSpace p q) :
    (⟪G1Op ω p v, v⟫_ℂ).re = 0 := by
  have h1 : ⟪G1Op ω p v, v⟫_ℂ = ⟪v, (G1Op ω p).adjoint v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  rw [G1Op_adjoint, neg_apply, inner_neg_right] at h1
  have h0 : (⟪G1Op ω p v, v⟫_ℂ).re = (⟪v, G1Op ω p v⟫_ℂ).re := by
    rw [← inner_conj_symm, conj_re]
  have hre := congrArg Complex.re h1
  simp only [neg_re] at hre
  linarith

private lemma inner_B1Op_sinBlock_polar {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    (stab : FeedbackStabilizable sys) (ω : ExosystemFrequencies q)
    (u : EuclideanSpace ℂ (Fin m)) (k : Fin q) (r : Fin p)
    (c : ℂ) (s : ℝ) (hs : s ^ 2 = 1) :
    c * starRingEnd ℂ (B1Op stab ω u (cosBlockIdx k r)) +
      (-((s : ℂ) * Complex.I) * c) * starRingEnd ℂ (B1Op stab ω u (sinBlockIdx k r)) =
    c * starRingEnd ℂ (stab.transferFunPK (-(s : ℂ) * ((ω.freq k.succ : ℂ) * Complex.I)) u r) := by
  rw [B1Op_apply_cosBlock, B1Op_apply_sinBlock]
  simp only [B1BlockOp, ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
    map_div₀, map_one, map_ofNat, map_add, map_sub, map_mul, conj_I]
  set pPos := starRingEnd ℂ (stab.transferFunPK ((ω.freq k.succ : ℂ) * Complex.I) u r)
  set pNeg := starRingEnd ℂ (stab.transferFunPK (-((ω.freq k.succ : ℂ) * Complex.I)) u r)
  have hlin :
      c * ((1 / 2 : ℂ) * (pPos + pNeg)) +
        (-((s : ℂ) * Complex.I) * c) * ((1 / 2 : ℂ) * (-Complex.I * pPos - -Complex.I * pNeg)) =
      c * ((1 / 2 : ℂ) * (1 - (s : ℂ)) * pPos) +
        c * ((1 / 2 : ℂ) * (1 + (s : ℂ)) * pNeg) := by
    calc
      c * ((1 / 2 : ℂ) * (pPos + pNeg)) +
          (-((s : ℂ) * Complex.I) * c) * ((1 / 2 : ℂ) * (-Complex.I * pPos - -Complex.I * pNeg))
          = c * ((1 / 2 : ℂ) * (1 + (s : ℂ) * Complex.I ^ 2) * pPos) +
              c * ((1 / 2 : ℂ) * (1 - (s : ℂ) * Complex.I ^ 2) * pNeg) := by ring
      _ = c * ((1 / 2 : ℂ) * (1 - (s : ℂ)) * pPos) +
            c * ((1 / 2 : ℂ) * (1 + (s : ℂ)) * pNeg) := by
          rw [Complex.I_sq]; ring
  rw [hlin]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · norm_num [pNeg]
  · norm_num [pPos]

/-- **Hautus / PBH controllability test for $(G_1, B_1)$** (`Definition 3.1`, line 411):
under `ExosystemFrequencies` and `NoTransmissionZeros`, for every $\lambda \in \mathbb{C}$,
$\ker(\bar{\lambda} I - G_1^*) \cap \ker(B_1^*) = \{0\}$. -/
theorem hautus_dual_G1_B1 {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    {stab : FeedbackStabilizable sys} {ω : ExosystemFrequencies q}
    (htz : NoTransmissionZeros stab ω) (lambda : ℂ) (v : InternalModelSpace p q)
    (heig : (G1Op ω p).adjoint v = starRingEnd ℂ lambda • v)
    (hB : (B1Op stab ω).adjoint v = 0) :
    v = 0 := by
  rw [G1Op_adjoint, neg_apply] at heig
  have hv0 : ∀ r : Fin p, starRingEnd ℂ lambda * v (zeroBlockIdx r) = 0 := fun r ↦ by
    simpa [G1Op_apply_zeroBlock] using
      (congrFun (congrArg WithLp.ofLp heig) (zeroBlockIdx r)).symm
  have hvcos : ∀ (k : Fin q) (r : Fin p),
      -((ω.freq k.succ : ℂ) * v (sinBlockIdx k r)) =
        starRingEnd ℂ lambda * v (cosBlockIdx k r) := fun k r ↦ by
    simpa [G1Op_apply_cosBlock] using congrFun (congrArg WithLp.ofLp heig) (cosBlockIdx k r)
  have hvsin : ∀ (k : Fin q) (r : Fin p),
      (ω.freq k.succ : ℂ) * v (cosBlockIdx k r) =
        starRingEnd ℂ lambda * v (sinBlockIdx k r) := fun k r ↦ by
    simpa [G1Op_apply_sinBlock] using congrFun (congrArg WithLp.ofLp heig) (sinBlockIdx k r)
  have hvquad : ∀ (k : Fin q) (r : Fin p),
      (starRingEnd ℂ lambda ^ 2 + (ω.freq k.succ : ℂ) ^ 2) * v (cosBlockIdx k r) = 0 := by
    intro k r
    calc
      (starRingEnd ℂ lambda ^ 2 + (ω.freq k.succ : ℂ) ^ 2) * v (cosBlockIdx k r)
          = starRingEnd ℂ lambda * (starRingEnd ℂ lambda * v (cosBlockIdx k r)) +
              (ω.freq k.succ : ℂ) * ((ω.freq k.succ : ℂ) * v (cosBlockIdx k r)) := by ring
      _ = starRingEnd ℂ lambda * (-((ω.freq k.succ : ℂ) * v (sinBlockIdx k r))) +
            (ω.freq k.succ : ℂ) * (starRingEnd ℂ lambda * v (sinBlockIdx k r)) := by
          rw [← hvcos k r, hvsin k r]
      _ = 0 := by ring
  have hinnerB : ∀ u : EuclideanSpace ℂ (Fin m), ⟪B1Op stab ω u, v⟫_ℂ = 0 := fun u ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hB, inner_zero_right]
  by_cases hlam0 : lambda = 0
  · subst hlam0
    have hωne : ∀ k : Fin q, (ω.freq k.succ : ℂ) ≠ 0 := fun k ↦
      Complex.ofReal_ne_zero.mpr (ω.freq_pos_of_ne_zero (Fin.succ_ne_zero k)).ne'
    have hsin0 : ∀ (k : Fin q) (r : Fin p), v (sinBlockIdx k r) = 0 := fun k r ↦ by
      have h := hvcos k r; simp only [map_zero, zero_mul, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left (hωne k)
    have hcos0 : ∀ (k : Fin q) (r : Fin p), v (cosBlockIdx k r) = 0 := fun k r ↦ by
      have h := hvsin k r; simp only [map_zero, zero_mul, mul_eq_zero] at h
      exact h.resolve_left (hωne k)
    let y0 : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 fun r ↦ v (zeroBlockIdx r)
    have hsurj := htz.surjective_pos 0
    rw [ω.freq_zero, Complex.ofReal_zero, zero_mul] at hsurj
    obtain ⟨u, hu⟩ := hsurj y0
    have h0 := hinnerB u
    rw [inner_internalModelSpace_eq] at h0
    simp only [hcos0, hsin0, zero_mul, add_zero, Finset.sum_const_zero] at h0
    have hy0_norm : ⟪y0, y0⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]
      refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) h0
      have hr : B1Op stab ω u (zeroBlockIdx r) = v (zeroBlockIdx r) := by
        rw [B1Op_apply_zeroBlock]
        exact congrFun (congrArg WithLp.ofLp hu) r
      rw [RCLike.inner_apply, hr]
    have hy0_zero : y0 = 0 := inner_self_eq_zero.mp hy0_norm
    exact ext_internalModelSpace (fun r ↦ congrFun (congrArg WithLp.ofLp hy0_zero) r) hcos0 hsin0
  · have hv0_zero : ∀ r : Fin p, v (zeroBlockIdx r) = 0 := fun r ↦
      (mul_eq_zero.mp (hv0 r)).resolve_left (star_ne_zero.mpr hlam0)
    by_cases hex : ∃ k0 : Fin q, starRingEnd ℂ lambda ^ 2 + (ω.freq k0.succ : ℂ) ^ 2 = 0
    · obtain ⟨k0, hk0⟩ := hex
      have hne_other : ∀ k : Fin q, k ≠ k0 →
          starRingEnd ℂ lambda ^ 2 + (ω.freq k.succ : ℂ) ^ 2 ≠ 0 := by
        intro k hkk0 hzero
        have hreal : ω.freq k.succ ^ 2 = ω.freq k0.succ ^ 2 :=
          Complex.ofReal_injective (by
            have : (ω.freq k.succ : ℂ) ^ 2 = (ω.freq k0.succ : ℂ) ^ 2 := by
              linear_combination hzero - hk0
            simpa using this)
        have hpos1 := ω.freq_pos_of_ne_zero (Fin.succ_ne_zero k)
        have hpos2 := ω.freq_pos_of_ne_zero (Fin.succ_ne_zero k0)
        exact hkk0 (Fin.succ_injective _ (ω.strictMono.injective (by nlinarith)))
      have hcos_other : ∀ (k : Fin q), k ≠ k0 → ∀ r : Fin p, v (cosBlockIdx k r) = 0 :=
        fun k hkk0 r ↦ (mul_eq_zero.mp (hvquad k r)).resolve_left (hne_other k hkk0)
      have hsin_other : ∀ (k : Fin q), k ≠ k0 → ∀ r : Fin p, v (sinBlockIdx k r) = 0 := by
        intro k hkk0 r
        have hωpos : (ω.freq k.succ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ω.freq_pos_of_ne_zero (Fin.succ_ne_zero k)).ne'
        have h := hvcos k r
        rw [hcos_other k hkk0 r, mul_zero, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_left hωpos
      have hsign : ∃ s : ℝ, s ^ 2 = 1 ∧
          starRingEnd ℂ lambda = (s : ℂ) * ((ω.freq k0.succ : ℂ) * Complex.I) := by
        have hfac : (starRingEnd ℂ lambda - (ω.freq k0.succ : ℂ) * Complex.I) *
            (starRingEnd ℂ lambda + (ω.freq k0.succ : ℂ) * Complex.I) = 0 := by
          calc
            (starRingEnd ℂ lambda - (ω.freq k0.succ : ℂ) * Complex.I) *
                (starRingEnd ℂ lambda + (ω.freq k0.succ : ℂ) * Complex.I)
                = starRingEnd ℂ lambda ^ 2 - (ω.freq k0.succ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
            _ = starRingEnd ℂ lambda ^ 2 + (ω.freq k0.succ : ℂ) ^ 2 := by
                rw [Complex.I_sq]; ring
            _ = 0 := hk0
        rcases mul_eq_zero.mp hfac with hpos | hneg
        · exact ⟨1, by norm_num, by simpa using sub_eq_zero.mp hpos⟩
        · exact ⟨-1, by norm_num, by simpa using eq_neg_of_add_eq_zero_left hneg⟩
      obtain ⟨s, hs2, hstar_eq⟩ := hsign
      have hωpos0 : (ω.freq k0.succ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ω.freq_pos_of_ne_zero (Fin.succ_ne_zero k0)).ne'
      have hsin_k0 : ∀ r : Fin p,
          v (sinBlockIdx k0 r) = -((s : ℂ) * Complex.I) * v (cosBlockIdx k0 r) := fun r ↦ by
        have h := hvcos k0 r; rw [hstar_eq] at h
        exact mul_left_cancel₀ hωpos0 (by linear_combination -h)
      let yk0 : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 fun r ↦ v (cosBlockIdx k0 r)
      have hsurj : Function.Surjective
          (stab.transferFunPK (-(s : ℂ) * ((ω.freq k0.succ : ℂ) * Complex.I))) := by
        rcases sq_eq_one_iff.mp hs2 with rfl | rfl
        · simpa using htz.surjective_neg k0.succ
        · simpa using htz.surjective_pos k0.succ
      obtain ⟨u, hu⟩ := hsurj yk0
      have h0 := hinnerB u
      rw [inner_internalModelSpace_eq] at h0
      simp only [hv0_zero, zero_mul, Finset.sum_const_zero, zero_add] at h0
      rw [Finset.sum_eq_single k0] at h0
      · have hterm : ∀ r : Fin p,
            v (cosBlockIdx k0 r) * starRingEnd ℂ (B1Op stab ω u (cosBlockIdx k0 r)) +
              v (sinBlockIdx k0 r) * starRingEnd ℂ (B1Op stab ω u (sinBlockIdx k0 r)) =
            yk0 r * starRingEnd ℂ (yk0 r) := fun r ↦ by
          rw [hsin_k0 r, inner_B1Op_sinBlock_polar stab ω u k0 r _ s hs2,
            congrFun (congrArg WithLp.ofLp hu) r]
        simp_rw [hterm] at h0
        have hyk0_norm : ⟪yk0, yk0⟫_ℂ = 0 := by
          rw [PiLp.inner_apply]
          refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) h0
          rw [RCLike.inner_apply]
        have hyk0_zero : yk0 = 0 := inner_self_eq_zero.mp hyk0_norm
        have hcos_k0 : ∀ r : Fin p, v (cosBlockIdx k0 r) = 0 := fun r ↦
          congrFun (congrArg WithLp.ofLp hyk0_zero) r
        refine ext_internalModelSpace hv0_zero ?_ ?_
        · intro k r
          by_cases hk : k = k0
          · subst hk; exact hcos_k0 r
          · exact hcos_other k hk r
        · intro k r
          by_cases hk : k = k0
          · subst hk; simp [hsin_k0 r, hcos_k0 r]
          · exact hsin_other k hk r
      · intro k _ hkk0; simp [hcos_other k hkk0, hsin_other k hkk0]
      · intro hkmem; exact (hkmem (Finset.mem_univ k0)).elim
    · push Not at hex
      have hcos_all : ∀ (k : Fin q) (r : Fin p), v (cosBlockIdx k r) = 0 := fun k r ↦
        (mul_eq_zero.mp (hvquad k r)).resolve_left (hex k)
      have hsin_all : ∀ (k : Fin q) (r : Fin p), v (sinBlockIdx k r) = 0 := by
        intro k r
        have hωpos : (ω.freq k.succ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ω.freq_pos_of_ne_zero (Fin.succ_ne_zero k)).ne'
        have h := hvcos k r; rw [hcos_all k r, mul_zero, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_left hωpos
      exact ext_internalModelSpace hv0_zero hcos_all hsin_all

/-- **Primal Hautus controllability of $(G_1, B_1)$** (`Definition 3.1`, line 411):
$\mathrm{range}(\lambda I - G_1) + \mathrm{range}(B_1) = Z_0$
for every $\lambda \in \mathbb{C}$. -/
theorem hautus_controllable_G1_B1 {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    {stab : FeedbackStabilizable sys} {ω : ExosystemFrequencies q}
    (htz : NoTransmissionZeros stab ω) (lambda : ℂ) :
    LinearMap.range (lambda • LinearMap.id - (G1Op ω p).toLinearMap) ⊔
      LinearMap.range (B1Op stab ω).toLinearMap = ⊤ := by
  let S : Submodule ℂ (InternalModelSpace p q) :=
    LinearMap.range (lambda • LinearMap.id - (G1Op ω p).toLinearMap) ⊔
      LinearMap.range (B1Op stab ω).toLinearMap
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  rw [Submodule.mem_orthogonal] at hv
  have hG1 : (G1Op ω p).adjoint v = starRingEnd ℂ lambda • v := by
    refine ext_inner_left ℂ fun z ↦ ?_
    have h0 := hv _ (Submodule.mem_sup_left ⟨z, rfl⟩)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe] at h0
    rw [inner_sub_left, inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right] at h0
    rw [inner_smul_right]
    exact (sub_eq_zero.mp h0).symm
  have hB1 : (B1Op stab ω).adjoint v = 0 := by
    refine ext_inner_left ℂ fun u ↦ ?_
    have h0 := hv _ (Submodule.mem_sup_right ⟨u, rfl⟩)
    rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right] at h0
    simpa using h0
  exact hautus_dual_G1_B1 htz lambda v hG1 hB1

/-- **Hurwitz stabilization of $(G_1, B_1)$ by $K_1 = -B_1^*$** (`Definition 3.1`, line 411):
every eigenvalue $\lambda \in \mathbb{C}$ of $G_1 + B_1 K_1$
satisfies $\mathrm{Re} \lambda < 0$. -/
theorem eigenvalue_re_neg_G1_add_B1_K1 {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    {stab : FeedbackStabilizable sys} {ω : ExosystemFrequencies q}
    (htz : NoTransmissionZeros stab ω) {lambda : ℂ} {v : InternalModelSpace p q}
    (hv : v ≠ 0)
    (heig : (G1Op ω p + (B1Op stab ω).comp (K1Op stab ω)) v = lambda • v) :
    lambda.re < 0 := by
  have h1 : (⟪G1Op ω p v, v⟫_ℂ).re = 0 := inner_G1Op_re_eq_zero ω p v
  have h2 : ⟪B1Op stab ω ((B1Op stab ω).adjoint v), v⟫_ℂ =
      ((‖(B1Op stab ω).adjoint v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, ofReal_pow]; rfl
  have h3 : ⟪lambda • v, v⟫_ℂ = starRingEnd ℂ lambda * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, ofReal_pow]; rfl
  have hinner : ⟪G1Op ω p v, v⟫_ℂ - ⟪B1Op stab ω ((B1Op stab ω).adjoint v), v⟫_ℂ =
      ⟪lambda • v, v⟫_ℂ := by
    have h0 := congrArg (fun w ↦ ⟪w, v⟫_ℂ) heig
    simpa only [add_apply, ContinuousLinearMap.comp_apply, K1Op, neg_apply, map_neg,
      inner_add_left, inner_neg_left, sub_eq_add_neg] using h0
  rw [h2, h3] at hinner
  have hre := congrArg Complex.re hinner
  simp only [sub_re, h1, zero_sub, ofReal_re, mul_re, conj_re, conj_im, ofReal_im,
    mul_zero, sub_zero] at hre
  have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle : lambda.re ≤ 0 := by nlinarith [sq_nonneg ‖(B1Op stab ω).adjoint v‖]
  by_contra hnot
  have hre0 : lambda.re = 0 := le_antisymm hle (not_lt.mp hnot)
  have hBnorm0 : ‖(B1Op stab ω).adjoint v‖ ^ 2 = 0 := by rw [hre0] at hre; linarith
  have hBv0 : (B1Op stab ω).adjoint v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hBnorm0)
  have hG1v : G1Op ω p v = lambda • v := by simpa [K1Op, hBv0] using heig
  have hstar : starRingEnd ℂ lambda = -lambda := Complex.ext (by simp [hre0]) (by simp)
  have hG1adj : (G1Op ω p).adjoint v = starRingEnd ℂ lambda • v := by
    rw [G1Op_adjoint, neg_apply, hG1v, hstar, neg_smul]
  exact hv (hautus_dual_G1_B1 htz lambda v hG1adj hBv0)

/-- Every spectral value of $G_1 + B_1 K_1$ on $Z_0 = \mathbb{C}^{p(2q+1)}$ lies in the open left
half-plane $\mathrm{Re} \lambda < 0$. -/
theorem spectrum_re_neg_G1_add_B1_K1 {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    {stab : FeedbackStabilizable sys} {ω : ExosystemFrequencies q}
    (htz : NoTransmissionZeros stab ω) {lambda : ℂ}
    (hspec : lambda ∈ spectrum ℂ (G1Op ω p + (B1Op stab ω).comp (K1Op stab ω))) :
    lambda.re < 0 := by
  rw [spectrum.mem_iff] at hspec
  have hnot_lin : ¬ IsUnit ((algebraMap ℂ (InternalModelSpace p q →L[ℂ] InternalModelSpace p q)
      lambda - (G1Op ω p + (B1Op stab ω).comp (K1Op stab ω))).toLinearMap) := by
    rintro ⟨u, hu⟩
    apply hspec
    refine ⟨⟨u.1.toContinuousLinearMap, u.2.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      exact congrArg (fun g : InternalModelSpace p q →ₗ[ℂ] InternalModelSpace p q ↦ g x) u.3
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      exact congrArg (fun g : InternalModelSpace p q →ₗ[ℂ] InternalModelSpace p q ↦ g x) u.4
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      exact congrArg (fun g : InternalModelSpace p q →ₗ[ℂ] InternalModelSpace p q ↦ g x) hu
  rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff] at hnot_lin
  push Not at hnot_lin
  obtain ⟨v, hker, hv⟩ := hnot_lin
  rw [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    smul_apply, one_apply_eq_self, sub_eq_zero] at hker
  exact eigenvalue_re_neg_G1_add_B1_K1 htz hv hker.symm

/-! ### 3. Abstract Controller and Closed-Loop System `(A_e, B_e, C_e, D_e)` (Eq. (6)) -/

section ClosedLoopOperators

variable {X U U_d Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  (plant : PlantWithDisturbance X U U_d Y)
  (ctrl : AbstractController Z U Y)

/-- Closed-loop exogenous feedthrough operator $D_e = [D_d, -I] \in \mathcal{L}(U_d \times Y, Y)$
(Eq. (6), reducing to $[0, -I]$ when $D_d = 0$). -/
def closedLoopFeedthrough : U_d × Y →L[ℂ] Y :=
  plant.distFeedthrough.coprod (-ContinuousLinearMap.id ℂ Y)

@[simp]
theorem closedLoopFeedthrough_apply (w_e : U_d × Y) :
    closedLoopFeedthrough plant w_e = plant.distFeedthrough w_e.1 - w_e.2 := by
  simp [closedLoopFeedthrough, sub_eq_add_neg]

/-- Closed-loop $\Lambda$-extended observation operator $C_e = [C_\Lambda, D K]$ on
$D(C_\Lambda) \times Z \subseteq X \times Z$ (Eq. (6)). -/
def closedLoopObsLambda (x : plant.obsLambda.domain) (z : Z) : Y :=
  plant.obsLambda x + plant.feedthrough (ctrl.outputOp z)

/-- Closed-loop adjoint disturbance operator
$B_e^*(\phi, \psi) = (B_d^* \phi, -\mathcal{G}_2^* \psi)$ on
$D(A^*) \times D(\mathcal{G}_1^*)$ (Eq. (6)). -/
def closedLoopDistControlAdj (phi : plant.generator.adjoint.domain)
    (psi : ctrl.generator.adjoint.domain) : U_d × Y :=
  (plant.distControlAdj phi, -(ctrl.inputOp.adjoint (psi : Z)))

/-- Weak pairing $\langle A_e(x, z), (\phi, \psi) \rangle$ of the closed-loop generator
$A_e = \begin{bmatrix} A & B K \\ \mathcal{G}_2 C_\Lambda & \mathcal{G}_1 + \mathcal{G}_2 D K
\end{bmatrix}$ against $(\phi, \psi) \in D(A^*) \times D(\mathcal{G}_1^*)$ for
$x \in D(C_\Lambda)$ (Eq. (6), lines 487–489). -/
def closedLoopGeneratorWeakRHS (x : plant.obsLambda.domain) (z : Z)
    (phi : plant.generator.adjoint.domain) (psi : ctrl.generator.adjoint.domain) : ℂ :=
  ⟪(x : X), plant.generator.adjoint phi⟫_ℂ + ⟪ctrl.outputOp z, plant.controlAdj phi⟫_ℂ +
    ⟪z, ctrl.generator.adjoint psi⟫_ℂ +
    ⟪ctrl.inputOp (closedLoopObsLambda plant ctrl x z), (psi : Z)⟫_ℂ

/-- Along any closed-loop trajectory, the tracking error $e(t) = y(t) - y_{\mathrm{ref}}(t)$
matches $C_e x_e(t) + D_e w_e(t)$ for a.e. $t > 0$ (Eq. (6)). -/
theorem closedLoopError_eq_obsLambda_add_feedthrough {x0 : X}
    {w_dist : ℝ → U_d} {y_ref : ℝ → Y} {x : ℝ → X} {z : ℝ → Z} {y : ℝ → Y}
    (hplant : plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : x t ∈ plant.obsLambda.domain,
      y t - y_ref t =
        closedLoopObsLambda plant ctrl ⟨x t, hx⟩ (z t) +
          closedLoopFeedthrough plant (w_dist t, y_ref t) := by
  filter_upwards [hplant.2.2.2.2.2.2] with t ⟨hx, hyt⟩
  refine ⟨hx, ?_⟩
  simp only [closedLoopObsLambda, closedLoopFeedthrough_apply, hyt]
  abel

/-- Every coupled plant-controller trajectory $(x, z, y)$ solves the weak closed-loop equation
$\dot{x}_e = A_e x_e + B_e w_e$ against all test pairs
$(\phi, \psi) \in D(A^*) \times D(\mathcal{G}_1^*)$ (Eq. (6)). -/
theorem isClosedLoopWeakTrajectory_of_trajectories {x0 : X} {z0 : Z}
    {w_dist : ℝ → U_d} {y_ref : ℝ → Y} {x : ℝ → X} {z : ℝ → Z} {y : ℝ → Y}
    (hplant : plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y)
    (hctrl : ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z)
    (hint_plant : ∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
      IntervalIntegrable (fun s ↦ ⟪x s, plant.generator.adjoint phi⟫_ℂ +
        ⟪ctrl.outputOp (z s), plant.controlAdj phi⟫_ℂ +
        ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) volume 0 t)
    (hint_ctrl : ∀ (t : ℝ) (psi : ctrl.generator.adjoint.domain), 0 ≤ t →
      IntervalIntegrable (fun s ↦ ⟪z s, ctrl.generator.adjoint psi⟫_ℂ +
        ⟪ctrl.inputOp (y s - y_ref s), (psi : Z)⟫_ℂ) volume 0 t)
    (t : ℝ) (ht : 0 ≤ t)
    (phi : plant.generator.adjoint.domain) (psi : ctrl.generator.adjoint.domain) :
    ⟪x t - x0, (phi : X)⟫_ℂ + ⟪z t - z0, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t,
        (⟪x s, plant.generator.adjoint phi⟫_ℂ + ⟪ctrl.outputOp (z s), plant.controlAdj phi⟫_ℂ +
          ⟪z s, ctrl.generator.adjoint psi⟫_ℂ +
          ⟪ctrl.inputOp (y s), (psi : Z)⟫_ℂ +
          ⟪w_dist s, (closedLoopDistControlAdj plant ctrl phi psi).1⟫_ℂ +
          ⟪y_ref s, (closedLoopDistControlAdj plant ctrl phi psi).2⟫_ℂ) := by
  have hp := hplant.2.2.2.2.1 t phi ht
  have hc := hctrl.2.2.2 t psi ht
  rw [hp, hc, ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_add (hint_plant t phi ht) (hint_ctrl t psi ht)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [closedLoopDistControlAdj, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left]
  ring

end ClosedLoopOperators

/-! ### 4. Closed-Loop Mild Structure and Admissible Outputs (`Lemma 3.4`) -/

/-- **Lemma 3.4**: for any closed-loop trajectory $(x(t), z(t), y(t))$
of Eq. (6):
1. $z(t)$ is the mild solution of Eq. (5a) with
   $e(t) = y(t) - y_{\mathrm{ref}}(t) \in L^2_{\mathrm{loc}}(0, \infty; Y)$, and
2. for any Hilbert space $V$ and admissible output operator
   $Q : D(\mathcal{G}_1) \subset Z \to V$ (`AdmissibleControllerOutput ctrl V`),
   $z(t) \in D(Q_\Lambda)$ for a.e. $t > 0$ and
   $Q_\Lambda z(\cdot) \in L^2_{\mathrm{loc}}(0, \infty; V)$ (`[Wei94, Thm. 5.5]`). -/
theorem closedLoop_controller_mild_and_admissible_output
    {X U U_d Y Z V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {plant : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z U Y}
    (Q : AdmissibleControllerOutput ctrl V)
    {x0 : X} {z0 : Z} {w_dist : ℝ → U_d} {y_ref : ℝ → Y}
    {x : ℝ → X} {z : ℝ → Z} {y : ℝ → Y}
    (hsol : plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y ∧
      ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z ∧
      MemL2Loc (fun t ↦ y t - y_ref t)) :
    ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z ∧
      MemL2Loc (fun t ↦ y t - y_ref t) ∧
      ∃ v : ℝ → V, MemL2Loc v ∧
        ∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hz : z t ∈ Q.obsLambda.domain, v t = Q.obsLambda ⟨z t, hz⟩ :=
  ⟨hsol.2.1, hsol.2.2, Q.trajectory_obs_regular hsol.2.1⟩

/-- Existence, uniqueness, and unforced semigroup representation of closed-loop trajectories
$(x, z, y)$ for `ClosedLoopRegulationSystem` under $L^2_{\mathrm{loc}}$ exogenous signals
(Eq. (6)). -/
theorem closedLoop_trajectory_unique
    {X U U_d Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {plant : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z U Y}
    (cl : ClosedLoopRegulationSystem plant ctrl)
    (x0 : X) (z0 : Z) (w_dist : ℝ → U_d) (y_ref : ℝ → Y)
    (hw : MemL2Loc w_dist) (hyref : MemL2Loc y_ref) :
    (∃ (x : ℝ → X) (z : ℝ → Z) (y : ℝ → Y),
      plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y ∧
        ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z ∧
        MemL2Loc (fun t ↦ y t - y_ref t) ∧
        (w_dist = 0 → y_ref = 0 →
          ∀ t : ℝ, 0 ≤ t → (x t, z t) = cl.semigroup.realOperator t (x0, z0))) ∧
      ∀ {x1 x2 : ℝ → X} {z1 z2 : ℝ → Z} {y1 y2 : ℝ → Y},
        plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z1 t)) w_dist x1 y1 →
        ctrl.IsControllerTrajectory z0 (fun t ↦ y1 t - y_ref t) z1 →
        plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z2 t)) w_dist x2 y2 →
        ctrl.IsControllerTrajectory z0 (fun t ↦ y2 t - y_ref t) z2 →
        EqOn x1 x2 (Ici 0) ∧ EqOn z1 z2 (Ici 0) ∧ (y1 =ᵐ[volume.restrict (Ioi 0)] y2) :=
  ⟨cl.closedLoop_wellPosed x0 z0 w_dist y_ref hw hyref, cl.closedLoop_unique⟩

/-! ### 5. Observer-Based Robust Controller (`Theorem 3.2` and `Remark 3.3`) -/

/-- Left inverse projection $G_2^{\mathrm{inv}} \in \mathcal{L}(Z_0, Y)$ onto the zero-frequency
block satisfying $G_2^{\mathrm{inv}} G_2 = I_Y$. -/
def G2LeftInv (p q : ℕ) : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin p) :=
  piCLM fun r ↦ EuclideanSpace.proj (zeroBlockIdx r)

@[simp]
theorem G2LeftInv_G2Op (p q : ℕ) (e : EuclideanSpace ℂ (Fin p)) :
    G2LeftInv p q (G2Op p q e) = e := by
  ext r
  simp [G2LeftInv, G2Op_apply_zeroBlock]

/-- Internal-model blocking property of $(G_1, G_2)$ at all exosystem frequencies
$\pm i\omega_k$: if $(i s \omega_k I - G_1) z_0 = G_2 e_0$ with $s^2 = 1$, then $e_0 = 0$. -/
theorem G1Op_G2Op_internalModel {p q : ℕ} (ω : ExosystemFrequencies q)
    (k : Fin (q + 1)) (s : ℝ) (hs : s ^ 2 = 1)
    (z0 : InternalModelSpace p q) (e0 : EuclideanSpace ℂ (Fin p))
    (heq : (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1Op ω p z0 = G2Op p q e0) :
    e0 = 0 := by
  ext r
  simp only [PiLp.zero_apply]
  cases k using Fin.cases with
  | zero =>
    have h0 := congrFun (congrArg WithLp.ofLp heq) (zeroBlockIdx r)
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ω.freq_zero, mul_zero, Complex.ofReal_zero, zero_mul, G1Op_apply_zeroBlock, sub_zero,
      G2Op_apply_zeroBlock] at h0
    exact h0.symm
  | succ k' =>
    have hcos := congrFun (congrArg WithLp.ofLp heq) (cosBlockIdx k' r)
    have hsin := congrFun (congrArg WithLp.ofLp heq) (sinBlockIdx k' r)
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, G1Op_apply_cosBlock, G1Op_apply_sinBlock, G2Op_apply_cosBlock,
      G2Op_apply_sinBlock] at hcos hsin
    have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    calc (e0 r : ℂ)
        = (((s : ℂ) * (ω.freq k'.succ : ℂ) * Complex.I) * z0 (cosBlockIdx k' r) -
            (ω.freq k'.succ : ℂ) * z0 (sinBlockIdx k' r)) -
          ((s : ℂ) * Complex.I) *
            ((((s : ℂ) * (ω.freq k'.succ : ℂ) * Complex.I) * z0 (sinBlockIdx k' r) -
              -((ω.freq k'.succ : ℂ) * z0 (cosBlockIdx k' r)))) := by
          rw [hcos, hsin, mul_zero, sub_zero]
      _ = -(1 + (s : ℂ) ^ 2 * Complex.I ^ 2) * (ω.freq k'.succ : ℂ) *
            z0 (sinBlockIdx k' r) := by ring
      _ = 0 := by rw [hsC, Complex.I_sq]; ring

/-- Hilbert direct sum $Z = Z_0 \oplus_2 X$ (`WithLp 2 (InternalModelSpace p q × X)`) serving as
the state space of the observer-based controller Eq. (4). -/
abbrev ObserverStateSpace (X : Type*) (p q : ℕ) :=
  WithLp 2 (InternalModelSpace p q × X)

section ObserverBasedController

variable {X U_d : Type*} {m p q : ℕ}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  (plant : PlantWithDisturbance X (EuclideanSpace ℂ (Fin m)) U_d (EuclideanSpace ℂ (Fin p)))
  (stab : FeedbackStabilizable plant.toRegularLinearSystem)
  (ω : ExosystemFrequencies q)

/-- Integrated Sylvester regulator identity for $(G_1, G_2, B_1, H_K)$ (`Definition 3.1`,
lines 373–410, `[Pau16a, Thm. 15]`): frequency-domain plant transfer relations at all
$i\omega_0 \in i\mathbb{R}$ imply $H_K \Delta x = G_1 H_K X_{\mathrm{int}} + B_1 U_{\mathrm{int}} -
G_2 Y_{\mathrm{int}}$. -/
theorem HKOp_sylvester (dx X_int : X) (U_int : EuclideanSpace ℂ (Fin m))
    (Y_int : EuclideanSpace ℂ (Fin p))
    (hfreq : ∀ ω₀ : ℝ,
      stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) dx =
        ((ω₀ : ℂ) * Complex.I) • stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) X_int +
          stab.transferFunPK ((ω₀ : ℂ) * Complex.I) U_int - Y_int) :
    HKOp stab ω dx = G1Op ω p (HKOp stab ω X_int) + B1Op stab ω U_int - G2Op p q Y_int := by
  refine ext_internalModelSpace (fun r ↦ ?_) (fun k r ↦ ?_) (fun k r ↦ ?_)
  · have h0 := congrFun (congrArg WithLp.ofLp (hfreq 0)) r
    simp only [Complex.ofReal_zero, zero_mul, zero_smul, zero_add,
      WithLp.ofLp_sub, Pi.sub_apply] at h0
    simp only [HKOp_apply_zeroBlock, PiLp.sub_apply, PiLp.add_apply,
      G1Op_apply_zeroBlock, zero_add, B1Op_apply_zeroBlock, G2Op_apply_zeroBlock]
    exact h0
  · let w : ℝ := ω.freq k.succ
    have hpos := congrFun (congrArg WithLp.ofLp (hfreq w)) r
    have hneg := congrFun (congrArg WithLp.ofLp (hfreq (-w))) r
    simp only [Complex.ofReal_neg, neg_mul, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos hneg
    simp only [HKOp_apply_cosBlock, PiLp.sub_apply, PiLp.add_apply,
      G1Op_apply_cosBlock, HKOp_apply_sinBlock, B1Op_apply_cosBlock, G2Op_apply_cosBlock,
      HKBlockOp, B1BlockOp, ContinuousLinearMap.prod_apply, smul_apply, add_apply, sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    change (1 / 2 : ℂ) *
        (stab.transferFunPKI ((w : ℂ) * Complex.I) dx r +
          stab.transferFunPKI (-((w : ℂ) * Complex.I)) dx r) =
      (w : ℂ) * ((1 / 2 : ℂ) *
        (Complex.I * stab.transferFunPKI ((w : ℂ) * Complex.I) X_int r -
          Complex.I * stab.transferFunPKI (-((w : ℂ) * Complex.I)) X_int r)) +
        (1 / 2 : ℂ) *
          (stab.transferFunPK ((w : ℂ) * Complex.I) U_int r +
            stab.transferFunPK (-((w : ℂ) * Complex.I)) U_int r) -
        Y_int r
    rw [hpos, hneg]
    ring
  · let w : ℝ := ω.freq k.succ
    have hpos := congrFun (congrArg WithLp.ofLp (hfreq w)) r
    have hneg := congrFun (congrArg WithLp.ofLp (hfreq (-w))) r
    simp only [Complex.ofReal_neg, neg_mul, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos hneg
    simp only [HKOp_apply_sinBlock, PiLp.sub_apply, PiLp.add_apply,
      G1Op_apply_sinBlock, HKOp_apply_cosBlock, B1Op_apply_sinBlock, G2Op_apply_sinBlock,
      HKBlockOp, B1BlockOp, ContinuousLinearMap.prod_apply, smul_apply, add_apply, sub_apply,
      PiLp.smul_apply, smul_eq_mul, sub_zero]
    change (1 / 2 : ℂ) *
        (Complex.I * stab.transferFunPKI ((w : ℂ) * Complex.I) dx r -
          Complex.I * stab.transferFunPKI (-((w : ℂ) * Complex.I)) dx r) =
      -((w : ℂ) * ((1 / 2 : ℂ) *
        (stab.transferFunPKI ((w : ℂ) * Complex.I) X_int r +
          stab.transferFunPKI (-((w : ℂ) * Complex.I)) X_int r))) +
        (1 / 2 : ℂ) *
          (Complex.I * stab.transferFunPK ((w : ℂ) * Complex.I) U_int r -
            Complex.I * stab.transferFunPK (-((w : ℂ) * Complex.I)) U_int r)
    rw [hpos, hneg]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Controller error-injection operator $\mathcal{G}_2 = \begin{bmatrix} G_2 \\ -L \end{bmatrix}
\in \mathcal{L}(Y, Z_0 \oplus_2 X)$ (`Theorem 3.2`, lines 536–538). -/
def observerControllerInputOp :
    EuclideanSpace ℂ (Fin p) →L[ℂ] ObserverStateSpace X p q :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (InternalModelSpace p q) X).symm.toContinuousLinearMap.comp
    ((G2Op p q).prod (-stab.L))

@[simp]
theorem observerControllerInputOp_apply (e : EuclideanSpace ℂ (Fin p)) :
    observerControllerInputOp plant stab e = WithLp.toLp 2 (G2Op p q e, -stab.L e) := by
  unfold observerControllerInputOp; rfl

/-- Controller output operator $K = [K_1, K_2] \in \mathcal{L}(Z_0 \oplus_2 X, U)$
(`Theorem 3.2`, line 540). -/
def observerControllerOutputOp (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (K2 : X →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    ObserverStateSpace X p q →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  K1.comp (WithLp.fstL 2 ℂ (InternalModelSpace p q) X) +
    K2.comp (WithLp.sndL 2 ℂ (InternalModelSpace p q) X)

omit [CompleteSpace X] in
@[simp]
theorem observerControllerOutputOp_apply
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (K2 : X →L[ℂ] EuclideanSpace ℂ (Fin m))
    (z : ObserverStateSpace X p q) :
    observerControllerOutputOp K1 K2 z = K1 (WithLp.ofLp z).1 + K2 (WithLp.ofLp z).2 := by
  unfold observerControllerOutputOp; rfl

/-- Submodule $Z_0 \oplus_2 D(C_\Lambda) \subseteq Z_0 \oplus_2 X$ (`Theorem 3.2`, line 565). -/
def observerObsDomain : Submodule ℂ (ObserverStateSpace X p q) :=
  generalObserverObsDomain plant.toRegularLinearSystem

/-- Auxiliary output operator
$Q = \begin{bmatrix} K_1 & K_2 \\ 0 & C_\Lambda \end{bmatrix}$ on
$Z_0 \oplus_2 D(C_\Lambda) \subset Z_0 \oplus_2 X \to U \oplus_2 Y$
(`Theorem 3.2`, line 565). -/
@[expose] def observerQOp (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (K2 : X →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    ObserverStateSpace X p q →ₗ.[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin p)) :=
  generalObserverQOp plant.toRegularLinearSystem K1 K2

/-- Observer output identity $\hat{y} = C_\Lambda \hat{x} + D u = [D, I] Q(z_1, \hat{x})$
(`Theorem 3.2`, line 569). -/
theorem observerOutput_eq_QOp
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (K2 : X →L[ℂ] EuclideanSpace ℂ (Fin m))
    (z : ObserverStateSpace X p q) (hx : (WithLp.ofLp z).2 ∈ plant.obsLambda.domain) :
    plant.obsLambda ⟨(WithLp.ofLp z).2, hx⟩ +
        plant.feedthrough (K1 (WithLp.ofLp z).1 + K2 (WithLp.ofLp z).2) =
      (plant.feedthrough.coprod (ContinuousLinearMap.id ℂ _))
        (WithLp.ofLp (observerQOp plant K1 K2 ⟨z, hx⟩)) := by
  change plant.obsLambda ⟨(WithLp.ofLp z).2, hx⟩ +
      plant.feedthrough (K1 (WithLp.ofLp z).1 + K2 (WithLp.ofLp z).2) =
    plant.feedthrough (K1 (WithLp.ofLp z).1 + K2 (WithLp.ofLp z).2) +
      plant.obsLambda ⟨(WithLp.ofLp z).2, hx⟩
  abel

/-- Weak operator splitting and regrouping of $\mathcal{G}_1$
(`Theorem 3.2`, lines 553 & 582–588): for $z = (z_1, \hat{x}) \in Z_0 \times D(C_\Lambda)$ with
$u = K_1 z_1 + K_2 \hat{x}$ and $\hat{y} = C_\Lambda \hat{x} + D u$,
$$((B + L D) K_1 z_1 + (A + L C_\Lambda + (B + L D) K_2)\hat{x}) - L e =
A\hat{x} + B u + L(\hat{y} - e)$$
in weak pairing against every $\phi \in D(A^*)$. -/
theorem observerGenerator_splitting_weak
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (K2 : X →L[ℂ] EuclideanSpace ℂ (Fin m))
    (z1 : InternalModelSpace p q) (xhat : X) (hx : xhat ∈ plant.obsLambda.domain)
    (e : EuclideanSpace ℂ (Fin p)) (phi : plant.generator.adjoint.domain) :
    let u := K1 z1 + K2 xhat
    let yhat := plant.obsLambda ⟨xhat, hx⟩ + plant.feedthrough u
    ⟪xhat, plant.generator.adjoint phi⟫_ℂ +
      ⟪K1 z1, plant.controlAdj phi⟫_ℂ +
      ⟪stab.L (plant.feedthrough (K1 z1)), (phi : X)⟫_ℂ +
      ⟪stab.L (plant.obsLambda ⟨xhat, hx⟩), (phi : X)⟫_ℂ +
      ⟪K2 xhat, plant.controlAdj phi⟫_ℂ +
      ⟪stab.L (plant.feedthrough (K2 xhat)), (phi : X)⟫_ℂ -
      ⟪stab.L e, (phi : X)⟫_ℂ =
    ⟪xhat, plant.generator.adjoint phi⟫_ℂ +
      ⟪u, plant.controlAdj phi⟫_ℂ +
      ⟪stab.L (yhat - e), (phi : X)⟫_ℂ := by
  dsimp only
  simp only [map_add, map_sub, inner_add_left, inner_sub_left]
  ring

/-- Concrete observer-based dynamic error feedback controller Eq. (4)
(`Theorem 3.2`, lines 427–451, 531–541) on $Z = Z_0 \oplus_2 X$ constructed from
`FeedbackStabilizable` with internal-model gain $K_1$ and state-feedback gain
$K_2 = K_0 + K_1 H_K$. -/
def observerController
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    AbstractController (ObserverStateSpace X p q)
      (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p)) :=
  generalObserverController stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1)

theorem observerController_def
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    observerController plant stab ω K1 =
      generalObserverController stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1) := by
  unfold observerController; rfl

/-- Canonical closed-loop regular system coupling `plant` with `observerController`
(`Theorem 3.2`, lines 478–491, 521–591). -/
def observerClosedLoop
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    ClosedLoopRegulationSystem plant (observerController plant stab ω K1) :=
  canonicalClosedLoop plant (observerController plant stab ω K1)

@[simp]
theorem observerController_inputOp
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    (observerController plant stab ω K1).inputOp = observerControllerInputOp plant stab :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp]
theorem observerController_outputOp
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    (observerController plant stab ω K1).outputOp =
      observerControllerOutputOp K1 (K2Op stab ω K1) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Domain inclusion $D(\mathcal{G}_1) \subseteq Z_0 \oplus_2 D(C_\Lambda)$ and weak generator
identity for `observerController` (`Theorem 3.2`, lines 531–535). -/
theorem observerController_generator_spec
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (z : (observerController plant stab ω K1).generator.domain) :
    ∃ hx : (WithLp.ofLp (z : ObserverStateSpace X p q)).2 ∈ plant.obsLambda.domain,
      (WithLp.ofLp ((observerController plant stab ω K1).generator z :
          ObserverStateSpace X p q)).1 =
        G1Op ω p (WithLp.ofLp (z : ObserverStateSpace X p q)).1 ∧
      ∀ (phi : plant.generator.adjoint.domain),
        ⟪(WithLp.ofLp ((observerController plant stab ω K1).generator z :
            ObserverStateSpace X p q)).2, (phi : X)⟫_ℂ =
          ⟪(WithLp.ofLp (z : ObserverStateSpace X p q)).2, plant.generator.adjoint phi⟫_ℂ +
            ⟪K1 (WithLp.ofLp (z : ObserverStateSpace X p q)).1 +
              K2Op stab ω K1 (WithLp.ofLp (z : ObserverStateSpace X p q)).2,
              plant.controlAdj phi⟫_ℂ +
            ⟪stab.L (plant.obsLambda ⟨(WithLp.ofLp (z : ObserverStateSpace X p q)).2, hx⟩ +
              plant.feedthrough (K1 (WithLp.ofLp (z : ObserverStateSpace X p q)).1 +
                K2Op stab ω K1 (WithLp.ofLp (z : ObserverStateSpace X p q)).2)), (phi : X)⟫_ℂ := by
  obtain ⟨hx, h1, h2, _⟩ :=
    generalObserver_generator_spec stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1) z
  exact ⟨hx, h1, h2⟩

/-- Admissible controller output operator $Q = \begin{bmatrix} K_1 & K_2 \\ 0 & C_\Lambda
\end{bmatrix}$ for `observerController` (`[TucWei14, Thm. 5.17]`, `Theorem 3.2`, line 565), whose
$\Lambda$-extension extends `observerQOp`. -/
def observerAdmissibleQ
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    AdmissibleControllerOutput (observerController plant stab ω K1)
      (WithLp 2 (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin p))) :=
  generalObserverAdmissibleQ stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1)

theorem observerQOp_le_observerAdmissibleQ
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (z : (observerQOp plant K1 (K2Op stab ω K1)).domain) :
    ∃ hz : (z : ObserverStateSpace X p q) ∈ (observerAdmissibleQ plant stab ω K1).obsLambda.domain,
      (observerAdmissibleQ plant stab ω K1).obsLambda ⟨(z : ObserverStateSpace X p q), hz⟩ =
        observerQOp plant K1 (K2Op stab ω K1) z :=
  generalObserverQOp_le_obsLambda stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1) z

/-- **Solution of RORP (`Theorem 3.2`)** for `observerController`
with any gain $K_1 \in \mathcal{L}(Z_0, U)$ such that $G_1 + B_1 K_1$ is Hurwitz. -/
theorem observerController_solvesRORP_of_hurwitz
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (h_hurwitz : ∀ lambda ∈ spectrum ℂ (G1Op ω p + (B1Op stab ω).comp K1), lambda.re < 0) :
    SolvesRORP plant (observerController plant stab ω K1)
      (observerClosedLoop plant stab ω K1) ω :=
  generalObserverController_solvesRORP plant stab ω (G1Op ω p) (G2Op p q) (G2LeftInv p q)
    (G2LeftInv_G2Op p q) (B1Op stab ω) (HKOp stab ω) K1 (HKOp_sylvester plant stab ω)
    (G1Op_G2Op_internalModel ω)
    (isExponentiallyStable_ofBounded_of_spectrum_re_neg _ h_hurwitz)

/-- **Unconditional Solution of RORP (`Theorem 3.2` + `Definition 3.1`)** with canonical gain
$K_1 = -B_1^*$ (`K1Op stab ω`) under `NoTransmissionZeros stab ω`. -/
theorem observerController_K1Op_solvesRORP (htz : NoTransmissionZeros stab ω) :
    SolvesRORP plant (observerController plant stab ω (K1Op stab ω))
      (observerClosedLoop plant stab ω (K1Op stab ω)) ω :=
  observerController_solvesRORP_of_hurwitz plant stab ω (K1Op stab ω)
    fun _ hspec ↦ spectrum_re_neg_G1_add_B1_K1 htz hspec

/-- **Theorem 3.2**: for any stabilizing gain $K_1 \in
\mathcal{L}(Z_0, U)$ making $G_1 + B_1 K_1$ Hurwitz, the concrete observer-based dynamic error
feedback controller `observerController plant stab ω K1` (Eq. (4)) solves the
Robust Output Regulation Problem (`SolvesRORP`), and for any initial states
$(x_0, z_{1,0}, \hat{x}_0)$ and exogenous signals
$w_{\mathrm{dist}}, y_{\mathrm{ref}} \in L^2_{\mathrm{loc}}$:
1. the closed loop admits a mild state trajectory $x_e(t) = (x(t), z_1(t), \hat{x}(t))$,
2. $u \in L^2_{\mathrm{loc}}(0, \infty; U)$ and $e, \hat{y} \in L^2_{\mathrm{loc}}(0, \infty; Y)$,
3. $z_1$ satisfies the internal-model ODE integral equation
   $z_1(t) - z_{1,0} = \int_0^t (G_1 z_1(s) + G_2 e(s)) \, ds$, and
4. $\hat{x} \in C([0, \infty); X)$ satisfies the weak PDE observer integral identity
   Eq. (4) (`lines 446–450`) for all $t \ge 0$ and $\phi \in D(A^*)$. -/
theorem observerBasedController_main
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (h_hurwitz : ∀ lambda ∈ spectrum ℂ (G1Op ω p + (B1Op stab ω).comp K1), lambda.re < 0)
    (x0 : X) (z1_0 : InternalModelSpace p q) (xhat_0 : X)
    (w_dist : ℝ → U_d) (y_ref : ℝ → EuclideanSpace ℂ (Fin p))
    (hw : MemL2Loc w_dist) (hyref : MemL2Loc y_ref) :
    SolvesRORP plant (observerController plant stab ω K1)
        (observerClosedLoop plant stab ω K1) ω ∧
      ∃ (x : ℝ → X) (z1 : ℝ → InternalModelSpace p q) (xhat : ℝ → X)
        (y yhat : ℝ → EuclideanSpace ℂ (Fin p)),
        let u := fun t ↦ K1 (z1 t) + K2Op stab ω K1 (xhat t)
        let e := fun t ↦ y t - y_ref t
        plant.IsPlantTrajectory x0 u w_dist x y ∧
          (observerController plant stab ω K1).IsControllerTrajectory
            (WithLp.toLp 2 (z1_0, xhat_0)) e (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) ∧
          MemL2Loc u ∧
          MemL2Loc e ∧
          MemL2Loc yhat ∧
          ContinuousOn z1 (Ici 0) ∧ z1 0 = z1_0 ∧
          ContinuousOn xhat (Ici 0) ∧ xhat 0 = xhat_0 ∧
          (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : xhat t ∈ plant.obsLambda.domain,
            yhat t = plant.obsLambda ⟨xhat t, hx⟩ + plant.feedthrough (u t)) ∧
          (∀ t : ℝ, 0 ≤ t →
            z1 t - z1_0 = ∫ s in Ioc 0 t, (G1Op ω p (z1 s) + G2Op p q (e s))) ∧
          (∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
            ⟪xhat t - xhat_0, (phi : X)⟫_ℂ =
              ∫ s in Ioc 0 t,
                (⟪xhat s, plant.generator.adjoint phi⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ +
                  ⟪stab.L (yhat s - e s), (phi : X)⟫_ℂ)) := by
  refine ⟨observerController_solvesRORP_of_hurwitz plant stab ω K1 h_hurwitz, ?_⟩
  obtain ⟨x, z, y, hplant0, hctrl, herr, _⟩ :=
    (observerClosedLoop plant stab ω K1).closedLoop_wellPosed x0
      (WithLp.toLp 2 (z1_0, xhat_0)) w_dist y_ref hw hyref
  let z1 := fun t ↦ (WithLp.ofLp (z t)).1
  let xhat := fun t ↦ (WithLp.ofLp (z t)).2
  let u := fun t ↦ K1 (z1 t) + K2Op stab ω K1 (xhat t)
  let e := fun t ↦ y t - y_ref t
  have hz_eta : (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) = z := funext fun _ ↦ rfl
  have hu_eq : (fun t ↦ (observerController plant stab ω K1).outputOp (z t)) = u :=
    funext fun _ ↦ rfl
  have hplant : plant.IsPlantTrajectory x0 u w_dist x y := hu_eq ▸ hplant0
  have hctrl' : (observerController plant stab ω K1).IsControllerTrajectory
      (WithLp.toLp 2 (z1_0, xhat_0)) e (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) :=
    hz_eta.symm ▸ hctrl
  obtain ⟨⟨yhat, hyhat_l2, hyhat_ae⟩, hobs_weak⟩ :=
    generalObserver_mild_weak stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1) hctrl
  have hz1_cont : ContinuousOn z1 (Ici 0) :=
    (WithLp.fstL 2 ℂ (InternalModelSpace p q) X).continuous.comp_continuousOn hctrl.2.1
  have hxhat_cont : ContinuousOn xhat (Ici 0) :=
    (WithLp.sndL 2 ℂ (InternalModelSpace p q) X).continuous.comp_continuousOn hctrl.2.1
  have hz1_0 : z1 0 = z1_0 := congrArg (fun w ↦ (WithLp.ofLp w).1) hctrl.2.2.1
  have hxhat_0 : xhat 0 = xhat_0 := congrArg (fun w ↦ (WithLp.ofLp w).2) hctrl.2.2.1
  have hz1_int : ∀ t : ℝ, 0 ≤ t →
      z1 t - z1_0 = ∫ s in Ioc 0 t, (G1Op ω p (z1 s) + G2Op p q (e s)) :=
    fun t ht ↦ generalObserver_fst_ode stab (G1Op ω p) (G2Op p q) K1 (K2Op stab ω K1) hctrl ht
  exact ⟨x, z1, xhat, y, yhat, hplant, hctrl', hplant.1, herr, hyhat_l2, hz1_cont, hz1_0,
    hxhat_cont, hxhat_0, hyhat_ae, hz1_int, hobs_weak hyhat_l2 hyhat_ae⟩

/-- **Theorem 3.2 specialized to $K_1 = -B_1^*$ (`K1Op stab ω`)**:
under `FeedbackStabilizable` and `NoTransmissionZeros stab ω` alone, `observerController` with
$K_1 = -B_1^*$ solves RORP and realizes the weak PDE observer integral equation. -/
theorem observerBasedController_K1Op_main
    (htz : NoTransmissionZeros stab ω)
    (x0 : X) (z1_0 : InternalModelSpace p q) (xhat_0 : X)
    (w_dist : ℝ → U_d) (y_ref : ℝ → EuclideanSpace ℂ (Fin p))
    (hw : MemL2Loc w_dist) (hyref : MemL2Loc y_ref) :
    SolvesRORP plant (observerController plant stab ω (K1Op stab ω))
        (observerClosedLoop plant stab ω (K1Op stab ω)) ω ∧
      ∃ (x : ℝ → X) (z1 : ℝ → InternalModelSpace p q) (xhat : ℝ → X)
        (y yhat : ℝ → EuclideanSpace ℂ (Fin p)),
        let u := fun t ↦ K1Op stab ω (z1 t) + K2Op stab ω (K1Op stab ω) (xhat t)
        let e := fun t ↦ y t - y_ref t
        plant.IsPlantTrajectory x0 u w_dist x y ∧
          (observerController plant stab ω (K1Op stab ω)).IsControllerTrajectory
            (WithLp.toLp 2 (z1_0, xhat_0)) e (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) ∧
          MemL2Loc u ∧
          MemL2Loc e ∧
          MemL2Loc yhat ∧
          ContinuousOn z1 (Ici 0) ∧ z1 0 = z1_0 ∧
          ContinuousOn xhat (Ici 0) ∧ xhat 0 = xhat_0 ∧
          (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : xhat t ∈ plant.obsLambda.domain,
            yhat t = plant.obsLambda ⟨xhat t, hx⟩ + plant.feedthrough (u t)) ∧
          (∀ t : ℝ, 0 ≤ t →
            z1 t - z1_0 = ∫ s in Ioc 0 t, (G1Op ω p (z1 s) + G2Op p q (e s))) ∧
          (∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
            ⟪xhat t - xhat_0, (phi : X)⟫_ℂ =
              ∫ s in Ioc 0 t,
                (⟪xhat s, plant.generator.adjoint phi⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ +
                  ⟪stab.L (yhat s - e s), (phi : X)⟫_ℂ)) :=
  observerBasedController_main plant stab ω (K1Op stab ω)
    (fun _ hspec ↦ spectrum_re_neg_G1_add_B1_K1 htz hspec) x0 z1_0 xhat_0 w_dist y_ref hw hyref

/-- **Corollary of Theorem 3.2 for sinusoidal reference and disturbance signals**
(Eqs. (1), (4)): for every tuple of sinusoidal amplitudes and
phases and any gain $K_1$ making $G_1 + B_1 K_1$ Hurwitz, the concrete observer-based controller
achieves `MemExpWeightedL2 α (fun t ↦ y t - y_ref t)` for a uniform decay rate $\alpha > 0$. -/
theorem observerBasedController_sinusoidal
    (K1 : InternalModelSpace p q →L[ℂ] EuclideanSpace ℂ (Fin m))
    (h_hurwitz : ∀ lambda ∈ spectrum ℂ (G1Op ω p + (B1Op stab ω).comp K1), lambda.re < 0)
    (x0 : X) (z1_0 : InternalModelSpace p q) (xhat_0 : X)
    (a : Fin (q + 1) → EuclideanSpace ℂ (Fin p))
    (b : Fin (q + 1) → U_d)
    (θ φ : Fin (q + 1) → ℝ) :
    ∃ α : ℝ, 0 < α ∧
      let y_ref := sinusoidalSignal ω a θ
      let w_dist := sinusoidalSignal ω b φ
      ∀ (x : ℝ → X) (z1 : ℝ → InternalModelSpace p q) (xhat : ℝ → X)
        (y : ℝ → EuclideanSpace ℂ (Fin p)),
        plant.IsPlantTrajectory x0 (fun t ↦ K1 (z1 t) + K2Op stab ω K1 (xhat t)) w_dist x y →
        (observerController plant stab ω K1).IsControllerTrajectory
          (WithLp.toLp 2 (z1_0, xhat_0))
          (fun t ↦ y t - y_ref t) (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) →
        MemExpWeightedL2 α (fun t ↦ y t - y_ref t) := by
  obtain ⟨_, ⟨α, hα, hdecay⟩, _⟩ :=
    observerController_solvesRORP_of_hurwitz plant stab ω K1 h_hurwitz
  exact ⟨α, hα, fun x z1 xhat y hplant hctrl ↦
    hdecay x0 (WithLp.toLp 2 (z1_0, xhat_0)) a b θ φ x
      (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) y hplant hctrl⟩

/-- **Sinusoidal tracking and disturbance rejection (`Theorem 3.2`) for $K_1 = -B_1^*$** under
`NoTransmissionZeros stab ω`. -/
theorem observerBasedController_K1Op_sinusoidal
    (htz : NoTransmissionZeros stab ω)
    (x0 : X) (z1_0 : InternalModelSpace p q) (xhat_0 : X)
    (a : Fin (q + 1) → EuclideanSpace ℂ (Fin p))
    (b : Fin (q + 1) → U_d)
    (θ φ : Fin (q + 1) → ℝ) :
    ∃ α : ℝ, 0 < α ∧
      let y_ref := sinusoidalSignal ω a θ
      let w_dist := sinusoidalSignal ω b φ
      ∀ (x : ℝ → X) (z1 : ℝ → InternalModelSpace p q) (xhat : ℝ → X)
        (y : ℝ → EuclideanSpace ℂ (Fin p)),
        plant.IsPlantTrajectory x0
          (fun t ↦ K1Op stab ω (z1 t) + K2Op stab ω (K1Op stab ω) (xhat t)) w_dist x y →
        (observerController plant stab ω (K1Op stab ω)).IsControllerTrajectory
          (WithLp.toLp 2 (z1_0, xhat_0))
          (fun t ↦ y t - y_ref t) (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) →
        MemExpWeightedL2 α (fun t ↦ y t - y_ref t) :=
  observerBasedController_sinusoidal plant stab ω (K1Op stab ω)
    (fun _ hspec ↦ spectrum_re_neg_G1_add_B1_K1 htz hspec) x0 z1_0 xhat_0 a b θ φ

/-- **Remark 3.3** (`lines 453–460`): the controller parameters $(G_1, G_2, L, K_1, K_2)$ are
determined solely by the exosystem frequencies $\omega$, the output dimension $p$, the stabilizing
gains $(K_0, L)$ of `FeedbackStabilizable`, and the transfer function values
$P_K(\pm i\omega_k)$ and $P_{KI}(\pm i\omega_k)$, independently of the disturbance operators
$(B_d, D_d)$. -/
theorem remark_controller_parameter_structure
    (plant' : PlantWithDisturbance X (EuclideanSpace ℂ (Fin m)) U_d (EuclideanSpace ℂ (Fin p)))
    (stab' : FeedbackStabilizable plant'.toRegularLinearSystem)
    (hK0 : stab'.K0 = stab.K0)
    (hPK : ∀ k : Fin (q + 1),
      stab'.transferFunPK ((ω.freq k : ℂ) * Complex.I) =
        stab.transferFunPK ((ω.freq k : ℂ) * Complex.I) ∧
      stab'.transferFunPK (-((ω.freq k : ℂ) * Complex.I)) =
        stab.transferFunPK (-((ω.freq k : ℂ) * Complex.I)))
    (hPKI : ∀ k : Fin (q + 1),
      stab'.transferFunPKI ((ω.freq k : ℂ) * Complex.I) =
        stab.transferFunPKI ((ω.freq k : ℂ) * Complex.I) ∧
      stab'.transferFunPKI (-((ω.freq k : ℂ) * Complex.I)) =
        stab.transferFunPKI (-((ω.freq k : ℂ) * Complex.I))) :
    B1Op stab' ω = B1Op stab ω ∧
      HKOp stab' ω = HKOp stab ω ∧
      K1Op stab' ω = K1Op stab ω ∧
      K2Op stab' ω (K1Op stab' ω) = K2Op stab ω (K1Op stab ω) := by
  have hB1 : B1Op stab' ω = B1Op stab ω := by
    refine ContinuousLinearMap.ext fun u ↦
      ext_internalModelSpace (fun r ↦ ?_) (fun k r ↦ ?_) (fun k r ↦ ?_)
    · have h0 := (hPK 0).1
      rw [ω.freq_zero, Complex.ofReal_zero, zero_mul] at h0
      simp [B1Op_apply_zeroBlock, h0]
    · simp [B1Op_apply_cosBlock, B1BlockOp, (hPK k.succ).1, (hPK k.succ).2]
    · simp [B1Op_apply_sinBlock, B1BlockOp, (hPK k.succ).1, (hPK k.succ).2]
  have hHK : HKOp stab' ω = HKOp stab ω := by
    refine ContinuousLinearMap.ext fun x ↦
      ext_internalModelSpace (fun r ↦ ?_) (fun k r ↦ ?_) (fun k r ↦ ?_)
    · have h0 := (hPKI 0).1
      rw [ω.freq_zero, Complex.ofReal_zero, zero_mul] at h0
      simp [HKOp_apply_zeroBlock, h0]
    · simp [HKOp_apply_cosBlock, HKBlockOp, (hPKI k.succ).1, (hPKI k.succ).2]
    · simp [HKOp_apply_sinBlock, HKBlockOp, (hPKI k.succ).1, (hPKI k.succ).2]
  have hK1 : K1Op stab' ω = K1Op stab ω := by simp [K1Op, hB1]
  have hK2 : K2Op stab' ω (K1Op stab' ω) = K2Op stab ω (K1Op stab ω) := by
    simp [K2Op, hK0, hK1, hHK]
  exact ⟨hB1, hHK, hK1, hK2⟩

end ObserverBasedController

end Papers.arxiv_2203_09871
