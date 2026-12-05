module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Lessard, "The Analysis of
   Optimization Algorithms, A Dissipativity Approach", arXiv:2205.14264 (v1),
   https://arxiv.org/abs/2205.14264, DOI: https://doi.org/10.1109/MCS.2022.3157115. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2205_14264.Dissipativity
public import Papers.arxiv_2205_14264.SupplyRates

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dissipativity Analysis of Nesterov's Accelerated Gradient Method

Formalization of the LTI feedback representation, semidefinite dissipation certificates, closed-form
analytic rate bound, and two-dimensional benchmark functions for Nesterov's accelerated method from
Laurent Lessard, *The Analysis of Optimization Algorithms, A Dissipativity Approach*
(`arXiv:2205.14264v1`, Sections 2.2, 7, and 9.1):

- **LTI feedback interconnection**: `nesterovFeedbackSystem`, Kronecker action identities on
  arbitrary real modules, `isLTIFeedbackTrajectory_nesterov_dynamics_iff`,
  `isLTIFeedbackTrajectory_nesterov_iff`, and `isLTIFeedbackEquilibrium_nesterov_iff`.
- **Sector-bounded certificate**: `nesterovSectorLmi`, `nesterov_sector_dissipation_iff_lmi`, and
  `nesterov_sector_hasGeometricRate` for $\mathcal{C}_{m, L}$.
- **Slope-restricted augmented-state certificate**: `nesterovSlopeLmi`,
  `nesterov_slope_dissipation_of_lmi`, and `nesterov_slope_hasGeometricRate` for
  $\mathcal{M}_{m, L}$.
- **Smooth strongly convex certificate**: `nesterovSmoothSupplyRates`, `NesterovSmoothSdpCert`,
  `nesterov_smooth_supply_linear_comb`, and `nesterov_smooth_lyapunov_decay` for
  $\mathcal{F}_{m, L}$.
- **Closed-form analytic certificate & 2D benchmarks**: `nesterov_standard_tuning_analytic_cert`
  and `nesterov_standard_tuning_hasGeometricRate` achieving $\rho = \sqrt{1 - \sqrt{m/L}}$ for
  $\eta = 1/L$ and $\beta = (\sqrt{L} - \sqrt{m})/(\sqrt{L} + \sqrt{m})$, together with
  `nesterovTestFun1`, `nesterovTestFun2`, `nesterovTestFun2_inSmoothStrongConvexClass`, and
  `nesterovTestFun2_axis_rate`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2205.14264v1`):

- `\label{eq:nesterovupdate}`,
  `\label{fig:blkdiag_nesterov}` (Sec. 2.2), `\label{eq:nesterov_dynamics}` (Sec. 7), Sec. 9.1:
  `nesterovFeedbackSystem`, `isLTIFeedbackTrajectory_nesterov_dynamics_iff`,
  `isLTIFeedbackTrajectory_nesterov_iff`.
- `\label{eq:diss_nest}` (Sec. 7): `nesterovSectorLmi`, `nesterov_sector_dissipation_iff_lmi`,
  `nesterov_sector_hasGeometricRate`.
- `\label{eq:diss_nest2}` (Sec. 7): `nesterovSlopeLmi`, `nesterov_slope_dissipation_of_lmi`,
  `nesterov_slope_hasGeometricRate`.
- `\label{eq:diss_nest3}`, `\label{eq:falcon}` (Sec. 7): `nesterovSmoothSupplyRates`,
  `NesterovSmoothSdpCert`, `nesterov_smooth_supply_linear_comb`, `nesterov_smooth_lyapunov_decay`.
- `\label{eq:nest_bound_estimate_sequence}`, `\label{eq:f2}` (Sec. 7):
  `nesterov_standard_tuning_analytic_cert`, `nesterov_standard_tuning_hasGeometricRate`,
  `nesterovTestFun1`, `nesterovTestFun2`, `nesterovTestFun2_inSmoothStrongConvexClass`,
  `nesterovTestFun2_axis_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2205_14264

private lemma isSymm_congr_mul {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) : (Bᵀ * P * B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP.eq, Matrix.mul_assoc]

private lemma ofLp_toLp2_sub {H : Type*} [AddCommGroup H] (a b c d : H) :
    WithLp.ofLp (WithLp.toLp 2 (![a, b] : Fin 2 → H) -
      WithLp.toLp 2 (![c, d] : Fin 2 → H)) = ![a - c, b - d] := by
  ext i; fin_cases i <;> rfl

private lemma ofLp_toLp3_sub {H : Type*} [AddCommGroup H] (a b c d e f : H) :
    WithLp.ofLp (WithLp.toLp 2 (![a, b, c] : Fin 3 → H) -
      WithLp.toLp 2 (![d, e, f] : Fin 3 → H)) = ![a - d, b - e, c - f] := by
  ext i; fin_cases i <;> rfl

private lemma hasGeometricRate_of_lyapunov_seq {H : Type*} [NormedAddCommGroup H]
    {W : ℕ → ℝ} {ξ : ℕ → H} {ξStar : H} {ρ c₁ : ℝ}
    (hρ : 0 ≤ ρ) (hc₁ : 0 < c₁) (hW0_nn : 0 ≤ W 0)
    (hW_pow : ∀ k : ℕ, W k ≤ ρ ^ (2 * k) * W 0)
    (hW0_zero : ‖ξ 0 - ξStar‖ = 0 → W 0 = 0)
    (hlower : ∀ k : ℕ, c₁ * ‖ξ k - ξStar‖ ^ 2 ≤ W k) :
    HasGeometricRate ρ ξ ξStar := by
  by_cases h0 : ‖ξ 0 - ξStar‖ = 0
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    have hW0 : W 0 = 0 := hW0_zero h0
    have hWk_le : W k ≤ 0 := (hW_pow k).trans (by rw [hW0, mul_zero])
    have hnorm0 : ‖ξ k - ξStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hlower k).trans hWk_le) hc₁
    have hξk : ‖ξ k - ξStar‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
    rw [hξk, h0, mul_zero]
  · have hpos0 : 0 < ‖ξ 0 - ξStar‖ ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    let c₂ : ℝ := (W 0 + ‖ξ 0 - ξStar‖ ^ 2) / ‖ξ 0 - ξStar‖ ^ 2
    have hc₂ : 0 < c₂ := div_pos (by linarith) hpos0
    refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁), fun k ↦ ?_⟩
    have hupper : W 0 ≤ c₂ * ‖ξ 0 - ξStar‖ ^ 2 := by
      dsimp only [c₂]; rw [div_mul_cancel₀ _ hpos0.ne']; linarith [sq_nonneg ‖ξ 0 - ξStar‖]
    have hpow : ρ ^ (2 * k) = (ρ ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    have h2 : c₁ * ‖ξ k - ξStar‖ ^ 2 ≤ (ρ ^ k) ^ 2 * (c₂ * ‖ξ 0 - ξStar‖ ^ 2) := by
      have h3 := (hlower k).trans ((hW_pow k).trans
        (mul_le_mul_of_nonneg_left hupper (pow_nonneg hρ (2 * k))))
      rwa [hpow] at h3
    have hdiv : ‖ξ k - ξStar‖ ^ 2 ≤ ((ρ ^ k) ^ 2 * (c₂ * ‖ξ 0 - ξStar‖ ^ 2)) / c₁ :=
      (le_div_iff₀' hc₁).mpr h2
    have hsq : ‖ξ k - ξStar‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)]
      calc ‖ξ k - ξStar‖ ^ 2 ≤ ((ρ ^ k) ^ 2 * (c₂ * ‖ξ 0 - ξStar‖ ^ 2)) / c₁ := hdiv
        _ = (c₂ / c₁) * (ρ ^ k) ^ 2 * ‖ξ 0 - ξStar‖ ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)

/-! ### LTI Feedback Representation of Nesterov's Accelerated Method -/

section NesterovFeedback

/-- State transition matrix `[[1 + β, -β], [1, 0]]` for Nesterov's accelerated method. -/
def nesterovA (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
    match i, j with | 0, 0 => 1 + β | 0, 1 => -β | 1, 0 => 1 | 1, 1 => 0

/-- Oracle-to-state matrix `[[-η], [0]]` for Nesterov's accelerated method. -/
def nesterovB (η : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ match i with | 0 => -η | 1 => 0

/-- State-to-oracle-input matrix `[[1 + β, -β]]` for Nesterov's accelerated method. -/
def nesterovC (β : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ match j with | 0 => 1 + β | 1 => -β

/-- LTI feedback system realization `(A, B, C, D)` of Nesterov's accelerated method. -/
def nesterovFeedbackSystem (β η : ℝ) : LTIFeedbackSystem 2 1 where
  A := nesterovA β
  B := nesterovB η
  C := nesterovC β
  D := 0

@[simp, grind =] lemma nesterovA_zero_zero (β : ℝ) : nesterovA β 0 0 = 1 + β := rfl
@[simp, grind =] lemma nesterovA_zero_one (β : ℝ) : nesterovA β 0 1 = -β := rfl
@[simp, grind =] lemma nesterovA_one_zero (β : ℝ) : nesterovA β 1 0 = 1 := rfl
@[simp, grind =] lemma nesterovA_one_one (β : ℝ) : nesterovA β 1 1 = 0 := rfl
@[simp, grind =] lemma nesterovB_zero_zero (η : ℝ) : nesterovB η 0 0 = -η := rfl
@[simp, grind =] lemma nesterovB_one_zero (η : ℝ) : nesterovB η 1 0 = 0 := rfl
@[simp, grind =] lemma nesterovC_zero_zero (β : ℝ) : nesterovC β 0 0 = 1 + β := rfl
@[simp, grind =] lemma nesterovC_zero_one (β : ℝ) : nesterovC β 0 1 = -β := rfl

section ModuleDynamics

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Kronecker action of `nesterovA β ⊗ Id_H` on `![x₁, x₂]`. -/
@[simp]
theorem kroneckerAct_nesterovA (β : ℝ) (x₁ x₂ : H) :
    MonotoneOperator.kroneckerAct (nesterovA β) ![x₁, x₂] = ![(1 + β) • x₁ - β • x₂, x₁] := by
  ext i; fin_cases i <;>
    simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two, neg_smul, sub_eq_add_neg]

/-- Kronecker action of `nesterovB η ⊗ Id_H` on `fun _ : Fin 1 ↦ u`. -/
@[simp]
theorem kroneckerAct_nesterovB (η : ℝ) (u : H) :
    MonotoneOperator.kroneckerAct (nesterovB η) (fun _ : Fin 1 ↦ u) = ![-η • u, 0] := by
  ext i; fin_cases i <;> simp [MonotoneOperator.kroneckerAct_apply, neg_smul]

/-- Kronecker action of `nesterovC β ⊗ Id_H` on `![x₁, x₂]`. -/
@[simp]
theorem kroneckerAct_nesterovC (β : ℝ) (x₁ x₂ : H) :
    MonotoneOperator.kroneckerAct (nesterovC β) ![x₁, x₂] = fun _ ↦ (1 + β) • x₁ - β • x₂ := by
  ext i; fin_cases i
  simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two, neg_smul, sub_eq_add_neg]

/-- Equivalence between the state-space dynamics `eq:nesterov_dynamics` (`fig2_nest`) and
`IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η)`. -/
theorem isLTIFeedbackTrajectory_nesterov_dynamics_iff (β η : ℝ) (g : H → H)
    (x₁ x₂ y u : ℕ → H) :
    IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
        (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k) ↔
      ∀ k : ℕ,
        x₁ (k + 1) = (1 + β) • x₁ k - β • x₂ k - η • u k ∧
        x₂ (k + 1) = x₁ k ∧
        y k = (1 + β) • x₁ k - β • x₂ k ∧
        u k = g (y k) := by
  rw [isLTIFeedbackTrajectory_def]
  simp only [nesterovFeedbackSystem, kroneckerAct_nesterovA, kroneckerAct_nesterovB,
    kroneckerAct_nesterovC, MonotoneOperator.kroneckerAct_zero, add_zero, mem_singleton_iff,
    Fin.forall_fin_one]
  constructor
  · rintro ⟨hξ, hy, hu⟩ k
    have h0 := congr_fun (hξ k) 0; have h1 := congr_fun (hξ k) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, add_zero] at h0 h1
    refine ⟨?_, h1, congr_fun (hy k) 0, hu k⟩
    rw [h0, neg_smul, sub_eq_add_neg]; abel
  · intro hall
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ (hall k).2.2.2⟩
    · ext i; fin_cases i
      · simp [(hall k).1, neg_smul, sub_eq_add_neg]
      · simp [(hall k).2.1]
    · ext i; fin_cases i; simp [(hall k).2.2.1]

/-- Equivalence between the two-step Nesterov update `eq:nesterovupdate` and
`IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η)` with `ξ k = ![x k, x (k - 1)]`. -/
theorem isLTIFeedbackTrajectory_nesterov_iff (β η : ℝ) (g : H → H) (x y : ℕ → H) :
    IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
        (fun k ↦ ![x k, x (k - 1)]) (fun k _ ↦ y k) (fun k _ ↦ g (y k)) ↔
      ∀ k : ℕ,
        y k = x k + β • (x k - x (k - 1)) ∧
        x (k + 1) = y k - η • g (y k) := by
  rw [isLTIFeedbackTrajectory_nesterov_dynamics_iff]
  have hextrap : ∀ k : ℕ, (1 + β) • x k - β • x (k - 1) = x k + β • (x k - x (k - 1)) := by
    intro k; simp only [sub_eq_add_neg, smul_add, add_smul, one_smul, smul_neg]; abel
  constructor
  · intro hall k; obtain ⟨hx1, _, hy, _⟩ := hall k
    exact ⟨by rw [hy, hextrap], by rw [hx1, ← hy]⟩
  · intro hall k; obtain ⟨hy, hx1⟩ := hall k
    exact ⟨by rw [hx1, hy, hextrap], rfl, by rw [hy, hextrap], rfl⟩

/-- Equilibrium characterization for `nesterovFeedbackSystem β η`. -/
theorem isLTIFeedbackEquilibrium_nesterov_iff (β η : ℝ) (g : H → H) (xStar : H) :
    IsLTIFeedbackEquilibrium (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
        ![xStar, xStar] (fun _ ↦ xStar) (fun _ ↦ 0) ↔ g xStar = 0 := by
  rw [isLTIFeedbackEquilibrium_def]
  simp only [nesterovFeedbackSystem, kroneckerAct_nesterovA, kroneckerAct_nesterovB,
    kroneckerAct_nesterovC, MonotoneOperator.kroneckerAct_zero, add_zero, smul_zero,
    mem_singleton_iff, Fin.forall_fin_one]
  have hid : (1 + β) • xStar - β • xStar = xStar := by rw [add_smul, one_smul]; abel
  constructor
  · rintro ⟨_, _, hg⟩; exact hg.symm
  · intro hg; refine ⟨?_, ?_, hg.symm⟩
    · ext i; fin_cases i <;> simp [hid]
    · ext i; fin_cases i; simp [hid]

end ModuleDynamics

end NesterovFeedback

/-! ### Sector-Bounded Nesterov SDP Certificate (`eq:diss_nest`) -/

section SectorCertificate

/-- Linear map `[e₁^k, e₂^k, u^k] ↦ [e₁^{k+1}, e₂^{k+1}]` for Nesterov's dynamics. -/
def nesterovSectorNextMat (β η : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    match i, j with | 0, 0 => 1 + β | 0, 1 => -β | 0, 2 => -η | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0

/-- Projection `[e₁^k, e₂^k, u^k] ↦ [e₁^k, e₂^k]`. -/
def nesterovSectorCurrMat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0

/-- Linear map `[e₁^k, e₂^k, u^k] ↦ [y^k - yStar, u^k]`. -/
def nesterovSectorIOMat (β : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    match i, j with | 0, 0 => 1 + β | 0, 1 => -β | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1

/-- $3 \times 3$ LMI matrix for `V(e^{k+1}) - ρ^2 V(e^k) - lam * S_C(m, L, y^k - yStar, u^k)`
(`eq:diss_nest`). -/
def nesterovSectorLmi (P : Matrix (Fin 2) (Fin 2) ℝ) (ρ β η lam m L : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (nesterovSectorNextMat β η)ᵀ * P * nesterovSectorNextMat β η -
    (ρ ^ 2) • (nesterovSectorCurrMatᵀ * P * nesterovSectorCurrMat) -
    lam • ((nesterovSectorIOMat β)ᵀ * sectorMatrix m L * nesterovSectorIOMat β)

/-- Symmetry of `nesterovSectorLmi` whenever `P` is symmetric. -/
theorem isSymm_nesterovSectorLmi {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm)
    (ρ β η lam m L : ℝ) : (nesterovSectorLmi P ρ β η lam m L).IsSymm :=
  ((isSymm_congr_mul _ hP).sub ((isSymm_congr_mul _ hP).smul _)).sub
    ((isSymm_congr_mul _ (isSymm_sectorMatrix m L)).smul _)

section HilbertSector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluating `kroneckerQuadForm (sectorMatrix m L)` on `![a, b]` recovers
`sectorSupplyRate m L a b`. -/
theorem kroneckerQuadForm_sectorMatrix (m L : ℝ) (a b : H) :
    MonotoneOperator.kroneckerQuadForm (sectorMatrix m L) ![a, b] =
      sectorSupplyRate m L a b := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sectorMatrix_zero_zero, sectorMatrix_zero_one, sectorMatrix_one_zero, sectorMatrix_one_one,
    real_inner_self_eq_norm_sq, sectorSupplyRate_apply, real_inner_comm b a]
  ring

/-- Exact quadratic expansion of `nesterovSectorLmi P ρ β η lam m L` on `![e₁, e₂, u]`. -/
theorem kroneckerQuadForm_nesterovSectorLmi (P : Matrix (Fin 2) (Fin 2) ℝ)
    (ρ β η lam m L : ℝ) (e₁ e₂ u : H) :
    MonotoneOperator.kroneckerQuadForm (nesterovSectorLmi P ρ β η lam m L) ![e₁, e₂, u] =
      MonotoneOperator.kroneckerQuadForm P ![(1 + β) • e₁ - β • e₂ - η • u, e₁] -
        ρ ^ 2 * MonotoneOperator.kroneckerQuadForm P ![e₁, e₂] -
        lam * sectorSupplyRate m L ((1 + β) • e₁ - β • e₂) u := by
  have hnext : MonotoneOperator.kroneckerAct (nesterovSectorNextMat β η) ![e₁, e₂, u] =
      ![(1 + β) • e₁ - β • e₂ - η • u, e₁] := by
    ext i; fin_cases i <;>
      simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_three, nesterovSectorNextMat,
        neg_smul, sub_eq_add_neg]
  have hcurr : MonotoneOperator.kroneckerAct nesterovSectorCurrMat ![e₁, e₂, u] = ![e₁, e₂] := by
    ext i; fin_cases i <;>
      simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_three, nesterovSectorCurrMat]
  have hio : MonotoneOperator.kroneckerAct (nesterovSectorIOMat β) ![e₁, e₂, u] =
      ![(1 + β) • e₁ - β • e₂, u] := by
    ext i; fin_cases i <;>
      simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_three, nesterovSectorIOMat,
        neg_smul, sub_eq_add_neg]
  simp only [nesterovSectorLmi, MonotoneOperator.kroneckerQuadForm_sub_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix,
    MonotoneOperator.kroneckerQuadForm_transpose_mul_mul, hnext, hcurr, hio,
    kroneckerQuadForm_sectorMatrix]

/-- Equivalence between `(-nesterovSectorLmi P ρ β η lam m L).PosSemidef` and the dissipation
inequality `eq:diss_nest` on any nontrivial real inner product space `H`. -/
theorem nesterov_sector_dissipation_iff_lmi [Nontrivial H]
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) (ρ β η lam m L : ℝ) :
    (-nesterovSectorLmi P ρ β η lam m L).PosSemidef ↔
      ∀ e₁ e₂ u : H,
        MonotoneOperator.kroneckerQuadForm P ![(1 + β) • e₁ - β • e₂ - η • u, e₁] -
            ρ ^ 2 * MonotoneOperator.kroneckerQuadForm P ![e₁, e₂] ≤
          lam * sectorSupplyRate m L ((1 + β) • e₁ - β • e₂) u := by
  exact (kroneckerQuadForm_nonpos_iff_neg_posSemidef (H := H)
    (isSymm_nesterovSectorLmi hP ρ β η lam m L)).symm.trans
    ⟨fun hquad e₁ e₂ u ↦ by
      have h : MonotoneOperator.kroneckerQuadForm (nesterovSectorLmi P ρ β η lam m L)
          ![e₁, e₂, u] ≤ 0 := hquad ![e₁, e₂, u]
      rw [kroneckerQuadForm_nesterovSectorLmi] at h; linarith,
     fun hdiss v ↦ by
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hv]
      change MonotoneOperator.kroneckerQuadForm (nesterovSectorLmi P ρ β η lam m L)
        ![v 0, v 1, v 2] ≤ 0
      rw [kroneckerQuadForm_nesterovSectorLmi]; linarith [hdiss (v 0) (v 1) (v 2)]⟩

/-- Geometric convergence of Nesterov's accelerated method from the sector-bounded SDP certificate
`(-nesterovSectorLmi P ρ β η lam m L).PosSemidef` (`eq:diss_nest`). -/
theorem nesterov_sector_hasGeometricRate {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    {ρ β η lam m L : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (hlmi : (-nesterovSectorLmi P ρ β η lam m L).PosSemidef)
    {g : H → H} {xStar : H}
    (hsec : ∀ z : H, sectorSupplyRate m L (z - xStar) (g z) ≤ 0)
    {x₁ x₂ y u : ℕ → H}
    (htraj : IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
      (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k)) :
    HasGeometricRate ρ
      (fun k ↦ WithLp.toLp 2 (![x₁ k, x₂ k] : Fin 2 → H))
      (WithLp.toLp 2 (![xStar, xStar] : Fin 2 → H)) := by
  have hdyn := (isLTIFeedbackTrajectory_nesterov_dynamics_iff β η g x₁ x₂ y u).mp htraj
  refine hasGeometricRate_of_quadStorage_dissipation hP hρ (S := fun _ ↦ 0) (fun k ↦ ?_)
    (fun _ ↦ le_rfl)
  obtain ⟨hx1, hx2, hy, hu⟩ := hdyn k
  have hquad := kroneckerQuadForm_nonpos_of_neg_posSemidef (H := H) hlmi
    ![x₁ k - xStar, x₂ k - xStar, u k]
  rw [kroneckerQuadForm_nesterovSectorLmi] at hquad
  have e_dyk : (1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) = y k - xStar := by
    rw [hy]; simp only [sub_eq_add_neg, smul_add, add_smul, one_smul, smul_neg]; abel
  have e_x1 : y k - xStar - η • u k = x₁ (k + 1) - xStar := by
    rw [hx1, hy]; abel
  rw [e_dyk, e_x1, hu] at hquad
  rw [ofLp_toLp2_sub, ofLp_toLp2_sub, hx2]
  have hsupply := mul_nonpos_of_nonneg_of_nonpos hlam (hsec (y k))
  linarith

end HilbertSector

end SectorCertificate

/-! ### Slope-Restricted & Smooth Strongly Convex Nesterov Certificates (`eq:diss_nest2/3`) -/

section AugmentedAndSmooth

/-- Linear map `[e₁^k, e₂^k, u^k, u^{k+1}] ↦ [e₁^{k+1}, e₂^{k+1}, e₁^{k+2}]`. -/
def nesterovSlopeNextMat (β η : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
    match i, j with
    | 0, 0 => 1 + β           | 0, 1 => -β             | 0, 2 => -η             | 0, 3 => 0
    | 1, 0 => 1               | 1, 1 => 0              | 1, 2 => 0              | 1, 3 => 0
    | 2, 0 => (1 + β) ^ 2 - β | 2, 1 => -β * (1 + β)   | 2, 2 => -η * (1 + β)   | 2, 3 => -η

/-- Linear map `[e₁^k, e₂^k, u^k, u^{k+1}] ↦ [e₁^k, e₂^k, e₁^{k+1}]`. -/
def nesterovSlopeCurrMat (β η : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
    match i, j with
    | 0, 0 => 1     | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0
    | 1, 0 => 0     | 1, 1 => 1  | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => 1 + β | 2, 1 => -β | 2, 2 => -η | 2, 3 => 0

/-- Row representation of `y^k - xStar` in `[e₁^k, e₂^k, u^k, u^{k+1}]`. -/
def nesterovYkRow (β : ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦
    match j with | 0 => 1 + β | 1 => -β | 2 => 0 | 3 => 0

/-- Row representation of `y^{k+1} - xStar` in `[e₁^k, e₂^k, u^k, u^{k+1}]`. -/
def nesterovYk1Row (β η : ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦
    match j with | 0 => (1 + β) ^ 2 - β | 1 => -β * (1 + β) | 2 => -η * (1 + β) | 3 => 0

/-- Row representation of `u^k` in `[e₁^k, e₂^k, u^k, u^{k+1}]`. -/
def nesterovUkRow : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦ if j = 2 then 1 else 0

/-- Row representation of `u^{k+1}` in `[e₁^k, e₂^k, u^k, u^{k+1}]`. -/
def nesterovUk1Row : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦ if j = 3 then 1 else 0

/-- Symmetric $4 \times 4$ matrix of `slopeSupplyRate m L` composed with `(ra, rb, ru_a, ru_b)`. -/
def slopeSupplyCongruence (m L : ℝ) (ra rb ru_a ru_b : Matrix (Fin 1) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let da := rb - ra
  let dua := ru_b - ru_a
  let mDiff : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i = 0 then da 0 j else dua 0 j
  mDiffᵀ * sectorMatrix m L * mDiff

/-- $4 \times 4$ LMI matrix for the slope-restricted augmented certificate `eq:diss_nest2`. -/
def nesterovSlopeLmi (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ β η lam₁ lam₂ lam₃ m L : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (nesterovSlopeNextMat β η)ᵀ * P * nesterovSlopeNextMat β η -
    (ρ ^ 2) • ((nesterovSlopeCurrMat β η)ᵀ * P * nesterovSlopeCurrMat β η) -
    lam₁ • slopeSupplyCongruence m L (nesterovYkRow β) (nesterovYk1Row β η)
      nesterovUkRow nesterovUk1Row -
    lam₂ • slopeSupplyCongruence m L (nesterovYkRow β) 0 nesterovUkRow 0 -
    lam₃ • slopeSupplyCongruence m L (nesterovYk1Row β η) 0 nesterovUk1Row 0

/-- Helper constructing the symmetric $4 \times 4$ matrix of `smoothStrongConvexSupplyRate m L`
composed with `(ra, rb, ru_a, ru_b)` on `[e₁^k, e₂^k, u^k, u^{k+1}]`. -/
def smoothSupplyCongruence (m L : ℝ) (ra rb ru_a ru_b : Matrix (Fin 1) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let da := rb - ra
  let su := ru_a + ru_b
  (1 / (2 * (L - m))) • slopeSupplyCongruence m L ra rb ru_a ru_b +
    (1 / 4 : ℝ) • (suᵀ * da + daᵀ * su)

private lemma isSymm_smoothSupplyCongruence (m L : ℝ)
    (ra rb ru_a ru_b : Matrix (Fin 1) (Fin 4) ℝ) :
    (smoothSupplyCongruence m L ra rb ru_a ru_b).IsSymm := by
  dsimp only [smoothSupplyCongruence, slopeSupplyCongruence]
  refine ((isSymm_congr_mul _ (isSymm_sectorMatrix m L)).smul _).add (Matrix.IsSymm.smul ?_ _)
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

/-- The six $4 \times 4$ matrices representing `nesterovSmoothSupplyRates` in
`[e₁^k, e₂^k, u^k, u^{k+1}]`. -/
def nesterovSmoothSupplyMat (m L β η : ℝ) : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => smoothSupplyCongruence m L (nesterovYk1Row β η) (nesterovYkRow β)
      nesterovUk1Row nesterovUkRow
  | 1 => smoothSupplyCongruence m L (nesterovYkRow β) (nesterovYk1Row β η)
      nesterovUkRow nesterovUk1Row
  | 2 => smoothSupplyCongruence m L (nesterovYkRow β) 0 nesterovUkRow 0
  | 3 => smoothSupplyCongruence m L 0 (nesterovYkRow β) 0 nesterovUkRow
  | 4 => smoothSupplyCongruence m L (nesterovYk1Row β η) 0 nesterovUk1Row 0
  | 5 => smoothSupplyCongruence m L 0 (nesterovYk1Row β η) 0 nesterovUk1Row

/-- Explicit linear combination `∑ i : Fin 6, c i • nesterovSmoothSupplyMat m L β η i`. -/
def nesterovSmoothSupplySum (m L β η : ℝ) (c : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  c 0 • nesterovSmoothSupplyMat m L β η 0 + c 1 • nesterovSmoothSupplyMat m L β η 1 +
    c 2 • nesterovSmoothSupplyMat m L β η 2 + c 3 • nesterovSmoothSupplyMat m L β η 3 +
    c 4 • nesterovSmoothSupplyMat m L β η 4 + c 5 • nesterovSmoothSupplyMat m L β η 5

private lemma isSymm_nesterovSmoothSupplySum (m L β η : ℝ) (c : Fin 6 → ℝ) :
    (nesterovSmoothSupplySum m L β η c).IsSymm := by
  have h : ∀ i : Fin 6, (nesterovSmoothSupplyMat m L β η i).IsSymm := fun i ↦ by
    fin_cases i <;> exact isSymm_smoothSupplyCongruence _ _ _ _ _ _
  exact ((((((h 0).smul _).add ((h 1).smul _)).add ((h 2).smul _)).add
    ((h 3).smul _)).add ((h 4).smul _)).add ((h 5).smul _)

/-- $4 \times 4$ LMI matrix for `eq:diss_nest3a`. -/
def nesterovSmoothLmiA (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ β η m L : ℝ) (lam : Fin 6 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (nesterovSlopeNextMat β η)ᵀ * P * nesterovSlopeNextMat β η -
    (ρ ^ 2) • ((nesterovSlopeCurrMat β η)ᵀ * P * nesterovSlopeCurrMat β η) -
    nesterovSmoothSupplySum m L β η lam

/-- $4 \times 4$ LMI matrix for `eq:diss_nest3b`. -/
def nesterovSmoothLmiB (P : Matrix (Fin 3) (Fin 3) ℝ) (β η m L : ℝ) (mu : Fin 6 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  -((nesterovSlopeCurrMat β η)ᵀ * P * nesterovSlopeCurrMat β η) -
    nesterovSmoothSupplySum m L β η mu

/-- Semidefinite certificate for Nesterov's accelerated method on $\mathcal{F}_{m, L}$
(`eq:diss_nest3` + `eq:falcon`). -/
structure NesterovSmoothSdpCert (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ β η m L : ℝ)
    (lam mu : Fin 6 → ℝ) : Prop where
  /-- Nonnegative convergence rate parameter `0 ≤ ρ`. -/
  rho_nonneg : 0 ≤ ρ
  /-- Nonnegative multipliers `lam i ≥ 0` for `eq:diss_nest3a`. -/
  lam_nonneg : ∀ i, 0 ≤ lam i
  /-- Nonnegative multipliers `mu i ≥ 0` for `eq:diss_nest3b`. -/
  mu_nonneg : ∀ i, 0 ≤ mu i
  /-- Symmetry of the augmented storage matrix `P`. -/
  isSymm_P : P.IsSymm
  /-- First linear constraint on `lam` (`lam_1 - lam_2 - lam_3 + lam_4 = ρ^2`). -/
  lam_eq₁ : lam 0 - lam 1 - lam 2 + lam 3 = ρ ^ 2
  /-- Second linear constraint on `lam` (`-lam_1 + lam_2 - lam_5 + lam_6 = -1`). -/
  lam_eq₂ : -lam 0 + lam 1 - lam 4 + lam 5 = -1
  /-- First linear constraint on `mu` (`mu_1 - mu_2 - mu_3 + mu_4 = 1`). -/
  mu_eq₁ : mu 0 - mu 1 - mu 2 + mu 3 = 1
  /-- Second linear constraint on `mu` (`-mu_1 + mu_2 - mu_5 + mu_6 = 0`). -/
  mu_eq₂ : -mu 0 + mu 1 - mu 4 + mu 5 = 0
  /-- Matrix inequality `eq:diss_nest3a`. -/
  lmiA_posSemidef : (-nesterovSmoothLmiA P ρ β η m L lam).PosSemidef
  /-- Matrix inequality `eq:diss_nest3b`. -/
  lmiB_posSemidef : (-nesterovSmoothLmiB P β η m L mu).PosSemidef

section HilbertAugmented

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The six asymmetric supply rates $S_{\mathcal{F}}^1, \dots, S_{\mathcal{F}}^6$ (`Fin 6 → ℝ`). -/
def nesterovSmoothSupplyRates (m L : ℝ) (yk yk1 xStar uk uk1 : H) : Fin 6 → ℝ
  | 0 => smoothStrongConvexSupplyRate m L yk1 yk uk1 uk
  | 1 => smoothStrongConvexSupplyRate m L yk yk1 uk uk1
  | 2 => smoothStrongConvexSupplyRate m L yk xStar uk 0
  | 3 => smoothStrongConvexSupplyRate m L xStar yk 0 uk
  | 4 => smoothStrongConvexSupplyRate m L yk1 xStar uk1 0
  | 5 => smoothStrongConvexSupplyRate m L xStar yk1 0 uk1

/-- Potential-difference upper bounds for `nesterovSmoothSupplyRates`. -/
theorem nesterovSmoothSupplyRates_le {m L : ℝ} (hmL : m < L) {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : H} (hgStar : g xStar = 0) (yk yk1 : H) :
    (nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) 0 ≤ f yk - f yk1) ∧
    (nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) 1 ≤ f yk1 - f yk) ∧
    (nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) 2 ≤ f xStar - f yk) ∧
    (nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) 3 ≤ f yk - f xStar) ∧
    (nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) 4 ≤ f xStar - f yk1) ∧
    (nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) 5 ≤ f yk1 - f xStar) :=
  ⟨smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth yk1 yk,
   smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth yk yk1,
   by simpa only [nesterovSmoothSupplyRates, hgStar] using
     smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth yk xStar,
   by simpa only [nesterovSmoothSupplyRates, hgStar] using
     smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth xStar yk,
   by simpa only [nesterovSmoothSupplyRates, hgStar] using
     smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth yk1 xStar,
   by simpa only [nesterovSmoothSupplyRates, hgStar] using
     smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth xStar yk1⟩

/-- Linear multiplier combination identity (`eq:falcon`). -/
theorem nesterov_smooth_supply_linear_comb {m L ρ : ℝ} (hmL : m < L) {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : H} (hgStar : g xStar = 0) {lam mu : Fin 6 → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i) (hmu_nn : ∀ i, 0 ≤ mu i)
    (hlam1 : lam 0 - lam 1 - lam 2 + lam 3 = ρ ^ 2)
    (hlam2 : -lam 0 + lam 1 - lam 4 + lam 5 = -1)
    (hmu1 : mu 0 - mu 1 - mu 2 + mu 3 = 1)
    (hmu2 : -mu 0 + mu 1 - mu 4 + mu 5 = 0)
    (yk yk1 : H) :
    (∑ i : Fin 6, lam i * nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) i ≤
      ρ ^ 2 * (f yk - f xStar) - (f yk1 - f xStar)) ∧
    (∑ i : Fin 6, mu i * nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) i ≤
      f yk - f xStar) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := nesterovSmoothSupplyRates_le hmL hf hsmooth hgStar yk yk1
  have hsum_bound : ∀ c : Fin 6 → ℝ, (∀ i, 0 ≤ c i) →
      ∑ i : Fin 6, c i * nesterovSmoothSupplyRates m L yk yk1 xStar (g yk) (g yk1) i ≤
        (c 0 - c 1 - c 2 + c 3) * (f yk - f xStar) +
          (-c 0 + c 1 - c 4 + c 5) * (f yk1 - f xStar) := by
    intro c hc; rw [Fin.sum_univ_six]
    have _ := mul_le_mul_of_nonneg_left h0 (hc 0); have _ := mul_le_mul_of_nonneg_left h1 (hc 1)
    have _ := mul_le_mul_of_nonneg_left h2 (hc 2); have _ := mul_le_mul_of_nonneg_left h3 (hc 3)
    have _ := mul_le_mul_of_nonneg_left h4 (hc 4); have _ := mul_le_mul_of_nonneg_left h5 (hc 5)
    linarith
  exact ⟨by have hb := hsum_bound lam hlam_nn; rw [hlam1, hlam2] at hb; linarith,
         by have hb := hsum_bound mu hmu_nn; rw [hmu1, hmu2] at hb; linarith⟩

private lemma kroneckerQuadForm_slopeSupplyCongruence (m L : ℝ)
    (ra rb ru_a ru_b : Matrix (Fin 1) (Fin 4) ℝ) (w : Fin 4 → H) :
    MonotoneOperator.kroneckerQuadForm (slopeSupplyCongruence m L ra rb ru_a ru_b) w =
      slopeSupplyRate m L
        (MonotoneOperator.kroneckerAct ra w 0) (MonotoneOperator.kroneckerAct rb w 0)
        (MonotoneOperator.kroneckerAct ru_a w 0) (MonotoneOperator.kroneckerAct ru_b w 0) := by
  set da := rb - ra; set dua := ru_b - ru_a
  set mDiff : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i = 0 then da 0 j else dua 0 j
  have hmDiff : MonotoneOperator.kroneckerAct mDiff w =
      ![MonotoneOperator.kroneckerAct da w 0, MonotoneOperator.kroneckerAct dua w 0] := by
    ext i; fin_cases i <;> simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, mDiff]
  rw [slopeSupplyCongruence, MonotoneOperator.kroneckerQuadForm_transpose_mul_mul, hmDiff,
    kroneckerQuadForm_sectorMatrix, slopeSupplyRate_apply]
  dsimp only [da, dua]
  simp only [MonotoneOperator.kroneckerAct_sub_matrix, Pi.sub_apply]

private lemma kroneckerQuadForm_smoothSupplyCongruence (m L : ℝ)
    (ra rb ru_a ru_b : Matrix (Fin 1) (Fin 4) ℝ) (w : Fin 4 → H) :
    MonotoneOperator.kroneckerQuadForm (smoothSupplyCongruence m L ra rb ru_a ru_b) w =
      smoothStrongConvexSupplyRate m L
        (MonotoneOperator.kroneckerAct ra w 0) (MonotoneOperator.kroneckerAct rb w 0)
        (MonotoneOperator.kroneckerAct ru_a w 0) (MonotoneOperator.kroneckerAct ru_b w 0) := by
  set da := rb - ra; set su := ru_a + ru_b
  have hcross : MonotoneOperator.kroneckerQuadForm (suᵀ * da + daᵀ * su) w =
      2 * ⟪MonotoneOperator.kroneckerAct su w 0, MonotoneOperator.kroneckerAct da w 0⟫_ℝ := by
    rw [MonotoneOperator.kroneckerQuadForm_add_matrix]
    have htr : MonotoneOperator.kroneckerQuadForm (daᵀ * su) w =
        MonotoneOperator.kroneckerQuadForm (suᵀ * da) w := by
      rw [← MonotoneOperator.kroneckerQuadForm_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [htr, MonotoneOperator.kroneckerQuadForm_def]
    simp only [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, Fin.sum_univ_one,
      Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_comm (w 1) (w 0), real_inner_comm (w 2) (w 0),
      real_inner_comm (w 3) (w 0), real_inner_comm (w 2) (w 1),
      real_inner_comm (w 3) (w 1), real_inner_comm (w 3) (w 2)]
    ring
  rw [smoothSupplyCongruence, MonotoneOperator.kroneckerQuadForm_add_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix,
    kroneckerQuadForm_slopeSupplyCongruence, hcross, smoothStrongConvexSupplyRate_apply]
  dsimp only [da, su]
  simp only [MonotoneOperator.kroneckerAct_sub_matrix, MonotoneOperator.kroneckerAct_add_matrix,
    Pi.sub_apply, Pi.add_apply]; ring

private lemma kroneckerAct_nesterovSlope_vec (β η : ℝ) (e₁ e₂ uk uk1 : H) :
    let dyk := (1 + β) • e₁ - β • e₂
    let e1' := dyk - η • uk
    let dyk1 := (1 + β) • e1' - β • e₁
    let e1'' := dyk1 - η • uk1
    MonotoneOperator.kroneckerAct (nesterovSlopeCurrMat β η) ![e₁, e₂, uk, uk1] = ![e₁, e₂, e1'] ∧
    MonotoneOperator.kroneckerAct (nesterovSlopeNextMat β η) ![e₁, e₂, uk, uk1] = ![e1', e₁, e1''] ∧
    MonotoneOperator.kroneckerAct (nesterovYkRow β) ![e₁, e₂, uk, uk1] 0 = dyk ∧
    MonotoneOperator.kroneckerAct (nesterovYk1Row β η) ![e₁, e₂, uk, uk1] 0 = dyk1 ∧
    MonotoneOperator.kroneckerAct nesterovUkRow ![e₁, e₂, uk, uk1] 0 = uk ∧
    MonotoneOperator.kroneckerAct nesterovUk1Row ![e₁, e₂, uk, uk1] 0 = uk1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, nesterovSlopeCurrMat,
        neg_smul, sub_eq_add_neg]
  · ext i; fin_cases i
    · simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, nesterovSlopeNextMat,
        neg_smul, sub_eq_add_neg]
    · simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, nesterovSlopeNextMat]
    · simp only [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, nesterovSlopeNextMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Function.comp_apply, Matrix.vecHead, Matrix.vecTail, Fin.isValue,
        sq, sub_eq_add_neg, mul_smul, add_smul, one_smul, smul_add, smul_neg, neg_mul, neg_smul]
      rw [← mul_smul η β uk, mul_comm η β, mul_smul β η uk]; abel_nf; rfl
  · simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, nesterovYkRow,
      neg_smul, sub_eq_add_neg]
  · simp only [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four, nesterovYk1Row,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Function.comp_apply, Matrix.vecHead, Matrix.vecTail, Fin.isValue,
      sq, sub_eq_add_neg, mul_smul, add_smul, one_smul, zero_smul, smul_add, smul_neg,
      neg_mul, neg_smul]
    rw [← mul_smul η β uk, mul_comm η β, mul_smul β η uk]; abel
  · simp [MonotoneOperator.kroneckerAct_apply, nesterovUkRow]
  · simp [MonotoneOperator.kroneckerAct_apply, nesterovUk1Row]

private lemma nesterov_shifted_traj_steps {β η : ℝ} {g : H → H} {x₁ x₂ y u : ℕ → H}
    (hdyn : ∀ k : ℕ,
      x₁ (k + 1) = (1 + β) • x₁ k - β • x₂ k - η • u k ∧
      x₂ (k + 1) = x₁ k ∧ y k = (1 + β) • x₁ k - β • x₂ k ∧ u k = g (y k))
    (xStar : H) (k : ℕ) :
    ((1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) = y k - xStar) ∧
    ((1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) - η • u k = x₁ (k + 1) - xStar) ∧
    ((1 + β) • ((1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) - η • u k) -
      β • (x₁ k - xStar) = y (k + 1) - xStar) ∧
    ((1 + β) • ((1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) - η • u k) -
      β • (x₁ k - xStar) - η • u (k + 1) = x₁ (k + 2) - xStar) := by
  obtain ⟨hx1, hx2, hy, _⟩ := hdyn k; obtain ⟨hx1', _, hy', _⟩ := hdyn (k + 1)
  have e_dyk : (1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) = y k - xStar := by
    rw [hy]; simp only [sub_eq_add_neg, smul_add, add_smul, one_smul, smul_neg]; abel
  have e_x1 : (1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) - η • u k = x₁ (k + 1) - xStar := by
    rw [e_dyk, hx1, hy]; abel
  have e_dyk1 : (1 + β) • ((1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) - η • u k) -
      β • (x₁ k - xStar) = y (k + 1) - xStar := by
    rw [e_x1, ← hx2, hy']; simp only [sub_eq_add_neg, smul_add, add_smul, one_smul, smul_neg]; abel
  have e_x2 : (1 + β) • ((1 + β) • (x₁ k - xStar) - β • (x₂ k - xStar) - η • u k) -
      β • (x₁ k - xStar) - η • u (k + 1) = x₁ (k + 2) - xStar := by
    rw [e_dyk1, hx1', hy']; abel
  exact ⟨e_dyk, e_x1, e_dyk1, e_x2⟩

/-- `(-nesterovSlopeLmi ...).PosSemidef` implies the augmented dissipation inequality
`eq:diss_nest2` along every Nesterov trajectory. -/
theorem nesterov_slope_dissipation_of_lmi {P : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ β η lam₁ lam₂ lam₃ m L : ℝ}
    (hlmi : (-nesterovSlopeLmi P ρ β η lam₁ lam₂ lam₃ m L).PosSemidef)
    {g : H → H} (xStar : H) {x₁ x₂ y u : ℕ → H}
    (htraj : IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
      (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k)) (k : ℕ) :
    MonotoneOperator.kroneckerQuadForm P
        ![x₁ (k + 1) - xStar, x₂ (k + 1) - xStar, x₁ (k + 2) - xStar] -
      ρ ^ 2 * MonotoneOperator.kroneckerQuadForm P
        ![x₁ k - xStar, x₂ k - xStar, x₁ (k + 1) - xStar] ≤
      lam₁ * slopeSupplyRate m L (y k) (y (k + 1)) (u k) (u (k + 1)) +
        lam₂ * slopeSupplyRate m L (y k) xStar (u k) 0 +
        lam₃ * slopeSupplyRate m L (y (k + 1)) xStar (u (k + 1)) 0 := by
  have hdyn := (isLTIFeedbackTrajectory_nesterov_dynamics_iff β η g x₁ x₂ y u).mp htraj
  have hq := kroneckerQuadForm_nonpos_of_neg_posSemidef (H := H) hlmi
    ![x₁ k - xStar, x₂ k - xStar, u k, u (k + 1)]
  obtain ⟨hc, hn, hyk, hyk1, huk, huk1⟩ :=
    kroneckerAct_nesterovSlope_vec β η (x₁ k - xStar) (x₂ k - xStar) (u k) (u (k + 1))
  obtain ⟨e_dyk, e_x1, e_dyk1, e_x2⟩ := nesterov_shifted_traj_steps hdyn xStar k
  rw [e_x2, e_x1] at hn; rw [e_x1] at hc; rw [e_dyk] at hyk; rw [e_dyk1] at hyk1
  rw [nesterovSlopeLmi, MonotoneOperator.kroneckerQuadForm_sub_matrix,
    MonotoneOperator.kroneckerQuadForm_sub_matrix, MonotoneOperator.kroneckerQuadForm_sub_matrix,
    MonotoneOperator.kroneckerQuadForm_sub_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix,
    MonotoneOperator.kroneckerQuadForm_transpose_mul_mul,
    MonotoneOperator.kroneckerQuadForm_transpose_mul_mul,
    kroneckerQuadForm_slopeSupplyCongruence, kroneckerQuadForm_slopeSupplyCongruence,
    kroneckerQuadForm_slopeSupplyCongruence, hn, hc, hyk, hyk1, huk, huk1] at hq
  simp only [MonotoneOperator.kroneckerAct_zero, Pi.zero_apply, slopeSupplyRate_apply,
    zero_sub, sectorSupplyRate_apply, norm_neg, inner_neg_left, inner_neg_right,
    neg_neg, sub_sub_sub_cancel_right] at hq
  rw [(hdyn k).2.1]
  simp only [slopeSupplyRate_apply, zero_sub, sectorSupplyRate_apply, norm_neg,
    inner_neg_right, ← neg_sub _ xStar, inner_neg_left, neg_neg]
  linarith

/-- Geometric convergence of the augmented Nesterov state `(x₁^k, x₂^k, x₁^{k+1})` from the
slope-restricted dissipation certificate `eq:diss_nest2`. -/
theorem nesterov_slope_hasGeometricRate {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef)
    {ρ β η lam₁ lam₂ lam₃ m L : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlam₃ : 0 ≤ lam₃) (hρ : 0 ≤ ρ)
    {g : H → H} (hg : InSlopeClass m L g) {xStar : H} (hgStar : g xStar = 0)
    {x₁ x₂ y u : ℕ → H}
    (htraj : IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
      (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k))
    (hdiss : ∀ k : ℕ,
      MonotoneOperator.kroneckerQuadForm P
          ![x₁ (k + 1) - xStar, x₂ (k + 1) - xStar, x₁ (k + 2) - xStar] -
        ρ ^ 2 * MonotoneOperator.kroneckerQuadForm P
          ![x₁ k - xStar, x₂ k - xStar, x₁ (k + 1) - xStar] ≤
        lam₁ * slopeSupplyRate m L (y k) (y (k + 1)) (u k) (u (k + 1)) +
          lam₂ * slopeSupplyRate m L (y k) xStar (u k) 0 +
          lam₃ * slopeSupplyRate m L (y (k + 1)) xStar (u (k + 1)) 0) :
    HasGeometricRate ρ
      (fun k ↦ WithLp.toLp 2 (![x₁ k, x₂ k, x₁ (k + 1)] : Fin 3 → H))
      (WithLp.toLp 2 (![xStar, xStar, xStar] : Fin 3 → H)) := by
  have hdyn := (isLTIFeedbackTrajectory_nesterov_dynamics_iff β η g x₁ x₂ y u).mp htraj
  refine hasGeometricRate_of_quadStorage_dissipation hP hρ (S := fun _ ↦ 0) (fun k ↦ ?_)
    (fun _ ↦ le_rfl)
  obtain ⟨_, _, _, hu⟩ := hdyn k; obtain ⟨_, _, _, hu'⟩ := hdyn (k + 1)
  have h1 : slopeSupplyRate m L (y k) (y (k + 1)) (u k) (u (k + 1)) ≤ 0 := by
    rw [hu, hu']; exact hg (y k) (y (k + 1))
  have h2 : slopeSupplyRate m L (y k) xStar (u k) 0 ≤ 0 := by
    rw [hu, ← hgStar]; exact hg (y k) xStar
  have h3 : slopeSupplyRate m L (y (k + 1)) xStar (u (k + 1)) 0 ≤ 0 := by
    rw [hu', ← hgStar]; exact hg (y (k + 1)) xStar
  rw [ofLp_toLp3_sub, ofLp_toLp3_sub]
  have _ := mul_nonpos_of_nonneg_of_nonpos hlam₁ h1
  have _ := mul_nonpos_of_nonneg_of_nonpos hlam₂ h2
  have _ := mul_nonpos_of_nonneg_of_nonpos hlam₃ h3
  linarith [hdiss k]

/-- Lyapunov decay and geometric convergence from `NesterovSmoothSdpCert`. -/
theorem nesterov_smooth_lyapunov_decay {P : Matrix (Fin 3) (Fin 3) ℝ} {ρ β η m L : ℝ}
    {lam mu : Fin 6 → ℝ} (hcert : NesterovSmoothSdpCert P ρ β η m L lam mu)
    (hmL : m < L) {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : H} (hgStar : g xStar = 0) {x₁ x₂ y u : ℕ → H}
    (htraj : IsLTIFeedbackTrajectory (nesterovFeedbackSystem β η) (fun _ z ↦ {g z})
      (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k)) :
    let W : ℕ → ℝ := fun k ↦
      MonotoneOperator.kroneckerQuadForm P
        ![x₁ k - xStar, x₂ k - xStar, x₁ (k + 1) - xStar] + (f (y k) - f xStar)
    (∀ k : ℕ, 0 ≤ W k) ∧
    (∀ k : ℕ, W (k + 1) ≤ ρ ^ 2 * W k) ∧
    (∀ k : ℕ, W k ≤ ρ ^ (2 * k) * W 0) ∧
    ((∃ c₁ > 0, ∀ k : ℕ, c₁ * (‖x₁ k - xStar‖ ^ 2 + ‖x₂ k - xStar‖ ^ 2) ≤ W k) →
      HasGeometricRate ρ
        (fun k ↦ WithLp.toLp 2 (![x₁ k, x₂ k] : Fin 2 → H))
        (WithLp.toLp 2 (![xStar, xStar] : Fin 2 → H))) := by
  intro W
  have hdyn := (isLTIFeedbackTrajectory_nesterov_dynamics_iff β η g x₁ x₂ y u).mp htraj
  have heval : ∀ (c : Fin 6 → ℝ) (k : ℕ),
      MonotoneOperator.kroneckerQuadForm (nesterovSmoothSupplySum m L β η c)
          ![x₁ k - xStar, x₂ k - xStar, u k, u (k + 1)] =
        ∑ i : Fin 6, c i * nesterovSmoothSupplyRates m L (y k) (y (k + 1)) xStar
          (g (y k)) (g (y (k + 1))) i := by
    intro c k
    obtain ⟨_, _, _, hu⟩ := hdyn k; obtain ⟨_, _, _, hu'⟩ := hdyn (k + 1)
    obtain ⟨_, _, hyk, hyk1, huk, huk1⟩ :=
      kroneckerAct_nesterovSlope_vec β η (x₁ k - xStar) (x₂ k - xStar) (u k) (u (k + 1))
    obtain ⟨e_dyk, _, e_dyk1, _⟩ := nesterov_shifted_traj_steps hdyn xStar k
    rw [e_dyk] at hyk; rw [e_dyk1] at hyk1
    have hshift_rate : ∀ a b ua ub : H,
        smoothStrongConvexSupplyRate m L (a - xStar) (b - xStar) ua ub =
          smoothStrongConvexSupplyRate m L a b ua ub := fun a b ua ub ↦ by
      simp only [smoothStrongConvexSupplyRate_apply, slopeSupplyRate_apply,
        sub_sub_sub_cancel_right]
    have h0_star : (0 : H) = xStar - xStar := (sub_self xStar).symm
    rw [nesterovSmoothSupplySum, Fin.sum_univ_six]
    simp only [MonotoneOperator.kroneckerQuadForm_add_matrix,
      MonotoneOperator.kroneckerQuadForm_smul_matrix, nesterovSmoothSupplyMat,
      nesterovSmoothSupplyRates, kroneckerQuadForm_smoothSupplyCongruence]
    rw [hyk, hyk1, huk, huk1]
    simp only [MonotoneOperator.kroneckerAct_zero, Pi.zero_apply, h0_star, hshift_rate, hu, hu']
  have hact_traj : ∀ k : ℕ,
      MonotoneOperator.kroneckerAct (nesterovSlopeCurrMat β η)
        ![x₁ k - xStar, x₂ k - xStar, u k, u (k + 1)] =
          ![x₁ k - xStar, x₂ k - xStar, x₁ (k + 1) - xStar] ∧
      MonotoneOperator.kroneckerAct (nesterovSlopeNextMat β η)
        ![x₁ k - xStar, x₂ k - xStar, u k, u (k + 1)] =
          ![x₁ (k + 1) - xStar, x₂ (k + 1) - xStar, x₁ (k + 2) - xStar] := by
    intro k
    obtain ⟨hc, hn, _, _, _, _⟩ :=
      kroneckerAct_nesterovSlope_vec β η (x₁ k - xStar) (x₂ k - xStar) (u k) (u (k + 1))
    obtain ⟨_, e_x1, _, e_x2⟩ := nesterov_shifted_traj_steps hdyn xStar k
    rw [e_x1] at hc; rw [e_x2, e_x1] at hn; exact ⟨hc, by rw [hn, ← (hdyn k).2.1]⟩
  have hcomb : ∀ k : ℕ,
      (∑ i : Fin 6, lam i * nesterovSmoothSupplyRates m L (y k) (y (k + 1)) xStar
        (g (y k)) (g (y (k + 1))) i ≤ ρ ^ 2 * (f (y k) - f xStar) - (f (y (k + 1)) - f xStar)) ∧
      (∑ i : Fin 6, mu i * nesterovSmoothSupplyRates m L (y k) (y (k + 1)) xStar
        (g (y k)) (g (y (k + 1))) i ≤ f (y k) - f xStar) := fun k ↦
    nesterov_smooth_supply_linear_comb hmL hf hsmooth hgStar hcert.lam_nonneg hcert.mu_nonneg
      hcert.lam_eq₁ hcert.lam_eq₂ hcert.mu_eq₁ hcert.mu_eq₂ (y k) (y (k + 1))
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦ by
    have hq := kroneckerQuadForm_nonpos_of_neg_posSemidef (H := H) hcert.lmiB_posSemidef
      ![x₁ k - xStar, x₂ k - xStar, u k, u (k + 1)]
    rw [nesterovSmoothLmiB, MonotoneOperator.kroneckerQuadForm_sub_matrix,
      MonotoneOperator.kroneckerQuadForm_neg_matrix,
      MonotoneOperator.kroneckerQuadForm_transpose_mul_mul,
      (hact_traj k).1, heval mu k] at hq
    dsimp only [W]; linarith [(hcomb k).2]
  have hW_step : ∀ k : ℕ, W (k + 1) ≤ ρ ^ 2 * W k := fun k ↦ by
    have hq := kroneckerQuadForm_nonpos_of_neg_posSemidef (H := H) hcert.lmiA_posSemidef
      ![x₁ k - xStar, x₂ k - xStar, u k, u (k + 1)]
    rw [nesterovSmoothLmiA, MonotoneOperator.kroneckerQuadForm_sub_matrix,
      MonotoneOperator.kroneckerQuadForm_sub_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix,
      MonotoneOperator.kroneckerQuadForm_transpose_mul_mul,
      MonotoneOperator.kroneckerQuadForm_transpose_mul_mul,
      (hact_traj k).1, (hact_traj k).2, heval lam k] at hq
    dsimp only [W]; linarith [(hcomb k).1]
  have hW_pow : ∀ k : ℕ, W k ≤ ρ ^ (2 * k) * W 0 := fun k ↦ by
    have h := storage_le_pow_mul_of_dissipation (V := W) (ξ := id) (S := fun _ ↦ 0) (sq_nonneg ρ)
      (fun j ↦ by dsimp only [id]; linarith [hW_step j]) (fun _ ↦ le_rfl) k
    rwa [← pow_mul] at h
  refine ⟨hW_nn, hW_step, hW_pow, ?_⟩
  rintro ⟨c₁, hc₁, hlow⟩
  refine hasGeometricRate_of_lyapunov_seq hcert.rho_nonneg hc₁ (hW_nn 0) hW_pow (fun h0 ↦ ?_)
    (fun k ↦ ?_)
  · have hξ0 : WithLp.toLp 2 (![x₁ 0, x₂ 0] : Fin 2 → H) =
        WithLp.toLp 2 (![xStar, xStar] : Fin 2 → H) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hx10 : x₁ 0 = xStar := by simpa using congr_arg (fun z ↦ z 0) hξ0
    have hx20 : x₂ 0 = xStar := by simpa using congr_arg (fun z ↦ z 1) hξ0
    obtain ⟨hx1_0, _, hy_0, hu_0⟩ := hdyn 0
    have hy0_eq : y 0 = xStar := by rw [hy_0, hx10, hx20, add_smul, one_smul]; abel
    have hx1_1 : x₁ 1 = xStar := by
      rw [hx1_0, hx10, hx20, hu_0, hy0_eq, hgStar, smul_zero, sub_zero, add_smul, one_smul]; abel
    have hz : (![xStar - xStar, xStar - xStar, xStar - xStar] : Fin 3 → H) = 0 := by
      ext i; fin_cases i <;> simp
    dsimp only [W]; rw [hx10, hx20, hx1_1, hy0_eq, hz, MonotoneOperator.kroneckerQuadForm_zero_vec]
    ring
  · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa using hlow k

end HilbertAugmented

end AugmentedAndSmooth

/-! ### Closed-Form Analytic Nesterov Certificate & 2D Benchmark Functions -/

section AnalyticAndBenchmarks

/-- Standard Nesterov step size `η = 1 / L`. -/
def nesterovStdEta (L : ℝ) : ℝ := 1 / L

/-- Standard Nesterov momentum `β = (√L - √m) / (√L + √m)`. -/
def nesterovStdBeta (m L : ℝ) : ℝ := (Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m)

/-- Closed-form Nesterov worst-case convergence rate `ρ = √(1 - √(m / L))`. -/
def nesterovStdRho (m L : ℝ) : ℝ := Real.sqrt (1 - Real.sqrt (m / L))

/-- Rank-one column vector `[-√(L/m), 0, 1 + √(L/m)]ᵀ` for the estimate-sequence energy term. -/
def nesterovAnalyticVec1 (m L : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  let r := Real.sqrt (m / L)
  Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦
    match i with | 0 => -(1 / r) | 1 => 0 | 2 => 1 + 1 / r

/-- Rank-one column vector `[-(1 + β), β, 1]ᵀ` for the gradient-step kinetic energy term. -/
def nesterovAnalyticVec2 (m L : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  let β := nesterovStdBeta m L
  Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦
    match i with | 0 => -(1 + β) | 1 => β | 2 => 1

/-- Closed-form augmented storage matrix `P` for standard-tuned Nesterov acceleration. -/
def nesterovAnalyticP (m L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := Real.sqrt (m / L)
  ((1 - r) * (m / 2)) • (nesterovAnalyticVec1 m L * (nesterovAnalyticVec1 m L)ᵀ) -
    (L / 2) • (nesterovAnalyticVec2 m L * (nesterovAnalyticVec2 m L)ᵀ)

/-- Analytic multipliers `lam = (ρ², 0, 0, 0, 1 - ρ², 0)` for `eq:diss_nest3a`. -/
def nesterovAnalyticLam (m L : ℝ) : Fin 6 → ℝ
  | 0 => (nesterovStdRho m L) ^ 2 | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => 1 - (nesterovStdRho m L) ^ 2 | 5 => 0

/-- Analytic multipliers `mu = (0, 0, 0, 1, 0, 0)` for `eq:diss_nest3b`. -/
def nesterovAnalyticMu : Fin 6 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 0

private lemma nesterovStdBeta_eq_sqrt_ratio {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    nesterovStdBeta m L = (1 - Real.sqrt (m / L)) / (1 + Real.sqrt (m / L)) := by
  dsimp only [nesterovStdBeta]
  rw [Real.sqrt_div hm.le]
  have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hden1 : Real.sqrt L + Real.sqrt m ≠ 0 := by positivity
  have hden2 : 1 + Real.sqrt m / Real.sqrt L ≠ 0 := by positivity
  field_simp [hsqL, hden1, hden2]

private lemma dotProduct_mulVec_eq_kroneckerQuadForm {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ (M *ᵥ z) = MonotoneOperator.kroneckerQuadForm M z := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma kroneckerQuadForm_nesterovAnalyticP_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (m L : ℝ) (e₁ e₂ e₁' : H) :
    MonotoneOperator.kroneckerQuadForm (nesterovAnalyticP m L) ![e₁, e₂, e₁'] =
      (1 - Real.sqrt (m / L)) * (m / 2) *
          ‖(1 + 1 / Real.sqrt (m / L)) • e₁' - (1 / Real.sqrt (m / L)) • e₁‖ ^ 2 -
        (L / 2) * ‖e₁' - ((1 + nesterovStdBeta m L) • e₁ - nesterovStdBeta m L • e₂)‖ ^ 2 := by
  have h1 : MonotoneOperator.kroneckerAct (nesterovAnalyticVec1 m L)ᵀ ![e₁, e₂, e₁'] 0 =
      (1 + 1 / Real.sqrt (m / L)) • e₁' - (1 / Real.sqrt (m / L)) • e₁ := by
    simp only [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_three, nesterovAnalyticVec1,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, neg_smul, zero_smul]; abel
  have h2 : MonotoneOperator.kroneckerAct (nesterovAnalyticVec2 m L)ᵀ ![e₁, e₂, e₁'] 0 =
      e₁' - ((1 + nesterovStdBeta m L) • e₁ - nesterovStdBeta m L • e₂) := by
    simp only [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_three, nesterovAnalyticVec2,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, neg_smul, one_smul]; abel
  rw [nesterovAnalyticP, MonotoneOperator.kroneckerQuadForm_sub_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix]
  nth_rw 1 [← Matrix.transpose_transpose (nesterovAnalyticVec1 m L)]
  nth_rw 1 [← Matrix.transpose_transpose (nesterovAnalyticVec2 m L)]
  rw [MonotoneOperator.kroneckerQuadForm_transpose_mul_self,
    MonotoneOperator.kroneckerQuadForm_transpose_mul_self, Fin.sum_univ_one, Fin.sum_univ_one,
    h1, h2]

private lemma nesterov_analytic_poly_nonneg {r u0 u1 u2 : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤
      (1 - r * (1 - r ^ 2) * (1 - r - r ^ 2)) * u0 ^ 2 +
        2 * ((1 - 2 * r - 2 * r ^ 2 + r ^ 3 + r ^ 4) / r) * u0 * u1 +
        2 * (-2 * r + r ^ 3) * u0 * u2 +
        ((1 + 3 * r - 2 * r ^ 3 - r ^ 4) / r ^ 3) * u1 ^ 2 +
        2 * (1 / r) * u1 * u2 +
        (1 + r - r ^ 2) * u2 ^ 2 := by
  set m00 : ℝ := 1 - r * (1 - r ^ 2) * (1 - r - r ^ 2)
  set m01 : ℝ := (1 - 2 * r - 2 * r ^ 2 + r ^ 3 + r ^ 4) / r
  set m02 : ℝ := -2 * r + r ^ 3
  set m11 : ℝ := (1 + 3 * r - 2 * r ^ 3 - r ^ 4) / r ^ 3
  set m12 : ℝ := 1 / r
  set m22 : ℝ := 1 + r - r ^ 2
  have hm00 : 0 < m00 := by
    have hid : m00 = (1 - r) + r ^ 2 * (1 - r ^ 2) + r ^ 3 * (2 - r ^ 2) := by
      dsimp only [m00]; ring
    rw [hid]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have h2r2 : 0 < 2 - r ^ 2 := by nlinarith
    positivity
  have hm02_minor : 0 < m00 * m22 - m02 ^ 2 := by
    have hid : m00 * m22 - m02 ^ 2 =
        (1 - r) * ((1 - 2 * r ^ 2) ^ 2 + r * (1 - r ^ 5)) := by dsimp only [m00, m22, m02]; ring
    rw [hid]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r5 : 0 < 1 - r ^ 5 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num))
    positivity
  have hdet : 0 < m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
      m02 * (m01 * m12 - m11 * m02) := by
    have hid : m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
        m02 * (m01 * m12 - m11 * m02) =
        (1 - r ^ 2) ^ 2 * ((1 - r) ^ 2 * (1 + 3 * r + 2 * r ^ 2) + 2 * r ^ 3) / r ^ 3 := by
      dsimp only [m00, m01, m02, m11, m12, m22]; field_simp [hr0.ne']; ring
    rw [hid]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  have hsos_gen : ∀ a00 a01 a02 a11 a12 a22 : ℝ,
      a00 * (a00 * a22 - a02 ^ 2) *
        (a00 * u0 ^ 2 + 2 * a01 * u0 * u1 + 2 * a02 * u0 * u2 +
          a11 * u1 ^ 2 + 2 * a12 * u1 * u2 + a22 * u2 ^ 2) =
      (a00 * a22 - a02 ^ 2) * (a00 * u0 + a01 * u1 + a02 * u2) ^ 2 +
        ((a00 * a22 - a02 ^ 2) * u2 + (a00 * a12 - a01 * a02) * u1) ^ 2 +
        a00 * (a00 * (a11 * a22 - a12 ^ 2) - a01 * (a01 * a22 - a12 * a02) +
          a02 * (a01 * a12 - a11 * a02)) * u1 ^ 2 := fun _ _ _ _ _ _ ↦ by ring
  have hsos := hsos_gen m00 m01 m02 m11 m12 m22
  have hrhs_nn : 0 ≤
      (m00 * m22 - m02 ^ 2) * (m00 * u0 + m01 * u1 + m02 * u2) ^ 2 +
        ((m00 * m22 - m02 ^ 2) * u2 + (m00 * m12 - m01 * m02) * u1) ^ 2 +
        m00 * (m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
          m02 * (m01 * m12 - m11 * m02)) * u1 ^ 2 := by positivity
  exact nonneg_of_mul_nonneg_right (hsos ▸ hrhs_nn) (by positivity)

/-- Closed-form analytic SDP certificate for standard-tuned Nesterov acceleration (`η = 1 / L`,
`β = (√L - √m) / (√L + √m)`) achieving exact rate `ρ = √(1 - √(m / L))` for all `0 < m < L`. -/
theorem nesterov_standard_tuning_analytic_cert {m L : ℝ} (hm : 0 < m) (hmL : m < L) :
    NesterovSmoothSdpCert (nesterovAnalyticP m L) (nesterovStdRho m L)
      (nesterovStdBeta m L) (nesterovStdEta L) m L
      (nesterovAnalyticLam m L) nesterovAnalyticMu := by
  have hL : 0 < L := hm.trans hmL
  set r : ℝ := Real.sqrt (m / L)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm hL)
  have hr_sq : r ^ 2 = m / L := Real.sq_sqrt (div_pos hm hL).le
  have hr_lt_one : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hm.le hL.le) ((div_lt_one hL).mpr hmL)
  have hL_eq : L = m / r ^ 2 := by rw [hr_sq, div_div_cancel₀ hm.ne']
  have hbeta_eq : nesterovStdBeta m L = (1 - r) / (1 + r) := nesterovStdBeta_eq_sqrt_ratio hm hL
  have hrho_sq : (nesterovStdRho m L) ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr_lt_one.le)
  have hP_symm : (nesterovAnalyticP m L).IsSymm := by
    have h1 : (nesterovAnalyticVec1 m L * (nesterovAnalyticVec1 m L)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h2 : (nesterovAnalyticVec2 m L * (nesterovAnalyticVec2 m L)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (h1.smul _).sub (h2.smul _)
  have hlmiA_symm : (-nesterovSmoothLmiA (nesterovAnalyticP m L) (nesterovStdRho m L)
      (nesterovStdBeta m L) (nesterovStdEta L) m L (nesterovAnalyticLam m L)).IsSymm :=
    (((isSymm_congr_mul _ hP_symm).sub ((isSymm_congr_mul _ hP_symm).smul _)).sub
      (isSymm_nesterovSmoothSupplySum _ _ _ _ _)).neg
  have hlmiB_symm : (-nesterovSmoothLmiB (nesterovAnalyticP m L)
      (nesterovStdBeta m L) (nesterovStdEta L) m L nesterovAnalyticMu).IsSymm :=
    (((isSymm_congr_mul _ hP_symm).neg).sub (isSymm_nesterovSmoothSupplySum _ _ _ _ _)).neg
  refine
    { rho_nonneg := Real.sqrt_nonneg _
      lam_nonneg := fun i ↦ by fin_cases i <;> simp [nesterovAnalyticLam, hrho_sq] <;> linarith
      mu_nonneg := fun i ↦ by fin_cases i <;> simp [nesterovAnalyticMu]
      isSymm_P := hP_symm
      lam_eq₁ := by simp [nesterovAnalyticLam]
      lam_eq₂ := by simp [nesterovAnalyticLam, hrho_sq]
      mu_eq₁ := by simp [nesterovAnalyticMu]
      mu_eq₂ := by simp [nesterovAnalyticMu]
      lmiA_posSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hlmiA_symm fun z ↦ ?_
      lmiB_posSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hlmiB_symm fun z ↦ ?_ }
  · simp only [star_trivial]
    rw [dotProduct_mulVec_eq_kroneckerQuadForm, MonotoneOperator.kroneckerQuadForm_neg_matrix]
    set β := nesterovStdBeta m L; set η := nesterovStdEta L
    set e₁ := z 0; set e₂ := z 1; set uk := z 2; set uk1 := z 3
    set dyk := (1 + β) * e₁ - β * e₂; set x := dyk - η * uk
    set dyk1 := (1 + β) * x - β * e₁; set x2 := dyk1 - η * uk1
    have hz_eq : z = ![e₁, e₂, uk, uk1] := by ext i; fin_cases i <;> rfl
    obtain ⟨hc, hn, hyk, hyk1, huk, huk1⟩ := kroneckerAct_nesterovSlope_vec β η e₁ e₂ uk uk1
    have hsum_z : MonotoneOperator.kroneckerQuadForm
        (nesterovSmoothSupplySum m L β η (nesterovAnalyticLam m L)) z =
        (1 - r) * smoothStrongConvexSupplyRate m L dyk1 dyk uk1 uk +
          r * smoothStrongConvexSupplyRate m L dyk1 0 uk1 0 := by
      rw [hz_eq, nesterovSmoothSupplySum]
      simp only [MonotoneOperator.kroneckerQuadForm_add_matrix,
        MonotoneOperator.kroneckerQuadForm_smul_matrix, nesterovSmoothSupplyMat,
        nesterovAnalyticLam, hrho_sq, kroneckerQuadForm_smoothSupplyCongruence,
        hyk, hyk1, huk, huk1, MonotoneOperator.kroneckerAct_zero, Pi.zero_apply]
      dsimp only [dyk1, dyk, x]; simp only [smul_eq_mul]; ring
    rw [nesterovSmoothLmiA, MonotoneOperator.kroneckerQuadForm_sub_matrix,
      MonotoneOperator.kroneckerQuadForm_sub_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix,
      MonotoneOperator.kroneckerQuadForm_transpose_mul_mul,
      MonotoneOperator.kroneckerQuadForm_transpose_mul_mul, hsum_z, hz_eq, hn, hc, hrho_sq,
      kroneckerQuadForm_nesterovAnalyticP_hilbert, kroneckerQuadForm_nesterovAnalyticP_hilbert]
    have hpoly := nesterov_analytic_poly_nonneg (u0 := uk1 / m) (u1 := dyk1 - x) (u2 := x)
      hr_pos hr_lt_one
    have hscale : 0 < m * r ^ 2 / (2 * (1 - r ^ 2)) := by
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    have hid :
        -((1 - r) * (m / 2) * ‖(1 + 1 / r) • x2 - (1 / r) • x‖ ^ 2 -
            (L / 2) * ‖x2 - ((1 + β) • x - β • e₁)‖ ^ 2 -
          (1 - r) * ((1 - r) * (m / 2) * ‖(1 + 1 / r) • x - (1 / r) • e₁‖ ^ 2 -
            (L / 2) * ‖x - ((1 + β) • e₁ - β • e₂)‖ ^ 2) -
          ((1 - r) * smoothStrongConvexSupplyRate m L dyk1 dyk uk1 uk +
            r * smoothStrongConvexSupplyRate m L dyk1 0 uk1 0)) =
        (m * r ^ 2 / (2 * (1 - r ^ 2))) *
          ((1 - r * (1 - r ^ 2) * (1 - r - r ^ 2)) * (uk1 / m) ^ 2 +
            2 * ((1 - 2 * r - 2 * r ^ 2 + r ^ 3 + r ^ 4) / r) * (uk1 / m) * (dyk1 - x) +
            2 * (-2 * r + r ^ 3) * (uk1 / m) * x +
            ((1 + 3 * r - 2 * r ^ 3 - r ^ 4) / r ^ 3) * (dyk1 - x) ^ 2 +
            2 * (1 / r) * (dyk1 - x) * x +
            (1 + r - r ^ 2) * x ^ 2) := by
      simp only [smoothStrongConvexSupplyRate_apply, slopeSupplyRate_apply, sectorSupplyRate_apply,
        Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have hL_sub : L - m ≠ 0 := (sub_pos.mpr hmL).ne'
      have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt_one).ne'
      have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      have h1pr : 1 + r ≠ 0 := by positivity
      simp only [x2, dyk1, x, dyk, η, nesterovStdEta]; rw [hbeta_eq, hL_eq]
      field_simp [hr_pos.ne', hm.ne', hL_sub, h1r, h1r2, h1pr]; ring
    change 0 ≤ -((1 - r) * (m / 2) * ‖(1 + 1 / r) • x2 - (1 / r) • x‖ ^ 2 -
        (L / 2) * ‖x2 - ((1 + β) • x - β • e₁)‖ ^ 2 -
      (1 - r) * ((1 - r) * (m / 2) * ‖(1 + 1 / r) • x - (1 / r) • e₁‖ ^ 2 -
        (L / 2) * ‖x - ((1 + β) • e₁ - β • e₂)‖ ^ 2) -
      ((1 - r) * smoothStrongConvexSupplyRate m L dyk1 dyk uk1 uk +
        r * smoothStrongConvexSupplyRate m L dyk1 0 uk1 0))
    rw [hid]; exact mul_nonneg hscale.le hpoly
  · simp only [star_trivial]
    rw [dotProduct_mulVec_eq_kroneckerQuadForm, MonotoneOperator.kroneckerQuadForm_neg_matrix]
    set β := nesterovStdBeta m L; set η := nesterovStdEta L
    set e₁ := z 0; set e₂ := z 1; set uk := z 2; set uk1 := z 3
    set dyk := (1 + β) * e₁ - β * e₂; set x := dyk - η * uk
    have hz_eq : z = ![e₁, e₂, uk, uk1] := by ext i; fin_cases i <;> rfl
    obtain ⟨hc, _, hyk, _, huk, _⟩ := kroneckerAct_nesterovSlope_vec β η e₁ e₂ uk uk1
    have hsum_z : MonotoneOperator.kroneckerQuadForm
        (nesterovSmoothSupplySum m L β η nesterovAnalyticMu) z =
        smoothStrongConvexSupplyRate m L 0 dyk 0 uk := by
      rw [hz_eq, nesterovSmoothSupplySum]
      simp only [MonotoneOperator.kroneckerQuadForm_add_matrix,
        MonotoneOperator.kroneckerQuadForm_smul_matrix, nesterovSmoothSupplyMat,
        nesterovAnalyticMu, kroneckerQuadForm_smoothSupplyCongruence, hyk, huk,
        MonotoneOperator.kroneckerAct_zero, Pi.zero_apply]
      dsimp only [dyk]; simp only [smul_eq_mul]; ring
    rw [nesterovSmoothLmiB, MonotoneOperator.kroneckerQuadForm_sub_matrix,
      MonotoneOperator.kroneckerQuadForm_neg_matrix,
      MonotoneOperator.kroneckerQuadForm_transpose_mul_mul, hsum_z, hz_eq, hc,
      kroneckerQuadForm_nesterovAnalyticP_hilbert]
    have hid_tail :
        -(L / 2) * ‖x - ((1 + β) • e₁ - β • e₂)‖ ^ 2 +
          smoothStrongConvexSupplyRate m L 0 dyk 0 uk =
        (m * L / (2 * (L - m))) * x ^ 2 := by
      simp only [smoothStrongConvexSupplyRate_apply, slopeSupplyRate_apply, sectorSupplyRate_apply,
        Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have hL_sub : L - m ≠ 0 := (sub_pos.mpr hmL).ne'
      simp only [x, dyk, η, nesterovStdEta]; field_simp [hL.ne', hL_sub]; ring
    have hid :
        -(-((1 - r) * (m / 2) * ‖(1 + 1 / r) • x - (1 / r) • e₁‖ ^ 2 -
            (L / 2) * ‖x - ((1 + β) • e₁ - β • e₂)‖ ^ 2) -
          smoothStrongConvexSupplyRate m L 0 dyk 0 uk) =
        (1 - r) * (m / 2) * ((1 + 1 / r) * x - (1 / r) * e₁) ^ 2 +
          (m * L / (2 * (L - m))) * x ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hid_tail ⊢
      linarith
    change 0 ≤ -(-((1 - r) * (m / 2) * ‖(1 + 1 / r) • x - (1 / r) • e₁‖ ^ 2 -
        (L / 2) * ‖x - ((1 + β) • e₁ - β • e₂)‖ ^ 2) -
      smoothStrongConvexSupplyRate m L 0 dyk 0 uk)
    rw [hid]
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt_one; have hLm : 0 < L - m := sub_pos.mpr hmL
    positivity

/-- End-to-end geometric convergence with exact rate `ρ = √(1 - √(m / L))` for standard-tuned
Nesterov acceleration on any `m`-strongly convex function with `L`-Lipschitz gradient
(`0 < m < L`). -/
theorem nesterov_standard_tuning_hasGeometricRate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m L : ℝ} (hm : 0 < m) (hmL : m < L) {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : H} (hgStar : g xStar = 0) {x₁ x₂ y u : ℕ → H}
    (htraj : IsLTIFeedbackTrajectory
      (nesterovFeedbackSystem (nesterovStdBeta m L) (nesterovStdEta L))
      (fun _ z ↦ {g z}) (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k)) :
    HasGeometricRate (nesterovStdRho m L)
      (fun k ↦ WithLp.toLp 2 (![x₁ k, x₂ k] : Fin 2 → H))
      (WithLp.toLp 2 (![xStar, xStar] : Fin 2 → H)) := by
  have hL : 0 < L := hm.trans hmL
  have hdec := nesterov_smooth_lyapunov_decay (nesterov_standard_tuning_analytic_cert hm hmL)
    hmL hf hsmooth hgStar htraj
  have hdyn := (isLTIFeedbackTrajectory_nesterov_dynamics_iff _ _ g x₁ x₂ y u).mp htraj
  set r : ℝ := Real.sqrt (m / L)
  have hr_lt_one : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hm.le hL.le) ((div_lt_one hL).mpr hmL)
  set ρ := nesterovStdRho m L
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr hr_lt_one)
  let W : ℕ → ℝ := fun k ↦
    MonotoneOperator.kroneckerQuadForm (nesterovAnalyticP m L)
      ![x₁ k - xStar, x₂ k - xStar, x₁ (k + 1) - xStar] + (f (y k) - f xStar)
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := hdec.1
  have hW_pow : ∀ k : ℕ, W k ≤ ρ ^ (2 * k) * W 0 := hdec.2.2.1
  have hstep : ∀ k : ℕ, ‖x₁ (k + 1) - xStar‖ ^ 2 ≤ (2 / m) * W k := by
    intro k
    obtain ⟨hx1, _, hy, hu⟩ := hdyn k
    have hconv_next := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar)
      (x₁ (k + 1))
    simp only [hgStar, inner_zero_left, add_zero] at hconv_next
    have hy_shift : y k - xStar =
        (1 + nesterovStdBeta m L) • (x₁ k - xStar) - nesterovStdBeta m L • (x₂ k - xStar) := by
      rw [hy]; simp only [sub_eq_add_neg, smul_add, add_smul, one_smul, smul_neg]; abel
    have hstep_diff : (x₁ (k + 1) - xStar) - (y k - xStar) = -((1 / L) • (g (y k))) := by
      rw [hx1, ← hy, hu]; dsimp only [nesterovStdEta]; abel
    have hkin : (L / 2) * ‖(x₁ (k + 1) - xStar) - (y k - xStar)‖ ^ 2 =
        (1 / (2 * L)) * ‖g (y k)‖ ^ 2 := by
      rw [hstep_diff, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le), mul_pow]
      field_simp [hL.ne']
    have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq (y k) (x₁ (k + 1))
    have hdiff_y : x₁ (k + 1) - y k = -((1 / L) • g (y k)) := by
      rw [hx1, ← hy, hu]; dsimp only [nesterovStdEta]; abel
    have hdesc : ⟪g (y k), x₁ (k + 1) - y k⟫_ℝ + (L / 2) * ‖x₁ (k + 1) - y k‖ ^ 2 =
        -(1 / (2 * L)) * ‖g (y k)‖ ^ 2 := by
      rw [hdiff_y, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
        norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le), mul_pow]
      field_simp [hL.ne']; ring
    have hW_ge : (m / 2) * ‖x₁ (k + 1) - xStar‖ ^ 2 ≤ W k := by
      dsimp only [W]; rw [kroneckerQuadForm_nesterovAnalyticP_hilbert, ← hy_shift, hkin]
      have h1r_nn : 0 ≤ (1 - r) * (m / 2) *
          ‖(1 + 1 / r) • (x₁ (k + 1) - xStar) - (1 / r) • (x₁ k - xStar)‖ ^ 2 := by
        have : 0 < 1 - r := sub_pos.mpr hr_lt_one; positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hW_ge (show (0 : ℝ) ≤ 2 / m by positivity)
    have h2 : (2 / m) * ((m / 2) * ‖x₁ (k + 1) - xStar‖ ^ 2) = ‖x₁ (k + 1) - xStar‖ ^ 2 := by
      field_simp [hm.ne']
    linarith
  let ξ : ℕ → PiLp 2 (fun _ : Fin 2 ↦ H) := fun k ↦ WithLp.toLp 2 (![x₁ k, x₂ k] : Fin 2 → H)
  let ξStar : PiLp 2 (fun _ : Fin 2 ↦ H) := WithLp.toLp 2 (![xStar, xStar] : Fin 2 → H)
  by_cases h0 : ‖ξ 0 - ξStar‖ = 0
  · have hξ0 : ξ 0 = ξStar := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hx10 : x₁ 0 = xStar := by simpa [ξ, ξStar] using congr_arg (fun z ↦ z 0) hξ0
    have hx20 : x₂ 0 = xStar := by simpa [ξ, ξStar] using congr_arg (fun z ↦ z 1) hξ0
    have hW0_eq : W 0 = 0 := by
      obtain ⟨hx1_0, _, hy_0, hu_0⟩ := hdyn 0
      have hy0_eq : y 0 = xStar := by rw [hy_0, hx10, hx20, add_smul, one_smul]; abel
      have hx1_1 : x₁ 1 = xStar := by
        rw [hx1_0, hx10, hx20, hu_0, hy0_eq, hgStar, smul_zero, sub_zero, add_smul, one_smul]; abel
      have hz : (![xStar - xStar, xStar - xStar, xStar - xStar] : Fin 3 → H) = 0 := by
        ext i; fin_cases i <;> simp
      dsimp only [W]
      rw [hx10, hx20, hx1_1, hy0_eq, hz, MonotoneOperator.kroneckerQuadForm_zero_vec]
      ring
    refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      have hWk0 : W k ≤ 0 := by have := hW_pow k; rw [hW0_eq, mul_zero] at this; exact this
      have hx1_succ : x₁ (k + 1) = xStar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by
          have h1 := hstep k
          have h2 : (2 / m) * W k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hWk0
          linarith) (sq_nonneg ‖x₁ (k + 1) - xStar‖))))
      have hx2_succ : x₂ (k + 1) = xStar := by
        rw [(hdyn k).2.1]
        cases k with
        | zero => exact hx10
        | succ k' =>
          have hWk'0 : W k' ≤ 0 := by
            have := hW_pow k'; rw [hW0_eq, mul_zero] at this; exact this
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm (by
              have h1 := hstep k'
              have h2 : (2 / m) * W k' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hWk'0
              linarith) (sq_nonneg ‖x₁ (k' + 1) - xStar‖))))
      have hξs : ξ (k + 1) = ξStar := by
        ext i; fin_cases i <;> simp [ξ, ξStar, hx1_succ, hx2_succ]
      change ‖ξ (k + 1) - ξStar‖ ≤ 1 * ρ ^ (k + 1) * ‖ξ 0 - ξStar‖
      rw [hξs, sub_self, norm_zero, h0, mul_zero]
  · have hpos0 : 0 < ‖ξ 0 - ξStar‖ ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    set C0 : ℝ := (W 0 + ‖ξ 0 - ξStar‖ ^ 2) / ‖ξ 0 - ξStar‖ ^ 2
    have hC0_pos : 0 < C0 := div_pos (by linarith [hW_nn 0]) hpos0
    have hW0_le : W 0 ≤ C0 * ‖ξ 0 - ξStar‖ ^ 2 := by
      dsimp only [C0]; rw [div_mul_cancel₀ _ hpos0.ne']; linarith [sq_nonneg ‖ξ 0 - ξStar‖]
    let M1 : ℝ := max 1 ((2 / m) * C0 / ρ ^ 2)
    have hM1_ge1 : 1 ≤ M1 := le_max_left _ _
    have hM1_ge2 : (2 / m) * C0 / ρ ^ 2 ≤ M1 := le_max_right _ _
    have hx1_unif : ∀ k : ℕ, ‖x₁ k - xStar‖ ^ 2 ≤ M1 * (ρ ^ k) ^ 2 * ‖ξ 0 - ξStar‖ ^ 2 := by
      intro k
      cases k with
      | zero =>
        have h0_le : ‖x₁ 0 - xStar‖ ^ 2 ≤ ‖ξ 0 - ξStar‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [ξ, ξStar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; linarith [sq_nonneg ‖x₂ 0 - xStar‖]
        simp only [pow_zero, one_pow, mul_one]; nlinarith [sq_nonneg ‖ξ 0 - ξStar‖]
      | succ k =>
        have h1 : ‖x₁ (k + 1) - xStar‖ ^ 2 ≤ (2 / m) * (ρ ^ (2 * k) * (C0 * ‖ξ 0 - ξStar‖ ^ 2)) :=
          (hstep k).trans (mul_le_mul_of_nonneg_left ((hW_pow k).trans
            (mul_le_mul_of_nonneg_left hW0_le (pow_nonneg hρ_pos.le (2 * k)))) (by positivity))
        have hpow : ρ ^ (2 * k) * ρ ^ 2 = (ρ ^ (k + 1)) ^ 2 := by
          calc ρ ^ (2 * k) * ρ ^ 2 = ρ ^ (2 * (k + 1)) := by rw [mul_add, mul_one, pow_add]
            _ = (ρ ^ (k + 1)) ^ 2 := by rw [mul_comm, pow_mul]
        have h2 : (2 / m) * (ρ ^ (2 * k) * (C0 * ‖ξ 0 - ξStar‖ ^ 2)) =
            ((2 / m) * C0 / ρ ^ 2) * (ρ ^ (k + 1)) ^ 2 * ‖ξ 0 - ξStar‖ ^ 2 := by
          rw [← hpow]; field_simp [(pow_pos hρ_pos 2).ne']
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM1_ge2 (sq_nonneg _)) (sq_nonneg _))
    have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one hM1_ge1
    let K : ℝ := Real.sqrt (M1 * (1 + 1 / ρ ^ 2))
    refine ⟨K, Real.sqrt_pos.mpr (by positivity), fun k ↦ ?_⟩
    have hsq_goal : ‖ξ k - ξStar‖ ^ 2 ≤ (K * ρ ^ k * ‖ξ 0 - ξStar‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [ξ, ξStar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      cases k with
      | zero =>
        have hsum0 : ‖x₁ 0 - xStar‖ ^ 2 + ‖x₂ 0 - xStar‖ ^ 2 = ‖ξ 0 - ξStar‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [ξ, ξStar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
        have h1r : 1 ≤ 1 + 1 / ρ ^ 2 := le_add_of_nonneg_right (by positivity)
        simp only [pow_zero, one_pow, mul_one, hsum0]
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hM1_ge1 h1r)
      | succ k =>
        rw [(hdyn k).2.1]
        have hx1k := hx1_unif (k + 1); have hx1k' := hx1_unif k
        have hpow : (ρ ^ k) ^ 2 = (1 / ρ ^ 2) * (ρ ^ (k + 1)) ^ 2 := by
          calc (ρ ^ k) ^ 2 = (1 / ρ ^ 2) * ((ρ ^ k) ^ 2 * ρ ^ 2) := by
                field_simp [(pow_pos hρ_pos 2).ne']
            _ = (1 / ρ ^ 2) * (ρ ^ (k + 1)) ^ 2 := by
                rw [← pow_mul, ← pow_mul, add_mul, one_mul, pow_add]
        rw [hpow] at hx1k'
        have hid : M1 * (1 + 1 / ρ ^ 2) * (ρ ^ (k + 1)) ^ 2 * ‖ξ 0 - ξStar‖ ^ 2 =
            M1 * (ρ ^ (k + 1)) ^ 2 * ‖ξ 0 - ξStar‖ ^ 2 +
              M1 * ((1 / ρ ^ 2) * (ρ ^ (k + 1)) ^ 2) * ‖ξ 0 - ξStar‖ ^ 2 := by ring
        linarith
    exact le_of_sq_le_sq hsq_goal (by positivity)

/-! ### Two-Dimensional Benchmark Functions (`eq:f1`, `eq:f2`) -/

/-- First 2D strongly convex smooth test function `eq:f1`:
`f₁(x₁, x₂) = (m / 2)(x₁² + x₂²) + (L - m) log(e^{-x₁} + e^{x₁/3 + x₂} + e^{x₁/3 - x₂})`. -/
def nesterovTestFun1 (m L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  m / 2 * (x 0 ^ 2 + x 1 ^ 2) +
    (L - m) * Real.log (Real.exp (-x 0) + Real.exp (x 0 / 3 + x 1) + Real.exp (x 0 / 3 - x 1))

/-- Second 2D strongly convex smooth quadratic test function `eq:f2`:
`f₂(x₁, x₂) = (L / 2) x₁² + (m / 2) x₂²`. -/
def nesterovTestFun2 (m L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  L / 2 * x 0 ^ 2 + m / 2 * x 1 ^ 2

/-- Gradient oracle `∇f₂(x₁, x₂) = (L x₁, m x₂)` of `nesterovTestFun2`. -/
def nesterovTestGrad2 (m L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![L * x 0, m * x 1]

/-- For `0 ≤ m ≤ L`, `nesterovTestGrad2 m L` belongs to `InSmoothStrongConvexClass m L` with
potential `nesterovTestFun2 m L`. -/
theorem nesterovTestFun2_inSmoothStrongConvexClass {m L : ℝ} (hm : 0 ≤ m) (hmL : m ≤ L) :
    InSmoothStrongConvexClass m L (nesterovTestGrad2 m L) := by
  refine ⟨nesterovTestFun2 m L, ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2),
        nesterovTestFun2 m L z - m / 2 * ‖z‖ ^ 2 = (L - m) / 2 * z 0 ^ 2 := by
      intro z
      simp only [nesterovTestFun2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs]; ring
    simp only [hnorm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hLm : 0 ≤ (L - m) / 2 := div_nonneg (sub_nonneg.mpr hmL) zero_le_two
    have hdiff :
        a * ((L - m) / 2 * x 0 ^ 2) + b * ((L - m) / 2 * y 0 ^ 2) -
          (L - m) / 2 * (a * x 0 + b * y 0) ^ 2 =
        ((L - m) / 2) * a * b * (x 0 - y 0) ^ 2 := by
      calc a * ((L - m) / 2 * x 0 ^ 2) + b * ((L - m) / 2 * y 0 ^ 2) -
            (L - m) / 2 * (a * x 0 + b * y 0) ^ 2
          = ((L - m) / 2) * ((a * (1 - a)) * x 0 ^ 2 - 2 * a * b * x 0 * y 0 +
              (b * (1 - b)) * y 0 ^ 2) := by ring
        _ = ((L - m) / 2) * a * b * (x 0 - y 0) ^ 2 := by
            rw [show (1 : ℝ) - a = b by linarith, show (1 : ℝ) - b = a by linarith]; ring
    have hprod : 0 ≤ ((L - m) / 2) * a * b * (x 0 - y 0) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hLm ha) hb) (sq_nonneg _)
    linarith
  · refine ⟨hm.trans hmL, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ L / 2 * z 0 ^ 2)
          ((L * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap) x := by
        refine (HasFDerivAt.comp x (hasFDerivAt_pow 2 : HasFDerivAt (fun t : ℝ ↦ t ^ 2) _ (x 0))
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt |>.const_mul
          (L / 2)).congr_fderiv ?_
        ext v; simp [Nat.cast_ofNat]; ring
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ m / 2 * z 1 ^ 2)
          ((m * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap) x := by
        refine (HasFDerivAt.comp x (hasFDerivAt_pow 2 : HasFDerivAt (fun t : ℝ ↦ t ^ 2) _ (x 1))
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt |>.const_mul
          (m / 2)).congr_fderiv ?_
        ext v; simp [Nat.cast_ofNat]; ring
      refine (h0.add h1).congr_fderiv ?_
      ext v; rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [nesterovTestGrad2, RCLike.inner_apply, conj_trivial]; ring
    · have hL_nn : 0 ≤ L := hm.trans hmL
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mp ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [nesterovTestGrad2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have hid :
          L ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) -
            ((L * x 0 - L * y 0) ^ 2 + (m * x 1 - m * y 1) ^ 2) =
          (L + m) * (L - m) * (x 1 - y 1) ^ 2 := by ring
      have hnonneg : 0 ≤ (L + m) * (L - m) * (x 1 - y 1) ^ 2 :=
        mul_nonneg (mul_nonneg (add_nonneg hL_nn hm) (sub_nonneg.mpr hmL)) (sq_nonneg _)
      linarith

/-- Exact closed-form iterates along the $x_2$-axis (`x 0 = (0, a)`) for standard-tuned Nesterov
updates on `nesterovTestFun2`. -/
theorem nesterovTestFun2_axis_exact_iterate {m L a : ℝ} (hm : 0 < m) (hmL : m < L)
    {x y : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = WithLp.toLp 2 ![0, a])
    (hstep : ∀ k : ℕ,
      y k = x k + nesterovStdBeta m L • (x k - x (k - 1)) ∧
      x (k + 1) = y k - nesterovStdEta L • nesterovTestGrad2 m L (y k)) :
    ∀ k : ℕ,
      x k 0 = 0 ∧
      x k 1 = (1 - Real.sqrt (m / L)) ^ k * (1 + (k : ℝ) * Real.sqrt (m / L)) * a := by
  have hL : 0 < L := hm.trans hmL
  set r : ℝ := Real.sqrt (m / L)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm hL)
  have hr_sq : r ^ 2 = m / L := Real.sq_sqrt (div_pos hm hL).le
  have hbeta_eq : nesterovStdBeta m L = (1 - r) / (1 + r) := nesterovStdBeta_eq_sqrt_ratio hm hL
  have h1pr : 1 + r ≠ 0 := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [hx0]
    | succ k =>
      obtain ⟨hyk, hxk1⟩ := hstep k; obtain ⟨hxk_0, hxk_1⟩ := ih k (Nat.lt_succ_self k)
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul] at hxk_1
        have hy0_0 : y 0 0 = 0 := by simp [hyk, hxk_0]
        have hy0_1 : y 0 1 = a := by simp [hyk, hxk_1]
        refine ⟨by simp [hxk1, hy0_0, nesterovTestGrad2], ?_⟩
        simp only [hxk1, PiLp.sub_apply, PiLp.smul_apply, nesterovTestGrad2,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hy0_1, nesterovStdEta]
        rw [show (1 : ℝ) / L * (m * a) = (m / L) * a by ring, ← hr_sq]; ring
      | succ k' =>
        obtain ⟨hxk'_0, hxk'_1⟩ := ih k' (by omega)
        simp only [Nat.add_sub_cancel] at hyk
        have hyk_0 : y (k' + 1) 0 = 0 := by simp [hyk, hxk_0, hxk'_0]
        have hyk_1 : y (k' + 1) 1 =
            ((1 - r) ^ (k' + 1) / (1 + r)) * (1 + ((k' + 2 : ℕ) : ℝ) * r) * a := by
          simp only [hyk, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            hxk_1, hxk'_1, hbeta_eq]; push_cast; rw [pow_succ]; field_simp [h1pr]; ring
        refine ⟨by simp [hxk1, hyk_0, nesterovTestGrad2], ?_⟩
        simp only [hxk1, PiLp.sub_apply, PiLp.smul_apply, nesterovTestGrad2,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hyk_1, nesterovStdEta]
        rw [show (1 : ℝ) / L * (m * (((1 - r) ^ (k' + 1) / (1 + r)) *
            (1 + ((k' + 2 : ℕ) : ℝ) * r) * a)) =
          (m / L) * (((1 - r) ^ (k' + 1) / (1 + r)) *
            (1 + ((k' + 2 : ℕ) : ℝ) * r) * a) by ring, ← hr_sq, pow_succ]
        field_simp [h1pr]; ring

/-- Exact modal decay `x₁ (k + 1) 1 = (1 - √(m / L)) * x₁ k 1 = (nesterovStdRho m L) ^ 2 * x₁ k 1`
along the $x_2$-axis (`x₁ 0 0 = x₂ 0 0 = 0`) when initialized on the modal ray
`x₁ 0 1 = (1 - √(m / L)) * x₂ 0 1`. -/
theorem nesterovTestFun2_axis_rate {m L : ℝ} (hm : 0 < m) (hmL : m < L)
    {x₁ x₂ y u : ℕ → EuclideanSpace ℝ (Fin 2)}
    (htraj : IsLTIFeedbackTrajectory
      (nesterovFeedbackSystem (nesterovStdBeta m L) (nesterovStdEta L))
      (fun _ z ↦ {nesterovTestGrad2 m L z})
      (fun k ↦ ![x₁ k, x₂ k]) (fun k _ ↦ y k) (fun k _ ↦ u k))
    (haxis1 : x₁ 0 0 = 0) (haxis2 : x₂ 0 0 = 0)
    (hray : x₁ 0 1 = (1 - Real.sqrt (m / L)) * x₂ 0 1) :
    ∀ k : ℕ,
      x₁ k 0 = 0 ∧ x₂ k 0 = 0 ∧
      x₁ (k + 1) 1 = (1 - Real.sqrt (m / L)) * x₁ k 1 ∧
      x₁ (k + 1) 1 = (nesterovStdRho m L) ^ 2 * x₁ k 1 := by
  have hL : 0 < L := hm.trans hmL
  have hdyn := (isLTIFeedbackTrajectory_nesterov_dynamics_iff _ _ (nesterovTestGrad2 m L)
    x₁ x₂ y u).mp htraj
  set r : ℝ := Real.sqrt (m / L)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm hL)
  have hr_sq : r ^ 2 = m / L := Real.sq_sqrt (div_pos hm hL).le
  have hr_lt_one : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hm.le hL.le) ((div_lt_one hL).mpr hmL)
  have hbeta_eq : nesterovStdBeta m L = (1 - r) / (1 + r) := nesterovStdBeta_eq_sqrt_ratio hm hL
  have hrho_sq : (nesterovStdRho m L) ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr_lt_one.le)
  have h1pr : 1 + r ≠ 0 := by positivity
  have hinv : ∀ k : ℕ, x₁ k 0 = 0 ∧ x₂ k 0 = 0 ∧ x₁ k 1 = (1 - r) * x₂ k 1 := by
    intro k; induction k with
    | zero => exact ⟨haxis1, haxis2, hray⟩
    | succ k ih =>
      obtain ⟨hx1k, hx2k, hrayk⟩ := ih
      obtain ⟨hx1_next, hx2_next, hy_k, hu_k⟩ := hdyn k
      refine ⟨by simp [hx1_next, hy_k, hu_k, hx1k, hx2k, nesterovTestGrad2],
              by simp [hx2_next, hx1k], ?_⟩
      simp only [hx1_next, hx2_next, hy_k, hu_k, PiLp.sub_apply, PiLp.smul_apply,
        nesterovTestGrad2, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hrayk,
        nesterovStdEta, hbeta_eq]
      rw [show (1 : ℝ) / L * (m * ((1 + (1 - r) / (1 + r)) * ((1 - r) * x₂ k 1) -
          (1 - r) / (1 + r) * x₂ k 1)) =
        (m / L) * ((1 + (1 - r) / (1 + r)) * ((1 - r) * x₂ k 1) -
          (1 - r) / (1 + r) * x₂ k 1) by ring, ← hr_sq]
      field_simp [h1pr]; ring
  intro k
  obtain ⟨hx1k, hx2k, hrayk⟩ := hinv k; obtain ⟨_, _, hrayk1⟩ := hinv (k + 1)
  rw [(hdyn k).2.1] at hrayk1
  exact ⟨hx1k, hx2k, hrayk1, by rw [hrho_sq]; exact hrayk1⟩

end AnalyticAndBenchmarks

end Papers.arxiv_2205_14264
