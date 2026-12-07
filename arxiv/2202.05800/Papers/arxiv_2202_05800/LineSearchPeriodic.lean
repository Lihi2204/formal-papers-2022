module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05800.DiscreteLyapunov
public import Papers.arxiv_2202_05800.FederatedLS
public import Papers.arxiv_2202_05800.GlobalConvergence

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Armijo Backtracking and Periodic Renewals in Federated Least Squares

Formalization of Armijo backtracking step-size tuning and periodic Hessian-eigenvector renewals
for federated least squares (`arXiv:2202.05800v2`, `section_4.tex`):

1. **Armijo backtracking in federated least squares** (`JMLR/section_4.tex:22–61`, Lemma 4,
   Corollary 5, Remark 6): `fedLSApprox`, `quadCost_sub_smul_precond_eq`,
   `lsArmijoStepCandidate`, `smul_fedAvgMatrix_le_fedLSApprox`,
   `armijoCond_lsArmijoStepCandidate`, `armijoLS_rho_gt_tailEig_counterexample`,
   `div_two_lt_armijoBacktrackingStep_fedLSGlobalApprox`, `armijoCond_cvxGlobalApprox_one`,
   `armijoBacktracking_lsRhoStar_lt_half_counterexample`, `remark6_quadCost_eigenmode`, and
   `armijoBacktrackingStep_cvxGlobalApprox_eq_one`.
2. **SHED-LS with periodic renewals** (`JMLR/section_4.tex:63–102`, Algorithm 3, Lemma 7):
   `periodicRenewalSet`, `lastRenewal_periodicRenewalSet`, `shedLSPeriodicTrajectory`,
   `shedLSPeriodicTransition`, `matrixRightProductLyapunovExp_shedLSPeriodicTransition`,
   `shedLSPeriodicCycleBound`, `scalarProductLyapunovBound_shedLSPeriodic_const_one`,
   `rootConvergenceFactor_shedLSPeriodic_const_one_le`,
   `convergesRLinearlyTo_shedLSPeriodicTrajectory`, `shedLSPeriodicCycleBound_dim_eq_zero`, and
   `witnessFedPair3D_cycleBounds`.

## Source correspondence

* `JMLR/section_4.tex:22–61` (Lemma 4, Eqs. (18)–(21), Corollary 5,
  Remark 6 — `g = ρStar • v_q` giving `p = v_q` and decrease `lsMinEig / 2`):
  Section `ArmijoLeastSquares`.
* `JMLR/section_4.tex:63–102` (Algorithm 3, Eqs. (22)–(25), Lemma 7):
  Section `PeriodicLeastSquares`.

## Formalization Notes

* **`JMLR/section_4.tex:22–52` (Lemma 4 in `arXiv:2202.05800v2`)**: in `section_4.tex:50`, head
  diagonal entries ($k < q_t^{(i)}$) of
  $\hat{\boldsymbol{\Lambda}}_t^{(i)} - \eta_t \boldsymbol{\Lambda}_t^{(i)}$ equal
  $(1 - \eta_t)\lambda_k^{(i)}$, nonnegative iff $\eta_t \le 1$. When
  $\rho_t^{(i)} \le \lambda_{q_t^{(i)}+1}^{(i)}$, Eq. (19) gives $\eta_t \le 1$
  (`armijoCond_lsArmijoStepCandidate`); for $\rho_t^{(i)} > \lambda_{q_t^{(i)}+1}^{(i)}$ with
  $q_t^{(i)} \ge 1$, Eq. (19) gives $\eta_t > 1$ and can fail Armijo for all
  $\alpha \in (0, 1/2)$ (`armijoLS_rho_gt_tailEig_counterexample`). Adding $\eta_t \le 1$ when
  $q_t^{(i)} \ge 1$ restores the general Loewner bound (`smul_fedAvgMatrix_le_fedLSApprox`).
* **`JMLR/section_4.tex:53–58` (Corollary 5, Part 1 in `arXiv:2202.05800v2`)**:
  for $\rho_t^{(i)} = \rho_t^{(i)*}$, every $\eta \in (0, 1/2]$ satisfies Armijo
  (`armijoCond_fedLSGlobalApprox_of_le_half`), and Algorithm 3 / backtracking returns
  $\bar{\eta}_t \ge 1/2$ whenever $1/2 = \beta^m$
  (`half_le_armijoBacktrackingStep_fedLSGlobalApprox_of_pow`). For arbitrary $\beta \in (0, 1)$,
  the grid $\{\beta^k\}_{k \ge 0}$ can skip past $1/2$ (`9/25 < 1/2` at $\beta = 3/5$,
  `armijoBacktracking_lsRhoStar_lt_half_counterexample`), while $\bar{\eta}_t > \beta / 2$ holds
  universally (`div_two_lt_armijoBacktrackingStep_fedLSGlobalApprox`).
* **`JMLR/section_4.tex:65–70, 94` (Algorithm 3 `periodicRenewalSet`)**: in 0-indexed `ℕ`,
  `periodicRenewalSet T = {t : ℕ | t % T = 0}` places renewals at `0, T, 2T, ...` so that every
  block has exact length `T` and `c_{k + T} = c_k` holds for all `k : ℕ` (matching
  `section_4.tex:94`), whereas `section_4.tex:68` writes `1, T, 2T, ...` in 1-indexed notation.
-/

public section

namespace Papers.arxiv_2202_05800

open Filter InnerProductSpace Matrix Optimization
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### Section 4.1: Armijo Backtracking in Federated Least Squares -/

section ArmijoLeastSquares

/-- Global federated least-squares preconditioner for arbitrary tail parameters `ρ`. -/
@[expose]
noncomputable def fedLSApprox {M n : ℕ} (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (ρ : Fin M → ℝ) (q : Fin M → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fedAvgMatrix (fun i ↦ spectralTruncApprox (H i) (hH i) (ρ i) (q i))

/-- Definitional expansion of `fedLSApprox`. -/
theorem fedLSApprox_def {M n : ℕ} (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (ρ : Fin M → ℝ) (q : Fin M → ℕ) : fedLSApprox H hH ρ q =
      fedAvgMatrix (fun i ↦ spectralTruncApprox (H i) (hH i) (ρ i) (q i)) := rfl

/-- `fedLSApprox H hH ρ q` is positive definite whenever `[NeZero M]` and `∀ i, 0 < ρ i`. -/
theorem fedLSApprox_posDef {M n : ℕ} [NeZero M] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) {ρ : Fin M → ℝ} (hρ : ∀ i, 0 < ρ i) (q : Fin M → ℕ) :
    (fedLSApprox H hH ρ q).PosDef :=
  fedAvgMatrix_posDef fun i ↦ spectralTruncApprox_posDef (H i) (hH i) (hρ i) (q i)

/-- Specializing `fedLSApprox` to `ρ_i = lsRhoStar` recovers `fedLSGlobalApprox`. -/
theorem fedLSApprox_lsRhoStar_eq_fedLSGlobalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    fedLSApprox H hH (fun i ↦ lsRhoStar (H i) (hH i) (q i)) q = fedLSGlobalApprox H hH q := rfl

/-- Specializing `fedLSApprox` to `ρ_i = cvxTailRho` recovers `cvxGlobalApprox`. -/
theorem fedLSApprox_cvxTailRho_eq_cvxGlobalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    fedLSApprox H hH (fun i ↦ cvxTailRho (H i) (hH i) (q i)) q = cvxGlobalApprox H hH q := rfl

/-- Exact quadratic Taylor identity along a line step `θ - η • p` for symmetric `Hbar`. -/
theorem quadCost_sub_smul_eq {n : ℕ} {Hbar : Matrix (Fin n) (Fin n) ℝ} (hHbar : Hbar.IsSymm)
    (θ θStar p : EuclideanSpace ℝ (Fin n)) (fStar η : ℝ) :
    quadCost Hbar θStar fStar (θ - η • p) = quadCost Hbar θStar fStar θ +
      (1 / 2 : ℝ) * η ^ 2 * (p.ofLp ⬝ᵥ (Hbar *ᵥ p.ofLp)) -
        η * ⟪p, gradient (quadCost Hbar θStar fStar) θ⟫_ℝ := by
  let d := (θ - θStar).ofLp
  have hsub : (θ - η • p - θStar).ofLp = d - η • p.ofLp := by
    simp only [d, WithLp.ofLp_sub, WithLp.ofLp_smul]; abel
  have hcross : d ⬝ᵥ (Hbar *ᵥ p.ofLp) = p.ofLp ⬝ᵥ (Hbar *ᵥ d) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hHbar.eq, dotProduct_comm]
  have hinner : ⟪p, gradient (quadCost Hbar θStar fStar) θ⟫_ℝ = p.ofLp ⬝ᵥ (Hbar *ᵥ d) := by
    rw [gradient_quadCost hHbar θStar fStar θ, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
  rw [quadCost_def, quadCost_def, hsub, hinner]
  simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
  ring

/-- For positive-definite `Hhat` and `p = WithLp.toLp 2 (Hhat⁻¹ *ᵥ g.ofLp)`, `⟪p, g⟫_ℝ` equals
`p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp)`. -/
theorem inner_precond_eq_dotProduct_mulVec {n : ℕ} {Hhat : Matrix (Fin n) (Fin n) ℝ}
    (hHhat : Hhat.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ g.ofLp)
    ⟪p, g⟫_ℝ = p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) := by
  intro p
  have hdet : IsUnit Hhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hHhat.isUnit
  have hHp : Hhat *ᵥ p.ofLp = g.ofLp := by
    dsimp only [p]
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hHp, dotProduct_comm]

/-- Exact preconditioned quadratic line-step identity via `Hhat - (η / 2) • Hbar`. -/
theorem quadCost_sub_smul_precond_eq {n : ℕ} {Hbar Hhat : Matrix (Fin n) (Fin n) ℝ}
    (hHbar : Hbar.IsSymm) (hHhat : Hhat.PosDef)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar η : ℝ) :
    let g := gradient (quadCost Hbar θStar fStar) θ
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ g.ofLp)
    quadCost Hbar θStar fStar (θ - η • p) =
      quadCost Hbar θStar fStar θ - η * (p.ofLp ⬝ᵥ ((Hhat - (η / 2) • Hbar) *ᵥ p.ofLp)) := by
  intro g p
  rw [quadCost_sub_smul_eq hHbar θ θStar p fStar η,
    show ⟪p, gradient (quadCost Hbar θStar fStar) θ⟫_ℝ = p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) from
      inner_precond_eq_dotProduct_mulVec hHhat g]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- Equivalence between `(1 / 2) • Hhat ≤ Hhat - (η / 2) • Hbar` and `η • Hbar ≤ Hhat`. -/
theorem half_smul_le_sub_half_smul_iff {n : ℕ}
    (Hbar Hhat : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    (1 / 2 : ℝ) • Hhat ≤ Hhat - (η / 2) • Hbar ↔ η • Hbar ≤ Hhat := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : Hhat - (η / 2) • Hbar - (1 / 2 : ℝ) • Hhat =
      (1 / 2 : ℝ) • (Hhat - η • Hbar) := by ext i j; simp [Matrix.sub_apply]; ring
  rw [hsub]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by norm_num)⟩
  have h2 := h.smul (by norm_num : (0 : ℝ) ≤ 2)
  rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2

/-- Sufficient Loewner condition for `armijoCond` on `quadCost`: if `0 ≤ η`, `α ≤ 1 / 2`,
`Hbar.IsSymm`, `Hhat.PosDef`, and `η • Hbar ≤ Hhat`, then `armijoCond` holds at step `η`. -/
theorem armijoCond_quadCost_of_smul_le {n : ℕ} {Hbar Hhat : Matrix (Fin n) (Fin n) ℝ}
    (hHbar : Hbar.IsSymm) (hHhat : Hhat.PosDef) (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {α η : ℝ} (hη : 0 ≤ η) (hα : α ≤ 1 / 2) (hloew : η • Hbar ≤ Hhat) :
    let g := gradient (quadCost Hbar θStar fStar) θ
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ g.ofLp)
    armijoCond (quadCost Hbar θStar fStar) θ p g α η := by
  intro g p
  have hhalf := (half_smul_le_sub_half_smul_iff Hbar Hhat η).mpr hloew
  have hquad : (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp)) ≤
      p.ofLp ⬝ᵥ ((Hhat - (η / 2) • Hbar) *ᵥ p.ofLp) := by
    have hnn := (Matrix.le_iff.mp hhalf).dotProduct_mulVec_nonneg p.ofLp
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hnn
  have hpg_eq : ⟪p, g⟫_ℝ = p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) :=
    inner_precond_eq_dotProduct_mulVec hHhat g
  have hpg_nn : 0 ≤ ⟪p, g⟫_ℝ := by
    rw [hpg_eq]; simpa only [star_trivial] using hHhat.posSemidef.dotProduct_mulVec_nonneg p.ofLp
  have h1 : α * η * ⟪p, g⟫_ℝ ≤ (1 / 2 : ℝ) * η * ⟪p, g⟫_ℝ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hη) hpg_nn
  have h2 : (1 / 2 : ℝ) * η * ⟪p, g⟫_ℝ ≤ η * (p.ofLp ⬝ᵥ ((Hhat - (η / 2) • Hbar) *ᵥ p.ofLp)) := by
    rw [hpg_eq, show (1 / 2 : ℝ) * η * (p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp)) =
      η * ((1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp))) by ring]
    exact mul_le_mul_of_nonneg_left hquad hη
  rw [armijoCond_iff]
  change quadCost Hbar θStar fStar (θ - η • p) ≤ quadCost Hbar θStar fStar θ - α * η * ⟪p, g⟫_ℝ
  rw [quadCost_sub_smul_precond_eq hHbar hHhat θ θStar fStar η]
  change quadCost Hbar θStar fStar θ - η * (p.ofLp ⬝ᵥ ((Hhat - (η / 2) • Hbar) *ᵥ p.ofLp)) ≤ _
  linarith

/-- Candidate federated least-squares step size $\min_i \rho_i / \lambda_{q_i+1}^{(i)}$. -/
@[expose]
noncomputable def lsArmijoStepCandidate {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (ρ : Fin M → ℝ) (q : Fin M → ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ρ i / lsTailEig (H i) (hH i) (q i))

/-- Definitional expansion of `lsArmijoStepCandidate`. -/
theorem lsArmijoStepCandidate_def {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (ρ : Fin M → ℝ) (q : Fin M → ℕ) : lsArmijoStepCandidate H hH ρ q =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ρ i / lsTailEig (H i) (hH i) (q i)) := rfl

/-- `lsArmijoStepCandidate` is bounded above by each agent's ratio `ρ i / lsTailEig`. -/
theorem lsArmijoStepCandidate_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (ρ : Fin M → ℝ) (q : Fin M → ℕ) (i : Fin M) :
    lsArmijoStepCandidate H hH ρ q ≤ ρ i / lsTailEig (H i) (hH i) (q i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `lsArmijoStepCandidate` is strictly positive whenever `∀ i, 0 < ρ i`. -/
theorem lsArmijoStepCandidate_pos {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {ρ : Fin M → ℝ} (hρ : ∀ i, 0 < ρ i) (q : Fin M → ℕ) : 0 < lsArmijoStepCandidate H hH ρ q :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    div_pos (hρ i) (lsTailEig_pos (H i) (hH i) (q i))

/-- Sharp local Loewner bound `η • H ≤ spectralTruncApprox H hH ρ q` under head/tail bounds. -/
theorem smul_le_spectralTruncApprox_of_step {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (hhead : 1 ≤ q → η ≤ 1) (htail : q < n → η ≤ ρ / lsTailEig H hH q) :
    η • H ≤ spectralTruncApprox H hH ρ q := by
  have hspec : H = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      hH.isHermitian.eigenvectorUnitary (Matrix.diagonal hH.isHermitian.eigenvalues) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hH.isHermitian.spectral_theorem
  rw [spectralTruncApprox_def]; conv_lhs => rw [hspec, ← map_smul]
  rw [Matrix.le_iff, ← map_sub, Unitary.conjStarAlgAut_apply,
    (Unitary.isUnit_coe).posSemidef_star_right_conjugate_iff]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hdiag : (Matrix.diagonal fun j ↦
        if (e.symm j : ℕ) < q then hH.isHermitian.eigenvalues j else ρ) -
        η • Matrix.diagonal hH.isHermitian.eigenvalues = Matrix.diagonal fun j ↦
        (if (e.symm j : ℕ) < q then hH.isHermitian.eigenvalues j else ρ) -
          η * hH.isHermitian.eigenvalues j := by
    ext i j; by_cases hij : i = j <;> simp [e, hij]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]; intro j; rw [sub_nonneg]
  by_cases hj : (e.symm j : ℕ) < q
  · simp only [hj, ↓reduceIte]
    exact mul_le_of_le_one_left (hH.eigenvalues_pos j).le (hhead (by omega))
  · simp only [hj, ↓reduceIte]
    have hqn : q < n := lt_of_le_of_lt (Nat.le_of_not_lt hj) (by simpa using (e.symm j).isLt)
    have heig_le : hH.isHermitian.eigenvalues j ≤ lsTailEig H hH q := by
      rw [← Equiv.apply_symm_apply e j, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
      exact eigenvalues₀_le_lsTailEig H hH (Nat.le_of_not_lt hj)
    exact (mul_le_mul_of_nonneg_left heig_le hη).trans
      ((le_div_iff₀ (lsTailEig_pos H hH q)).mp (htail hqn))

/-- Sharp federated Loewner dominance `η • fedAvgMatrix H ≤ fedLSApprox H hH ρ q`. -/
theorem smul_fedAvgMatrix_le_fedLSApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (ρ : Fin M → ℝ) (q : Fin M → ℕ) {η : ℝ} (hη : 0 ≤ η) (hhead : ∀ i, 1 ≤ q i → η ≤ 1)
    (htail : ∀ i, q i < n → η ≤ ρ i / lsTailEig (H i) (hH i) (q i)) :
    η • fedAvgMatrix H ≤ fedLSApprox H hH ρ q := by
  rw [fedLSApprox_def, fedAvgMatrix_def, fedAvgMatrix_def, smul_comm η, Finset.smul_sum,
    Matrix.le_iff, ← smul_sub, ← Finset.sum_sub_distrib]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun i _ ↦ Matrix.le_iff.mp
      (smul_le_spectralTruncApprox_of_step (H i) (hH i) (ρ i) (q i) hη (hhead i) (htail i))

/-- Federated least-squares Armijo guarantee under the sharp head-and-tail step bounds. -/
theorem armijoCond_fedLSApprox_of_step {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {ρ : Fin M → ℝ} (hρ : ∀ i, 0 < ρ i) (q : Fin M → ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) {α η : ℝ} (hη : 0 ≤ η) (hα : α ≤ 1 / 2)
    (hhead : ∀ i, 1 ≤ q i → η ≤ 1)
    (htail : ∀ i, q i < n → η ≤ ρ i / lsTailEig (H i) (hH i) (q i)) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSApprox H hH ρ q)⁻¹ *ᵥ g.ofLp)
    armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α η :=
  armijoCond_quadCost_of_smul_le
    (Matrix.isHermitian_iff_isSymm.mp (fedAvgMatrix_posDef hH).isHermitian)
    (fedLSApprox_posDef H hH hρ q) θ θStar fStar hη hα
    (smul_fedAvgMatrix_le_fedLSApprox H hH ρ q hη hhead htail)

private lemma lsArmijoStepCandidate_le_one {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {ρ : Fin M → ℝ} {q : Fin M → ℕ} (hρ_le : ∀ i, ρ i ≤ lsTailEig (H i) (hH i) (q i)) :
    lsArmijoStepCandidate H hH ρ q ≤ 1 :=
  (lsArmijoStepCandidate_le H hH ρ q ⟨0, NeZero.pos M⟩).trans
    ((div_le_one (lsTailEig_pos _ _ _)).mpr (hρ_le ⟨0, NeZero.pos M⟩))

/-- When `0 < ρ i ≤ lsTailEig`, every `0 ≤ η ≤ lsArmijoStepCandidate` satisfies `armijoCond`. -/
theorem armijoCond_of_le_lsArmijoStepCandidate {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {ρ : Fin M → ℝ} (hρ_pos : ∀ i, 0 < ρ i) {q : Fin M → ℕ}
    (hρ_le : ∀ i, ρ i ≤ lsTailEig (H i) (hH i) (q i)) (θ θStar : EuclideanSpace ℝ (Fin n))
    (fStar : ℝ) {α η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ lsArmijoStepCandidate H hH ρ q)
    (hα : α ≤ 1 / 2) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSApprox H hH ρ q)⁻¹ *ᵥ g.ofLp)
    armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α η :=
  armijoCond_fedLSApprox_of_step H hH hρ_pos q θ θStar fStar hη₀ hα
    (fun _ _ ↦ hη₁.trans (lsArmijoStepCandidate_le_one H hH hρ_le))
    (fun i _ ↦ hη₁.trans (lsArmijoStepCandidate_le H hH ρ q i))

/-- When `0 < ρ i ≤ lsTailEig`, `lsArmijoStepCandidate H hH ρ q` satisfies `armijoCond`. -/
theorem armijoCond_lsArmijoStepCandidate {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {ρ : Fin M → ℝ} (hρ_pos : ∀ i, 0 < ρ i) {q : Fin M → ℕ}
    (hρ_le : ∀ i, ρ i ≤ lsTailEig (H i) (hH i) (q i))
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) {α : ℝ} (hα : α ≤ 1 / 2) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSApprox H hH ρ q)⁻¹ *ᵥ g.ofLp)
    armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α
      (lsArmijoStepCandidate H hH ρ q) :=
  armijoCond_of_le_lsArmijoStepCandidate H hH hρ_pos hρ_le θ θStar fStar
    (lsArmijoStepCandidate_pos H hH hρ_pos q).le le_rfl hα

private lemma eigenmode_quadCost_precond {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) (k : Fin (Fintype.card (Fin n))) (s : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let vk : EuclideanSpace ℝ (Fin n) := hH.isHermitian.eigenvectorBasis (e k)
    let lam := hH.isHermitian.eigenvalues₀ k; let dk := if (k : ℕ) < q then lam else ρ
    let θ := θStar + s • vk; let g := gradient (quadCost H θStar fStar) θ
    let p := WithLp.toLp 2 ((spectralTruncApprox H hH ρ q)⁻¹ *ᵥ g.ofLp)
    g = (s * lam) • vk ∧ p = (s * lam / dk) • vk ∧ ⟪p, g⟫_ℝ = (s * lam) ^ 2 / dk ∧
      ∀ η : ℝ, quadCost H θStar fStar (θ - η • p) = quadCost H θStar fStar θ +
        (1 / 2 : ℝ) * η ^ 2 * lam * (s * lam / dk) ^ 2 - η * ((s * lam) ^ 2 / dk) := by
  intro e vk lam dk θ g p
  have hsym : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  have hnorm : ‖vk‖ = 1 := hH.isHermitian.eigenvectorBasis.norm_eq_one (e k)
  have hvk_inner : ⟪vk, vk⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hvk_dot : vk.ofLp ⬝ᵥ vk.ofLp = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hvk_inner
  have hH_vk : H *ᵥ vk.ofLp = lam • vk.ofLp := by
    have hm := hH.isHermitian.mulVec_eigenvectorBasis (e k)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hm
  have hdk_pos : 0 < dk := by
    dsimp only [dk]; split_ifs
    · dsimp only [lam]; rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
      exact hH.eigenvalues_pos (e k)
    · exact hρ
  have hg_eq : g = (s * lam) • vk := by
    dsimp only [g, θ]
    rw [gradient_quadCost hsym θStar fStar (θStar + s • vk), add_sub_cancel_left]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, Matrix.mulVec_smul, hH_vk, smul_smul,
      WithLp.ofLp_smul]
  have hp_eq : p = (s * lam / dk) • vk := by
    let Hhat := spectralTruncApprox H hH ρ q
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (spectralTruncApprox_posDef H hH hρ q).isUnit
    have hmul : Hhat *ᵥ ((s * lam / dk) • vk.ofLp) = g.ofLp := by
      rw [hg_eq, WithLp.ofLp_smul, Matrix.mulVec_smul,
        spectralTruncApprox_mulVec_eigenvector H hH ρ q k, smul_smul,
        div_mul_cancel₀ _ hdk_pos.ne']
    apply WithLp.ofLp_injective 2; dsimp only [p]
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hpg_eq : ⟪p, g⟫_ℝ = (s * lam) ^ 2 / dk := by
    rw [hp_eq, hg_eq, real_inner_smul_left, real_inner_smul_right, hvk_inner, mul_one]; ring
  refine ⟨hg_eq, hp_eq, hpg_eq, fun η ↦ ?_⟩
  rw [quadCost_sub_smul_eq hsym θ θStar p fStar η]
  change quadCost H θStar fStar θ + (1 / 2 : ℝ) * η ^ 2 * (p.ofLp ⬝ᵥ (H *ᵥ p.ofLp)) -
      η * ⟪p, g⟫_ℝ = _
  rw [hpg_eq, hp_eq, WithLp.ofLp_smul, Matrix.mulVec_smul, hH_vk, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, hvk_dot, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private lemma fedAvgMatrix_fin_one {n : ℕ} (A : Fin 1 → Matrix (Fin n) (Fin n) ℝ) :
    fedAvgMatrix A = A 0 := by
  have heq : A = fun _ : Fin 1 ↦ A 0 := funext fun i ↦ by fin_cases i; rfl
  conv_lhs => rw [heq]; exact fedAvgMatrix_const (A 0)

/-- Counterexample on `M = 1, n = 2` with non-diagonal SPD `H = ![witnessMat2D]`, `q = ![1]`, and
`ρ = ![3]` (`0 < ρ 0`, `ρ 0 > lsTailEig = 1`, `lsArmijoStepCandidate = 3`): along the top
eigenvector, `lsArmijoStepCandidate` fails `armijoCond` for every `α ∈ (0, 1 / 2)`. -/
theorem armijoLS_rho_gt_tailEig_counterexample
    (θStar : EuclideanSpace ℝ (Fin 2)) (fStar : ℝ) :
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![witnessMat2D]
    let hH : ∀ i : Fin 1, (H i).PosDef := fun i ↦ by fin_cases i; exact witnessMat2D_posDef
    let ρ : Fin 1 → ℝ := ![3]; let q : Fin 1 → ℕ := ![1]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      witnessMat2D_posDef.isHermitian.eigenvectorBasis (e ⟨0, by simp⟩)
    let θ := θStar + (1 : ℝ) • v₀; let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSApprox H hH ρ q)⁻¹ *ᵥ g.ofLp)
    (∀ i, 0 < ρ i) ∧ H 0 0 1 ≠ 0 ∧ lsArmijoStepCandidate H hH ρ q = 3 ∧
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        ¬ armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α
            (lsArmijoStepCandidate H hH ρ q) := by
  intro H hH ρ q e v₀ θ g p
  have hHbar : fedAvgMatrix H = witnessMat2D := fedAvgMatrix_fin_one H
  have hHhat : fedLSApprox H hH ρ q = spectralTruncApprox witnessMat2D witnessMat2D_posDef 3 1 :=
    fedAvgMatrix_fin_one _
  have htail0 : lsTailEig witnessMat2D witnessMat2D_posDef 1 = 1 := by
    rw [lsTailEig_of_le _ _ le_rfl, lsMinEig_def]; exact witnessMat2D_eigenvalues₀_one
  have hcand : lsArmijoStepCandidate H hH ρ q = 3 := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
    simp only [lsArmijoStepCandidate_def, huniv, Finset.inf'_singleton]
    change (3 : ℝ) / lsTailEig witnessMat2D witnessMat2D_posDef 1 = 3; rw [htail0]; norm_num
  refine ⟨fun i ↦ by fin_cases i; norm_num [ρ], witnessMat2D_offDiag_ne_zero, hcand,
    fun α hα₀ _ harm ↦ ?_⟩
  obtain ⟨_, _, hpg, hcost⟩ := eigenmode_quadCost_precond witnessMat2D witnessMat2D_posDef
    (by norm_num : (0 : ℝ) < 3) 1 ⟨0, by simp⟩ 1 θStar fStar
  simp only [witnessMat2D_eigenvalues₀_zero, show (0 : ℕ) < 1 by decide, ↓reduceIte] at hpg hcost
  rw [hcand, armijoCond_iff] at harm
  change quadCost (fedAvgMatrix H) θStar fStar (θ - (3 : ℝ) • p) ≤
    quadCost (fedAvgMatrix H) θStar fStar θ - α * 3 * ⟪p, g⟫_ℝ at harm
  have hg' : g = gradient (quadCost witnessMat2D θStar fStar) θ := by dsimp [g]; rw [hHbar]
  have hp' : p = WithLp.toLp 2 ((spectralTruncApprox witnessMat2D witnessMat2D_posDef 3 1)⁻¹ *ᵥ
      (gradient (quadCost witnessMat2D θStar fStar) θ).ofLp) := by dsimp [p]; rw [hHhat, hg']
  rw [hHbar, hp', hg', hcost 3, hpg] at harm; linarith

/-- For `ρ_i = lsRhoStar`, `1 / 2 < lsArmijoStepCandidate` and `lsArmijoStepCandidate ≤ 1`. -/
theorem half_lt_lsArmijoStepCandidate_lsRhoStar {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    1 / 2 < lsArmijoStepCandidate H hH (fun i ↦ lsRhoStar (H i) (hH i) (q i)) q ∧
      lsArmijoStepCandidate H hH (fun i ↦ lsRhoStar (H i) (hH i) (q i)) q ≤ 1 := by
  refine ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_,
    lsArmijoStepCandidate_le_one H hH fun i ↦ lsRhoStar_le_lsTailEig (H i) (hH i) (q i)⟩
  dsimp only; rw [lsRhoStar_def, lt_div_iff₀ (lsTailEig_pos (H i) (hH i) (q i))]
  linarith [lsMinEig_pos (H i) (hH i)]

/-- Every `η ∈ [0, 1 / 2]` satisfies `armijoCond` on `fedLSGlobalApprox` for `α ≤ 1 / 2`. -/
theorem armijoCond_fedLSGlobalApprox_of_le_half {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {α η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 2) (hα : α ≤ 1 / 2) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSGlobalApprox H hH q)⁻¹ *ᵥ g.ofLp)
    armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α η := by
  rw [← fedLSApprox_lsRhoStar_eq_fedLSGlobalApprox H hH q]
  exact armijoCond_of_le_lsArmijoStepCandidate H hH (fun i ↦ lsRhoStar_pos (H i) (hH i) (q i))
    (fun i ↦ lsRhoStar_le_lsTailEig (H i) (hH i) (q i)) θ θStar fStar hη₀
    (hη₁.trans (half_lt_lsArmijoStepCandidate_lsRhoStar H hH q).1.le) hα

/-- Universal lower bound `β / 2 < armijoBacktrackingStep` for `fedLSGlobalApprox`. -/
theorem div_two_lt_armijoBacktrackingStep_fedLSGlobalApprox {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {α β : ℝ} (hα : α ≤ 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSGlobalApprox H hH q)⁻¹ *ᵥ g.ofLp)
    β / 2 < armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar) θ p g α β := by
  intro g p
  rcases eq_or_lt_of_le (armijoBacktrackingStep_le_one hβ₀.le hβ₁.le :
      armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar) θ p g α β ≤ 1) with heq | hlt
  · rw [heq]; linarith
  · have hfail := not_armijoCond_div_beta_of_lt_one hβ₀ hlt
    have hcand_gt := (half_lt_lsArmijoStepCandidate_lsRhoStar H hH q).1
    have hdiv_gt : lsArmijoStepCandidate H hH (fun i ↦ lsRhoStar (H i) (hH i) (q i)) q <
        armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar) θ p g α β / β := by
      by_contra hle; push Not at hle; refine hfail ?_
      dsimp only [p]; rw [← fedLSApprox_lsRhoStar_eq_fedLSGlobalApprox H hH q]
      exact armijoCond_of_le_lsArmijoStepCandidate H hH
        (fun i ↦ lsRhoStar_pos (H i) (hH i) (q i))
        (fun i ↦ lsRhoStar_le_lsTailEig (H i) (hH i) (q i))
        θ θStar fStar (div_pos (armijoBacktrackingStep_pos hβ₀) hβ₀).le hle hα
    linarith [(lt_div_iff₀ hβ₀).mp (hcand_gt.trans hdiv_gt)]

/-- If `∃ m : ℕ, β ^ m = 1 / 2`, Armijo backtracking on `fedLSGlobalApprox` returns `≥ 1 / 2`. -/
theorem half_le_armijoBacktrackingStep_fedLSGlobalApprox_of_pow {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {α β : ℝ} (hα : α ≤ 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hgrid : ∃ m : ℕ, β ^ m = 1 / 2) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSGlobalApprox H hH q)⁻¹ *ᵥ g.ofLp)
    1 / 2 ≤ armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar) θ p g α β := by
  intro g p; obtain ⟨m, hm⟩ := hgrid
  have hm_arm : armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α (β ^ m) := by
    rw [hm]; exact armijoCond_fedLSGlobalApprox_of_le_half H hH q θ θStar fStar (by norm_num)
      le_rfl hα
  obtain ⟨k, hstep, _, hmin⟩ := armijoBacktrackingStep_spec ⟨m, hm_arm⟩
  rw [hstep, ← hm]
  exact pow_le_pow_of_le_one hβ₀.le hβ₁.le (Nat.le_of_not_lt fun hmk ↦ hmin m hmk hm_arm)

private lemma eigenvalues₀_fin3_of_quad_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    {a b : ℝ} (hab : b < a) (hmin : (A - a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0) (htr : A.trace = 2 * a + b) :
    hA.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = a ∧
      hA.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = a ∧
      hA.isHermitian.eigenvalues₀ ⟨2, by simp⟩ = b := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let e' : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  have hroot : ∀ k : Fin (Fintype.card (Fin 3)),
      hA.isHermitian.eigenvalues₀ k = a ∨ hA.isHermitian.eigenvalues₀ k = b := fun k ↦ by
    let v : EuclideanSpace ℝ (Fin 3) := hA.isHermitian.eigenvectorBasis (e k)
    let lam := hA.isHermitian.eigenvalues₀ k
    have hn : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.norm_eq_one (e k)
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      rw [(WithLp.ofLp_eq_zero _).mp h0, norm_zero] at hn; exact zero_ne_one hn
    have hAv : A *ᵥ v.ofLp = lam • v.ofLp := by
      have hm := hA.isHermitian.mulVec_eigenvectorBasis (e k)
      rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hm
    have hsub_v : ∀ c : ℝ, (A - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v.ofLp =
        (lam - c) • v.ofLp := fun c ↦ by
      rw [Matrix.sub_mulVec, hAv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
    have hzero : ((lam - a) * (lam - b)) • v.ofLp = 0 := by
      have h0 := congrArg (· *ᵥ v.ofLp) hmin
      rwa [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hsub_v b, Matrix.mulVec_smul, hsub_v a,
        smul_smul, mul_comm (lam - b)] at h0
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv_ne) with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (sub_eq_zero.mp hb)
  let k₀ : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
  let k₁ : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
  let k₂ : Fin (Fintype.card (Fin 3)) := ⟨2, by simp⟩
  have hsum : hA.isHermitian.eigenvalues₀ k₀ + hA.isHermitian.eigenvalues₀ k₁ +
      hA.isHermitian.eigenvalues₀ k₂ = 2 * a + b := by
    have ht := hA.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [htr, ← Equiv.sum_comp (e'.trans e) hA.isHermitian.eigenvalues] at ht
    dsimp only [e, Equiv.trans_apply] at ht
    simp only [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, Fin.sum_univ_three] at ht
    exact ht.symm
  have h01 := hA.isHermitian.eigenvalues₀_antitone (show k₀ ≤ k₁ by simp [k₀, k₁])
  have h12 := hA.isHermitian.eigenvalues₀_antitone (show k₁ ≤ k₂ by simp [Fin.le_def, k₁, k₂])
  rcases hroot k₀ with h0 | h0 <;> rcases hroot k₁ with h1 | h1 <;> rcases hroot k₂ with h2 | h2
  all_goals first | exact ⟨h0, h1, h2⟩ | (exfalso; linarith)

/-- Explicit non-diagonal SPD `3 × 3` matrix with eigenvalues `100, 100, 1`. -/
@[expose]
noncomputable def witnessMat3D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![100, 0, 0], ![0, 101 / 2, 99 / 2], ![0, 99 / 2, 101 / 2]]

/-- Entrywise evaluation of `witnessMat3D`. -/
@[simp, grind =]
theorem witnessMat3D_apply (i j : Fin 3) : witnessMat3D i j =
    (![![100, 0, 0], ![0, 101 / 2, 99 / 2], ![0, 99 / 2, 101 / 2]] :
      Fin 3 → Fin 3 → ℝ) i j := rfl

/-- `witnessMat3D` is positive definite. -/
theorem witnessMat3D_posDef : witnessMat3D.PosDef := by
  have hsym : witnessMat3D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMat3D_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessMat3D *ᵥ x) =
      100 * x 0 ^ 2 + 50 * (x 1 + x 2) ^ 2 + (1 / 2 : ℝ) * (x 1 - x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, witnessMat3D_apply,
      Fin.isValue]; norm_num; ring
  rw [hquad]; by_contra! hle
  have hsq : 0 ≤ x 0 ^ 2 ∧ 0 ≤ (x 1 + x 2) ^ 2 ∧ 0 ≤ (x 1 - x 2) ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have hs : x 1 + x 2 = 0 := by nlinarith [hsq.1, hsq.2.1, hsq.2.2]
  have hd : x 1 - x 2 = 0 := by nlinarith [hsq.1, hsq.2.1, hsq.2.2]
  have hx0 : x 0 = 0 := by nlinarith [hsq.1, hsq.2.1, hsq.2.2]
  exact hx (funext fun i ↦ by fin_cases i <;> dsimp <;> linarith)

private lemma witnessMat3D_eigenvalues₀ :
    witnessMat3D_posDef.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 100 ∧
      witnessMat3D_posDef.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 100 ∧
      witnessMat3D_posDef.isHermitian.eigenvalues₀ ⟨2, by simp⟩ = 1 :=
  eigenvalues₀_fin3_of_quad_eq_zero witnessMat3D_posDef (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_three, witnessMat3D_apply])
    (by norm_num [Matrix.trace, Fin.sum_univ_three, witnessMat3D_apply])

/-- Counterexample on `M = 1, n = 3` with non-diagonal SPD `H = ![witnessMat3D]`, `q = ![1]`,
`α = 45 / 100 ∈ (0, 1 / 2)`, and `β = 3 / 5 ∈ (0, 1)`: choosing `ρ_i = lsRhoStar` yields
`armijoBacktrackingStep = 9 / 25 < 1 / 2`. -/
theorem armijoBacktracking_lsRhoStar_lt_half_counterexample
    (θStar : EuclideanSpace ℝ (Fin 3)) (fStar : ℝ) :
    let H : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := ![witnessMat3D]; let q : Fin 1 → ℕ := ![1]
    let hH : ∀ i : Fin 1, (H i).PosDef := fun i ↦ by fin_cases i; exact witnessMat3D_posDef
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    let v₁ : EuclideanSpace ℝ (Fin 3) :=
      witnessMat3D_posDef.isHermitian.eigenvectorBasis (e ⟨1, by simp⟩)
    let θ := θStar + (1 : ℝ) • v₁; let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((fedLSGlobalApprox H hH q)⁻¹ *ᵥ g.ofLp)
    H 0 1 2 ≠ 0 ∧
      armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar)
          θ p g (45 / 100) (3 / 5) = 9 / 25 ∧
      armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar)
          θ p g (45 / 100) (3 / 5) < 1 / 2 := by
  intro H q hH e v₁ θ g p
  have hrho : lsRhoStar witnessMat3D witnessMat3D_posDef 1 = 101 / 2 := by
    rw [lsRhoStar_def, lsTailEig_def, lsMinEig_def]
    simp only [Nat.min_eq_left (by decide : 1 ≤ 3 - 1)]
    rw [witnessMat3D_eigenvalues₀.2.1, witnessMat3D_eigenvalues₀.2.2]; norm_num
  have hHbar : fedAvgMatrix H = witnessMat3D := fedAvgMatrix_fin_one H
  have hHhat : fedLSGlobalApprox H hH q =
      spectralTruncApprox witnessMat3D witnessMat3D_posDef (101 / 2) 1 := by
    rw [← hrho]; exact fedAvgMatrix_fin_one _
  obtain ⟨_, _, hpg, hcost⟩ := eigenmode_quadCost_precond witnessMat3D witnessMat3D_posDef
    (by norm_num : (0 : ℝ) < 101 / 2) 1 ⟨1, by simp⟩ 1 θStar fStar
  rw [witnessMat3D_eigenvalues₀.2.1] at hpg hcost
  simp only [show ¬ ((1 : ℕ) < 1) by decide, ↓reduceIte] at hpg hcost
  have hg' : g = gradient (quadCost witnessMat3D θStar fStar) θ := by dsimp [g]; rw [hHbar]
  have hp' : p = WithLp.toLp 2
      ((spectralTruncApprox witnessMat3D witnessMat3D_posDef (101 / 2) 1)⁻¹ *ᵥ
        (gradient (quadCost witnessMat3D θStar fStar) θ).ofLp) := by dsimp [p]; rw [hHhat, hg']
  have harm_iff : ∀ η : ℝ, armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g (45 / 100) η ↔
      2000000 / 10201 * η ^ 2 ≤ 11000 / 101 * η := fun η ↦ by
    rw [armijoCond_iff]
    change quadCost (fedAvgMatrix H) θStar fStar (θ - η • p) ≤
      quadCost (fedAvgMatrix H) θStar fStar θ - (45 / 100) * η * ⟪p, g⟫_ℝ ↔ _
    rw [hHbar, hp', hg', hcost η, hpg]; constructor <;> intro h <;> linarith
  have hn0 : ¬ armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g (45 / 100)
      ((3 / 5 : ℝ) ^ 0) := by rw [harm_iff]; norm_num
  have hn1 : ¬ armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g (45 / 100)
      ((3 / 5 : ℝ) ^ 1) := by rw [harm_iff]; norm_num
  have hy2 : armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g (45 / 100)
      ((3 / 5 : ℝ) ^ 2) := by rw [harm_iff]; norm_num
  obtain ⟨k, hstep, hk_arm, hmin⟩ := armijoBacktrackingStep_spec ⟨2, hy2⟩
  have hk2 : k = 2 := by
    have hk0 : k ≠ 0 := fun h ↦ hn0 (h ▸ hk_arm)
    have hk1 : k ≠ 1 := fun h ↦ hn1 (h ▸ hk_arm)
    have hk_le := Nat.le_of_not_lt fun h2k ↦ hmin 2 h2k hy2; omega
  have hval : armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar)
      θ p g (45 / 100) (3 / 5) = 9 / 25 := by rw [hstep, hk2]; norm_num
  exact ⟨by norm_num [H, witnessMat3D_apply], hval, by rw [hval]; norm_num⟩

/-- For `ρ_i = cvxTailRho`, unit step `η = 1` satisfies `armijoCond` on `cvxGlobalApprox` for
every `α ≤ 1 / 2`. -/
theorem armijoCond_cvxGlobalApprox_one {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) {α : ℝ} (hα : α ≤ 1 / 2) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((cvxGlobalApprox H hH q)⁻¹ *ᵥ g.ofLp)
    armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α 1 :=
  armijoCond_quadCost_of_smul_le
    (Matrix.isHermitian_iff_isSymm.mp (fedAvgMatrix_posDef hH).isHermitian)
    (cvxGlobalApprox_posDef H hH q) θ θStar fStar zero_le_one hα
    (by simpa only [one_smul] using fedAvgMatrix_le_cvxGlobalApprox H hH q)

/-- For `ρ_i = cvxTailRho`, Armijo backtracking on `cvxGlobalApprox` selects the unit step `1`
for every `α ≤ 1 / 2` and `0 < β < 1`. -/
theorem armijoBacktrackingStep_cvxGlobalApprox_eq_one {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {α β : ℝ} (hα : α ≤ 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let g := gradient (quadCost (fedAvgMatrix H) θStar fStar) θ
    let p := WithLp.toLp 2 ((cvxGlobalApprox H hH q)⁻¹ *ᵥ g.ofLp)
    armijoBacktrackingStep (quadCost (fedAvgMatrix H) θStar fStar) θ p g α β = 1 := by
  intro g p
  have harm1 : armijoCond (quadCost (fedAvgMatrix H) θStar fStar) θ p g α 1 :=
    armijoCond_cvxGlobalApprox_one H hH q θ θStar fStar hα
  exact (armijoBacktrackingStep_eq_one_iff hβ₀ hβ₁ ⟨0, by simpa using harm1⟩).mpr harm1

private lemma remark6_eigenmode_aux {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {q : ℕ} (hq : q < n)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    let vq : EuclideanSpace ℝ (Fin n) := hH.isHermitian.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨q, by simpa using hq⟩)
    let θ := θStar + (lsRhoStar H hH q / lsTailEig H hH q) • vq
    let g := gradient (quadCost H θStar fStar) θ
    let p := WithLp.toLp 2 ((spectralTruncApprox H hH (lsRhoStar H hH q) q)⁻¹ *ᵥ g.ofLp)
    g = lsRhoStar H hH q • vq ∧ p = vq ∧ ⟪p, g⟫_ℝ = lsRhoStar H hH q ∧
      ∀ η : ℝ, quadCost H θStar fStar (θ - η • p) = quadCost H θStar fStar θ +
        (1 / 2 : ℝ) * η ^ 2 * lsTailEig H hH q - η * lsRhoStar H hH q := by
  intro vq θ g p
  let ρStar := lsRhoStar H hH q
  have htail_pos : 0 < lsTailEig H hH q := lsTailEig_pos H hH q
  have hrho_pos : 0 < ρStar := lsRhoStar_pos H hH q
  have heig_q : hH.isHermitian.eigenvalues₀ ⟨q, by simpa using hq⟩ = lsTailEig H hH q := by
    rw [lsTailEig_def]; congr 1; ext; exact (Nat.min_eq_left (Nat.le_sub_one_of_lt hq)).symm
  obtain ⟨hg_raw, hp_raw, hpg_raw, hcost_raw⟩ := eigenmode_quadCost_precond H hH hrho_pos q
    ⟨q, by simpa using hq⟩ (ρStar / lsTailEig H hH q) θStar fStar
  simp only [heig_q, Nat.lt_irrefl q, ↓reduceIte, div_mul_cancel₀ ρStar htail_pos.ne',
    div_self hrho_pos.ne', one_smul] at hg_raw hp_raw hpg_raw hcost_raw
  have hsq : ρStar ^ 2 / ρStar = ρStar := by rw [sq, mul_div_cancel_right₀ ρStar hrho_pos.ne']
  refine ⟨hg_raw, hp_raw, hpg_raw.trans hsq, fun η ↦ ?_⟩
  have hc := hcost_raw η
  change quadCost H θStar fStar (θ - η • p) = quadCost H θStar fStar θ +
    1 / 2 * η ^ 2 * lsTailEig H hH q * 1 ^ 2 - η * (ρStar ^ 2 / ρStar) at hc
  rw [hc, hsq]; ring

/-- Centralized eigenmode characterization for `ρ = lsRhoStar H hH q` (`q < n`): at
`θ = θStar + (ρStar / lsTailEig) • v_q`, `g = ρStar • v_q`, `p = v_q`, step `1` decreases cost
by `lsMinEig H hH / 2`, and `armijoCond` at `η = 1` holds iff
`α ≤ lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH)`. -/
theorem remark6_quadCost_eigenmode {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {q : ℕ} (hq : q < n)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let vq : EuclideanSpace ℝ (Fin n) :=
      hH.isHermitian.eigenvectorBasis (e ⟨q, by simpa using hq⟩)
    let ρStar := lsRhoStar H hH q; let θ := θStar + (ρStar / lsTailEig H hH q) • vq
    let g := gradient (quadCost H θStar fStar) θ
    let p := WithLp.toLp 2 ((spectralTruncApprox H hH ρStar q)⁻¹ *ᵥ g.ofLp)
    g = ρStar • vq ∧ p = vq ∧
      quadCost H θStar fStar (θ - p) = quadCost H θStar fStar θ - lsMinEig H hH / 2 ∧
      ∀ α : ℝ, armijoCond (quadCost H θStar fStar) θ p g α 1 ↔
        α ≤ lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH) := by
  intro e vq ρStar θ g p
  obtain ⟨hg, hp, hpg, hcost⟩ := remark6_eigenmode_aux H hH hq θStar fStar
  have hsum_pos : 0 < lsTailEig H hH q + lsMinEig H hH :=
    add_pos (lsTailEig_pos H hH q) (lsMinEig_pos H hH)
  have hdef : ρStar = (lsTailEig H hH q + lsMinEig H hH) / 2 := rfl
  have hpg' : ⟪p, g⟫_ℝ = ρStar := hpg
  have hstep1 : quadCost H θStar fStar (θ - p) =
      quadCost H θStar fStar θ - lsMinEig H hH / 2 := by
    have hc1 : quadCost H θStar fStar (θ - (1 : ℝ) • p) = quadCost H θStar fStar θ +
        (1 / 2 : ℝ) * 1 ^ 2 * lsTailEig H hH q - 1 * ρStar := hcost 1
    rw [one_smul] at hc1; rw [hc1, hdef]; linarith
  refine ⟨hg, hp, hstep1, fun α ↦ ?_⟩
  rw [armijoCond_iff, one_smul, mul_one, hstep1, hpg', hdef, le_div_iff₀ hsum_pos]
  constructor <;> intro h <;> linarith

/-- When `lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH) < α < 1` and `0 < β < 1`, Armijo
backtracking with `ρ = lsRhoStar H hH q` at the `q`-th eigenmode returns `< 1`. -/
theorem armijoBacktrackingStep_lt_one_of_lsRhoStar {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {q : ℕ} (hq : q < n)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    {α β : ℝ} (hα₀ : lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH) < α) (hα₁ : α < 1)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let vq : EuclideanSpace ℝ (Fin n) :=
      hH.isHermitian.eigenvectorBasis (e ⟨q, by simpa using hq⟩)
    let ρStar := lsRhoStar H hH q; let θ := θStar + (ρStar / lsTailEig H hH q) • vq
    let g := gradient (quadCost H θStar fStar) θ
    let p := WithLp.toLp 2 ((spectralTruncApprox H hH ρStar q)⁻¹ *ᵥ g.ofLp)
    armijoBacktrackingStep (quadCost H θStar fStar) θ p g α β < 1 := by
  intro e vq ρStar θ g p
  obtain ⟨_, _, hpg, hcost⟩ := remark6_eigenmode_aux H hH hq θStar fStar
  have htail_pos : 0 < lsTailEig H hH q := lsTailEig_pos H hH q
  have hrho_pos : 0 < ρStar := lsRhoStar_pos H hH q
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).eventually
    (gt_mem_nhds (div_pos (mul_pos (by linarith : 0 < 2 * (1 - α)) hrho_pos) htail_pos))).exists
  have hex : ∃ m : ℕ, armijoCond (quadCost H θStar fStar) θ p g α (β ^ m) := by
    refine ⟨k, ?_⟩
    have hpow_pos : 0 < β ^ k := pow_pos hβ₀ k
    have hmul : β ^ k * lsTailEig H hH q < 2 * (1 - α) * ρStar := (lt_div_iff₀ htail_pos).mp hk
    have hpg' : ⟪p, g⟫_ℝ = ρStar := hpg
    have hck : quadCost H θStar fStar (θ - (β ^ k) • p) = quadCost H θStar fStar θ +
        (1 / 2 : ℝ) * (β ^ k) ^ 2 * lsTailEig H hH q - (β ^ k) * ρStar := hcost (β ^ k)
    rw [armijoCond_iff, hck, hpg']; nlinarith
  have hnot1 : ¬ armijoCond (quadCost H θStar fStar) θ p g α 1 := by
    have h1 : armijoCond (quadCost H θStar fStar) θ p g α 1 ↔
        α ≤ lsMinEig H hH / (lsTailEig H hH q + lsMinEig H hH) :=
      (remark6_quadCost_eigenmode H hH hq θStar fStar).2.2.2 α
    rw [h1]; linarith
  exact lt_of_le_of_ne (armijoBacktrackingStep_le_one hβ₀.le hβ₁.le)
    (fun heq ↦ hnot1 ((armijoBacktrackingStep_eq_one_iff hβ₀ hβ₁ hex).mp heq))

end ArmijoLeastSquares

/-! ### Section 4.2: SHED-LS with Periodic Renewals and Lyapunov Bounds -/

section PeriodicLeastSquares

/-- Periodic Hessian-renewal index set `{t : ℕ | t % T = 0}`. -/
@[expose]
def periodicRenewalSet (T : ℕ) : Set ℕ := {t : ℕ | t % T = 0}

/-- Definitional expansion of `periodicRenewalSet`. -/
theorem periodicRenewalSet_def (T : ℕ) : periodicRenewalSet T = {t : ℕ | t % T = 0} := rfl

/-- Membership in `periodicRenewalSet T` holds iff `t % T = 0`. -/
@[simp, grind =]
theorem mem_periodicRenewalSet_iff {T t : ℕ} : t ∈ periodicRenewalSet T ↔ t % T = 0 := Iff.rfl

/-- Iteration `0` always belongs to `periodicRenewalSet T`. -/
theorem zero_mem_periodicRenewalSet (T : ℕ) : 0 ∈ periodicRenewalSet T := by simp

private lemma succ_mod_eq_of_ne_zero {T t : ℕ} (hT : 0 < T) (hne : (t + 1) % T ≠ 0) :
    (t + 1) % T = t % T + 1 := by
  have hmod_succ : (t + 1) % T = (t % T + 1) % T := by
    conv_lhs => rw [← Nat.div_add_mod t T, add_assoc, Nat.mul_add_mod]
  have hm : t % T < T := Nat.mod_lt t hT
  have hlt : t % T + 1 < T := by
    rcases eq_or_lt_of_le (show t % T + 1 ≤ T by omega) with heq | hlt'
    · exfalso; rw [heq, Nat.mod_self] at hmod_succ; exact hne hmod_succ
    · exact hlt'
  rw [hmod_succ, Nat.mod_eq_of_lt hlt]

/-- Closed-form renewal index `lastRenewal (periodicRenewalSet T) t = t - t % T` for `0 < T`. -/
theorem lastRenewal_periodicRenewalSet {T : ℕ} (hT : 0 < T) (t : ℕ) :
    lastRenewal (periodicRenewalSet T) t = t - t % T := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : (t + 1) % T = 0
    · rw [lastRenewal_succ_of_mem (mem_periodicRenewalSet_iff.mpr ht), ht, Nat.sub_zero]
    · rw [lastRenewal_succ_of_not_mem (mt mem_periodicRenewalSet_iff.mp ht), ih,
        succ_mod_eq_of_ne_zero hT ht]
      have := Nat.mod_le t T; omega

/-- Elapsed iterations since the last periodic renewal are strictly less than `T`. -/
theorem sub_lastRenewal_periodicRenewalSet_lt {T : ℕ} (hT : 0 < T) (t : ℕ) :
    t - lastRenewal (periodicRenewalSet T) t < T := by
  have := Nat.mod_le t T; have := Nat.mod_lt t hT; rw [lastRenewal_periodicRenewalSet hT t]; omega

/-- Elapsed iterations since the last periodic renewal are at most `T - 1`. -/
theorem sub_lastRenewal_periodicRenewalSet_le {T : ℕ} (hT : 0 < T) (t : ℕ) :
    t - lastRenewal (periodicRenewalSet T) t ≤ T - 1 := by
  have := sub_lastRenewal_periodicRenewalSet_lt hT t; omega

/-- Under `periodicRenewalSet T` (`0 < T`), `T`-periodic `d` gives `T`-periodic `shedEEPCount`. -/
theorem shedEEPCount_periodicRenewalSet_periodic {M T : ℕ} (hT : 0 < T)
    {d : ℕ → Fin M → ℕ} (hd : ∀ t i, d (t + T) i = d t i) (t : ℕ) :
    shedEEPCount (periodicRenewalSet T) d (t + T) = shedEEPCount (periodicRenewalSet T) d t := by
  induction t with
  | zero =>
    ext i; rw [zero_add, shedEEPCount_zero]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 1 := ⟨T - 1, by omega⟩
    rw [shedEEPCount_succ_of_mem d (by simp : m + 1 ∈ periodicRenewalSet (m + 1)) i]
    simpa using hd 0 i
  | succ t ih =>
    ext i; rw [Nat.succ_add]
    have hsh : t + T + 1 = (t + 1) + T := by omega
    have hmod : (t + T + 1) % T = (t + 1) % T := by rw [hsh, Nat.add_mod_right]
    by_cases ht : (t + 1) % T = 0
    · rw [shedEEPCount_succ_of_mem d (mem_periodicRenewalSet_iff.mpr (hmod.trans ht)) i,
        shedEEPCount_succ_of_mem d (mem_periodicRenewalSet_iff.mpr ht) i, hsh, hd (t + 1) i]
    · rw [shedEEPCount_succ_of_not_mem d (mt mem_periodicRenewalSet_iff.mp (hmod.symm ▸ ht)) i,
        shedEEPCount_succ_of_not_mem d (mt mem_periodicRenewalSet_iff.mp ht) i,
        congrFun ih i, hsh, hd (t + 1) i]

/-- Under `periodicRenewalSet T` (`0 < T`) and `d _ _ = 1`, `shedEEPCount` equals `t % T + 1`. -/
theorem shedEEPCount_periodicRenewalSet_const_one {M T : ℕ} (hT : 0 < T) (t : ℕ) (i : Fin M) :
    shedEEPCount (periodicRenewalSet T) (fun _ _ ↦ 1) t i = t % T + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : (t + 1) % T = 0
    · rw [shedEEPCount_succ_of_mem _ (mem_periodicRenewalSet_iff.mpr ht) i, ht, zero_add]
    · rw [shedEEPCount_succ_of_not_mem _ (mt mem_periodicRenewalSet_iff.mp ht) i, ih,
        succ_mod_eq_of_ne_zero hT ht]

/-- Parameter iterate trajectory generated by periodic-renewal SHED-LS starting from `θ₀`. -/
@[expose]
noncomputable def shedLSPeriodicTrajectory {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (T : ℕ) (d : ℕ → Fin M → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => θ₀
  | t + 1 => ntUpdate (quadCost (fedAvgMatrix H) θStar fStar)
      (fedLSGlobalApprox H hH (shedEEPCount (periodicRenewalSet T) d t)) 1
      (shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ t)

/-- Initial iterate of `shedLSPeriodicTrajectory` at `t = 0`. -/
@[simp, grind =]
theorem shedLSPeriodicTrajectory_zero {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (T : ℕ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ 0 = θ₀ := rfl

/-- One-step update recurrence of `shedLSPeriodicTrajectory` at `t + 1`. -/
@[simp, grind =]
theorem shedLSPeriodicTrajectory_succ {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (T : ℕ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ (t + 1) =
      ntUpdate (quadCost (fedAvgMatrix H) θStar fStar)
        (fedLSGlobalApprox H hH (shedEEPCount (periodicRenewalSet T) d t)) 1
        (shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ t) := rfl

/-- State-transition matrix at step `k` of periodic SHED-LS. -/
@[expose]
noncomputable def shedLSPeriodicTransition {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (T : ℕ) (d : ℕ → Fin M → ℕ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (fedLSGlobalApprox H hH (shedEEPCount (periodicRenewalSet T) d k))⁻¹ * fedAvgMatrix H

/-- Definitional expansion of `shedLSPeriodicTransition`. -/
theorem shedLSPeriodicTransition_def {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (T : ℕ) (d : ℕ → Fin M → ℕ) (k : ℕ) :
    shedLSPeriodicTransition H hH T d k =
      1 - (fedLSGlobalApprox H hH (shedEEPCount (periodicRenewalSet T) d k))⁻¹ *
        fedAvgMatrix H := rfl

private lemma fedAvgMatrix_isSymm_of_posDef {M n : ℕ} {H : Fin M → Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ i, (H i).PosDef) : (fedAvgMatrix H).IsSymm := by
  rw [fedAvgMatrix_def]
  exact (Finset.sum_induction _ (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B.IsSymm)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
    fun i _ ↦ Matrix.isHermitian_iff_isSymm.mp (hH i).isHermitian).smul _

/-- One-step linear error recursion along `shedLSPeriodicTrajectory`. -/
theorem shedLSPeriodicTrajectory_sub_succ {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (T : ℕ) (d : ℕ → Fin M → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ (k + 1) - θStar =
      WithLp.toLp 2 (shedLSPeriodicTransition H hH T d k *ᵥ
        (shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ k - θStar).ofLp) := by
  rw [shedLSPeriodicTrajectory_succ, ntUpdate_quadCost_sub (fedAvgMatrix_isSymm_of_posDef hH),
    one_smul, shedLSPeriodicTransition_def]

/-- Exact discrete-time linear unrolling of `shedLSPeriodicTrajectory` via `matPrefixProd`. -/
theorem shedLSPeriodicTrajectory_sub_eq_matPrefixProd {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (T : ℕ) (d : ℕ → Fin M → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedLSPeriodicTrajectory H hH θStar fStar T d θ₀ t - θStar =
      WithLp.toLp 2 (matPrefixProd (shedLSPeriodicTransition H hH T d) t *ᵥ (θ₀ - θStar).ofLp) :=
  sub_eq_matPrefixProd_mulVec (shedLSPeriodicTrajectory_sub_succ H hH θStar fStar T d θ₀) t

/-- Equality of right- and left-multiplied Lyapunov exponents for `shedLSPeriodicTransition`. -/
theorem matrixRightProductLyapunovExp_shedLSPeriodicTransition {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (T : ℕ) (d : ℕ → Fin M → ℕ) :
    matrixRightProductLyapunovExp (shedLSPeriodicTransition H hH T d) =
      matrixProductLyapunovExp (shedLSPeriodicTransition H hH T d) := by
  have hHbar := fedAvgMatrix_posDef hH
  have hHhat_symm : ∀ k,
      (fedLSGlobalApprox H hH (shedEEPCount (periodicRenewalSet T) d k)).IsSymm := fun _ ↦
    Matrix.isHermitian_iff_isSymm.mp (fedLSGlobalApprox_posDef H hH _).isHermitian
  simpa only [one_smul, ← shedLSPeriodicTransition_def] using
    matrixRightProductLyapunovExp_eq_of_symm_posDef
      (Matrix.isHermitian_iff_isSymm.mp hHbar.isHermitian)
      ((Matrix.isUnit_iff_isUnit_det _).mp hHbar.isUnit) hHhat_symm (fun _ ↦ 1)

/-- Euclidean operator-norm bound on `1 - (fedLSGlobalApprox H hH q)⁻¹ * fedAvgMatrix H`. -/
theorem l2_opNorm_one_sub_fedLSGlobalApprox_inv_mul_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (fedLSGlobalApprox H hH q)⁻¹ * fedAvgMatrix H‖ ≤
      fedLSContraction H hH q := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - (fedLSGlobalApprox H hH q)⁻¹ * fedAvgMatrix H
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).opNorm_le_bound
    (fedLSContraction_nonneg_and_lt_one H hH q).1 fun x ↦ ?_
  have hstep := norm_ntUpdate_quadCost_fedLS_le H hH q x 0 0
  rw [ntUpdate_quadCost_sub (fedAvgMatrix_isSymm_of_posDef hH), sub_zero, one_smul] at hstep
  have htoLp : WithLp.toLp 2 (A *ᵥ x.ofLp) = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x := by
    apply WithLp.ofLp_injective 2; simp [Matrix.ofLp_toEuclideanCLM]
  rwa [← htoLp]

/-- `rootConvergenceFactor` along `shedLSPeriodicTrajectory` is `≤ matrixProductLyapunovExp`. -/
theorem rootConvergenceFactor_shedLSPeriodicTrajectory_le {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (T : ℕ) (d : ℕ → Fin M → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Optimization.rootConvergenceFactor (shedLSPeriodicTrajectory H hH θStar fStar T d θ₀) θStar ≤
      matrixProductLyapunovExp (shedLSPeriodicTransition H hH T d) :=
  rootConvergenceFactor_le_matrixProductLyapunovExp
    (shedLSPeriodicTrajectory_sub_succ H hH θStar fStar T d θ₀)

/-- Upper bound on `matrixProductLyapunovExp` via `scalarProductLyapunovBound` for general `d`. -/
theorem matrixProductLyapunovExp_shedLSPeriodicTransition_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (T : ℕ) (d : ℕ → Fin M → ℕ) :
    matrixProductLyapunovExp (shedLSPeriodicTransition H hH T d) ≤ scalarProductLyapunovBound
      (fun k ↦ fedLSContraction H hH (shedEEPCount (periodicRenewalSet T) d k)) :=
  matrixProductLyapunovExp_le_scalarProductLyapunovBound
    (fun _ ↦ (fedLSContraction_nonneg_and_lt_one H hH _).1)
    (fun _ ↦ l2_opNorm_one_sub_fedLSGlobalApprox_inv_mul_le H hH _)

/-- Closed-form cycle geometric-mean contraction bound for unit-increment periodic SHED-LS. -/
@[expose]
noncomputable def shedLSPeriodicCycleBound {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (T : ℕ) : ℝ :=
  (∏ k ∈ Finset.range T, fedLSContraction H hH (fun _ ↦ k + 1)) ^ (1 / (T : ℝ))

/-- Definitional expansion of `shedLSPeriodicCycleBound`. -/
theorem shedLSPeriodicCycleBound_def {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (T : ℕ) :
    shedLSPeriodicCycleBound H hH T =
      (∏ k ∈ Finset.range T, fedLSContraction H hH (fun _ ↦ k + 1)) ^ (1 / (T : ℝ)) := rfl

/-- Exact `scalarProductLyapunovBound` for unit-increment periodic SHED-LS (`0 < T`). -/
theorem scalarProductLyapunovBound_shedLSPeriodic_const_one {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) {T : ℕ} (hT : 0 < T) :
    scalarProductLyapunovBound
        (fun k ↦ fedLSContraction H hH (shedEEPCount (periodicRenewalSet T) (fun _ _ ↦ 1) k)) =
      ENNReal.ofReal (shedLSPeriodicCycleBound H hH T) := by
  let c : ℕ → ℝ := fun k ↦
    fedLSContraction H hH (shedEEPCount (periodicRenewalSet T) (fun _ _ ↦ 1) k)
  have hper : ∀ k, c (k + T) = c k := fun k ↦ by
    dsimp only [c]; rw [shedEEPCount_periodicRenewalSet_periodic hT (fun _ _ ↦ rfl) k]
  have hc_nn : ∀ k, 0 ≤ c k := fun _ ↦ (fedLSContraction_nonneg_and_lt_one H hH _).1
  rw [scalarProductLyapunovBound_periodic hT hc_nn hper, shedLSPeriodicCycleBound_def]
  congr 2; refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hmod : k % T = k := Nat.mod_eq_of_lt (Finset.mem_range.mp hk)
  have hq : shedEEPCount (periodicRenewalSet T) (fun _ _ ↦ 1) k = fun _ : Fin M ↦ k + 1 := by
    ext i; rw [shedEEPCount_periodicRenewalSet_const_one hT k i, hmod]
  dsimp only [c]; rw [hq]

/-- Lyapunov exponent upper bound for unit-increment periodic SHED-LS (`0 < T`). -/
theorem matrixProductLyapunovExp_shedLSPeriodic_const_one_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) {T : ℕ} (hT : 0 < T) :
    matrixProductLyapunovExp (shedLSPeriodicTransition H hH T (fun _ _ ↦ 1)) ≤
      ENNReal.ofReal (shedLSPeriodicCycleBound H hH T) :=
  (matrixProductLyapunovExp_shedLSPeriodicTransition_le H hH T (fun _ _ ↦ 1)).trans_eq
    (scalarProductLyapunovBound_shedLSPeriodic_const_one H hH hT)

/-- Root-convergence-factor upper bound for unit-increment periodic SHED-LS (`0 < T`). -/
theorem rootConvergenceFactor_shedLSPeriodic_const_one_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) {T : ℕ} (hT : 0 < T)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Optimization.rootConvergenceFactor
        (shedLSPeriodicTrajectory H hH θStar fStar T (fun _ _ ↦ 1) θ₀) θStar ≤
      ENNReal.ofReal (shedLSPeriodicCycleBound H hH T) :=
  (rootConvergenceFactor_shedLSPeriodicTrajectory_le H hH θStar fStar T _ θ₀).trans
    (matrixProductLyapunovExp_shedLSPeriodic_const_one_le H hH hT)

/-- `shedLSPeriodicCycleBound H hH T` is nonnegative. -/
theorem shedLSPeriodicCycleBound_nonneg {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (T : ℕ) :
    0 ≤ shedLSPeriodicCycleBound H hH T :=
  Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ (fedLSContraction_nonneg_and_lt_one H hH _).1) _

/-- For `0 < T`, `shedLSPeriodicCycleBound H hH T` is strictly `< 1`. -/
theorem shedLSPeriodicCycleBound_lt_one {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) {T : ℕ} (hT : 0 < T) :
    shedLSPeriodicCycleBound H hH T < 1 := by
  let c₀ := fedLSContraction H hH (fun _ ↦ 1)
  have hc₀ : 0 ≤ c₀ ∧ c₀ < 1 := fedLSContraction_nonneg_and_lt_one H hH (fun _ ↦ 1)
  have hprod_le : ∏ k ∈ Finset.range T, fedLSContraction H hH (fun _ ↦ k + 1) ≤ c₀ ^ T := by
    conv_rhs => rw [← Finset.card_range T, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (fedLSContraction_nonneg_and_lt_one H hH _).1)
      (fun k _ ↦ fedLSContraction_antitone H hH fun _ ↦ Nat.le_add_left 1 k)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  calc shedLSPeriodicCycleBound H hH T
      ≤ (c₀ ^ T) ^ (1 / (T : ℝ)) := Real.rpow_le_rpow
        (Finset.prod_nonneg fun _ _ ↦ (fedLSContraction_nonneg_and_lt_one H hH _).1)
        hprod_le (by positivity)
    _ = c₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀.1, mul_one_div_cancel hT_ne,
        Real.rpow_one]
    _ < 1 := hc₀.2

/-- Unit-increment periodic SHED-LS (`0 < T`) converges R-linearly to `θStar` from any `θ₀`. -/
theorem convergesRLinearlyTo_shedLSPeriodicTrajectory {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) {T : ℕ} (hT : 0 < T)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Optimization.ConvergesRLinearlyTo
      (shedLSPeriodicTrajectory H hH θStar fStar T (fun _ _ ↦ 1) θ₀) θStar := by
  refine Optimization.convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mpr <|
    (rootConvergenceFactor_shedLSPeriodicTrajectory_le H hH θStar fStar T _ θ₀).trans_lt <|
      (matrixProductLyapunovExp_shedLSPeriodic_const_one_le H hH hT).trans_lt ?_
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact shedLSPeriodicCycleBound_lt_one H hH hT

/-- Antitonicity `shedLSPeriodicCycleBound H hH (T + 1) ≤ shedLSPeriodicCycleBound H hH T`. -/
theorem shedLSPeriodicCycleBound_succ_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (T : ℕ) :
    shedLSPeriodicCycleBound H hH (T + 1) ≤ shedLSPeriodicCycleBound H hH T :=
  periodicCycleGeoMean_antitone_prefix
    (fun k ↦ (fedLSContraction_nonneg_and_lt_one H hH (fun _ ↦ k + 1)).1)
    (fun k ↦ (fedLSContraction_nonneg_and_lt_one H hH (fun _ ↦ k + 1)).2.le)
    (fun _ _ ↦ fedLSContraction_antitone H hH fun _ ↦ by omega)

/-- Threshold vanishing: when `0 < T` and `n - 1 ≤ T`, `shedLSPeriodicCycleBound H hH T = 0`. -/
theorem shedLSPeriodicCycleBound_eq_zero_of_ge {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {T : ℕ} (hT : 0 < T) (hTn : n - 1 ≤ T) : shedLSPeriodicCycleBound H hH T = 0 :=
  periodicCycleGeoMean_eq_zero_of_exists (k₀ := T - 1) (Nat.sub_lt hT Nat.one_pos)
    (fun _ ↦ (fedLSContraction_nonneg_and_lt_one H hH _).1)
    (fedLSContraction_eq_zero_of_ge H hH fun _ ↦ by omega)

/-- At `T = n`, `shedLSPeriodicCycleBound H hH n = 0`. -/
theorem shedLSPeriodicCycleBound_dim_eq_zero {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) :
    shedLSPeriodicCycleBound H hH n = 0 :=
  shedLSPeriodicCycleBound_eq_zero_of_ge H hH (NeZero.pos n) (Nat.sub_le n 1)

private noncomputable def witnessAltMat3D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 3]]

private lemma witnessAltMat3D_posDef : witnessAltMat3D.PosDef := by
  have hsym : witnessAltMat3D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAltMat3D]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessAltMat3D *ᵥ x) =
      (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, witnessAltMat3D,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]; by_contra! hle
  exact hx (funext fun i ↦ by
    fin_cases i <;> dsimp <;>
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])

private lemma witnessAltMat3D_eigenvalues₀ :
    witnessAltMat3D_posDef.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 3 ∧
      witnessAltMat3D_posDef.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 3 ∧
      witnessAltMat3D_posDef.isHermitian.eigenvalues₀ ⟨2, by simp⟩ = 1 :=
  eigenvalues₀_fin3_of_quad_eq_zero witnessAltMat3D_posDef (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_three, witnessAltMat3D])
    (by norm_num [Matrix.trace, Fin.sum_univ_three, witnessAltMat3D])

/-- Non-diagonal, non-commuting two-agent (`M = 2, n = 3`) federated SPD matrix pair. -/
noncomputable def witnessFedPair3D : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![witnessMat3D, Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 3]]]

/-- Both matrices in `witnessFedPair3D` are positive definite. -/
theorem witnessFedPair3D_posDef (i : Fin 2) : (witnessFedPair3D i).PosDef := by
  fin_cases i <;> [exact witnessMat3D_posDef; exact witnessAltMat3D_posDef]

/-- The two local Hessians in `witnessFedPair3D` do not commute. -/
theorem witnessFedPair3D_noncomm :
    witnessFedPair3D 0 * witnessFedPair3D 1 ≠ witnessFedPair3D 1 * witnessFedPair3D 0 := by
  intro h; have h02 := congrFun (congrFun h 0) 2
  norm_num [witnessFedPair3D, witnessMat3D_apply, Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- Explicit periodic cycle contraction bounds on `witnessFedPair3D`: `101 / 105 ∈ (0, 1)` at
`T = 1` and exact vanishing `0` at `T = 2` and `T = 3`. -/
theorem witnessFedPair3D_cycleBounds :
    shedLSPeriodicCycleBound witnessFedPair3D witnessFedPair3D_posDef 1 = 101 / 105 ∧
      shedLSPeriodicCycleBound witnessFedPair3D witnessFedPair3D_posDef 2 = 0 ∧
      shedLSPeriodicCycleBound witnessFedPair3D witnessFedPair3D_posDef 3 = 0 := by
  have hmin0 : lsMinEig (witnessFedPair3D 0) (witnessFedPair3D_posDef 0) = 1 :=
    witnessMat3D_eigenvalues₀.2.2
  have hmin1 : lsMinEig (witnessFedPair3D 1) (witnessFedPair3D_posDef 1) = 1 :=
    witnessAltMat3D_eigenvalues₀.2.2
  have hrho0 : lsRhoStar (witnessFedPair3D 0) (witnessFedPair3D_posDef 0) 1 = 101 / 2 := by
    rw [lsRhoStar_def, lsTailEig_def, lsMinEig_def]
    simp only [Nat.min_eq_left (by decide : 1 ≤ 3 - 1)]
    erw [witnessMat3D_eigenvalues₀.2.1, witnessMat3D_eigenvalues₀.2.2]; norm_num
  have hrho1 : lsRhoStar (witnessFedPair3D 1) (witnessFedPair3D_posDef 1) 1 = 2 := by
    rw [lsRhoStar_def, lsTailEig_def, lsMinEig_def]
    simp only [Nat.min_eq_left (by decide : 1 ≤ 3 - 1)]
    erw [witnessAltMat3D_eigenvalues₀.2.1, witnessAltMat3D_eigenvalues₀.2.2]; norm_num
  refine ⟨?_, shedLSPeriodicCycleBound_eq_zero_of_ge _ _ (by decide) (by decide),
    shedLSPeriodicCycleBound_dim_eq_zero _ _⟩
  rw [shedLSPeriodicCycleBound_def, Finset.prod_range_one]
  simp only [Nat.zero_add, Nat.cast_one, div_self one_ne_zero, Real.rpow_one,
    fedLSContraction_def, fedLSMinEigBar_def, fedLSRhoBar_def, Fin.sum_univ_two,
    hmin0, hmin1, hrho0, hrho1]
  norm_num

end PeriodicLeastSquares

end Papers.arxiv_2202_05800
