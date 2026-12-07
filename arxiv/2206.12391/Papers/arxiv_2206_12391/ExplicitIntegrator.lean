module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12391.Hamiltonian
public import Papers.arxiv_2206_12391.SplitAndClassical
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Explicit Sherman–Morrison Energy-Conserving Integrator and Generalisations

This module formalizes under standard Lean axioms Sections 3.3 and 3.5 (Remarks 3–5) of
Stefan Bilbao, Michele Ducceschi, and Fabiana Zama, *Explicit Exactly Energy-conserving Methods
for Hamiltonian Systems* (`arXiv:2206.12391v2`), over finite-dimensional real Euclidean state
spaces `EuclideanSpace ℝ ι`:

1. **Time-interleaved quadratised scheme (eqs. (23)–(24))**: three-equation
   discretization `IsExplicitQuadStep` and trajectory predicate `IsExplicitQuadTrajectory`
   (with index convention `q n ≈ q(n k)`, `p (n + 1) ≈ p((n + 1/2) k)`,
   `ψ (n + 1) ≈ ψ((n + 1/2) k)`).
2. **Linear system reformulation (eqs. (26)–(27))**: vectors
   `α^n = (k / 2) M⁻¹ g^n` and `β^n = (k / 2) g^n`, rank-1 perturbed step matrix
   `A^n = I + α^n (β^n)ᵀ`, right-hand side `b^n`, and bidirectional equivalence
   `isExplicitQuadStep_iff_linearSystem` when `k ≠ 0` and `IsUnit M`.
3. **Closed-form Sherman–Morrison inversion (Section 3.3)**: explicit rank-1 inverse
   `shermanMorrisonInverse α β = I - (1 + β ⬝ᵥ α)⁻¹ α βᵀ`, invertibility `1 ≤ 1 + (β^n)ᵀ α^n`
   whenever `M.PosDef`, closed-form explicit updates `explicitNextCoord`, `explicitNextMomentum`,
   `explicitNextPsi`, and verification `isExplicitQuadStep_explicitNext`.
4. **Second-order initialization (eq. (19), Section 3.3)**: Störmer–Verlet initial coordinate
   `svInitCoord1` and second-order auxiliary scalar initialization `quadInitPsiHalf`.
5. **Exact numerical energy conservation and unconditional stability (eq. (32))**:
   stepwise conservation `quadHamiltonian_step_eq` for symmetric `M` and arbitrary direction vectors
   `g`, trajectory conservation `quadHamiltonian_along_explicitQuadTrajectory`, and unconditional
   spectral momentum bound `norm_momentum_le_along_explicitQuadTrajectory` for all step sizes `k`.
6. **Generalisations (eqs. (43)–(44), gauge-shift regularisation)**: exact energy
   conservation for arbitrary coordinate updates (`IsGenPosQuadStep`), variable time steps
   (`IsVarStepQuadStep`), potential gauge-shift regularisation `V ↦ V + ε` (`ε > 0`), and a
   concrete two-step `EuclideanSpace ℝ (Fin 2)` witness starting from `V(q 0) = 0`.

## Main declarations

* `explicitStepAlpha`, `explicitStepBeta`, `explicitStepMatrix`, `explicitStepRhs`.
* `IsExplicitQuadStep`, `IsExplicitQuadTrajectory`, `isExplicitQuadStep_iff_linearSystem`.
* `shermanMorrisonInverse`, `shermanMorrisonInverse_mul`, `mul_shermanMorrisonInverse`,
  `isUnit_one_add_vecMulVec`, `inv_one_add_vecMulVec_eq`, `shermanMorrison_mulVec`,
  `one_le_one_add_beta_dot_alpha`, `explicitNextCoord`, `explicitNextMomentum`,
  `explicitNextPsi`, `isExplicitQuadStep_explicitNext`.
* `quadInitPsiHalf`.
* `quadHamiltonian_step_eq`, `quadHamiltonian_along_explicitQuadTrajectory`,
  `norm_momentum_le_along_explicitQuadTrajectory`.
* `IsGenPosQuadStep`, `genPosQuadStep_energy_conserved`, `IsVarStepQuadStep`,
  `varStepQuadStep_energy_conserved`, `isExplicitQuadStep_regExplicitNext`,
  `exists_explicitIntegrator_fin_two_witness`.

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* Section 3.3:
  * eqs. (23)–(24): `IsExplicitQuadStep`, `IsExplicitQuadTrajectory`.
  * eqs. (26)–(27): `explicitStepAlpha`, `explicitStepBeta`,
    `explicitStepMatrix`, `explicitStepRhs`, `isExplicitQuadStep_iff_linearSystem`.
  * eq. (19) & Section 3.3 (`ψ^{1/2}`): `svInitCoord1`, `quadInitPsiHalf`.
  * Section 3.3 (Sherman–Morrison): `shermanMorrisonInverse`, `shermanMorrisonInverse_mul`,
    `mul_shermanMorrisonInverse`, `isUnit_one_add_vecMulVec`, `inv_one_add_vecMulVec_eq`,
    `shermanMorrison_mulVec`, `one_le_one_add_beta_dot_alpha`, `explicitNextCoord`,
    `explicitNextMomentum`, `explicitNextPsi`, `isExplicitQuadStep_explicitNext`.
  * eq. (32): `quadHamiltonian_step_eq`,
    `quadHamiltonian_along_explicitQuadTrajectory`,
    `norm_momentum_le_along_explicitQuadTrajectory`.
* Section 3.5 (Remarks 3–5):
  * Remark 3 (eq. (43)): `isExplicitQuadStep_iff_fd4`, `IsGenPosQuadStep`,
    `genPosQuadStep_energy_conserved`.
  * Remark 4 (eq. (44)): `IsVarStepQuadStep`, `varStepQuadStep_energy_conserved`,
    `norm_momentum_le_of_varStepQuadStep`.
  * Remark 5 (Regularisation): `isExplicitQuadStep_regExplicitNext`,
    `exists_explicitIntegrator_fin_two_witness`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2206_12391

section InnerHelpers

variable {ι : Type*} [Fintype ι]

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

end InnerHelpers

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dot (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = dotProduct u.ofLp (A *ᵥ v.ofLp) := by
  change ⟪WithLp.toLp 2 u.ofLp, A.toEuclideanLin (WithLp.toLp 2 v.ofLp)⟫_ℝ = _
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
    RCLike.inner_apply', RCLike.conj_to_real, dotProduct]

private lemma isSymm_inv {M : Matrix ι ι ℝ} (hM : M.IsSymm) : M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

private lemma toEuclideanLin_inv_apply {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i; change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

private lemma inv_toEuclideanLin_apply {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ ι) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i; change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

private lemma vecMulVec_toEuclideanLin_apply (u v w : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  ext i
  change ((Matrix.vecMulVec u.ofLp v.ofLp) *ᵥ w.ofLp) i = (⟪v, w⟫_ℝ • u).ofLp i
  rw [Matrix.vecMulVec_mulVec, inner_eq_dotProduct]
  simp [mul_comm]

private lemma one_add_vecMulVec_toEuclideanLin_apply (u v w : EuclideanSpace ℝ ι) :
    (1 + Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = w + ⟪v, w⟫_ℝ • u := by
  ext i
  change ((1 + Matrix.vecMulVec u.ofLp v.ofLp) *ᵥ w.ofLp) i = w.ofLp i + ⟪v, w⟫_ℝ * u.ofLp i
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  exact congr_arg (w.ofLp i + ·) (congr_arg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i)
    (vecMulVec_toEuclideanLin_apply u v w))

private lemma one_sub_vecMulVec_toEuclideanLin_apply (u v w : EuclideanSpace ℝ ι) :
    (1 - Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = w - ⟪v, w⟫_ℝ • u := by
  ext i
  change ((1 - Matrix.vecMulVec u.ofLp v.ofLp) *ᵥ w.ofLp) i = w.ofLp i - ⟪v, w⟫_ℝ * u.ofLp i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  exact congr_arg (w.ofLp i - ·) (congr_arg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i)
    (vecMulVec_toEuclideanLin_apply u v w))

private lemma quadHamiltonian_step_energy_diff {M : Matrix ι ι ℝ} (hM : M.IsSymm) {k : ℝ}
    {g pPrev pNext : EuclideanSpace ℝ ι} {ψPrev ψNext : ℝ}
    (hp : pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g)
    (hψ : ψNext = ψPrev + (k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ) :
    quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev := by
  have hsym := inner_toEuclideanLin_symm (isSymm_inv hM) pPrev pNext
  have hkin : kineticEnergy M pNext - kineticEnergy M pPrev =
      (1 / 2 : ℝ) * ⟪pNext + pPrev, M⁻¹.toEuclideanLin (pNext - pPrev)⟫_ℝ := by
    rw [kineticEnergy_def, kineticEnergy_def, map_sub, inner_add_left, inner_sub_right,
      inner_sub_right, hsym, real_inner_comm (M⁻¹.toEuclideanLin pPrev) pNext]
    ring
  have hp_sub : pNext - pPrev = -((k / 2 : ℝ) * (ψNext + ψPrev)) • g := by
    rw [hp]; simp [sub_eq_add_neg]
  have hin : ⟪pNext + pPrev, M⁻¹.toEuclideanLin g⟫_ℝ =
      ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ := by
    rw [inner_toEuclideanLin_symm (isSymm_inv hM) (pNext + pPrev) g,
      real_inner_comm (M⁻¹.toEuclideanLin (pNext + pPrev)) g]
  have hkin2 : kineticEnergy M pNext - kineticEnergy M pPrev =
      -((1 / 2 : ℝ) * (ψNext + ψPrev)) *
        ((k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ) := by
    rw [hkin, hp_sub, map_smul, real_inner_smul_right, hin]
    ring
  have hψ_sub : (k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ = ψNext - ψPrev := by
    linarith
  rw [quadHamiltonian_def, quadHamiltonian_def]
  have htot : (kineticEnergy M pNext + (1 / 2 : ℝ) * ψNext ^ 2) -
      (kineticEnergy M pPrev + (1 / 2 : ℝ) * ψPrev ^ 2) = 0 := by
    calc (kineticEnergy M pNext + (1 / 2 : ℝ) * ψNext ^ 2) -
          (kineticEnergy M pPrev + (1 / 2 : ℝ) * ψPrev ^ 2)
        = (kineticEnergy M pNext - kineticEnergy M pPrev) +
            ((1 / 2 : ℝ) * ψNext ^ 2 - (1 / 2 : ℝ) * ψPrev ^ 2) := by ring
      _ = -((1 / 2 : ℝ) * (ψNext + ψPrev)) * (ψNext - ψPrev) +
            ((1 / 2 : ℝ) * ψNext ^ 2 - (1 / 2 : ℝ) * ψPrev ^ 2) := by rw [hkin2, hψ_sub]
      _ = 0 := by ring
  linarith

end Helpers

/-! ### 1. Linear System Formulation and Explicit Step Definitions (Section 3.3) -/

section StepDefinitions

section BetaDef

variable {ι : Type*}

/-- Auxiliary vector `β^n = (k / 2) g^n` in eq. (27). -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitStepBeta (k : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (k / 2 : ℝ) • g

theorem explicitStepBeta_def (k : ℝ) (g : EuclideanSpace ℝ ι) :
    explicitStepBeta k g = (k / 2 : ℝ) • g := rfl

@[simp] theorem explicitStepBeta_zero_step (g : EuclideanSpace ℝ ι) :
    explicitStepBeta 0 g = 0 := by simp [explicitStepBeta_def]

@[simp] theorem explicitStepBeta_zero_vec (k : ℝ) :
    explicitStepBeta k (0 : EuclideanSpace ℝ ι) = 0 := by simp [explicitStepBeta_def]

end BetaDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary vector `α^n = (k / 2) M⁻¹ g^n` in eq. (27). -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitStepAlpha (M : Matrix ι ι ℝ) (k : ℝ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (k / 2 : ℝ) • M⁻¹.toEuclideanLin g

theorem explicitStepAlpha_def (M : Matrix ι ι ℝ) (k : ℝ) (g : EuclideanSpace ℝ ι) :
    explicitStepAlpha M k g = (k / 2 : ℝ) • M⁻¹.toEuclideanLin g := rfl

@[simp] theorem explicitStepAlpha_zero_step (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    explicitStepAlpha M 0 g = 0 := by simp [explicitStepAlpha_def]

@[simp] theorem explicitStepAlpha_zero_vec (M : Matrix ι ι ℝ) (k : ℝ) :
    explicitStepAlpha M k 0 = 0 := by simp [explicitStepAlpha_def]

/-- Rank-1 perturbed step matrix `A^n = I + α^n (β^n)ᵀ` in eq. (27). -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitStepMatrix (M : Matrix ι ι ℝ) (k : ℝ)
    (g : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 + Matrix.vecMulVec (explicitStepAlpha M k g).ofLp (explicitStepBeta k g).ofLp

theorem explicitStepMatrix_def (M : Matrix ι ι ℝ) (k : ℝ) (g : EuclideanSpace ℝ ι) :
    explicitStepMatrix M k g =
      1 + Matrix.vecMulVec (explicitStepAlpha M k g).ofLp (explicitStepBeta k g).ofLp := rfl

@[simp] theorem explicitStepMatrix_apply (M : Matrix ι ι ℝ) (k : ℝ)
    (g : EuclideanSpace ℝ ι) (i j : ι) :
    explicitStepMatrix M k g i j =
      (1 : Matrix ι ι ℝ) i j +
        (explicitStepAlpha M k g).ofLp i * (explicitStepBeta k g).ofLp j := rfl

@[simp] theorem explicitStepMatrix_zero_step (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    explicitStepMatrix M 0 g = 1 := by
  ext i j; simp [explicitStepMatrix_apply, explicitStepAlpha_zero_step]

@[simp] theorem explicitStepMatrix_zero_vec (M : Matrix ι ι ℝ) (k : ℝ) :
    explicitStepMatrix M k 0 = 1 := by
  ext i j; simp [explicitStepMatrix_apply, explicitStepAlpha_zero_vec]

/-- Matrix-vector action `(A^n) *ᵥ v = v + ((β^n) ⬝ᵥ v) • α^n`. -/
theorem explicitStepMatrix_mulVec (M : Matrix ι ι ℝ) (k : ℝ)
    (g : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    explicitStepMatrix M k g *ᵥ v =
      v + dotProduct (explicitStepBeta k g).ofLp v • (explicitStepAlpha M k g).ofLp := by
  rw [explicitStepMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

/-- Right-hand side vector `b^n = 2 q^n - 2 k α^n ψ^{n-1/2} - (I - α^n (β^n)ᵀ) q^{n-1}` in
eq. (27). -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitStepRhs (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur : EuclideanSpace ℝ ι) (ψPrev : ℝ) : EuclideanSpace ℝ ι :=
  (2 : ℝ) • qCur - (2 * k * ψPrev) • explicitStepAlpha M k g -
    (1 - Matrix.vecMulVec (explicitStepAlpha M k g).ofLp
      (explicitStepBeta k g).ofLp).toEuclideanLin qPrev

theorem explicitStepRhs_def (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur : EuclideanSpace ℝ ι) (ψPrev : ℝ) :
    explicitStepRhs M k g qPrev qCur ψPrev =
      (2 : ℝ) • qCur - (2 * k * ψPrev) • explicitStepAlpha M k g -
        (1 - Matrix.vecMulVec (explicitStepAlpha M k g).ofLp
          (explicitStepBeta k g).ofLp).toEuclideanLin qPrev := rfl

/-- Single time-interleaved quadratised update step eqs. (23a)–(23c) advancing
`(qPrev, qCur, pPrev, ψPrev)` (`(q^{n-1}, q^n, p^{n-1/2}, ψ^{n-1/2})`) to
`(qNext, pNext, ψNext)` (`(q^{n+1}, p^{n+1/2}, ψ^{n+1/2})`) using auxiliary gradient `g = g^n`. -/
@[expose, nolint defsWithUnderscore]
def IsExplicitQuadStep (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) : Prop :=
  qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev ∧
    qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
    pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
    ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ

theorem isExplicitQuadStep_def (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext =
      (qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev ∧
        qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ) := rfl

@[simp] theorem isExplicitQuadStep_iff (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext ↔
      qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev ∧
        qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ := Iff.rfl

/-- Discrete trajectory predicate for eq. (23) over `n : ℕ`.
Index convention:
* `q n` approximates `q(n k)` (`q 0 = q^0`, `q 1 = q^1`, `q (n + 2) = q^{n+1}`),
* `p (n + 1)` approximates `p((n + 1/2) k)` (`p 1 = p^{1/2}`, `p (n + 2) = p^{n+1/2}`),
* `ψ (n + 1)` approximates `ψ((n + 1/2) k)` (`ψ 1 = ψ^{1/2}`, `ψ (n + 2) = ψ^{n+1/2}`),
* `g (n + 1)` is the auxiliary direction vector `g^n` at step `n`. -/
@[expose, nolint defsWithUnderscore]
def IsExplicitQuadTrajectory (M : Matrix ι ι ℝ) (k : ℝ)
    (g q p : ℕ → EuclideanSpace ℝ ι) (ψ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, IsExplicitQuadStep M k (g (n + 1)) (q n) (q (n + 1)) (q (n + 2))
    (p (n + 1)) (p (n + 2)) (ψ (n + 1)) (ψ (n + 2))

theorem isExplicitQuadTrajectory_def (M : Matrix ι ι ℝ) (k : ℝ)
    (g q p : ℕ → EuclideanSpace ℝ ι) (ψ : ℕ → ℝ) :
    IsExplicitQuadTrajectory M k g q p ψ =
      (∀ n : ℕ, IsExplicitQuadStep M k (g (n + 1)) (q n) (q (n + 1)) (q (n + 2))
        (p (n + 1)) (p (n + 2)) (ψ (n + 1)) (ψ (n + 2))) := rfl

@[simp] theorem isExplicitQuadTrajectory_iff (M : Matrix ι ι ℝ) (k : ℝ)
    (g q p : ℕ → EuclideanSpace ℝ ι) (ψ : ℕ → ℝ) :
    IsExplicitQuadTrajectory M k g q p ψ ↔
      ∀ n : ℕ, IsExplicitQuadStep M k (g (n + 1)) (q n) (q (n + 1)) (q (n + 2))
        (p (n + 1)) (p (n + 2)) (ψ (n + 1)) (ψ (n + 2)) := Iff.rfl

/-- Equivalence eq. (26) between `IsExplicitQuadStep` and the linear update system
`A^n q^{n+1} = b^n` when `k ≠ 0` and `IsUnit M`. -/
theorem isExplicitQuadStep_iff_linearSystem {M : Matrix ι ι ℝ} (hM : IsUnit M) {k : ℝ}
    (hk : k ≠ 0) (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext ↔
      qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev ∧
        (explicitStepMatrix M k g).toEuclideanLin qNext =
          explicitStepRhs M k g qPrev qCur ψPrev ∧
        pNext = (1 / k : ℝ) • M.toEuclideanLin (qNext - qCur) ∧
        ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ := by
  have hlin_eq : (explicitStepMatrix M k g).toEuclideanLin qNext =
      explicitStepRhs M k g qPrev qCur ψPrev ↔
      qNext = (2 : ℝ) • qCur - qPrev -
        (k * (2 * ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ)) •
          explicitStepAlpha M k g := by
    rw [explicitStepMatrix_def, explicitStepRhs_def, one_add_vecMulVec_toEuclideanLin_apply,
      one_sub_vecMulVec_toEuclideanLin_apply]
    have hb_next : ⟪explicitStepBeta k g, qNext⟫_ℝ • explicitStepAlpha M k g =
        ((k / 2 : ℝ) * ⟪g, qNext⟫_ℝ) • explicitStepAlpha M k g := by
      rw [explicitStepBeta_def, real_inner_smul_left]
    have hb_prev : ⟪explicitStepBeta k g, qPrev⟫_ℝ • explicitStepAlpha M k g =
        ((k / 2 : ℝ) * ⟪g, qPrev⟫_ℝ) • explicitStepAlpha M k g := by
      rw [explicitStepBeta_def, real_inner_smul_left]
    rw [hb_next, hb_prev]
    constructor
    · intro h
      have hsub : qNext = (2 : ℝ) • qCur - (2 * k * ψPrev) • explicitStepAlpha M k g -
          (qPrev - ((k / 2 : ℝ) * ⟪g, qPrev⟫_ℝ) • explicitStepAlpha M k g) -
          ((k / 2 : ℝ) * ⟪g, qNext⟫_ℝ) • explicitStepAlpha M k g :=
        eq_sub_of_add_eq h
      rw [inner_sub_right]
      have hcomb : (k * (2 * ψPrev + (1 / 2 : ℝ) * (⟪g, qNext⟫_ℝ - ⟪g, qPrev⟫_ℝ))) •
            explicitStepAlpha M k g =
          (2 * k * ψPrev) • explicitStepAlpha M k g +
            ((k / 2 : ℝ) * ⟪g, qNext⟫_ℝ) • explicitStepAlpha M k g -
            ((k / 2 : ℝ) * ⟪g, qPrev⟫_ℝ) • explicitStepAlpha M k g := by
        module
      rw [hcomb]
      nth_rw 1 [hsub]
      abel
    · intro h
      rw [inner_sub_right] at h
      have hcomb : (k * (2 * ψPrev + (1 / 2 : ℝ) * (⟪g, qNext⟫_ℝ - ⟪g, qPrev⟫_ℝ))) •
            explicitStepAlpha M k g =
          (2 * k * ψPrev) • explicitStepAlpha M k g +
            ((k / 2 : ℝ) * ⟪g, qNext⟫_ℝ) • explicitStepAlpha M k g -
            ((k / 2 : ℝ) * ⟪g, qPrev⟫_ℝ) • explicitStepAlpha M k g := by
        module
      rw [hcomb] at h
      nth_rw 1 [h]
      abel
  have hkin_iff : qNext = qCur + k • M⁻¹.toEuclideanLin pNext ↔
      pNext = (1 / k : ℝ) • M.toEuclideanLin (qNext - qCur) := by
    constructor
    · intro hq
      have hdiff : qNext - qCur = k • M⁻¹.toEuclideanLin pNext := sub_eq_iff_eq_add'.mpr hq
      rw [hdiff, map_smul, toEuclideanLin_inv_apply hM, smul_smul, one_div_mul_cancel hk, one_smul]
    · intro hp
      rw [hp, map_smul, inv_toEuclideanLin_apply hM, smul_smul, mul_one_div_cancel hk, one_smul,
        add_sub_cancel]
  constructor
  · rintro ⟨hPrev, hNext, hp, hψ⟩
    refine ⟨hPrev, hlin_eq.mpr ?_, hkin_iff.mp hNext, hψ⟩
    have hsum : 2 * ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ = ψNext + ψPrev := by linarith
    rw [hsum, explicitStepAlpha_def, smul_smul, hNext, hPrev, hp, map_sub, map_smul]
    module
  · rintro ⟨hPrev, hLin, hp, hψ⟩
    have hNext := hkin_iff.mpr hp
    refine ⟨hPrev, hNext, ?_, hψ⟩
    have hq2 := hlin_eq.mp hLin
    have hsum : 2 * ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ = ψNext + ψPrev := by linarith
    rw [hsum, explicitStepAlpha_def, smul_smul] at hq2
    have hdiff : qNext - qCur =
        k • M⁻¹.toEuclideanLin (pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g) := by
      rw [hq2, hPrev, map_sub, map_smul]
      module
    rw [hp, hdiff, map_smul, toEuclideanLin_inv_apply hM, smul_smul, one_div_mul_cancel hk,
      one_smul]

end StepDefinitions

/-! ### 2. Sherman–Morrison Rank-1 Inversion and Explicit Update (Eq. (28)) -/

section ShermanMorrison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form Sherman–Morrison rank-1 inverse `I - (1 + β ⬝ᵥ α)⁻¹ α βᵀ` of `I + α βᵀ`
(eq. (28)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def shermanMorrisonInverse (α β : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (1 + dotProduct β α)⁻¹ • Matrix.vecMulVec α β

theorem shermanMorrisonInverse_def (α β : ι → ℝ) :
    shermanMorrisonInverse α β =
      1 - (1 + dotProduct β α)⁻¹ • Matrix.vecMulVec α β := rfl

@[simp] theorem shermanMorrisonInverse_apply (α β : ι → ℝ) (i j : ι) :
    shermanMorrisonInverse α β i j =
      (1 : Matrix ι ι ℝ) i j - (1 + dotProduct β α)⁻¹ * (α i * β j) := rfl

/-- Left inverse identity `(I - (1 + β ⬝ᵥ α)⁻¹ α βᵀ)(I + α βᵀ) = I` when `1 + β ⬝ᵥ α ≠ 0`. -/
theorem shermanMorrisonInverse_mul {α β : ι → ℝ} (hd : 1 + dotProduct β α ≠ 0) :
    shermanMorrisonInverse α β * (1 + Matrix.vecMulVec α β) = 1 := by
  rw [shermanMorrisonInverse_def, sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
  have hcoef : (1 : ℝ) - (1 + dotProduct β α)⁻¹ -
      (1 + dotProduct β α)⁻¹ * dotProduct β α = 0 := by
    field_simp [hd]
    ring
  calc 1 + Matrix.vecMulVec α β -
        ((1 + dotProduct β α)⁻¹ • Matrix.vecMulVec α β +
          ((1 + dotProduct β α)⁻¹ * dotProduct β α) • Matrix.vecMulVec α β)
      = 1 + ((1 : ℝ) - (1 + dotProduct β α)⁻¹ -
          (1 + dotProduct β α)⁻¹ * dotProduct β α) • Matrix.vecMulVec α β := by
        module
    _ = 1 := by rw [hcoef, zero_smul, add_zero]

/-- Right inverse identity `(I + α βᵀ)(I - (1 + β ⬝ᵥ α)⁻¹ α βᵀ) = I` when `1 + β ⬝ᵥ α ≠ 0`. -/
theorem mul_shermanMorrisonInverse {α β : ι → ℝ} (hd : 1 + dotProduct β α ≠ 0) :
    (1 + Matrix.vecMulVec α β) * shermanMorrisonInverse α β = 1 := by
  rw [shermanMorrisonInverse_def, mul_sub, mul_one, add_mul, one_mul, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
  have hcoef : (1 : ℝ) - (1 + dotProduct β α)⁻¹ -
      (1 + dotProduct β α)⁻¹ * dotProduct β α = 0 := by
    field_simp [hd]
    ring
  calc 1 + Matrix.vecMulVec α β -
        ((1 + dotProduct β α)⁻¹ • Matrix.vecMulVec α β +
          ((1 + dotProduct β α)⁻¹ * dotProduct β α) • Matrix.vecMulVec α β)
      = 1 + ((1 : ℝ) - (1 + dotProduct β α)⁻¹ -
          (1 + dotProduct β α)⁻¹ * dotProduct β α) • Matrix.vecMulVec α β := by
        module
    _ = 1 := by rw [hcoef, zero_smul, add_zero]

/-- Nonsingularity `IsUnit (I + α βᵀ)` whenever `1 + β ⬝ᵥ α ≠ 0`. -/
theorem isUnit_one_add_vecMulVec {α β : ι → ℝ} (hd : 1 + dotProduct β α ≠ 0) :
    IsUnit (1 + Matrix.vecMulVec α β) := by
  refine (Matrix.sherman_morrison_isUnit_iff isUnit_one α β).mpr ?_
  simpa only [inv_one, Matrix.one_mulVec] using hd

/-- Exact matrix inverse `(I + α βᵀ)⁻¹ = shermanMorrisonInverse α β` when `1 + β ⬝ᵥ α ≠ 0`. -/
theorem inv_one_add_vecMulVec_eq {α β : ι → ℝ} (hd : 1 + dotProduct β α ≠ 0) :
    (1 + Matrix.vecMulVec α β)⁻¹ = shermanMorrisonInverse α β := by
  rw [Matrix.sherman_morrison_inv isUnit_one (by simpa [inv_one, Matrix.one_mulVec] using hd),
    shermanMorrisonInverse_def]
  simp [inv_one, Matrix.one_mulVec, Matrix.vecMul_one]

/-- `O(N)` matrix-vector evaluation
`(shermanMorrisonInverse α β) *ᵥ b = b - ((β ⬝ᵥ b) / (1 + β ⬝ᵥ α)) • α`. -/
theorem shermanMorrison_mulVec (α β b : ι → ℝ) :
    shermanMorrisonInverse α β *ᵥ b =
      b - (dotProduct β b / (1 + dotProduct β α)) • α := by
  rw [shermanMorrisonInverse_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, div_eq_inv_mul, mul_comm]

/-- Lower bound `1 ≤ 1 + (β^n) ⬝ᵥ (α^n)` whenever `M` is symmetric positive definite. -/
theorem one_le_one_add_beta_dot_alpha {M : Matrix ι ι ℝ} (hM : M.PosDef) (k : ℝ)
    (g : EuclideanSpace ℝ ι) :
    1 ≤ 1 + dotProduct (explicitStepBeta k g).ofLp (explicitStepAlpha M k g).ofLp := by
  have hquad : 0 ≤ dotProduct g.ofLp (M⁻¹ *ᵥ g.ofLp) := by
    simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg g.ofLp
  have hdot : dotProduct (explicitStepBeta k g).ofLp (explicitStepAlpha M k g).ofLp =
      (k / 2 : ℝ) ^ 2 * dotProduct g.ofLp (M⁻¹ *ᵥ g.ofLp) := by
    change dotProduct ((k / 2 : ℝ) • g.ofLp) ((k / 2 : ℝ) • (M⁻¹ *ᵥ g.ofLp)) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hdot]
  have hnonneg : 0 ≤ (k / 2 : ℝ) ^ 2 * dotProduct g.ofLp (M⁻¹ *ᵥ g.ofLp) := by positivity
  linarith

/-- Nonsingularity `IsUnit (explicitStepMatrix M k g)` whenever `M.PosDef`. -/
theorem isUnit_explicitStepMatrix {M : Matrix ι ι ℝ} (hM : M.PosDef) (k : ℝ)
    (g : EuclideanSpace ℝ ι) : IsUnit (explicitStepMatrix M k g) :=
  isUnit_one_add_vecMulVec (by linarith [one_le_one_add_beta_dot_alpha hM k g])

/-- Closed-form explicit coordinate update `q^{n+1} = (A^n)⁻¹ b^n` using Sherman–Morrison. -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitNextCoord (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur : EuclideanSpace ℝ ι) (ψPrev : ℝ) : EuclideanSpace ℝ ι :=
  (shermanMorrisonInverse (explicitStepAlpha M k g).ofLp
    (explicitStepBeta k g).ofLp).toEuclideanLin
    (explicitStepRhs M k g qPrev qCur ψPrev)

theorem explicitNextCoord_def (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur : EuclideanSpace ℝ ι) (ψPrev : ℝ) :
    explicitNextCoord M k g qPrev qCur ψPrev =
      (shermanMorrisonInverse (explicitStepAlpha M k g).ofLp
        (explicitStepBeta k g).ofLp).toEuclideanLin
        (explicitStepRhs M k g qPrev qCur ψPrev) := rfl

/-- Closed-form explicit momentum update `p^{n+1/2} = (1 / k) M (q^{n+1} - q^n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitNextMomentum (M : Matrix ι ι ℝ) (k : ℝ)
    (qCur qNext : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / k : ℝ) • M.toEuclideanLin (qNext - qCur)

theorem explicitNextMomentum_def (M : Matrix ι ι ℝ) (k : ℝ)
    (qCur qNext : EuclideanSpace ℝ ι) :
    explicitNextMomentum M k qCur qNext = (1 / k : ℝ) • M.toEuclideanLin (qNext - qCur) := rfl

/-- Closed-form explicit auxiliary scalar update
`ψ^{n+1/2} = ψ^{n-1/2} + (1 / 2) ⟪g^n, q^{n+1} - q^{n-1}⟫_ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def explicitNextPsi (g qPrev qNext : EuclideanSpace ℝ ι) (ψPrev : ℝ) : ℝ :=
  ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ

omit [DecidableEq ι] in
theorem explicitNextPsi_def (g qPrev qNext : EuclideanSpace ℝ ι) (ψPrev : ℝ) :
    explicitNextPsi g qPrev qNext ψPrev = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ := rfl

/-- Verification that the closed-form Sherman–Morrison explicit update satisfies
`IsExplicitQuadStep` whenever `M.PosDef`, `k ≠ 0`, and `qCur = qPrev + k • M⁻¹ pPrev`. -/
theorem isExplicitQuadStep_explicitNext {M : Matrix ι ι ℝ} (hM : M.PosDef) {k : ℝ} (hk : k ≠ 0)
    (g qPrev qCur pPrev : EuclideanSpace ℝ ι) (ψPrev : ℝ)
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev) :
    let qNext := explicitNextCoord M k g qPrev qCur ψPrev
    let pNext := explicitNextMomentum M k qCur qNext
    let ψNext := explicitNextPsi g qPrev qNext ψPrev
    IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext := by
  intro qNext pNext ψNext
  rw [isExplicitQuadStep_iff_linearSystem hM.isUnit hk]
  refine ⟨hPrev, ?_, rfl, rfl⟩
  have hd : 1 + dotProduct (explicitStepBeta k g).ofLp (explicitStepAlpha M k g).ofLp ≠ 0 := by
    linarith [one_le_one_add_beta_dot_alpha hM k g]
  ext i
  change ((explicitStepMatrix M k g) *ᵥ
      ((shermanMorrisonInverse (explicitStepAlpha M k g).ofLp
        (explicitStepBeta k g).ofLp) *ᵥ
        (explicitStepRhs M k g qPrev qCur ψPrev).ofLp)) i =
    (explicitStepRhs M k g qPrev qCur ψPrev).ofLp i
  rw [Matrix.mulVec_mulVec, explicitStepMatrix_def, mul_shermanMorrisonInverse hd,
    Matrix.one_mulVec]

end ShermanMorrison

/-! ### 3. Second-Order Initialization (eq. (19), Section 3.3) -/

section Initialization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second-order auxiliary scalar initialization
`ψ^{1/2} = √(2 V(q^(0))) + (k / 2) ⟪g(q^(0)), M⁻¹ p^(0)⟫_ℝ` (Section 3.3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadInitPsiHalf (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (p₀ q₀ : EuclideanSpace ℝ ι) : ℝ :=
  quadPsi V q₀ + (k / 2 : ℝ) * ⟪quadGrad V q₀, M⁻¹.toEuclideanLin p₀⟫_ℝ

theorem quadInitPsiHalf_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (p₀ q₀ : EuclideanSpace ℝ ι) :
    quadInitPsiHalf M V k p₀ q₀ =
      quadPsi V q₀ + (k / 2 : ℝ) * ⟪quadGrad V q₀, M⁻¹.toEuclideanLin p₀⟫_ℝ := rfl

@[simp] theorem quadInitPsiHalf_zero_step (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p₀ q₀ : EuclideanSpace ℝ ι) :
    quadInitPsiHalf M V 0 p₀ q₀ = quadPsi V q₀ := by simp [quadInitPsiHalf_def]

/-- Expanded square-root form of `quadInitPsiHalf` matching Section 3.3 verbatim. -/
theorem quadInitPsiHalf_eq_sqrt (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (p₀ q₀ : EuclideanSpace ℝ ι) :
    quadInitPsiHalf M V k p₀ q₀ =
      Real.sqrt (2 * V q₀) +
        (k / (2 * Real.sqrt (2 * V q₀))) * ⟪gradient V q₀, M⁻¹.toEuclideanLin p₀⟫_ℝ := by
  rw [quadInitPsiHalf_def, quadPsi_def, quadGrad_def, real_inner_smul_left]
  ring

end Initialization

/-! ### 4. Exact Energy Conservation and Unconditional Stability (eq. (32)) -/

section EnergyAndStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rewrite equivalence between `IsExplicitQuadStep` (eq. (23)) and the velocity-increment
form eq. (43). -/
theorem isExplicitQuadStep_iff_fd4 (M : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext ↔
      qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev ∧
        qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ := by
  constructor
  · rintro ⟨hPrev, hNext, hp, hψ⟩
    refine ⟨hPrev, hNext, hp, ?_⟩
    have hdiff : qNext - qPrev = k • M⁻¹.toEuclideanLin (pNext + pPrev) := by
      rw [hNext, hPrev, map_add, smul_add]; module
    rw [hψ, hdiff, real_inner_smul_right]; ring
  · rintro ⟨hPrev, hNext, hp, hψ⟩
    refine ⟨hPrev, hNext, hp, ?_⟩
    have hdiff : qNext - qPrev = k • M⁻¹.toEuclideanLin (pNext + pPrev) := by
      rw [hNext, hPrev, map_add, smul_add]; module
    rw [hψ, hdiff, real_inner_smul_right]; ring

/-- Exact stepwise conservation `H_quad(p^{n+1/2}, ψ^{n+1/2}) = H_quad(p^{n-1/2}, ψ^{n-1/2})`
(eq. (32)) along any `IsExplicitQuadStep` for symmetric `M` and arbitrary `g`. -/
theorem quadHamiltonian_step_eq {M : Matrix ι ι ℝ} (hM : M.IsSymm) {k : ℝ}
    {g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι} {ψPrev ψNext : ℝ}
    (hStep : IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext) :
    quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev := by
  obtain ⟨_, _, hp, hψ⟩ := (isExplicitQuadStep_iff_fd4 M k g qPrev qCur qNext pPrev pNext
    ψPrev ψNext).mp hStep
  exact quadHamiltonian_step_energy_diff hM hp hψ

/-- Exact conservation of `quadHamiltonian` across all time steps `n : ℕ` along any
`IsExplicitQuadTrajectory` when `M` is symmetric. -/
theorem quadHamiltonian_along_explicitQuadTrajectory {M : Matrix ι ι ℝ} (hM : M.IsSymm) {k : ℝ}
    {g q p : ℕ → EuclideanSpace ℝ ι} {ψ : ℕ → ℝ}
    (hTraj : IsExplicitQuadTrajectory M k g q p ψ) (n : ℕ) :
    quadHamiltonian M (p (n + 1)) (ψ (n + 1)) = quadHamiltonian M (p 1) (ψ 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [quadHamiltonian_step_eq hM (hTraj m), ih]

/-- Unconditional spectral momentum bound `‖p^{n+1/2}‖ ≤ √(2 λ_max(M) H_quad(p^{1/2}, ψ^{1/2}))`
for all `n : ℕ` and all step sizes `k : ℝ` when `M` is symmetric positive definite. -/
theorem norm_momentum_le_along_explicitQuadTrajectory [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {k : ℝ} {g q p : ℕ → EuclideanSpace ℝ ι} {ψ : ℕ → ℝ}
    (hTraj : IsExplicitQuadTrajectory M k g q p ψ) (n : ℕ) :
    ‖p (n + 1)‖ ≤
      Real.sqrt (2 * hM.isHermitian.isSymm.maxEigenvalue * quadHamiltonian M (p 1) (ψ 1)) := by
  refine (norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy hM (p (n + 1))).trans
    (Real.sqrt_le_sqrt ?_)
  have hle : kineticEnergy M (p (n + 1)) ≤ quadHamiltonian M (p 1) (ψ 1) := by
    rw [← quadHamiltonian_along_explicitQuadTrajectory hM.isHermitian.isSymm hTraj n,
      quadHamiltonian_def]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ψ (n + 1) ^ 2 := by positivity
    linarith
  exact mul_le_mul_of_nonneg_left hle (by positivity [hM.maxEigenvalue_pos])

end EnergyAndStability

/-! ### 5. Remarks 3, 4, 5: Generalised Updates, Variable Time Steps, Regularisation -/

section Remarks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Remark 3 (eq. (43)): quadratised step with an arbitrary position update rule `qUpdate`
coupled to eqs. (43b) and (43c). -/
@[expose, nolint defsWithUnderscore]
def IsGenPosQuadStep (M : Matrix ι ι ℝ) (k : ℝ)
    (qUpdate : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) : Prop :=
  qNext = qUpdate qPrev qCur pPrev pNext ∧
    pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
    ψNext = ψPrev + (k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ

theorem isGenPosQuadStep_def (M : Matrix ι ι ℝ) (k : ℝ)
    (qUpdate : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsGenPosQuadStep M k qUpdate g qPrev qCur qNext pPrev pNext ψPrev ψNext =
      (qNext = qUpdate qPrev qCur pPrev pNext ∧
        pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ) := rfl

@[simp] theorem isGenPosQuadStep_iff (M : Matrix ι ι ℝ) (k : ℝ)
    (qUpdate : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsGenPosQuadStep M k qUpdate g qPrev qCur qNext pPrev pNext ψPrev ψNext ↔
      qNext = qUpdate qPrev qCur pPrev pNext ∧
        pNext = pPrev - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (k / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ := Iff.rfl

/-- Remark 3 energy conservation: `quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev`
holds for ANY coordinate update `qUpdate` and ANY direction vector `g` when `M` is symmetric. -/
theorem genPosQuadStep_energy_conserved {M : Matrix ι ι ℝ} (hM : M.IsSymm) {k : ℝ}
    {qUpdate : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι} {ψPrev ψNext : ℝ}
    (hStep : IsGenPosQuadStep M k qUpdate g qPrev qCur qNext pPrev pNext ψPrev ψNext) :
    quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev :=
  quadHamiltonian_step_energy_diff hM hStep.2.1 hStep.2.2

/-- Remark 4 (eq. (44)): variable-time-step quadratised update with coordinate step
`kStep = k^{n+1/2} = t^{n+1} - t^n` and momentum/scalar step
`kHalf = k^n = t^{n+1/2} - t^{n-1/2}`. -/
@[expose, nolint defsWithUnderscore]
def IsVarStepQuadStep (M : Matrix ι ι ℝ) (kStep kHalf : ℝ)
    (g qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) : Prop :=
  qNext = qCur + kStep • M⁻¹.toEuclideanLin pNext ∧
    pNext = pPrev - ((kHalf / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
    ψNext = ψPrev + (kHalf / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ

theorem isVarStepQuadStep_def (M : Matrix ι ι ℝ) (kStep kHalf : ℝ)
    (g qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsVarStepQuadStep M kStep kHalf g qCur qNext pPrev pNext ψPrev ψNext =
      (qNext = qCur + kStep • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - ((kHalf / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (kHalf / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ) := rfl

@[simp] theorem isVarStepQuadStep_iff (M : Matrix ι ι ℝ) (kStep kHalf : ℝ)
    (g qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsVarStepQuadStep M kStep kHalf g qCur qNext pPrev pNext ψPrev ψNext ↔
      qNext = qCur + kStep • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - ((kHalf / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (kHalf / 2 : ℝ) * ⟪g, M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ := Iff.rfl

/-- Remark 4 exact energy conservation:
`quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev` for arbitrary variable time steps
`kStep, kHalf : ℝ` when `M` is symmetric. -/
theorem varStepQuadStep_energy_conserved {M : Matrix ι ι ℝ} (hM : M.IsSymm) {kStep kHalf : ℝ}
    {g qCur qNext pPrev pNext : EuclideanSpace ℝ ι} {ψPrev ψNext : ℝ}
    (hStep : IsVarStepQuadStep M kStep kHalf g qCur qNext pPrev pNext ψPrev ψNext) :
    quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev :=
  quadHamiltonian_step_energy_diff hM hStep.2.1 hStep.2.2

/-- Remark 4 unconditional momentum stability bound for variable time steps when `M.PosDef`. -/
theorem norm_momentum_le_of_varStepQuadStep [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {kStep kHalf : ℝ} {g qCur qNext pPrev pNext : EuclideanSpace ℝ ι} {ψPrev ψNext : ℝ}
    (hStep : IsVarStepQuadStep M kStep kHalf g qCur qNext pPrev pNext ψPrev ψNext) :
    ‖pNext‖ ≤
      Real.sqrt (2 * hM.isHermitian.isSymm.maxEigenvalue * quadHamiltonian M pPrev ψPrev) := by
  refine (norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy hM pNext).trans
    (Real.sqrt_le_sqrt ?_)
  have hle : kineticEnergy M pNext ≤ quadHamiltonian M pPrev ψPrev := by
    rw [← varStepQuadStep_energy_conserved hM.isHermitian.isSymm hStep, quadHamiltonian_def]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ψNext ^ 2 := by positivity
    linarith
  exact mul_le_mul_of_nonneg_left hle (by positivity [hM.maxEigenvalue_pos])

/-- Remark 5 (Regularisation `V ↦ V + ε`): evaluating `g = quadGrad (shiftedPotential V ε) qCur`
preserves exact Sherman–Morrison explicit solvability and energy conservation. -/
theorem isExplicitQuadStep_regExplicitNext {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (V : EuclideanSpace ℝ ι → ℝ) (ε k : ℝ) (hk : k ≠ 0)
    (qPrev qCur pPrev : EuclideanSpace ℝ ι) (ψPrev : ℝ)
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev) :
    let g := quadGrad (shiftedPotential V ε) qCur
    let qNext := explicitNextCoord M k g qPrev qCur ψPrev
    let pNext := explicitNextMomentum M k qCur qNext
    let ψNext := explicitNextPsi g qPrev qNext ψPrev
    IsExplicitQuadStep M k g qPrev qCur qNext pPrev pNext ψPrev ψNext ∧
      quadHamiltonian M pNext ψNext = quadHamiltonian M pPrev ψPrev := by
  intro g qNext pNext ψNext
  have hStep := isExplicitQuadStep_explicitNext hM hk g qPrev qCur pPrev ψPrev hPrev
  exact ⟨hStep, quadHamiltonian_step_eq hM.isHermitian.isSymm hStep⟩

end Remarks

/-! ### 6. Concrete Two-Step Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private def coupledMassOscillatorK : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private lemma isSymm_coupledMassOscillatorK : coupledMassOscillatorK.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [coupledMassOscillatorK, eq_comm]

private lemma posSemidef_coupledMassOscillatorK : coupledMassOscillatorK.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_coupledMassOscillatorK) fun c ↦ ?_
  rw [star_trivial]
  have hq : dotProduct c (coupledMassOscillatorK *ᵥ c) =
      c 0 ^ 2 + c 1 ^ 2 + (c 0 - c 1) ^ 2 := by
    simp [coupledMassOscillatorK, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hq]; positivity

/-- Concrete two-step witness on `EuclideanSpace ℝ (Fin 2)`: executes two explicit
Sherman–Morrison steps on a coupled two-mass oscillator (`K = !![2, -1; -1, 2]`, `M = 1`) from
`q 0 = 0` where `V(q 0) = 0` (requiring regularisation `ε = 1 > 0`), showing nontrivial motion
(`q 2 ≠ q 1`, `p 2 ≠ p 1`) and exact conservation of `quadHamiltonian` across both steps. -/
theorem exists_explicitIntegrator_fin_two_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (k ε : ℝ) (q₀ q₁ q₂ q₃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) (ψ₁ ψ₂ ψ₃ : ℝ),
      M.PosDef ∧ 0 < k ∧ 0 < ε ∧
      V q₀ = 0 ∧ 0 < shiftedPotential V ε q₀ ∧
      q₁ = svInitCoord1 M k q₀ p₁ ∧
      ψ₁ = quadInitPsiHalf M (shiftedPotential V ε) k p₁ q₀ ∧
      q₂ ≠ q₁ ∧ p₂ ≠ p₁ ∧
      IsExplicitQuadStep M k (quadGrad (shiftedPotential V ε) q₁) q₀ q₁ q₂ p₁ p₂ ψ₁ ψ₂ ∧
      IsExplicitQuadStep M k (quadGrad (shiftedPotential V ε) q₂) q₁ q₂ q₃ p₂ p₃ ψ₂ ψ₃ ∧
      quadHamiltonian M p₂ ψ₂ = quadHamiltonian M p₁ ψ₁ ∧
      quadHamiltonian M p₃ ψ₃ = quadHamiltonian M p₁ ψ₁ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := stiffnessEnergy coupledMassOscillatorK
  let k : ℝ := 1 / 2
  let ε : ℝ := 1
  let q₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let q₁ := svInitCoord1 M k q₀ p₁
  let ψ₁ := quadInitPsiHalf M (shiftedPotential V ε) k p₁ q₀
  let g₁ := quadGrad (shiftedPotential V ε) q₁
  let q₂ := explicitNextCoord M k g₁ q₀ q₁ ψ₁
  let p₂ := explicitNextMomentum M k q₁ q₂
  let ψ₂ := explicitNextPsi g₁ q₀ q₂ ψ₁
  let g₂ := quadGrad (shiftedPotential V ε) q₂
  let q₃ := explicitNextCoord M k g₂ q₁ q₂ ψ₂
  let p₃ := explicitNextMomentum M k q₂ q₃
  let ψ₃ := explicitNextPsi g₂ q₁ q₃ ψ₂
  have hM : M.PosDef := Matrix.PosDef.one
  have hk : k ≠ 0 := by norm_num [k]
  have hPrev0 : q₁ = q₀ + k • M⁻¹.toEuclideanLin p₁ := svInitCoord1_def M k q₀ p₁
  have hStep0 : IsExplicitQuadStep M k g₁ q₀ q₁ q₂ p₁ p₂ ψ₁ ψ₂ :=
    isExplicitQuadStep_explicitNext hM hk g₁ q₀ q₁ p₁ ψ₁ hPrev0
  have hStep1 : IsExplicitQuadStep M k g₂ q₁ q₂ q₃ p₂ p₃ ψ₂ ψ₃ :=
    isExplicitQuadStep_explicitNext hM hk g₂ q₁ q₂ p₂ ψ₂ hStep0.2.1
  have hE1 : quadHamiltonian M p₂ ψ₂ = quadHamiltonian M p₁ ψ₁ :=
    quadHamiltonian_step_eq hM.isHermitian.isSymm hStep0
  have hE2 : quadHamiltonian M p₃ ψ₃ = quadHamiltonian M p₁ ψ₁ :=
    (quadHamiltonian_step_eq hM.isHermitian.isSymm hStep1).trans hE1
  have hq₁_eq : q₁ = WithLp.toLp 2 ![1 / 2, -1 / 2] := by
    ext i
    change q₁.ofLp i = (![1 / 2, -1 / 2] : Fin 2 → ℝ) i
    rw [hPrev0]
    fin_cases i <;>
      simp [q₀, M, k, p₁, Matrix.toEuclideanLin]; norm_num
  have hVq₁ : V q₁ = 3 / 4 := by
    rw [hq₁_eq]; change stiffnessEnergy coupledMassOscillatorK _ = 3 / 4
    rw [stiffnessEnergy_eq_dotProduct]
    simp [coupledMassOscillatorK, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hgrad_q₁ : gradient (shiftedPotential V ε) q₁ = WithLp.toLp 2 ![3 / 2, -3 / 2] := by
    rw [gradient_shiftedPotential]
    change gradient (stiffnessEnergy coupledMassOscillatorK) q₁ = _
    rw [gradient_stiffnessEnergy isSymm_coupledMassOscillatorK, hq₁_eq]
    ext i
    change (coupledMassOscillatorK *ᵥ (![1 / 2, -1 / 2] : Fin 2 → ℝ)) i =
      (![3 / 2, -3 / 2] : Fin 2 → ℝ) i
    fin_cases i <;>
      simp [coupledMassOscillatorK, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hg₁_eq : g₁ = WithLp.toLp 2 ![3 / (2 * Real.sqrt (7 / 2)),
      -3 / (2 * Real.sqrt (7 / 2))] := by
    change quadGrad (shiftedPotential V ε) q₁ = _
    rw [quadGrad_def, hgrad_q₁, shiftedPotential_def, hVq₁]
    have hnum : 2 * (3 / 4 + ε) = 7 / 2 := by norm_num [ε]
    rw [hnum]
    ext i
    fin_cases i
    · change (1 / Real.sqrt (7 / 2)) * (3 / 2 : ℝ) = 3 / (2 * Real.sqrt (7 / 2))
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7)]
      field_simp
    · change (1 / Real.sqrt (7 / 2)) * (-3 / 2 : ℝ) = -3 / (2 * Real.sqrt (7 / 2))
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7)]
      field_simp
  have hψ₁_eq : ψ₁ = Real.sqrt 2 := by
    have hV0 : V q₀ = 0 := stiffnessEnergy_zero _
    change quadInitPsiHalf M (shiftedPotential V ε) k p₁ q₀ = _
    simp only [quadInitPsiHalf_def]
    have hgrad0 : gradient (shiftedPotential V ε) q₀ = 0 := by
      rw [gradient_shiftedPotential]
      change gradient (stiffnessEnergy coupledMassOscillatorK) q₀ = 0
      rw [gradient_stiffnessEnergy isSymm_coupledMassOscillatorK]
      ext i; simp [q₀]
    rw [quadGrad_def, hgrad0, smul_zero, inner_zero_left, mul_zero, add_zero, quadPsi_def,
      shiftedPotential_def, hV0, zero_add]
    norm_num [ε]
  have hq₂_ne : q₂ ≠ q₁ := by
    intro hq_eq
    have hp₂_zero : p₂ = 0 := by simp [p₂, explicitNextMomentum_def, hq_eq]
    have hψ₂_eq : ψ₂ = Real.sqrt 2 + 3 / (4 * Real.sqrt (7 / 2)) := by
      rw [hStep0.2.2.2, hψ₁_eq, hq_eq, hq₁_eq, hg₁_eq]
      simp only [q₀, sub_zero, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hp₂_eq := hStep0.2.2.1
    rw [hp₂_zero, hψ₁_eq, hψ₂_eq, hg₁_eq] at hp₂_eq
    have hcoord0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hp₂_eq
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply, p₁, k, smul_eq_mul,
      Matrix.cons_val_zero] at hcoord0
    have hrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrt7_gt : 9 / 5 < Real.sqrt (7 / 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hrt7_pos : 0 < Real.sqrt (7 / 2) := by linarith
    have hfrac1 : 3 / (4 * Real.sqrt (7 / 2)) < 5 / 12 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hfrac2 : 3 / (2 * Real.sqrt (7 / 2)) < 5 / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsum_nonneg : 0 ≤ Real.sqrt 2 + 3 / (4 * Real.sqrt (7 / 2)) + Real.sqrt 2 := by
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      positivity
    nlinarith
  have hp₂_ne : p₂ ≠ p₁ := by
    intro hp_eq
    have hq₂_eq : q₂ = q₁ + k • M⁻¹.toEuclideanLin p₁ := by rw [hStep0.2.1, hp_eq]
    have hq₂_sub : q₂ - q₀ = (2 * k) • M⁻¹.toEuclideanLin p₁ := by
      rw [hq₂_eq, hPrev0]; module
    have hψ₂_eq : ψ₂ = Real.sqrt 2 + 3 / (2 * Real.sqrt (7 / 2)) := by
      rw [hStep0.2.2.2, hψ₁_eq, hq₂_sub, hg₁_eq]
      have hMinv : M⁻¹.toEuclideanLin p₁ = p₁ := by ext i; simp [M, p₁]
      rw [hMinv, inner_eq_dotProduct]
      simp [p₁, dotProduct, Fin.sum_univ_two, k]
      ring
    have hp₂_eq := hStep0.2.2.1
    rw [hp_eq, hψ₁_eq, hψ₂_eq, hg₁_eq] at hp₂_eq
    have hcoord0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hp₂_eq
    simp only [PiLp.sub_apply, PiLp.smul_apply, p₁, k, smul_eq_mul,
      Matrix.cons_val_zero] at hcoord0
    have hsq_pos : 0 < Real.sqrt (7 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hpos_prod : 0 < 1 / 2 / 2 * (Real.sqrt 2 + 3 / (2 * Real.sqrt (7 / 2)) + Real.sqrt 2) *
        (3 / (2 * Real.sqrt (7 / 2))) := by
      have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    linarith
  refine ⟨M, V, k, ε, q₀, q₁, q₂, q₃, p₁, p₂, p₃, ψ₁, ψ₂, ψ₃,
    hM, by norm_num [k], by norm_num [ε], stiffnessEnergy_zero _,
    shiftedPotential_pos (stiffnessEnergy_nonneg posSemidef_coupledMassOscillatorK)
      (by norm_num [ε]) q₀,
    rfl, rfl, hq₂_ne, hp₂_ne, hStep0, hStep1, hE1, hE2⟩

end Witness

end Papers.arxiv_2206_12391
