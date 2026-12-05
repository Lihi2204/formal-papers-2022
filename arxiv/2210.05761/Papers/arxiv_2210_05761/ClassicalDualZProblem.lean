module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.ClassicalZProblem
public import Papers.arxiv_2210_05761.ContinuumPeriodicConductivity

/-!
# Classical Dual Z-Problems, Schur Identities, and the Thomson Minimization Principle

Dual Hilbert-space `Z`-problems, alternative `2 × 2` Schur-complement representations, matrically
coupled `3 × 3` Banachiewicz identities, the direct `Z`-problem duality proof, the Thomson
minimization principle, Voigt–Reuss operator bounds, and continuum periodic `L²` specialization
from Section II of Beard, Stefan, Viator Jr., and Welters (2023), *"Effective operators and their
variational principles for discrete electrical network problems"* (`arXiv:2210.05761`), formalized
under standard Lean axioms.

## Main declarations

* **Dual `Z`-problem & swapped blocks**: `zBlock00_swap23`--`zBlock22_swap23`,
  `IsDualZSolution`, `IsDualEffectiveOp`, `dualClassicalEffectiveOp`, `dualClassicalZSol`.
* **Alternative Schur representation**: `IsOrthogonalTriple.equivUpperLeftWithLp`,
  `zBlockUpperRight`, `zBlockLowerLeft`, `zBlock2x2`, `classicalZSchurComp11`,
  `classicalZSchurComp11_eq_blockOp`, `blockEntry11_classicalZSchurComp11`,
  `classicalZSchurCompUpperLeft`.
* **Dual solvability & coupled Banachiewicz identities**: `existsUnique_dualZSolution_of_isUnit`,
  `existsUnique_dualEffectiveOp_of_isUnit`, `corDualClassicalZProblem`,
  `isUnit_zBlock22_ringInverse_iff_isUnit_zBlockUpperLeft`,
  `isUnit_zBlock11_iff_isUnit_zBlockUpperLeft_swap23_ringInverse`,
  `effectiveAndDualEffective_isUnit_tfae`,
  `dualClassicalEffectiveOp_eq_ringInverse_classicalEffectiveOp`,
  `isDualEffectiveOp_ringInverse_classicalEffectiveOp_direct`,
  `existsUnique_isDualEffectiveOp_direct`.
* **Thomson principle, bounds & continuum `L²` specialization**: `isLeast_inner_thomson`,
  `isLeast_re_inner_thomson`, `inner_add_ringInverse_eq_iff`,
  `existsUnique_isSymmetric_thomsonMin`, `classicalEffectiveOp_bounds`,
  `exists_thomson_printedMinimizer_counterexample`, `continuum_dirichlet_thomson_and_bounds`,
  `exists_continuum_dualVariational_witness_dim2`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `\label{DefDualZProb}`--`\label{DefDualZProbDefEffOp}`, `\label{DefOfSigmaInvSubblocks}`
  (`aipsamp.tex`, lines 488--513, 606--618): Section 1.
* `\label{PropAltReprEffOp}` (`aipsamp.tex`, lines 563--604): Section 2.
* `\label{CorDualThmMainClassicalZProbEffOp}`,
  `\label{LemEffDualOpsFundamPropertiesDualEffOpAsSchurComplFormula}` (lines 619--625): Section 3.
* `\label{PropEffDualOpsFundamProperties}`, and
  Remark (`aipsamp.tex`, lines 628--742): Section 4.
* `\label{ThmClassicalThomMinPrin}`, `\label{ClassicalUpperLowerBddsEffOp}` (`aipsamp.tex`,
  lines 349--366, 526--531): Sections 5--6.

## Formalization Notes

* `\label{ThmClassicalThomMinPrin}` (`aipsamp.tex`, line 356) prints the Thomson minimizer as
  `J = -σ₂₂⁻¹ σ₂₀ J₀` using blocks of `σ` rather than `σ⁻¹`. Duality on `(H, U, J, E, σ⁻¹)` yields
  `J = -((σ⁻¹)₂₂)⁻¹ (σ⁻¹)₂₀ J₀` (`inner_add_ringInverse_eq_iff`,
  `re_inner_add_ringInverse_eq_iff`), while `exists_thomson_printedMinimizer_counterexample`
  disproves `-σ₂₂⁻¹ σ₂₀ J₀` on `EuclideanSpace 𝕜 (Fin 3)` with tridiagonal
  `σ = [[2, 1, 0], [1, 2, 1], [0, 1, 2]]`.
-/

public section
noncomputable section

open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule

section ClassicalDualTheory

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {U E J : Submodule 𝕜 H}

private lemma isUnit_ringInverse_of_isUnit' {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    IsUnit (Ring.inverse x) := by obtain ⟨u, rfl⟩ := hx; rw [Ring.inverse_unit]; exact u⁻¹.isUnit

private lemma ringInverse_ringInverse_of_isUnit' {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    Ring.inverse (Ring.inverse x) = x := by
  obtain ⟨u, rfl⟩ := hx; rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- When `0 ≤ T` and `T` is invertible, `Ring.inverse T` is positive semidefinite and invertible. -/
theorem ringInverse_nonneg_and_isUnit_of_nonneg_of_isUnit
    {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    {T : E₁ →L[𝕜] E₁} (hT : 0 ≤ T) (hTu : IsUnit T) :
    0 ≤ Ring.inverse T ∧ IsUnit (Ring.inverse T) :=
  ⟨(IsStrictlyPositive.iff_of_unital.mpr ⟨hT, hTu⟩).ringInverse.nonneg,
    isUnit_ringInverse_of_isUnit' hTu⟩

variable (hH : IsOrthogonalTriple U E J)

/-! ### Section 1: Dual `Z`-Problem and Swapped Block Calculus -/

theorem zBlock00_swap23 (τ : H →L[𝕜] H) : zBlock00 hH.swap23 τ = zBlock00 hH τ := rfl
theorem zBlock01_swap23 (τ : H →L[𝕜] H) : zBlock01 hH.swap23 τ = zBlock02 hH τ := rfl
theorem zBlock02_swap23 (τ : H →L[𝕜] H) : zBlock02 hH.swap23 τ = zBlock01 hH τ := rfl
theorem zBlock10_swap23 (τ : H →L[𝕜] H) : zBlock10 hH.swap23 τ = zBlock20 hH τ := rfl
theorem zBlock11_swap23 (τ : H →L[𝕜] H) : zBlock11 hH.swap23 τ = zBlock22 hH τ := rfl
theorem zBlock12_swap23 (τ : H →L[𝕜] H) : zBlock12 hH.swap23 τ = zBlock21 hH τ := rfl
theorem zBlock20_swap23 (τ : H →L[𝕜] H) : zBlock20 hH.swap23 τ = zBlock10 hH τ := rfl
theorem zBlock21_swap23 (τ : H →L[𝕜] H) : zBlock21 hH.swap23 τ = zBlock12 hH τ := rfl
theorem zBlock22_swap23 (τ : H →L[𝕜] H) : zBlock22 hH.swap23 τ = zBlock11 hH τ := rfl

/-- The upper-left `2 × 2` block of `τ` for `H = U ⊕⊥ J ⊕⊥ E` is `[[τ₀₀, τ₀₂], [τ₂₀, τ₂₂]]`. -/
theorem zBlockUpperLeft_swap23 (τ : H →L[𝕜] H) :
    zBlockUpperLeft hH.swap23 τ =
      blockOp (zBlock00 hH τ) (zBlock02 hH τ) (zBlock20 hH τ) (zBlock22 hH τ) := by
  rw [zBlockUpperLeft_def]; rfl

/-- Block `3 × 3` operator matrix `[τ_{ij}]_{i,j=0,2,1}` with respect to `H = U ⊕⊥ J ⊕⊥ E`. -/
theorem conj_equivWithLp_swap23 (τ : H →L[𝕜] H) :
    (hH.swap23.equivWithLp : H →L[𝕜] WithLp 2 (↥U × WithLp 2 (↥J × ↥E))) ∘L τ ∘L
        (hH.swap23.equivWithLp.symm : WithLp 2 (↥U × WithLp 2 (↥J × ↥E)) →L[𝕜] H) =
      blockOp3 (zBlock00 hH τ) (zBlock02 hH τ) (zBlock01 hH τ)
        (zBlock20 hH τ) (zBlock22 hH τ) (zBlock21 hH τ)
        (zBlock10 hH τ) (zBlock12 hH τ) (zBlock11 hH τ) :=
  conj_equivWithLp_eq_blockOp3 hH.swap23 τ

/-- A triple `(E₀, J', E') ∈ ↥U × ↥J × ↥E` solves the dual `Z`-problem `(H, U, J, E, σ⁻¹)` at
`J₀ ∈ ↥U` when `(E₀ : H) + E' = Ring.inverse σ (J₀ + J')`. -/
def IsDualZSolution (σ : H →L[𝕜] H) (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) : Prop :=
  IsZSolution hH.swap23 (Ring.inverse σ) J₀ sol

theorem isDualZSolution_def (σ : H →L[𝕜] H) (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsDualZSolution hH σ J₀ sol = IsZSolution hH.swap23 (Ring.inverse σ) J₀ sol := by
  rw [IsDualZSolution]

@[simp, grind =]
theorem isDualZSolution_iff (σ : H →L[𝕜] H) (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsDualZSolution hH σ J₀ sol ↔
      (sol.1 : H) + (sol.2.2 : H) = Ring.inverse σ ((J₀ : H) + (sol.2.1 : H)) := by
  rw [IsDualZSolution, isZSolution_iff]

/-- When `σ` is invertible, `(E₀, J', E')` solves the dual `Z`-problem at `J₀` iff
`σ (E₀ + E') = J₀ + J'`. -/
theorem isDualZSolution_iff_apply_eq {σ : H →L[𝕜] H} (hσ : IsUnit σ) (J₀ : ↥U)
    (sol : ↥U × ↥J × ↥E) :
    IsDualZSolution hH σ J₀ sol ↔ σ ((sol.1 : H) + (sol.2.2 : H)) = (J₀ : H) + (sol.2.1 : H) := by
  rw [isDualZSolution_iff]
  exact ⟨fun h ↦ by rw [h]; exact DFunLike.congr_fun (Ring.mul_inverse_cancel σ hσ) _,
    fun h ↦ by rw [← h]; exact (DFunLike.congr_fun (Ring.inverse_mul_cancel σ hσ) _).symm⟩

/-- Block-system form of the dual `Z`-problem equation in terms of
`zBlock.. hH (Ring.inverse σ)`. -/
theorem isDualZSolution_iff_blocks (σ : H →L[𝕜] H) (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsDualZSolution hH σ J₀ sol ↔
      zBlock00 hH (Ring.inverse σ) J₀ + zBlock02 hH (Ring.inverse σ) sol.2.1 = sol.1 ∧
      zBlock20 hH (Ring.inverse σ) J₀ + zBlock22 hH (Ring.inverse σ) sol.2.1 = 0 ∧
      zBlock10 hH (Ring.inverse σ) J₀ + zBlock12 hH (Ring.inverse σ) sol.2.1 = sol.2.2 := by
  rw [IsDualZSolution, isZSolution_iff_blocks]; rfl

/-- A bounded operator `τ_* : ↥U →L[𝕜] ↥U` is a dual effective operator `(σ⁻¹)_{*'}` when
`E₀ = τ_* J₀` for every dual solution `(E₀, J', E')` at `J₀`. -/
def IsDualEffectiveOp (σ : H →L[𝕜] H) (τ_star : ↥U →L[𝕜] ↥U) : Prop :=
  IsEffectiveOp hH.swap23 (Ring.inverse σ) τ_star

theorem isDualEffectiveOp_def (σ : H →L[𝕜] H) (τ_star : ↥U →L[𝕜] ↥U) :
    IsDualEffectiveOp hH σ τ_star = IsEffectiveOp hH.swap23 (Ring.inverse σ) τ_star := by
  rw [IsDualEffectiveOp]

theorem isDualEffectiveOp_iff_dualZSolution (σ : H →L[𝕜] H) (τ_star : ↥U →L[𝕜] ↥U) :
    IsDualEffectiveOp hH σ τ_star ↔
      ∀ (J₀ E₀ : ↥U) (J' : ↥J) (E' : ↥E),
        IsDualZSolution hH σ J₀ (E₀, J', E') → E₀ = τ_star J₀ := by
  rw [IsDualEffectiveOp, isEffectiveOp_iff]
  exact forall₄_congr fun _ _ _ _ ↦ by rw [isDualZSolution_def]

@[simp, grind =]
theorem isDualEffectiveOp_iff (σ : H →L[𝕜] H) (τ_star : ↥U →L[𝕜] ↥U) :
    IsDualEffectiveOp hH σ τ_star ↔
      ∀ (J₀ E₀ : ↥U) (J' : ↥J) (E' : ↥E),
        (E₀ : H) + (E' : H) = Ring.inverse σ ((J₀ : H) + (J' : H)) → E₀ = τ_star J₀ := by
  rw [isDualEffectiveOp_iff_dualZSolution]; simp only [isDualZSolution_iff]

/-- Classical Schur-complement effective operator
`(σ⁻¹)_{*'} = (σ⁻¹)₀₀ - (σ⁻¹)₀₂ ∘L ((σ⁻¹)₂₂)⁻¹ ∘L (σ⁻¹)₂₀` of the dual `Z`-problem. -/
def dualClassicalEffectiveOp (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥U :=
  classicalEffectiveOp hH.swap23 (Ring.inverse σ)

theorem dualClassicalEffectiveOp_def (σ : H →L[𝕜] H) :
    dualClassicalEffectiveOp hH σ = classicalEffectiveOp hH.swap23 (Ring.inverse σ) := by
  rw [dualClassicalEffectiveOp]

theorem dualClassicalEffectiveOp_eq_sub (σ : H →L[𝕜] H) :
    dualClassicalEffectiveOp hH σ =
      zBlock00 hH (Ring.inverse σ) -
        zBlock02 hH (Ring.inverse σ) ∘L Ring.inverse (zBlock22 hH (Ring.inverse σ)) ∘L
          zBlock20 hH (Ring.inverse σ) := by
  rw [dualClassicalEffectiveOp, classicalEffectiveOp_eq_sub]; rfl

@[simp, grind =]
theorem dualClassicalEffectiveOp_apply (σ : H →L[𝕜] H) (J₀ : ↥U) :
    dualClassicalEffectiveOp hH σ J₀ =
      zBlock00 hH (Ring.inverse σ) J₀ -
        zBlock02 hH (Ring.inverse σ)
          (Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀)) := by
  rw [dualClassicalEffectiveOp_eq_sub]; rfl

/-- Classical solution triple `(E₀, J', E') ∈ ↥U × ↥J × ↥E` of the dual `Z`-problem at `J₀ ∈ ↥U`. -/
def dualClassicalZSol (σ : H →L[𝕜] H) (J₀ : ↥U) : ↥U × ↥J × ↥E :=
  classicalZSol hH.swap23 (Ring.inverse σ) J₀

theorem dualClassicalZSol_def (σ : H →L[𝕜] H) (J₀ : ↥U) :
    dualClassicalZSol hH σ J₀ = classicalZSol hH.swap23 (Ring.inverse σ) J₀ := by
  rw [dualClassicalZSol]

@[simp, grind =] theorem dualClassicalZSol_fst (σ : H →L[𝕜] H) (J₀ : ↥U) :
    (dualClassicalZSol hH σ J₀).1 = dualClassicalEffectiveOp hH σ J₀ := by
  rw [dualClassicalZSol, classicalZSol_fst, dualClassicalEffectiveOp]

@[simp, grind =] theorem dualClassicalZSol_snd_fst (σ : H →L[𝕜] H) (J₀ : ↥U) :
    (dualClassicalZSol hH σ J₀).2.1 =
      -Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀) := by
  rw [dualClassicalZSol, classicalZSol_snd_fst]; rfl

@[simp, grind =] theorem dualClassicalZSol_snd_snd (σ : H →L[𝕜] H) (J₀ : ↥U) :
    (dualClassicalZSol hH σ J₀).2.2 =
      zBlock10 hH (Ring.inverse σ) J₀ -
        zBlock12 hH (Ring.inverse σ)
          (Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀)) := by
  rw [dualClassicalZSol, classicalZSol_snd_snd]; rfl

/-! ### Section 2: Coupled `2 × 2` Block Representation & Alternative Schur Complement -/

omit [CompleteSpace H] in
private def withLpProdAssoc {E₀ E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₀] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂] :
    WithLp 2 (E₀ × WithLp 2 (E₁ × E₂)) ≃ₗᵢ[𝕜] WithLp 2 (WithLp 2 (E₀ × E₁) × E₂) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.fst), p.snd.snd)
  invFun q := WithLp.toLp 2 (q.fst.fst, WithLp.toLp 2 (q.fst.snd, q.snd))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact add_assoc _ _ _

/-- Unitary equivalence `H ≃ₗᵢ[𝕜] WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J)` for `H = (U ⊕⊥ E) ⊕⊥ J`. -/
def IsOrthogonalTriple.equivUpperLeftWithLp : H ≃ₗᵢ[𝕜] WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J) :=
  hH.equivWithLp.trans withLpProdAssoc

theorem IsOrthogonalTriple.equivUpperLeftWithLp_def (x : H) :
    hH.equivUpperLeftWithLp x =
      WithLp.toLp 2 (WithLp.toLp 2 (hH.orthoTo₀ x, hH.orthoTo₁ x), hH.orthoTo₂ x) := by
  rw [IsOrthogonalTriple.equivUpperLeftWithLp]; rfl

@[simp, grind =] theorem IsOrthogonalTriple.equivUpperLeftWithLp_apply_fst_fst (x : H) :
    (hH.equivUpperLeftWithLp x).fst.fst = hH.orthoTo₀ x := by
  rw [hH.equivUpperLeftWithLp_def]; rfl

@[simp, grind =] theorem IsOrthogonalTriple.equivUpperLeftWithLp_apply_fst_snd (x : H) :
    (hH.equivUpperLeftWithLp x).fst.snd = hH.orthoTo₁ x := by
  rw [hH.equivUpperLeftWithLp_def]; rfl

@[simp, grind =] theorem IsOrthogonalTriple.equivUpperLeftWithLp_apply_snd (x : H) :
    (hH.equivUpperLeftWithLp x).snd = hH.orthoTo₂ x := by
  rw [hH.equivUpperLeftWithLp_def]; rfl

@[simp, grind =] theorem IsOrthogonalTriple.equivUpperLeftWithLp_symm_apply
    (q : WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J)) :
    hH.equivUpperLeftWithLp.symm q = (q.fst.fst : H) + (q.fst.snd : H) + (q.snd : H) := by
  rw [IsOrthogonalTriple.equivUpperLeftWithLp]; rfl

/-- Upper-right `2 × 1` column block `[σ₀₂; σ₁₂] : ↥J →L[𝕜] WithLp 2 (↥U × ↥E)` of `σ`. -/
def zBlockUpperRight (σ : H →L[𝕜] H) : ↥J →L[𝕜] WithLp 2 (↥U × ↥E) :=
  WithLp.inlL 2 𝕜 ↥U ↥E ∘L zBlock02 hH σ + WithLp.inrL 2 𝕜 ↥U ↥E ∘L zBlock12 hH σ

theorem zBlockUpperRight_def (σ : H →L[𝕜] H) :
    zBlockUpperRight hH σ =
      WithLp.inlL 2 𝕜 ↥U ↥E ∘L zBlock02 hH σ + WithLp.inrL 2 𝕜 ↥U ↥E ∘L zBlock12 hH σ := by
  rw [zBlockUpperRight]

@[simp, grind =] theorem zBlockUpperRight_apply (σ : H →L[𝕜] H) (j : ↥J) :
    zBlockUpperRight hH σ j = WithLp.toLp 2 (zBlock02 hH σ j, zBlock12 hH σ j) := by
  rw [zBlockUpperRight_def]; exact WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (zero_add _)

/-- Lower-left `1 × 2` row block `[σ₂₀, σ₂₁] : WithLp 2 (↥U × ↥E) →L[𝕜] ↥J` of `σ`. -/
def zBlockLowerLeft (σ : H →L[𝕜] H) : WithLp 2 (↥U × ↥E) →L[𝕜] ↥J :=
  zBlock20 hH σ ∘L WithLp.fstL 2 𝕜 ↥U ↥E + zBlock21 hH σ ∘L WithLp.sndL 2 𝕜 ↥U ↥E

theorem zBlockLowerLeft_def (σ : H →L[𝕜] H) :
    zBlockLowerLeft hH σ =
      zBlock20 hH σ ∘L WithLp.fstL 2 𝕜 ↥U ↥E + zBlock21 hH σ ∘L WithLp.sndL 2 𝕜 ↥U ↥E := by
  rw [zBlockLowerLeft]

@[simp, grind =] theorem zBlockLowerLeft_apply (σ : H →L[𝕜] H) (p : WithLp 2 (↥U × ↥E)) :
    zBlockLowerLeft hH σ p = zBlock20 hH σ p.fst + zBlock21 hH σ p.snd := by
  rw [zBlockLowerLeft_def]; rfl

/-- Partitioned `2 × 2` block operator on `WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J)`. -/
def zBlock2x2 (σ : H →L[𝕜] H) :
    WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J) →L[𝕜] WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J) :=
  blockOp (zBlockUpperLeft hH σ) (zBlockUpperRight hH σ) (zBlockLowerLeft hH σ) (zBlock22 hH σ)

theorem zBlock2x2_def (σ : H →L[𝕜] H) :
    zBlock2x2 hH σ = blockOp (zBlockUpperLeft hH σ) (zBlockUpperRight hH σ)
      (zBlockLowerLeft hH σ) (zBlock22 hH σ) := by rw [zBlock2x2]

@[simp, grind =] theorem blockEntry11_zBlock2x2 (σ : H →L[𝕜] H) :
    (zBlock2x2 hH σ).blockEntry11 = zBlockUpperLeft hH σ := by
  rw [zBlock2x2_def, blockEntry11_blockOp]

@[simp, grind =] theorem blockEntry12_zBlock2x2 (σ : H →L[𝕜] H) :
    (zBlock2x2 hH σ).blockEntry12 = zBlockUpperRight hH σ := by
  rw [zBlock2x2_def, blockEntry12_blockOp]

@[simp, grind =] theorem blockEntry21_zBlock2x2 (σ : H →L[𝕜] H) :
    (zBlock2x2 hH σ).blockEntry21 = zBlockLowerLeft hH σ := by
  rw [zBlock2x2_def, blockEntry21_blockOp]

@[simp, grind =] theorem blockEntry22_zBlock2x2 (σ : H →L[𝕜] H) :
    (zBlock2x2 hH σ).blockEntry22 = zBlock22 hH σ := by
  rw [zBlock2x2_def, blockEntry22_blockOp]

/-- Conjugating `σ` by `hH.equivUpperLeftWithLp` yields `zBlock2x2 hH σ`. -/
theorem conj_equivUpperLeftWithLp_eq_zBlock2x2 (σ : H →L[𝕜] H) :
    (hH.equivUpperLeftWithLp : H →L[𝕜] WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J)) ∘L σ ∘L
        (hH.equivUpperLeftWithLp.symm : WithLp 2 (WithLp 2 (↥U × ↥E) × ↥J) →L[𝕜] H) =
      zBlock2x2 hH σ := by
  ext q; apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_) ?_ <;>
    simp [zBlock2x2_def, map_add, add_assoc]

/-- Partitioned `2 × 2` block decomposition of `σ` on `WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E)` with
respect to `H = (U ⊕⊥ J) ⊕⊥ E`. -/
theorem conj_equivUpperLeftWithLp_swap23 (σ : H →L[𝕜] H) :
    (hH.swap23.equivUpperLeftWithLp : H →L[𝕜] WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E)) ∘L σ ∘L
        (hH.swap23.equivUpperLeftWithLp.symm :
          WithLp 2 (WithLp 2 (↥U × ↥J) × ↥E) →L[𝕜] H) =
      blockOp (blockOp (zBlock00 hH σ) (zBlock02 hH σ) (zBlock20 hH σ) (zBlock22 hH σ))
        (zBlockUpperRight hH.swap23 σ) (zBlockLowerLeft hH.swap23 σ) (zBlock11 hH σ) := by
  rw [conj_equivUpperLeftWithLp_eq_zBlock2x2, zBlock2x2_def, zBlockUpperLeft_swap23,
    zBlock22_swap23 hH]

/-- Classical Schur complement `σ / σ₁₁ : WithLp 2 (↥U × ↥J) →L[𝕜] WithLp 2 (↥U × ↥J)` of `σ` with
respect to `zBlock11 hH σ` and `H = (U ⊕⊥ J) ⊕⊥ E`. -/
def classicalZSchurComp11 (σ : H →L[𝕜] H) : WithLp 2 (↥U × ↥J) →L[𝕜] WithLp 2 (↥U × ↥J) :=
  opSchurComplement22 (zBlockUpperLeft hH.swap23 σ) (zBlockUpperRight hH.swap23 σ)
    (zBlockLowerLeft hH.swap23 σ) (Ring.inverse (zBlock11 hH σ))

theorem classicalZSchurComp11_def (σ : H →L[𝕜] H) :
    classicalZSchurComp11 hH σ =
      opSchurComplement22 (zBlockUpperLeft hH.swap23 σ) (zBlockUpperRight hH.swap23 σ)
        (zBlockLowerLeft hH.swap23 σ) (Ring.inverse (zBlock11 hH σ)) := by
  rw [classicalZSchurComp11]

/-- Explicit `2 × 2` block formula for `classicalZSchurComp11 hH σ` on `WithLp 2 (↥U × ↥J)`. -/
theorem classicalZSchurComp11_eq_blockOp (σ : H →L[𝕜] H) :
    classicalZSchurComp11 hH σ =
      blockOp
        (zBlock00 hH σ - zBlock01 hH σ ∘L Ring.inverse (zBlock11 hH σ) ∘L zBlock10 hH σ)
        (zBlock02 hH σ - zBlock01 hH σ ∘L Ring.inverse (zBlock11 hH σ) ∘L zBlock12 hH σ)
        (zBlock20 hH σ - zBlock21 hH σ ∘L Ring.inverse (zBlock11 hH σ) ∘L zBlock10 hH σ)
        (zBlock22 hH σ - zBlock21 hH σ ∘L Ring.inverse (zBlock11 hH σ) ∘L zBlock12 hH σ) := by
  ext p; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    · simp [classicalZSchurComp11_def, opSchurComplement22_apply, zBlockUpperLeft_swap23 hH,
        zBlockLowerLeft_apply, zBlockUpperRight_apply, zBlock02_swap23 hH, zBlock12_swap23 hH,
        zBlock20_swap23 hH, zBlock21_swap23 hH]
      abel

/-- The `(0, 0)` block entry `(σ / σ₁₁)₀₀` of `classicalZSchurComp11 hH σ` equals `σ_*`. -/
@[simp, grind =] theorem blockEntry11_classicalZSchurComp11 (σ : H →L[𝕜] H) :
    (classicalZSchurComp11 hH σ).blockEntry11 = classicalEffectiveOp hH σ := by
  rw [classicalZSchurComp11_eq_blockOp, blockEntry11_blockOp, classicalEffectiveOp_eq_sub]

/-- Alternative Schur-complement representation `(σ / σ₁₁)₀₀ = σ_*` when `σ₁₁` is invertible. -/
theorem isEffectiveOp_blockEntry11_classicalZSchurComp11 {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) :
    IsEffectiveOp hH σ (classicalZSchurComp11 hH σ).blockEntry11 ∧
      (classicalZSchurComp11 hH σ).blockEntry11 =
        zBlock00 hH σ - zBlock01 hH σ ∘L Ring.inverse (zBlock11 hH σ) ∘L zBlock10 hH σ := by
  rw [blockEntry11_classicalZSchurComp11]
  exact ⟨isEffectiveOp_classicalEffectiveOp hH h₁₁, classicalEffectiveOp_eq_sub hH σ⟩

/-- Lower-right Schur complement `σ / [σ_{ij}]_{i,j=0,1} : ↥J →L[𝕜] ↥J` on `(U ⊕⊥ E) ⊕⊥ J`. -/
def classicalZSchurCompUpperLeft (σ : H →L[𝕜] H) : ↥J →L[𝕜] ↥J :=
  opSchurComplement11 (Ring.inverse (zBlockUpperLeft hH σ)) (zBlockUpperRight hH σ)
    (zBlockLowerLeft hH σ) (zBlock22 hH σ)

theorem classicalZSchurCompUpperLeft_def (σ : H →L[𝕜] H) :
    classicalZSchurCompUpperLeft hH σ =
      opSchurComplement11 (Ring.inverse (zBlockUpperLeft hH σ)) (zBlockUpperRight hH σ)
        (zBlockLowerLeft hH σ) (zBlock22 hH σ) := by rw [classicalZSchurCompUpperLeft]

@[simp, grind =] theorem classicalZSchurCompUpperLeft_apply (σ : H →L[𝕜] H) (j : ↥J) :
    classicalZSchurCompUpperLeft hH σ j =
      zBlock22 hH σ j -
        zBlockLowerLeft hH σ (Ring.inverse (zBlockUpperLeft hH σ) (zBlockUpperRight hH σ j)) := by
  rw [classicalZSchurCompUpperLeft_def, opSchurComplement11_apply]

/-! ### Section 3: Dual Classical Solvability Corollary -/

theorem isDualZSolution_dualClassicalZSol {σ : H →L[𝕜] H}
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) (J₀ : ↥U) :
    IsDualZSolution hH σ J₀ (dualClassicalZSol hH σ J₀) := by
  rw [isDualZSolution_def, dualClassicalZSol_def]; exact isZSolution_classicalZSol hH.swap23 h₂₂ J₀

theorem isDualZSolution_iff_eq_dualClassicalZSol {σ : H →L[𝕜] H}
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) (J₀ : ↥U) (sol : ↥U × ↥J × ↥E) :
    IsDualZSolution hH σ J₀ sol ↔ sol = dualClassicalZSol hH σ J₀ := by
  rw [isDualZSolution_def, dualClassicalZSol_def]
  exact isZSolution_iff_eq_classicalZSol hH.swap23 h₂₂ J₀ sol

theorem existsUnique_dualZSolution_of_isUnit {σ : H →L[𝕜] H}
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) (J₀ : ↥U) :
    ∃! sol : ↥U × ↥J × ↥E, IsDualZSolution hH σ J₀ sol := by
  simp_rw [isDualZSolution_def]; exact existsUnique_zSolution_of_isUnit hH.swap23 h₂₂ J₀

theorem isDualEffectiveOp_dualClassicalEffectiveOp {σ : H →L[𝕜] H}
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    IsDualEffectiveOp hH σ (dualClassicalEffectiveOp hH σ) := by
  rw [isDualEffectiveOp_def, dualClassicalEffectiveOp_def]
  exact isEffectiveOp_classicalEffectiveOp hH.swap23 h₂₂

theorem isDualEffectiveOp_iff_eq_dualClassicalEffectiveOp {σ : H →L[𝕜] H}
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) (τ_star : ↥U →L[𝕜] ↥U) :
    IsDualEffectiveOp hH σ τ_star ↔ τ_star = dualClassicalEffectiveOp hH σ := by
  rw [isDualEffectiveOp_def, dualClassicalEffectiveOp_def]
  exact isEffectiveOp_iff_eq_classicalEffectiveOp hH.swap23 h₂₂ τ_star

theorem existsUnique_dualEffectiveOp_of_isUnit {σ : H →L[𝕜] H}
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    ∃! τ_star : ↥U →L[𝕜] ↥U, IsDualEffectiveOp hH σ τ_star := by
  simp_rw [isDualEffectiveOp_def]; exact existsUnique_effectiveOp_of_isUnit hH.swap23 h₂₂

/-- Combined dual classical solvability and Schur-complement formula when `σ` and `(σ⁻¹)₂₂` are
invertible. -/
theorem corDualClassicalZProblem {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    (∀ J₀ : ↥U, ∃! sol : ↥U × ↥J × ↥E, IsDualZSolution hH σ J₀ sol) ∧
    (∀ (J₀ : ↥U) (sol : ↥U × ↥J × ↥E),
      σ ((sol.1 : H) + (sol.2.2 : H)) = (J₀ : H) + (sol.2.1 : H) ↔
        sol = dualClassicalZSol hH σ J₀) ∧
    (∃! τ_star : ↥U →L[𝕜] ↥U, IsDualEffectiveOp hH σ τ_star) ∧
    IsDualEffectiveOp hH σ (dualClassicalEffectiveOp hH σ) ∧
    dualClassicalEffectiveOp hH σ =
      zBlock00 hH (Ring.inverse σ) -
        zBlock02 hH (Ring.inverse σ) ∘L Ring.inverse (zBlock22 hH (Ring.inverse σ)) ∘L
          zBlock20 hH (Ring.inverse σ) :=
  ⟨existsUnique_dualZSolution_of_isUnit hH h₂₂,
    fun J₀ sol ↦ (isDualZSolution_iff_apply_eq hH hσ J₀ sol).symm.trans
      (isDualZSolution_iff_eq_dualClassicalZSol hH h₂₂ J₀ sol),
    existsUnique_dualEffectiveOp_of_isUnit hH h₂₂,
    isDualEffectiveOp_dualClassicalEffectiveOp hH h₂₂,
    dualClassicalEffectiveOp_eq_sub hH σ⟩

/-! ### Section 4: Fundamental Properties of Direct & Dual Effective Operators -/

private lemma zBlock2x2_one : zBlock2x2 hH (1 : H →L[𝕜] H) = 1 := by
  rw [← conj_equivUpperLeftWithLp_eq_zBlock2x2]; ext q
  exact hH.equivUpperLeftWithLp.apply_symm_apply q

private lemma zBlock2x2_mul (σ₁ σ₂ : H →L[𝕜] H) :
    zBlock2x2 hH (σ₁ * σ₂) = zBlock2x2 hH σ₁ * zBlock2x2 hH σ₂ := by
  simp only [← conj_equivUpperLeftWithLp_eq_zBlock2x2, ContinuousLinearMap.mul_def]; ext q
  change hH.equivUpperLeftWithLp (σ₁ (σ₂ (hH.equivUpperLeftWithLp.symm q))) =
    hH.equivUpperLeftWithLp (σ₁ (hH.equivUpperLeftWithLp.symm
      (hH.equivUpperLeftWithLp (σ₂ (hH.equivUpperLeftWithLp.symm q)))))
  rw [hH.equivUpperLeftWithLp.symm_apply_apply]

private lemma isUnit_and_ringInverse_zBlock2x2 {σ : H →L[𝕜] H} (hσ : IsUnit σ) :
    IsUnit (zBlock2x2 hH (Ring.inverse σ)) ∧
      Ring.inverse (zBlock2x2 hH (Ring.inverse σ)) = zBlock2x2 hH σ := by
  have hmul : zBlock2x2 hH (Ring.inverse σ) * zBlock2x2 hH σ = 1 := by
    rw [← zBlock2x2_mul, Ring.inverse_mul_cancel σ hσ, zBlock2x2_one]
  have hmul' : zBlock2x2 hH σ * zBlock2x2 hH (Ring.inverse σ) = 1 := by
    rw [← zBlock2x2_mul, Ring.mul_inverse_cancel σ hσ, zBlock2x2_one]
  have hB : IsUnit (zBlock2x2 hH (Ring.inverse σ)) :=
    isUnit_iff_exists.mpr ⟨zBlock2x2 hH σ, hmul, hmul'⟩
  refine ⟨hB, ?_⟩
  calc Ring.inverse (zBlock2x2 hH (Ring.inverse σ))
      = Ring.inverse (zBlock2x2 hH (Ring.inverse σ)) *
          (zBlock2x2 hH (Ring.inverse σ) * zBlock2x2 hH σ) := by rw [hmul, mul_one]
    _ = (Ring.inverse (zBlock2x2 hH (Ring.inverse σ)) *
          zBlock2x2 hH (Ring.inverse σ)) * zBlock2x2 hH σ := (mul_assoc _ _ _).symm
    _ = zBlock2x2 hH σ := by rw [Ring.inverse_mul_cancel _ hB, one_mul]

/-- Part (a): When `σ` is invertible, `(σ⁻¹)₂₂` is invertible iff `zBlockUpperLeft hH σ` is. -/
theorem isUnit_zBlock22_ringInverse_iff_isUnit_zBlockUpperLeft {σ : H →L[𝕜] H} (hσ : IsUnit σ) :
    IsUnit (zBlock22 hH (Ring.inverse σ)) ↔ IsUnit (zBlockUpperLeft hH σ) := by
  obtain ⟨hB, hinvB⟩ := isUnit_and_ringInverse_zBlock2x2 hH hσ
  have h := isUnit_blockEntry22_iff_isUnit_ringInverse_blockEntry11 hB
  rwa [blockEntry22_zBlock2x2, hinvB, blockEntry11_zBlock2x2] at h

/-- Part (a): when `σ` and `(σ⁻¹)₂₂` are invertible, `σ⁻¹ / (σ⁻¹)₂₂ = [σ_{ij}]_{i,j=0,1}⁻¹`. -/
theorem classicalZSchurComp11_swap23_ringInverse {σ : H →L[𝕜] H} (hσ : IsUnit σ)
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    classicalZSchurComp11 hH.swap23 (Ring.inverse σ) = Ring.inverse (zBlockUpperLeft hH σ) := by
  obtain ⟨hB, hinvB⟩ := isUnit_and_ringInverse_zBlock2x2 hH hσ
  have h := opSchurComplement22_eq_ringInverse_blockEntry11 hB
    (by rwa [blockEntry22_zBlock2x2] : IsUnit (zBlock2x2 hH (Ring.inverse σ)).blockEntry22)
  rw [blockEntry11_zBlock2x2, blockEntry12_zBlock2x2, blockEntry21_zBlock2x2,
    blockEntry22_zBlock2x2, hinvB, blockEntry11_zBlock2x2] at h
  have hswap : hH.swap23.swap23 = hH := Subsingleton.elim _ _
  rw [classicalZSchurComp11_def, hswap, zBlock11_swap23 hH]; exact h

/-- Part (a): when `σ` and `(σ⁻¹)₂₂` are invertible, `σ / [σ_{ij}]_{i,j=0,1} = ((σ⁻¹)₂₂)⁻¹`. -/
theorem classicalZSchurCompUpperLeft_eq_ringInverse_zBlock22 {σ : H →L[𝕜] H} (hσ : IsUnit σ)
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    classicalZSchurCompUpperLeft hH σ = Ring.inverse (zBlock22 hH (Ring.inverse σ)) := by
  obtain ⟨hB, hinvB⟩ := isUnit_and_ringInverse_zBlock2x2 hH hσ
  have h := opSchurComplement11_ringInverse_eq_ringInverse_blockEntry22 hB
    (by rwa [blockEntry22_zBlock2x2] : IsUnit (zBlock2x2 hH (Ring.inverse σ)).blockEntry22)
  rw [hinvB, blockEntry11_zBlock2x2, blockEntry12_zBlock2x2, blockEntry21_zBlock2x2,
    blockEntry22_zBlock2x2, blockEntry22_zBlock2x2] at h
  rwa [classicalZSchurCompUpperLeft_def]

/-- Part (a): when `σ` and `(σ⁻¹)₂₂` are invertible, `(σ⁻¹)_{*'} = ([σ_{ij}]_{i,j=0,1}⁻¹)₀₀`. -/
theorem dualClassicalEffectiveOp_eq_blockEntry11_ringInverse_zBlockUpperLeft {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    dualClassicalEffectiveOp hH σ = (Ring.inverse (zBlockUpperLeft hH σ)).blockEntry11 := by
  rw [← classicalZSchurComp11_swap23_ringInverse hH hσ h₂₂, blockEntry11_classicalZSchurComp11,
    dualClassicalEffectiveOp_def]

/-- Part (b): When `σ` is invertible, `σ₁₁` is invertible iff `[(σ⁻¹)_{ij}]_{i,j=0,2}` is. -/
theorem isUnit_zBlock11_iff_isUnit_zBlockUpperLeft_swap23_ringInverse {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) :
    IsUnit (zBlock11 hH σ) ↔ IsUnit (zBlockUpperLeft hH.swap23 (Ring.inverse σ)) := by
  have h := isUnit_zBlock22_ringInverse_iff_isUnit_zBlockUpperLeft hH.swap23
    (isUnit_ringInverse_of_isUnit' hσ)
  rwa [ringInverse_ringInverse_of_isUnit' hσ, zBlock22_swap23 hH] at h

/-- Part (b): when `σ` and `σ₁₁` are invertible, `σ / σ₁₁ = [(σ⁻¹)_{ij}]_{i,j=0,2}⁻¹`. -/
theorem classicalZSchurComp11_eq_ringInverse_zBlockUpperLeft_swap23 {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₁₁ : IsUnit (zBlock11 hH σ)) :
    classicalZSchurComp11 hH σ = Ring.inverse (zBlockUpperLeft hH.swap23 (Ring.inverse σ)) := by
  have h := classicalZSchurComp11_swap23_ringInverse hH.swap23 (isUnit_ringInverse_of_isUnit' hσ)
    (by rwa [ringInverse_ringInverse_of_isUnit' hσ, zBlock22_swap23 hH])
  have hswap : hH.swap23.swap23 = hH := Subsingleton.elim _ _
  rwa [ringInverse_ringInverse_of_isUnit' hσ, hswap] at h

/-- Part (b): when `σ` and `σ₁₁` are invertible, `σ⁻¹ / [(σ⁻¹)_{ij}]_{i,j=0,2} = σ₁₁⁻¹`. -/
theorem classicalZSchurCompUpperLeft_swap23_ringInverse_eq_ringInverse_zBlock11 {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₁₁ : IsUnit (zBlock11 hH σ)) :
    classicalZSchurCompUpperLeft hH.swap23 (Ring.inverse σ) = Ring.inverse (zBlock11 hH σ) := by
  have h := classicalZSchurCompUpperLeft_eq_ringInverse_zBlock22 hH.swap23
    (isUnit_ringInverse_of_isUnit' hσ)
    (by rwa [ringInverse_ringInverse_of_isUnit' hσ, zBlock22_swap23 hH])
  rwa [ringInverse_ringInverse_of_isUnit' hσ, zBlock22_swap23 hH] at h

/-- Part (b): when `σ` and `σ₁₁` are invertible, `σ_* = ([(σ⁻¹)_{ij}]_{i,j=0,2}⁻¹)₀₀`. -/
theorem classicalEffectiveOp_eq_blockEntry11_ringInverse_zBlockUpperLeft_swap23 {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₁₁ : IsUnit (zBlock11 hH σ)) :
    classicalEffectiveOp hH σ =
      (Ring.inverse (zBlockUpperLeft hH.swap23 (Ring.inverse σ))).blockEntry11 := by
  rw [← classicalZSchurComp11_eq_ringInverse_zBlockUpperLeft_swap23 hH hσ h₁₁,
    blockEntry11_classicalZSchurComp11]

/-- Part (c) `(1) ↔ (3)`: under `IsUnit σ`, `σ₁₁` and `σ_*` are invertible iff `σ₁₁` and
`(σ⁻¹)₂₂` are invertible. -/
theorem isUnit_zBlock11_and_classicalEffectiveOp_iff {σ : H →L[𝕜] H} (hσ : IsUnit σ) :
    IsUnit (zBlock11 hH σ) ∧ IsUnit (classicalEffectiveOp hH σ) ↔
      IsUnit (zBlock11 hH σ) ∧ IsUnit (zBlock22 hH (Ring.inverse σ)) := by
  refine and_congr_right fun h₁₁ ↦ ?_
  have hschur := isUnit_iff_isUnit_opSchurComplement22 (A := zBlockUpperLeft hH σ)
    (by rwa [blockEntry22_zBlockUpperLeft])
  rw [← classicalEffectiveOp_eq_zBlockUpperLeft] at hschur
  exact hschur.symm.trans (isUnit_zBlock22_ringInverse_iff_isUnit_zBlockUpperLeft hH hσ).symm

/-- Part (c) `(2) ↔ (3)`: under `IsUnit σ`, `(σ⁻¹)₂₂` and `(σ⁻¹)_{*'}` are invertible iff `σ₁₁`
and `(σ⁻¹)₂₂` are invertible. -/
theorem isUnit_zBlock22_ringInverse_and_dualClassicalEffectiveOp_iff {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) :
    IsUnit (zBlock22 hH (Ring.inverse σ)) ∧ IsUnit (dualClassicalEffectiveOp hH σ) ↔
      IsUnit (zBlock11 hH σ) ∧ IsUnit (zBlock22 hH (Ring.inverse σ)) := by
  have h := isUnit_zBlock11_and_classicalEffectiveOp_iff hH.swap23
    (isUnit_ringInverse_of_isUnit' hσ)
  rw [zBlock11_swap23 hH, ringInverse_ringInverse_of_isUnit' hσ, zBlock22_swap23 hH,
    ← dualClassicalEffectiveOp_def] at h
  exact h.trans and_comm

/-- Part (c) `(1) ↔ (2)`: under `IsUnit σ`, `σ₁₁` and `σ_*` are invertible iff `(σ⁻¹)₂₂` and
`(σ⁻¹)_{*'}` are invertible. -/
theorem isUnit_zBlock11_and_classicalEffectiveOp_iff_dual {σ : H →L[𝕜] H} (hσ : IsUnit σ) :
    IsUnit (zBlock11 hH σ) ∧ IsUnit (classicalEffectiveOp hH σ) ↔
      IsUnit (zBlock22 hH (Ring.inverse σ)) ∧ IsUnit (dualClassicalEffectiveOp hH σ) :=
  (isUnit_zBlock11_and_classicalEffectiveOp_iff hH hσ).trans
    (isUnit_zBlock22_ringInverse_and_dualClassicalEffectiveOp_iff hH hσ).symm

/-- Part (c) three-way `List.TFAE` equivalence under invertibility of `σ`. -/
theorem effectiveAndDualEffective_isUnit_tfae {σ : H →L[𝕜] H} (hσ : IsUnit σ) :
    [IsUnit (zBlock11 hH σ) ∧ IsUnit (classicalEffectiveOp hH σ),
     IsUnit (zBlock22 hH (Ring.inverse σ)) ∧ IsUnit (dualClassicalEffectiveOp hH σ),
     IsUnit (zBlock11 hH σ) ∧ IsUnit (zBlock22 hH (Ring.inverse σ))].TFAE := by
  tfae_have 1 ↔ 3 := isUnit_zBlock11_and_classicalEffectiveOp_iff hH hσ
  tfae_have 2 ↔ 3 := isUnit_zBlock22_ringInverse_and_dualClassicalEffectiveOp_iff hH hσ
  tfae_finish

/-- Part (c) inversion identity `(σ⁻¹)_{*'} = (σ_*)⁻¹` when `σ`, `σ₁₁`, and `(σ⁻¹)₂₂` are
invertible. -/
theorem dualClassicalEffectiveOp_eq_ringInverse_classicalEffectiveOp {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₁₁ : IsUnit (zBlock11 hH σ))
    (h₂₂ : IsUnit (zBlock22 hH (Ring.inverse σ))) :
    dualClassicalEffectiveOp hH σ = Ring.inverse (classicalEffectiveOp hH σ) := by
  set A := zBlockUpperLeft hH.swap23 (Ring.inverse σ)
  have hA := (isUnit_zBlock11_iff_isUnit_zBlockUpperLeft_swap23_ringInverse hH hσ).mp h₁₁
  have hA₂₂ : IsUnit A.blockEntry22 := by rw [blockEntry22_zBlockUpperLeft]; exact h₂₂
  rw [classicalEffectiveOp_eq_blockEntry11_ringInverse_zBlockUpperLeft_swap23 hH hσ h₁₁,
    ← opSchurComplement22_eq_ringInverse_blockEntry11 hA hA₂₂, dualClassicalEffectiveOp_def,
    classicalEffectiveOp_eq_zBlockUpperLeft]

/-- Direct `Z`-problem proof (Section II Remark) that `Ring.inverse (classicalEffectiveOp hH σ)` is
a dual effective operator when `σ`, `σ₁₁`, and `σ_*` are invertible. -/
theorem isDualEffectiveOp_ringInverse_classicalEffectiveOp_direct {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₁₁ : IsUnit (zBlock11 hH σ)) (h_eff : IsUnit (classicalEffectiveOp hH σ)) :
    IsDualEffectiveOp hH σ (Ring.inverse (classicalEffectiveOp hH σ)) := by
  rw [isDualEffectiveOp_iff_dualZSolution]; intro J₀ E₀' J' E' hdual
  have hdir : IsZSolution hH σ E₀' (J₀, E', J') := by
    rw [isZSolution_iff]
    exact ((isDualZSolution_iff_apply_eq hH hσ J₀ (E₀', J', E')).mp hdual).symm
  have hJ₀ := isEffectiveOp_classicalEffectiveOp hH h₁₁ E₀' J₀ E' J' hdir
  calc E₀'
      = Ring.inverse (classicalEffectiveOp hH σ) (classicalEffectiveOp hH σ E₀') :=
        (DFunLike.congr_fun (Ring.inverse_mul_cancel (classicalEffectiveOp hH σ) h_eff) E₀').symm
    _ = Ring.inverse (classicalEffectiveOp hH σ) J₀ := by rw [← hJ₀]

/-- Direct `Z`-problem proof (Section II Remark) of existence and uniqueness of the dual effective
operator under invertibility of `σ`, `σ₁₁`, and `σ_*`, without invoking Banachiewicz inversion. -/
theorem existsUnique_isDualEffectiveOp_direct {σ : H →L[𝕜] H}
    (hσ : IsUnit σ) (h₁₁ : IsUnit (zBlock11 hH σ)) (h_eff : IsUnit (classicalEffectiveOp hH σ)) :
    ∃! T : ↥U →L[𝕜] ↥U, IsDualEffectiveOp hH σ T := by
  refine ⟨Ring.inverse (classicalEffectiveOp hH σ),
    isDualEffectiveOp_ringInverse_classicalEffectiveOp_direct hH hσ h₁₁ h_eff, fun T hT ↦ ?_⟩
  ext J₀
  let E₀ := Ring.inverse (classicalEffectiveOp hH σ) J₀
  let sol := classicalZSol hH σ E₀
  have hJ₀ : sol.1 = J₀ := by
    rw [classicalZSol_fst]
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel (classicalEffectiveOp hH σ) h_eff) J₀
  have hdual : IsDualZSolution hH σ J₀ (E₀, sol.2.2, sol.2.1) := by
    rw [isDualZSolution_iff_apply_eq hH hσ]
    exact ((isZSolution_iff hH σ E₀ sol).mp (isZSolution_classicalZSol hH h₁₁ E₀)).symm.trans
      (by rw [hJ₀])
  exact congrArg Subtype.val
    ((isDualEffectiveOp_iff_dualZSolution hH σ T).mp hT J₀ _ _ _ hdual).symm

/-! ### Section 5: Thomson Minimization Principle and Two-Sided Operator Bounds -/

private lemma ringInverse_classicalEffectiveOp_eq_swap23 {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    Ring.inverse (classicalEffectiveOp hH σ) = classicalEffectiveOp hH.swap23 (Ring.inverse σ) ∧
      0 ≤ Ring.inverse σ ∧ IsUnit (zBlock22 hH (Ring.inverse σ)) := by
  obtain ⟨hinv_pos, hinv_unit⟩ := ringInverse_nonneg_and_isUnit_of_nonneg_of_isUnit hσ hσ_unit
  have h₂₂ := isUnit_zBlock22_of_nonneg_of_isUnit hH hinv_pos hinv_unit
  have h₁₁ := isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit
  rw [← dualClassicalEffectiveOp_def hH]
  exact ⟨(dualClassicalEffectiveOp_eq_ringInverse_classicalEffectiveOp hH hσ_unit h₁₁ h₂₂).symm,
    hinv_pos, h₂₂⟩

/-- Symmetry (self-adjointness) of `(σ_*)⁻¹` when `0 ≤ σ` and `IsUnit σ`. -/
theorem isSymmetric_ringInverse_classicalEffectiveOp {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    (Ring.inverse (classicalEffectiveOp hH σ)).toLinearMap.IsSymmetric := by
  obtain ⟨heq, hinv_pos, h₂₂⟩ := ringInverse_classicalEffectiveOp_eq_swap23 hH hσ hσ_unit
  rw [heq]
  exact isSymmetric_classicalEffectiveOp_of_isSelfAdjoint hH.swap23 h₂₂
    (nonneg_iff_isPositive.mp hinv_pos).isSelfAdjoint

/-- Thomson minimization principle (`ComplexOrder`) when `0 ≤ σ` and `IsUnit σ`. -/
theorem isLeast_inner_thomson {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) (J₀ : ↥U) :
    IsLeast
      (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), Ring.inverse σ ((J₀ : H) + (J' : H))⟫_𝕜)
      ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 := by
  obtain ⟨heq, hinv_pos, h₂₂⟩ := ringInverse_classicalEffectiveOp_eq_swap23 hH hσ hσ_unit
  rw [heq]
  exact isLeast_inner_classicalEffectiveOp_of_isSelfAdjoint hH.swap23
    (nonneg_iff_isPositive.mp hinv_pos).isSelfAdjoint (zBlock22_nonneg hH hinv_pos) h₂₂ J₀

/-- Real-part (`RCLike.re`) Thomson minimization principle when `0 ≤ σ` and `IsUnit σ`. -/
theorem isLeast_re_inner_thomson {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) (J₀ : ↥U) :
    IsLeast
      (Set.range fun J' : ↥J ↦
        RCLike.re ⟪(J₀ : H) + (J' : H), Ring.inverse σ ((J₀ : H) + (J' : H))⟫_𝕜)
      (RCLike.re ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜) := by
  obtain ⟨heq, hinv_pos, h₂₂⟩ := ringInverse_classicalEffectiveOp_eq_swap23 hH hσ hσ_unit
  rw [heq]
  exact isLeast_re_inner_classicalEffectiveOp hH.swap23
    (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH.swap23
      (nonneg_iff_isPositive.mp hinv_pos).isSelfAdjoint)
    (zBlock22_nonneg hH hinv_pos) h₂₂ J₀

/-- Sharp repaired unique minimizer characterization `J' = -((σ⁻¹)₂₂)⁻¹ ((σ⁻¹)₂₀ J₀)` in the
Thomson minimization principle (`ComplexOrder`). -/
theorem inner_add_ringInverse_eq_iff {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ)
    (J₀ : ↥U) (J' : ↥J) :
    ⟪(J₀ : H) + (J' : H), Ring.inverse σ ((J₀ : H) + (J' : H))⟫_𝕜 =
      ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 ↔
      J' = -Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀) := by
  obtain ⟨heq, hinv_pos, h₂₂⟩ := ringInverse_classicalEffectiveOp_eq_swap23 hH hσ hσ_unit
  rw [heq]
  exact inner_add_eq_classicalEffectiveOp_iff_of_isSelfAdjoint hH.swap23
    (nonneg_iff_isPositive.mp hinv_pos).isSelfAdjoint (zBlock22_nonneg hH hinv_pos) h₂₂ J₀ J'

/-- Real-part (`RCLike.re`) unique minimizer characterization
`J' = -((σ⁻¹)₂₂)⁻¹ ((σ⁻¹)₂₀ J₀)` in the Thomson minimization principle. -/
theorem re_inner_add_ringInverse_eq_iff {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ)
    (J₀ : ↥U) (J' : ↥J) :
    RCLike.re ⟪(J₀ : H) + (J' : H), Ring.inverse σ ((J₀ : H) + (J' : H))⟫_𝕜 =
      RCLike.re ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 ↔
      J' = -Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀) := by
  obtain ⟨heq, hinv_pos, h₂₂⟩ := ringInverse_classicalEffectiveOp_eq_swap23 hH hσ hσ_unit
  rw [heq]
  exact re_inner_add_eq_classicalEffectiveOp_iff hH.swap23
    (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH.swap23
      (nonneg_iff_isPositive.mp hinv_pos).isSelfAdjoint)
    (zBlock22_nonneg hH hinv_pos) h₂₂ J₀ J'

include hH in
/-- `Ring.inverse (classicalEffectiveOp hH σ)` is the unique symmetric (`IsSymmetric`) operator on
`↥U` satisfying the Thomson minimization principle. -/
theorem existsUnique_isSymmetric_thomsonMin {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    ∃! T : ↥U →L[𝕜] ↥U, (T : ↥U →ₗ[𝕜] ↥U).IsSymmetric ∧
      ∀ J₀ : ↥U, IsLeast
        (Set.range fun J' : ↥J ↦ ⟪(J₀ : H) + (J' : H), Ring.inverse σ ((J₀ : H) + (J' : H))⟫_𝕜)
        ⟪J₀, T J₀⟫_𝕜 := by
  have := hH.completeSpace₀
  have hsym := isSymmetric_ringInverse_classicalEffectiveOp hH hσ hσ_unit
  refine ⟨Ring.inverse (classicalEffectiveOp hH σ), ⟨hsym, isLeast_inner_thomson hH hσ hσ_unit⟩,
    fun T ⟨hTsym, hTmin⟩ ↦ eq_of_isSelfAdjoint_of_forall_inner_eq
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hTsym)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym)
      fun J₀ ↦ (hTmin J₀).unique (isLeast_inner_thomson hH hσ hσ_unit J₀)⟩

include hH in
/-- Real-part (`RCLike.re`) unique symmetric operator characterization in the Thomson minimization
principle. -/
theorem existsUnique_isSymmetric_re_thomsonMin {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    ∃! T : ↥U →L[𝕜] ↥U, (T : ↥U →ₗ[𝕜] ↥U).IsSymmetric ∧
      ∀ J₀ : ↥U, IsLeast
        (Set.range fun J' : ↥J ↦
          RCLike.re ⟪(J₀ : H) + (J' : H), Ring.inverse σ ((J₀ : H) + (J' : H))⟫_𝕜)
        (RCLike.re ⟪J₀, T J₀⟫_𝕜) := by
  have := hH.completeSpace₀
  have hsym := isSymmetric_ringInverse_classicalEffectiveOp hH hσ hσ_unit
  refine ⟨Ring.inverse (classicalEffectiveOp hH σ), ⟨hsym, isLeast_re_inner_thomson hH hσ hσ_unit⟩,
    fun T ⟨hTsym, hTmin⟩ ↦ eq_of_isSelfAdjoint_of_forall_re_inner_eq
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hTsym)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym)
      fun J₀ ↦ (hTmin J₀).unique (isLeast_re_inner_thomson hH hσ hσ_unit J₀)⟩

/-- Two-sided Voigt–Reuss Loewner bounds `0 ≤ ((σ⁻¹)₀₀)⁻¹ ≤ σ_* ≤ σ₀₀` when `0 ≤ σ` and
`IsUnit σ`. -/
theorem classicalEffectiveOp_bounds {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    0 ≤ Ring.inverse (zBlock00 hH (Ring.inverse σ)) ∧
      Ring.inverse (zBlock00 hH (Ring.inverse σ)) ≤ classicalEffectiveOp hH σ ∧
      classicalEffectiveOp hH σ ≤ zBlock00 hH σ := by
  have := hH.completeSpace₀
  obtain ⟨heq, hinv_pos, h₂₂⟩ := ringInverse_classicalEffectiveOp_eq_swap23 hH hσ hσ_unit
  have h₁₁ := isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit
  have h_eff_unit := isUnit_classicalEffectiveOp_of_nonneg_of_isUnit hH hσ hσ_unit
  obtain ⟨h_dual_pos, h_dual_unit⟩ := ringInverse_nonneg_and_isUnit_of_nonneg_of_isUnit
    (classicalEffectiveOp_nonneg hH hσ h₁₁) h_eff_unit
  have h_dual_le : Ring.inverse (classicalEffectiveOp hH σ) ≤ zBlock00 hH (Ring.inverse σ) := by
    rw [heq]
    exact classicalEffectiveOp_le_zBlock00_of_isSelfAdjoint hH.swap23
      (nonneg_iff_isPositive.mp hinv_pos).isSelfAdjoint (zBlock22_nonneg hH hinv_pos) h₂₂
  obtain ⟨h00_inv_unit, hlo⟩ :=
    isUnit_and_ringInverse_le_of_nonneg_of_le h_dual_pos h_dual_le h_dual_unit
  rw [ringInverse_ringInverse_of_isUnit' h_eff_unit] at hlo
  exact ⟨(ringInverse_nonneg_and_isUnit_of_nonneg_of_isUnit
      (zBlock00_nonneg hH hinv_pos) h00_inv_unit).1, hlo,
    classicalEffectiveOp_le_zBlock00_of_isSelfAdjoint hH
      (nonneg_iff_isPositive.mp hσ).isSelfAdjoint (zBlock11_nonneg hH hσ) h₁₁⟩

end ClassicalDualTheory

/-! #### Erratum Counterexample for the Printed Thomson Minimizer Formula -/

section ThomsonErratumCounterexample

private def fin3CoordCLM (𝕜 : Type*) [RCLike 𝕜] (i : Fin 3) :
    EuclideanSpace 𝕜 (Fin 3) →L[𝕜] 𝕜 :=
  ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 3 ↦ 𝕜) i ∘L
    (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Fin 3 ↦ 𝕜).toContinuousLinearMap

private def fin3TridiagOp (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 3) →L[𝕜] EuclideanSpace 𝕜 (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Fin 3 ↦ 𝕜).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun
      | 0 => (2 : 𝕜) • fin3CoordCLM 𝕜 0 + fin3CoordCLM 𝕜 1
      | 1 => fin3CoordCLM 𝕜 0 + (2 : 𝕜) • fin3CoordCLM 𝕜 1 + fin3CoordCLM 𝕜 2
      | 2 => fin3CoordCLM 𝕜 1 + (2 : 𝕜) • fin3CoordCLM 𝕜 2

private def fin3TridiagInvOp (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 3) →L[𝕜] EuclideanSpace 𝕜 (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Fin 3 ↦ 𝕜).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun
      | 0 => (3 / 4 : 𝕜) • fin3CoordCLM 𝕜 0 - (1 / 2 : 𝕜) • fin3CoordCLM 𝕜 1 +
          (1 / 4 : 𝕜) • fin3CoordCLM 𝕜 2
      | 1 => -(1 / 2 : 𝕜) • fin3CoordCLM 𝕜 0 + fin3CoordCLM 𝕜 1 - (1 / 2 : 𝕜) • fin3CoordCLM 𝕜 2
      | 2 => (1 / 4 : 𝕜) • fin3CoordCLM 𝕜 0 - (1 / 2 : 𝕜) • fin3CoordCLM 𝕜 1 +
          (3 / 4 : 𝕜) • fin3CoordCLM 𝕜 2

private lemma fin3TridiagOp_apply {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin 3)) :
    (fin3TridiagOp 𝕜 x) 0 = 2 * x 0 + x 1 ∧ (fin3TridiagOp 𝕜 x) 1 = x 0 + 2 * x 1 + x 2 ∧
      (fin3TridiagOp 𝕜 x) 2 = x 1 + 2 * x 2 := ⟨rfl, rfl, rfl⟩

private lemma fin3TridiagOp_isUnit_and_ringInverse (𝕜 : Type*) [RCLike 𝕜] :
    IsUnit (fin3TridiagOp 𝕜) ∧ Ring.inverse (fin3TridiagOp 𝕜) = fin3TridiagInvOp 𝕜 := by
  have hmul : fin3TridiagOp 𝕜 * fin3TridiagInvOp 𝕜 = 1 := by
    ext x i; fin_cases i <;> · simp [fin3TridiagOp, fin3TridiagInvOp, fin3CoordCLM]; ring
  have hmul' : fin3TridiagInvOp 𝕜 * fin3TridiagOp 𝕜 = 1 := by
    ext x i; fin_cases i <;> · simp [fin3TridiagOp, fin3TridiagInvOp, fin3CoordCLM]; ring
  have hu : IsUnit (fin3TridiagOp 𝕜) := isUnit_iff_exists.mpr ⟨fin3TridiagInvOp 𝕜, hmul, hmul'⟩
  refine ⟨hu, ?_⟩
  calc Ring.inverse (fin3TridiagOp 𝕜)
      = Ring.inverse (fin3TridiagOp 𝕜) * (fin3TridiagOp 𝕜 * fin3TridiagInvOp 𝕜) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (fin3TridiagOp 𝕜) * fin3TridiagOp 𝕜) * fin3TridiagInvOp 𝕜 :=
          (mul_assoc _ _ _).symm
    _ = fin3TridiagInvOp 𝕜 := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

private lemma fin3TridiagOp_nonneg (𝕜 : Type*) [RCLike 𝕜] : 0 ≤ fin3TridiagOp 𝕜 := by
  have hsa : IsSelfAdjoint (fin3TridiagOp 𝕜) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    obtain ⟨x0, x1, x2⟩ := fin3TridiagOp_apply x
    obtain ⟨y0, y1, y2⟩ := fin3TridiagOp_apply y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [coe_coe, x0, x1, x2, y0, y1, y2, RCLike.inner_apply, map_add, map_mul, map_ofNat]
    ring
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm, PiLp.inner_apply, Fin.sum_univ_three]
  obtain ⟨x0, x1, x2⟩ := fin3TridiagOp_apply x
  have h2 (z : 𝕜) : RCLike.re ⟪z, 2 * z⟫_𝕜 = 2 * ‖z‖ ^ 2 := by
    rw [two_mul, inner_add_right, map_add, inner_self_eq_norm_sq]; ring
  have hre : RCLike.re (⟪x 0, (fin3TridiagOp 𝕜 x) 0⟫_𝕜 + ⟪x 1, (fin3TridiagOp 𝕜 x) 1⟫_𝕜 +
      ⟪x 2, (fin3TridiagOp 𝕜 x) 2⟫_𝕜) =
      ‖x 0 + x 1‖ ^ 2 + ‖x 1 + x 2‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 2‖ ^ 2 := by
    rw [x0, x1, x2]
    simp only [inner_add_right, map_add, h2, inner_re_symm (x 1) (x 0), inner_re_symm (x 2) (x 1)]
    linarith [@norm_add_sq 𝕜 𝕜 _ _ _ (x 0) (x 1), @norm_add_sq 𝕜 𝕜 _ _ _ (x 1) (x 2)]
  rw [hre]; positivity

/-- Genuine-carrier counterexample on `EuclideanSpace 𝕜 (Fin 3)` disproving the printed Thomson
minimizer formula `J_printed = -σ₂₂⁻¹ (σ₂₀ J₀)` for tridiagonal `σ = [[2, 1, 0], [1, 2, 1],
[0, 1, 2]]` on `U = span {e₀}, E = span {e₁}, J = span {e₂}`. -/
theorem exists_thomson_printedMinimizer_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (U E J : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)))
      (hH : IsOrthogonalTriple U E J)
      (σ : EuclideanSpace 𝕜 (Fin 3) →L[𝕜] EuclideanSpace 𝕜 (Fin 3)) (J₀ : ↥U),
      0 ≤ σ ∧ IsUnit σ ∧ U ≠ ⊥ ∧ E ≠ ⊥ ∧ J ≠ ⊥ ∧
      let J_printed : ↥J := -Ring.inverse (zBlock22 hH σ) (zBlock20 hH σ J₀)
      let J_true : ↥J :=
        -Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀)
      J_printed = 0 ∧
      ⟪J₀.1 + J_printed.1, Ring.inverse σ (J₀.1 + J_printed.1)⟫_𝕜 ≠
        ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 ∧
      RCLike.re ⟪J₀.1 + J_true.1, Ring.inverse σ (J₀.1 + J_true.1)⟫_𝕜 <
        RCLike.re ⟪J₀.1 + J_printed.1, Ring.inverse σ (J₀.1 + J_printed.1)⟫_𝕜 := by
  let b := EuclideanSpace.basisFun (Fin 3) 𝕜
  let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)) := 𝕜 ∙ b 0
  let E : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)) := 𝕜 ∙ b 1
  let J : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)) := 𝕜 ∙ b 2
  have horth {i j : Fin 3} (hij : i ≠ j) : (𝕜 ∙ b i).IsOrtho (𝕜 ∙ b j) := by
    rw [Submodule.isOrtho_span]; rintro _ ⟨rfl⟩ _ ⟨rfl⟩; exact b.orthonormal.2 hij
  have htop : U ⊔ E ⊔ J = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [← b.sum_repr' x, Fin.sum_univ_three]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hH : IsOrthogonalTriple U E J :=
    ⟨U.isClosed_of_finiteDimensional, E.isClosed_of_finiteDimensional,
      J.isClosed_of_finiteDimensional,
      horth (by decide), horth (by decide), horth (by decide), htop⟩
  let σ := fin3TridiagOp 𝕜
  have hσ_pos : 0 ≤ σ := fin3TridiagOp_nonneg 𝕜
  obtain ⟨hσ_unit, hσ_inv⟩ := fin3TridiagOp_isUnit_and_ringInverse 𝕜
  let J₀ : ↥U := ⟨b 0, Submodule.mem_span_singleton_self _⟩
  let e₁ : ↥E := ⟨b 1, Submodule.mem_span_singleton_self _⟩
  let j₂ : ↥J := ⟨b 2, Submodule.mem_span_singleton_self _⟩
  have hspan_ne (i : Fin 3) : (𝕜 ∙ b i) ≠ ⊥ := fun h ↦
    b.orthonormal.ne_zero i ((Submodule.mem_bot 𝕜).mp (h ▸ Submodule.mem_span_singleton_self _))
  have hσ_b0 : σ (b 0) = (2 : 𝕜) • J₀.1 + e₁.1 := by
    ext i; fin_cases i <;>
      simp [σ, fin3TridiagOp, fin3CoordCLM, b, J₀, e₁, EuclideanSpace.basisFun_apply]
  have h20_zero : zBlock20 hH σ J₀ = 0 := by
    rw [zBlock20_apply, show σ J₀ = (2 : 𝕜) • J₀.1 + e₁.1 from hσ_b0, map_add, map_smul,
      hH.orthoTo₂_apply_coe₀, hH.orthoTo₂_apply_coe₁, smul_zero, add_zero]
  set J_printed : ↥J := -Ring.inverse (zBlock22 hH σ) (zBlock20 hH σ J₀)
  set J_true : ↥J :=
    -Ring.inverse (zBlock22 hH (Ring.inverse σ)) (zBlock20 hH (Ring.inverse σ) J₀)
  have hJ_printed : J_printed = 0 := by simp [J_printed, h20_zero]
  have hinv_b0 : Ring.inverse σ (b 0) =
      (3 / 4 : 𝕜) • J₀.1 - (1 / 2 : 𝕜) • e₁.1 + (1 / 4 : 𝕜) • j₂.1 := by
    rw [hσ_inv]; ext i; fin_cases i <;>
      simp [fin3TridiagInvOp, fin3CoordCLM, b, J₀, e₁, j₂, EuclideanSpace.basisFun_apply]
  have hinv20 : zBlock20 hH (Ring.inverse σ) J₀ = (1 / 4 : 𝕜) • j₂ := by
    rw [zBlock20_apply, show Ring.inverse σ J₀ = _ from hinv_b0, map_add, map_sub,
      map_smul, map_smul, map_smul, hH.orthoTo₂_apply_coe₀, hH.orthoTo₂_apply_coe₁,
      hH.orthoTo₂_apply_coe₂]; simp
  obtain ⟨hinv_pos, hinv_unit⟩ := ringInverse_nonneg_and_isUnit_of_nonneg_of_isUnit hσ_pos hσ_unit
  have h22_inv_unit := isUnit_zBlock22_of_nonneg_of_isUnit hH hinv_pos hinv_unit
  have hJ_true_ne : J_true ≠ 0 := fun h0 ↦ by
    have h1 := neg_eq_zero.mp h0
    have h2 : zBlock20 hH (Ring.inverse σ) J₀ = 0 := by
      simpa only [mul_apply_eq_comp, comp_apply, h1, map_zero, one_apply_eq_self] using
        (DFunLike.congr_fun (Ring.mul_inverse_cancel _ h22_inv_unit)
          (zBlock20 hH (Ring.inverse σ) J₀)).symm
    rw [hinv20] at h2
    have h3 := congrArg (fun v : ↥J ↦ v.1 2) h2
    simp [j₂, b, EuclideanSpace.basisFun_apply] at h3
  have hne_val : ⟪J₀.1 + J_printed.1, Ring.inverse σ (J₀.1 + J_printed.1)⟫_𝕜 ≠
      ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 := by
    rw [ne_eq, inner_add_ringInverse_eq_iff hH hσ_pos hσ_unit J₀ J_printed, hJ_printed]
    exact hJ_true_ne.symm
  have hne_re : RCLike.re ⟪J₀.1 + J_printed.1, Ring.inverse σ (J₀.1 + J_printed.1)⟫_𝕜 ≠
      RCLike.re ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 := by
    rw [ne_eq, re_inner_add_ringInverse_eq_iff hH hσ_pos hσ_unit J₀ J_printed, hJ_printed]
    exact hJ_true_ne.symm
  have heq_min : RCLike.re ⟪J₀.1 + J_true.1, Ring.inverse σ (J₀.1 + J_true.1)⟫_𝕜 =
      RCLike.re ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜 :=
    (re_inner_add_ringInverse_eq_iff hH hσ_pos hσ_unit J₀ J_true).mpr rfl
  have hle := (isLeast_re_inner_thomson hH hσ_pos hσ_unit J₀).2 ⟨J_printed, rfl⟩
  exact ⟨U, E, J, hH, σ, J₀, hσ_pos, hσ_unit, hspan_ne 0, hspan_ne 1, hspan_ne 2,
    hJ_printed, hne_val, heq_min.trans_lt (lt_of_le_of_ne hle hne_re.symm)⟩

end ThomsonErratumCounterexample

/-! ### Section 6: Infinite-Dimensional Continuum Periodic `L²` Specialization -/

section ContinuumSpecialization

/-- Specialization of Dirichlet minimization, Thomson minimization, effective duality, and the
two-sided Voigt–Reuss operator bounds to `isOrthogonalTriple_continuum 𝕜 d` on
`ContinuumPeriodicL2Vec 𝕜 d`. -/
theorem continuum_dirichlet_thomson_and_bounds {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {σ : ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] ContinuumPeriodicL2Vec 𝕜 d}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    let hH := isOrthogonalTriple_continuum 𝕜 d
    (∀ E₀ : ↥(continuumU 𝕜 d),
      IsLeast (Set.range fun E' : ↥(continuumE 𝕜 d) ↦ ⟪E₀.1 + E'.1, σ (E₀.1 + E'.1)⟫_𝕜)
        ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜) ∧
    (∀ J₀ : ↥(continuumU 𝕜 d),
      IsLeast
        (Set.range fun J' : ↥(continuumJ 𝕜 d) ↦ ⟪J₀.1 + J'.1, Ring.inverse σ (J₀.1 + J'.1)⟫_𝕜)
        ⟪J₀, Ring.inverse (classicalEffectiveOp hH σ) J₀⟫_𝕜) ∧
    dualClassicalEffectiveOp hH σ = Ring.inverse (classicalEffectiveOp hH σ) ∧
    0 ≤ Ring.inverse (zBlock00 hH (Ring.inverse σ)) ∧
    Ring.inverse (zBlock00 hH (Ring.inverse σ)) ≤ classicalEffectiveOp hH σ ∧
    classicalEffectiveOp hH σ ≤ zBlock00 hH σ := by
  intro hH
  obtain ⟨hinv_pos, hinv_unit⟩ := ringInverse_nonneg_and_isUnit_of_nonneg_of_isUnit hσ hσ_unit
  have h₁₁ := isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit
  have h₂₂ := isUnit_zBlock22_of_nonneg_of_isUnit hH hinv_pos hinv_unit
  exact ⟨isLeast_inner_classicalEffectiveOp_of_isSelfAdjoint hH
      (nonneg_iff_isPositive.mp hσ).isSelfAdjoint (zBlock11_nonneg hH hσ) h₁₁,
    isLeast_inner_thomson hH hσ hσ_unit,
    dualClassicalEffectiveOp_eq_ringInverse_classicalEffectiveOp hH hσ_unit h₁₁ h₂₂,
    classicalEffectiveOp_bounds hH hσ hσ_unit⟩

/-- Joint infinite-dimensional intended-domain non-vacuity witness on `ContinuumPeriodicL2Vec 𝕜 2`:
both `continuumE 𝕜 2` and `continuumJ 𝕜 2` are infinite-dimensional, while a strictly positive
non-diagonal rank-one perturbation `σ = 1 + |w⟩⟨w|` satisfies `0 ≤ σ`, `IsUnit σ`, `zBlock01 ≠ 0`,
effective duality, and two-sided Voigt–Reuss operator bounds. -/
theorem exists_continuum_dualVariational_witness_dim2 {𝕜 : Type*} [RCLike 𝕜] :
    let hH := isOrthogonalTriple_continuum 𝕜 2
    ¬ FiniteDimensional 𝕜 ↥(continuumE 𝕜 2) ∧ ¬ FiniteDimensional 𝕜 ↥(continuumJ 𝕜 2) ∧
    Module.finrank 𝕜 ↥(continuumU 𝕜 2) = 2 ∧
    ∃ σ : ContinuumPeriodicL2Vec 𝕜 2 →L[𝕜] ContinuumPeriodicL2Vec 𝕜 2,
      0 ≤ σ ∧ IsUnit σ ∧ zBlock01 hH σ ≠ 0 ∧
      dualClassicalEffectiveOp hH σ = Ring.inverse (classicalEffectiveOp hH σ) ∧
      Ring.inverse (zBlock00 hH (Ring.inverse σ)) ≤ classicalEffectiveOp hH σ ∧
      classicalEffectiveOp hH σ ≤ zBlock00 hH σ := by
  intro hH
  have hinfE := not_finiteDimensional_continuumE 𝕜 (d := 2) (by decide)
  have hinfJ := not_finiteDimensional_continuumJ 𝕜 (d := 2) (by decide)
  refine ⟨hinfE, hinfJ, finrank_continuumU 𝕜 2, ?_⟩
  obtain ⟨e₀, he₀⟩ : ∃ v : ↥(continuumE 𝕜 2), v ≠ 0 := by
    by_contra h; push Not at h
    have hbot : continuumE 𝕜 2 = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩)
    rw [hbot] at hinfE; exact hinfE inferInstance
  let u₀ : ↥(continuumU 𝕜 2) := continuumUEquiv 𝕜 2 (EuclideanSpace.single 0 (1 : 𝕜))
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0)
      ((continuumUEquiv 𝕜 2).injective (h0.trans (map_zero _).symm))
    simp at h1
  let w : ContinuumPeriodicL2Vec 𝕜 2 := u₀.1 + e₀.1
  let P : ContinuumPeriodicL2Vec 𝕜 2 →L[𝕜] ContinuumPeriodicL2Vec 𝕜 2 := (innerSL 𝕜 w).smulRight w
  let σ : ContinuumPeriodicL2Vec 𝕜 2 →L[𝕜] ContinuumPeriodicL2Vec 𝕜 2 := 1 + P
  have hPsa : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; change ⟪⟪w, x⟫_𝕜 • w, y⟫_𝕜 = ⟪x, ⟪w, y⟫_𝕜 • w⟫_𝕜
    rw [inner_smul_left, inner_smul_right, inner_conj_symm x w, mul_comm]
  have hPpos : 0 ≤ P := by
    refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hPsa, fun x ↦ ?_⟩)
    rw [reApplyInnerSelf, inner_re_symm]; change 0 ≤ RCLike.re ⟪x, ⟪w, x⟫_𝕜 • w⟫_𝕜
    rw [inner_smul_right, ← inner_conj_symm x w, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
    positivity
  have hσ_pos : 0 ≤ σ := add_nonneg (nonneg_iff_isPositive.mpr isPositive_id) hPpos
  have hσ_sp : IsStrictlyPositive σ := by
    refine isStrictlyPositive_iff_exists_coercive.mpr
      ⟨(nonneg_iff_isPositive.mp hσ_pos).isSelfAdjoint, 1, zero_lt_one, fun x ↦ ?_⟩
    rw [one_mul]; have hPx := (nonneg_iff_isPositive.mp hPpos).re_inner_nonneg_right x
    simp only [σ, add_apply, one_apply_eq_self, inner_add_right, map_add, inner_self_eq_norm_sq]
    linarith
  have hσ_unit : IsUnit σ := hσ_sp.isUnit
  have h01_ne : zBlock01 hH σ ≠ 0 := fun h0 ↦ by
    have hwe : ⟪w, e₀.1⟫_𝕜 = ‖e₀.1‖ ^ 2 := by
      simp only [w, inner_add_left, hH.isOrtho₀₁.inner_eq u₀.2 e₀.2, zero_add,
        inner_self_eq_norm_sq_to_K]
    have heval : zBlock01 hH σ e₀ = (‖e₀.1‖ ^ 2 : 𝕜) • u₀ := by
      rw [zBlock01_apply]; change hH.orthoTo₀ (e₀.1 + ⟪w, e₀.1⟫_𝕜 • (u₀.1 + e₀.1)) = _
      rw [hwe, smul_add, map_add, map_add, hH.orthoTo₀_apply_coe₁, map_smul, map_smul,
        hH.orthoTo₀_apply_coe₀, hH.orthoTo₀_apply_coe₁, smul_zero, add_zero, zero_add]
    have hsc : (‖e₀.1‖ ^ 2 : 𝕜) ≠ 0 := by
      rw [ne_eq, sq_eq_zero_iff, RCLike.ofReal_eq_zero, norm_eq_zero, Submodule.coe_eq_zero]
      exact he₀
    exact hu₀ ((smul_eq_zero.mp (heval.symm.trans (DFunLike.congr_fun h0 e₀))).resolve_left hsc)
  obtain ⟨_, _, hdual, _, hlo, hhi⟩ := continuum_dirichlet_thomson_and_bounds hσ_pos hσ_unit
  exact ⟨σ, hσ_pos, hσ_unit, h01_ne, hdual, hlo, hhi⟩

end ContinuumSpecialization

end Papers.arxiv_2210_05761
