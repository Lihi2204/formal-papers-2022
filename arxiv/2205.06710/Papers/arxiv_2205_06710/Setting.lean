module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Problem Setting, Inexact Newton-CG Bounds, and Standing Assumptions

Formalizes Section 2 of Bellavia, Fabrizi, and Morini (`arXiv:2205.06710`):
- Loewner spectral bounds `lam1 • I ⪯ H ⪯ lamN • I` (`HasLoewnerBounds`, `hasLoewnerBounds_iff_le`,
  `hasLoewnerBounds_of_eigenvalues_mem`), operator norm bounds, and quadratic form inequalities;
- Inexact Newton residual condition via `Matrix.toEuclideanCLM` and uniform
  **Lemma 2.1** (`\label{Lemma3a}`, eqs. (3)–(8)) for Conjugate Gradient steps initialized at zero;
- **Assumption 2.2** on $C^2$ smoothness and strong convexity with canonical
  `gradient` / `TauCeti.hessianOperator` bridges and Nesterov's consequences (eqs. (9)–(11));
- **Assumptions 2.3–2.6** on
  bounded/controllable objective noise, probabilistically accurate gradients
  under canonical start-of-iteration filtration indexing `ℱ k`, and uniformly bounded SPD models;
- Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder ProbabilityTheory

namespace Papers.arxiv_2205_06710

section LoewnerSpectralBounds

variable {n : ℕ}

private lemma inner_toEuclideanLin_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]; simp

private lemma norm_sq_eq_dotProduct (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = star v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp

/-- Loewner spectral sandwich `lam1 • I ⪯ H ⪯ lamN • I` on `Matrix (Fin n) (Fin n) ℝ`. -/
def HasLoewnerBounds (H : Matrix (Fin n) (Fin n) ℝ) (lam1 lamN : ℝ) : Prop :=
  H.IsSymm ∧ (H - lam1 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    (lamN • (1 : Matrix (Fin n) (Fin n) ℝ) - H).PosSemidef

/-- Unfolding lemma for `HasLoewnerBounds`. -/
theorem hasLoewnerBounds_def {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ} :
    HasLoewnerBounds H lam1 lamN ↔
      H.IsSymm ∧ (H - lam1 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (lamN • (1 : Matrix (Fin n) (Fin n) ℝ) - H).PosSemidef :=
  Iff.rfl

/-- Characterization of `HasLoewnerBounds` in terms of the Matrix Loewner order `≤`. -/
theorem hasLoewnerBounds_iff_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ} :
    HasLoewnerBounds H lam1 lamN ↔
      H.IsSymm ∧ lam1 • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H ∧
        H ≤ lamN • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [hasLoewnerBounds_def, Matrix.le_iff, Matrix.le_iff]

/-- Lower quadratic form bound `lam1 * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ`. -/
theorem HasLoewnerBounds.le_inner_self {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (v : EuclideanSpace ℝ (Fin n)) :
    lam1 * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ := by
  have hquad := hH.2.1.dotProduct_mulVec_nonneg v.ofLp
  rw [inner_toEuclideanLin_eq, norm_sq_eq_dotProduct]
  have hsub : star v.ofLp ⬝ᵥ (H - lam1 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp =
      star v.ofLp ⬝ᵥ H *ᵥ v.ofLp - lam1 * (star v.ofLp ⬝ᵥ v.ofLp) := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

/-- Upper quadratic form bound `⟪v, H.toEuclideanLin v⟫_ℝ ≤ lamN * ‖v‖ ^ 2`. -/
theorem HasLoewnerBounds.inner_self_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, H.toEuclideanLin v⟫_ℝ ≤ lamN * ‖v‖ ^ 2 := by
  have hquad := hH.2.2.dotProduct_mulVec_nonneg v.ofLp
  rw [inner_toEuclideanLin_eq, norm_sq_eq_dotProduct]
  have hsub : star v.ofLp ⬝ᵥ (lamN • (1 : Matrix (Fin n) (Fin n) ℝ) - H) *ᵥ v.ofLp =
      lamN * (star v.ofLp ⬝ᵥ v.ofLp) - star v.ofLp ⬝ᵥ H *ᵥ v.ofLp := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

/-- On nonempty dimensions, `HasLoewnerBounds H lam1 lamN` forces `lam1 ≤ lamN`. -/
theorem HasLoewnerBounds.lam1_le_lamN [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) : lam1 ≤ lamN := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  simpa [he] using (hH.le_inner_self e).trans (hH.inner_self_le e)

/-- Positive definiteness from `HasLoewnerBounds H lam1 lamN` with `0 < lam1`. -/
theorem HasLoewnerBounds.posDef {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) : H.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH.1, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hpos : 0 < lam1 * ‖v‖ ^ 2 := mul_pos hlam1 (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hle := hH.le_inner_self v
  rw [inner_toEuclideanLin_eq] at hle; linarith

/-- Lower vector-norm bound `lam1 * ‖v‖ ≤ ‖H.toEuclideanLin v‖`. -/
theorem HasLoewnerBounds.mul_norm_le_norm_apply {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (v : EuclideanSpace ℝ (Fin n)) :
    lam1 * ‖v‖ ≤ ‖H.toEuclideanLin v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 := hH.le_inner_self v
    have h2 := real_inner_le_norm v (H.toEuclideanLin v)
    nlinarith

/-- Matrix operator-norm bound `‖H‖ ≤ lamN` when `0 < lam1 ≤ lamN`. -/
theorem HasLoewnerBounds.norm_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    ‖H‖ ≤ lamN := by
  have hlamN : 0 ≤ lamN := le_of_lt (lt_of_lt_of_le hlam1 hlam1N)
  have hHerm : H.IsHermitian := hH.1
  rw [hHerm.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hlamN]
  intro i
  let v : EuclideanSpace ℝ (Fin n) := hHerm.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one i
  have heig : H.toEuclideanLin v = (hHerm.eigenvalues i) • v := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, v] using hHerm.mulVec_eigenvectorBasis i
  have hinner : ⟪v, H.toEuclideanLin v⟫_ℝ = hHerm.eigenvalues i := by
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  have hlow : lam1 ≤ hHerm.eigenvalues i := by simpa [hv, hinner] using hH.le_inner_self v
  have hup : hHerm.eigenvalues i ≤ lamN := by simpa [hv, hinner] using hH.inner_self_le v
  rw [Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hlam1 hlow))]; exact hup

/-- Continuous linear map operator-norm bound `‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ ≤ lamN`. -/
theorem HasLoewnerBounds.norm_toEuclideanCLM_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ ≤ lamN := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]; exact hH.norm_le hlam1 hlam1N

/-- Upper vector-norm bound `‖H.toEuclideanLin v‖ ≤ lamN * ‖v‖` when `0 < lam1`. -/
theorem HasLoewnerBounds.norm_apply_le_mul_norm {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) (v : EuclideanSpace ℝ (Fin n)) :
    ‖H.toEuclideanLin v‖ ≤ lamN * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim v 0]
  · have : NeZero n := ⟨hn.ne'⟩
    rw [← Matrix.toEuclideanCLM_apply]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hH.norm_toEuclideanCLM_le hlam1 hH.lam1_le_lamN)
        (norm_nonneg v))

/-- Inverse vector-norm bound `‖H⁻¹.toEuclideanLin v‖ ≤ lam1⁻¹ * ‖v‖` when `0 < lam1`. -/
theorem HasLoewnerBounds.norm_inv_apply_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) (v : EuclideanSpace ℝ (Fin n)) :
    ‖H⁻¹.toEuclideanLin v‖ ≤ lam1⁻¹ * ‖v‖ := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp (hH.posDef hlam1).isUnit
  have hmul_inv : H.toEuclideanLin (H⁻¹.toEuclideanLin v) = v := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv H hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have hlow := hH.mul_norm_le_norm_apply (H⁻¹.toEuclideanLin v)
  rw [hmul_inv] at hlow; rw [inv_mul_eq_div, le_div_iff₀ hlam1]; linarith

/-- Inverse operator-norm bound `‖Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹‖ ≤ lam1⁻¹`. -/
theorem HasLoewnerBounds.norm_inv_toEuclideanCLM_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹‖ ≤ lam1⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam1.le) fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]; exact hH.norm_inv_apply_le hlam1 v

/-- Inverse matrix operator-norm bound `‖H⁻¹‖ ≤ lam1⁻¹` when `0 < lam1`. -/
theorem HasLoewnerBounds.norm_inv_le {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : HasLoewnerBounds H lam1 lamN) (hlam1 : 0 < lam1) :
    ‖H⁻¹‖ ≤ lam1⁻¹ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact hH.norm_inv_toEuclideanCLM_le hlam1

private lemma posSemidef_linear_comb_of_eigenvalues {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {a b : ℝ} (hab : ∀ i, 0 ≤ a * hH.eigenvalues i + b) :
    (a • H + b • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary
  have hspec : H = e (Matrix.diagonal hH.eigenvalues) := by
    simpa [e, RCLike.ofReal_real_eq_id, Function.comp_id] using hH.spectral_theorem
  have hdiag : Matrix.diagonal (fun i ↦ a * hH.eigenvalues i + b) =
      a • Matrix.diagonal hH.eigenvalues + b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have heq : e (Matrix.diagonal (fun i ↦ a * hH.eigenvalues i + b)) =
      a • H + b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hdiag, map_add, map_smul, map_smul, map_one, ← hspec]
  rw [← heq, Unitary.conjStarAlgAut_apply]
  exact (Matrix.PosSemidef.diagonal hab).mul_mul_conjTranspose_same
    (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- Spectral sufficiency (`main.tex:360-363`): if `H` is symmetric/Hermitian with all eigenvalues
in `[lam1, lamN]`, then `HasLoewnerBounds H lam1 lamN`. -/
theorem hasLoewnerBounds_of_eigenvalues_mem {H : Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ}
    (hH : H.IsHermitian)
    (heig : ∀ i, lam1 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ lamN) :
    HasLoewnerBounds H lam1 lamN := by
  refine ⟨hH.isSymm, ?_, ?_⟩
  · have h1 := posSemidef_linear_comb_of_eigenvalues hH (a := 1) (b := -lam1)
      fun i ↦ by linarith [(heig i).1]
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at h1
  · have h2 := posSemidef_linear_comb_of_eigenvalues hH (a := -1) (b := lamN)
      fun i ↦ by linarith [(heig i).2]
    rwa [neg_one_smul, add_comm, ← sub_eq_add_neg] at h2

end LoewnerSpectralBounds

section InexactNewtonCG

variable {n : ℕ}

/-- Inexact Newton step condition (eq. (2) `\label{inexact1}`):
`Matrix.toEuclideanCLM (𝕜 := ℝ) H s = -g + r` with `‖r‖ ≤ η * ‖g‖`. -/
def IsInexactNewtonStep (H : Matrix (Fin n) (Fin n) ℝ)
    (g s r : EuclideanSpace ℝ (Fin n)) (η : ℝ) : Prop :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) H s = -g + r ∧ ‖r‖ ≤ η * ‖g‖

/-- Unfolding lemma for `IsInexactNewtonStep`. -/
theorem isInexactNewtonStep_def {H : Matrix (Fin n) (Fin n) ℝ}
    {g s r : EuclideanSpace ℝ (Fin n)} {η : ℝ} :
    IsInexactNewtonStep H g s r η ↔
      Matrix.toEuclideanCLM (𝕜 := ℝ) H s = -g + r ∧ ‖r‖ ≤ η * ‖g‖ :=
  Iff.rfl

/-- Conjugate Gradient orthogonality identity (eq. (7) `\label{shs7}`, Fountoulakis–Gondzio
Lemma 7): any CG iterate `s = H.cgIterate (-g) 0 m` initialized at `0` satisfies
`⟪s, H.toEuclideanLin s⟫_ℝ = -⟪s, g⟫_ℝ`. -/
theorem cgIterate_zero_inner_self {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    let s := H.cgIterate (-g) 0 m
    ⟪s, H.toEuclideanLin s⟫_ℝ = -⟪s, g⟫_ℝ := by
  intro s
  have hmem : H.cgIterate (-g) 0 m ∈
      Module.End.krylovSubspace H.toEuclideanLin (-g - H.toEuclideanLin 0) m := by
    simpa using Matrix.cgIterate_sub_mem_krylovSubspace hH (-g) 0 m
  have horth : ⟪-g - H.toEuclideanLin (H.cgIterate (-g) 0 m), H.cgIterate (-g) 0 m⟫_ℝ = 0 :=
    Matrix.cgIterate_orthog hH (-g) 0 m hmem
  change ⟪-g - H.toEuclideanLin s, s⟫_ℝ = 0 at horth
  rw [inner_sub_left, inner_neg_left, sub_eq_zero] at horth
  simpa [real_inner_comm] using horth.symm

/-- Canonical lower step-bound constant `κ₁ = (1 - η_bar) / lamN` in **Lemma 2.1**. -/
@[expose] noncomputable def cgKappaOne (η_bar lamN : ℝ) : ℝ := (1 - η_bar) / lamN

@[simp]
theorem cgKappaOne_apply (η_bar lamN : ℝ) : cgKappaOne η_bar lamN = (1 - η_bar) / lamN := rfl

/-- Canonical upper step-bound constant `κ₂ = 1 / lam1` in **Lemma 2.1**. -/
@[expose] noncomputable def cgKappaTwo (lam1 : ℝ) : ℝ := 1 / lam1

@[simp]
theorem cgKappaTwo_apply (lam1 : ℝ) : cgKappaTwo lam1 = lam1⁻¹ := one_div lam1

/-- Canonical descent constant `β = lam1` in **Lemma 2.1**. -/
@[expose] def cgBeta (lam1 : ℝ) : ℝ := lam1

@[simp]
theorem cgBeta_apply (lam1 : ℝ) : cgBeta lam1 = lam1 := rfl

/-- **Lemma 2.1** (`\label{Lemma3a}`, eqs. (3)–(8)): uniformly over all `H` with
`lam1 • I ⪯ H ⪯ lamN • I` (`0 < lam1 ≤ lamN`) and all forcing terms `η < η_bar`
(`0 < η_bar < 1`), there exist uniform constants `κ₁, κ₂, β > 0` satisfying eqs. (3)–(8)
for every CG step `s = H.cgIterate (-g) 0 m` satisfying `IsInexactNewtonStep H g s r η`. -/
theorem lemma2_1_cg_step_bounds {lam1 lamN η_bar : ℝ}
    (hlam1 : 0 < lam1) (hlam1N : lam1 ≤ lamN) (hη_bar_pos : 0 < η_bar) (hη_bar : η_bar < 1) :
    ∃ κ₁ κ₂ β : ℝ,
      0 < κ₁ ∧ 0 < κ₂ ∧ 0 < β ∧
      (1 - η_bar) / lamN ≤ κ₁ ∧ κ₁ ≤ κ₂ ∧ κ₂ ≤ 1 / lam1 ∧ lam1 ≤ β ∧
      1 - η_bar ≤ lamN * κ₁ ∧
      κ₁ * lam1 ≤ κ₂ * lam1 ∧ κ₂ * lam1 ≤ 1 ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ),
        HasLoewnerBounds H lam1 lamN → η < η_bar →
        ∀ (g r : EuclideanSpace ℝ (Fin n)) (m : ℕ),
          let s := H.cgIterate (-g) 0 m
          IsInexactNewtonStep H g s r η →
          κ₁ * ‖g‖ ≤ ‖s‖ ∧ ‖s‖ ≤ κ₂ * ‖g‖ ∧
          β * ‖s‖ ^ 2 ≤ -⟪g, s⟫_ℝ ∧
          β * κ₁ ^ 2 * ‖g‖ ^ 2 ≤ -⟪g, s⟫_ℝ ∧
          (g ≠ 0 →
            β * κ₁ ≤ (-⟪g, s⟫_ℝ / ‖s‖ ^ 2) * (‖s‖ / ‖g‖) ∧
            (-⟪g, s⟫_ℝ / ‖s‖ ^ 2) * (‖s‖ / ‖g‖) = |⟪g, s⟫_ℝ| / (‖g‖ * ‖s‖) ∧
            |⟪g, s⟫_ℝ| / (‖g‖ * ‖s‖) ≤ 1) := by
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hlam1N
  let κ₁ : ℝ := cgKappaOne η_bar lamN
  let κ₂ : ℝ := cgKappaTwo lam1
  let β : ℝ := cgBeta lam1
  have hκ₁_pos : 0 < κ₁ := div_pos (sub_pos.mpr hη_bar) hlamN
  have hκ₂_pos : 0 < κ₂ := one_div_pos.mpr hlam1
  have hκ₁₂ : κ₁ ≤ κ₂ := by
    rw [show κ₁ = (1 - η_bar) / lamN from rfl, show κ₂ = 1 / lam1 from rfl,
      div_le_div_iff₀ hlamN hlam1]
    nlinarith
  have hlamNκ₁ : 1 - η_bar ≤ lamN * κ₁ := by simp [κ₁, mul_div_cancel₀ _ hlamN.ne']
  have hκ₂lam1 : κ₂ * lam1 ≤ 1 := by simp [κ₂, inv_mul_cancel₀ hlam1.ne']
  refine ⟨κ₁, κ₂, β, hκ₁_pos, hκ₂_pos, hlam1, le_rfl, hκ₁₂, le_rfl, le_rfl, hlamNκ₁,
    mul_le_mul_of_nonneg_right hκ₁₂ hlam1.le, hκ₂lam1, ?_⟩
  intro H η hH hη_lt g r m
  dsimp only
  intro hs
  let s := H.cgIterate (-g) 0 m
  have hgs : -⟪g, s⟫_ℝ = ⟪s, H.toEuclideanLin s⟫_ℝ := by
    rw [real_inner_comm]; exact (cgIterate_zero_inner_self (hH.posDef hlam1) g m).symm
  have hbeta_s : β * ‖s‖ ^ 2 ≤ -⟪g, s⟫_ℝ := by rw [hgs]; exact hH.le_inner_self s
  have hnorm_s_upper : ‖s‖ ≤ κ₂ * ‖g‖ := by
    by_cases hs0 : s = 0
    · simp only [hs0, norm_zero]; exact mul_nonneg hκ₂_pos.le (norm_nonneg g)
    · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      have h1 : lam1 * ‖s‖ ^ 2 ≤ -⟪g, s⟫_ℝ := hbeta_s
      have h2 : -⟪g, s⟫_ℝ ≤ ‖g‖ * ‖s‖ := (neg_le_abs _).trans (abs_real_inner_le_norm g s)
      have h3 : lam1 * ‖s‖ ≤ ‖g‖ := by nlinarith
      simp only [κ₂, cgKappaTwo_apply]; rwa [inv_mul_eq_div, le_div_iff₀ hlam1, mul_comm]
  have hHs_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) H s = -(g - r) := by rw [hs.1]; abel
  have hgr_lower : (1 - η_bar) * ‖g‖ ≤ ‖g - r‖ := by
    have htri : ‖g‖ ≤ ‖g - r‖ + ‖r‖ := by simpa [sub_add_cancel] using norm_add_le (g - r) r
    have hr_le : ‖r‖ ≤ η_bar * ‖g‖ :=
      hs.2.trans (mul_le_mul_of_nonneg_right hη_lt.le (norm_nonneg g))
    linarith
  have hgr_upper : ‖g - r‖ ≤ lamN * ‖s‖ := by
    rw [show ‖g - r‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H s‖ by rw [hHs_eq, norm_neg]]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm s).trans
      (mul_le_mul_of_nonneg_right (hH.norm_toEuclideanCLM_le hlam1 hlam1N) (norm_nonneg s))
  have hnorm_s_lower : κ₁ * ‖g‖ ≤ ‖s‖ := by
    simp only [κ₁, cgKappaOne_apply]; rw [div_mul_eq_mul_div, div_le_iff₀ hlamN]; linarith
  have hbeta_g : β * κ₁ ^ 2 * ‖g‖ ^ 2 ≤ -⟪g, s⟫_ℝ := by
    have hsq : (κ₁ * ‖g‖) ^ 2 ≤ ‖s‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hκ₁_pos.le (norm_nonneg g)) hnorm_s_lower 2
    calc β * κ₁ ^ 2 * ‖g‖ ^ 2 = β * (κ₁ * ‖g‖) ^ 2 := by ring
      _ ≤ β * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hlam1.le
      _ ≤ -⟪g, s⟫_ℝ := hbeta_s
  refine ⟨hnorm_s_lower, hnorm_s_upper, hbeta_s, hbeta_g, fun hg0 ↦ ?_⟩
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (mul_pos hκ₁_pos hg_pos) hnorm_s_lower
  have hgs_nonneg : 0 ≤ -⟪g, s⟫_ℝ := le_trans (mul_nonneg hlam1.le (sq_nonneg ‖s‖)) hbeta_s
  have hratio_eq : (-⟪g, s⟫_ℝ / ‖s‖ ^ 2) * (‖s‖ / ‖g‖) = |⟪g, s⟫_ℝ| / (‖g‖ * ‖s‖) := by
    rw [show |⟪g, s⟫_ℝ| = -⟪g, s⟫_ℝ by rw [← abs_neg, abs_of_nonneg hgs_nonneg]]
    field_simp [hs_pos.ne', hg_pos.ne']
  have hratio_lower : β * κ₁ ≤ (-⟪g, s⟫_ℝ / ‖s‖ ^ 2) * (‖s‖ / ‖g‖) :=
    mul_le_mul ((le_div_iff₀ (sq_pos_of_pos hs_pos)).mpr hbeta_s)
      ((le_div_iff₀ hg_pos).mpr hnorm_s_lower) hκ₁_pos.le
      (div_nonneg hgs_nonneg (sq_nonneg ‖s‖))
  have hratio_upper : |⟪g, s⟫_ℝ| / (‖g‖ * ‖s‖) ≤ 1 := by
    rw [div_le_one (mul_pos hg_pos hs_pos)]; exact abs_real_inner_le_norm g s
  exact ⟨hratio_lower, hratio_eq, hratio_upper⟩

end InexactNewtonCG

section ObjectiveAndNoiseAssumptions

variable {n : ℕ}

private lemma hasGradientAt_norm_sq (z : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) ((2 : ℝ) • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z) using 1
  · ext w; exact (real_inner_self_eq_norm_sq w).symm
  · ext v; simp [real_inner_comm]; ring

/-- **Assumption 2.2**: `f : EuclideanSpace ℝ (Fin n) → ℝ` is twice
continuously differentiable with gradient `grad` and symmetric Hessian `hess` satisfying
`lam1 • I ⪯ hess x ⪯ lamN • I` (`0 < lam1 ≤ lamN`) everywhere. -/
structure SmoothStronglyConvexObjective
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (lam1 lamN : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  hasGradientAt : ∀ x, HasGradientAt f (grad x) x
  hasFDerivAt_grad : ∀ x, HasFDerivAt grad (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x)) x
  hess_loewner : ∀ x, HasLoewnerBounds (hess x) lam1 lamN
  lam1_pos : 0 < lam1
  lam1_le_lamn : lam1 ≤ lamN

/-- Identification of `gradient f` with `grad`. -/
theorem SmoothStronglyConvexObjective.gradient_eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) :
    gradient f = grad :=
  funext fun x ↦ (hf.hasGradientAt x).gradient

/-- Identification of `TauCeti.hessianOperator f x` with
`Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x)`. -/
theorem SmoothStronglyConvexObjective.hessianOperator_eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator f x = Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x) := by
  rw [← TauCeti.fderiv_gradient, hf.gradient_eq]
  exact (hf.hasFDerivAt_grad x).fderiv

/-- Lipschitz continuity of `grad` with constant `lamN` (eq. (9), line 290):
`‖grad x - grad y‖ ≤ lamN * ‖x - y‖`. -/
theorem SmoothStronglyConvexObjective.lipschitz_grad
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖grad x - grad y‖ ≤ lamN * ‖x - y‖ := by
  let u : EuclideanSpace ℝ (Fin n) := grad x - grad y
  let d : EuclideanSpace ℝ (Fin n) := x - y
  let Hclm : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (hess z)
  by_cases hu : u = 0
  · rw [show grad x - grad y = 0 from hu, norm_zero]
    exact mul_nonneg (le_of_lt (lt_of_lt_of_le hf.lam1_pos hf.lam1_le_lamn)) (norm_nonneg _)
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let φ : ℝ → ℝ := fun t ↦ ⟪grad (y + t • d), u⟫_ℝ
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪Hclm (y + t • d) d, u⟫_ℝ t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add y
      have hgrad_t : HasDerivAt (fun s : ℝ ↦ grad (y + s • d)) (Hclm (y + t • d) d) t := by
        simpa [Function.comp_def, Hclm] using
          (hf.hasFDerivAt_grad ((fun s : ℝ ↦ y + s • d) t)).comp_hasDerivAt t hline
      convert (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hgrad_t using 1
      · ext s; simp [φ, real_inner_comm]
      · simp [real_inner_comm]
    have hcd1 : ContDiff ℝ 1 grad :=
      hf.gradient_eq ▸
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
          (hf.contDiff.fderiv_right (by norm_num))
    have hhess_cont : Continuous Hclm := by
      rw [show Hclm = fderiv ℝ grad from funext fun z ↦ (hf.hasFDerivAt_grad z).fderiv.symm]
      exact hcd1.continuous_fderiv one_ne_zero
    have hintegrand_cont : Continuous fun t : ℝ ↦ ⟪Hclm (y + t • d) d, u⟫_ℝ :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) d).continuous.comp
        (hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))).inner
        continuous_const
    have hftc : ∫ t in (0 : ℝ)..1, ⟪Hclm (y + t • d) d, u⟫_ℝ = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
        (hintegrand_cont.intervalIntegrable 0 1)
    have hφ_diff : φ 1 - φ 0 = ‖u‖ ^ 2 := by
      simp only [φ, one_smul, add_sub_cancel, zero_smul, add_zero, d, u]
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ⟪Hclm (y + t • d) d, u⟫_ℝ ≤ (lamN * ‖d‖) * ‖u‖ := fun t _ ↦ by
      have h1 := real_inner_le_norm (Hclm (y + t • d) d) u
      have h2 := (Hclm (y + t • d)).le_opNorm d
      have h3 : ‖Hclm (y + t • d)‖ ≤ lamN :=
        (hf.hess_loewner (y + t • d)).norm_toEuclideanCLM_le hf.lam1_pos hf.lam1_le_lamn
      exact h1.trans (mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg d))) (norm_nonneg u))
    have hint_le : ∫ t in (0 : ℝ)..1, ⟪Hclm (y + t • d) d, u⟫_ℝ ≤
        ∫ _ in (0 : ℝ)..1, (lamN * ‖d‖) * ‖u‖ :=
      intervalIntegral.integral_mono_on zero_le_one
        (hintegrand_cont.intervalIntegrable 0 1) intervalIntegrable_const hbound
    rw [hftc, hφ_diff, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hint_le
    nlinarith

/-- Bridge from `SmoothStronglyConvexObjective` to `TauCeti.HasLipschitzGrad lamN f grad`. -/
theorem SmoothStronglyConvexObjective.hasLipschitzGrad
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) :
    TauCeti.HasLipschitzGrad lamN f grad :=
  ⟨le_of_lt (lt_of_lt_of_le hf.lam1_pos hf.lam1_le_lamn),
    fun x ↦ (hf.hasGradientAt x).hasFDerivAt, hf.lipschitz_grad⟩

/-- Strong convexity `StrongConvexOn Set.univ lam1 f` from Assumption 2.2. -/
theorem SmoothStronglyConvexObjective.strongConvexOn
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) :
    StrongConvexOn Set.univ lam1 f := by
  rw [strongConvexOn_iff_convex]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - lam1 / 2 * ‖x‖ ^ 2
  let gφ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ grad x - lam1 • x
  let Hφ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x) -
      lam1 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hgφ : ∀ x, HasGradientAt φ (gφ x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h2 := (hasGradientAt_norm_sq x).hasFDerivAt.const_smul (lam1 / 2)
    convert (hf.hasGradientAt x).hasFDerivAt.sub h2 using 1
    ext z
    simp only [gφ, sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hgrad_eq : gradient φ = gφ := funext fun x ↦ (hgφ x).gradient
  have hHφ : ∀ x, HasFDerivAt (gradient φ) (Hφ x) x := fun x ↦ by
    rw [hgrad_eq]; exact (hf.hasFDerivAt_grad x).sub ((hasFDerivAt_id x).const_smul lam1)
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ (hgφ x).differentiableAt) (fun x _ ↦ hHφ x) (fun x _ v ↦ ?_)
  simp only [Hφ, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    Matrix.toEuclideanCLM_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, sub_nonneg]
  rw [real_inner_comm]; exact (hf.hess_loewner x).le_inner_self v

/-- First-order strong convexity tangent bound (Nesterov Theorem 2.10, line 286). -/
theorem SmoothStronglyConvexObjective.tangent_lower_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y + ⟪grad y, x - y⟫_ℝ + (lam1 / 2) * ‖x - y‖ ^ 2 ≤ f x :=
  hf.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt (hf.hasGradientAt y).hasFDerivAt x

/-- Quadratic upper bound `f x ≤ f y + ⟪grad y, x - y⟫_ℝ + (lamN / 2) * ‖x - y‖ ^ 2`. -/
theorem SmoothStronglyConvexObjective.quadratic_upper_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f x ≤ f y + ⟪grad y, x - y⟫_ℝ + (lamN / 2) * ‖x - y‖ ^ 2 :=
  hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq y x

/-- Existence and uniqueness of the global minimizer `xstar` (line 292). -/
theorem SmoothStronglyConvexObjective.existsUnique_minimizer
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) :
    ∃! xstar : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ xstar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
    hf.lam1_pos hf.strongConvexOn

/-- Vanishing of `grad` at a global minimizer `xstar`. -/
theorem SmoothStronglyConvexObjective.grad_eq_zero_of_isMinOn
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar) :
    grad xstar = 0 :=
  hf.hasLipschitzGrad.grad_eq_zero_of_isMin hxstar

/-- Gradient-norm sandwich around `xstar` (eq. (10) `\label{Lemma2}`). -/
theorem SmoothStronglyConvexObjective.grad_norm_bounds
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar)
    (x : EuclideanSpace ℝ (Fin n)) :
    lam1 * ‖x - xstar‖ ≤ ‖grad x‖ ∧ ‖grad x‖ ≤ lamN * ‖x - xstar‖ := by
  refine ⟨PaperLib.Optimization.FirstOrder.mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn
    hf.strongConvexOn hf.hasGradientAt hxstar x, ?_⟩
  simpa [hf.grad_eq_zero_of_isMinOn hxstar] using hf.lipschitz_grad x xstar

/-- Optimality-gap bounds around `xstar` (eq. (11) `\label{conv1}`). -/
theorem SmoothStronglyConvexObjective.suboptimality_bounds
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar)
    (x : EuclideanSpace ℝ (Fin n)) :
    (lam1 / 2) * ‖x - xstar‖ ^ 2 ≤ f x - f xstar ∧
      f x - f xstar ≤ (1 / (2 * lam1)) * ‖grad x‖ ^ 2 := by
  refine ⟨hf.strongConvexOn.half_mul_norm_sub_sq_le_of_isMin hxstar x, ?_⟩
  have hup := hf.tangent_lower_bound xstar x
  have hcs : -⟪grad x, xstar - x⟫_ℝ ≤ ‖grad x‖ * ‖x - xstar‖ := by
    rw [← neg_sub x xstar, inner_neg_right, neg_neg]; exact real_inner_le_norm (grad x) (x - xstar)
  have hlam1 : 0 < lam1 := hf.lam1_pos
  have h1 : f x - f xstar ≤ -⟪grad x, xstar - x⟫_ℝ - (lam1 / 2) * ‖x - xstar‖ ^ 2 := by
    rw [← norm_sub_rev xstar x]; linarith
  have hid : (1 / (2 * lam1)) * ‖grad x‖ ^ 2 -
      (‖grad x‖ * ‖x - xstar‖ - (lam1 / 2) * ‖x - xstar‖ ^ 2) =
      (lam1 * ‖x - xstar‖ - ‖grad x‖) ^ 2 / (2 * lam1) := by field_simp [hlam1.ne']; ring
  have hpos2 : 0 ≤ (lam1 * ‖x - xstar‖ - ‖grad x‖) ^ 2 / (2 * lam1) := by positivity
  linarith

/-- **Assumption 2.3** (`\label{ass1f}`, eq. (12)): bounded deterministic noise `εf > 0`. -/
def HasBoundedFunctionNoise (f ftilde : EuclideanSpace ℝ (Fin n) → ℝ) (εf : ℝ) : Prop :=
  0 < εf ∧ ∀ x : EuclideanSpace ℝ (Fin n), |f x - ftilde x| ≤ εf

/-- Unfolding lemma for `HasBoundedFunctionNoise`. -/
theorem hasBoundedFunctionNoise_def {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ} {εf : ℝ} :
    HasBoundedFunctionNoise f ftilde εf ↔
      0 < εf ∧ ∀ x : EuclideanSpace ℝ (Fin n), |f x - ftilde x| ≤ εf := Iff.rfl

/-- **Assumption 2.4** (`\label{ass2f}`, eq. (13)): controllable function evaluation noise. -/
def HasControllableFunctionNoise (f ftilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) (t θ : ℝ) : Prop :=
  0 < θ ∧ |f x - ftilde x| ≤ -θ * t * ⟪s, g⟫_ℝ ∧
    |f (x + t • s) - ftilde (x + t • s)| ≤ -θ * t * ⟪s, g⟫_ℝ

/-- Unfolding lemma for `HasControllableFunctionNoise`. -/
theorem hasControllableFunctionNoise_def {f ftilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t θ : ℝ} :
    HasControllableFunctionNoise f ftilde x g s t θ ↔
      0 < θ ∧ |f x - ftilde x| ≤ -θ * t * ⟪s, g⟫_ℝ ∧
        |f (x + t • s) - ftilde (x + t • s)| ≤ -θ * t * ⟪s, g⟫_ℝ := Iff.rfl

/-- Realization-level true gradient accuracy event (eq. (14) `\label{gacc}`). -/
def IsTrueGradientStep (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) (t η : ℝ) : Prop :=
  ‖g - grad x‖ ≤ t * η * ‖g‖

/-- Unfolding lemma for `IsTrueGradientStep`. -/
theorem isTrueGradientStep_def {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x g : EuclideanSpace ℝ (Fin n)} {t η : ℝ} :
    IsTrueGradientStep grad x g t η ↔ ‖g - grad x‖ ≤ t * η * ‖g‖ := Iff.rfl

/-- Triangle inequality consequence on true iterations (eq. (15) `\label{truecons}`):
`‖grad x‖ ≤ (1 + t * η) * ‖g‖`. -/
theorem IsTrueGradientStep.norm_grad_le
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x g : EuclideanSpace ℝ (Fin n)} {t η : ℝ}
    (htrue : IsTrueGradientStep grad x g t η) :
    ‖grad x‖ ≤ (1 + t * η) * ‖g‖ := by
  have h1 : ‖g - grad x‖ ≤ t * η * ‖g‖ := htrue
  have htri : ‖grad x‖ ≤ ‖grad x - g‖ + ‖g‖ := by
    simpa [sub_add_cancel] using norm_add_le (grad x - g) g
  rw [norm_sub_rev] at htri; linarith

/-- **Assumption 2.5** (`\label{gacc}`, eq. (14)): using canonical filtration indexing where
`ℱ k` is the history at the start of iteration `k` (so `I k` is `ℱ (k + 1)`-measurable),
`P(I k = 1 | ℱ k) ≥ 1 - δ_g` almost surely for all `k : ℕ`, with `δ_g ∈ (0, 1)`. -/
def IsProbAccurateGradient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (I : ℕ → Ω → Prop) (δ_g : ℝ) : Prop :=
  0 < δ_g ∧ δ_g < 1 ∧
    ∀ k : ℕ, ∀ᵐ ω ∂P, 1 - δ_g ≤ P[Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω

/-- Unfolding lemma for `IsProbAccurateGradient`. -/
theorem isProbAccurateGradient_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → Prop} {δ_g : ℝ} :
    IsProbAccurateGradient P ℱ I δ_g ↔
      0 < δ_g ∧ δ_g < 1 ∧
        ∀ k : ℕ, ∀ᵐ ω ∂P, 1 - δ_g ≤ P[Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω :=
  Iff.rfl

/-- **Assumption 2.6** (`\label{assH}`, eq. (16)): for all `k ≥ 0`, `lam1 • I ⪯ H k ⪯ lamN • I`. -/
def HasUniformlyBoundedSPDModel (H : ℕ → Matrix (Fin n) (Fin n) ℝ) (lam1 lamN : ℝ) : Prop :=
  0 < lam1 ∧ lam1 ≤ lamN ∧ ∀ k : ℕ, HasLoewnerBounds (H k) lam1 lamN

/-- Unfolding lemma for `HasUniformlyBoundedSPDModel`. -/
theorem hasUniformlyBoundedSPDModel_def {H : ℕ → Matrix (Fin n) (Fin n) ℝ} {lam1 lamN : ℝ} :
    HasUniformlyBoundedSPDModel H lam1 lamN ↔
      0 < lam1 ∧ lam1 ≤ lamN ∧ ∀ k : ℕ, HasLoewnerBounds (H k) lam1 lamN := Iff.rfl

end ObjectiveAndNoiseAssumptions

section NonVacuityWitnesses

private lemma diagonal_fin_two_loewner :
    HasLoewnerBounds (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) 1 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
  · have hsub : H - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]; norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  · have hsub : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H = Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]; norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)

/-- Non-vacuity witness for **Assumption 2.2** (`SmoothStronglyConvexObjective`) on
`EuclideanSpace ℝ (Fin 2)` with `f x = (1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)` and
`hess x = Matrix.diagonal ![1, 2] ≠ 1`. -/
theorem smoothStronglyConvexObjective_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      SmoothStronglyConvexObjective f grad hess 1 2 ∧
      hess 0 ≠ 1 ∧ IsMinOn f Set.univ 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (p0 x ^ 2 + 2 * p1 x ^ 2)
  let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H x
  let hess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ H
  refine ⟨f, grad, hess, ⟨by fun_prop, ?_,
      fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt,
      fun _ ↦ diagonal_fin_two_loewner, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ((p0.hasFDerivAt (x := x)).pow 2 |>.add
      (((p1.hasFDerivAt (x := x)).pow 2).const_mul 2)).const_mul (1 / 2) using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, add_apply, smul_eq_mul]
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    simp [p0, p1, H, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
  · intro h; have h11 := congr_fun (congr_fun h 1) 1; simp [hess, H] at h11
  · intro x _; change f 0 ≤ f x; simp only [f, p0, p1, PiLp.proj_apply, PiLp.zero_apply]
    norm_num; positivity

/-- Non-vacuity witness for `IsInexactNewtonStep` on `EuclideanSpace ℝ (Fin 2)` with
`H = Matrix.diagonal ![1, 2]`. -/
theorem inexactNewtonStep_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    ∃ (g s r : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      g ≠ 0 ∧ s ≠ 0 ∧ r ≠ 0 ∧ 0 < η ∧ η < 1 ∧ HasLoewnerBounds H 1 2 ∧
      IsInexactNewtonStep H g s r η ∧
      IsInexactNewtonStep H g (H.cgIterate (-g) 0 2) 0 η := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 2, -1]
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let η : ℝ := 1 / 2
  have hg : g ≠ 0 := fun h ↦ by simpa [g] using congr_fun (congr_arg WithLp.ofLp h) 0
  have hs : s ≠ 0 := fun h ↦ by simpa [s] using congr_fun (congr_arg WithLp.ofLp h) 1
  have hr : r ≠ 0 := fun h ↦ by simpa [r] using congr_fun (congr_arg WithLp.ofLp h) 0
  have hH : HasLoewnerBounds H 1 2 := diagonal_fin_two_loewner
  have hinexact : IsInexactNewtonStep H g s r η := by
    refine ⟨?_, ?_⟩
    · apply WithLp.ofLp_injective 2; ext i; rw [Matrix.ofLp_toEuclideanCLM]
      fin_cases i
      · simp [H, g, s, r, Matrix.mulVec, dotProduct]; norm_num
      · simp [H, g, s, r, Matrix.mulVec, dotProduct]
    · have hr_norm : ‖r‖ = 1 / 2 := by rw [EuclideanSpace.norm_eq]; simp [r, Fin.sum_univ_two]
      have hg_ge : (1 : ℝ) ≤ ‖g‖ := by
        have hsq : (1 : ℝ) ^ 2 ≤ ‖g‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [g, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg g]
      rw [hr_norm]; nlinarith
  have hcg2 : IsInexactNewtonStep H g (H.cgIterate (-g) 0 2) 0 η := by
    have hpd : H.PosDef := hH.posDef (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [Matrix.cgIterate_eq_of_card_le hpd (-g) 0 (by simp), Matrix.toEuclideanCLM_apply]
      have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hpd.isUnit
      simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv H hdet]
    · simp only [norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg g)
  exact ⟨g, s, r, η, hg, hs, hr, by norm_num, by norm_num, hH, hinexact, hcg2⟩

end NonVacuityWitnesses

end Papers.arxiv_2205_06710
