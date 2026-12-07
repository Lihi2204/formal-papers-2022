module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh
   Nguyen, "Distributionally Robust Fair Principal Components via Geodesic Descents",
   arXiv:2202.03071 (v1), https://arxiv.org/abs/2202.03071. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelQR
public import PaperLib.Optimization.RiemannianGradient.StiefelSubgradient
public import Papers.arxiv_2202_03071.Subgradient

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Papers.arxiv_2202_03071.Reformulation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Stiefel Retractions, Riemannian Subgradient Descent, and Sublinear Convergence

This module formalizes Section 4.3 (`eq:polar_retraction`), Section 4.4 Algorithm 1 (`alg:RGD-U`),
and Theorem 4.3 (`thm:convergence`, proof lines 650–652) of Hieu Vu, Toan Tran, Man-Chung Yue, and
Viet Anh Nguyen, "Distributionally Robust Fair Principal Components via Geodesic Descents"
(`arXiv:2202.03071v1`), together with a non-degenerate `Fin 3 × Fin 2` joint non-vacuity witness:

* QR and polar Stiefel retractions `qrRetraction` and `polarRetraction`, their global Boumal-type
  retraction bounds `hasStiefelRetractionBounds_qrRetraction` (`(2, 4)`) and
  `hasStiefelRetractionBounds_polarRetraction` (`(1, 1)`), and the closed-form inverse square-root
  formula `polarRetraction_eq_mul_rpow` (`eq:polar_retraction`).
* Algorithm 1 (`alg:RGD-U`): constant stepsize `rgdStepSize`, iterate sequence `rgdIterateSeq`,
  final iterate `rgdOutput`, and Stiefel manifold invariance `rgdIterateSeq_mem`,
  `rgdIterateSeq_mem_polar`, and `rgdIterateSeq_mem_qr`.
* Theorem 4.3 (`thm:convergence`): Moreau envelope boundedness below
  `bddBelow_stiefelMoreauEnvelope_complementObj`, general retraction convergence
  `rgd_convergence_of_hasStiefelRetractionBounds` (and `Finset.inf'` form), explicit
  instantiations `rgd_convergence_polar` (rate constant `2 L_eff^3 (L_eff + 1)`) and
  `rgd_convergence_qr` (rate constant `32 L_eff^4 + 8 L_eff^3`), where `L_eff = 3 L`, and
  counterexample `euclideanSubgrad_norm_complementLipConst_counterexample` showing `‖∇F(U)‖_F`
  can exceed `L` (`4 > 2` even for `M_b = I_2`).
* Intended-domain joint non-vacuity witness `joint_nonvacuity_witness` on `Fin 3 × Fin 2` (`d = 3`,
  `k = 1`, `d - k = 2`) with distinct non-diagonal positive definite subgroup second-moment
  matrices, linking `droInnerVal`, `complementObj`, and Theorem 4.3 for all `τ : ℕ`.

## Main declarations

* `Papers.arxiv_2202_03071.qrRetraction`, `Papers.arxiv_2202_03071.polarRetraction`,
  `Papers.arxiv_2202_03071.hasStiefelRetractionBounds_qrRetraction`,
  `Papers.arxiv_2202_03071.hasStiefelRetractionBounds_polarRetraction`,
  `Papers.arxiv_2202_03071.polarRetraction_eq_mul_rpow`.
* `Papers.arxiv_2202_03071.rgdStepSize`, `Papers.arxiv_2202_03071.rgdIterateSeq`,
  `Papers.arxiv_2202_03071.rgdOutput`, `Papers.arxiv_2202_03071.rgdIterateSeq_zero`,
  `Papers.arxiv_2202_03071.rgdIterateSeq_succ`, `Papers.arxiv_2202_03071.rgdIterateSeq_mem`,
  `Papers.arxiv_2202_03071.rgdIterateSeq_mem_polar`,
  `Papers.arxiv_2202_03071.rgdIterateSeq_mem_qr`.
* `Papers.arxiv_2202_03071.rgd_convergence_of_hasStiefelRetractionBounds`,
  `Papers.arxiv_2202_03071.rgd_convergence_of_hasStiefelRetractionBounds_inf_le`,
  `Papers.arxiv_2202_03071.rgd_convergence_polar`,
  `Papers.arxiv_2202_03071.rgd_convergence_qr`,
  `Papers.arxiv_2202_03071.euclideanSubgrad_norm_complementLipConst_counterexample`.
* `Papers.arxiv_2202_03071.joint_nonvacuity_witness`.

## Source correspondence

* `iclr2022_conference.tex` Section 4.3, equation `eq:polar_retraction` (lines 315–322):
  `qrRetraction`, `polarRetraction`, `hasStiefelRetractionBounds_qrRetraction`,
  `hasStiefelRetractionBounds_polarRetraction`, `polarRetraction_eq_mul_rpow`.
* `iclr2022_conference.tex` Section 4.4, Algorithm 1 `alg:RGD-U` (lines 326–340):
  `rgdStepSize`, `rgdIterateSeq`, `rgdOutput`, `rgdIterateSeq_zero`, `rgdIterateSeq_succ`,
  `rgdIterateSeq_mem`, `rgdIterateSeq_mem_polar`, `rgdIterateSeq_mem_qr`.
* `iclr2022_conference.tex` Section 4.4, Theorem 4.3 `thm:convergence` (lines 370–375, proof
  lines 650–652): `bddBelow_stiefelMoreauEnvelope_complementObj`,
  `sInf_stiefelMoreauEnvelope_complementObj_le`,
  `rgd_convergence_of_hasStiefelRetractionBounds`,
  `rgd_convergence_of_hasStiefelRetractionBounds_inf_le`,
  `rgd_convergence_polar`, `rgd_convergence_qr`,
  `euclideanSubgrad_norm_complementLipConst_counterexample`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2202_03071

/-! ### 1. QR and Polar Retractions on the Stiefel Manifold (Section 4.3) -/

section Retractions

/-- QR-factorization retraction $\mathrm{Rtr}^{\mathrm{qf}}_U(\Delta) = \mathrm{qf}(U + \Delta)$
on the Stiefel manifold (`iclr2022_conference.tex` line 317). -/
@[expose] def qrRetraction {d r : ℕ} (U Δ : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.stiefelQR (U + Δ)

/-- Definitional expansion of `qrRetraction`. -/
theorem qrRetraction_def {d r : ℕ} (U Δ : Matrix (Fin d) (Fin r) ℝ) :
    qrRetraction U Δ = Matrix.stiefelQR (U + Δ) := rfl

/-- Evaluation lemma for `qrRetraction`. -/
@[simp, grind =]
theorem qrRetraction_apply {d r : ℕ} (U Δ : Matrix (Fin d) (Fin r) ℝ) :
    qrRetraction U Δ = Matrix.stiefelQR (U + Δ) := rfl

/-- Polar-decomposition retraction $\mathrm{Rtr}^{\mathrm{polar}}_U(\Delta)$ on the Stiefel
manifold (`iclr2022_conference.tex` equation `eq:polar_retraction`, line 321). -/
@[expose] def polarRetraction {d r : ℕ} (U Δ : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  Matrix.stiefelPolarFactor (U + Δ)

/-- Definitional expansion of `polarRetraction`. -/
theorem polarRetraction_def {d r : ℕ} (U Δ : Matrix (Fin d) (Fin r) ℝ) :
    polarRetraction U Δ = Matrix.stiefelPolarFactor (U + Δ) := rfl

/-- Evaluation lemma for `polarRetraction`. -/
@[simp, grind =]
theorem polarRetraction_apply {d r : ℕ} (U Δ : Matrix (Fin d) (Fin r) ℝ) :
    polarRetraction U Δ = Matrix.stiefelPolarFactor (U + Δ) := rfl

/-- Global Boumal-type `(2, 4)` retraction bounds for `qrRetraction`. -/
theorem hasStiefelRetractionBounds_qrRetraction {d r : ℕ} :
    Matrix.HasStiefelRetractionBounds (qrRetraction (d := d) (r := r)) 2 4 :=
  Matrix.hasStiefelRetractionBounds_qr

/-- `qrRetraction` is a Stiefel retraction. -/
theorem isStiefelRetraction_qrRetraction {d r : ℕ} :
    Matrix.IsStiefelRetraction (qrRetraction (d := d) (r := r)) :=
  hasStiefelRetractionBounds_qrRetraction.isStiefelRetraction

/-- Global Boumal-type `(1, 1)` retraction bounds for `polarRetraction`. -/
theorem hasStiefelRetractionBounds_polarRetraction {d r : ℕ} :
    Matrix.HasStiefelRetractionBounds (polarRetraction (d := d) (r := r)) 1 1 :=
  Matrix.hasStiefelRetractionBounds_polar

/-- `polarRetraction` is a Stiefel retraction. -/
theorem isStiefelRetraction_polarRetraction {d r : ℕ} :
    Matrix.IsStiefelRetraction (polarRetraction (d := d) (r := r)) :=
  hasStiefelRetractionBounds_polarRetraction.isStiefelRetraction

private lemma isUnit_one_add_transpose_mul_of_mem_stiefelTangentSubspace {d r : ℕ}
    {U Δ : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hΔ : Δ ∈ Matrix.stiefelTangentSubspace U) :
    IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Δᵀ * Δ) := by
  let G : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + Δᵀ * Δ
  have hgram : (U + Δ)ᵀ * (U + Δ) = G :=
    Matrix.transpose_add_mul_add_of_mem_stiefelTangentSubspace hU hΔ
  have hker : LinearMap.ker G.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hGx : G.toEuclideanLin x = 0 := LinearMap.mem_ker.mp hx
    have hinner : ⟪x, G.toEuclideanLin x⟫ = 0 := by rw [hGx, inner_zero_right]
    have hquad : ⟪x, G.toEuclideanLin x⟫ = ‖(U + Δ).toEuclideanLin x‖ ^ 2 := by
      rw [← hgram, ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.comp_apply,
        Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same]
    rw [hquad] at hinner
    have hUx : (U + Δ).toEuclideanLin x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
    have hrank : (U + Δ).rank = Fintype.card (Fin r) :=
      Matrix.rank_add_eq_card_of_mem_stiefelTangentSubspace hU hΔ
    have hkerU : LinearMap.ker (U + Δ).toEuclideanLin = ⊥ :=
      (Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot (U + Δ)).mp hrank
    exact (Submodule.eq_bot_iff _).mp hkerU x (LinearMap.mem_ker.mpr hUx)
  have hdet : G.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h ↦ hv_ne (congr_arg WithLp.ofLp h)
    have hx_mem : x ∈ LinearMap.ker G.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      ext i
      exact congr_fun hv_mul i
    rw [hker, Submodule.mem_bot] at hx_mem
    exact hx_ne hx_mem
  exact (Matrix.isUnit_iff_isUnit_det G).mpr (Ne.isUnit hdet)

/-- Closed-form inverse square-root identity for the polar retraction
(`iclr2022_conference.tex` equation `eq:polar_retraction`, line 321):
for $U \in \mathcal{M}$ and $\Delta \in T_U \mathcal{M}$,
$$\mathrm{Rtr}^{\mathrm{polar}}_U(\Delta) = (U + \Delta)(I_r + \Delta^\top \Delta)^{-1/2}.$$ -/
theorem polarRetraction_eq_mul_rpow {d r : ℕ} {U Δ : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hΔ : Δ ∈ Matrix.stiefelTangentSubspace U) :
    polarRetraction U Δ =
      (U + Δ) * CFC.rpow ((1 : Matrix (Fin r) (Fin r) ℝ) + Δᵀ * Δ) (-(1 / 2 : ℝ)) := by
  let G : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + Δᵀ * Δ
  have hgram : (U + Δ)ᵀ * (U + Δ) = G :=
    Matrix.transpose_add_mul_add_of_mem_stiefelTangentSubspace hU hΔ
  have hG_psd : G.PosSemidef := by
    rw [← hgram]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (U + Δ)
  have hG_nn : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ G := Matrix.nonneg_iff_posSemidef.mpr hG_psd
  have hG_unit : IsUnit G := isUnit_one_add_transpose_mul_of_mem_stiefelTangentSubspace hU hΔ
  obtain ⟨U₀, V₀, hU₀, hV₀, hV₀Vt, hSVD, _⟩ :=
    Matrix.exists_thinSVD_of_card_le (Matrix.mem_stiefelMatrixSet_iff.mp hU).card_le (U + Δ)
  let σ : Fin (Fintype.card (Fin r)) → ℝ := fun k ↦ (U + Δ).toEuclideanLin.singularValues k
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k ↦ (U + Δ).toEuclideanLin.singularValues_nonneg k
  have hPF_mem : U₀ * V₀ᵀ ∈
      NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin r)) (U + Δ) :=
    Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU₀ hV₀ hV₀Vt hσ_nn hSVD
  rw [Matrix.metricProjSet_stiefelMatrixSet_add_eq_singleton hU hΔ, Set.mem_singleton_iff]
    at hPF_mem
  have hPF : polarRetraction U Δ = U₀ * V₀ᵀ := hPF_mem.symm
  let R : Matrix (Fin r) (Fin r) ℝ := V₀ * Matrix.diagonal σ * V₀ᵀ
  let L : Matrix (Fin r) (Fin (Fintype.card (Fin r))) ℝ :=
    V₀ * Matrix.diagonal (fun k ↦ Real.sqrt (σ k))
  have hR_psd : R.PosSemidef := by
    have hRL : R = L * Lᵀ := by
      have hdiag : Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *
          Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) = Matrix.diagonal σ := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Real.mul_self_sqrt (hσ_nn i)]
        · simp [hij]
      calc R = V₀ * (Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *
              Matrix.diagonal (fun k ↦ Real.sqrt (σ k))) * V₀ᵀ := by
            rw [hdiag]
        _ = L * Lᵀ := by
            simp only [L, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hRL]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  have hR_nn : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ R := Matrix.nonneg_iff_posSemidef.mpr hR_psd
  have hRR : R * R = G := by
    calc R * R = V₀ * Matrix.diagonal σ * (V₀ᵀ * V₀) * Matrix.diagonal σ * V₀ᵀ := by
          simp only [R, Matrix.mul_assoc]
      _ = V₀ * (Matrix.diagonal σ * Matrix.diagonal σ) * V₀ᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hV₀, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U₀ * Matrix.diagonal σ * V₀ᵀ)ᵀ * (U₀ * Matrix.diagonal σ * V₀ᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose]
          calc V₀ * (Matrix.diagonal σ * Matrix.diagonal σ) * V₀ᵀ
              = V₀ * Matrix.diagonal σ * (U₀ᵀ * U₀) * Matrix.diagonal σ * V₀ᵀ := by
                  rw [Matrix.isOrthonormalCols_iff.mp hU₀, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
            _ = V₀ * (Matrix.diagonal σ * U₀ᵀ) * (U₀ * Matrix.diagonal σ * V₀ᵀ) := by
                  simp only [Matrix.mul_assoc]
      _ = (U + Δ)ᵀ * (U + Δ) := by rw [← hSVD]
      _ = G := hgram
  let S : Matrix (Fin r) (Fin r) ℝ := CFC.rpow G (1 / 2 : ℝ)
  have hS_nn : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ S := CFC.rpow_nonneg
  have hSS : S * S = G := by
    dsimp only [S]
    rw [CFC.rpow_eq_pow, ← CFC.rpow_add hG_unit]
    norm_num [CFC.rpow_one G hG_nn]
  have hRS : R = S := by
    have h1 : CFC.sqrt G = R := (CFC.sqrt_eq_iff G R hG_nn hR_nn).mpr hRR
    have h2 : CFC.sqrt G = S := (CFC.sqrt_eq_iff G S hG_nn hS_nn).mpr hSS
    exact h1.symm.trans h2
  have hdecomp : U + Δ = polarRetraction U Δ * S := by
    rw [← hRS, hPF, hSVD]
    calc U₀ * Matrix.diagonal σ * V₀ᵀ
        = U₀ * (V₀ᵀ * V₀) * Matrix.diagonal σ * V₀ᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hV₀, Matrix.mul_one]
      _ = (U₀ * V₀ᵀ) * (V₀ * Matrix.diagonal σ * V₀ᵀ) := by
            simp only [Matrix.mul_assoc]
  rw [hdecomp, Matrix.mul_assoc]
  dsimp only [S]
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, ← CFC.rpow_add hG_unit]
  norm_num [CFC.rpow_zero G hG_nn]

end Retractions

/-! ### 2. Riemannian Subgradient Descent Algorithm (`alg:RGD-U`) -/

section Algorithm1

/-- Constant stepsize $\gamma_t \equiv \frac{1}{\sqrt{\tau + 1}}$ in Algorithm 1 (`alg:RGD-U`,
`iclr2022_conference.tex` line 336). -/
@[expose] def rgdStepSize (τ : ℕ) : ℝ :=
  1 / Real.sqrt ((τ : ℝ) + 1)

/-- Definitional expansion of `rgdStepSize`. -/
theorem rgdStepSize_def (τ : ℕ) :
    rgdStepSize τ = 1 / Real.sqrt ((τ : ℝ) + 1) := rfl

/-- Evaluation lemma for `rgdStepSize`. -/
@[simp, grind =]
theorem rgdStepSize_apply (τ : ℕ) :
    rgdStepSize τ = 1 / Real.sqrt ((τ : ℝ) + 1) := rfl

/-- Sequence of iterates $\{U_t\}_{t \ge 0}$ generated by Algorithm 1 (`alg:RGD-U`, lines 326–340)
with retraction `Rtr`, horizon `τ`, and initial point `U₀`. -/
@[expose] def rgdIterateSeq {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) : ℕ → Matrix (Fin d) (Fin r) ℝ :=
  Optimization.stiefelSubgradDescentSeq Rtr (riemannianSubgrad p M eps lam)
    (rgdStepSize τ) U₀

/-- Definitional expansion of `rgdIterateSeq`. -/
theorem rgdIterateSeq_def {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    rgdIterateSeq Rtr p M eps lam τ U₀ =
      Optimization.stiefelSubgradDescentSeq Rtr (riemannianSubgrad p M eps lam)
        (rgdStepSize τ) U₀ := rfl

/-- Evaluation lemma for `rgdIterateSeq`. -/
@[simp, grind =]
theorem rgdIterateSeq_apply {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) (t : ℕ) :
    rgdIterateSeq Rtr p M eps lam τ U₀ t =
      Optimization.stiefelSubgradDescentSeq Rtr (riemannianSubgrad p M eps lam)
        (rgdStepSize τ) U₀ t := rfl

/-- Final output iterate $U_\tau$ returned by Algorithm 1 (`alg:RGD-U`, line 338). -/
@[expose] def rgdOutput {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  rgdIterateSeq Rtr p M eps lam τ U₀ τ

/-- Definitional expansion of `rgdOutput`. -/
theorem rgdOutput_def {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    rgdOutput Rtr p M eps lam τ U₀ = rgdIterateSeq Rtr p M eps lam τ U₀ τ := rfl

/-- Evaluation lemma for `rgdOutput`. -/
@[simp, grind =]
theorem rgdOutput_apply {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    rgdOutput Rtr p M eps lam τ U₀ = rgdIterateSeq Rtr p M eps lam τ U₀ τ := rfl

/-- Initial iterate `rgdIterateSeq ... 0 = U₀`. -/
theorem rgdIterateSeq_zero {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    rgdIterateSeq Rtr p M eps lam τ U₀ 0 = U₀ :=
  Optimization.stiefelSubgradDescentSeq_zero _ _ _ _

/-- One-step update $U_{t+1} = \mathrm{Rtr}_{U_t}(-\gamma_t \mathrm{grad}\, F(U_t))$ of
Algorithm 1 (`alg:RGD-U`, line 336). -/
theorem rgdIterateSeq_succ {d r : ℕ}
    (Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) (U₀ : Matrix (Fin d) (Fin r) ℝ) (t : ℕ) :
    rgdIterateSeq Rtr p M eps lam τ U₀ (t + 1) =
      Rtr (rgdIterateSeq Rtr p M eps lam τ U₀ t)
        (-(rgdStepSize τ • riemannianSubgrad p M eps lam
          (rgdIterateSeq Rtr p M eps lam τ U₀ t))) :=
  Optimization.stiefelSubgradDescentSeq_succ _ _ _ _ t

/-- Every iterate generated by Algorithm 1 remains on `Matrix.stiefelMatrixSet (Fin d) (Fin r)`
whenever `U₀` is on the Stiefel manifold and `Rtr` maps tangent directions into the manifold. -/
theorem rgdIterateSeq_mem {d r : ℕ}
    {Rtr : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (τ : ℕ) {U₀ : Matrix (Fin d) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hRtr : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r),
      ∀ Δ ∈ Matrix.stiefelTangentSubspace U,
        Rtr U Δ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (t : ℕ) :
    rgdIterateSeq Rtr p M eps lam τ U₀ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
  Optimization.stiefelSubgradDescentSeq_mem hU₀ hRtr
    (fun _ hU ↦ riemannianSubgrad_mem_stiefelTangentSubspace p M eps lam hU) t

/-- Every iterate of Algorithm 1 with `polarRetraction` remains on the Stiefel manifold. -/
theorem rgdIterateSeq_mem_polar {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) (τ : ℕ)
    {U₀ : Matrix (Fin d) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) (t : ℕ) :
    rgdIterateSeq polarRetraction p M eps lam τ U₀ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
  rgdIterateSeq_mem p M eps lam τ hU₀
    (fun _ hU _ hΔ ↦ hasStiefelRetractionBounds_polarRetraction.mem_stiefelMatrixSet hU hΔ) t

/-- Every iterate of Algorithm 1 with `qrRetraction` remains on the Stiefel manifold. -/
theorem rgdIterateSeq_mem_qr {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) (τ : ℕ)
    {U₀ : Matrix (Fin d) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) (t : ℕ) :
    rgdIterateSeq qrRetraction p M eps lam τ U₀ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
  rgdIterateSeq_mem p M eps lam τ hU₀
    (fun _ hU _ hΔ ↦ hasStiefelRetractionBounds_qrRetraction.mem_stiefelMatrixSet hU hΔ) t

end Algorithm1

/-! ### 3. Sublinear Convergence Guarantees (`thm:convergence`) -/

section Convergence

/-- The Moreau envelope of `complementObj` is bounded below on the compact Stiefel manifold
`Matrix.stiefelMatrixSet (Fin d) (Fin r)` whenever `0 < μ` and `r ≤ d`. -/
theorem bddBelow_stiefelMoreauEnvelope_complementObj {d r : ℕ} (hrd : r ≤ d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam μ : ℝ) (hμ : 0 < μ) :
    BddBelow (Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ ''
      Matrix.stiefelMatrixSet (Fin d) (Fin r)) := by
  have hcomp : IsCompact (Matrix.stiefelMatrixSet (Fin d) (Fin r)) :=
    Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin r)
  have hne : (Matrix.stiefelMatrixSet (Fin d) (Fin r)).Nonempty :=
    (Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin r)).mpr (by simp [hrd])
  obtain ⟨W₀, hW₀_mem, hW₀_min⟩ :=
    hcomp.exists_isMinOn hne (continuousOn_complementObj p M eps lam)
  refine ⟨complementObj p M eps lam W₀, ?_⟩
  rintro _ ⟨U, _, rfl⟩
  have hle_pt : ∀ Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r),
      complementObj p M eps lam W₀ ≤
        complementObj p M eps lam Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2 := fun Z hZ ↦ by
    have h1 : complementObj p M eps lam W₀ ≤ complementObj p M eps lam Z := hW₀_min hZ
    have h2 : 0 ≤ (1 / (2 * μ)) * ‖Z - U‖ ^ 2 := by positivity
    linarith
  have hbdd_U : BddBelow ((fun Z : Matrix (Fin d) (Fin r) ℝ ↦
      complementObj p M eps lam Z + (1 / (2 * μ)) * ‖Z - U‖ ^ 2) ''
        Matrix.stiefelMatrixSet (Fin d) (Fin r)) := by
    refine ⟨complementObj p M eps lam W₀, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    exact hle_pt Z hZ
  rw [Optimization.stiefelMoreauEnvelope_def]
  exact le_csInf ⟨_, ⟨W₀, hW₀_mem, rfl⟩⟩ fun _ ⟨Z, hZ, hZeq⟩ ↦ hZeq ▸ hle_pt Z hZ

/-- The infimum `sInf (stiefelMoreauEnvelope ... '' stiefelMatrixSet ...)` is a valid global lower
bound `F_min` for Theorem 4.3 when `0 < μ` and `r ≤ d`. -/
theorem sInf_stiefelMoreauEnvelope_complementObj_le {d r : ℕ} (hrd : r ≤ d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam μ : ℝ) (hμ : 0 < μ)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    sInf (Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ ''
      Matrix.stiefelMatrixSet (Fin d) (Fin r)) ≤
        Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U :=
  csInf_le (bddBelow_stiefelMoreauEnvelope_complementObj hrd p M eps lam μ hμ) ⟨U, hU, rfl⟩

private lemma inner_mul_transpose_pos_of_posDef {d k : ℕ} (hkd : k < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) :
    0 < ⟪U * Uᵀ, B⟫ := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have hr : 0 < d - k := Nat.sub_pos_of_lt hkd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hmin_pos : 0 < hB.isHermitian.eigenvalues₀ idxMin := by
    rw [← hB.isHermitian.eigenvalues_apply_equivOfCardEq idxMin]
    exact hB.eigenvalues_pos (e idxMin)
  have hlow := mul_eigenvalues₀_last_le_inner_mul_transpose hd hB.isHermitian hU
  have hr_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := Nat.cast_pos.mpr hr
  exact lt_of_lt_of_le (mul_pos hr_pos hmin_pos) hlow

private lemma norm_riemannianSubgrad_le_norm_euclideanSubgrad {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ‖riemannianSubgrad p M eps lam U‖ ≤ ‖euclideanSubgrad p M eps lam U‖ := by
  rw [riemannianSubgrad_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [Matrix.norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hU
    (euclideanSubgrad p M eps lam U),
    sq_nonneg ‖Uᵀ * euclideanSubgrad p M eps lam U‖]

/-- **Theorem 4.3 (`thm:convergence`, general retraction form)**: for any Stiefel retraction `Rtr`
with global Boumal-type bounds `(k₁, k₂)`, convex-regime parameters `0 ≤ λ ≤ p_b`, positive definite
matrices `M_b ≻ 0`, any Euclidean subgradient norm bound `L_eff > 0`, and `μ = 1 / (4 L_eff)`,
there exists `t ∈ {0, ..., τ}` such that the Moreau stationarity gap satisfies
$$\mathrm{gap}_\mu(U_t) \le
\frac{2\sqrt{F_\mu(U_0) - F_{\min} + 2 k_2^2 L_{\mathrm{eff}}^4 + 2 k_1^2 L_{\mathrm{eff}}^3}}
{(\tau + 1)^{1/4}}.$$ -/
theorem rgd_convergence_of_hasStiefelRetractionBounds {d k : ℕ} (hkd : k < d)
    {Rtr : Matrix (Fin d) (Fin (d - k)) ℝ → Matrix (Fin d) (Fin (d - k)) ℝ →
      Matrix (Fin d) (Fin (d - k)) ℝ}
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ b : Fin 2, (M b).PosDef) (heps : ∀ b : Fin 2, 0 ≤ eps b)
    (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U₀ : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    {k₁ k₂ : ℝ} (hR : Matrix.HasStiefelRetractionBounds Rtr k₁ k₂)
    {L_eff μ F_min : ℝ} (τ : ℕ)
    (hL : 0 < L_eff) (hμ : μ = 1 / (4 * L_eff))
    (hEucl : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      ‖euclideanSubgrad p M eps lam U‖ ≤ L_eff)
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      F_min ≤ Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U) :
    ∃ t ∈ Finset.range (τ + 1),
      Optimization.stiefelMoreauGap (complementObj p M eps lam) μ
          (rgdIterateSeq Rtr p M eps lam τ U₀ t) ≤
        2 * Real.sqrt
          (Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U₀ - F_min +
            (2 * k₂ ^ 2 * L_eff ^ 4 + 2 * k₁ ^ 2 * L_eff ^ 3)) /
          ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hcard : Fintype.card (Fin (d - k)) ≤ Fintype.card (Fin d) := by simp
  have hf : ContinuousOn (complementObj p M eps lam)
      (Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) :=
    continuousOn_complementObj p M eps lam
  have hcurv : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      ⟪riemannianSubgrad p M eps lam U,
        Optimization.stiefelProxPoint (complementObj p M eps lam) μ U - U⟫ ≤
      complementObj p M eps lam (Optimization.stiefelProxPoint (complementObj p M eps lam) μ U) -
        complementObj p M eps lam U +
        (1 / 2 : ℝ) * L_eff *
          ‖Optimization.stiefelProxPoint (complementObj p M eps lam) μ U - U‖ ^ 2 := by
    intro U hU
    have hProx_mem : Optimization.stiefelProxPoint (complementObj p M eps lam) μ U ∈
        Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)) :=
      Optimization.stiefelProxPoint_mem
        (Optimization.exists_isStiefelProxPoint_of_continuousOn hcard hf)
    exact inner_riemannianSubgrad_sub_le_of_norm_le p M eps lam
      (fun b ↦ (hM_pd b).posSemidef) heps hlam_nn hlam_le hU hProx_mem
      (fun b ↦ inner_mul_transpose_pos_of_posDef hkd (hM_pd b) hU) (hEucl U hU)
  exact Optimization.stiefelSubgradDescent_convergence τ hL hμ rfl hU₀ hR hf hFmin
    (fun U hU ↦ riemannianSubgrad_mem_stiefelTangentSubspace p M eps lam hU)
    (fun U hU ↦ (norm_riemannianSubgrad_le_norm_euclideanSubgrad p M eps lam hU).trans
      (hEucl U hU))
    hcurv
    (fun _ _ ↦ Or.inl (by norm_num))

/-- `Finset.inf'` formulation of `rgd_convergence_of_hasStiefelRetractionBounds` over
`t ∈ Finset.range (τ + 1)`. -/
theorem rgd_convergence_of_hasStiefelRetractionBounds_inf_le {d k : ℕ} (hkd : k < d)
    {Rtr : Matrix (Fin d) (Fin (d - k)) ℝ → Matrix (Fin d) (Fin (d - k)) ℝ →
      Matrix (Fin d) (Fin (d - k)) ℝ}
    (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ b : Fin 2, (M b).PosDef) (heps : ∀ b : Fin 2, 0 ≤ eps b)
    (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U₀ : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    {k₁ k₂ : ℝ} (hR : Matrix.HasStiefelRetractionBounds Rtr k₁ k₂)
    {L_eff μ F_min : ℝ} (τ : ℕ)
    (hL : 0 < L_eff) (hμ : μ = 1 / (4 * L_eff))
    (hEucl : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      ‖euclideanSubgrad p M eps lam U‖ ≤ L_eff)
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      F_min ≤ Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U) :
    (Finset.range (τ + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ Optimization.stiefelMoreauGap (complementObj p M eps lam) μ
          (rgdIterateSeq Rtr p M eps lam τ U₀ t)) ≤
      2 * Real.sqrt
        (Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U₀ - F_min +
          (2 * k₂ ^ 2 * L_eff ^ 4 + 2 * k₁ ^ 2 * L_eff ^ 3)) /
        ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨t, ht, hle⟩ := rgd_convergence_of_hasStiefelRetractionBounds hkd p M eps lam
    hM_pd heps hlam_nn hlam_le hU₀ hR τ hL hμ hEucl hFmin
  exact (Finset.inf'_le
    (fun s ↦ Optimization.stiefelMoreauGap (complementObj p M eps lam) μ
      (rgdIterateSeq Rtr p M eps lam τ U₀ s)) ht).trans hle

/-- **Theorem 4.3 (`thm:convergence`, polar retraction instantiation)**: with `Rtr =
polarRetraction`
(`k₁ = 1`, `k₂ = 1`) and `L_eff = 3 * complementLipConst ...`, Algorithm 1 achieves
$$\min_{t=0,\dots,\tau} \mathrm{gap}_\mu(U_t) \le
\frac{2\sqrt{F_\mu(U_0) - F_{\min} + 2 L_{\mathrm{eff}}^3 (L_{\mathrm{eff}} + 1)}}
{(\tau + 1)^{1/4}}.$$ -/
theorem rgd_convergence_polar {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ b : Fin 2, (M b).PosDef) (hp_pos : 0 < p 0 + p 1)
    (heps : ∀ b : Fin 2, 0 ≤ eps b) (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U₀ : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    {μ F_min : ℝ} (τ : ℕ)
    (hμ : μ = 1 / (4 * (3 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam
      (fun b ↦ (hM_pd b).isHermitian))))
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      F_min ≤ Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U) :
    let L_eff := 3 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam
      (fun b ↦ (hM_pd b).isHermitian)
    ∃ t ∈ Finset.range (τ + 1),
      Optimization.stiefelMoreauGap (complementObj p M eps lam) μ
          (rgdIterateSeq polarRetraction p M eps lam τ U₀ t) ≤
        2 * Real.sqrt
          (Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U₀ - F_min +
            2 * L_eff ^ 3 * (L_eff + 1)) /
          ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  intro L_eff
  have hp_nn : ∀ b : Fin 2, 0 ≤ p b := fun b ↦ le_trans hlam_nn (hlam_le b)
  have hL_pos : 0 < L_eff :=
    mul_pos (by positivity) (complementLipConst_pos hkd p M eps lam hM_pd hp_nn hp_pos)
  obtain ⟨t, ht, hle⟩ := rgd_convergence_of_hasStiefelRetractionBounds hkd p M eps lam
    hM_pd heps hlam_nn hlam_le hU₀ hasStiefelRetractionBounds_polarRetraction τ hL_pos hμ
    (fun _ hU ↦ norm_euclideanSubgrad_le hkd p M eps lam hM_pd hU) hFmin
  refine ⟨t, ht, ?_⟩
  have hconst : 2 * (1 : ℝ) ^ 2 * L_eff ^ 4 + 2 * (1 : ℝ) ^ 2 * L_eff ^ 3 =
      2 * L_eff ^ 3 * (L_eff + 1) := by ring
  rwa [hconst] at hle

/-- **Theorem 4.3 (`thm:convergence`, QR retraction instantiation)**: with `Rtr = qrRetraction`
(`k₁ = 2`, `k₂ = 4`) and `L_eff = 3 * complementLipConst ...`, Algorithm 1 achieves
$$\min_{t=0,\dots,\tau} \mathrm{gap}_\mu(U_t) \le
\frac{2\sqrt{F_\mu(U_0) - F_{\min} + 32 L_{\mathrm{eff}}^4 + 8 L_{\mathrm{eff}}^3}}
{(\tau + 1)^{1/4}}.$$ -/
theorem rgd_convergence_qr {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ b : Fin 2, (M b).PosDef) (hp_pos : 0 < p 0 + p 1)
    (heps : ∀ b : Fin 2, 0 ≤ eps b) (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U₀ : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    {μ F_min : ℝ} (τ : ℕ)
    (hμ : μ = 1 / (4 * (3 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam
      (fun b ↦ (hM_pd b).isHermitian))))
    (hFmin : ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      F_min ≤ Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U) :
    let L_eff := 3 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam
      (fun b ↦ (hM_pd b).isHermitian)
    ∃ t ∈ Finset.range (τ + 1),
      Optimization.stiefelMoreauGap (complementObj p M eps lam) μ
          (rgdIterateSeq qrRetraction p M eps lam τ U₀ t) ≤
        2 * Real.sqrt
          (Optimization.stiefelMoreauEnvelope (complementObj p M eps lam) μ U₀ - F_min +
            (32 * L_eff ^ 4 + 8 * L_eff ^ 3)) /
          ((τ + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  intro L_eff
  have hp_nn : ∀ b : Fin 2, 0 ≤ p b := fun b ↦ le_trans hlam_nn (hlam_le b)
  have hL_pos : 0 < L_eff :=
    mul_pos (by positivity) (complementLipConst_pos hkd p M eps lam hM_pd hp_nn hp_pos)
  obtain ⟨t, ht, hle⟩ := rgd_convergence_of_hasStiefelRetractionBounds hkd p M eps lam
    hM_pd heps hlam_nn hlam_le hU₀ hasStiefelRetractionBounds_qrRetraction τ hL_pos hμ
    (fun _ hU ↦ norm_euclideanSubgrad_le hkd p M eps lam hM_pd hU) hFmin
  refine ⟨t, ht, ?_⟩
  have hconst : 2 * (4 : ℝ) ^ 2 * L_eff ^ 4 + 2 * (2 : ℝ) ^ 2 * L_eff ^ 3 =
      32 * L_eff ^ 4 + 8 * L_eff ^ 3 := by ring
  rwa [hconst] at hle

/-- **Counterexample to using `L = complementLipConst` in Theorem 4.3 (`thm:convergence`)**:
on `d = 2`, `k = 1` with `p = fun _ ↦ 1 / 2`, `M = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)`,
`eps = fun _ ↦ 1`, `lam = 0`, and `U = !![1; 0] ∈ stiefelMatrixSet (Fin 2) (Fin 1)`, all
standing and convex-regime hypotheses (`0 < p b`, `∑ b, p b = 1`, `(M b).PosDef`, `0 ≤ eps b`,
`0 ≤ lam ≤ p b`) hold while `complementLipConst ... = 2 < 4 = ‖euclideanSubgrad ... U‖`. -/
theorem euclideanSubgrad_norm_complementLipConst_counterexample :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let eps : Fin 2 → ℝ := fun _ ↦ 1
    let lam : ℝ := 0
    let U : Matrix (Fin 2) (Fin (2 - 1)) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    (∀ b : Fin 2, 0 < p b) ∧
      ∑ b : Fin 2, p b = 1 ∧
      (∀ b : Fin 2, (M b).PosDef) ∧
      (∀ b : Fin 2, 0 ≤ eps b) ∧
      0 ≤ lam ∧
      (∀ b : Fin 2, lam ≤ p b) ∧
      U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin (2 - 1)) ∧
      let hM : ∀ b : Fin 2, (M b).IsHermitian := fun _ ↦ Matrix.isHermitian_one
      complementLipConst (by decide : 0 < 2) 1 p M eps lam hM <
        ‖euclideanSubgrad p M eps lam U‖ := by
  intro p M eps lam U
  have hp_pos : ∀ b : Fin 2, 0 < p b := fun _ ↦ by norm_num
  have hp_sum : ∑ b : Fin 2, p b = 1 := by simp [p]
  have hM_pd : ∀ b : Fin 2, (M b).PosDef := fun _ ↦ Matrix.PosDef.one
  have heps : ∀ b : Fin 2, 0 ≤ eps b := fun _ ↦ by norm_num
  have hlam_nn : 0 ≤ lam := le_rfl
  have hlam_le : ∀ b : Fin 2, lam ≤ p b := fun _ ↦ by dsimp [lam, p]; norm_num
  have hU : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin (2 - 1)) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hinner : ⟪U * Uᵀ, (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫ = 1 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
    have hUtU : Uᵀ * U = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)
    rw [hUtU, Matrix.trace_one]
    norm_num
  have hgrad_norm : ‖euclideanSubgrad p M eps lam U‖ = 4 := by
    have hnorm_U : ‖U‖ = 1 := by
      rw [Matrix.frobenius_norm_of_mem_stiefelMatrixSet hU]
      norm_num
    have hgrad_eq : euclideanSubgrad p M eps lam U = (4 : ℝ) • U := by
      rw [euclideanSubgrad_apply]
      set a := activeBranch p M eps lam U
      have hC_one : (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a) = 1 := by
        dsimp only [p, M, lam]
        rw [add_zero, sub_zero, ← add_smul]
        norm_num
      dsimp only [p, M, eps, lam]
      rw [hC_one, Matrix.one_mul, hinner, Real.sqrt_one]
      have hc : (2 * |(1 / 2 : ℝ) + 0| * 1) / 1 = 1 := by norm_num
      have hd : (2 * |(1 / 2 : ℝ) - 0| * 1) / 1 = 1 := by norm_num
      rw [hc, hd, one_smul]
      module
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_U, mul_one]
  have heig_one : ∀ {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsHermitian), C = 1 →
      ∀ j : Fin (Fintype.card (Fin 2)), hC.eigenvalues₀ j = 1 := by
    intro C hC hC1 j
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    rw [← hC.eigenvalues_apply_equivOfCardEq j, hC.eigenvalues_eq]
    subst hC1
    rw [Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hC.eigenvectorBasis.orthonormal.1 (e j)]
    norm_num
  refine ⟨hp_pos, hp_sum, hM_pd, heps, hlam_nn, hlam_le, hU, ?_⟩
  intro hM
  have hC0_one : (p 0 + lam) • M 0 + (p (1 - 0) - lam) • M (1 - 0) = 1 := by
    dsimp only [p, M, lam]
    rw [add_zero, sub_zero, ← add_smul]
    norm_num
  have hC1_one : (p 1 + lam) • M 1 + (p (1 - 1) - lam) • M (1 - 1) = 1 := by
    dsimp only [p, M, lam]
    rw [add_zero, sub_zero, ← add_smul]
    norm_num
  have hL_eq : complementLipConst (by decide : 0 < 2) 1 p M eps lam hM = 2 := by
    simp only [complementLipConst_apply, symmEigMax_apply, symmEigMin_apply]
    rw [heig_one (hM 0) rfl, heig_one (hM 1) rfl,
      heig_one (isHermitian_reparamCost p M lam 0 hM) hC0_one,
      heig_one (isHermitian_reparamCost p M lam 1 hM) hC1_one]
    dsimp only [p, eps, lam]
    norm_num
  rw [hL_eq, hgrad_norm]
  norm_num

end Convergence

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness on `Fin 3 × Fin 2` -/

section NonVacuityWitness

private def witnessVec0 : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![2, 1, 0]
  | 1 => WithLp.toLp 2 ![0, 2, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 2]

private def witnessVec1 : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![2, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 2, 1]
  | 2 => WithLp.toLp 2 ![0, 0, 2]

private def witnessSubMeasure : Fin 2 → Measure (EuclideanSpace ℝ (Fin 3))
  | 0 => (1 / 3 : ℝ≥0∞) •
      (Measure.dirac (witnessVec0 0) + Measure.dirac (witnessVec0 1) +
        Measure.dirac (witnessVec0 2))
  | 1 => (1 / 3 : ℝ≥0∞) •
      (Measure.dirac (witnessVec1 0) + Measure.dirac (witnessVec1 1) +
        Measure.dirac (witnessVec1 2))

private def witnessJointMeasure : Measure (EuclideanSpace ℝ (Fin 3) × Fin 2) :=
  jointMeasure (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) witnessSubMeasure

private def witnessV0 : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun
    | 0, 0 => -1 / 3
    | 1, 0 => 2 / 3
    | 2, 0 => -2 / 3

private def witnessU0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 2 / 3
    | 0, 1 => 2 / 3
    | 1, 0 => 2 / 3
    | 1, 1 => -1 / 3
    | 2, 0 => 1 / 3
    | 2, 1 => -2 / 3

private lemma isProbabilityMeasure_witnessSubMeasure (a : Fin 2) :
    IsProbabilityMeasure (witnessSubMeasure a) := by
  refine ⟨?_⟩
  have h13 : (1 / 3 : ℝ≥0∞) * (1 + 1 + 1) = 1 := by
    have h3 : (1 : ℝ≥0∞) + 1 + 1 = 3 := by norm_num
    rw [h3, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  fin_cases a <;>
    simpa only [witnessSubMeasure, smul_apply, add_apply, measure_univ, smul_eq_mul] using h13

private lemma memLp_two_witnessSubMeasure (a : Fin 2) :
    MemLp (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 2 (witnessSubMeasure a) := by
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ∞ := by norm_num
  fin_cases a <;> dsimp [witnessSubMeasure] <;>
    exact ((memLp_dirac (by norm_num)).add_measure (memLp_dirac (by norm_num)) |>.add_measure
      (memLp_dirac (by norm_num))).smul_measure h13

private lemma secondMomentMatrix_witnessSubMeasure_zero :
    ProbabilityTheory.secondMomentMatrix (witnessSubMeasure 0) id =
      Matrix.of fun
        | 0, 0 => 4 / 3
        | 0, 1 => 2 / 3
        | 0, 2 => 0
        | 1, 0 => 2 / 3
        | 1, 1 => 5 / 3
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => 4 / 3 := by
  ext i j
  rw [ProbabilityTheory.secondMomentMatrix_apply]
  dsimp [witnessSubMeasure]
  have hint : ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * y j) (Measure.dirac x) :=
    fun _ ↦ integrable_dirac eNorm_lt_top
  rw [integral_smul_measure, integral_add_measure ((hint _).add_measure (hint _)) (hint _),
    integral_add_measure (hint _) (hint _), integral_dirac, integral_dirac, integral_dirac]
  have h13 : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by norm_num
  rw [h13, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> dsimp <;> simp [witnessVec0] <;> norm_num

private lemma secondMomentMatrix_witnessSubMeasure_one :
    ProbabilityTheory.secondMomentMatrix (witnessSubMeasure 1) id =
      Matrix.of fun
        | 0, 0 => 4 / 3
        | 0, 1 => 0
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => 4 / 3
        | 1, 2 => 2 / 3
        | 2, 0 => 0
        | 2, 1 => 2 / 3
        | 2, 2 => 5 / 3 := by
  ext i j
  rw [ProbabilityTheory.secondMomentMatrix_apply]
  dsimp [witnessSubMeasure]
  have hint : ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * y j) (Measure.dirac x) :=
    fun _ ↦ integrable_dirac eNorm_lt_top
  rw [integral_smul_measure, integral_add_measure ((hint _).add_measure (hint _)) (hint _),
    integral_add_measure (hint _) (hint _), integral_dirac, integral_dirac, integral_dirac]
  have h13 : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by norm_num
  rw [h13, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> dsimp <;> simp [witnessVec1] <;> norm_num

private lemma posDef_secondMomentMatrix_witnessSubMeasure (a : Fin 2) :
    (ProbabilityTheory.secondMomentMatrix (witnessSubMeasure a) id).PosDef := by
  fin_cases a <;> dsimp
  · rw [secondMomentMatrix_witnessSubMeasure_zero, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, Matrix.of_apply,
        Fin.isValue]
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext fun i ↦ by fin_cases i <;> simp [hall])
      have hp0 : 0 ≤ (2 * v 0 + v 1) ^ 2 := sq_nonneg _
      have hp1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
      have hp2 : 0 ≤ v 2 ^ 2 := sq_nonneg _
      have hsq : 0 < (2 * v 0 + v 1) ^ 2 + 4 * v 1 ^ 2 + 4 * v 2 ^ 2 := by
        rcases hv_ne with h0 | h1 | h2
        · by_cases h10 : v 1 = 0
          · have hpos : 0 < (2 * v 0 + v 1) ^ 2 := sq_pos_of_ne_zero (by simp [h10, h0])
            linarith
          · have hpos : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h10
            linarith
        · have hpos : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
          linarith
        · have hpos : 0 < v 2 ^ 2 := sq_pos_of_ne_zero h2
          linarith
      linarith
  · rw [secondMomentMatrix_witnessSubMeasure_one, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, Matrix.of_apply,
        Fin.isValue]
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext fun i ↦ by fin_cases i <;> simp [hall])
      have hp0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
      have hp1 : 0 ≤ (2 * v 1 + v 2) ^ 2 := sq_nonneg _
      have hp2 : 0 ≤ v 2 ^ 2 := sq_nonneg _
      have hsq : 0 < 4 * v 0 ^ 2 + (2 * v 1 + v 2) ^ 2 + 4 * v 2 ^ 2 := by
        rcases hv_ne with h0 | h1 | h2
        · have hpos : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
          linarith
        · by_cases h20 : v 2 = 0
          · have hpos : 0 < (2 * v 1 + v 2) ^ 2 := sq_pos_of_ne_zero (by simp [h20, h1])
            linarith
          · have hpos : 0 < v 2 ^ 2 := sq_pos_of_ne_zero h20
            linarith
        · have hpos : 0 < v 2 ^ 2 := sq_pos_of_ne_zero h2
          linarith
      linarith

/-- **Intended-domain joint non-vacuity witness** on `Fin 3 × Fin 2` (`d = 3`, `k = 1`,
`d - k = 2`): there exists an explicit non-degenerate empirical mixture distribution `Phat` on
`EuclideanSpace ℝ (Fin 3) × Fin 2` with distinct non-diagonal positive definite subgroup
second-moment matrices `M 0 ≠ M 1`, radius `eps = fun _ ↦ 1 / 10`, fairness weight `lam = 1 / 4`,
and complementary Stiefel frames `V₀ ∈ St(3, 1)` and `U₀ ∈ St(3, 2)` (`V₀ V₀ᵀ + U₀ U₀ᵀ = I₃`)
satisfying simultaneously:
1. `IsProbabilityMeasure Phat`, `MemLp Prod.fst 2 Phat`, `∀ a, 0 < subgroupProb Phat a`, and
   `(secondMomentMatrix (condDist Phat a) id).PosDef` for `a = 0, 1`;
2. `droInnerVal Phat eps lam V₀ = complementObj (subgroupProb Phat) M eps lam U₀`;
3. `0 < L_eff` and both Theorem 4.3 convergence bounds (`polarRetraction` and `qrRetraction`) hold
   at `U₀` for every iteration horizon `τ : ℕ`. -/
theorem joint_nonvacuity_witness :
    let Qsub : Fin 2 → Measure (EuclideanSpace ℝ (Fin 3)) := fun
      | 0 => (1 / 3 : ℝ≥0∞) •
          (Measure.dirac (WithLp.toLp 2 ![2, 1, 0]) +
            Measure.dirac (WithLp.toLp 2 ![0, 2, 0]) +
            Measure.dirac (WithLp.toLp 2 ![0, 0, 2]))
      | 1 => (1 / 3 : ℝ≥0∞) •
          (Measure.dirac (WithLp.toLp 2 ![2, 0, 0]) +
            Measure.dirac (WithLp.toLp 2 ![0, 2, 1]) +
            Measure.dirac (WithLp.toLp 2 ![0, 0, 2]))
    let Phat : Measure (EuclideanSpace ℝ (Fin 3) × Fin 2) :=
      jointMeasure (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) Qsub
    let eps : Fin 2 → ℝ := fun _ ↦ 1 / 10
    let lam : ℝ := 1 / 4
    let V₀ : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun
        | 0, 0 => -1 / 3
        | 1, 0 => 2 / 3
        | 2, 0 => -2 / 3
    let U₀ : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun
        | 0, 0 => 2 / 3
        | 0, 1 => 2 / 3
        | 1, 0 => 2 / 3
        | 1, 1 => -1 / 3
        | 2, 0 => 1 / 3
        | 2, 1 => -2 / 3
    let M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id
    IsProbabilityMeasure Phat ∧
      MemLp (Prod.fst : EuclideanSpace ℝ (Fin 3) × Fin 2 → EuclideanSpace ℝ (Fin 3)) 2 Phat ∧
      (∀ a : Fin 2, 0 < subgroupProb Phat a) ∧
      (∀ a : Fin 2, (M a).PosDef) ∧
      M 0 ≠ M 1 ∧
      V₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧
      U₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      V₀ * V₀ᵀ + U₀ * U₀ᵀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      droInnerVal Phat eps lam V₀ = complementObj (subgroupProb Phat) M eps lam U₀ ∧
      let hM : ∀ a : Fin 2, (M a).IsHermitian :=
        fun a ↦ ProbabilityTheory.isHermitian_secondMomentMatrix (condDist Phat a) id
      let L_eff :=
        3 * complementLipConst (by decide : 0 < 3) 1 (subgroupProb Phat) M eps lam hM
      0 < L_eff ∧
        ∀ τ : ℕ,
          let μ := 1 / (4 * L_eff)
          let F_min := sInf (Optimization.stiefelMoreauEnvelope
            (complementObj (subgroupProb Phat) M eps lam) μ ''
              Matrix.stiefelMatrixSet (Fin 3) (Fin 2))
          (∃ t ∈ Finset.range (τ + 1),
            Optimization.stiefelMoreauGap (complementObj (subgroupProb Phat) M eps lam) μ
                (rgdIterateSeq polarRetraction (subgroupProb Phat) M eps lam τ U₀ t) ≤
              2 * Real.sqrt
                (Optimization.stiefelMoreauEnvelope
                  (complementObj (subgroupProb Phat) M eps lam) μ U₀ - F_min +
                  2 * L_eff ^ 3 * (L_eff + 1)) /
                ((τ + 1 : ℝ) ^ (1 / 4 : ℝ))) ∧
          (∃ t ∈ Finset.range (τ + 1),
            Optimization.stiefelMoreauGap (complementObj (subgroupProb Phat) M eps lam) μ
                (rgdIterateSeq qrRetraction (subgroupProb Phat) M eps lam τ U₀ t) ≤
              2 * Real.sqrt
                (Optimization.stiefelMoreauEnvelope
                  (complementObj (subgroupProb Phat) M eps lam) μ U₀ - F_min +
                  (32 * L_eff ^ 4 + 8 * L_eff ^ 3)) /
                ((τ + 1 : ℝ) ^ (1 / 4 : ℝ))) := by
  intro Qsub Phat eps lam V₀ U₀ M
  have hQsub : Qsub = witnessSubMeasure := by
    ext a : 1
    fin_cases a <;> rfl
  have hPhat : Phat = witnessJointMeasure := by
    dsimp only [Phat]; rw [hQsub]; rfl
  have hprob : IsProbabilityMeasure Phat := by
    rw [hPhat]
    exact isProbabilityMeasure_jointMeasure (fun _ ↦ by norm_num)
      (by simp) isProbabilityMeasure_witnessSubMeasure
  have hmem : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 3) × Fin 2 → EuclideanSpace ℝ (Fin 3)) 2
      Phat := by
    rw [hPhat]
    change MemLp Prod.fst 2 (jointMeasure (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) witnessSubMeasure)
    rw [jointMeasure_def, Measure.sum_fintype, Fin.sum_univ_two]
    have hterm : ∀ a : Fin 2, MemLp Prod.fst 2
        ((ENNReal.ofReal (1 / 2 : ℝ)) •
          ((witnessSubMeasure a).map (fun x ↦ (x, a)))) := by
      intro a
      have hmap : MemLp Prod.fst 2 ((witnessSubMeasure a).map (fun x ↦ (x, a))) :=
        (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr (memLp_two_witnessSubMeasure a)
      exact hmap.smul_measure ENNReal.ofReal_ne_top
    exact (hterm 0).add_measure (hterm 1)
  have hp_eq : ∀ a : Fin 2, subgroupProb Phat a = 1 / 2 := fun a ↦ by
    rw [hPhat]
    exact subgroupProb_jointMeasure (by norm_num) (isProbabilityMeasure_witnessSubMeasure a)
  have hp_pos : ∀ a : Fin 2, 0 < subgroupProb Phat a := fun a ↦ by
    rw [hp_eq a]; norm_num
  have hcond_eq : ∀ a : Fin 2, condDist Phat a = witnessSubMeasure a := fun a ↦ by
    rw [hPhat]
    exact condDist_jointMeasure (by norm_num) (isProbabilityMeasure_witnessSubMeasure a)
  have hM_eq : ∀ a : Fin 2, M a = ProbabilityTheory.secondMomentMatrix (witnessSubMeasure a) id :=
    fun a ↦ by dsimp only [M]; rw [hcond_eq a]
  have hM_pd : ∀ a : Fin 2, (M a).PosDef := fun a ↦ by
    rw [hM_eq a]; exact posDef_secondMomentMatrix_witnessSubMeasure a
  have hM_ne : M 0 ≠ M 1 := by
    intro h01
    have hentry := congr_fun (congr_fun h01 0) 1
    rw [hM_eq 0, hM_eq 1, secondMomentMatrix_witnessSubMeasure_zero,
      secondMomentMatrix_witnessSubMeasure_one] at hentry
    simp at hentry
  have hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [V₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    norm_num
  have hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hcomp : V₀ * V₀ᵀ + U₀ * U₀ᵀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [V₀, U₀, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hdro : droInnerVal Phat eps lam V₀ = complementObj (subgroupProb Phat) M eps lam U₀ := by
    rw [wassReformulation_eq (by decide : 1 < 3) Phat hmem hp_pos (fun _ ↦ by norm_num)
      (by norm_num) (fun a ↦ Or.inl (by rw [hp_eq a]; norm_num)) hV₀,
      reparamObj_apply, reparamSubObj_apply, reparamSubObj_apply,
      reparamKappa_apply, reparamKappa_apply, reparamTheta_apply, reparamTheta_apply,
      reparamVartheta_apply, reparamVartheta_apply, reparamCostMatrix_apply,
      reparamCostMatrix_apply, complementObj_eq_complProj _ _ _ _ hcomp]
  refine ⟨hprob, hmem, hp_pos, hM_pd, hM_ne, hV₀, hU₀, hcomp, hdro, ?_⟩
  intro hM L_eff
  have hp_sum : 0 < subgroupProb Phat 0 + subgroupProb Phat 1 := by
    rw [hp_eq 0, hp_eq 1]; norm_num
  have hL_pos : 0 < L_eff :=
    mul_pos (by positivity) (complementLipConst_pos (by decide : 1 < 3)
      (subgroupProb Phat) M eps lam hM_pd (fun a ↦ (hp_pos a).le) hp_sum hM)
  refine ⟨hL_pos, fun τ ↦ ?_⟩
  intro μ F_min
  have hFmin_le : ∀ U ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2),
      F_min ≤ Optimization.stiefelMoreauEnvelope
        (complementObj (subgroupProb Phat) M eps lam) μ U :=
    fun U hU ↦ sInf_stiefelMoreauEnvelope_complementObj_le (by decide : 2 ≤ 3)
      (subgroupProb Phat) M eps lam μ (by positivity) hU
  exact ⟨rgd_convergence_polar (by decide : 1 < 3) (subgroupProb Phat) M eps lam hM_pd hp_sum
      (fun _ ↦ by norm_num) (by norm_num) (fun a ↦ by rw [hp_eq a]; norm_num) hU₀ τ rfl
      hFmin_le,
    rgd_convergence_qr (by decide : 1 < 3) (subgroupProb Phat) M eps lam hM_pd hp_sum
      (fun _ ↦ by norm_num) (by norm_num) (fun a ↦ by rw [hp_eq a]; norm_num) hU₀ τ rfl
      hFmin_le⟩

end NonVacuityWitness

end Papers.arxiv_2202_03071
