module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Long-term properties of finite-correlation time isotropic stochastic systems",
   arXiv:2203.00478, https://arxiv.org/abs/2203.00478, DOI:
   https://doi.org/10.1103/PhysRevE.105.054130. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.GeneralLinearGroup.IwasawaExteriorNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Finite-Correlation-Time Isotropic Stochastic Systems

This module defines the fundamental algebraic, differential, and probabilistic objects appearing
throughout Il'yn, Kopyev, Sirota, and Zybin (`arXiv:2203.00478`):

* **Iwasawa factors and Generalized Lyapunov Exponents (GLE)**:
  Using `TauCeti.iwasawaHomeomorph ℝ d` and `Matrix.basisMultivectorNorm`, we extract the
  orthogonal factor `R(g) ∈ O(d)`, positive diagonal factor `D(g)` with entries `D_k(g) > 0`, and
  upper unitriangular factor `Z(g)`, define the multivector GLE `multivectorGLE` (`\ref{GLE-E}`)
  and Iwasawa diagonal GLE `iwasawaGLE` (`\ref{GLE-D}`), and prove their exact equality
  (`multivectorGLE_eq_iwasawaGLE`) together with the Lyapunov exponent sum/difference identities
  (`\ref{lambda-E}`, `\ref{lambda-D}`, `\ref{lambda}`).
* **Lie-algebra direct-sum decomposition $\mathfrak{gl}_d(\mathbb{R}) = \mathfrak{a} \oplus
  \mathfrak{n} \oplus \mathfrak{so}(d)$**:
  Every matrix `X ∈ M_d(ℝ)` decomposes uniquely as `X = diagPart X + strictUpperPart X +
  skewPart X` (`\ref{3-4a}`, lines 895–900), with `diagPart X` diagonal, `strictUpperPart X`
  strictly upper triangular, and `skewPart X` skew-symmetric.
* **Jacobian shift matrix $\boldsymbol{\eta}_0$ and gauge covariant derivative $D_t$**:
  Defines `jacobianShiftMatrix d` with diagonal entries `(d + 1) / 2 - (k + 1)` (`\ref{eta0}`),
  its trace-free property (`trace_jacobianShiftMatrix_eq_zero`), the Jacobian exponential weight
  (`jacobianWeight`, `\ref{J-exp}`), and the covariant derivative `gaugeCovDeriv θ F t = deriv F t
  + [θ t, F t]` (`\ref{long-deriv}`).
* **Isotropic 4-tensor covariance and Gaussian cumulant generating function**:
  Defines `isotropicCov4 a b c i j k p` (`\ref{Dijkp-isotr}`) and the diagonal Gaussian CGF
  `gaussianDiagCGF a b c η`.

## Main declarations

* `iwasawaOrthogonal`, `iwasawaDiagonal`, `iwasawaUnitriangular`, `iwasawaDiagEntry`:
  Iwasawa factors of `g : GL (Fin d) ℝ`.
* `multivectorGLE`, `iwasawaGLE`, `multivectorGLE_eq_iwasawaGLE`,
  `deriv_multivectorGLE_at_zero_eq_lyapunov`:
  Generalized Lyapunov exponents in multivector and Iwasawa diagonal forms and derivative recovery
  of Lyapunov exponents (`\ref{lambda}`).
* `diagPart`, `strictUpperPart`, `skewPart`, `diagPart_add_strictUpperPart_add_skewPart`,
  `trace_diagonal_mul_of_diag_eq_zero`:
  Unique direct-sum decomposition of `Matrix (Fin d) (Fin d) ℝ` and trace orthogonality.
* `jacobianShiftMatrix`, `jacobianWeight`, `gaugeCovDeriv`, `iterGaugeCovDeriv`:
  Jacobian shift matrix `\eta_0` and covariant time derivative `D_t`.
* `isotropicCov4`, `gaussianDiagCGF`:
  Isotropic fourth-order covariance tensor and Gaussian diagonal CGF.

## Source correspondence

* `main.tex`:
  `\ref{lambda-E}`, `\ref{GLE-E}`, `\ref{lambda}`, `\ref{lambda-D}`, `\ref{GLE-D}`,
  `\ref{3-4a}`, `\ref{J-exp}`, `\ref{eta0}`, `\ref{long-deriv}`, `\ref{Dijkp-isotr}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Interval Matrix

namespace Papers.arxiv_2203_00478

/-! ### 1. Iwasawa Factors and Generalized Lyapunov Exponents -/

section IwasawaGLE

/-- The orthogonal factor `R ∈ O(d)` in the real Iwasawa decomposition `g = R * D * Z`. -/
def iwasawaOrthogonal {d : ℕ} (g : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).1 : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding lemma for `iwasawaOrthogonal`. -/
theorem iwasawaOrthogonal_def {d : ℕ} (g : GL (Fin d) ℝ) :
    iwasawaOrthogonal g =
      ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).1 : GL (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- The orthogonal Iwasawa factor belongs to `Matrix.orthogonalGroup (Fin d) ℝ`. -/
@[simp]
theorem iwasawaOrthogonal_mem {d : ℕ} (g : GL (Fin d) ℝ) :
    iwasawaOrthogonal g ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr
    (TauCeti.transpose_mul_self_of_mem_unitarySubgroup
      ((TauCeti.iwasawaHomeomorph ℝ d).symm g).1.2)

/-- The positive diagonal factor `D` in the real Iwasawa decomposition `g = R * D * Z`. -/
def iwasawaDiagonal {d : ℕ} (g : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1 : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding lemma for `iwasawaDiagonal`. -/
theorem iwasawaDiagonal_def {d : ℕ} (g : GL (Fin d) ℝ) :
    iwasawaDiagonal g =
      ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1 : GL (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- The upper unitriangular factor `Z` in the real Iwasawa decomposition `g = R * D * Z`. -/
def iwasawaUnitriangular {d : ℕ} (g : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.2 : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding lemma for `iwasawaUnitriangular`. -/
theorem iwasawaUnitriangular_def {d : ℕ} (g : GL (Fin d) ℝ) :
    iwasawaUnitriangular g =
      ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.2 : GL (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- The `k`-th positive Iwasawa diagonal entry `D_k(g) > 0`. -/
def iwasawaDiagEntry {d : ℕ} (g : GL (Fin d) ℝ) (k : Fin d) : ℝ :=
  iwasawaDiagonal g k k

/-- Unfolding lemma for `iwasawaDiagEntry`. -/
theorem iwasawaDiagEntry_def {d : ℕ} (g : GL (Fin d) ℝ) (k : Fin d) :
    iwasawaDiagEntry g k = iwasawaDiagonal g k k :=
  rfl

/-- Every Iwasawa diagonal entry is strictly positive (`D_k(g) > 0`). -/
theorem iwasawaDiagEntry_pos {d : ℕ} (g : GL (Fin d) ℝ) (k : Fin d) :
    0 < iwasawaDiagEntry g k :=
  TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup
    ((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1.2 k

/-- The Iwasawa diagonal factor is diagonal with entries `iwasawaDiagEntry g`. -/
theorem iwasawaDiagonal_eq_diagonal {d : ℕ} (g : GL (Fin d) ℝ) :
    iwasawaDiagonal g = Matrix.diagonal (iwasawaDiagEntry g) :=
  TauCeti.coe_eq_diagonal_of_mem_posDiagonalSubgroup
    ((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1.2

/-- The Iwasawa unitriangular factor is upper triangular. -/
theorem iwasawaUnitriangular_isUpperTriangular {d : ℕ} (g : GL (Fin d) ℝ) :
    (iwasawaUnitriangular g).IsUpperTriangular :=
  TauCeti.UpperUnitriangularGroup.isUpperTriangular
    ((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.2

/-- The diagonal entries of the Iwasawa unitriangular factor equal `1`. -/
@[simp]
theorem iwasawaUnitriangular_diag {d : ℕ} (g : GL (Fin d) ℝ) (k : Fin d) :
    iwasawaUnitriangular g k k = 1 :=
  TauCeti.UpperUnitriangularGroup.apply_diag
    ((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.2 k

/-- Matrix multiplication identity `g = R * D * Z` for the Iwasawa factors (`\ref{3-4a}`). -/
theorem iwasawa_decomp_eq {d : ℕ} (g : GL (Fin d) ℝ) :
    (g : Matrix (Fin d) (Fin d) ℝ) =
      iwasawaOrthogonal g * iwasawaDiagonal g * iwasawaUnitriangular g := by
  have h := congrArg (fun x : GL (Fin d) ℝ ↦ (x : Matrix (Fin d) (Fin d) ℝ))
    ((TauCeti.iwasawaHomeomorph ℝ d).apply_symm_apply g)
  rw [TauCeti.iwasawaHomeomorph_apply, Algebra.algebraMap_self,
    Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply] at h
  simpa only [iwasawaOrthogonal_def, iwasawaDiagonal_def, iwasawaUnitriangular_def,
    Units.val_mul] using h.symm

/-- `E_k(g) = \prod_{j < k} D_j(g)` (Section 1.1). -/
theorem basisMultivectorNorm_eq_prod_iwasawaDiag {d k : ℕ} (hk : k ≤ d)
    (g : GL (Fin d) ℝ) :
    Matrix.basisMultivectorNorm k hk (g : Matrix (Fin d) (Fin d) ℝ) =
      ∏ j : Fin k, iwasawaDiagEntry g (Fin.castLE hk j) :=
  Matrix.GeneralLinearGroup.basisMultivectorNorm_iwasawa hk g

private theorem basisMultivectorNorm_pos {d : ℕ} (k : ℕ) (hk : k ≤ d) (g : GL (Fin d) ℝ) :
    0 < Matrix.basisMultivectorNorm k hk (g : Matrix (Fin d) (Fin d) ℝ) := by
  rw [basisMultivectorNorm_eq_prod_iwasawaDiag hk g]
  exact Finset.prod_pos fun j _ ↦ iwasawaDiagEntry_pos g _

/-- `D_k(g) = E_{k+1}(g) / E_k(g)` (Section 1.1). -/
theorem iwasawaDiagEntry_eq_div_basisMultivectorNorm {d : ℕ} (g : GL (Fin d) ℝ)
    (k : Fin d) :
    iwasawaDiagEntry g k =
      Matrix.basisMultivectorNorm (k.1 + 1) k.isLt (g : Matrix (Fin d) (Fin d) ℝ) /
        Matrix.basisMultivectorNorm k.1 k.isLt.le (g : Matrix (Fin d) (Fin d) ℝ) := by
  rw [basisMultivectorNorm_eq_prod_iwasawaDiag k.isLt g,
    basisMultivectorNorm_eq_prod_iwasawaDiag k.isLt.le g, Fin.prod_univ_castSucc]
  have hpos : 0 < ∏ j : Fin k.1, iwasawaDiagEntry g (Fin.castLE k.isLt.le j) :=
    Finset.prod_pos fun j _ ↦ iwasawaDiagEntry_pos g _
  have hlast : Fin.castLE k.isLt (Fin.last k.1) = k := rfl
  have hcast : ∀ j : Fin k.1, Fin.castLE k.isLt j.castSucc = Fin.castLE k.isLt.le j := fun _ ↦ rfl
  simp_rw [hcast, hlast]
  exact (mul_div_cancel_left₀ _ hpos.ne').symm

/-- Telescoping identity `\prod_{k=0}^{d-1} D_k^{\eta_k} = (\prod_{k=0}^{d-2} E_{k+1}^{\eta_k -
\eta_{k+1}}) E_d^{\eta_{d-1}}` relating `\ref{GLE-E}` and `\ref{GLE-D}`. -/
theorem prod_iwasawaDiagEntry_rpow_eq_prod_basisMultivectorNorm_rpow {d : ℕ}
    (hd : 1 ≤ d) (g : GL (Fin d) ℝ) (η : Fin d → ℝ) :
    ∏ k : Fin d, iwasawaDiagEntry g k ^ η k =
      (∏ k : Fin (d - 1),
        Matrix.basisMultivectorNorm (k.1 + 1) (Nat.lt_sub_iff_add_lt.mp k.isLt).le
            (g : Matrix (Fin d) (Fin d) ℝ) ^
          (η (Fin.cast (Nat.sub_add_cancel hd) k.castSucc) -
            η (Fin.cast (Nat.sub_add_cancel hd) k.succ))) *
        Matrix.basisMultivectorNorm d le_rfl (g : Matrix (Fin d) (Fin d) ℝ) ^
          η ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  simp only [Fin.cast_refl, id_eq]
  have hdiv : ∀ k : Fin (m + 1), iwasawaDiagEntry g k ^ η k =
      Matrix.basisMultivectorNorm (k.1 + 1) k.isLt (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ^
          η k /
        Matrix.basisMultivectorNorm k.1 k.isLt.le (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ^
          η k := by
    intro k
    rw [iwasawaDiagEntry_eq_div_basisMultivectorNorm g k]
    exact Real.div_rpow (basisMultivectorNorm_pos (k.1 + 1) k.isLt g).le
      (basisMultivectorNorm_pos k.1 k.isLt.le g).le (η k)
  simp_rw [hdiv, Finset.prod_div_distrib]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hzero : Matrix.basisMultivectorNorm (0 : Fin (m + 1)).1 (0 : Fin (m + 1)).isLt.le
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ^ η 0 = 1 := by
    simp [Matrix.basisMultivectorNorm_zero]
  rw [hzero, one_mul, mul_div_right_comm, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos := basisMultivectorNorm_pos (k.1 + 1) (Nat.succ_le_succ k.isLt.le) g
  exact (Real.rpow_sub hpos (η k.castSucc) (η k.succ)).symm

/-- Generalized Lyapunov exponent defined via basis multivector norms `E_k` (`\ref{GLE-E}`):
$w_E(\eta) = \lim_{T \to \infty} \frac{1}{T} \ln \mathbb{E}[(\prod_{k=0}^{d-2} E_{k+1}^{\eta_k -
\eta_{k+1}}) E_d^{\eta_{d-1}}]$. -/
def multivectorGLE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (hd : 1 ≤ d) (Q : ℝ → Ω → GL (Fin d) ℝ) (η : Fin d → ℝ) : ℝ :=
  limUnder atTop fun T : ℝ ↦
    T⁻¹ * Real.log (∫ ω,
      (∏ k : Fin (d - 1),
        Matrix.basisMultivectorNorm (k.1 + 1) (Nat.lt_sub_iff_add_lt.mp k.isLt).le
            (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
          (η (Fin.cast (Nat.sub_add_cancel hd) k.castSucc) -
            η (Fin.cast (Nat.sub_add_cancel hd) k.succ))) *
        Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
          η ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ)

/-- Unfolding lemma for `multivectorGLE`. -/
theorem multivectorGLE_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (hd : 1 ≤ d) (Q : ℝ → Ω → GL (Fin d) ℝ) (η : Fin d → ℝ) :
    multivectorGLE μ hd Q η =
      limUnder atTop fun T : ℝ ↦
        T⁻¹ * Real.log (∫ ω,
          (∏ k : Fin (d - 1),
            Matrix.basisMultivectorNorm (k.1 + 1) (Nat.lt_sub_iff_add_lt.mp k.isLt).le
                (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
              (η (Fin.cast (Nat.sub_add_cancel hd) k.castSucc) -
                η (Fin.cast (Nat.sub_add_cancel hd) k.succ))) *
            Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
              η ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ) :=
  rfl

/-- Generalized Lyapunov exponent defined via the Iwasawa positive diagonal entries `D_k`
(`\ref{GLE-D}`): $w_D(\eta) = \lim_{T \to \infty} \frac{1}{T} \ln \mathbb{E}[\prod_{k=0}^{d-1}
D_k^{\eta_k}]$. -/
def iwasawaGLE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (Q : ℝ → Ω → GL (Fin d) ℝ) (η : Fin d → ℝ) : ℝ :=
  limUnder atTop fun T : ℝ ↦
    T⁻¹ * Real.log (∫ ω, ∏ k : Fin d, iwasawaDiagEntry (Q T ω) k ^ η k ∂μ)

/-- Unfolding lemma for `iwasawaGLE`. -/
theorem iwasawaGLE_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (Q : ℝ → Ω → GL (Fin d) ℝ) (η : Fin d → ℝ) :
    iwasawaGLE μ Q η =
      limUnder atTop fun T : ℝ ↦
        T⁻¹ * Real.log (∫ ω, ∏ k : Fin d, iwasawaDiagEntry (Q T ω) k ^ η k ∂μ) :=
  rfl

/-- Equivalence of the multivector GLE (`\ref{GLE-E}`) and the Iwasawa diagonal GLE
(`\ref{GLE-D}`). -/
theorem multivectorGLE_eq_iwasawaGLE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (hd : 1 ≤ d) (Q : ℝ → Ω → GL (Fin d) ℝ) (η : Fin d → ℝ) :
    multivectorGLE μ hd Q η = iwasawaGLE μ Q η := by
  simp only [multivectorGLE_def, iwasawaGLE_def,
    ← prod_iwasawaDiagEntry_rpow_eq_prod_basisMultivectorNorm_rpow hd]

/-- Asymptotic growth rate of `\ln D_k` equals `\lambda_k` whenever `\frac{1}{T}\ln E_m \to
\sum_{j < m} \lambda_j` for all `m \le d` (`\ref{lambda-E}`, `\ref{lambda-D}`). -/
theorem tendsto_inv_mul_log_iwasawaDiagEntry {d : ℕ} (Q : ℝ → GL (Fin d) ℝ)
    (lam : Fin d → ℝ)
    (hE : ∀ (m : ℕ) (hm : m ≤ d),
      Tendsto (fun T : ℝ ↦ T⁻¹ * Real.log
        (Matrix.basisMultivectorNorm m hm (Q T : Matrix (Fin d) (Fin d) ℝ)))
        atTop (𝓝 (∑ j : Fin m, lam (Fin.castLE hm j))))
    (k : Fin d) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * Real.log (iwasawaDiagEntry (Q T) k))
      atTop (𝓝 (lam k)) := by
  have h1 := hE (k.1 + 1) k.isLt
  have h0 := hE k.1 k.isLt.le
  have hsub := h1.sub h0
  have hsum : (∑ j : Fin (k.1 + 1), lam (Fin.castLE k.isLt j)) -
      (∑ j : Fin k.1, lam (Fin.castLE k.isLt.le j)) = lam k := by
    rw [Fin.sum_univ_castSucc]
    have hlast : lam (Fin.castLE k.isLt (Fin.last k.1)) = lam k := by
      congr 1
    simp [hlast]
  rw [hsum] at hsub
  refine hsub.congr fun T ↦ ?_
  have hpos1 := basisMultivectorNorm_pos (k.1 + 1) k.isLt (Q T)
  have hpos0 := basisMultivectorNorm_pos k.1 k.isLt.le (Q T)
  rw [iwasawaDiagEntry_eq_div_basisMultivectorNorm, Real.log_div hpos1.ne' hpos0.ne', mul_sub]

/-- Along the `k`-th coordinate axis `\eta = t e_k`, the multivector product in `\ref{GLE-E}`
simplifies to `\exp(t \ln D_k(g))`. -/
theorem multivectorProd_update_zero {d : ℕ} (hd : 1 ≤ d) (g : GL (Fin d) ℝ)
    (k : Fin d) (t : ℝ) :
    (∏ j : Fin (d - 1),
      Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
          (g : Matrix (Fin d) (Fin d) ℝ) ^
        ((Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
          (Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
      Matrix.basisMultivectorNorm d le_rfl (g : Matrix (Fin d) (Fin d) ℝ) ^
        (Function.update (0 : Fin d → ℝ) k t) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      Real.exp (t * Real.log (iwasawaDiagEntry g k)) := by
  rw [← prod_iwasawaDiagEntry_rpow_eq_prod_basisMultivectorNorm_rpow hd g
    (Function.update (0 : Fin d → ℝ) k t)]
  rw [Finset.prod_eq_single k]
  · simp only [Function.update_self]
    rw [Real.rpow_def_of_pos (iwasawaDiagEntry_pos g k), mul_comm]
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Finite-`T` directional derivative of the multivector moment-generating exponent at
`\eta = 0`: `\frac{d}{dt}\big|_{t=0} T^{-1}\ln \mathbb{E}[\dots] = T^{-1}\mathbb{E}[\ln D_k(T)]`
(`\ref{lambda}`). -/
theorem hasDerivAt_inv_mul_log_multivectorProd_at_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    (Q : ℝ → Ω → GL (Fin d) ℝ) (k : Fin d) (T : ℝ)
    (hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (iwasawaDiagEntry (Q T ω) k)) μ)
    {ε : ℝ} (hε : 0 < ε)
    (hdom : Integrable (fun ω ↦ Real.exp (ε * |Real.log (iwasawaDiagEntry (Q T ω) k)|)) μ) :
    HasDerivAt
      (fun t : ℝ ↦ T⁻¹ * Real.log (∫ ω,
        (∏ j : Fin (d - 1),
          Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
              (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            ((Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
              (Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
          Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            (Function.update (0 : Fin d → ℝ) k t) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ))
      (T⁻¹ * ∫ ω, Real.log (iwasawaDiagEntry (Q T ω) k) ∂μ) 0 := by
  have hcongr :
      (fun t : ℝ ↦ T⁻¹ * Real.log (∫ ω,
        (∏ j : Fin (d - 1),
          Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
              (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            ((Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
              (Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
          Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            (Function.update (0 : Fin d → ℝ) k t) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ)) =
      fun t : ℝ ↦ T⁻¹ * Real.log
        (∫ ω, Real.exp (t * Real.log (iwasawaDiagEntry (Q T ω) k)) ∂μ) := by
    ext t
    congr 3
    ext ω
    exact multivectorProd_update_zero hd (Q T ω) k t
  rw [hcongr]
  let L : Ω → ℝ := fun ω ↦ Real.log (iwasawaDiagEntry (Q T ω) k)
  let bound : Ω → ℝ := fun ω ↦ |L ω| * Real.exp ((ε / 2) * |L ω|)
  have hbound_int : Integrable bound μ := by
    have hle' : ∀ ω, |L ω| * Real.exp ((ε / 2) * |L ω|) ≤
        (2 / ε) * Real.exp (ε * |L ω|) := by
      intro ω
      have hexp := Real.add_one_le_exp ((ε / 2) * |L ω|)
      have hmul : |L ω| ≤ (2 / ε) * Real.exp ((ε / 2) * |L ω|) := by
        calc
          |L ω| = (2 / ε) * ((ε / 2) * |L ω|) := by field_simp [hε.ne']
          _ ≤ (2 / ε) * Real.exp ((ε / 2) * |L ω|) := by
              gcongr
              linarith
      calc
        |L ω| * Real.exp ((ε / 2) * |L ω|)
            ≤ ((2 / ε) * Real.exp ((ε / 2) * |L ω|)) * Real.exp ((ε / 2) * |L ω|) := by gcongr
        _ = (2 / ε) * Real.exp (ε * |L ω|) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    refine Integrable.mono' (hdom.const_mul (2 / ε))
      (hmeas.norm.mul
        (Real.continuous_exp.comp_aestronglyMeasurable (hmeas.norm.const_mul (ε / 2))))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle' ω
  have h_int_deriv :
      HasDerivAt (fun t : ℝ ↦ ∫ ω, Real.exp (t * L ω) ∂μ) (∫ ω, L ω ∂μ) 0 := by
    have h_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t ω ↦ Real.exp (t * L ω))
      (F' := fun t ω ↦ L ω * Real.exp (t * L ω))
      (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) (ε / 2))
      (bound := bound)
      (Metric.ball_mem_nhds 0 (half_pos hε))
      (Filter.Eventually.of_forall fun t ↦
        Real.continuous_exp.comp_aestronglyMeasurable (hmeas.const_mul t))
      (by
        have h0 : (fun ω ↦ Real.exp ((0 : ℝ) * L ω)) = fun _ ↦ (1 : ℝ) := by
          ext ω; simp
        rw [h0]
        exact integrable_const 1)
      (hmeas.mul (Real.continuous_exp.comp_aestronglyMeasurable (hmeas.const_mul 0)))
      (Filter.Eventually.of_forall fun ω t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
        have hle : t * L ω ≤ (ε / 2) * |L ω| :=
          le_trans (le_abs_self _) (by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (abs_nonneg _))
      hbound_int
      (Filter.Eventually.of_forall fun ω t _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ s * L ω) (L ω) t := by
          simpa using (hasDerivAt_id t).mul_const (L ω)
        simpa [mul_comm] using hd1.exp)
    simpa using h_param.2
  have hval0 : (∫ ω, Real.exp ((0 : ℝ) * L ω) ∂μ) = 1 := by
    simp
  have hlog := h_int_deriv.log (by rw [hval0]; norm_num)
  rw [hval0, div_one] at hlog
  exact hlog.const_mul T⁻¹

/-- **Lyapunov exponent from the GLE gradient (`\ref{lambda}`, line 167):**
`\lambda_k = \frac{\partial w}{\partial \eta_k}(0)` whenever the finite-`T` directional
derivatives converge uniformly near `\eta_k = 0` to a limit function whose value at `0` is
`\lambda_k`. -/
theorem deriv_multivectorGLE_at_zero_eq_lyapunov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (hd : 1 ≤ d) (Q : ℝ → Ω → GL (Fin d) ℝ)
    (k : Fin d) (lam_k : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hdiff_T : ∀ᶠ T : ℝ in atTop, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      DifferentiableAt ℝ (fun s : ℝ ↦ T⁻¹ * Real.log (∫ ω,
        (∏ j : Fin (d - 1),
          Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
              (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            ((Function.update (0 : Fin d → ℝ) k s) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
              (Function.update (0 : Fin d → ℝ) k s) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
          Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            (Function.update (0 : Fin d → ℝ) k s) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ)) t)
    (g : ℝ → ℝ)
    (hg0 : g 0 = lam_k)
    (hunif : TendstoUniformlyOn
      (fun T t ↦ deriv (fun s : ℝ ↦ T⁻¹ * Real.log (∫ ω,
        (∏ j : Fin (d - 1),
          Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
              (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            ((Function.update (0 : Fin d → ℝ) k s) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
              (Function.update (0 : Fin d → ℝ) k s) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
          Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            (Function.update (0 : Fin d → ℝ) k s) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ)) t)
      g atTop (Metric.ball (0 : ℝ) δ))
    (hconv : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∃ y : ℝ,
      Tendsto (fun T : ℝ ↦ T⁻¹ * Real.log (∫ ω,
        (∏ j : Fin (d - 1),
          Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
              (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            ((Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
              (Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
          Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            (Function.update (0 : Fin d → ℝ) k t) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ))
        atTop (𝓝 y)) :
    deriv (fun t : ℝ ↦ multivectorGLE μ hd Q (Function.update (0 : Fin d → ℝ) k t)) 0 =
      lam_k := by
  have hlim : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      Tendsto (fun T : ℝ ↦ T⁻¹ * Real.log (∫ ω,
        (∏ j : Fin (d - 1),
          Matrix.basisMultivectorNorm (j.1 + 1) (Nat.lt_sub_iff_add_lt.mp j.isLt).le
              (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            ((Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.castSucc) -
              (Function.update (0 : Fin d → ℝ) k t) (Fin.cast (Nat.sub_add_cancel hd) j.succ))) *
          Matrix.basisMultivectorNorm d le_rfl (Q T ω : Matrix (Fin d) (Fin d) ℝ) ^
            (Function.update (0 : Fin d → ℝ) k t) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ∂μ))
        atTop (𝓝 (multivectorGLE μ hd Q (Function.update (0 : Fin d → ℝ) k t))) := by
    intro t ht
    obtain ⟨y, hy⟩ := hconv t ht
    have h_eq : multivectorGLE μ hd Q (Function.update (0 : Fin d → ℝ) k t) = y := hy.limUnder_eq
    rwa [h_eq]
  have hd_gle :
      HasDerivAt (fun t : ℝ ↦ multivectorGLE μ hd Q (Function.update (0 : Fin d → ℝ) k t))
        (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif
      (hdiff_T.mono fun T hT t ht ↦ (hT t ht).hasDerivAt)
      hlim (Metric.mem_ball_self hδ)
  rw [hd_gle.deriv, hg0]

end IwasawaGLE

/-! ### 2. Lie-Algebra Direct-Sum Decomposition $\mathfrak{gl}_d(\mathbb{R}) =
\mathfrak{a} \oplus \mathfrak{n} \oplus \mathfrak{so}(d)$ -/

section LieDecomposition

/-- Diagonal part `\bxi` of a real `d × d` matrix `\bX` (`\ref{3-4a}`, line 895). -/
def diagPart {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ X i i

/-- Entry formula for `diagPart`. -/
@[simp]
theorem diagPart_apply {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    diagPart X i j = if i = j then X i i else 0 := by
  simp [diagPart, Matrix.diagonal_apply]

/-- Skew-symmetric part `\btheta` of `\bX`: `\theta_{ij} = X_{ij}` for `i > j`, `0` for `i = j`,
and `-X_{ji}` for `i < j` (`\ref{3-4a}`, lines 897–899). -/
def skewPart {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if j < i then X i j else if i < j then -X j i else 0

/-- Entry formula for `skewPart`. -/
@[simp]
theorem skewPart_apply {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    skewPart X i j = if j < i then X i j else if i < j then -X j i else 0 :=
  rfl

/-- Strictly upper-triangular nilpotent part `\bzeta` of `\bX`: `\zeta_{ij} = X_{ij} + X_{ji}`
for `i < j` and `0` for `j \le i` (`\ref{3-4a}`, line 433). -/
def strictUpperPart {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if i < j then X i j + X j i else 0

/-- Entry formula for `strictUpperPart`. -/
@[simp]
theorem strictUpperPart_apply {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    strictUpperPart X i j = if i < j then X i j + X j i else 0 :=
  rfl

/-- `skewPart X` is skew-symmetric (`(skewPart X)ᵀ = - skewPart X`). -/
theorem skewPart_transpose {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (skewPart X)ᵀ = -skewPart X := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [hij, hnot]
  · simp
  · have hnot : ¬ i < j := not_lt.mpr hji.le
    simp [hji, hnot]

/-- `strictUpperPart X` is strictly upper triangular (vanishes for `j ≤ i`). -/
theorem strictUpperPart_eq_zero_of_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    {i j : Fin d} (hji : j ≤ i) :
    strictUpperPart X i j = 0 := by
  simp [strictUpperPart_apply, not_lt.mpr hji]

/-- Exact Lie-algebra decomposition `X = diagPart X + strictUpperPart X + skewPart X`
(`\ref{3-4a}`). -/
theorem diagPart_add_strictUpperPart_add_skewPart {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) :
    diagPart X + strictUpperPart X + skewPart X = X := by
  ext i j
  simp only [Matrix.add_apply, diagPart_apply, strictUpperPart_apply, skewPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp only [hne, ↓reduceIte, hij, hnot]
    ring
  · simp
  · have hne : i ≠ j := hji.ne'
    have hnot : ¬ i < j := not_lt.mpr hji.le
    simp only [hne, ↓reduceIte, hji, hnot]
    ring

/-- Uniqueness of the direct-sum decomposition `X = \xi + \zeta + \theta` into diagonal `\xi`,
strictly upper triangular `\zeta`, and skew-symmetric `\theta`. -/
theorem lie_decomposition_unique {d : ℕ} {X ξ ζ θ : Matrix (Fin d) (Fin d) ℝ}
    (hsum : ξ + ζ + θ = X)
    (hξ : ∀ i j, i ≠ j → ξ i j = 0)
    (hζ : ∀ i j, j ≤ i → ζ i j = 0)
    (hθ : θᵀ = -θ) :
    ξ = diagPart X ∧ ζ = strictUpperPart X ∧ θ = skewPart X := by
  have hθ_diag : ∀ i, θ i i = 0 := fun i ↦ by
    have h := congrFun (congrFun hθ i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hθ_lt : ∀ i j, i < j → θ i j = -θ j i := fun i j _ ↦ by
    have h := congrFun (congrFun hθ i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hX_entry : ∀ i j, X i j = ξ i j + ζ i j + θ i j := fun i j ↦ by
    have h := congrFun (congrFun hsum i) j
    simpa only [Matrix.add_apply] using h.symm
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [diagPart_apply]
    split_ifs with hij
    · subst hij
      rw [hX_entry i i, hζ i i le_rfl, hθ_diag i]
      ring
    · exact hξ i j hij
  · ext i j
    simp only [strictUpperPart_apply]
    split_ifs with hij
    · rw [hX_entry i j, hX_entry j i, hξ i j hij.ne, hξ j i hij.ne',
        hζ j i hij.le, hθ_lt i j hij]
      ring
    · exact hζ i j (not_lt.mp hij)
  · ext i j
    simp only [skewPart_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp only [hnot, hij, ↓reduceIte]
      rw [hX_entry j i, hξ j i hij.ne', hζ j i hij.le, hθ_lt i j hij]
      ring
    · simp [hθ_diag i]
    · simp only [hji, ↓reduceIte]
      rw [hX_entry i j, hξ i j hji.ne', hζ i j hji.le]
      ring

/-- The trace of a product of a diagonal matrix with any matrix having zero diagonal vanishes. -/
theorem trace_diagonal_mul_of_diag_eq_zero {d : ℕ} (v : Fin d → ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i, M i i = 0) :
    Matrix.trace (Matrix.diagonal v * M) = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, hM]

/-- The trace of a product of a diagonal matrix with a skew-symmetric matrix vanishes. -/
theorem trace_diagonal_mul_of_skew {d : ℕ} (v : Fin d → ℝ)
    {θ : Matrix (Fin d) (Fin d) ℝ} (hθ : θᵀ = -θ) :
    Matrix.trace (Matrix.diagonal v * θ) = 0 :=
  trace_diagonal_mul_of_diag_eq_zero v fun i ↦ by
    have h := congrFun (congrFun hθ i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith

end LieDecomposition

/-! ### 3. Jacobian Shift Matrix $\boldsymbol{\eta}_0$ and Gauge Covariant Derivative $D_t$ -/

section JacobianAndCovariant

/-- The Jacobian shift matrix `(\eta_0)_{kp} = ((d + 1)/2 - (k + 1)) \delta_{kp}` in 0-indexed
coordinates `Fin d` (`\ref{eta0}`). -/
def jacobianShiftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun k : Fin d ↦ ((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)

/-- Entry formula for `jacobianShiftMatrix`. -/
@[simp]
theorem jacobianShiftMatrix_apply (d : ℕ) (k p : Fin d) :
    jacobianShiftMatrix d k p =
      if k = p then ((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1) else 0 := by
  simp [jacobianShiftMatrix, Matrix.diagonal_apply]

/-- `jacobianShiftMatrix d` is traceless: `\mathrm{tr}(\boldsymbol{\eta}_0) = 0`. -/
theorem trace_jacobianShiftMatrix_eq_zero (d : ℕ) :
    Matrix.trace (jacobianShiftMatrix d) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, jacobianShiftMatrix_apply, ↓reduceIte]
  have hrange : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((m : ℝ) - 1 - 2 * (k : ℝ)) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        push_cast
        have hstep : ∑ k ∈ Finset.range n, ((n : ℝ) + 1 - 1 - 2 * (k : ℝ)) =
            (∑ k ∈ Finset.range n, ((n : ℝ) - 1 - 2 * (k : ℝ))) +
              ∑ _k ∈ Finset.range n, (1 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hstep, ih]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        ring
  have hsum : (∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1))) * 2 = 0 := by
    rw [Finset.sum_mul]
    have h2 : ∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) * 2 =
        ∑ k ∈ Finset.range d, ((d : ℝ) - 1 - 2 * (k : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2, hrange d]
  linarith

/-- Trace pairing `\mathrm{tr}(\boldsymbol{\eta}_0 \mathbf{X})` (`\ref{J-exp}`). -/
theorem trace_jacobianShiftMatrix_mul {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (jacobianShiftMatrix d * X) =
      ∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) * X k k := by
  simp [Matrix.trace, Matrix.mul_apply, jacobianShiftMatrix_apply]

/-- Functional Jacobian `\mathcal{J}[X] = \exp(\int_0^T \mathrm{tr}(\boldsymbol{\eta}_0
\mathbf{X}(t))\,dt)` (`\ref{J-exp}`). -/
def jacobianWeight {d : ℕ} (T : ℝ) (X : ℝ → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.exp (∫ t in (0 : ℝ)..T, Matrix.trace (jacobianShiftMatrix d * X t))

/-- Unfolding lemma for `jacobianWeight`. -/
theorem jacobianWeight_def {d : ℕ} (T : ℝ) (X : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    jacobianWeight T X =
      Real.exp (∫ t in (0 : ℝ)..T, Matrix.trace (jacobianShiftMatrix d * X t)) :=
  rfl

/-- Gauge covariant time derivative `D_t F(t) = \partial_t F(t) + [\theta(t), F(t)]`
(`\ref{long-deriv}`). -/
def gaugeCovDeriv {d : ℕ} (θ F : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  deriv F t + (θ t * F t - F t * θ t)

/-- Unfolding lemma for `gaugeCovDeriv`. -/
theorem gaugeCovDeriv_def {d : ℕ} (θ F : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    gaugeCovDeriv θ F t = deriv F t + (θ t * F t - F t * θ t) :=
  rfl

/-- Iterated gauge covariant derivative `D_t^p F` (`\ref{4-8}`). -/
def iterGaugeCovDeriv {d : ℕ} (θ : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → (ℝ → Matrix (Fin d) (Fin d) ℝ) → (ℝ → Matrix (Fin d) (Fin d) ℝ)
  | 0, F => F
  | p + 1, F => gaugeCovDeriv θ (iterGaugeCovDeriv θ p F)

@[simp]
theorem iterGaugeCovDeriv_zero {d : ℕ} (θ F : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    iterGaugeCovDeriv θ 0 F = F :=
  rfl

@[simp]
theorem iterGaugeCovDeriv_succ {d : ℕ} (θ : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : ℕ) (F : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    iterGaugeCovDeriv θ (p + 1) F = gaugeCovDeriv θ (iterGaugeCovDeriv θ p F) :=
  rfl

end JacobianAndCovariant

/-! ### 4. Isotropic 4-Tensor Covariance and Gaussian Diagonal CGF -/

section IsotropicGaussianDefs

/-- Isotropic fourth-order tensor `K_{(ij)(kp)} = -a \delta_{ij}\delta_{kp} +
b \delta_{ik}\delta_{jp} + c \delta_{ip}\delta_{jk}` (`\ref{Dijkp-isotr}`). -/
def isotropicCov4 {d : ℕ} (a b c : ℝ) (i j k p : Fin d) : ℝ :=
  -a * (if i = j then 1 else 0) * (if k = p then 1 else 0) +
    b * (if i = k then 1 else 0) * (if j = p then 1 else 0) +
    c * (if i = p then 1 else 0) * (if j = k then 1 else 0)

/-- Unfolding lemma for `isotropicCov4`. -/
theorem isotropicCov4_def {d : ℕ} (a b c : ℝ) (i j k p : Fin d) :
    isotropicCov4 a b c i j k p =
      -a * (if i = j then 1 else 0) * (if k = p then 1 else 0) +
        b * (if i = k then 1 else 0) * (if j = p then 1 else 0) +
        c * (if i = p then 1 else 0) * (if j = k then 1 else 0) :=
  rfl

/-- Diagonal entry `K_{(kk)(pp)} = (b + c) \delta_{kp} - a` (Section 4.1). -/
@[simp]
theorem isotropicCov4_diag {d : ℕ} (a b c : ℝ) (k p : Fin d) :
    isotropicCov4 a b c k k p p = (if k = p then b + c else 0) - a := by
  simp only [isotropicCov4_def, ↓reduceIte]
  split_ifs <;> ring

/-- Cumulant generating function of the diagonal elements of an isotropic Gaussian matrix process:
`w_\alpha(\eta) = -\frac{a}{2} (\sum_k \eta_k)^2 + \frac{b + c}{2} \sum_k \eta_k^2`
(Section 4.1). -/
def gaussianDiagCGF {d : ℕ} (a b c : ℝ) (η : Fin d → ℝ) : ℝ :=
  -(a / 2) * (∑ k : Fin d, η k) ^ 2 + ((b + c) / 2) * ∑ k : Fin d, η k ^ 2

/-- Unfolding lemma for `gaussianDiagCGF`. -/
theorem gaussianDiagCGF_def {d : ℕ} (a b c : ℝ) (η : Fin d → ℝ) :
    gaussianDiagCGF a b c η =
      -(a / 2) * (∑ k : Fin d, η k) ^ 2 + ((b + c) / 2) * ∑ k : Fin d, η k ^ 2 :=
  rfl

end IsotropicGaussianDefs

end Papers.arxiv_2203_00478
