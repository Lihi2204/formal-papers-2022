module

/- Source paper attribution (adapted work):
   Creators: Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, Tong Duy Son.
   Title: Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control.
   Source: arXiv:2211.14853 (v2) (https://arxiv.org/abs/2211.14853).
   Copyright: Copyright (c) 2022 Jean Pierre Allamaa, Panagiotis Patrinos,
     Herman Van der Auweraer, Tong Duy Son.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
     legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Warranty disclaimer: The source is provided as-is without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.Polynomial.BernsteinEnvelope
public import Papers.arxiv_2211_14853.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Legendre-Spline Orthogonal Collocation and Uniqueness Analysis

Formalization of Section 3.2 (including the Section 3.2 Legendre matrix triangularity note) of
Allamaa, Patrinos, Van der Auweraer, and Son, *Safety Envelope for Orthogonal Collocation Methods
in Embedded Optimal Control* (`arXiv:2211.14853v2`): Rodrigues' formula and $L^2([-1, 1])$
orthogonality of Legendre polynomials, Legendre-spline trajectories and analytical derivatives,
physical-time collocation dynamics equivalence, degree-of-freedom counting, and uniqueness vs.
underdetermination of collocation solutions.

## Main declarations

- **Legendre polynomials**: `legendre_rodrigues`,
  `legendre_eval_one`, `legendre_orthogonal`.
- **Legendre splines and collocation**: `legendreSpline`,
  `legendreSpline_eq_transpose_mulVec`, `legendreSplineDeriv`, `hasDerivAt_legendreSpline`,
  `legendreSplineDeriv_eq_sum_derivative`, `contDiff_legendreSpline`,
  `SatisfiesCollocationDynamics`, `satisfiesCollocationDynamics_iff_hasDerivAt_physical`.
- **Degree-of-freedom and uniqueness analysis**: `dofCount`,
  `collocationEqCount`, `NotOverconstrained`, `finrank_collocation_vars_eq_dofCount`,
  `finrank_collocation_eqs_eq_collocationEqCount`, `sub_le_finrank_ker_collocationLinearMap`,
  `exists_ne_zero_ker_of_lt_dofCount`, `collocationIVPMap`, `collocationIVPMap_injective`,
  `collocationIVPMap_bijective`, `collocationIVPEquiv`, `collocationIVPEquiv_symm_spec`,
  `existsUnique_legendreSpline_collocation_ivp`, `existsUnique_legendreSpline_lgl_ivp`,
  `exists_nonunique_collocation_of_eq_dofCount`.
- **Section 3.2 Formalization Note**: `not_isUpperTriangular_legendreCoeffMatrix`.
-/

public section

namespace Papers.arxiv_2211_14853

open scoped Polynomial Matrix
open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

/-! ### Section 3.2: Legendre Polynomials, Legendre-Spline Collocation, and Uniqueness -/

section LegendrePolynomials

/-- Real Rodrigues' formula for Legendre polynomials:
$\mathcal{L}_k(\tau) = \frac{1}{2^k k!} \frac{\mathrm{d}^k}{\mathrm{d}\tau^k}
\bigl((\tau^2 - 1)^k\bigr)$. -/
theorem legendre_rodrigues (k : ℕ) (τ : ℝ) :
    (Polynomial.legendre k).eval τ =
      (2 ^ k * (k.factorial : ℝ))⁻¹ * iteratedDeriv k (fun t : ℝ ↦ (t ^ 2 - 1) ^ k) τ :=
  Polynomial.legendre_eval_eq_iteratedDeriv_rodrigues k τ

/-- Endpoint normalization $\mathcal{L}_k(1) = 1$ for all $k \in \mathbb{N}$. -/
theorem legendre_eval_one (k : ℕ) : (Polynomial.legendre k).eval 1 = 1 :=
  Polynomial.legendre_eval_one k

/-- $L^2([-1, 1])$ orthogonality of distinct Legendre polynomials:
$\int_{-1}^{1} \mathcal{L}_j(\tau)\mathcal{L}_k(\tau)\,\mathrm{d}\tau = 0$ for $j \ne k$. -/
theorem legendre_orthogonal {j k : ℕ} (hjk : j ≠ k) :
    ∫ τ in (-1 : ℝ)..1, (Polynomial.legendre j).eval τ * (Polynomial.legendre k).eval τ = 0 := by
  rw [Polynomial.integral_legendre_mul_legendre j k, ite_eq_right_iff]
  exact fun h ↦ (hjk h).elim

end LegendrePolynomials

section LegendreSplineCollocation

/-- Degree-`M` vector-valued Legendre-spline
$\tilde{x}(\tau) = \sum_{j=0}^{M} \alpha_j \mathcal{L}_j(\tau) \in \mathbb{R}^{N_x}$ with
coefficient matrix $\alpha \in \mathbb{R}^{(M + 1) \times N_x}$. -/
noncomputable def legendreSpline (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (τ : ℝ) :
    Fin Nx → ℝ := fun r ↦ ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ

lemma legendreSpline_def (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) :
    legendreSpline M Nx α =
      fun τ r ↦ ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ := by rfl

@[simp, grind =] lemma legendreSpline_apply (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ)
    (τ : ℝ) (r : Fin Nx) :
    legendreSpline M Nx α τ r = ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ := by rfl

/-- Matrix-vector form of `legendreSpline`: $\tilde{x}(\tau) = \alpha^\top \mathbf{L}_M v(\tau)$. -/
theorem legendreSpline_eq_transpose_mulVec (M Nx : ℕ)
    (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (τ : ℝ) :
    legendreSpline M Nx α τ =
      αᵀ *ᵥ (Polynomial.legendreCoeffMatrix M *ᵥ Polynomial.monomialVec M τ) := by
  ext r
  simpa only [legendreSpline_apply, Matrix.mulVec, Matrix.transpose_apply] using
    Polynomial.sum_mul_legendre_eval_eq_dotProduct M (fun j ↦ α j r) τ

/-- Analytical derivative of a degree-`M` Legendre-spline in matrix-vector form:
$\dot{\tilde{x}}(\tau) = \alpha^\top \mathbf{L}_M \dot{v}(\tau)$. -/
noncomputable def legendreSplineDeriv (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (τ : ℝ) :
    Fin Nx → ℝ := αᵀ *ᵥ (Polynomial.legendreCoeffMatrix M *ᵥ Polynomial.monomialDerivVec M τ)

lemma legendreSplineDeriv_def (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) :
    legendreSplineDeriv M Nx α =
      fun τ ↦ αᵀ *ᵥ (Polynomial.legendreCoeffMatrix M *ᵥ Polynomial.monomialDerivVec M τ) := by
  rfl

@[simp, grind =] lemma legendreSplineDeriv_apply (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ)
    (τ : ℝ) (r : Fin Nx) :
    legendreSplineDeriv M Nx α τ r =
      (fun j ↦ α j r) ⬝ᵥ (Polynomial.legendreCoeffMatrix M *ᵥ Polynomial.monomialDerivVec M τ) :=
  by rfl

/-- Every degree-`M` Legendre-spline has derivative `legendreSplineDeriv M Nx α τ` at every `τ`. -/
theorem hasDerivAt_legendreSpline (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (τ : ℝ) :
    HasDerivAt (legendreSpline M Nx α) (legendreSplineDeriv M Nx α τ) τ := by
  rw [legendreSpline_def, legendreSplineDeriv_def]
  exact hasDerivAt_pi.mpr fun r ↦
    Polynomial.hasDerivAt_sum_mul_legendre_eval M (fun j ↦ α j r) τ

/-- Coordinatewise Legendre-derivative sum representation of `legendreSplineDeriv`. -/
theorem legendreSplineDeriv_eq_sum_derivative (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ)
    (τ : ℝ) (r : Fin Nx) :
    legendreSplineDeriv M Nx α τ r =
      ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).derivative.eval τ := by
  rw [legendreSplineDeriv_apply]
  exact (Polynomial.hasDerivAt_sum_mul_legendre_eval M (fun j ↦ α j r) τ).unique <|
    HasDerivAt.fun_sum fun j _ ↦ ((Polynomial.legendre j).hasDerivAt τ).const_mul (α j r)

/-- Every degree-`M` Legendre-spline is infinitely differentiable ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_legendreSpline (M Nx : ℕ) (α : Matrix (Fin (M + 1)) (Fin Nx) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (legendreSpline M Nx α) := by
  refine contDiff_pi.mpr fun r ↦ ?_
  have hfun : (fun t ↦ legendreSpline M Nx α t r) =
      fun t ↦ ((Polynomial.legendreCoeffMatrix M)ᵀ *ᵥ (fun j ↦ α j r)) ⬝ᵥ
        Polynomial.monomialVec M t := by
    ext t; rw [legendreSpline_apply, Polynomial.sum_mul_legendre_eval_eq_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hfun]; exact Polynomial.contDiff_dotProduct_monomialVec M _

/-- Collocation dynamics equality constraint at nodes `ξ : Fin N → ℝ` on `[t₀, t_f]`:
$\dot{\tilde{x}}(\xi_i) = \frac{t_f - t_0}{2} f(\tilde{x}(\xi_i), \tilde{u}(\xi_i))$ for all $i$. -/
def SatisfiesCollocationDynamics {M N Nx Nu : ℕ}
    (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ)) (t₀ t_f : ℝ) (ξ : Fin N → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) : Prop :=
  ∀ i : Fin N, legendreSplineDeriv M Nx α_x (ξ i) =
    ((t_f - t₀) / 2) • f (legendreSpline M Nx α_x (ξ i)) (legendreSpline M Nu α_u (ξ i))

lemma satisfiesCollocationDynamics_def {M N Nx Nu : ℕ}
    (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ)) (t₀ t_f : ℝ) (ξ : Fin N → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    SatisfiesCollocationDynamics f t₀ t_f ξ α_x α_u =
      (∀ i : Fin N, legendreSplineDeriv M Nx α_x (ξ i) =
        ((t_f - t₀) / 2) • f (legendreSpline M Nx α_x (ξ i)) (legendreSpline M Nu α_u (ξ i))) :=
  by rfl

@[simp, grind =] lemma satisfiesCollocationDynamics_iff {M N Nx Nu : ℕ}
    (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ)) (t₀ t_f : ℝ) (ξ : Fin N → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    SatisfiesCollocationDynamics f t₀ t_f ξ α_x α_u ↔
      ∀ i : Fin N, legendreSplineDeriv M Nx α_x (ξ i) =
        ((t_f - t₀) / 2) • f (legendreSpline M Nx α_x (ξ i)) (legendreSpline M Nu α_u (ξ i)) :=
  Iff.rfl

/-- **Physical-time ODE equivalence of collocation dynamics**: for `t₀ ≠ t_f`, the reference-domain
collocation dynamics hold at nodes `ξ i` if and only if the physically rescaled trajectory
$t \mapsto \tilde{x}(\tau(t))$ satisfies $\dot{x}(t_i) = f(x(t_i), u(t_i))$ at $t_i = t(\xi_i)$. -/
theorem satisfiesCollocationDynamics_iff_hasDerivAt_physical {M N Nx Nu : ℕ}
    {f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ)} {t₀ t_f : ℝ} (hne : t₀ ≠ t_f) (ξ : Fin N → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    SatisfiesCollocationDynamics f t₀ t_f ξ α_x α_u ↔
      ∀ i : Fin N,
        HasDerivAt (fun t ↦ legendreSpline M Nx α_x (invAffineTime t₀ t_f t))
          (f (legendreSpline M Nx α_x (invAffineTime t₀ t_f (affineTime t₀ t_f (ξ i))))
            (legendreSpline M Nu α_u (invAffineTime t₀ t_f (affineTime t₀ t_f (ξ i)))))
          (affineTime t₀ t_f (ξ i)) := by
  have hsub : t_f - t₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hderiv : ∀ i : Fin N,
      HasDerivAt (fun t ↦ legendreSpline M Nx α_x (invAffineTime t₀ t_f t))
        ((2 / (t_f - t₀)) • legendreSplineDeriv M Nx α_x (ξ i))
        (affineTime t₀ t_f (ξ i)) := fun i ↦ by
    have hcomp := (hasDerivAt_legendreSpline M Nx α_x
      (invAffineTime t₀ t_f (affineTime t₀ t_f (ξ i)))).scomp
      (affineTime t₀ t_f (ξ i)) (hasDerivAt_invAffineTime t₀ t_f (affineTime t₀ t_f (ξ i)))
    rwa [invAffineTime_affineTime hne (ξ i)] at hcomp
  rw [satisfiesCollocationDynamics_iff]; refine forall_congr' fun i ↦ ?_
  simp only [invAffineTime_affineTime hne]
  refine ⟨fun heq ↦ ?_, fun hphys ↦ ?_⟩
  · have hval : (2 / (t_f - t₀)) • legendreSplineDeriv M Nx α_x (ξ i) =
        f (legendreSpline M Nx α_x (ξ i)) (legendreSpline M Nu α_u (ξ i)) := by
      rw [heq, smul_smul, show (2 / (t_f - t₀)) * ((t_f - t₀) / 2) = 1 by field_simp [hsub],
        one_smul]
    exact hval ▸ hderiv i
  · have hsmul := congrArg (((t_f - t₀) / 2) • ·) ((hderiv i).unique hphys)
    rwa [smul_smul, show ((t_f - t₀) / 2) * (2 / (t_f - t₀)) = 1 by field_simp [hsub],
      one_smul] at hsmul

/-- Total Legendre-spline decision variable count `(Nu + Nx) * (M + 1)`. -/
def dofCount (M Nx Nu : ℕ) : ℕ := (Nu + Nx) * (M + 1)

lemma dofCount_def (M Nx Nu : ℕ) : dofCount M Nx Nu = (Nu + Nx) * (M + 1) := by rfl

/-- Total collocation equality constraint count `Nx * (N + 1)` (initial state plus `N` nodes). -/
def collocationEqCount (N Nx : ℕ) : ℕ := Nx * (N + 1)

lemma collocationEqCount_def (N Nx : ℕ) : collocationEqCount N Nx = Nx * (N + 1) := by rfl

/-- Non-overconstraining condition `Nx * (N + 1) ≤ (Nu + Nx) * (M + 1)`. -/
def NotOverconstrained (M N Nx Nu : ℕ) : Prop := collocationEqCount N Nx ≤ dofCount M Nx Nu

lemma notOverconstrained_def (M N Nx Nu : ℕ) :
    NotOverconstrained M N Nx Nu = (collocationEqCount N Nx ≤ dofCount M Nx Nu) := by rfl

@[simp, grind =] lemma notOverconstrained_iff (M N Nx Nu : ℕ) :
    NotOverconstrained M N Nx Nu ↔ collocationEqCount N Nx ≤ dofCount M Nx Nu := Iff.rfl

/-- Real dimension of $\mathbb{R}^{(M + 1) \times N_x} \times \mathbb{R}^{(M + 1) \times N_u}$
equals `dofCount M Nx Nu`. -/
theorem finrank_collocation_vars_eq_dofCount (M Nx Nu : ℕ) :
    Module.finrank ℝ (Matrix (Fin (M + 1)) (Fin Nx) ℝ × Matrix (Fin (M + 1)) (Fin Nu) ℝ) =
      dofCount M Nx Nu := by
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, dofCount_def]; ring

/-- Real dimension of $\mathbb{R}^{N_x} \times (\mathbb{R}^{N_x})^N$ equals
`collocationEqCount N Nx`. -/
theorem finrank_collocation_eqs_eq_collocationEqCount (N Nx : ℕ) :
    Module.finrank ℝ ((Fin Nx → ℝ) × (Fin N → Fin Nx → ℝ)) = collocationEqCount N Nx := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin,
    smul_eq_mul, collocationEqCount_def]; ring

/-- **Nullity lower bound for linear collocation operators**: every linear map from spline
variables to collocation equalities has kernel dimension at least
`dofCount M Nx Nu - collocationEqCount N Nx`. -/
theorem sub_le_finrank_ker_collocationLinearMap (M N Nx Nu : ℕ)
    (L : (Matrix (Fin (M + 1)) (Fin Nx) ℝ × Matrix (Fin (M + 1)) (Fin Nu) ℝ) →ₗ[ℝ]
      ((Fin Nx → ℝ) × (Fin N → Fin Nx → ℝ))) :
    dofCount M Nx Nu - collocationEqCount N Nx ≤ Module.finrank ℝ (LinearMap.ker L) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_collocation_vars_eq_dofCount] at hrn
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ collocationEqCount N Nx :=
    (Submodule.finrank_le _).trans (finrank_collocation_eqs_eq_collocationEqCount N Nx).le
  omega

/-- **Underdetermination under strict degrees of freedom**: whenever
`collocationEqCount N Nx < dofCount M Nx Nu`, every linear collocation operator has a nontrivial
kernel, providing genuine optimization degrees of freedom. -/
theorem exists_ne_zero_ker_of_lt_dofCount {M N Nx Nu : ℕ}
    (hlt : collocationEqCount N Nx < dofCount M Nx Nu)
    (L : (Matrix (Fin (M + 1)) (Fin Nx) ℝ × Matrix (Fin (M + 1)) (Fin Nu) ℝ) →ₗ[ℝ]
      ((Fin Nx → ℝ) × (Fin N → Fin Nx → ℝ))) : ∃ v ≠ 0, L v = 0 := by
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hle := sub_le_finrank_ker_collocationLinearMap M N Nx Nu L; omega
  have hne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

/-- Linear initial-value plus nodal-derivative collocation operator
$\alpha \mapsto \bigl(\tilde{x}(-1),\; (\dot{\tilde{x}}(\xi_i))_{i=0}^{N-1}\bigr)$ on degree-`N`
Legendre-splines ($N_u = 0$, $M = N$). -/
noncomputable def collocationIVPMap (N Nx : ℕ) (ξ : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin Nx) ℝ →ₗ[ℝ] ((Fin Nx → ℝ) × (Fin N → Fin Nx → ℝ)) where
  toFun α := (legendreSpline N Nx α (-1), fun i ↦ legendreSplineDeriv N Nx α (ξ i))
  map_add' α β := by
    ext r
    · simp only [Prod.fst_add, Pi.add_apply, legendreSpline_apply, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib]
    · simp only [Prod.snd_add, Pi.add_apply, legendreSplineDeriv_apply, Matrix.add_apply,
        dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c α := by
    ext r
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        legendreSpline_apply, Matrix.smul_apply, mul_assoc, Finset.mul_sum]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        legendreSplineDeriv_apply, Matrix.smul_apply, dotProduct, mul_assoc, Finset.mul_sum]

lemma collocationIVPMap_def (N Nx : ℕ) (ξ : Fin N → ℝ) (α : Matrix (Fin (N + 1)) (Fin Nx) ℝ) :
    collocationIVPMap N Nx ξ α =
      (legendreSpline N Nx α (-1), fun i ↦ legendreSplineDeriv N Nx α (ξ i)) := by rfl

@[simp, grind =] lemma collocationIVPMap_apply (N Nx : ℕ) (ξ : Fin N → ℝ)
    (α : Matrix (Fin (N + 1)) (Fin Nx) ℝ) :
    collocationIVPMap N Nx ξ α =
      (legendreSpline N Nx α (-1), fun i ↦ legendreSplineDeriv N Nx α (ξ i)) := by rfl

private lemma legendre_sum_eq_zero_imp_coeffs_zero {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hp : ∑ j : Fin (N + 1), Polynomial.C (c j) * Polynomial.legendre j = 0) :
    ∀ j : Fin (N + 1), c j = 0 := by
  have hmul : (Polynomial.legendreCoeffMatrix N)ᵀ *ᵥ c = 0 := by
    ext k; have hk := congrArg (Polynomial.lcoeff ℝ (k : ℕ)) hp; rw [map_sum, map_zero] at hk
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hk
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Polynomial.legendreCoeffMatrix_apply, Pi.zero_apply, mul_comm] using hk
  have hunit : IsUnit (Polynomial.legendreCoeffMatrix N)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Polynomial.det_legendreCoeffMatrix_pos N).ne'.isUnit
  have hc0 : c = 0 := Matrix.mulVec_injective_of_isUnit hunit (by rw [hmul, Matrix.mulVec_zero])
  exact congrFun hc0

/-- **Injectivity of `collocationIVPMap`** for any `N` pairwise distinct collocation nodes `ξ`. -/
theorem collocationIVPMap_injective {N Nx : ℕ} {ξ : Fin N → ℝ} (hξ : Function.Injective ξ) :
    Function.Injective (collocationIVPMap N Nx ξ) := by
  classical
  rw [injective_iff_map_eq_zero]; intro α hα
  rw [collocationIVPMap_apply] at hα
  have hinit : legendreSpline N Nx α (-1) = 0 := congrArg Prod.fst hα
  have hcoll : ∀ i : Fin N, legendreSplineDeriv N Nx α (ξ i) = 0 := fun i ↦
    congrFun (congrArg Prod.snd hα) i
  ext j r
  let p : ℝ[X] := ∑ k : Fin (N + 1), Polynomial.C (α k r) * Polynomial.legendre k
  have hp_deg : p.natDegree ≤ N := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_legendre]; exact Nat.lt_succ_iff.mp k.isLt)
  have hp_neg_one : p.eval (-1) = 0 := by
    simpa only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      legendreSpline_apply, Pi.zero_apply] using congrFun hinit r
  have hp_deriv_root : ∀ i : Fin N, p.derivative.eval (ξ i) = 0 := fun i ↦ by
    have hr := congrFun (hcoll i) r; rw [legendreSplineDeriv_eq_sum_derivative] at hr
    simpa only [p, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply] using hr
  have hp_deriv_zero : p.derivative = 0 := by
    by_cases hN0 : N = 0
    · subst hN0; rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp_deg),
        Polynomial.derivative_C]
    · by_contra hne
      have hdeg_lt : p.derivative.natDegree < N := by
        have hle := Polynomial.natDegree_derivative_le p; omega
      have hsub : Finset.univ.image ξ ⊆ p.derivative.roots.toFinset := fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp_deriv_root i))
      have hcard_ge : N ≤ p.derivative.roots.toFinset.card :=
        (by rw [Finset.card_image_of_injective _ hξ, Finset.card_univ, Fintype.card_fin] :
          N = (Finset.univ.image ξ).card).le.trans (Finset.card_le_card hsub)
      have hcard_le : p.derivative.roots.toFinset.card ≤ p.derivative.natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      omega
  have hp_const : p = Polynomial.C (p.coeff 0) := by
    ext k; cases k with
    | zero => simp
    | succ m =>
      have hm := congrArg (fun q : ℝ[X] ↦ q.coeff m) hp_deriv_zero
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hm
      simpa [Polynomial.coeff_C] using (mul_eq_zero.mp hm).resolve_right (by positivity :
        ((m : ℝ) + 1) ≠ 0)
  have hp_zero : p = 0 := by
    have hc0 : p.coeff 0 = 0 := by rwa [hp_const, Polynomial.eval_C] at hp_neg_one
    rw [hp_const, hc0, map_zero]
  exact legendre_sum_eq_zero_imp_coeffs_zero hp_zero j

/-- **Bijectivity of `collocationIVPMap`** for any `N` pairwise distinct collocation nodes `ξ`. -/
theorem collocationIVPMap_bijective {N Nx : ℕ} {ξ : Fin N → ℝ} (hξ : Function.Injective ξ) :
    Function.Bijective (collocationIVPMap N Nx ξ) := by
  have hfin : Module.finrank ℝ (Matrix (Fin (N + 1)) (Fin Nx) ℝ) =
      Module.finrank ℝ ((Fin Nx → ℝ) × (Fin N → Fin Nx → ℝ)) := by
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, Fintype.card_fin,
      finrank_collocation_eqs_eq_collocationEqCount, collocationEqCount_def]; ring
  have hinj := collocationIVPMap_injective (Nx := Nx) hξ
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- **Active-constraint collocation linear isomorphism** (`Nu = 0`, `M = N`): for any `N` pairwise
distinct collocation nodes `ξ : Fin N → ℝ`, the map
$\alpha \mapsto (\tilde{x}(-1), (\dot{\tilde{x}}(\xi_i))_{i=0}^{N-1})$ is a linear equivalence
between degree-`N` Legendre-spline coefficients and initial-value plus nodal-derivative data. -/
noncomputable def collocationIVPEquiv {N Nx : ℕ} {ξ : Fin N → ℝ} (hξ : Function.Injective ξ) :
    Matrix (Fin (N + 1)) (Fin Nx) ℝ ≃ₗ[ℝ] ((Fin Nx → ℝ) × (Fin N → Fin Nx → ℝ)) :=
  LinearEquiv.ofBijective (collocationIVPMap N Nx ξ) (collocationIVPMap_bijective hξ)

@[simp, grind =] lemma collocationIVPEquiv_apply {N Nx : ℕ} {ξ : Fin N → ℝ}
    (hξ : Function.Injective ξ) (α : Matrix (Fin (N + 1)) (Fin Nx) ℝ) :
    collocationIVPEquiv hξ α =
      (legendreSpline N Nx α (-1), fun i ↦ legendreSplineDeriv N Nx α (ξ i)) := by rfl

lemma collocationIVPEquiv_symm_spec {N Nx : ℕ} {ξ : Fin N → ℝ} (hξ : Function.Injective ξ)
    (x_bar : Fin Nx → ℝ) (rhs : Fin N → Fin Nx → ℝ) :
    legendreSpline N Nx ((collocationIVPEquiv hξ).symm (x_bar, rhs)) (-1) = x_bar ∧
      ∀ i : Fin N, legendreSplineDeriv N Nx ((collocationIVPEquiv hξ).symm (x_bar, rhs)) (ξ i) =
        rhs i := by
  have h := (collocationIVPEquiv hξ).apply_symm_apply (x_bar, rhs)
  rw [collocationIVPEquiv_apply, Prod.mk.injEq] at h; exact ⟨h.1, fun i ↦ congrFun h.2 i⟩

/-- **Unique determination when the non-overconstraining bound is active** (`Nu = 0`, `M = N`):
for any `N` pairwise distinct collocation nodes `ξ`, initial state `x_bar`, and nodal forcing
`rhs`, there exists a unique degree-`N` Legendre-spline `α` satisfying $\tilde{x}(-1) = \bar{x}$
and $\dot{\tilde{x}}(\xi_i) = \mathrm{rhs}_i$ for all $i$. -/
theorem existsUnique_legendreSpline_collocation_ivp {N Nx : ℕ} {ξ : Fin N → ℝ}
    (hξ : Function.Injective ξ) (x_bar : Fin Nx → ℝ) (rhs : Fin N → Fin Nx → ℝ) :
    ∃! α : Matrix (Fin (N + 1)) (Fin Nx) ℝ,
      legendreSpline N Nx α (-1) = x_bar ∧
        ∀ i : Fin N, legendreSplineDeriv N Nx α (ξ i) = rhs i := by
  obtain ⟨α, hα, huniq⟩ := (collocationIVPEquiv hξ).bijective.existsUnique (x_bar, rhs)
  refine ⟨α, ?_, fun β hβ ↦ huniq β ?_⟩
  · rw [collocationIVPEquiv_apply, Prod.mk.injEq] at hα; exact ⟨hα.1, fun i ↦ congrFun hα.2 i⟩
  · dsimp only; rw [collocationIVPEquiv_apply, Prod.mk.injEq]; exact ⟨hβ.1, funext hβ.2⟩

/-- **Unique determination on `(P + 1)`-point LGL collocation grids**: for any initial state
`x_bar` and LGL nodal forcing `rhs`, there exists a unique degree-`(P + 1)` Legendre-spline
solving $\tilde{x}(-1) = \bar{x}$ and $\dot{\tilde{x}}(\tau_i) = \mathrm{rhs}_i$ at all
`P + 1` reference LGL nodes `gllRefNodes P`. -/
theorem existsUnique_legendreSpline_lgl_ivp (P Nx : ℕ)
    (x_bar : Fin Nx → ℝ) (rhs : Fin (P + 1) → Fin Nx → ℝ) :
    ∃! α : Matrix (Fin (P + 2)) (Fin Nx) ℝ,
      legendreSpline (P + 1) Nx α (-1) = x_bar ∧
        ∀ i : Fin (P + 1), legendreSplineDeriv (P + 1) Nx α (gllRefNodes P i) = rhs i :=
  existsUnique_legendreSpline_collocation_ivp (injective_gllRefNodes P) x_bar rhs

/-- **Non-uniqueness with active degree-of-freedom equality when `0 < Nu`**: even when
`collocationEqCount N Nx = dofCount M Nx Nu` (`M = 1, N = 3, Nx = 1, Nu = 1`, both equal `4`),
there can exist multiple collocation solutions `(α_x, α_u)` (here for `f x u = u` on `3`-point
LGL nodes `gllRefNodes 2`), showing that unique determination requires fixing the control
(`Nu = 0`) and a nondegenerate forcing structure. -/
theorem exists_nonunique_collocation_of_eq_dofCount :
    collocationEqCount 3 1 = dofCount 1 1 1 ∧
      ∃ (α_x₁ α_u₁ α_x₂ α_u₂ : Matrix (Fin 2) (Fin 1) ℝ),
        α_x₁ ≠ α_x₂ ∧ α_u₁ ≠ α_u₂ ∧
        legendreSpline 1 1 α_x₁ (-1) = 0 ∧
        legendreSpline 1 1 α_x₂ (-1) = 0 ∧
        SatisfiesCollocationDynamics (fun _ u ↦ u) 0 1 (gllRefNodes 2) α_x₁ α_u₁ ∧
        SatisfiesCollocationDynamics (fun _ u ↦ u) 0 1 (gllRefNodes 2) α_x₂ α_u₂ := by
  refine ⟨by rw [collocationEqCount_def, dofCount_def], 0, 0,
    Matrix.of (fun j _ ↦ (![1 / 2, 1 / 2] : Fin 2 → ℝ) j),
    Matrix.of (fun j _ ↦ (![1, 0] : Fin 2 → ℝ) j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 1) ℝ ↦ m 0 0) h
    simp at h0
  · intro h
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 1) ℝ ↦ m 0 0) h
    simp at h0
  · ext r; simp [legendreSpline_apply]
  · ext r
    rw [legendreSpline_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Polynomial.legendre_zero, Polynomial.legendre_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_one, Polynomial.eval_X, Pi.zero_apply]
    norm_num
  · intro i; ext r
    simp [legendreSplineDeriv_apply, legendreSpline_apply]
  · intro i; ext r
    rw [legendreSplineDeriv_eq_sum_derivative, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.derivative_one,
      Polynomial.derivative_X]
    simp only [Pi.smul_apply, smul_eq_mul, legendreSpline_apply]
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Polynomial.legendre_zero,
      Polynomial.legendre_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_zero, Polynomial.eval_one]
    ring

end LegendreSplineCollocation

/-! ### Section 3.2 Formalization Note Counterexample -/

section FormalizationNoteCounterexamples

/-- **Counterexample to upper-triangularity of $\mathbf{L}_M$**: for every $M \ge 2$, the strictly
lower-triangular entry $(2, 0)$ of `Polynomial.legendreCoeffMatrix M` equals $-1 / 2 \ne 0$, so
$\mathbf{L}_M$ is not upper triangular (it is lower triangular). -/
theorem not_isUpperTriangular_legendreCoeffMatrix {M : ℕ} (hM : 2 ≤ M) :
    (Polynomial.legendreCoeffMatrix M) ⟨2, by omega⟩ ⟨0, by omega⟩ = -1 / 2 ∧
      ¬ (Polynomial.legendreCoeffMatrix M).IsUpperTriangular := by
  have hentry : (Polynomial.legendreCoeffMatrix M) ⟨2, by omega⟩ ⟨0, by omega⟩ = -1 / 2 := by
    simp only [Polynomial.legendreCoeffMatrix_apply, Polynomial.legendre_two,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    norm_num
  refine ⟨hentry, fun hup ↦ ?_⟩
  have hzero := hup (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin (M + 1)) < ⟨2, by omega⟩)
  rw [hentry] at hzero
  norm_num at hzero

end FormalizationNoteCounterexamples

end Papers.arxiv_2211_14853
