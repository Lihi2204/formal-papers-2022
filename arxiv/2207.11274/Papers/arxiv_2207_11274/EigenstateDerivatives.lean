module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Ceroni, Alain Delgado, Soran
   Jahangiri, Juan Miguel Arrazola, "Tailgating quantum circuits for high-order energy
   derivatives", arXiv:2207.11274, https://arxiv.org/abs/2207.11274. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Papers.arxiv_2207_11274.CalculusHelpers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Eigenvector Derivatives, Appendix B, and Variational Energy Derivatives (`arXiv:2207.11274`)

This module formalizes Appendix B ("Derivatives of Eigenvectors"), the second-order energy
derivative formula of Section II (Eq. 5 / `eqn:s`), the gate-gradient derivative identities of
Sections II–III (Eqs. 8–9, 12–13), the analytic variational derivative and response equations of
Section IV (Eqs. 19–21 / `eq:mit1`, `eq:mit2`), and smooth eigenstate existence via the Implicit
Function Theorem:

* `eigenvalue_eq_differentiated`, `inner_eigenvalue_diff_deriv`, `feynman_hellmann`,
  `off_diagonal_eigenvector_deriv`, `re_inner_self_deriv_eq_zero`,
  `eigenvector_deriv_expansion_general`, and `eigenvector_deriv_expansion`: Appendix B
  (`main.tex:544-584`) and Feynman–Hellmann (Eq. A10 / `eqn:per2`, `main.tex:510`).
* `second_order_energy_deriv` and `second_order_energy_deriv_coord`: Section II Eq. 5
  (`main.tex:185-186`).
* `gate_gradient_hamiltonian_deriv` and `tailgating_cost_gradient_taylor_two`: Section II Eq. 9
  (`main.tex:223`) and Section III Eq. 13 (`main.tex:274-277`).
* `variational_first_order_energy_deriv`, `variational_response_equation`, and
  `variational_second_order_energy_deriv`: Section IV Eqs. 19–21 (`main.tex:362-376`).
* `exists_contDiffAt_simple_eigenstate`: local `C^n` existence of a normalized eigenstate in the
  canonical real-overlap gauge for any smooth family of self-adjoint operators with a simple
  eigenvalue.
-/

public section

namespace Papers.arxiv_2207_11274

open scoped ComplexInnerProductSpace InnerProductSpace ContDiff Topology
open Filter

section PrivateFDerivHelpers

private noncomputable def innerBilinE {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : ℋ →L[ℝ] ℋ →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ inner ℂ u v
          map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, inner_smul_right, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul] }
    1 (fun u v ↦ by rw [one_mul]; exact norm_inner_le_norm u v)

private noncomputable def clmApplyBilinE {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : (ℋ →L[ℂ] ℋ) →L[ℝ] ℋ →L[ℝ] ℋ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun v ↦ A v
          map_add' := fun v₁ v₂ ↦ A.map_add v₁ v₂
          map_smul' := fun r v ↦ A.map_smul_of_tower r v }
      map_add' := fun A₁ A₂ ↦ by ext v; rfl
      map_smul' := fun r A ↦ by ext v; rfl }
    1 (fun A v ↦ by rw [one_mul]; exact A.le_opNorm v)

private noncomputable def realSmulBilinE {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : ℝ →L[ℝ] ℋ →L[ℝ] ℋ :=
  LinearMap.mkContinuous₂
    { toFun := fun r ↦
        { toFun := fun v ↦ (r : ℂ) • v
          map_add' := fun v₁ v₂ ↦ smul_add _ v₁ v₂
          map_smul' := fun s v ↦ smul_comm (r : ℂ) s v }
      map_add' := fun r₁ r₂ ↦ by ext v; simp [Complex.ofReal_add, add_smul]
      map_smul' := fun s r ↦ by
        ext v
        change ((s * r : ℝ) : ℂ) • v = s • ((r : ℂ) • v)
        rw [Complex.ofReal_mul, mul_smul, Complex.coe_smul] }
    1 (fun r v ↦ by
      rw [one_mul]
      change ‖(r : ℂ) • v‖ ≤ ‖r‖ * ‖v‖
      rw [norm_smul, Complex.norm_real])

private theorem fderiv_clm_apply_complex {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ} {R : E}
    (hH : DifferentiableAt ℝ H R) (hv : DifferentiableAt ℝ v R) (w : E) :
    fderiv ℝ (fun r ↦ H r (v r)) R w = fderiv ℝ H R w (v R) + H R (fderiv ℝ v R w) := by
  have h := ((clmApplyBilinE (ℋ := ℋ)).isBoundedBilinearMap.hasFDerivAt (H R, v R)).comp R
    (hH.hasFDerivAt.prodMk hv.hasFDerivAt)
  have heq := congrArg (fun T : E →L[ℝ] ℋ ↦ T w) h.fderiv
  simpa [Function.comp_def, clmApplyBilinE, add_comm] using heq

private theorem fderiv_real_smul_complex {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {lam : E → ℝ} {v : E → ℋ} {R : E}
    (hlam : DifferentiableAt ℝ lam R) (hv : DifferentiableAt ℝ v R) (w : E) :
    fderiv ℝ (fun r ↦ (lam r : ℂ) • v r) R w =
      (fderiv ℝ lam R w : ℂ) • v R + (lam R : ℂ) • fderiv ℝ v R w := by
  have h := ((realSmulBilinE (ℋ := ℋ)).isBoundedBilinearMap.hasFDerivAt (lam R, v R)).comp R
    (hlam.hasFDerivAt.prodMk hv.hasFDerivAt)
  have heq := congrArg (fun T : E →L[ℝ] ℋ ↦ T w) h.fderiv
  simpa [Function.comp_def, realSmulBilinE, add_comm] using heq

private theorem fderiv_inner_complex {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {u v : E → ℋ} {R : E}
    (hu : DifferentiableAt ℝ u R) (hv : DifferentiableAt ℝ v R) (w : E) :
    fderiv ℝ (fun r ↦ inner ℂ (u r) (v r)) R w =
      inner ℂ (fderiv ℝ u R w) (v R) + inner ℂ (u R) (fderiv ℝ v R w) := by
  have h := ((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.hasFDerivAt (u R, v R)).comp R
    (hu.hasFDerivAt.prodMk hv.hasFDerivAt)
  have heq := congrArg (fun T : E →L[ℝ] ℂ ↦ T w) h.fderiv
  simpa [Function.comp_def, innerBilinE, add_comm] using heq

end PrivateFDerivHelpers

section AppendixB

variable {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- **Differentiated eigenvalue equation (Appendix B, `main.tex:558`)**:
differentiating `H(R) |v(R)⟩ = λ(R) |v(R)⟩` in direction `w` yields
`(λ(R) - H(R)) ∂_w |v(R)⟩ = (∂_w H(R) - ∂_w λ(R)) |v(R)⟩`. -/
theorem eigenvalue_eq_differentiated {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ} {lam : E → ℝ} {R : E}
    (hH : DifferentiableAt ℝ H R) (hv : DifferentiableAt ℝ v R) (hlam : DifferentiableAt ℝ lam R)
    (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r) (w : E) :
    (lam R : ℂ) • fderiv ℝ v R w - H R (fderiv ℝ v R w) =
      fderiv ℝ H R w (v R) - (fderiv ℝ lam R w : ℂ) • v R := by
  have heig' : (fun r ↦ H r (v r)) =ᶠ[𝓝 R] fun r ↦ (lam r : ℂ) • v r := heig
  have hderiv : fderiv ℝ (fun r ↦ H r (v r)) R w = fderiv ℝ (fun r ↦ (lam r : ℂ) • v r) R w :=
    congrArg (fun T : E →L[ℝ] ℋ ↦ T w) heig'.fderiv_eq
  rw [fderiv_clm_apply_complex hH hv w, fderiv_real_smul_complex hlam hv w] at hderiv
  calc (lam R : ℂ) • fderiv ℝ v R w - H R (fderiv ℝ v R w)
      = ((fderiv ℝ lam R w : ℂ) • v R + (lam R : ℂ) • fderiv ℝ v R w) -
          (fderiv ℝ lam R w : ℂ) • v R - H R (fderiv ℝ v R w) := by abel
    _ = (fderiv ℝ H R w (v R) + H R (fderiv ℝ v R w)) -
          (fderiv ℝ lam R w : ℂ) • v R - H R (fderiv ℝ v R w) := by rw [← hderiv]
    _ = fderiv ℝ H R w (v R) - (fderiv ℝ lam R w : ℂ) • v R := by abel

/-- **Projected differentiated eigenvalue equation (Appendix B, `main.tex:564`)**:
taking the inner product of `eigenvalue_eq_differentiated` with another eigenstate `u` of `H R`
with real eigenvalue `μ` gives
`(λ(R) - μ) ⟪u, ∂_w v(R)⟫_ℂ = ⟪u, (∂_w H(R)) v(R)⟫_ℂ - (∂_w λ(R)) ⟪u, v(R)⟫_ℂ`. -/
theorem inner_eigenvalue_diff_deriv [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ}
    {lam : E → ℝ} {R : E} {u : ℋ} {mu : ℝ}
    (hHsa : IsSelfAdjoint (H R)) (hH : DifferentiableAt ℝ H R) (hv : DifferentiableAt ℝ v R)
    (hlam : DifferentiableAt ℝ lam R) (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r)
    (hu : H R u = (mu : ℂ) • u) (w : E) :
    ((lam R - mu : ℝ) : ℂ) * inner ℂ u (fderiv ℝ v R w) =
      inner ℂ u (fderiv ℝ H R w (v R)) - (fderiv ℝ lam R w : ℂ) * inner ℂ u (v R) := by
  have h1 := congrArg (fun z ↦ inner ℂ u z) (eigenvalue_eq_differentiated hH hv hlam heig w)
  have hsymm : (H R : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hHsa.isSymmetric
  have hHu : inner ℂ u (H R (fderiv ℝ v R w)) = (mu : ℂ) * inner ℂ u (fderiv ℝ v R w) := by
    have hmove : inner ℂ (H R u) (fderiv ℝ v R w) = inner ℂ u (H R (fderiv ℝ v R w)) :=
      hsymm u (fderiv ℝ v R w)
    rw [← hmove, hu, inner_smul_left, Complex.conj_ofReal]
  simp only [inner_sub_right, inner_smul_right, hHu] at h1
  push_cast
  linear_combination h1

/-- **Feynman–Hellmann theorem (Appendix A Eq. A10 / `eqn:per2`, `main.tex:510`)**, complex form:
for a smooth eigenstate branch `(v, λ)` of a self-adjoint Hamiltonian family `H`,
`∂_w λ(R) = ⟪v(R), (∂_w H(R)) v(R)⟫_ℂ`. -/
theorem feynman_hellmann_complex [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ} {lam : E → ℝ}
    {R : E} (hHsa : IsSelfAdjoint (H R)) (hH : DifferentiableAt ℝ H R)
    (hv : DifferentiableAt ℝ v R) (hlam : DifferentiableAt ℝ lam R)
    (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r) (hnorm : ‖v R‖ = 1) (w : E) :
    (fderiv ℝ lam R w : ℂ) = inner ℂ (v R) (fderiv ℝ H R w (v R)) := by
  have h := inner_eigenvalue_diff_deriv hHsa hH hv hlam heig heig.self_of_nhds w
  have hv1 : inner ℂ (v R) (v R) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  rw [sub_self, Complex.ofReal_zero, zero_mul, hv1, mul_one] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- **Feynman–Hellmann theorem (Appendix A Eq. A10 / `eqn:per2`, `main.tex:510`)**, real form:
`∂_w λ(R) = Re ⟪v(R), (∂_w H(R)) v(R)⟫_ℂ`. -/
theorem feynman_hellmann [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ} {lam : E → ℝ}
    {R : E} (hHsa : IsSelfAdjoint (H R)) (hH : DifferentiableAt ℝ H R)
    (hv : DifferentiableAt ℝ v R) (hlam : DifferentiableAt ℝ lam R)
    (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r) (hnorm : ‖v R‖ = 1) (w : E) :
    fderiv ℝ lam R w = RCLike.re (inner ℂ (v R) (fderiv ℝ H R w (v R))) := by
  have h := congrArg Complex.re (feynman_hellmann_complex hHsa hH hv hlam heig hnorm w)
  simpa using h

/-- **Off-diagonal eigenvector derivative overlap (Appendix B, `main.tex:570`)**:
for an eigenstate `u` of `H R` orthogonal to `v R` with distinct eigenvalue `mu ≠ lam R`,
`⟪u, ∂_w v(R)⟫_ℂ = ⟪u, (∂_w H(R)) v(R)⟫_ℂ / (λ(R) - μ)`. -/
theorem off_diagonal_eigenvector_deriv [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ}
    {lam : E → ℝ} {R : E} {u : ℋ} {mu : ℝ}
    (hHsa : IsSelfAdjoint (H R)) (hH : DifferentiableAt ℝ H R) (hv : DifferentiableAt ℝ v R)
    (hlam : DifferentiableAt ℝ lam R) (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r)
    (hu : H R u = (mu : ℂ) • u) (horth : inner ℂ u (v R) = 0) (hne : lam R ≠ mu) (w : E) :
    inner ℂ u (fderiv ℝ v R w) =
      inner ℂ u (fderiv ℝ H R w (v R)) / ((lam R - mu : ℝ) : ℂ) := by
  have h := inner_eigenvalue_diff_deriv hHsa hH hv hlam heig hu w
  rw [horth, mul_zero, sub_zero] at h
  have hneC : ((lam R - mu : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  exact eq_div_of_mul_eq hneC (by rw [mul_comm]; exact h)

/-- **Normalization derivative identity (Appendix B, `main.tex:576`)**:
if `‖v(r)‖ = 1` near `R`, then `2 Re ⟪v(R), ∂_w v(R)⟫_ℂ = 0`. -/
theorem two_mul_re_inner_self_deriv_eq_zero {v : E → ℋ} {R : E} (hv : DifferentiableAt ℝ v R)
    (hnorm : ∀ᶠ r in 𝓝 R, ‖v r‖ = 1) (w : E) :
    2 * RCLike.re (inner ℂ (v R) (fderiv ℝ v R w)) = 0 := by
  have hconst : (fun r ↦ inner ℂ (v r) (v r)) =ᶠ[𝓝 R] fun _ ↦ (1 : ℂ) :=
    hnorm.mono fun r hr ↦ by dsimp only; rw [inner_self_eq_norm_sq_to_K, hr]; norm_num
  have h0 : fderiv ℝ (fun r ↦ inner ℂ (v r) (v r)) R w = 0 := by
    rw [hconst.fderiv_eq, fderiv_const_apply (1 : ℂ)]
    rfl
  rw [fderiv_inner_complex hv hv w] at h0
  have hre := congrArg Complex.re h0
  have hsymm : Complex.re (inner ℂ (fderiv ℝ v R w) (v R)) =
      Complex.re (inner ℂ (v R) (fderiv ℝ v R w)) := by
    rw [← inner_conj_symm (v R) (fderiv ℝ v R w), Complex.conj_re]
  simp only [Complex.add_re, Complex.zero_re, hsymm] at hre
  simpa [two_mul] using hre

/-- Consequence of `two_mul_re_inner_self_deriv_eq_zero`: `Re ⟪v(R), ∂_w v(R)⟫_ℂ = 0`. -/
theorem re_inner_self_deriv_eq_zero {v : E → ℋ} {R : E} (hv : DifferentiableAt ℝ v R)
    (hnorm : ∀ᶠ r in 𝓝 R, ‖v r‖ = 1) (w : E) :
    RCLike.re (inner ℂ (v R) (fderiv ℝ v R w)) = 0 := by
  linarith [two_mul_re_inner_self_deriv_eq_zero hv hnorm w]

/-- **General eigenvector derivative expansion (Appendix B)**:
in any finite orthonormal eigenbasis `b` of `H R` containing `b i = v R` with non-degenerate
eigenvalues `mu j ≠ lam R` for `j ≠ i`,
`∂_w |v(R)⟩ = ⟪v(R), ∂_w v(R)⟫_ℂ |v(R)⟩ + ∑_{j ≠ i} (⟪b j, ∂_w H(R) v(R)⟫_ℂ / (λ(R) - μ_j)) |b j⟩`.
This holds unconditionally for all complex Hermitian Hamiltonians without any gauge restriction. -/
theorem eigenvector_deriv_expansion_general [CompleteSpace ℋ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ} {lam : E → ℝ} {R : E}
    (b : OrthonormalBasis ι ℂ ℋ) (mu : ι → ℝ) (i : ι)
    (hHsa : IsSelfAdjoint (H R)) (hH : DifferentiableAt ℝ H R) (hv : DifferentiableAt ℝ v R)
    (hlam : DifferentiableAt ℝ lam R) (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r)
    (hbi : b i = v R) (hbeig : ∀ j, H R (b j) = (mu j : ℂ) • b j)
    (hnondeg : ∀ j, j ≠ i → lam R ≠ mu j) (w : E) :
    fderiv ℝ v R w =
      inner ℂ (v R) (fderiv ℝ v R w) • v R +
        ∑ j ∈ Finset.univ.erase i,
          (inner ℂ (b j) (fderiv ℝ H R w (v R)) / ((lam R - mu j : ℝ) : ℂ)) • b j := by
  have hexp : ∑ j : ι, inner ℂ (b j) (fderiv ℝ v R w) • b j = fderiv ℝ v R w :=
    b.sum_repr' (fderiv ℝ v R w)
  conv_lhs => rw [← hexp]
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun j : ι ↦ inner ℂ (b j) (fderiv ℝ v R w) • b j) (Finset.mem_univ i), hbi]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have horth : inner ℂ (b j) (v R) = 0 := by
    rw [← hbi]
    exact b.orthonormal.2 hji
  rw [off_diagonal_eigenvector_deriv hHsa hH hv hlam heig (hbeig j) horth (hnondeg j hji) w]

/-- **Eigenvector derivative expansion under parallel-transport gauge
(Appendix B, `main.tex:583`)**: assuming `Im ⟪v(R), ∂_w v(R)⟫_ℂ = 0` (which holds automatically
for real eigenvectors or after a single-parameter phase choice), the diagonal Berry-connection
term vanishes and `∂_w |v(R)⟩ = ∑_{j ≠ i} (⟪b j, ∂_w H(R) v(R)⟫_ℂ / (λ(R) - μ_j)) |b j⟩`. -/
theorem eigenvector_deriv_expansion [CompleteSpace ℋ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : E → ℋ →L[ℂ] ℋ} {v : E → ℋ} {lam : E → ℝ} {R : E}
    (b : OrthonormalBasis ι ℂ ℋ) (mu : ι → ℝ) (i : ι)
    (hHsa : IsSelfAdjoint (H R)) (hH : DifferentiableAt ℝ H R) (hv : DifferentiableAt ℝ v R)
    (hlam : DifferentiableAt ℝ lam R) (heig : ∀ᶠ r in 𝓝 R, H r (v r) = (lam r : ℂ) • v r)
    (hnorm : ∀ᶠ r in 𝓝 R, ‖v r‖ = 1) (hbi : b i = v R)
    (hbeig : ∀ j, H R (b j) = (mu j : ℂ) • b j) (hnondeg : ∀ j, j ≠ i → lam R ≠ mu j)
    (w : E) (hgauge : Complex.im (inner ℂ (v R) (fderiv ℝ v R w)) = 0) :
    fderiv ℝ v R w =
      ∑ j ∈ Finset.univ.erase i,
        (inner ℂ (b j) (fderiv ℝ H R w (v R)) / ((lam R - mu j : ℝ) : ℂ)) • b j := by
  have hgen := eigenvector_deriv_expansion_general b mu i hHsa hH hv hlam heig hbi hbeig hnondeg w
  have hre : Complex.re (inner ℂ (v R) (fderiv ℝ v R w)) = 0 :=
    re_inner_self_deriv_eq_zero hv hnorm w
  have h0 : inner ℂ (v R) (fderiv ℝ v R w) = 0 := Complex.ext hre hgauge
  simpa [h0] using hgen

end AppendixB

section SecondOrderAndGateGradients

variable {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- **Second-order energy derivative formula (Section II Eq. 5, `main.tex:185-186`)**:
for a `C^2` self-adjoint Hamiltonian family `H` with a `C^2` normalized eigenstate branch
`(ψ₀, E_fn)`,
`∂_{w₂} ∂_{w₁} E(R₀) = Re ⟪ψ₀(R₀), (∂_{w₂} ∂_{w₁} H(R₀)) ψ₀(R₀)⟫_ℂ`
`+ 2 Re ⟪ψ₀(R₀), (∂_{w₁} H(R₀)) ∂_{w₂} ψ₀(R₀)⟫_ℂ`. -/
theorem second_order_energy_deriv [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {ψ₀ : E → ℋ}
    {E_fn : E → ℝ} {R₀ : E}
    (hH : ContDiffAt ℝ 2 H R₀) (hψ : ContDiffAt ℝ 2 ψ₀ R₀) (hE : ContDiffAt ℝ 2 E_fn R₀)
    (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R))
    (heig : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E_fn R)) (w₁ w₂ : E) :
    TauCeti.iteratedFDerivAlong ℝ [w₂, w₁] E_fn R₀ =
      RCLike.re (inner ℂ (ψ₀ R₀) (TauCeti.iteratedFDerivAlong ℝ [w₂, w₁] H R₀ (ψ₀ R₀))) +
        2 * RCLike.re (inner ℂ (ψ₀ R₀) (fderiv ℝ H R₀ w₁ (fderiv ℝ ψ₀ R₀ w₂))) := by
  have hfh : (fun R ↦ fderiv ℝ E_fn R w₁) =ᶠ[𝓝 R₀]
      fun R ↦ RCLike.re (inner ℂ (ψ₀ R) (fderiv ℝ H R w₁ (ψ₀ R))) := by
    filter_upwards [hsa, heig, hH.eventually (by simp), hψ.eventually (by simp),
      hE.eventually (by simp), heig.eventually_nhds] with R hRsa hReig hRH hRψ hRE hReigN
    exact feynman_hellmann hRsa (hRH.differentiableAt two_ne_zero)
      (hRψ.differentiableAt two_ne_zero) (hRE.differentiableAt two_ne_zero)
      (hReigN.mono fun r hr ↦ hr.apply_eq) hReig.norm_eq_one w₁
  have hstep1 : TauCeti.iteratedFDerivAlong ℝ [w₂, w₁] E_fn R₀ =
      fderiv ℝ (fun R ↦ RCLike.re (inner ℂ (ψ₀ R) (fderiv ℝ H R w₁ (ψ₀ R)))) R₀ w₂ := by
    rw [TauCeti.iteratedFDerivAlong_cons_apply]
    have h1 : TauCeti.iteratedFDerivAlong ℝ [w₁] E_fn = fun R ↦ fderiv ℝ E_fn R w₁ := by
      funext R; simp [TauCeti.iteratedFDerivAlong_cons_apply]
    rw [h1, hfh.fderiv_eq]
  rw [hstep1]
  have hdH1 : DifferentiableAt ℝ (fun R ↦ fderiv ℝ H R w₁) R₀ := by
    have hc : ContDiffAt ℝ 1 (fun R ↦ fderiv ℝ H R w₁) R₀ :=
      (ContinuousLinearMap.apply ℝ (ℋ →L[ℂ] ℋ) w₁).contDiff.contDiffAt.comp R₀
        (hH.fderiv_right (m := 1) (by norm_num))
    exact hc.differentiableAt one_ne_zero
  have hdψ : DifferentiableAt ℝ ψ₀ R₀ := hψ.differentiableAt two_ne_zero
  have hdHψ : DifferentiableAt ℝ (fun R ↦ fderiv ℝ H R w₁ (ψ₀ R)) R₀ :=
    ((clmApplyBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp R₀
      (hdH1.prodMk hdψ)
  have hdinn : DifferentiableAt ℝ (fun R ↦ inner ℂ (ψ₀ R) (fderiv ℝ H R w₁ (ψ₀ R))) R₀ :=
    ((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp R₀
      (hdψ.prodMk hdHψ)
  have hre_deriv :
      fderiv ℝ (fun R ↦ Complex.re (inner ℂ (ψ₀ R) (fderiv ℝ H R w₁ (ψ₀ R)))) R₀ w₂ =
        Complex.re (fderiv ℝ (fun R ↦ inner ℂ (ψ₀ R) (fderiv ℝ H R w₁ (ψ₀ R))) R₀ w₂) := by
    have hcomp := (Complex.reCLM.hasFDerivAt.comp R₀ hdinn.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] ℝ ↦ T w₂) hcomp
  change fderiv ℝ (fun R ↦ Complex.re (inner ℂ (ψ₀ R) (fderiv ℝ H R w₁ (ψ₀ R)))) R₀ w₂ = _
  rw [hre_deriv, fderiv_inner_complex hdψ hdHψ w₂, fderiv_clm_apply_complex hdH1 hdψ w₂]
  have hH1_sa : IsSelfAdjoint (fderiv ℝ H R₀ w₁) := by
    have h1 : TauCeti.iteratedFDerivAlong ℝ [w₁] H R₀ = fderiv ℝ H R₀ w₁ := by
      simp [TauCeti.iteratedFDerivAlong_cons_apply]
    rw [← h1]
    exact isSelfAdjoint_iteratedFDerivAlong [w₁] (hH.of_le (by norm_num)) hsa
  have hsymm1 : ((fderiv ℝ H R₀ w₁ : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hH1_sa.isSymmetric
  have hconj_eq : Complex.re (inner ℂ (fderiv ℝ ψ₀ R₀ w₂) (fderiv ℝ H R₀ w₁ (ψ₀ R₀))) =
      Complex.re (inner ℂ (ψ₀ R₀) (fderiv ℝ H R₀ w₁ (fderiv ℝ ψ₀ R₀ w₂))) := by
    have hmove : inner ℂ (fderiv ℝ H R₀ w₁ (fderiv ℝ ψ₀ R₀ w₂)) (ψ₀ R₀) =
        inner ℂ (fderiv ℝ ψ₀ R₀ w₂) (fderiv ℝ H R₀ w₁ (ψ₀ R₀)) :=
      hsymm1 (fderiv ℝ ψ₀ R₀ w₂) (ψ₀ R₀)
    rw [← hmove, ← inner_conj_symm, Complex.conj_re]
  have hH2_eq : fderiv ℝ (fun R ↦ fderiv ℝ H R w₁) R₀ w₂ =
      TauCeti.iteratedFDerivAlong ℝ [w₂, w₁] H R₀ := by
    have h1 : (fun R ↦ fderiv ℝ H R w₁) = TauCeti.iteratedFDerivAlong ℝ [w₁] H := by
      funext R; simp [TauCeti.iteratedFDerivAlong_cons_apply]
    rw [h1, TauCeti.iteratedFDerivAlong_cons_apply]
  rw [hH2_eq, inner_add_right, Complex.add_re, Complex.add_re, hconj_eq]
  simp only [RCLike.re_to_complex]
  ring

/-- **Coordinate form of Section II Eq. 5 (`main.tex:185-186`)** on `EuclideanSpace ℝ (Fin N)`. -/
theorem second_order_energy_deriv_coord [CompleteSpace ℋ] {N : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → ℋ →L[ℂ] ℋ} {ψ₀ : EuclideanSpace ℝ (Fin N) → ℋ}
    {E_fn : EuclideanSpace ℝ (Fin N) → ℝ} {R₀ : EuclideanSpace ℝ (Fin N)}
    (hH : ContDiffAt ℝ 2 H R₀) (hψ : ContDiffAt ℝ 2 ψ₀ R₀) (hE : ContDiffAt ℝ 2 E_fn R₀)
    (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R))
    (heig : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E_fn R)) (i j : Fin N) :
    coordPartialDeriv E_fn ![i, j] R₀ =
      RCLike.re (inner ℂ (ψ₀ R₀) (coordPartialDeriv H ![i, j] R₀ (ψ₀ R₀))) +
        2 * RCLike.re (inner ℂ (ψ₀ R₀)
          (coordPartialDeriv H ![i] R₀ (coordPartialDeriv ψ₀ ![j] R₀))) := by
  have hlist : (List.ofFn fun a : Fin 2 ↦ EuclideanSpace.single (![i, j] a) (1 : ℝ)) =
      [EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
    simp [List.ofFn_succ]
  rw [coordPartialDeriv_eq_iteratedFDerivAlong, coordPartialDeriv_eq_iteratedFDerivAlong,
    coordPartialDeriv_one, coordPartialDeriv_one, hlist]
  have hpermE :
      TauCeti.iteratedFDerivAlong ℝ
          [EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] E_fn R₀ =
        TauCeti.iteratedFDerivAlong ℝ
          [EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] E_fn R₀ :=
    iteratedFDerivAlong_swap_at _ _ [] hE
  have hpermH :
      TauCeti.iteratedFDerivAlong ℝ
          [EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] H R₀ =
        TauCeti.iteratedFDerivAlong ℝ
          [EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] H R₀ :=
    iteratedFDerivAlong_swap_at _ _ [] hH
  rw [hpermE, hpermH]
  exact second_order_energy_deriv hH hψ hE hsa heig
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- **Gate-gradient derivative with respect to nuclear coordinates (Section II Eqs. 8–9,
`main.tex:217,223`)**: differentiating `Δ_a(R) = ∂_θ Re ⟪G_a(θ) ψ₀, H(R) G_a(θ) ψ₀⟫ |_{θ=0}`
in direction `w` at `R₀` equals the gate gradient evaluated with respect to `∂_w H(R₀)`. -/
theorem gate_gradient_hamiltonian_deriv {H : E → ℋ →L[ℂ] ℋ} {G : ℝ → ℋ →L[ℂ] ℋ}
    {ψ₀ : ℋ} {R₀ : E} (hG : DifferentiableAt ℝ G 0) (hH : DifferentiableAt ℝ H R₀) (w : E) :
    fderiv ℝ (fun R ↦ deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (H R (G θ ψ₀)))) 0) R₀ w =
      deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (fderiv ℝ H R₀ w (G θ ψ₀)))) 0 := by
  have hdψ : DifferentiableAt ℝ (fun θ ↦ G θ ψ₀) 0 :=
    ((ContinuousLinearMap.apply ℂ ℋ ψ₀).restrictScalars ℝ).differentiableAt.comp 0 hG
  have hformula : ∀ A : ℋ →L[ℂ] ℋ,
      deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (A (G θ ψ₀)))) 0 =
        Complex.re (inner ℂ (deriv (fun θ ↦ G θ ψ₀) 0) (A (G 0 ψ₀))) +
          Complex.re (inner ℂ (G 0 ψ₀) (A (deriv (fun θ ↦ G θ ψ₀) 0))) := by
    intro A
    have hAψ : DifferentiableAt ℝ (fun θ ↦ A (G θ ψ₀)) 0 :=
      (A.restrictScalars ℝ).differentiableAt.comp 0 hdψ
    have hinn : DifferentiableAt ℝ (fun θ ↦ inner ℂ (G θ ψ₀) (A (G θ ψ₀))) 0 :=
      ((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp 0
        (hdψ.prodMk hAψ)
    have hre : deriv (fun θ ↦ Complex.re (inner ℂ (G θ ψ₀) (A (G θ ψ₀)))) 0 =
        Complex.re (deriv (fun θ ↦ inner ℂ (G θ ψ₀) (A (G θ ψ₀))) 0) :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hinn.hasDerivAt).deriv
    have hderiv_inn : deriv (fun θ ↦ inner ℂ (G θ ψ₀) (A (G θ ψ₀))) 0 =
        inner ℂ (deriv (fun θ ↦ G θ ψ₀) 0) (A (G 0 ψ₀)) +
          inner ℂ (G 0 ψ₀) (A (deriv (fun θ ↦ G θ ψ₀) 0)) := by
      have h1 := fderiv_inner_complex hdψ hAψ (1 : ℝ)
      have hA1 : deriv (fun θ ↦ A (G θ ψ₀)) 0 = A (deriv (fun θ ↦ G θ ψ₀) 0) :=
        ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hdψ.hasDerivAt).deriv
      simpa [hA1] using h1
    change deriv (fun θ ↦ Complex.re (inner ℂ (G θ ψ₀) (A (G θ ψ₀)))) 0 = _
    rw [hre, hderiv_inn, Complex.add_re]
  let u₀ : ℋ := G 0 ψ₀
  let u₁ : ℋ := deriv (fun θ ↦ G θ ψ₀) 0
  let L : (ℋ →L[ℂ] ℋ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ Complex.re (inner ℂ u₁ (A u₀)) + Complex.re (inner ℂ u₀ (A u₁))
        map_add' := fun A B ↦ by
          simp only [add_apply, inner_add_right, Complex.add_re]
          ring
        map_smul' := fun r A ↦ by
          simp only [RingHom.id_apply, smul_apply, ← Complex.coe_smul,
            inner_smul_right, Complex.re_ofReal_mul, smul_eq_mul]
          ring }
      (2 * ‖u₁‖ * ‖u₀‖) (fun A ↦ by
        have h1 : |Complex.re (inner ℂ u₁ (A u₀))| ≤ ‖u₁‖ * (‖A‖ * ‖u₀‖) :=
          (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))
        have h2 : |Complex.re (inner ℂ u₀ (A u₁))| ≤ ‖u₀‖ * (‖A‖ * ‖u₁‖) :=
          (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))
        have htri := abs_add_le (Complex.re (inner ℂ u₁ (A u₀))) (Complex.re (inner ℂ u₀ (A u₁)))
        change |Complex.re (inner ℂ u₁ (A u₀)) + Complex.re (inner ℂ u₀ (A u₁))| ≤
          2 * ‖u₁‖ * ‖u₀‖ * ‖A‖
        linarith)
  have heq_fun : (fun R ↦ deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (H R (G θ ψ₀)))) 0) =
      fun R ↦ L (H R) := funext fun R ↦ hformula (H R)
  have hLH : HasFDerivAt (fun R ↦ L (H R)) (L.comp (fderiv ℝ H R₀)) R₀ :=
    L.hasFDerivAt.comp R₀ hH.hasFDerivAt
  rw [heq_fun, hLH.fderiv, ContinuousLinearMap.comp_apply, hformula (fderiv ℝ H R₀ w)]
  rfl

/-- **Linearity of the tailgating gradient for the first-order Taylor Hamiltonian `H₁(R)`
(Section III Eq. 13, `main.tex:274-277`)**: the gate gradient with respect to
`taylorHamiltonian H R₀ 1 R` decomposes into the gradient with respect to `H(R₀)` plus
`∑ j, (R_j - R_{0,j})` times the gradient with respect to `∂H(R₀)/∂R_j`. -/
theorem tailgating_cost_gradient_taylor_two {N : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → ℋ →L[ℂ] ℋ} {G : ℝ → ℋ →L[ℂ] ℋ}
    {ψ₀ : ℋ} {R₀ : EuclideanSpace ℝ (Fin N)} (hH : ContDiffAt ℝ 1 H R₀)
    (hG : DifferentiableAt ℝ G 0) (R : EuclideanSpace ℝ (Fin N)) :
    deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (taylorHamiltonian H R₀ 1 R (G θ ψ₀)))) 0 =
      deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (H R₀ (G θ ψ₀)))) 0 +
        ∑ j : Fin N, (R j - R₀ j) *
          deriv (fun θ ↦
            RCLike.re (inner ℂ (G θ ψ₀) (coordPartialDeriv H ![j] R₀ (G θ ψ₀)))) 0 := by
  have hdψ : DifferentiableAt ℝ (fun θ ↦ G θ ψ₀) 0 :=
    ((ContinuousLinearMap.apply ℂ ℋ ψ₀).restrictScalars ℝ).differentiableAt.comp 0 hG
  have hT1 : taylorHamiltonian H R₀ 1 R =
      H R₀ + ∑ j : Fin N, (R j - R₀ j) • coordPartialDeriv H ![j] R₀ := by
    rw [taylorHamiltonian_eq_coord_sum hH R, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      Finset.univ_unique, Finset.sum_singleton, coordPartialDeriv_zero]
    congr 1
    · simp
    · refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N))
        (fun f : Fin 1 → Fin N ↦ (∏ a : Fin 1, (R (f a) - R₀ (f a))) • coordPartialDeriv H f R₀)
        (fun j : Fin N ↦ (R j - R₀ j) • coordPartialDeriv H ![j] R₀) fun f ↦ ?_
      have hf : f = ![f 0] := by
        ext a
        have ha : a = 0 := Subsingleton.elim a 0
        subst ha; rfl
      rw [hf]
      simp
  have hderiv_lin : ∀ A : ℋ →L[ℂ] ℋ,
      DifferentiableAt ℝ (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (A (G θ ψ₀)))) 0 := by
    intro A
    have hAψ : DifferentiableAt ℝ (fun θ ↦ A (G θ ψ₀)) 0 :=
      (A.restrictScalars ℝ).differentiableAt.comp 0 hdψ
    exact Complex.reCLM.differentiableAt.comp 0
      (((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp 0 (hdψ.prodMk hAψ))
  have hexp :
      (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (taylorHamiltonian H R₀ 1 R (G θ ψ₀)))) =
        fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (H R₀ (G θ ψ₀))) +
          ∑ j : Fin N, (R j - R₀ j) *
            RCLike.re (inner ℂ (G θ ψ₀) (coordPartialDeriv H ![j] R₀ (G θ ψ₀))) := by
    funext θ
    rw [hT1, add_apply, inner_add_right, map_add, sum_apply, inner_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_apply, ← Complex.coe_smul, inner_smul_right,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [hexp]
  have hsum_diff : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun θ ↦ (R j - R₀ j) *
        RCLike.re (inner ℂ (G θ ψ₀) (coordPartialDeriv H ![j] R₀ (G θ ψ₀)))) 0 :=
    fun j _ ↦ (differentiableAt_const _).mul (hderiv_lin _)
  have hadd : HasDerivAt
      (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (H R₀ (G θ ψ₀))) +
        ∑ j : Fin N, (R j - R₀ j) *
          RCLike.re (inner ℂ (G θ ψ₀) (coordPartialDeriv H ![j] R₀ (G θ ψ₀))))
      (deriv (fun θ ↦ RCLike.re (inner ℂ (G θ ψ₀) (H R₀ (G θ ψ₀)))) 0 +
        ∑ j : Fin N, deriv (fun θ ↦ (R j - R₀ j) *
          RCLike.re (inner ℂ (G θ ψ₀) (coordPartialDeriv H ![j] R₀ (G θ ψ₀)))) 0) 0 :=
    (hderiv_lin (H R₀)).hasDerivAt.add (HasDerivAt.fun_sum fun j hj ↦ (hsum_diff j hj).hasDerivAt)
  rw [hadd.deriv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ((hasDerivAt_const 0 (R j - R₀ j)).mul (hderiv_lin _).hasDerivAt).deriv |>.trans (by simp)

end SecondOrderAndGateGradients

section VariationalResponseEquations

variable {E Θ ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- **First-order variational energy derivative (Section IV Eq. 21, `main.tex:375`)**:
for a variational ansatz `ψ : Θ → ℋ`, `E_tilde (θ, R) = Re ⟪ψ θ, H R (ψ θ)⟫_ℂ`, and optimal
parameters `θ_opt : E → Θ` satisfying stationarity `∂_θ E_tilde(θ_opt(R), R) = 0`, the total
derivative of `E_var(R) = E_tilde(θ_opt(R), R)` equals the Feynman–Hellmann expectation
`Re ⟪ψ(θ_opt(R)), (∂_w H(R)) ψ(θ_opt(R))⟫_ℂ`. -/
theorem variational_first_order_energy_deriv {ψ : Θ → ℋ} {H : E → ℋ →L[ℂ] ℋ} {θ_opt : E → Θ}
    {R : E} (hψ : DifferentiableAt ℝ ψ (θ_opt R)) (hH : DifferentiableAt ℝ H R)
    (hθ : DifferentiableAt ℝ θ_opt R)
    (hstat : fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R (ψ θ)))) (θ_opt R) = 0) (w : E) :
    fderiv ℝ (fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt r)) (H r (ψ (θ_opt r))))) R w =
      RCLike.re (inner ℂ (ψ (θ_opt R)) (fderiv ℝ H R w (ψ (θ_opt R)))) := by
  let E_tilde : Θ × E → ℝ := fun p ↦ RCLike.re (inner ℂ (ψ p.1) (H p.2 (ψ p.1)))
  have hdψ1 : DifferentiableAt ℝ (fun p : Θ × E ↦ ψ p.1) (θ_opt R, R) :=
    hψ.comp (θ_opt R, R) differentiableAt_fst
  have hdH2 : DifferentiableAt ℝ (fun p : Θ × E ↦ H p.2) (θ_opt R, R) :=
    hH.comp (θ_opt R, R) differentiableAt_snd
  have hdHψ : DifferentiableAt ℝ (fun p : Θ × E ↦ H p.2 (ψ p.1)) (θ_opt R, R) :=
    ((clmApplyBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (hdH2.prodMk hdψ1)
  have hdE : DifferentiableAt ℝ E_tilde (θ_opt R, R) :=
    Complex.reCLM.differentiableAt.comp _
      (((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (hdψ1.prodMk hdHψ))
  have hpair_has : HasFDerivAt (fun r ↦ (θ_opt r, r))
      ((fderiv ℝ θ_opt R).prod (ContinuousLinearMap.id ℝ E)) R :=
    hθ.hasFDerivAt.prodMk (hasFDerivAt_id R)
  have hcomp := (HasFDerivAt.comp (f := fun r ↦ (θ_opt r, r)) R hdE.hasFDerivAt hpair_has).fderiv
  have htotal := congrArg (fun T : E →L[ℝ] ℝ ↦ T w) hcomp
  have hsplit : (fderiv ℝ E_tilde (θ_opt R, R)) (fderiv ℝ θ_opt R w, w) =
      fderiv ℝ E_tilde (θ_opt R, R) (fderiv ℝ θ_opt R w, 0) +
        fderiv ℝ E_tilde (θ_opt R, R) (0, w) := by
    have hpair : (fderiv ℝ θ_opt R w, w) = (fderiv ℝ θ_opt R w, (0 : E)) + ((0 : Θ), w) := by
      simp
    rw [hpair, map_add]
  have hpart1 : fderiv ℝ E_tilde (θ_opt R, R) (fderiv ℝ θ_opt R w, 0) = 0 := by
    have h1 : HasFDerivAt (fun θ ↦ E_tilde (θ, R))
        ((fderiv ℝ E_tilde (θ_opt R, R)).comp (ContinuousLinearMap.inl ℝ Θ E)) (θ_opt R) :=
      HasFDerivAt.comp (f := fun θ ↦ (θ, R)) (θ_opt R) hdE.hasFDerivAt
        ((hasFDerivAt_id (θ_opt R)).prodMk (hasFDerivAt_const R (θ_opt R)))
    have h1' := congrArg (fun T : Θ →L[ℝ] ℝ ↦ T (fderiv ℝ θ_opt R w)) h1.fderiv
    change (fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R (ψ θ)))) (θ_opt R))
      (fderiv ℝ θ_opt R w) = _ at h1'
    rw [hstat, zero_apply] at h1'
    simpa using h1'.symm
  have hpart2 : fderiv ℝ E_tilde (θ_opt R, R) (0, w) =
      RCLike.re (inner ℂ (ψ (θ_opt R)) (fderiv ℝ H R w (ψ (θ_opt R)))) := by
    have h2 : HasFDerivAt (fun r ↦ E_tilde (θ_opt R, r))
        ((fderiv ℝ E_tilde (θ_opt R, R)).comp (ContinuousLinearMap.inr ℝ Θ E)) R :=
      HasFDerivAt.comp (f := fun r ↦ (θ_opt R, r)) R hdE.hasFDerivAt
        ((hasFDerivAt_const (θ_opt R) R).prodMk (hasFDerivAt_id R))
    have h2' := congrArg (fun T : E →L[ℝ] ℝ ↦ T w) h2.fderiv
    have hlin : fderiv ℝ (fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt R)) (H r (ψ (θ_opt R))))) R w =
        RCLike.re (inner ℂ (ψ (θ_opt R)) (fderiv ℝ H R w (ψ (θ_opt R)))) := by
      have hd1 : DifferentiableAt ℝ (fun r ↦ H r (ψ (θ_opt R))) R :=
        ((ContinuousLinearMap.apply ℂ ℋ (ψ (θ_opt R))).restrictScalars ℝ).differentiableAt.comp R hH
      have hd2 : DifferentiableAt ℝ (fun r ↦ inner ℂ (ψ (θ_opt R)) (H r (ψ (θ_opt R)))) R :=
        ((innerSL ℂ (ψ (θ_opt R))).restrictScalars ℝ).differentiableAt.comp R hd1
      have hre := congrArg (fun T : E →L[ℝ] ℝ ↦ T w)
        (Complex.reCLM.hasFDerivAt.comp R hd2.hasFDerivAt).fderiv
      have hinn := fderiv_inner_complex (differentiableAt_const (ψ (θ_opt R))) hd1 w
      have hHapply := fderiv_clm_apply_complex hH (differentiableAt_const (ψ (θ_opt R))) w
      simp only [fderiv_const_apply, zero_apply, inner_zero_left, zero_add,
        map_zero, add_zero] at hinn hHapply
      change fderiv ℝ (Complex.reCLM ∘ fun r ↦ inner ℂ (ψ (θ_opt R)) (H r (ψ (θ_opt R)))) R w = _
      rw [hre]
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hinn, hHapply,
        RCLike.re_to_complex]
    have h2'' : fderiv ℝ E_tilde (θ_opt R, R) (0, w) =
        fderiv ℝ (fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt R)) (H r (ψ (θ_opt R))))) R w := by
      simpa [E_tilde] using h2'.symm
    rw [h2'', hlin]
  change fderiv ℝ (fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt r)) (H r (ψ (θ_opt r))))) R w =
    _ at htotal
  rw [htotal]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, hsplit, hpart1, hpart2, zero_add]

/-- **Variational response equation (Section IV Eq. 20 / `eq:mit2`, `main.tex:370`)**:
on parameter space `Θ = EuclideanSpace ℝ (Fin M)`, differentiating the stationarity condition
`∂_{θ_b} E_tilde(θ_opt(R), R) = 0` along `w` yields
`∑_a (∂_w θ_opt_a(R₀)) · (∂_{θ_b} ∂_{θ_a} E_tilde(θ_opt(R₀), R₀)) =
  - ∂_{θ_b} Re ⟪ψ(θ), (∂_w H(R₀)) ψ(θ)⟫ |_{θ = θ_opt(R₀)}`. -/
theorem variational_response_equation {M : ℕ}
    {ψ : EuclideanSpace ℝ (Fin M) → ℋ} {H : E → ℋ →L[ℂ] ℋ}
    {θ_opt : E → EuclideanSpace ℝ (Fin M)} {R₀ : E}
    (hψ : ContDiffAt ℝ 2 ψ (θ_opt R₀)) (hH : ContDiffAt ℝ 2 H R₀)
    (hθ : DifferentiableAt ℝ θ_opt R₀)
    (hstat : ∀ᶠ R in 𝓝 R₀,
      fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R (ψ θ)))) (θ_opt R) = 0)
    (b : Fin M) (w : E) :
    ∑ a : Fin M,
        (fderiv ℝ θ_opt R₀ w a) *
          TauCeti.iteratedFDerivAlong ℝ
            [EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)]
            (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R₀ (ψ θ)))) (θ_opt R₀) =
      - fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (fderiv ℝ H R₀ w (ψ θ)))) (θ_opt R₀)
          (EuclideanSpace.single b (1 : ℝ)) := by
  let eb : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single b (1 : ℝ)
  let G : EuclideanSpace ℝ (Fin M) × E → ℝ := fun p ↦
    fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H p.2 (ψ θ)))) p.1 eb
  have hG_formula : ∀ p : EuclideanSpace ℝ (Fin M) × E, DifferentiableAt ℝ ψ p.1 →
      G p = Complex.re (inner ℂ (fderiv ℝ ψ p.1 eb) (H p.2 (ψ p.1))) +
        Complex.re (inner ℂ (ψ p.1) (H p.2 (fderiv ℝ ψ p.1 eb))) := by
    intro p hpψ
    have hdHψ : DifferentiableAt ℝ (fun θ ↦ H p.2 (ψ θ)) p.1 :=
      ((H p.2).restrictScalars ℝ).differentiableAt.comp p.1 hpψ
    have hdinn : DifferentiableAt ℝ (fun θ ↦ inner ℂ (ψ θ) (H p.2 (ψ θ))) p.1 :=
      ((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp p.1 (hpψ.prodMk hdHψ)
    have hre := congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ ↦ T eb)
      (Complex.reCLM.hasFDerivAt.comp p.1 hdinn.hasFDerivAt).fderiv
    have hinn := fderiv_inner_complex hpψ hdHψ eb
    have hA : fderiv ℝ (fun θ ↦ H p.2 (ψ θ)) p.1 eb = H p.2 (fderiv ℝ ψ p.1 eb) :=
      congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] ℋ ↦ T eb)
        (((H p.2).restrictScalars ℝ).hasFDerivAt.comp p.1 hpψ.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.reCLM ∘ fun θ ↦ inner ℂ (ψ θ) (H p.2 (ψ θ))) p.1 eb = _
    rw [hre]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hinn, hA, Complex.add_re]
  let G' : EuclideanSpace ℝ (Fin M) × E → ℝ := fun p ↦
    Complex.re (inner ℂ (fderiv ℝ ψ p.1 eb) (H p.2 (ψ p.1))) +
      Complex.re (inner ℂ (ψ p.1) (H p.2 (fderiv ℝ ψ p.1 eb)))
  have hG_eq : G =ᶠ[𝓝 (θ_opt R₀, R₀)] G' := by
    have hnear : ∀ᶠ p : EuclideanSpace ℝ (Fin M) × E in 𝓝 (θ_opt R₀, R₀),
        ContDiffAt ℝ 2 ψ p.1 :=
      (continuousAt_fst.eventually (hψ.eventually (by simp)))
    exact hnear.mono fun p hp ↦ hG_formula p (hp.differentiableAt two_ne_zero)
  have hdψ_eb : DifferentiableAt ℝ (fun θ ↦ fderiv ℝ ψ θ eb) (θ_opt R₀) :=
    ((ContinuousLinearMap.apply ℝ ℋ eb).contDiff.contDiffAt.comp (θ_opt R₀)
      (hψ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hdG' : DifferentiableAt ℝ G' (θ_opt R₀, R₀) := by
    have h1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ ψ p.1) (θ_opt R₀, R₀) :=
      DifferentiableAt.comp (f := Prod.fst) (θ_opt R₀, R₀)
        (hψ.differentiableAt two_ne_zero) differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ fderiv ℝ ψ p.1 eb)
        (θ_opt R₀, R₀) :=
      DifferentiableAt.comp (f := Prod.fst) (θ_opt R₀, R₀) hdψ_eb differentiableAt_fst
    have h3 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ H p.2) (θ_opt R₀, R₀) :=
      DifferentiableAt.comp (f := Prod.snd) (θ_opt R₀, R₀)
        (hH.differentiableAt two_ne_zero) differentiableAt_snd
    have hA1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ H p.2 (ψ p.1))
        (θ_opt R₀, R₀) :=
      ((clmApplyBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (h3.prodMk h1)
    have hA2 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ H p.2 (fderiv ℝ ψ p.1 eb))
        (θ_opt R₀, R₀) :=
      ((clmApplyBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (h3.prodMk h2)
    exact (Complex.reCLM.differentiableAt.comp _
      (((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (h2.prodMk hA1))).add
      (Complex.reCLM.differentiableAt.comp _
        (((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (h1.prodMk hA2)))
  have hdG : DifferentiableAt ℝ G (θ_opt R₀, R₀) := hdG'.congr_of_eventuallyEq hG_eq
  have hG_zero : (fun R ↦ G (θ_opt R, R)) =ᶠ[𝓝 R₀] fun _ ↦ (0 : ℝ) :=
    hstat.mono fun R hR ↦ by dsimp only [G]; rw [hR]; simp
  have h0 : fderiv ℝ (fun R ↦ G (θ_opt R, R)) R₀ w = 0 := by
    rw [hG_zero.fderiv_eq, fderiv_const_apply (0 : ℝ)]
    rfl
  have hpair_has : HasFDerivAt (fun R ↦ (θ_opt R, R))
      ((fderiv ℝ θ_opt R₀).prod (ContinuousLinearMap.id ℝ E)) R₀ :=
    hθ.hasFDerivAt.prodMk (hasFDerivAt_id R₀)
  have hchain := congrArg (fun T : E →L[ℝ] ℝ ↦ T w)
    (HasFDerivAt.comp (f := fun R ↦ (θ_opt R, R)) R₀ hdG.hasFDerivAt hpair_has).fderiv
  change fderiv ℝ (fun R ↦ G (θ_opt R, R)) R₀ w = _ at hchain
  rw [h0] at hchain
  have hsplit : (fderiv ℝ G (θ_opt R₀, R₀)) (fderiv ℝ θ_opt R₀ w, w) =
      fderiv ℝ G (θ_opt R₀, R₀) (fderiv ℝ θ_opt R₀ w, 0) +
        fderiv ℝ G (θ_opt R₀, R₀) (0, w) := by
    have hpair : (fderiv ℝ θ_opt R₀ w, w) =
        (fderiv ℝ θ_opt R₀ w, (0 : E)) + ((0 : EuclideanSpace ℝ (Fin M)), w) := by simp
    rw [hpair, map_add]
  have hpart1 : fderiv ℝ G (θ_opt R₀, R₀) (fderiv ℝ θ_opt R₀ w, 0) =
      ∑ a : Fin M, (fderiv ℝ θ_opt R₀ w a) *
        TauCeti.iteratedFDerivAlong ℝ
          [EuclideanSpace.single a (1 : ℝ), eb]
          (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R₀ (ψ θ)))) (θ_opt R₀) := by
    have hvec : fderiv ℝ θ_opt R₀ w =
        ∑ a : Fin M, (fderiv ℝ θ_opt R₀ w a) • EuclideanSpace.single a (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hslice : HasFDerivAt (fun θ ↦ G (θ, R₀))
        ((fderiv ℝ G (θ_opt R₀, R₀)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin M)) E)) (θ_opt R₀) :=
      HasFDerivAt.comp (f := fun θ ↦ (θ, R₀)) (θ_opt R₀) hdG.hasFDerivAt
        ((hasFDerivAt_id (θ_opt R₀)).prodMk (hasFDerivAt_const R₀ (θ_opt R₀)))
    have hslice_eq : fderiv ℝ G (θ_opt R₀, R₀) (fderiv ℝ θ_opt R₀ w, 0) =
        fderiv ℝ (fun θ ↦ G (θ, R₀)) (θ_opt R₀) (fderiv ℝ θ_opt R₀ w) := by
      simpa using (congrArg (fun T ↦ T (fderiv ℝ θ_opt R₀ w)) hslice.fderiv).symm
    conv_lhs => rw [hslice_eq, hvec, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    have h1 : (fun θ ↦ G (θ, R₀)) =
        TauCeti.iteratedFDerivAlong ℝ [eb] (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R₀ (ψ θ)))) := by
      funext θ; simp [G, TauCeti.iteratedFDerivAlong_cons_apply]
    rw [h1, TauCeti.iteratedFDerivAlong_cons_apply]
  have hpart2 : fderiv ℝ G (θ_opt R₀, R₀) (0, w) =
      fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (fderiv ℝ H R₀ w (ψ θ)))) (θ_opt R₀) eb := by
    have hslice : HasFDerivAt (fun R ↦ G (θ_opt R₀, R))
        ((fderiv ℝ G (θ_opt R₀, R₀)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M)) E)) R₀ :=
      HasFDerivAt.comp (f := fun R ↦ (θ_opt R₀, R)) R₀ hdG.hasFDerivAt
        ((hasFDerivAt_const (θ_opt R₀) R₀).prodMk (hasFDerivAt_id R₀))
    have hslice_eq : fderiv ℝ G (θ_opt R₀, R₀) (0, w) =
        fderiv ℝ (fun R ↦ G (θ_opt R₀, R)) R₀ w := by
      simpa using (congrArg (fun T ↦ T w) hslice.fderiv).symm
    rw [hslice_eq]
    have hG_R : (fun R ↦ G (θ_opt R₀, R)) = fun R ↦ G' (θ_opt R₀, R) :=
      funext fun R ↦ hG_formula (θ_opt R₀, R) (hψ.differentiableAt two_ne_zero)
    rw [hG_R]
    let u₀ : ℋ := ψ (θ_opt R₀)
    let u₁ : ℋ := fderiv ℝ ψ (θ_opt R₀) eb
    have hdH : DifferentiableAt ℝ H R₀ := hH.differentiableAt two_ne_zero
    have hlin_term : ∀ (x y : ℋ),
        fderiv ℝ (fun R ↦ Complex.re (inner ℂ x (H R y))) R₀ w =
          Complex.re (inner ℂ x (fderiv ℝ H R₀ w y)) := by
      intro x y
      have h1 : DifferentiableAt ℝ (fun R ↦ H R y) R₀ :=
        ((ContinuousLinearMap.apply ℂ ℋ y).restrictScalars ℝ).differentiableAt.comp R₀ hdH
      have h2 : DifferentiableAt ℝ (fun R ↦ inner ℂ x (H R y)) R₀ :=
        ((innerSL ℂ x).restrictScalars ℝ).differentiableAt.comp R₀ h1
      have hre := congrArg (fun T : E →L[ℝ] ℝ ↦ T w)
        (Complex.reCLM.hasFDerivAt.comp R₀ h2.hasFDerivAt).fderiv
      have hinn := fderiv_inner_complex (differentiableAt_const x) h1 w
      have hHy := fderiv_clm_apply_complex hdH (differentiableAt_const y) w
      simp only [fderiv_const_apply, zero_apply, inner_zero_left, zero_add,
        map_zero, add_zero] at hinn hHy
      change fderiv ℝ (Complex.reCLM ∘ fun R ↦ inner ℂ x (H R y)) R₀ w = _
      rw [hre]
      simp [hinn, hHy]
    have hdt1 : DifferentiableAt ℝ (fun R ↦ Complex.re (inner ℂ u₁ (H R u₀))) R₀ :=
      Complex.reCLM.differentiableAt.comp R₀
        (((innerSL ℂ u₁).restrictScalars ℝ).differentiableAt.comp R₀
          (((ContinuousLinearMap.apply ℂ ℋ u₀).restrictScalars ℝ).differentiableAt.comp R₀ hdH))
    have hdt2 : DifferentiableAt ℝ (fun R ↦ Complex.re (inner ℂ u₀ (H R u₁))) R₀ :=
      Complex.reCLM.differentiableAt.comp R₀
        (((innerSL ℂ u₀).restrictScalars ℝ).differentiableAt.comp R₀
          (((ContinuousLinearMap.apply ℂ ℋ u₁).restrictScalars ℝ).differentiableAt.comp R₀ hdH))
    have hadd_R := congrArg (fun T : E →L[ℝ] ℝ ↦ T w)
      (hdt1.hasFDerivAt.add hdt2.hasFDerivAt).fderiv
    change fderiv ℝ ((fun R ↦ Complex.re (inner ℂ u₁ (H R u₀))) +
        fun R ↦ Complex.re (inner ℂ u₀ (H R u₁))) R₀ w = _
    rw [hadd_R, add_apply, hlin_term u₁ u₀, hlin_term u₀ u₁]
    have hdψ0 := hψ.differentiableAt two_ne_zero
    have hdAψ : DifferentiableAt ℝ (fun θ ↦ fderiv ℝ H R₀ w (ψ θ)) (θ_opt R₀) :=
      ((fderiv ℝ H R₀ w).restrictScalars ℝ).differentiableAt.comp _ hdψ0
    have hdinnA : DifferentiableAt ℝ (fun θ ↦ inner ℂ (ψ θ) (fderiv ℝ H R₀ w (ψ θ))) (θ_opt R₀) :=
      ((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (hdψ0.prodMk hdAψ)
    have hreA := congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ ↦ T eb)
      (Complex.reCLM.hasFDerivAt.comp (θ_opt R₀) hdinnA.hasFDerivAt).fderiv
    have hinnA := fderiv_inner_complex hdψ0 hdAψ eb
    have hAeb : fderiv ℝ (fun θ ↦ fderiv ℝ H R₀ w (ψ θ)) (θ_opt R₀) eb =
        fderiv ℝ H R₀ w u₁ :=
      congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] ℋ ↦ T eb)
        (((fderiv ℝ H R₀ w).restrictScalars ℝ).hasFDerivAt.comp (θ_opt R₀) hdψ0.hasFDerivAt).fderiv
    symm
    change fderiv ℝ
      (Complex.reCLM ∘ fun θ ↦ inner ℂ (ψ θ) (fderiv ℝ H R₀ w (ψ θ))) (θ_opt R₀) eb = _
    rw [hreA]
    simp [hinnA, hAeb, u₀, u₁]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at hchain
  rw [hsplit, hpart1, hpart2] at hchain
  linarith

/-- **Analytic second-order variational energy derivative (Section IV Eq. 19 / `eq:mit1`,
`main.tex:364`)**: under stationarity of `θ_opt(R)` near `R₀`,
`∂_{w₁} ∂_{w₂} E_var(R₀) = ∑_a (∂_{w₁} θ_opt_a(R₀)) ∂_{θ_a} Re ⟪ψ(θ), (∂_{w₂} H(R₀)) ψ(θ)⟫ |_{θ =
  θ_opt(R₀)} + Re ⟪ψ(θ_opt(R₀)), (∂_{w₁} ∂_{w₂} H(R₀)) ψ(θ_opt(R₀))⟫`. -/
theorem variational_second_order_energy_deriv {M : ℕ}
    {ψ : EuclideanSpace ℝ (Fin M) → ℋ} {H : E → ℋ →L[ℂ] ℋ}
    {θ_opt : E → EuclideanSpace ℝ (Fin M)} {R₀ : E}
    (hψ : ContDiffAt ℝ 2 ψ (θ_opt R₀)) (hH : ContDiffAt ℝ 2 H R₀)
    (hθ : ContDiffAt ℝ 2 θ_opt R₀)
    (hstat : ∀ᶠ R in 𝓝 R₀,
      fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (H R (ψ θ)))) (θ_opt R) = 0)
    (w₁ w₂ : E) :
    TauCeti.iteratedFDerivAlong ℝ [w₁, w₂]
        (fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt r)) (H r (ψ (θ_opt r))))) R₀ =
      (∑ a : Fin M,
          (fderiv ℝ θ_opt R₀ w₁ a) *
            fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (fderiv ℝ H R₀ w₂ (ψ θ)))) (θ_opt R₀)
              (EuclideanSpace.single a (1 : ℝ))) +
        RCLike.re (inner ℂ (ψ (θ_opt R₀))
          (TauCeti.iteratedFDerivAlong ℝ [w₁, w₂] H R₀ (ψ (θ_opt R₀)))) := by
  have hfirst : (fun r ↦ fderiv ℝ
        (fun s ↦ RCLike.re (inner ℂ (ψ (θ_opt s)) (H s (ψ (θ_opt s))))) r w₂) =ᶠ[𝓝 R₀]
      fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt r)) (fderiv ℝ H r w₂ (ψ (θ_opt r)))) := by
    have hψ_near : ∀ᶠ r in 𝓝 R₀, ContDiffAt ℝ 2 ψ (θ_opt r) :=
      hθ.continuousAt.eventually (hψ.eventually (by simp))
    filter_upwards [hstat, hψ_near, hH.eventually (by simp), hθ.eventually (by simp)] with
      r hrstat hrψ hrH hrθ
    exact variational_first_order_energy_deriv (hrψ.differentiableAt two_ne_zero)
      (hrH.differentiableAt two_ne_zero) (hrθ.differentiableAt two_ne_zero) hrstat w₂
  rw [TauCeti.iteratedFDerivAlong_cons_apply]
  have h1 : TauCeti.iteratedFDerivAlong ℝ [w₂]
        (fun s ↦ RCLike.re (inner ℂ (ψ (θ_opt s)) (H s (ψ (θ_opt s))))) =
      fun r ↦ fderiv ℝ (fun s ↦ RCLike.re (inner ℂ (ψ (θ_opt s)) (H s (ψ (θ_opt s))))) r w₂ := by
    funext r; simp [TauCeti.iteratedFDerivAlong_cons_apply]
  rw [h1, hfirst.fderiv_eq]
  let F : EuclideanSpace ℝ (Fin M) × E → ℝ := fun p ↦
    RCLike.re (inner ℂ (ψ p.1) (fderiv ℝ H p.2 w₂ (ψ p.1)))
  have hdH2 : DifferentiableAt ℝ (fun r ↦ fderiv ℝ H r w₂) R₀ :=
    ((ContinuousLinearMap.apply ℝ (ℋ →L[ℂ] ℋ) w₂).contDiff.contDiffAt.comp R₀
      (hH.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hdF : DifferentiableAt ℝ F (θ_opt R₀, R₀) := by
    have h1' : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ ψ p.1) (θ_opt R₀, R₀) :=
      DifferentiableAt.comp (f := Prod.fst) (θ_opt R₀, R₀)
        (hψ.differentiableAt two_ne_zero) differentiableAt_fst
    have h2' : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ fderiv ℝ H p.2 w₂)
        (θ_opt R₀, R₀) :=
      DifferentiableAt.comp (f := Prod.snd) (θ_opt R₀, R₀) hdH2 differentiableAt_snd
    have h3' : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin M) × E ↦ fderiv ℝ H p.2 w₂ (ψ p.1))
        (θ_opt R₀, R₀) :=
      ((clmApplyBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (h2'.prodMk h1')
    exact Complex.reCLM.differentiableAt.comp _
      (((innerBilinE (ℋ := ℋ)).isBoundedBilinearMap.differentiableAt _).comp _ (h1'.prodMk h3'))
  have hdθ : DifferentiableAt ℝ θ_opt R₀ := hθ.differentiableAt two_ne_zero
  have hpair_has : HasFDerivAt (fun r ↦ (θ_opt r, r))
      ((fderiv ℝ θ_opt R₀).prod (ContinuousLinearMap.id ℝ E)) R₀ :=
    hdθ.hasFDerivAt.prodMk (hasFDerivAt_id R₀)
  have hchain := congrArg (fun T : E →L[ℝ] ℝ ↦ T w₁)
    (HasFDerivAt.comp (f := fun r ↦ (θ_opt r, r)) R₀ hdF.hasFDerivAt hpair_has).fderiv
  have hsplit : (fderiv ℝ F (θ_opt R₀, R₀)) (fderiv ℝ θ_opt R₀ w₁, w₁) =
      fderiv ℝ F (θ_opt R₀, R₀) (fderiv ℝ θ_opt R₀ w₁, 0) +
        fderiv ℝ F (θ_opt R₀, R₀) (0, w₁) := by
    have hpair : (fderiv ℝ θ_opt R₀ w₁, w₁) =
        (fderiv ℝ θ_opt R₀ w₁, (0 : E)) + ((0 : EuclideanSpace ℝ (Fin M)), w₁) := by simp
    rw [hpair, map_add]
  have hpart1 : fderiv ℝ F (θ_opt R₀, R₀) (fderiv ℝ θ_opt R₀ w₁, 0) =
      ∑ a : Fin M, (fderiv ℝ θ_opt R₀ w₁ a) *
        fderiv ℝ (fun θ ↦ RCLike.re (inner ℂ (ψ θ) (fderiv ℝ H R₀ w₂ (ψ θ)))) (θ_opt R₀)
          (EuclideanSpace.single a (1 : ℝ)) := by
    have hslice : HasFDerivAt (fun θ ↦ F (θ, R₀))
        ((fderiv ℝ F (θ_opt R₀, R₀)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin M)) E)) (θ_opt R₀) :=
      HasFDerivAt.comp (f := fun θ ↦ (θ, R₀)) (θ_opt R₀) hdF.hasFDerivAt
        ((hasFDerivAt_id (θ_opt R₀)).prodMk (hasFDerivAt_const R₀ (θ_opt R₀)))
    have hslice_eq : fderiv ℝ F (θ_opt R₀, R₀) (fderiv ℝ θ_opt R₀ w₁, 0) =
        fderiv ℝ (fun θ ↦ F (θ, R₀)) (θ_opt R₀) (fderiv ℝ θ_opt R₀ w₁) := by
      simpa using (congrArg (fun T ↦ T (fderiv ℝ θ_opt R₀ w₁)) hslice.fderiv).symm
    have hvec : fderiv ℝ θ_opt R₀ w₁ =
        ∑ a : Fin M, (fderiv ℝ θ_opt R₀ w₁ a) • EuclideanSpace.single a (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hslice_eq, hvec, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hpart2 : fderiv ℝ F (θ_opt R₀, R₀) (0, w₁) =
      RCLike.re (inner ℂ (ψ (θ_opt R₀))
        (TauCeti.iteratedFDerivAlong ℝ [w₁, w₂] H R₀ (ψ (θ_opt R₀)))) := by
    have hslice : HasFDerivAt (fun r ↦ F (θ_opt R₀, r))
        ((fderiv ℝ F (θ_opt R₀, R₀)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M)) E)) R₀ :=
      HasFDerivAt.comp (f := fun r ↦ (θ_opt R₀, r)) R₀ hdF.hasFDerivAt
        ((hasFDerivAt_const (θ_opt R₀) R₀).prodMk (hasFDerivAt_id R₀))
    have hslice_eq : fderiv ℝ F (θ_opt R₀, R₀) (0, w₁) =
        fderiv ℝ (fun r ↦ F (θ_opt R₀, r)) R₀ w₁ := by
      simpa using (congrArg (fun T ↦ T w₁) hslice.fderiv).symm
    rw [hslice_eq]
    let u₀ : ℋ := ψ (θ_opt R₀)
    have h1' : DifferentiableAt ℝ (fun r ↦ fderiv ℝ H r w₂ u₀) R₀ :=
      ((ContinuousLinearMap.apply ℂ ℋ u₀).restrictScalars ℝ).differentiableAt.comp R₀ hdH2
    have h2' : DifferentiableAt ℝ (fun r ↦ inner ℂ u₀ (fderiv ℝ H r w₂ u₀)) R₀ :=
      ((innerSL ℂ u₀).restrictScalars ℝ).differentiableAt.comp R₀ h1'
    have hre := congrArg (fun T : E →L[ℝ] ℝ ↦ T w₁)
      (Complex.reCLM.hasFDerivAt.comp R₀ h2'.hasFDerivAt).fderiv
    have hinn := fderiv_inner_complex (differentiableAt_const u₀) h1' w₁
    have hHu := fderiv_clm_apply_complex hdH2 (differentiableAt_const u₀) w₁
    simp only [fderiv_const_apply, zero_apply, inner_zero_left, zero_add,
      map_zero, add_zero] at hinn hHu
    have hH12 : fderiv ℝ (fun r ↦ fderiv ℝ H r w₂) R₀ w₁ =
        TauCeti.iteratedFDerivAlong ℝ [w₁, w₂] H R₀ := by
      have heq : (fun r ↦ fderiv ℝ H r w₂) = TauCeti.iteratedFDerivAlong ℝ [w₂] H := by
        funext r; simp [TauCeti.iteratedFDerivAlong_cons_apply]
      rw [heq, TauCeti.iteratedFDerivAlong_cons_apply]
    change fderiv ℝ (Complex.reCLM ∘ fun r ↦ inner ℂ u₀ (fderiv ℝ H r w₂ u₀)) R₀ w₁ = _
    rw [hre]
    simp [hinn, hHu, hH12, u₀]
  change fderiv ℝ (fun r ↦ RCLike.re (inner ℂ (ψ (θ_opt r)) (fderiv ℝ H r w₂ (ψ (θ_opt r))))) R₀ w₁
    = _ at hchain
  rw [hchain]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, hsplit, hpart1, hpart2]

end VariationalResponseEquations

section SmoothEigenstateExistence

variable {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [FiniteDimensional ℂ ℋ]

/-- **Perturbation-theoretic existence of smooth simple eigenstates**:
for any `C^n` (`n ≥ 1`) family of self-adjoint operators `H : E → ℋ →L[ℂ] ℋ` on a
finite-dimensional complex Hilbert space `ℋ` with a simple eigenstate `(v₀, lam₀)` at `R₀`,
there exist locally `C^n` functions `v : E → ℋ` and `lam : E → ℝ` near `R₀` such that:
1. `v R₀ = v₀` and `lam R₀ = lam₀`,
2. `IsEigenstateAt (H R) (v R) (lam R)` for all `R` near `R₀`, and
3. `v` satisfies the canonical real-overlap gauge `Complex.im (inner ℂ v₀ (v R)) = 0` and
   `0 < Complex.re (inner ℂ v₀ (v R))` near `R₀`. -/
theorem exists_contDiffAt_simple_eigenstate {H : E → ℋ →L[ℂ] ℋ} {R₀ : E} {v₀ : ℋ} {lam₀ : ℝ}
    {n : ℕ} (hn : n ≠ 0) (hH : ContDiffAt ℝ n H R₀)
    (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R))
    (hsimple : IsSimpleEigenvalueAt (H R₀) v₀ lam₀) :
    ∃ (v : E → ℋ) (lam : E → ℝ),
      ContDiffAt ℝ n v R₀ ∧ ContDiffAt ℝ n lam R₀ ∧
      v R₀ = v₀ ∧ lam R₀ = lam₀ ∧
      (∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (v R) (lam R)) ∧
      (∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ v₀ (v R)) = 0 ∧ 0 < Complex.re (inner ℂ v₀ (v R))) := by
  let K : Submodule ℂ ℋ := (Submodule.span ℂ {v₀})ᗮ
  let PK : ℋ →L[ℂ] K := K.orthogonalProjectionOnto
  let inclK : K →L[ℝ] ℋ := K.subtypeL.restrictScalars ℝ
  let PKR : ℋ →L[ℝ] K := PK.restrictScalars ℝ
  let G : E × (K × ℝ) → K × ℝ := fun p ↦
    let v : ℋ := v₀ + (p.2.1 : ℋ)
    let res : ℋ := H p.1 v - (p.2.2 : ℂ) • v
    (PK res, Complex.re (inner ℂ v₀ res))
  have hG_cd : ContDiffAt ℝ n G (R₀, (0, lam₀)) := by
    have hv : ContDiffAt ℝ n (fun p : E × (K × ℝ) ↦ v₀ + inclK p.2.1) (R₀, (0, lam₀)) :=
      contDiffAt_const.add (inclK.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd))
    have hH1 : ContDiffAt ℝ n (fun p : E × (K × ℝ) ↦ H p.1) (R₀, (0, lam₀)) :=
      hH.comp _ contDiffAt_fst
    have hHv : ContDiffAt ℝ n (fun p : E × (K × ℝ) ↦ H p.1 (v₀ + inclK p.2.1)) (R₀, (0, lam₀)) :=
      contDiffAt_clm_apply_complex hH1 hv
    have hlv : ContDiffAt ℝ n (fun p : E × (K × ℝ) ↦ (p.2.2 : ℂ) • (v₀ + inclK p.2.1))
        (R₀, (0, lam₀)) :=
      (realSmulBilinE (ℋ := ℋ)).isBoundedBilinearMap.contDiff.contDiffAt.comp _
        ((contDiffAt_snd.comp _ contDiffAt_snd).prodMk hv)
    have hres : ContDiffAt ℝ n
        (fun p : E × (K × ℝ) ↦ H p.1 (v₀ + inclK p.2.1) - (p.2.2 : ℂ) • (v₀ + inclK p.2.1))
        (R₀, (0, lam₀)) := hHv.sub hlv
    have h1 : ContDiffAt ℝ n
        (fun p : E × (K × ℝ) ↦ PK (H p.1 (v₀ + inclK p.2.1) - (p.2.2 : ℂ) • (v₀ + inclK p.2.1)))
        (R₀, (0, lam₀)) := PKR.contDiff.contDiffAt.comp _ hres
    have h2 : ContDiffAt ℝ n
        (fun p : E × (K × ℝ) ↦ Complex.re
          (inner ℂ v₀ (H p.1 (v₀ + inclK p.2.1) - (p.2.2 : ℂ) • (v₀ + inclK p.2.1))))
        (R₀, (0, lam₀)) :=
      Complex.reCLM.contDiff.contDiffAt.comp _
        (((innerSL ℂ v₀).restrictScalars ℝ).contDiff.contDiffAt.comp _ hres)
    exact h1.prodMk h2
  have hG0 : G (R₀, (0, lam₀)) = (0, 0) := by
    simp only [G, ZeroMemClass.coe_zero, add_zero, hsimple.isEigenstateAt.apply_eq, sub_self,
      map_zero, inner_zero_right, Complex.zero_re]
  -- Compute the partial derivative of `G` with respect to `(w, lam)` at `(R₀, (0, lam₀))`.
  let A₀ : ℋ →L[ℂ] ℋ := H R₀ - (lam₀ : ℂ) • ContinuousLinearMap.id ℂ ℋ
  let T : K →L[ℝ] K := PKR.comp ((A₀.restrictScalars ℝ).comp inclK)
  let D₂ : (K × ℝ) →L[ℝ] (K × ℝ) := T.prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have hslice_has : HasFDerivAt (fun q : K × ℝ ↦ G (R₀, q)) D₂ (0, lam₀) := by
    have hA₀v₀ : A₀ v₀ = 0 := by
      simp [A₀, hsimple.isEigenstateAt.apply_eq]
    have hPKv₀ : PK v₀ = 0 := by
      have hv₀_mem : v₀ ∈ Submodule.span ℂ {v₀} := Submodule.subset_span (Set.mem_singleton v₀)
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact Submodule.le_orthogonal_orthogonal _ hv₀_mem
    have hres_eq : ∀ q : K × ℝ,
        H R₀ (v₀ + (q.1 : ℋ)) - (q.2 : ℂ) • (v₀ + (q.1 : ℋ)) =
          A₀ (q.1 : ℋ) - ((q.2 - lam₀ : ℝ) : ℂ) • v₀ - ((q.2 - lam₀ : ℝ) : ℂ) • (q.1 : ℋ) := by
      intro q
      simp only [A₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
        hsimple.isEigenstateAt.apply_eq, smul_add, Complex.ofReal_sub, sub_smul]
      abel
    have hcross_has : HasFDerivAt (fun q : K × ℝ ↦ ((q.2 - lam₀ : ℝ) : ℂ) • (q.1 : ℋ))
        (0 : (K × ℝ) →L[ℝ] ℋ) (0, lam₀) := by
      have h1 : HasFDerivAt (fun q : K × ℝ ↦ q.2 - lam₀) (ContinuousLinearMap.snd ℝ K ℝ)
          (0, lam₀) := by
        rw [← sub_zero (ContinuousLinearMap.snd ℝ K ℝ)]
        exact (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : K), lam₀))).sub
          (hasFDerivAt_const lam₀ ((0 : K), lam₀))
      have h2 : HasFDerivAt (fun q : K × ℝ ↦ (q.1 : ℋ)) (inclK.comp (ContinuousLinearMap.fst ℝ K ℝ))
          (0, lam₀) := inclK.hasFDerivAt.comp _ hasFDerivAt_fst
      have h := HasFDerivAt.comp (f := fun q : K × ℝ ↦ (q.2 - lam₀, (q.1 : ℋ))) (0, lam₀)
        ((realSmulBilinE (ℋ := ℋ)).isBoundedBilinearMap.hasFDerivAt _) (h1.prodMk h2)
      have hEq : (realSmulBilinE (ℋ := ℋ)).isBoundedBilinearMap.deriv
            ((lam₀ - lam₀ : ℝ), ((0 : K) : ℋ)) ∘L
          (ContinuousLinearMap.snd ℝ K ℝ).prod (inclK.comp (ContinuousLinearMap.fst ℝ K ℝ)) =
          (0 : (K × ℝ) →L[ℝ] ℋ) := by
        apply ContinuousLinearMap.ext
        rintro ⟨dw, dlam⟩
        simp [realSmulBilinE]
      rw [hEq] at h
      exact h
    have hres_has : HasFDerivAt (fun q : K × ℝ ↦ H R₀ (v₀ + (q.1 : ℋ)) - (q.2 : ℂ) • (v₀ +
      (q.1 : ℋ)))
        (((A₀.restrictScalars ℝ).comp (inclK.comp (ContinuousLinearMap.fst ℝ K ℝ))) -
          ((ContinuousLinearMap.snd ℝ K ℝ).smulRight v₀)) (0, lam₀) := by
      have hlin1 : HasFDerivAt (fun q : K × ℝ ↦ A₀ (q.1 : ℋ))
          ((A₀.restrictScalars ℝ).comp (inclK.comp (ContinuousLinearMap.fst ℝ K ℝ))) (0, lam₀) :=
        (A₀.restrictScalars ℝ).hasFDerivAt.comp _ (inclK.hasFDerivAt.comp _ hasFDerivAt_fst)
      have hlin2 : HasFDerivAt (fun q : K × ℝ ↦ ((q.2 - lam₀ : ℝ) : ℂ) • v₀)
          ((ContinuousLinearMap.snd ℝ K ℝ).smulRight v₀) (0, lam₀) := by
        have h : (fun q : K × ℝ ↦ ((q.2 - lam₀ : ℝ) : ℂ) • v₀) =
            fun q ↦ (q.2 - lam₀) • v₀ := funext fun q ↦ Complex.coe_smul (q.2 - lam₀) v₀
        rw [h]
        have hsub : HasFDerivAt (fun q : K × ℝ ↦ q.2 - lam₀)
            (ContinuousLinearMap.snd ℝ K ℝ) (0, lam₀) := by
          rw [← sub_zero (ContinuousLinearMap.snd ℝ K ℝ)]
          exact (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : K), lam₀))).sub
            (hasFDerivAt_const lam₀ ((0 : K), lam₀))
        exact (((ContinuousLinearMap.id ℝ ℝ).smulRight v₀).hasFDerivAt.comp _ hsub)
      have htot := (hlin1.sub hlin2).sub hcross_has
      simp only [sub_zero] at htot
      exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall hres_eq)
    have hG1 : HasFDerivAt (fun q : K × ℝ ↦ (G (R₀, q)).1)
        (T.comp (ContinuousLinearMap.fst ℝ K ℝ)) (0, lam₀) := by
      have h := PKR.hasFDerivAt.comp (0, lam₀) hres_has
      have hEq : PKR.comp
          (((A₀.restrictScalars ℝ).comp (inclK.comp (ContinuousLinearMap.fst ℝ K ℝ))) -
            ((ContinuousLinearMap.snd ℝ K ℝ).smulRight v₀)) =
          T.comp (ContinuousLinearMap.fst ℝ K ℝ) := by
        apply ContinuousLinearMap.ext
        rintro ⟨dw, dlam⟩
        simp [T, PKR, inclK, hPKv₀]
      rw [hEq] at h
      exact h
    have hG2 : HasFDerivAt (fun q : K × ℝ ↦ (G (R₀, q)).2)
        ((-ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ K ℝ)) (0, lam₀) := by
      let Lre : ℋ →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v₀).restrictScalars ℝ)
      have h := Lre.hasFDerivAt.comp (0, lam₀) hres_has
      have hEq : Lre.comp
          (((A₀.restrictScalars ℝ).comp (inclK.comp (ContinuousLinearMap.fst ℝ K ℝ))) -
            ((ContinuousLinearMap.snd ℝ K ℝ).smulRight v₀)) =
          (-ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ K ℝ) := by
        apply ContinuousLinearMap.ext
        rintro ⟨dw, dlam⟩
        have hsymm : (H R₀ : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hsa.self_of_nhds.isSymmetric
        have hA₀_orth : inner ℂ v₀ (A₀ (dw : ℋ)) = 0 := by
          simp only [A₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
            inner_smul_right]
          have hmove : inner ℂ (H R₀ v₀) (dw : ℋ) = inner ℂ v₀ (H R₀ (dw : ℋ)) :=
            hsymm v₀ (dw : ℋ)
          rw [← hmove, hsimple.isEigenstateAt.apply_eq, inner_smul_left, Complex.conj_ofReal,
            sub_self]
        have hv₀1 : inner ℂ v₀ v₀ = 1 := hsimple.isEigenstateAt.inner_self_eq_one
        change Complex.re (inner ℂ v₀ (A₀ (dw : ℋ) - dlam • v₀)) = -dlam
        rw [inner_sub_right, hA₀_orth, zero_sub, Complex.neg_re, ← Complex.coe_smul,
          inner_smul_right, hv₀1, mul_one, Complex.ofReal_re]
      rw [hEq] at h
      exact h
    exact hG1.prodMk hG2
  have hfderiv_inr : fderiv ℝ G (R₀, (0, lam₀)) ∘L ContinuousLinearMap.inr ℝ E (K × ℝ) = D₂ := by
    have hcomp : HasFDerivAt (fun q : K × ℝ ↦ G (R₀, q))
        (fderiv ℝ G (R₀, (0, lam₀)) ∘L ContinuousLinearMap.inr ℝ E (K × ℝ)) (0, lam₀) :=
      (hG_cd.differentiableAt (by exact_mod_cast hn)).hasFDerivAt.comp (0, lam₀)
        ((hasFDerivAt_const R₀ _).prodMk (hasFDerivAt_id _))
    exact hcomp.unique hslice_has
  -- Show `D₂` is invertible by proving `T : K →L[ℝ] K` is injective on finite-dimensional `K`.
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_orth : inner ℂ v₀ (w : ℋ) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    have hA₀w_mem : A₀ (w : ℋ) ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hsymm : (H R₀ : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hsa.self_of_nhds.isSymmetric
      simp only [A₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
        inner_smul_right]
      have hmove : inner ℂ (H R₀ v₀) (w : ℋ) = inner ℂ v₀ (H R₀ (w : ℋ)) := hsymm v₀ (w : ℋ)
      rw [← hmove, hsimple.isEigenstateAt.apply_eq, inner_smul_left, Complex.conj_ofReal,
        hw_orth, mul_zero, sub_self]
    have hPK_eq : PK (A₀ (w : ℋ)) = ⟨A₀ (w : ℋ), hA₀w_mem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A₀ (w : ℋ), hA₀w_mem⟩
    have hA₀w_zero : A₀ (w : ℋ) = 0 := by
      have hsub : (⟨A₀ (w : ℋ), hA₀w_mem⟩ : K) = 0 := by
        rw [← hPK_eq]; exact hw
      exact congrArg Subtype.val hsub
    have hHw : H R₀ (w : ℋ) = (lam₀ : ℂ) • (w : ℋ) := by
      simpa [A₀, sub_eq_zero] using hA₀w_zero
    exact Subtype.ext (hsimple.eq_zero_of_eigen_of_inner_zero hHw hw_orth)
  have : FiniteDimensional ℝ ℋ := Module.Finite.trans ℂ ℋ
  have : FiniteDimensional ℝ K :=
    Module.Finite.of_injective inclK.toLinearMap Subtype.val_injective
  have hT_bij : Function.Bijective T :=
    ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  let eT : K ≃L[ℝ] K :=
    (LinearEquiv.ofBijective T.toLinearMap hT_bij).toContinuousLinearEquiv
  let eD₂ : (K × ℝ) ≃L[ℝ] (K × ℝ) := eT.prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hD₂_inv : (fderiv ℝ G (R₀, (0,
    lam₀)) ∘L ContinuousLinearMap.inr ℝ E (K × ℝ)).IsInvertible := by
    rw [hfderiv_inr]
    refine ⟨eD₂, ?_⟩
    ext ⟨w, r⟩ <;> rfl
  -- Apply the `ContDiffAt` Implicit Function Theorem.
  have hn_cast : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  let impl : E → K × ℝ := hG_cd.implicitFunction hn_cast hD₂_inv
  have himpl_cd : ContDiffAt ℝ n impl R₀ := hG_cd.contDiffAt_implicitFunction hn_cast hD₂_inv
  have himpl_0 : impl R₀ = (0, lam₀) := hG_cd.implicitFunction_apply_self hn_cast hD₂_inv
  have himpl_eq : ∀ᶠ R in 𝓝 R₀, G (R, impl R) = (0, 0) := by
    filter_upwards [hG_cd.eventually_apply_implicitFunction hn_cast hD₂_inv] with R hR
    rw [hR, hG0]
  -- Extract the unnormalized vector `u R = v₀ + (impl R).1` and normalize it.
  let u : E → ℋ := fun R ↦ v₀ + ((impl R).1 : ℋ)
  let lam : E → ℝ := fun R ↦ (impl R).2
  let v : E → ℋ := fun R ↦ ‖u R‖⁻¹ • u R
  have hu_cd : ContDiffAt ℝ n u R₀ :=
    contDiffAt_const.add (inclK.contDiff.contDiffAt.comp R₀ (contDiffAt_fst.comp R₀ himpl_cd))
  have hlam_cd : ContDiffAt ℝ n lam R₀ := contDiffAt_snd.comp R₀ himpl_cd
  have hu0 : u R₀ = v₀ := by simp [u, himpl_0]
  have hu0_ne : u R₀ ≠ 0 := by
    rw [hu0]; exact norm_ne_zero_iff.mp (by rw [hsimple.isEigenstateAt.norm_eq_one]; norm_num)
  have hnorm_cd : ContDiffAt ℝ n (fun R ↦ ‖u R‖) R₀ := by
    have hnorm_sq : ContDiffAt ℝ n (fun R ↦ Complex.re (inner ℂ (u R) (u R))) R₀ :=
      Complex.reCLM.contDiff.contDiffAt.comp R₀ (contDiffAt_inner_complex hu_cd hu_cd)
    have hpos : Complex.re (inner ℂ (u R₀) (u R₀)) ≠ 0 := by
      rw [hu0, hsimple.isEigenstateAt.inner_self_eq_one, Complex.one_re]; norm_num
    have hsqrt : ContDiffAt ℝ n (fun R ↦ Real.sqrt (Complex.re (inner ℂ (u R) (u R)))) R₀ :=
      (ContDiffAt.sqrt contDiffAt_id hpos).comp R₀ hnorm_sq
    refine hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun R ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]
    change ‖u R‖ = Real.sqrt (Complex.re ((‖u R‖ : ℂ) ^ 2))
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  have hv_cd : ContDiffAt ℝ n v R₀ := by
    have hinv : ContDiffAt ℝ n (fun R ↦ ‖u R‖⁻¹) R₀ :=
      hnorm_cd.inv (norm_ne_zero_iff.mpr hu0_ne)
    exact hinv.smul hu_cd
  have hv0 : v R₀ = v₀ := by
    simp [v, hu0, hsimple.isEigenstateAt.norm_eq_one]
  have hlam0 : lam R₀ = lam₀ := by simp [lam, himpl_0]
  have hu_ne_near : ∀ᶠ R in 𝓝 R₀, u R ≠ 0 :=
    (hu_cd.continuousAt.eventually_ne hu0_ne)
  have heig_near : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (v R) (lam R) := by
    filter_upwards [hsa, himpl_eq, hu_ne_near] with R hRsa hGR huRne
    have hPK0 : PK (H R (u R) - (lam R : ℂ) • u R) = 0 := congrArg Prod.fst hGR
    have hre0 : Complex.re (inner ℂ v₀ (H R (u R) - (lam R : ℂ) • u R)) = 0 :=
      congrArg Prod.snd hGR
    set z : ℋ := H R (u R) - (lam R : ℂ) • u R
    have hz_mem : z ∈ Submodule.span ℂ {v₀} := by
      have hzK : z ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hPK0
      have hKK : Kᗮ = Submodule.span ℂ {v₀} :=
        Submodule.orthogonal_orthogonal (Submodule.span ℂ {v₀})
      rwa [hKK] at hzK
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz_mem
    have hc_eq : c = inner ℂ v₀ z := by
      rw [← hc, inner_smul_right, hsimple.isEigenstateAt.inner_self_eq_one, mul_one]
    have hre_c : Complex.re c = 0 := by rw [hc_eq]; exact hre0
    have hw_orth : inner ℂ ((impl R).1 : ℋ) v₀ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (impl R).1.2
    have huz : inner ℂ (u R) z = c := by
      rw [← hc, inner_smul_right]
      simp only [u, inner_add_left, hsimple.isEigenstateAt.inner_self_eq_one, hw_orth, add_zero,
        mul_one]
    have hz_sa : IsSelfAdjoint (H R - (lam R : ℂ) • ContinuousLinearMap.id ℂ ℋ) := by
      refine hRsa.sub ((ContinuousLinearMap.isSelfAdjoint_iff').mpr ?_)
      rw [map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_id]
    have him_c : Complex.im c = 0 := by
      rw [← huz]
      exact im_inner_selfAdjoint_apply_self hz_sa (u R)
    have hc0 : c = 0 := Complex.ext hre_c him_c
    have hz0 : z = 0 := by rw [← hc, hc0, zero_smul]
    have hHu : H R (u R) = (lam R : ℂ) • u R := sub_eq_zero.mp hz0
    rw [isEigenstateAt_iff]
    refine ⟨?_, ?_⟩
    · simp only [v, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr huRne)
    · dsimp only [v]
      rw [← Complex.coe_smul, map_smul, hHu, smul_comm]
  have hgauge_near : ∀ᶠ R in 𝓝 R₀,
      Complex.im (inner ℂ v₀ (v R)) = 0 ∧ 0 < Complex.re (inner ℂ v₀ (v R)) := by
    filter_upwards [hu_ne_near] with R huRne
    have hw_orth : inner ℂ v₀ ((impl R).1 : ℋ) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (impl R).1.2
    have huv : inner ℂ v₀ (v R) = (‖u R‖⁻¹ : ℝ) := by
      dsimp only [v, u]
      rw [← Complex.coe_smul, inner_smul_right, inner_add_right,
        hsimple.isEigenstateAt.inner_self_eq_one, hw_orth, add_zero, mul_one]
    rw [huv, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, inv_pos.mpr (norm_pos_iff.mpr huRne)⟩
  exact ⟨v, lam, hv_cd, hlam_cd, hv0, hlam0, heig_near, hgauge_near⟩

end SmoothEigenstateExistence

end Papers.arxiv_2207_11274
