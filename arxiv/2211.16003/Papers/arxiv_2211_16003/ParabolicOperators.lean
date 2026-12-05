module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.Defs
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.OfNorm

/-!
# Spatial-Temporal Differential Operators, Rayleigh Eigenvalues, and Quartic Penalization

Establishes algebraic, spectral, regularity, and local-extremum properties for the spatial and
temporal differential operators appearing in the normalized parabolic double phase equation on
$\Omega_T = \Omega \times (0, T) \subset \mathbb{R}^N \times \mathbb{R}$, formalized under
standard Lean axioms:
* Negation symmetries for spatial slices, time slices, spatial gradients, spatial Hessians,
  spatial Laplacians, normalized spatial $\infty$-Laplacians, time derivatives, and the parabolic
  double phase operator.
* Rayleigh-quotient bounds and orthonormal trace decompositions connecting
  `TauCeti.PDE.symmMinEigenvalue`, `spaceHessian`, `spaceLaplacian`, and
  `spaceNormalizedInfLaplacian`.
* Joint space-time continuity of `spaceGrad`, `timeDeriv`, `spaceHessian`, and `spaceLaplacian` on
  open subsets of $\mathbb{R}^N \times \mathbb{R}$.
* Smoothness, explicit gradient, vanishing Hessian at the center, and local-maximum semijet bounds
  for the quartic spatial penalization $w \mapsto c \|w - y_0\|^4$.

## Main declarations

* `Papers.arxiv_2211_16003.spaceSlice_neg`, `timeSlice_neg`, `spaceGrad_neg`,
  `spaceHessian_neg`, `spaceLaplacian_neg`, `spaceNormalizedInfLaplacian_neg`, `timeDeriv_neg`,
  `parabolicDoublePhaseRHS_neg`: negation symmetries of parabolic operators.
* `Papers.arxiv_2211_16003.spaceLaplacian_eq_sum_stdOrthonormalBasis`,
  `spaceLaplacian_eq_zero_of_spaceHessian_eq_zero`,
  `symmMinEigenvalue_add_spaceLaplacian_le_of_nonpos`,
  `symmMinEigenvalue_add_spaceLaplacian_le_of_grad_ne_zero`: Rayleigh quotient and trace
  inequalities.
* `Papers.arxiv_2211_16003.continuousOn_spaceGrad`, `continuousOn_timeDeriv`,
  `continuousOn_spaceHessian`, `continuousOn_spaceLaplacian`: joint space-time continuity of
  parabolic differential operators.
* `Papers.arxiv_2211_16003.contDiff_quarticNorm`, `gradient_quarticNorm`,
  `gradient_const_mul_quarticNorm_sub`, `hessianOperator_const_mul_quarticNorm_sub_self`,
  `gradient_and_hessianOperator_of_isLocalMax`: quartic penalization calculus and local-maximum
  first- and second-order optimality conditions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Section 4:
*  (`main.tex:507-520`) and  (`main.tex:524-542`): operator
  identities, Rayleigh eigenvalue estimates, and quartic penalization prerequisites used in the
  reduced viscosity characterization and parabolic asymptotic mean value theorems.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient Laplacian

/-! ### Operator Negation Symmetries and Rayleigh Eigenvalue Bounds -/

section NegationAndEigenvalues

variable {N : ℕ}

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Function-level unfolding of `spaceSlice`. -/
lemma spaceSlice_eq (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (t : ℝ) :
    spaceSlice φ t = fun y ↦ φ (y, t) :=
  funext fun y ↦ spaceSlice_def φ t y

/-- Function-level unfolding of `timeSlice`. -/
lemma timeSlice_eq (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    timeSlice φ x = fun s ↦ φ (x, s) :=
  funext fun s ↦ timeSlice_def φ x s

/-- Spatial slice commutes with pointwise negation. -/
lemma spaceSlice_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (t : ℝ) :
    spaceSlice (-φ) t = -spaceSlice φ t := by
  ext y; simp [spaceSlice_def]

/-- Time slice commutes with pointwise negation. -/
lemma timeSlice_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    timeSlice (-φ) x = -timeSlice φ x := by
  ext s; simp [timeSlice_def]

/-- Spatial gradient commutes with pointwise negation. -/
lemma spaceGrad_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceGrad (-φ) x t = -spaceGrad φ x t := by
  rw [spaceGrad_def, spaceGrad_def, spaceSlice_neg, TauCeti.gradient_neg]

/-- Spatial Hessian operator commutes with pointwise negation. -/
lemma spaceHessian_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceHessian (-φ) x t = -spaceHessian φ x t := by
  rw [spaceHessian_def, spaceHessian_def, spaceSlice_neg,
    ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-spaceSlice φ t) = -∇ (spaceSlice φ t) from funext fun _ ↦ TauCeti.gradient_neg,
    fderiv_neg]

/-- Spatial Laplacian commutes with pointwise negation. -/
lemma spaceLaplacian_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceLaplacian (-φ) x t = -spaceLaplacian φ x t := by
  rw [spaceLaplacian_def, spaceLaplacian_def, spaceSlice_neg,
    InnerProductSpace.laplacian_neg, Pi.neg_apply]

/-- Normalized spatial $\infty$-Laplacian commutes with pointwise negation. -/
lemma spaceNormalizedInfLaplacian_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceNormalizedInfLaplacian (-φ) x t = -spaceNormalizedInfLaplacian φ x t := by
  rw [spaceNormalizedInfLaplacian_def, spaceNormalizedInfLaplacian_def, spaceSlice_neg,
    EllipticPDE.normalizedInfinityLaplacian_neg]

/-- Partial time derivative commutes with pointwise negation. -/
lemma timeDeriv_neg (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    timeDeriv (-φ) x t = -timeDeriv φ x t := by
  rw [timeDeriv_def, timeDeriv_def, timeSlice_neg, deriv.neg]

/-- Right-hand side of the normalized parabolic double phase equation commutes with negation. -/
lemma parabolicDoublePhaseRHS_neg (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    parabolicDoublePhaseRHS p q a_val da (-φ) x t =
      -parabolicDoublePhaseRHS p q a_val da φ x t := by
  rw [parabolicDoublePhaseRHS_def, parabolicDoublePhaseRHS_def,
    spaceNormalizedInfLaplacian_neg, spaceLaplacian_neg, spaceGrad_neg]
  simp only [norm_neg, inner_neg_right]
  ring

private lemma unitVec_exists (hN : N ≠ 0) : ∃ e : Euc N, ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hN⟩ 1, by simp⟩

/-- Orthonormal trace representation of `spaceLaplacian` via `spaceHessian`. -/
lemma spaceLaplacian_eq_sum_stdOrthonormalBasis
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceLaplacian φ x t =
      ∑ i, ⟪spaceHessian φ x t (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)) i),
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)) i⟫_ℝ := by
  rw [spaceLaplacian_def, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : (![(stdOrthonormalBasis ℝ (Euc N)) i, (stdOrthonormalBasis ℝ (Euc N)) i] :
      Fin 2 → Euc N) = (fun _ : Fin 2 ↦ (stdOrthonormalBasis ℝ (Euc N)) i) := by
    funext j; fin_cases j <;> rfl
  rw [hvec, iteratedFDeriv_two_apply, ← TauCeti.inner_hessianOperator_left, ← spaceHessian_def]

/-- Vanishing spatial Hessian implies vanishing spatial Laplacian. -/
lemma spaceLaplacian_eq_zero_of_spaceHessian_eq_zero
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {t : ℝ} (hH : spaceHessian φ x t = 0) :
    spaceLaplacian φ x t = 0 := by
  rw [spaceLaplacian_eq_sum_stdOrthonormalBasis, hH]
  simp

/-- For $p > 1$, a negative-semidefinite spatial Hessian forces
$\lambda_{\min}((p - 2) D^2_x \phi) + \Delta_x \phi \le 0$. -/
lemma symmMinEigenvalue_add_spaceLaplacian_le_of_nonpos
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {t : ℝ} {p : ℝ} (hp : 1 < p)
    (hH : ∀ v : EuclideanSpace ℝ (Fin N), ⟪spaceHessian φ x t v, v⟫_ℝ ≤ 0) :
    TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t ≤ 0 := by
  by_cases hN : N = 0
  · subst hN
    have hH0 : spaceHessian φ x t = 0 := Subsingleton.elim _ 0
    rw [hH0, smul_zero, TauCeti.PDE.symmMinEigenvalue_zero,
      spaceLaplacian_eq_zero_of_spaceHessian_eq_zero hH0, add_zero]
  · obtain ⟨e, he⟩ := unitVec_exists hN
    let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have horth : Orthonormal ℝ (({i₀} : Set (Fin N)).domRestrict (fun _ : Fin N ↦ e)) := by
      rw [orthonormal_iff_ite]
      intro a b
      split_ifs with hab
      · simp [he]
      · exfalso; apply hab; ext
        have ha := a.2; have hb := b.2
        simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
    have hcard : Module.finrank ℝ (Euc N) = Fintype.card (Fin N) := by simp
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
    have hb0 : b i₀ = e := hb i₀ (Set.mem_singleton i₀)
    have hmin : TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) ≤
        (p - 2) * ⟪spaceHessian φ x t e, e⟫_ℝ := by
      calc TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t)
          ≤ ⟪((p - 2) • spaceHessian φ x t) e, e⟫_ℝ :=
            TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere _
              (mem_sphere_zero_iff_norm.mpr he)
        _ = (p - 2) * ⟪spaceHessian φ x t e, e⟫_ℝ := by simp [inner_smul_left]
    have hlap : spaceLaplacian φ x t =
        ⟪spaceHessian φ x t e, e⟫_ℝ +
          ∑ i ∈ Finset.univ.erase i₀, ⟪spaceHessian φ x t (b i), b i⟫_ℝ := by
      rw [spaceLaplacian_def]
      have hlap_b : Δ (spaceSlice φ t) x =
          ∑ i : Fin N, ⟪spaceHessian φ x t (b i), b i⟫_ℝ := by
        have h :=
          congrFun
            (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (spaceSlice φ t) b) x
        rw [h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvec : (![b i, b i] : Fin 2 → Euc N) = (fun _ : Fin 2 ↦ b i) := by
          funext j; fin_cases j <;> rfl
        rw [hvec, iteratedFDeriv_two_apply, ← TauCeti.inner_hessianOperator_left,
          ← spaceHessian_def]
      rw [hlap_b, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hb0]
    have hsum_nonpos : ∑ i ∈ Finset.univ.erase i₀, ⟪spaceHessian φ x t (b i), b i⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hH (b i)
    have hp1 : 0 < p - 1 := by linarith
    have he_nonpos : (p - 1) * ⟪spaceHessian φ x t e, e⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp1.le (hH e)
    calc TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t
        ≤ (p - 2) * ⟪spaceHessian φ x t e, e⟫_ℝ +
            (⟪spaceHessian φ x t e, e⟫_ℝ +
              ∑ i ∈ Finset.univ.erase i₀, ⟪spaceHessian φ x t (b i), b i⟫_ℝ) :=
          add_le_add hmin hlap.le
      _ = (p - 1) * ⟪spaceHessian φ x t e, e⟫_ℝ +
            ∑ i ∈ Finset.univ.erase i₀, ⟪spaceHessian φ x t (b i), b i⟫_ℝ := by ring
      _ ≤ 0 + 0 := add_le_add he_nonpos hsum_nonpos
      _ = 0 := add_zero 0

/-- When $\nabla_x \phi(x, t) \neq 0$, testing along $\nabla_x \phi / \|\nabla_x \phi\|$ bounds
$\lambda_{\min}((p - 2) D^2_x \phi) + \Delta_x \phi$ above by the normalized $p$-Laplace
operator. -/
lemma symmMinEigenvalue_add_spaceLaplacian_le_of_grad_ne_zero
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} {p : ℝ} (hg : spaceGrad φ x t ≠ 0) :
    TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t ≤
      (p - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t := by
  have hgnorm : ‖spaceGrad φ x t‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  set e : Euc N := ‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (spaceGrad φ x t))), inv_mul_cancel₀ hgnorm]
  have hinf : spaceNormalizedInfLaplacian φ x t = ⟪spaceHessian φ x t e, e⟫_ℝ := by
    rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
      TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, ← spaceGrad_def, ← spaceHessian_def]
    simp only [e, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hgnorm]
  have hmin : TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) ≤
      (p - 2) * ⟪spaceHessian φ x t e, e⟫_ℝ := by
    calc TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t)
        ≤ ⟪((p - 2) • spaceHessian φ x t) e, e⟫_ℝ :=
          TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere _
            (mem_sphere_zero_iff_norm.mpr he)
      _ = (p - 2) * ⟪spaceHessian φ x t e, e⟫_ℝ := by simp [inner_smul_left]
  rw [hinf]
  exact add_le_add_left hmin _

end NegationAndEigenvalues

/-! ### Space-Time Continuity of Parabolic Operators and Quartic Penalization -/

section ContinuityAndQuartic

variable {N : ℕ}

private def restrictBilin (B : (Euc N × ℝ) →L[ℝ] (Euc N × ℝ) →L[ℝ] ℝ) :
    Euc N →L[ℝ] Euc N →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Euc N) (Euc N × ℝ) (Euc N →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inl ℝ (Euc N) ℝ))
    (((ContinuousLinearMap.compL ℝ (Euc N) (Euc N × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) ∘L B)

private lemma continuous_restrictBilin :
    Continuous (restrictBilin :
      ((Euc N × ℝ) →L[ℝ] (Euc N × ℝ) →L[ℝ] ℝ) → (Euc N →L[ℝ] Euc N →L[ℝ] ℝ)) := by
  unfold restrictBilin; fun_prop

private lemma spaceGrad_eq_toDual_symm_fderiv {φ : Euc N × ℝ → ℝ} {U : Set (Euc N × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) {y : Euc N} {s : ℝ} (hys : (y, s) ∈ U) :
    spaceGrad φ y s =
      (InnerProductSpace.toDual ℝ (Euc N)).symm
        ((fderiv ℝ φ (y, s)).comp (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) := by
  have hdiff : DifferentiableAt ℝ φ (y, s) :=
    (hφ.contDiffAt (hU.mem_nhds hys)).differentiableAt (by simp)
  have hinl : HasFDerivAt (fun z : Euc N ↦ (z, s)) (ContinuousLinearMap.inl ℝ (Euc N) ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have hcomp : HasFDerivAt (spaceSlice φ s)
      ((fderiv ℝ φ (y, s)).comp (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) y := by
    rw [spaceSlice_eq]; exact hdiff.hasFDerivAt.comp y hinl
  rw [spaceGrad_def, gradient, hcomp.fderiv]

/-- Joint continuity of `spaceGrad` on an open set for a $C^1$ function. -/
lemma continuousOn_spaceGrad {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ spaceGrad φ p.1 p.2) U := by
  have hdf : ContinuousOn (fderiv ℝ φ) U := hφ.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcomp : ContinuousOn
      (fun p : Euc N × ℝ ↦
        (InnerProductSpace.toDual ℝ (Euc N)).symm
          (((ContinuousLinearMap.compL ℝ (Euc N) (Euc N × ℝ) ℝ).flip
            (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) (fderiv ℝ φ p))) U :=
    (InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (Euc N) (Euc N × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Euc N) ℝ)).continuous.comp_continuousOn hdf)
  exact hcomp.congr fun p hp ↦ spaceGrad_eq_toDual_symm_fderiv hU hφ hp

private lemma timeDeriv_eq_fderiv_inr {φ : Euc N × ℝ → ℝ} {U : Set (Euc N × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) {y : Euc N} {s : ℝ} (hys : (y, s) ∈ U) :
    timeDeriv φ y s = fderiv ℝ φ (y, s) (0, 1) := by
  have hdiff : DifferentiableAt ℝ φ (y, s) :=
    (hφ.contDiffAt (hU.mem_nhds hys)).differentiableAt (by simp)
  have hinr : HasDerivAt (fun τ : ℝ ↦ (y, τ)) ((0 : Euc N), (1 : ℝ)) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have hcomp : HasDerivAt (timeSlice φ y) (fderiv ℝ φ (y, s) (0, 1)) s := by
    rw [timeSlice_eq]; exact hdiff.hasFDerivAt.comp_hasDerivAt s hinr
  rw [timeDeriv_def, hcomp.deriv]

/-- Joint continuity of `timeDeriv` on an open set for a $C^1$ function. -/
lemma continuousOn_timeDeriv {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ timeDeriv φ p.1 p.2) U := by
  have hdf : ContinuousOn (fderiv ℝ φ) U := hφ.continuousOn_fderiv_of_isOpen hU (by simp)
  have hev : ContinuousOn (fun p : Euc N × ℝ ↦ fderiv ℝ φ p (0, 1)) U :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc N), (1 : ℝ))).continuous.comp_continuousOn hdf
  exact hev.congr fun p hp ↦ timeDeriv_eq_fderiv_inr hU hφ hp

private lemma fderiv_spaceSlice_eventuallyEq {φ : Euc N × ℝ → ℝ} {U : Set (Euc N × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) {y : Euc N} {s : ℝ} (hys : (y, s) ∈ U) :
    fderiv ℝ (spaceSlice φ s) =ᶠ[𝓝 y]
      fun z ↦ ((ContinuousLinearMap.compL ℝ (Euc N) (Euc N × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) (fderiv ℝ φ (z, s)) := by
  have hnhds : ∀ᶠ z in 𝓝 y, (z, s) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hys)
  filter_upwards [hnhds] with z hzs
  have hdiff : DifferentiableAt ℝ φ (z, s) :=
    (hφ.contDiffAt (hU.mem_nhds hzs)).differentiableAt (by simp)
  have hinl : HasFDerivAt (fun w : Euc N ↦ (w, s)) (ContinuousLinearMap.inl ℝ (Euc N) ℝ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  have hcomp : HasFDerivAt (spaceSlice φ s)
      ((fderiv ℝ φ (z, s)).comp (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) z := by
    rw [spaceSlice_eq]; exact hdiff.hasFDerivAt.comp z hinl
  exact hcomp.fderiv

private lemma toDual_spaceHessian_eq {φ : Euc N × ℝ → ℝ} {U : Set (Euc N × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) {y : Euc N} {s : ℝ} (hys : (y, s) ∈ U) :
    (InnerProductSpace.toDual ℝ (Euc N)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      spaceHessian φ y s = restrictBilin (fderiv ℝ (fderiv ℝ φ) (y, s)) := by
  rw [spaceHessian_def, TauCeti.toDual_hessianOperator,
    (fderiv_spaceSlice_eventuallyEq hU hφ hys).fderiv_eq]
  have hdf1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by decide)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ φ) (y, s) :=
    (hdf1.contDiffAt (hU.mem_nhds hys)).differentiableAt (by simp)
  have hinl : HasFDerivAt (fun z : Euc N ↦ (z, s)) (ContinuousLinearMap.inl ℝ (Euc N) ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  let pre := (ContinuousLinearMap.compL ℝ (Euc N) (Euc N × ℝ) ℝ).flip
    (ContinuousLinearMap.inl ℝ (Euc N) ℝ)
  have h1 : HasFDerivAt (fun z : Euc N ↦ fderiv ℝ φ (z, s))
      ((fderiv ℝ (fderiv ℝ φ) (y, s)).comp (ContinuousLinearMap.inl ℝ (Euc N) ℝ)) y :=
    hdiff2.hasFDerivAt.comp y hinl
  have h2 : HasFDerivAt (fun z : Euc N ↦ pre (fderiv ℝ φ (z, s)))
      (pre.comp ((fderiv ℝ (fderiv ℝ φ) (y, s)).comp (ContinuousLinearMap.inl ℝ (Euc N) ℝ))) y :=
    pre.hasFDerivAt.comp y h1
  rw [h2.fderiv]; rfl

private lemma spaceHessian_eq_symm_restrictBilin {φ : Euc N × ℝ → ℝ} {U : Set (Euc N × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) {y : Euc N} {s : ℝ} (hys : (y, s) ∈ U) :
    spaceHessian φ y s =
      ((ContinuousLinearMap.compL ℝ (Euc N) (Euc N →L[ℝ] ℝ) (Euc N))
        ((InnerProductSpace.toDual ℝ (Euc N)).symm.toContinuousLinearEquiv.toContinuousLinearMap :
          (Euc N →L[ℝ] ℝ) →L[ℝ] Euc N))
        (restrictBilin (fderiv ℝ (fderiv ℝ φ) (y, s))) := by
  rw [← toDual_spaceHessian_eq hU hφ hys]
  ext v
  simp [ContinuousLinearMap.compL_apply]

/-- Joint continuity of `spaceHessian` on an open set for a $C^2$ function. -/
lemma continuousOn_spaceHessian {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ spaceHessian φ p.1 p.2) U := by
  have hdf1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by decide)
  have hdf2 : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) U :=
    hdf1.continuousOn_fderiv_of_isOpen hU (by simp)
  let lift := (ContinuousLinearMap.compL ℝ (Euc N) (Euc N →L[ℝ] ℝ) (Euc N))
    ((InnerProductSpace.toDual ℝ (Euc N)).symm.toContinuousLinearEquiv.toContinuousLinearMap :
      (Euc N →L[ℝ] ℝ) →L[ℝ] Euc N)
  have hcont :
      ContinuousOn (fun p : Euc N × ℝ ↦ lift (restrictBilin (fderiv ℝ (fderiv ℝ φ) p))) U :=
    lift.continuous.comp_continuousOn (continuous_restrictBilin.comp_continuousOn hdf2)
  exact hcont.congr fun p hp ↦ spaceHessian_eq_symm_restrictBilin hU hφ hp

/-- Joint continuity of `spaceLaplacian` on an open set for a $C^2$ function. -/
lemma continuousOn_spaceLaplacian {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ spaceLaplacian φ p.1 p.2) U := by
  have hH := continuousOn_spaceHessian hU hφ
  have hsum : ContinuousOn
      (fun p : Euc N × ℝ ↦
        ∑ i, ⟪spaceHessian φ p.1 p.2 (stdOrthonormalBasis ℝ (Euc N) i),
          stdOrthonormalBasis ℝ (Euc N) i⟫_ℝ) U := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ (Euc N))))
        using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hev : ContinuousOn
          (fun p : Euc N × ℝ ↦ spaceHessian φ p.1 p.2 (stdOrthonormalBasis ℝ (Euc N) a)) U :=
        (ContinuousLinearMap.apply ℝ (Euc N) (stdOrthonormalBasis ℝ (Euc N) a)).continuous
          |>.comp_continuousOn hH
      exact (hev.inner continuousOn_const).add ih
  exact hsum.congr fun p _ ↦ spaceLaplacian_eq_sum_stdOrthonormalBasis φ p.1 p.2

private lemma quarticNorm_eq_inner_sq (w : Euc N) : ‖w‖ ^ 4 = ⟪w, w⟫_ℝ ^ 2 := by
  rw [real_inner_self_eq_norm_sq]; ring

/-- Smoothness ($C^\infty$) of the quartic Euclidean norm $w \mapsto \|w\|^4$. -/
lemma contDiff_quarticNorm : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 4) := by
  simp_rw [quarticNorm_eq_inner_sq]
  exact (contDiff_id.inner ℝ contDiff_id).pow 2

private lemma hasFDerivAt_quarticNorm (w : Euc N) :
    HasFDerivAt (fun z : Euc N ↦ ‖z‖ ^ 4)
      (InnerProductSpace.toDual ℝ (Euc N) ((4 * ‖w‖ ^ 2) • w)) w := by
  have hin : HasFDerivAt (fun z : Euc N ↦ ⟪z, z⟫_ℝ) (2 • innerSL ℝ w) w := by
    refine ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
      innerSL_apply_apply, nsmul_eq_mul]
    rw [real_inner_comm v w]; ring
  have hpow : HasFDerivAt (fun z : Euc N ↦ ⟪z, z⟫_ℝ ^ 2)
      (((2 : ℕ) • ⟪w, w⟫_ℝ ^ (2 - 1)) • (2 • innerSL ℝ w)) w := hin.pow 2
  have heq : (fun z : Euc N ↦ ‖z‖ ^ 4) = (fun z : Euc N ↦ ⟪z, z⟫_ℝ ^ 2) :=
    funext quarticNorm_eq_inner_sq
  rw [heq]
  refine hpow.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [Nat.add_one_sub_one, pow_one, real_inner_self_eq_norm_sq, smul_apply,
    innerSL_apply_apply, nsmul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- Explicit gradient $\nabla (\|z\|^4)(w) = 4 \|w\|^2 w$. -/
lemma gradient_quarticNorm (w : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 4) w = (4 * ‖w‖ ^ 2) • w :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quarticNorm w)).gradient

/-- Explicit gradient $\nabla (c \|w - y_0\|^4)(z) = 4 c \|z - y_0\|^2 (z - y_0)$. -/
lemma gradient_const_mul_quarticNorm_sub (c : ℝ) (y₀ z : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun w : EuclideanSpace ℝ (Fin N) ↦ c * ‖w - y₀‖ ^ 4) z =
      (4 * c * ‖z - y₀‖ ^ 2) • (z - y₀) := by
  have hcomp : HasFDerivAt (fun w : Euc N ↦ c * ‖w - y₀‖ ^ 4)
      (InnerProductSpace.toDual ℝ (Euc N) ((4 * c * ‖z - y₀‖ ^ 2) • (z - y₀))) z := by
    have h :=
      ((hasFDerivAt_quarticNorm (z - y₀)).comp z ((hasFDerivAt_id z).sub_const y₀)).const_smul c
    rw [ContinuousLinearMap.comp_id] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private lemma hessianOperator_quarticNorm_zero :
    TauCeti.hessianOperator (fun z : Euc N ↦ ‖z‖ ^ 4) 0 = 0 := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun z : Euc N ↦ ‖z‖ ^ 4) = fun z ↦ (4 * ‖z‖ ^ 2) • z from funext gradient_quarticNorm]
  have h0 : HasFDerivAt (fun z : Euc N ↦ (4 * ‖z‖ ^ 2) • z) (0 : Euc N →L[ℝ] Euc N) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_smul, zero_add, zero_apply, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hball : ∀ᶠ z : Euc N in 𝓝 0, ‖z‖ < Real.sqrt (c / 4) := by
      rw [Metric.eventually_nhds_iff]
      refine ⟨Real.sqrt (c / 4), Real.sqrt_pos.mpr (div_pos hc h4), fun {z} hz ↦ ?_⟩
      simpa [dist_zero_right] using hz
    filter_upwards [hball] with z hz
    have hsq : ‖z‖ ^ 2 ≤ c / 4 := by
      calc ‖z‖ ^ 2 ≤ (Real.sqrt (c / 4)) ^ 2 := by gcongr
        _ = c / 4 := Real.sq_sqrt (div_nonneg hc.le h4.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 4 * ‖z‖ ^ 2 * ‖z‖ ≤ 4 * (c / 4) * ‖z‖ := by gcongr
      _ = c * ‖z‖ := by ring
  exact h0.fderiv

/-- Vanishing Hessian operator of $w \mapsto c \|w - y_0\|^4$ at its center $y_0$. -/
lemma hessianOperator_const_mul_quarticNorm_sub_self (c : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) :
    TauCeti.hessianOperator (fun w : EuclideanSpace ℝ (Fin N) ↦ c * ‖w - y₀‖ ^ 4) y₀ = 0 := by
  rw [← TauCeti.fderiv_gradient]
  have hg : ∇ (fun w : Euc N ↦ c * ‖w - y₀‖ ^ 4) =
      c • ((∇ fun z : Euc N ↦ ‖z‖ ^ 4) ∘ fun w ↦ w - y₀) := by
    funext w
    simp only [Pi.smul_apply, Function.comp_apply]
    rw [gradient_const_mul_quarticNorm_sub, gradient_quarticNorm, smul_smul]
    congr 1; ring
  rw [hg]
  have hd0 : HasFDerivAt (∇ (fun z : Euc N ↦ ‖z‖ ^ 4)) (0 : Euc N →L[ℝ] Euc N) 0 := by
    have hq1 : ContDiff ℝ 1 (∇ (fun z : Euc N ↦ ‖z‖ ^ 4)) :=
      contDiff_quarticNorm.gradient_right (by decide)
    have h := ((hq1.contDiffAt (x := 0)).differentiableAt (by simp)).hasFDerivAt
    rwa [TauCeti.fderiv_gradient, hessianOperator_quarticNorm_zero] at h
  have hsub : HasFDerivAt (fun w : Euc N ↦ w - y₀) (ContinuousLinearMap.id ℝ (Euc N)) y₀ :=
    (hasFDerivAt_id y₀).sub_const y₀
  have hcomp :=
    (HasFDerivAt.comp (f := fun w : Euc N ↦ w - y₀) y₀ (by simpa using hd0) hsub).const_smul c
  simpa using hcomp.fderiv

/-- First- and second-order optimality conditions at a local maximum of a $C^2$ function on
$\mathbb{R}^N$. -/
lemma gradient_and_hessianOperator_of_isLocalMax
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {z₀ : EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffAt ℝ 2 g z₀) (hmax : ∀ᶠ z in 𝓝 z₀, g z ≤ g z₀) :
    ∇ g z₀ = 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin N), ⟪TauCeti.hessianOperator g z₀ v, v⟫_ℝ ≤ 0 := by
  have htouch : TauCeti.PDE.TouchesFromBelowOn Set.univ (-g) (fun _ : Euc N ↦ -g z₀) z₀ := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨Set.mem_univ z₀, rfl, ?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [hmax] with z hz; simp [hz]
  have hmem :
      ((0 : Euc N), (0 : Euc N →L[ℝ] Euc N)) ∈ TauCeti.PDE.lowerSemijet Set.univ (-g) z₀ := by
    have h0grad : ∇ (fun _ : Euc N ↦ -g z₀) z₀ = 0 := by simp [gradient]
    have h0hess : TauCeti.hessianOperator (fun _ : Euc N ↦ -g z₀) z₀ = 0 := by
      rw [← TauCeti.fderiv_gradient]
      have : ∇ (fun _ : Euc N ↦ -g z₀) = fun _ ↦ 0 := funext fun _ ↦ by simp [gradient]
      rw [this]; exact (hasFDerivAt_const (0 : Euc N) z₀).fderiv
    rw [← h0grad, ← h0hess]
    exact TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn contDiffAt_const htouch
  have hsem := TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet
    isOpen_univ hg.neg hmem
  have hneg_grad : ∇ (fun z ↦ -g z) z₀ = -∇ g z₀ := TauCeti.gradient_neg
  have hneg_hess : TauCeti.hessianOperator (fun z ↦ -g z) z₀ = -TauCeti.hessianOperator g z₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (fun z ↦ -g z) = -∇ g from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
  refine ⟨?_, ?_⟩
  · have h1 := hsem.1; rw [hneg_grad] at h1; exact neg_eq_zero.mp h1.symm
  · intro v
    have h2 := hsem.2 v; rw [hneg_hess] at h2
    simp only [zero_apply, inner_zero_left, neg_apply, inner_neg_left, Left.nonneg_neg_iff] at h2
    exact h2

end ContinuityAndQuartic

end Papers.arxiv_2211_16003
