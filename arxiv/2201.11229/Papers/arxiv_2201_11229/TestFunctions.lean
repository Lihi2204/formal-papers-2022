module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munirah Alotaibi, Mohamed Jleli, Maria
   Alessandra Ragusa, Bessem Samet, "On the absence of global weak solutions for a nonlinear
   time-fractional Schr\"odinger equation", arXiv:2201.11229v1, https://arxiv.org/abs/2201.11229.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_11229.Preliminaries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spatial Laplacian, Test-Function Calculus, and Global Weak Solutions

Formalizes the spatial differential operators, space-time test functions, and the global weak
solution formulation (Definition 3.1) for the nonlinear time-fractional Schrödinger equation
with left/forward Hadamard--Caputo time derivative and singular logarithmic potential in
Alotaibi, Jleli, Ragusa, and Samet (`arXiv:2201.11229`):

- the spatial Laplacian `laplacian` on $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`), its operator
  Hessian bound `abs_laplacian_le`, and the power rule `laplacian_pow` for $\psi^\ell$
  ($\ell \ge 2$);
- existence of the smooth radial cutoff family $\{\xi_R\}_{R \ge 1}$ with uniform $O(R^{-1})$
  gradient and $O(R^{-2})$ Laplacian bounds (`exists_radial_cutoff_family`), and exact evaluation
  and time-differentiation formulas for the separable space-time test function `phiTest`
  (`hadamardIntegralRight_mul_phiTest_at_a` and `deriv_hadamardIntegralRight_mul_phiTest`);
- the space of admissible test functions `IsTestFunction` ($\Phi_T$ on
  $Q_T = [a, T] \times \mathbb{R}^N$), verification that `phiTest` belongs to $\Phi_T$
  (`isTestFunction_phiTest`), and the global weak solution predicate `IsGlobalWeakSolution`
  (Definition 3.1).

## Main declarations

- `Papers.arxiv_2201_11229.laplacian`, `Papers.arxiv_2201_11229.abs_laplacian_le`,
  `Papers.arxiv_2201_11229.laplacian_pow`: spatial Laplacian on `EuclideanSpace ℝ (Fin N)`,
  Hessian bound, and power rule.
- `Papers.arxiv_2201_11229.exists_radial_cutoff_family`, `Papers.arxiv_2201_11229.etaProfile`,
  `Papers.arxiv_2201_11229.phiTest`,
  `Papers.arxiv_2201_11229.hadamardIntegralRight_mul_phiTest_at_a`,
  `Papers.arxiv_2201_11229.deriv_hadamardIntegralRight_mul_phiTest`: radial cutoff family and
  test-function fractional integral and derivative identities.
- `Papers.arxiv_2201_11229.IsTestFunction`, `Papers.arxiv_2201_11229.isTestFunction_phiTest`,
  `Papers.arxiv_2201_11229.IsGlobalWeakSolution`: test-function space $\Phi_T$ and Definition 3.1
  of global weak solutions to the initial value problem.

## Source correspondence

* `main.tex`:
  - Section 3:
    - Space-time cylinder $Q_T = [a, T] \times \mathbb{R}^N$ and test-function space $\Phi_T$:
      `IsTestFunction`.
    - Definition 3.1 (equations `(3.2)` and `(3.3)`):
      `IsGlobalWeakSolution`.
  - Section 4:
    - Spatial Laplacian and power rule: `laplacian`, `abs_laplacian_le`, `laplacian_pow`.
    - Radial cutoff family $\{\xi_R\}_{R \ge 1}$: `exists_radial_cutoff_family`.
    - Test function $\varphi(t, x) = \eta(t)\,\xi_R^\ell(x)$ and fractional identities:
      `etaProfile`, `phiTest`, `isTestFunction_phiTest`,
      `hadamardIntegralRight_mul_phiTest_at_a`, `deriv_hadamardIntegralRight_mul_phiTest`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_11229

/-! ### Spatial Laplacian on Euclidean Space -/

section SpatialLaplacian

/-- Spatial Laplacian $\Delta \psi(x) = \sum_{i = 1}^N \partial_{e_i}^2 \psi(x)$ on
`EuclideanSpace ℝ (Fin N)`, defined as the trace of the Hessian `fderiv ℝ (gradient ψ) x` in the
standard orthonormal basis `EuclideanSpace.single i 1`. -/
@[expose] noncomputable def laplacian {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, inner ℝ (fderiv ℝ (gradient ψ) x (EuclideanSpace.single i 1))
    (EuclideanSpace.single i 1)

/-- Definitional unfolding of `laplacian`. -/
lemma laplacian_def {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    laplacian ψ x =
      ∑ i : Fin N, inner ℝ (fderiv ℝ (gradient ψ) x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) := rfl

/-- The Laplacian of the zero function vanishes identically. -/
@[simp, grind =] theorem laplacian_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    laplacian (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x = 0 := by
  have hg : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) = 0 := by
    ext y; simp [gradient]
  simp [laplacian_def, hg]

/-- The Laplacian of a constant function vanishes identically. -/
theorem laplacian_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    laplacian (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x = 0 := by
  have hg : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) = 0 := by
    ext y; simp [gradient]
  simp [laplacian_def, hg]

/-- Locality of `laplacian`: if $\psi_1 = \psi_2$ near $x$, then
$\Delta \psi_1(x) = \Delta \psi_2(x)$. -/
theorem laplacian_congr {N : ℕ} {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (h : ψ₁ =ᶠ[𝓝 x] ψ₂) :
    laplacian ψ₁ x = laplacian ψ₂ x := by
  have hg : gradient ψ₁ =ᶠ[𝓝 x] gradient ψ₂ := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr h] with y hy
    simp [gradient, hy.fderiv_eq]
  simp [laplacian_def, hg.fderiv_eq]

/-- The Laplacian vanishes outside the topological support of $\psi$. -/
theorem laplacian_of_notMem_tsupport {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ tsupport ψ) :
    laplacian ψ x = 0 := by
  have h0 : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [laplacian_congr h0, laplacian_zero]

/-- Homogeneity of `laplacian` under negation. -/
theorem laplacian_neg {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    laplacian (-ψ) x = -laplacian ψ x := by
  have hg : gradient (-ψ) = -gradient ψ := funext fun _ ↦ TauCeti.gradient_neg
  simp [laplacian_def, hg, fderiv_neg, Finset.sum_neg_distrib]

/-- Homogeneity of `laplacian` under scalar multiplication. -/
theorem laplacian_const_smul {N : ℕ} (c : ℝ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    laplacian (c • ψ) x = c * laplacian ψ x := by
  have hg : gradient (c • ψ) = c • gradient ψ := funext fun y ↦ by
    simpa using TauCeti.gradient_const_smul (f := ψ) (x := y) c
  simp [laplacian_def, hg, fderiv_const_smul_field, real_inner_smul_left, Finset.mul_sum]

/-- Additivity of `laplacian` for functions that are $C^2$ at $x$. -/
theorem laplacian_add {N : ℕ} {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x) :
    laplacian (ψ₁ + ψ₂) x = laplacian ψ₁ x + laplacian ψ₂ x := by
  have hd₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ₁ y :=
    (hψ₁.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hd₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ₂ y :=
    (hψ₂.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hg : gradient (ψ₁ + ψ₂) =ᶠ[𝓝 x] gradient ψ₁ + gradient ψ₂ := by
    filter_upwards [hd₁, hd₂] with y hy₁ hy₂
    exact TauCeti.gradient_add hy₁ hy₂
  have hgrad_diff₁ : DifferentiableAt ℝ (gradient ψ₁) x :=
    (hψ₁.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_diff₂ : DifferentiableAt ℝ (gradient ψ₂) x :=
    (hψ₂.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  simp [laplacian_def, hg.fderiv_eq, fderiv_add hgrad_diff₁ hgrad_diff₂, inner_add_left,
    Finset.sum_add_distrib]

/-- Subtractivity of `laplacian` for functions that are $C^2$ at $x$. -/
theorem laplacian_sub {N : ℕ} {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x) :
    laplacian (ψ₁ - ψ₂) x = laplacian ψ₁ x - laplacian ψ₂ x := by
  rw [sub_eq_add_neg]
  calc laplacian (ψ₁ + -ψ₂) x = laplacian ψ₁ x + laplacian (-ψ₂) x := laplacian_add hψ₁ hψ₂.neg
    _ = laplacian ψ₁ x - laplacian ψ₂ x := by rw [laplacian_neg, sub_eq_add_neg]

/-- Operator-norm bound for the spatial Laplacian in terms of the Hessian operator norm:
$|\Delta \psi(x)| \le N \|D(\nabla \psi)(x)\|$. -/
theorem abs_laplacian_le {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    |laplacian ψ x| ≤ (N : ℝ) * ‖fderiv ℝ (gradient ψ) x‖ := by
  rw [laplacian_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      |inner ℝ (fderiv ℝ (gradient ψ) x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ (gradient ψ) x‖ := fun i _ ↦ by
    have h1 := abs_real_inner_le_norm (fderiv ℝ (gradient ψ) x (EuclideanSpace.single i 1))
      (EuclideanSpace.single i 1)
    have h2 := (fderiv ℝ (gradient ψ) x).le_opNorm (EuclideanSpace.single i 1)
    have h3 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = 1 := by
      simp [PiLp.norm_single]
    rw [h3, mul_one] at h1 h2
    exact h1.trans h2
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ hterm

private lemma sum_sq_inner_single {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    (∑ i : Fin N, inner ℝ w (EuclideanSpace.single i 1) ^ 2) = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.inner_single_right, Real.norm_eq_abs]

/-- **Power rule for the spatial Laplacian**: for $\ell \ge 2$ and $\psi$ of class $C^2$,
$\Delta(\psi^\ell)(x) =
\ell\,\psi(x)^{\ell - 2}\bigl((\ell - 1)\|\nabla \psi(x)\|^2 + \psi(x)\,\Delta \psi(x)\bigr)$. -/
theorem laplacian_pow {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : EuclideanSpace ℝ (Fin N)) :
    laplacian (fun y ↦ ψ y ^ ℓ) x =
      (ℓ : ℝ) * ψ x ^ (ℓ - 2) * (((ℓ : ℝ) - 1) * ‖gradient ψ x‖ ^ 2 + ψ x * laplacian ψ x) := by
  have hgrad_all : gradient (fun y ↦ ψ y ^ ℓ) =
      fun y ↦ ((ℓ : ℝ) * ψ y ^ (ℓ - 1)) • gradient ψ y := funext fun y ↦ by
    have hgd : HasGradientAt ψ (gradient ψ y) y :=
      (hψ.differentiable two_ne_zero y).hasGradientAt
    exact ((hasDerivAt_pow ℓ (ψ y)).comp_hasGradientAt hgd).gradient
  let c : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (ℓ : ℝ) * ψ y ^ (ℓ - 1)
  let c' : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * ψ x ^ (ℓ - 2)) • fderiv ℝ ψ x
  have hc_deriv : HasFDerivAt c c' x := by
    have hp : HasDerivAt (fun s : ℝ ↦ (ℓ : ℝ) * s ^ (ℓ - 1))
        ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * ψ x ^ (ℓ - 1 - 1)) (ψ x) := by
      simpa [mul_assoc] using (hasDerivAt_pow (ℓ - 1) (ψ x)).const_mul (ℓ : ℝ)
    rw [show ℓ - 1 - 1 = ℓ - 2 by omega] at hp
    exact hp.comp_hasFDerivAt x (hψ.differentiable two_ne_zero x).hasFDerivAt
  have hV_deriv : HasFDerivAt (gradient ψ) (fderiv ℝ (gradient ψ) x) x :=
    ((hψ.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hhess : fderiv ℝ (gradient (fun y ↦ ψ y ^ ℓ)) x =
      c x • fderiv ℝ (gradient ψ) x + c'.smulRight (gradient ψ x) := by
    rw [hgrad_all]; exact (hc_deriv.smul hV_deriv).fderiv
  rw [laplacian_def, hhess]
  have hpow_split : ψ x ^ (ℓ - 1) = ψ x ^ (ℓ - 2) * ψ x := by
    rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ]
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hterm : ∀ i : Fin N,
      inner ℝ ((c x • fderiv ℝ (gradient ψ) x + c'.smulRight (gradient ψ x))
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
      (ℓ : ℝ) * ψ x ^ (ℓ - 2) *
        (((ℓ : ℝ) - 1) * inner ℝ (gradient ψ x) (EuclideanSpace.single i 1) ^ 2 +
          ψ x * inner ℝ (fderiv ℝ (gradient ψ) x (EuclideanSpace.single i 1))
            (EuclideanSpace.single i 1)) := by
    intro i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, c, c', hcast,
      inner_add_left, real_inner_smul_left, smul_eq_mul]
    have hfd : fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        inner ℝ (gradient ψ x) (EuclideanSpace.single i 1) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    rw [hfd, hpow_split]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sq_inner_single, ← laplacian_def]

end SpatialLaplacian

/-! ### Radial Cutoff Family and Space-Time Test Function Identities -/

section CutoffAndTestFunction

/-- **Radial spatial cutoff family**: for every dimension $N \in \mathbb{N}$, there exist a
constant $C \ge 0$ and a family $\{\xi_R\}_{R \ge 1}$ of smooth radial cutoffs on
`EuclideanSpace ℝ (Fin N)` such that for all $R \ge 1$:
- $\xi_R \in C^\infty(\mathbb{R}^N, \mathbb{R})$, $0 \le \xi_R(x) \le 1$, and $\xi_R(x) = 1$ for
  $\|x\| < R$;
- $\mathrm{tsupport}(\xi_R) \subseteq \overline{B}_{2R}(0)$ (so $\xi_R$ is compactly supported);
- $\|\nabla \xi_R(x)\| \le C / R$ for all $x$;
- $|\Delta \xi_R(x)| \le C / R^2$ for all $x$. -/
theorem exists_radial_cutoff_family (N : ℕ) :
    ∃ (C : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      0 ≤ C ∧
      ∀ {R : ℝ}, 1 ≤ R →
        ContDiff ℝ ∞ (ξ R) ∧
        (∀ x, 0 ≤ ξ R x ∧ ξ R x ≤ 1) ∧
        (∀ x, ‖x‖ < R → ξ R x = 1) ∧
        tsupport (ξ R) ⊆ Metric.closedBall 0 (2 * R) ∧
        HasCompactSupport (ξ R) ∧
        (∀ x, ‖gradient (ξ R) x‖ ≤ C / R) ∧
        (∀ x, |laplacian (ξ R) x| ≤ C / R ^ 2) := by
  classical
  obtain ⟨c, hc0, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin N))
  have hex : ∀ (R : ℝ), 1 ≤ R → ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, ‖x‖ < R → ψ x = 1) ∧
      tsupport ψ ⊆ Metric.closedBall 0 (2 * R) ∧ HasCompactSupport ψ ∧
      (∀ x, ‖gradient ψ x‖ ≤ c / R) ∧ (∀ x, ‖fderiv ℝ (gradient ψ) x‖ ≤ c / R ^ 2) := by
    intro R hR
    obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_tsupp, hψ_grad, hψ_hess⟩ :=
      hcut (0 : EuclideanSpace ℝ (Fin N)) (r := R) (R := 2 * R)
        (zero_le_one.trans hR) (by linarith)
    have hgap : 2 * R - R = R := by ring
    rw [hgap] at hψ_grad hψ_hess
    have hψ_cpt : HasCompactSupport ψ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).of_isClosed_subset
        (isClosed_tsupport ψ) hψ_tsupp
    refine ⟨ψ, hψ_cd, fun x ↦ hψ_rng (mem_range_self x), fun x hx ↦ ?_, hψ_tsupp, hψ_cpt,
      hψ_grad, hψ_hess⟩
    exact hψ_one (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.le)
  let C : ℝ := max c ((N : ℝ) * c)
  let ξ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun R ↦ if hR : 1 ≤ R then Classical.choose (hex R hR) else fun _ ↦ 0
  refine ⟨C, ξ, hc0.trans (le_max_left _ _), fun {R} hR ↦ ?_⟩
  have hξ_eq : ξ R = Classical.choose (hex R hR) := by simp only [ξ, hR, ↓reduceDIte]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Classical.choose_spec (hex R hR)
  rw [hξ_eq]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  refine ⟨h1, h2, h3, h4, h5, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (h6 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) hR_pos.le)
  · refine (abs_laplacian_le _ x).trans ?_
    calc (N : ℝ) * ‖fderiv ℝ (gradient (Classical.choose (hex R hR))) x‖
        ≤ (N : ℝ) * (c / R ^ 2) := mul_le_mul_of_nonneg_left (h7 x) (Nat.cast_nonneg N)
      _ = ((N : ℝ) * c) / R ^ 2 := by ring
      _ ≤ C / R ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg R)

/-- Temporal cutoff profile $\eta(t) = t^{-1}\,\mu(t)$ for $t \in [a, T]$. -/
@[expose] noncomputable def etaProfile (a T κ t : ℝ) : ℝ := t⁻¹ * muProfile a T κ t

/-- Definitional unfolding of `etaProfile`. -/
lemma etaProfile_def (a T κ t : ℝ) : etaProfile a T κ t = t⁻¹ * muProfile a T κ t := rfl

/-- Nonnegativity of `etaProfile` on $[a, T]$ for $0 < a < T$. -/
theorem etaProfile_nonneg {a T κ t : ℝ} (ha : 0 < a) (haT : a < T) (ht : t ∈ Icc a T) :
    0 ≤ etaProfile a T κ t :=
  mul_nonneg (inv_nonneg.mpr (ha.trans_le ht.1).le) (muProfile_nonneg ha haT ht)

/-- Cancellation identity $t\,\eta(t) = \mu(t)$ for $t \ne 0$. -/
@[simp] theorem mul_etaProfile {a T κ t : ℝ} (ht : t ≠ 0) :
    t * etaProfile a T κ t = muProfile a T κ t := by
  rw [etaProfile_def, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- Separable space-time test function $\varphi(t, x) = \eta(t)\,\xi(x)^\ell$ used in the
test-function blow-up argument. -/
@[expose] noncomputable def phiTest {N : ℕ} (a T κ : ℝ) (ℓ : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin N)) : ℝ :=
  etaProfile a T κ q.1 * (ξ q.2) ^ ℓ

/-- Definitional unfolding of `phiTest`. -/
lemma phiTest_def {N : ℕ} (a T κ : ℝ) (ℓ : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin N)) :
    phiTest a T κ ℓ ξ q = etaProfile a T κ q.1 * (ξ q.2) ^ ℓ := rfl

/-- Nonnegativity of `phiTest` on $[a, T] \times \mathbb{R}^N$ when $0 < a < T$ and $\xi \ge 0$. -/
theorem phiTest_nonneg {N : ℕ} {a T κ : ℝ} {ℓ : ℕ} {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : 0 < a) (haT : a < T) (hξ : ∀ x, 0 ≤ ξ x)
    {t : ℝ} (ht : t ∈ Icc a T) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ phiTest a T κ ℓ ξ (t, x) :=
  mul_nonneg (etaProfile_nonneg ha haT ht) (pow_nonneg (hξ x) ℓ)

/-- Spatial Laplacian of `phiTest` at fixed time $t$:
$\Delta_x \varphi(t, x) = \eta(t)\,\Delta(\xi^\ell)(x)$. -/
theorem laplacian_phiTest {N : ℕ} (a T κ : ℝ) (ℓ : ℕ) (ξ : EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    laplacian (fun y ↦ phiTest a T κ ℓ ξ (t, y)) x =
      etaProfile a T κ t * laplacian (fun y ↦ (ξ y) ^ ℓ) x :=
  laplacian_const_smul (etaProfile a T κ t) (fun y ↦ (ξ y) ^ ℓ) x

/-- Spatial smoothness of `phiTest` at fixed time $t$ whenever $\xi \in C^\infty$. -/
theorem contDiff_phiTest_space {N : ℕ} (a T κ : ℝ) (ℓ : ℕ)
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ} (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ phiTest a T κ ℓ ξ (t, y)) :=
  (contDiff_const (c := etaProfile a T κ t)).mul (hξ.pow ℓ)

/-- Compact spatial support of `phiTest` at fixed time $t$ when $\xi$ has compact support and
$\ell \ge 1$. -/
theorem hasCompactSupport_phiTest_space {N : ℕ} (a T κ : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ} (hξ : HasCompactSupport ξ) (t : ℝ) :
    HasCompactSupport (fun y ↦ phiTest a T κ ℓ ξ (t, y)) := by
  refine hξ.mono' fun y hy ↦ by_contra fun hy_supp ↦ hy ?_
  have h0 : ξ y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
  simp [phiTest_def, h0, zero_pow (Nat.ne_of_gt hℓ)]

private lemma hadamardIntegralRight_mul_phiTest_eq {N : ℕ} (α a T κ : ℝ) (ℓ : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    {s : ℝ} (hs : 0 < s) :
    MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * phiTest a T κ ℓ ξ (r, x)) s =
      (ξ x) ^ ℓ * MeasureTheory.hadamardIntegralRight (1 - α) T (muProfile a T κ) s := by
  have hcongr : MeasureTheory.hadamardIntegralRight (1 - α) T
      (fun r ↦ r * phiTest a T κ ℓ ξ (r, x)) s =
      MeasureTheory.hadamardIntegralRight (1 - α) T
        ((ξ x) ^ ℓ • muProfile a T κ) s := by
    refine MeasureTheory.hadamardIntegralRight_congr fun r hr ↦ ?_
    simp only [phiTest_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_etaProfile (hs.trans hr.1).ne']
    ring
  rw [hcongr, MeasureTheory.hadamardIntegralRight_const_smul, smul_eq_mul]

/-- **Evaluation of $(J_{T^-}^{1 - \alpha}(t\,\varphi))(a, x)$ at the initial time $t = a$**:
for $\alpha < 1$, $\kappa > 0$, and $0 < a < T$,
$(J_{T^-}^{1 - \alpha}(t\,\varphi))(a, x) =
\frac{\Gamma(\kappa + 1)}{\Gamma(\kappa + 2 - \alpha)} (\log(T / a))^{1 - \alpha} \xi(x)^\ell$. -/
theorem hadamardIntegralRight_mul_phiTest_at_a {N : ℕ} {α a T κ : ℝ} (ℓ : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hα : α < 1) (hκ : 0 < κ) (ha : 0 < a) (haT : a < T) :
    MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * phiTest a T κ ℓ ξ (r, x)) a =
      (Real.Gamma (κ + 1) / Real.Gamma (κ + 2 - α)) *
        (Real.log (T / a)) ^ (1 - α) * (ξ x) ^ ℓ := by
  rw [hadamardIntegralRight_mul_phiTest_eq α a T κ ℓ ξ x ha,
    lemma_2_3_pp1 (sub_pos.mpr hα) hκ ha haT ⟨le_rfl, haT.le⟩]
  have hlog : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  have hgamma : 1 - α + κ + 1 = κ + 2 - α := by ring
  have hexp : -κ + (1 - α + κ) = 1 - α := by ring
  calc (ξ x) ^ ℓ *
        ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ + 1)) * (Real.log (T / a)) ^ (-κ) *
          (Real.log (T / a)) ^ (1 - α + κ))
      = (Real.Gamma (κ + 1) / Real.Gamma (κ + 2 - α)) *
          ((Real.log (T / a)) ^ (-κ) * (Real.log (T / a)) ^ (1 - α + κ)) * (ξ x) ^ ℓ := by
        rw [hgamma]; ring
    _ = (Real.Gamma (κ + 1) / Real.Gamma (κ + 2 - α)) *
          (Real.log (T / a)) ^ (1 - α) * (ξ x) ^ ℓ := by
        rw [← Real.rpow_add hlog, hexp]

/-- **Time derivative of $(J_{T^-}^{1 - \alpha}(t\,\varphi))(t, x)$ for $t \in (a, T)$**:
for $\alpha < 1$, $\kappa > 0$, $\alpha < \kappa$, $0 < a < T$, and $a < t < T$,
$\frac{\partial}{\partial t}(J_{T^-}^{1 - \alpha}(t\,\varphi))(t, x) =
-\frac{\Gamma(\kappa + 1)}{\Gamma(1 - \alpha + \kappa)}
(\log(T / a))^{-\kappa} (\log(T / t))^{\kappa - \alpha} t^{-1} \xi(x)^\ell$. -/
theorem deriv_hadamardIntegralRight_mul_phiTest {N : ℕ} {α a T κ t : ℝ} (ℓ : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hα : α < 1) (hκ : 0 < κ) (hακ : α < κ) (ha : 0 < a) (haT : a < T)
    (hat : a < t) (htT : t < T) :
    deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * phiTest a T κ ℓ ξ (r, x)) s) t =
      -(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
        (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹ * (ξ x) ^ ℓ := by
  have hev : (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * phiTest a T κ ℓ ξ (r, x)) s) =ᶠ[𝓝 t]
      fun s ↦ (ξ x) ^ ℓ * MeasureTheory.hadamardIntegralRight (1 - α) T (muProfile a T κ) s := by
    filter_upwards [Ioi_mem_nhds hat] with s hs
    exact hadamardIntegralRight_mul_phiTest_eq α a T κ ℓ ξ x (ha.trans hs)
  rw [hev.deriv_eq, deriv_const_mul_field]
  have hd : HasDerivAt (MeasureTheory.hadamardIntegralRight (1 - α) T (muProfile a T κ))
      (-(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (1 - α + κ - 1) * t⁻¹) t :=
    MeasureTheory.hasDerivAt_hadamardIntegralRight_log_div_rpow
      (sub_pos.mpr hα) hκ (by linarith) ha haT ⟨hat, htT⟩
  rw [hd.deriv, show 1 - α + κ - 1 = κ - α by ring]
  ring

end CutoffAndTestFunction

/-! ### Test-Function Space $\Phi_T$ and Global Weak Solutions (Definition 3.1) -/

section WeakSolution

/-- Admissible test function $\varphi \in \Phi_T$ on $Q_T = [a, T] \times \mathbb{R}^N$:
$\varphi \in C^{1,2}_{t,x}(Q_T, \mathbb{R})$ with compact spatial support
$\mathrm{supp}_x \varphi \subset\subset \mathbb{R}^N$.
Explicitly, $\varphi$ and $\partial_t \varphi$ are jointly continuous on
$[a, T] \times \mathbb{R}^N$, $x \mapsto \varphi(t, x)$ is $C^2$ for every $t \in [a, T]$, and the
first and second spatial Fréchet derivatives $D_x \varphi$ and $D_x^2 \varphi$ (equivalently all
individual spatial partials $\partial_{x_i} \varphi$ and $\partial_{x_i} \partial_{x_j} \varphi$)
are jointly continuous on $[a, T] \times \mathbb{R}^N$. -/
@[expose] def IsTestFunction {N : ℕ} (a T : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn φ (Icc a T ×ˢ univ) ∧
  (∀ x, DifferentiableOn ℝ (fun t ↦ φ (t, x)) (Icc a T)) ∧
  ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ derivWithin (fun t ↦ φ (t, q.2)) (Icc a T) q.1)
    (Icc a T ×ˢ univ) ∧
  (∀ t ∈ Icc a T, ContDiff ℝ 2 (fun x ↦ φ (t, x))) ∧
  ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2)
    (Icc a T ×ˢ univ) ∧
  ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) q.2)
    (Icc a T ×ˢ univ) ∧
  ∃ K : Set (EuclideanSpace ℝ (Fin N)),
    IsCompact K ∧ ∀ t ∈ Icc a T, ∀ x ∉ K, φ (t, x) = 0

/-- Joint continuity of every first spatial partial derivative $\partial_{x_i} \varphi$ on
$Q_T = [a, T] \times \mathbb{R}^N$ for any $\varphi \in \Phi_T$. -/
theorem IsTestFunction.continuousOn_partial_x {N : ℕ} {a T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : IsTestFunction a T φ) (i : Fin N) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single i 1))
      (Icc a T ×ˢ univ) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
    hφ.2.2.2.2.1

/-- Joint continuity of every second spatial partial derivative
$\partial_{x_i} \partial_{x_j} \varphi$ on $Q_T = [a, T] \times \mathbb{R}^N$ for any
$\varphi \in \Phi_T$. -/
theorem IsTestFunction.continuousOn_partial2_x {N : ℕ} {a T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : IsTestFunction a T φ) (i j : Fin N) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) q.2
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Icc a T ×ˢ univ) :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1)).continuous).comp_continuousOn hφ.2.2.2.2.2.1

/-- Joint continuity of the spatial Laplacian $\Delta_x \varphi$ on
$Q_T = [a, T] \times \mathbb{R}^N$ for any $\varphi \in \Phi_T$. -/
theorem IsTestFunction.continuousOn_laplacian {N : ℕ} {a T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : IsTestFunction a T φ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ laplacian (fun x ↦ φ (q.1, x)) q.2)
      (Icc a T ×ˢ univ) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
  have hcongr : EqOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ laplacian (fun x ↦ φ (q.1, x)) q.2)
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        ∑ i : Fin N, inner ℝ
          (L (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) q.2
            (EuclideanSpace.single i 1)))
          (EuclideanSpace.single i 1))
      (Icc a T ×ˢ univ) := by
    intro q hq
    have hcd : ContDiff ℝ 2 (fun x ↦ φ (q.1, x)) := hφ.2.2.2.1 q.1 hq.1
    have hd1 : Differentiable ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) :=
      (hcd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hgrad_eq : gradient (fun x ↦ φ (q.1, x)) =
        fun y ↦ L (fderiv ℝ (fun x ↦ φ (q.1, x)) y) := by
      ext y
      simp [gradient, L]
    have hfderiv_grad :
        fderiv ℝ (gradient (fun x ↦ φ (q.1, x))) q.2 =
          L.comp (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) q.2) := by
      rw [hgrad_eq]
      exact (L.hasFDerivAt.comp q.2 (hd1 q.2).hasFDerivAt).fderiv
    simp [laplacian_def, hfderiv_grad]
  have hterm : ∀ i : Fin N, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        inner ℝ
          (L (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) q.2
            (EuclideanSpace.single i 1)))
          (EuclideanSpace.single i 1))
      (Icc a T ×ˢ univ) := fun i ↦
    ((L.continuous.comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1)).continuous).comp_continuousOn hφ.2.2.2.2.2.1).inner
      continuousOn_const
  have hsum : ∀ s : Finset (Fin N), ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        ∑ i ∈ s, inner ℝ
          (L (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) y) q.2
            (EuclideanSpace.single i 1)))
          (EuclideanSpace.single i 1))
      (Icc a T ×ˢ univ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _)
    | @insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hterm i).add ih
  exact ContinuousOn.congr (hsum Finset.univ) hcongr

private lemma continuousOn_muProfile {a T κ : ℝ} (ha : 0 < a) (haT : a < T) (hκ : 0 < κ) :
    ContinuousOn (muProfile a T κ) (Icc a T) := by
  have hT : 0 < T := ha.trans haT
  intro t ht
  rcases eq_or_lt_of_le ht.2 with hT_eq | hlt
  · rw [hT_eq, ContinuousWithinAt, muProfile_at_T hT hκ]
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (T / s)) (𝓝[Icc a T] T) (𝓝 0) := by
      have hdiv : Tendsto (fun s : ℝ ↦ T / s) (𝓝[Icc a T] T) (𝓝 (T / T)) :=
        tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hT.ne'
      rw [div_self hT.ne'] at hdiv
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have hrpow : Tendsto (fun s : ℝ ↦ (Real.log (T / s)) ^ κ) (𝓝[Icc a T] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hκ.ne'] using
        (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.comp hlog
    change Tendsto (fun x ↦ Real.log (T / a) ^ (-κ) * Real.log (T / x) ^ κ) (𝓝[Icc a T] T) (𝓝 0)
    simpa using hrpow.const_mul ((Real.log (T / a)) ^ (-κ))
  · have ht_pos : 0 < t := ha.trans_le ht.1
    have hlog_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr hlt)
    have hcont_at : ContinuousAt (muProfile a T κ) t := by
      change ContinuousAt (fun y ↦ Real.log (T / a) ^ (-κ) * Real.log (T / y) ^ κ) t
      fun_prop (disch := positivity)
    exact hcont_at.continuousWithinAt

private lemma hasDerivAt_muProfile_of_pos_lt {a T κ t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (muProfile a T κ)
      (-(κ * t⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - 1))) t := by
  have hT : 0 < T := ht0.trans htT
  have hlog_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht0).mpr htT)
  have hdiv_deriv : HasDerivAt (fun y : ℝ ↦ T / y) (-(T / t ^ 2)) t := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht0.ne').const_mul T
  have hlog_deriv : HasDerivAt (fun y : ℝ ↦ Real.log (T / y)) (-t⁻¹) t := by
    have h1 := (Real.hasDerivAt_log (div_ne_zero hT.ne' ht0.ne')).comp t hdiv_deriv
    have hval : (T / t)⁻¹ * -(T / t ^ 2) = -t⁻¹ := by field_simp [hT.ne', ht0.ne']
    rwa [hval] at h1
  have hrpow_deriv : HasDerivAt (fun y : ℝ ↦ (Real.log (T / y)) ^ κ)
      ((-t⁻¹) * κ * (Real.log (T / t)) ^ (κ - 1)) t :=
    hlog_deriv.rpow_const (p := κ) (Or.inl hlog_pos.ne')
  have heq : muProfile a T κ = fun y ↦ (Real.log (T / a)) ^ (-κ) * (Real.log (T / y)) ^ κ :=
    funext fun _ ↦ rfl
  rw [heq]
  convert hrpow_deriv.const_mul ((Real.log (T / a)) ^ (-κ)) using 1
  ring

private lemma hasDerivWithinAt_muProfile_at_T {a T κ : ℝ}
    (ha : 0 < a) (haT : a < T) (hκ : 1 < κ) :
    HasDerivWithinAt (muProfile a T κ) 0 (Icc a T) T := by
  have hT : 0 < T := ha.trans haT
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  have hTa_nn : 0 ≤ (Real.log (T / a)) ^ (-κ) :=
    Real.rpow_nonneg (Real.log_nonneg ((one_le_div ha).mpr haT.le)) _
  let M : ℝ := κ * a⁻¹ * (Real.log (T / a)) ^ (-κ)
  have hM_nn : 0 ≤ M := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ M * (Real.log (T / t)) ^ (κ - 1))
      (𝓝[Icc a T \ {T}] T) (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ T / t) (𝓝[Icc a T \ {T}] T) (𝓝 (T / T)) :=
      (tendsto_const_nhds (x := T)).div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hT.ne'
    rw [div_self hT.ne'] at hdiv
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (T / t)) (𝓝[Icc a T \ {T}] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have hrpow : Tendsto (fun t : ℝ ↦ (Real.log (T / t)) ^ (κ - 1))
        (𝓝[Icc a T \ {T}] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hκ1.ne'] using
        (Real.continuousAt_rpow_const 0 (κ - 1) (Or.inr hκ1.le)).tendsto.comp hlog
    simpa using hrpow.const_mul M
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨⟨hat, htT⟩, ht_ne⟩ := ht
  have ht_lt : t < T := lt_of_le_of_ne htT ht_ne
  have ht_pos : 0 < t := ha.trans_le hat
  have hcont_tT : ContinuousOn (muProfile a T κ) (Icc t T) :=
    (continuousOn_muProfile ha haT hκ0).mono (Icc_subset_Icc_left hat)
  let muDeriv : ℝ → ℝ := fun c ↦
    -(κ * c⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / c)) ^ (κ - 1))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (muProfile a T κ) muDeriv
    ht_lt hcont_tT
    (fun c hc ↦ hasDerivAt_muProfile_of_pos_lt (a := a) (ht_pos.trans hc.1) hc.2)
  have hc_pos : 0 < c := ht_pos.trans hc.1
  have hTc_nn : 0 ≤ (Real.log (T / c)) ^ (κ - 1) :=
    Real.rpow_nonneg (Real.log_nonneg ((one_le_div hc_pos).mpr hc.2.le)) _
  have hslope_eq : slope (muProfile a T κ) T t = muDeriv c := by
    rw [slope_def_field, ← neg_sub T t, ← neg_sub (muProfile a T κ T) (muProfile a T κ t),
      neg_div_neg_eq]
    exact hslope.symm
  have hmuDeriv_nn : 0 ≤ κ * c⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / c)) ^ (κ - 1) := by
    positivity
  rw [hslope_eq]
  change |-(κ * c⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / c)) ^ (κ - 1))| ≤ _
  rw [abs_neg, abs_of_nonneg hmuDeriv_nn]
  have hc_inv : c⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hat.trans hc.1.le)
  have hlog_le : (Real.log (T / c)) ^ (κ - 1) ≤ (Real.log (T / t)) ^ (κ - 1) := by
    refine Real.rpow_le_rpow
      (Real.log_nonneg ((one_le_div hc_pos).mpr hc.2.le))
      (Real.log_le_log (div_pos hT hc_pos) (div_le_div_of_nonneg_left hT.le ht_pos hc.1.le))
      hκ1.le
  calc κ * c⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / c)) ^ (κ - 1)
      ≤ κ * a⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - 1) := by gcongr
    _ = M * (Real.log (T / t)) ^ (κ - 1) := rfl

/-- **Verification that `phiTest a T κ ℓ ξ` belongs to $\Phi_T$ (`IsTestFunction a T`)**:
for $0 < a < T$, $\kappa > 1$, $\ell \ge 2$, and $R \in \mathbb{R}$, the separable space-time
profile $\varphi(t, x) = \eta(t)\,\xi(x)^\ell$ lies in $C^{1,2}_{t,x}(Q_T, \mathbb{R})$ with
compact spatial support contained in $\overline{B}_{2R}(0)$. -/
theorem isTestFunction_phiTest {N : ℕ} {a T κ R : ℝ} {ℓ : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : 0 < a) (haT : a < T) (hκ : 1 < κ) (hℓ : 2 ≤ ℓ)
    (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_supp : tsupport ξ ⊆ Metric.closedBall 0 (2 * R)) :
    IsTestFunction a T (phiTest a T κ ℓ ξ) := by
  have hT : 0 < T := ha.trans haT
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  let g : ℝ → ℝ := fun t ↦ -(κ * t⁻¹ * (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - 1))
  have hg_cont : ContinuousOn g (Icc a T) := by
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hdiv_cont : ContinuousAt (fun s : ℝ ↦ T / s) t :=
      continuousAt_const.div continuousAt_id ht_pos.ne'
    have hlog_cont : ContinuousAt (fun s : ℝ ↦ Real.log (T / s)) t :=
      (Real.continuousAt_log (div_ne_zero hT.ne' ht_pos.ne')).comp hdiv_cont
    have hrpow_cont : ContinuousAt (fun s : ℝ ↦ (Real.log (T / s)) ^ (κ - 1)) t :=
      (Real.continuousAt_rpow_const (Real.log (T / t)) (κ - 1) (Or.inr hκ1.le)).tendsto.comp
        hlog_cont
    have hg_at : ContinuousAt g t :=
      (((continuousAt_const.mul (continuousAt_inv₀ ht_pos.ne')).mul continuousAt_const).mul
        hrpow_cont).neg
    exact hg_at.continuousWithinAt
  have hmu_deriv : ∀ t ∈ Icc a T, HasDerivWithinAt (muProfile a T κ) (g t) (Icc a T) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with hT_eq | hlt
    · rw [hT_eq]
      have hgT : g T = 0 := by
        simp [g, div_self hT.ne', Real.log_one, Real.zero_rpow hκ1.ne']
      rw [hgT]
      exact hasDerivWithinAt_muProfile_at_T ha haT hκ
    · exact (hasDerivAt_muProfile_of_pos_lt (a := a) (ha.trans_le ht.1) hlt).hasDerivWithinAt
  let dη : ℝ → ℝ := fun t ↦ -(t ^ 2)⁻¹ * muProfile a T κ t + t⁻¹ * g t
  have heta_deriv : ∀ t ∈ Icc a T, HasDerivWithinAt (etaProfile a T κ) (dη t) (Icc a T) t := by
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hmul : HasDerivWithinAt (fun y : ℝ ↦ y⁻¹ * muProfile a T κ y) (dη t) (Icc a T) t :=
      ((hasDerivAt_inv ht_pos.ne').hasDerivWithinAt).mul (hmu_deriv t ht)
    exact hmul
  have hdη_cont : ContinuousOn dη (Icc a T) := by
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a T) := fun t ht ↦
      (continuousAt_inv₀ (ha.trans_le ht.1).ne').continuousWithinAt
    have hinv2_cont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Icc a T) := by
      intro t ht
      have hne : (t ^ 2) ≠ 0 := pow_ne_zero 2 (ha.trans_le ht.1).ne'
      have hat : ContinuousAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) t := by fun_prop (disch := exact hne)
      exact hat.continuousWithinAt
    exact (hinv2_cont.mul (continuousOn_muProfile ha haT hκ0)).add (hinv_cont.mul hg_cont)
  have heta_cont : ContinuousOn (etaProfile a T κ) (Icc a T) := by
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a T) := fun t ht ↦
      (continuousAt_inv₀ (ha.trans_le ht.1).ne').continuousWithinAt
    exact hinv_cont.mul (continuousOn_muProfile ha haT hκ0)
  have hξ_cont : Continuous ξ := hξ_cd.continuous
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (ξ y) ^ ℓ
  have hψ_cd : ContDiff ℝ ∞ ψ := hξ_cd.pow ℓ
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hψ_d1_cd : ContDiff ℝ 1 (fderiv ℝ ψ) :=
    hψ_cd.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hψ_d1_cont : Continuous (fderiv ℝ ψ) := hψ_d1_cd.continuous
  have hψ_d1_diff : Differentiable ℝ (fderiv ℝ ψ) := hψ_d1_cd.differentiable one_ne_zero
  have hψ_d2_cont : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    hψ_d1_cd.continuous_fderiv one_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Metric.closedBall 0 (2 * R), isCompact_closedBall _ _, ?_⟩
  · exact (heta_cont.comp continuousOn_fst fun _ (hq : _ ∈ Icc a T ×ˢ univ) ↦ hq.1).mul
      ((hξ_cont.pow ℓ).continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)
  · intro x
    exact fun t ht ↦ ((heta_deriv t ht).mul_const ((ξ x) ^ ℓ)).differentiableWithinAt
  · have hcongr : EqOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          derivWithin (fun t ↦ phiTest a T κ ℓ ξ (t, q.2)) (Icc a T) q.1)
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ dη q.1 * (ξ q.2) ^ ℓ)
        (Icc a T ×ˢ univ) := by
      intro q hq
      exact ((heta_deriv q.1 hq.1).mul_const ((ξ q.2) ^ ℓ)).derivWithin
        (uniqueDiffOn_Icc haT q.1 hq.1)
    refine ContinuousOn.congr ?_ hcongr
    exact (hdη_cont.comp continuousOn_fst fun _ (hq : _ ∈ Icc a T ×ˢ univ) ↦ hq.1).mul
      ((hξ_cont.pow ℓ).continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)
  · intro t _
    exact (contDiff_phiTest_space a T κ ℓ hξ_cd t).of_le (WithTop.coe_le_coe.mpr le_top)
  · have hcongr : EqOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          fderiv ℝ (fun x ↦ phiTest a T κ ℓ ξ (q.1, x)) q.2)
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ etaProfile a T κ q.1 • fderiv ℝ ψ q.2)
        (Icc a T ×ˢ univ) := by
      intro q _
      dsimp only
      have hphi_eq : (fun x ↦ phiTest a T κ ℓ ξ (q.1, x)) =
          fun x ↦ etaProfile a T κ q.1 * ψ x := rfl
      rw [hphi_eq]
      exact ((hψ_diff q.2).hasFDerivAt.const_mul (etaProfile a T κ q.1)).fderiv
    refine ContinuousOn.congr ?_ hcongr
    exact (heta_cont.comp continuousOn_fst fun _ (hq : _ ∈ Icc a T ×ˢ univ) ↦ hq.1).smul
      (hψ_d1_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)
  · have hcongr : EqOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ phiTest a T κ ℓ ξ (q.1, x)) y) q.2)
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          etaProfile a T κ q.1 • fderiv ℝ (fderiv ℝ ψ) q.2)
        (Icc a T ×ˢ univ) := by
      intro q _
      dsimp only
      have hf1_eq : (fun y ↦ fderiv ℝ (fun x ↦ phiTest a T κ ℓ ξ (q.1, x)) y) =
          fun y ↦ etaProfile a T κ q.1 • fderiv ℝ ψ y := by
        ext y v
        have hphi_eq : (fun x ↦ phiTest a T κ ℓ ξ (q.1, x)) =
            fun x ↦ etaProfile a T κ q.1 * ψ x := rfl
        rw [hphi_eq, ((hψ_diff y).hasFDerivAt.const_mul (etaProfile a T κ q.1)).fderiv]
      rw [hf1_eq]
      exact ((hψ_d1_diff q.2).hasFDerivAt.const_smul (etaProfile a T κ q.1)).fderiv
    refine ContinuousOn.congr ?_ hcongr
    exact (heta_cont.comp continuousOn_fst fun _ (hq : _ ∈ Icc a T ×ˢ univ) ↦ hq.1).smul
      (hψ_d2_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)
  · intro t _ x hx
    have hx_supp : x ∉ tsupport ξ := fun h ↦ hx (hξ_supp h)
    have h0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport hx_supp
    simp [phiTest_def, h0, zero_pow (by omega : ℓ ≠ 0)]

/-- **Definition 3.1**: $u : \mathbb{R} \times \mathbb{R}^N \to \mathbb{C}$
is a *global weak solution* to the initial value problem
$i^\alpha \mathcal{D}_{a|t}^\alpha u + \Delta u = \lambda (\ln(t/a))^\gamma |u|^p$ ($t > a$,
$x \in \mathbb{R}^N$), $u(a, x) = f(x)$, if:
(i) $u \in L^1_{\mathrm{loc}}([a, \infty) \times \mathbb{R}^N, \mathbb{C})$ and
    $(\ln(t/a))^\gamma |u|^p \in L^1_{\mathrm{loc}}([a, \infty) \times \mathbb{R}^N, \mathbb{R})$;
(ii) for all $T > 0$ and all $\varphi \in \Phi_T$, the coupled real-imaginary weak identities
    `(3.2)` and `(3.3)` hold with $r_\alpha = \cos(\pi \alpha / 2)$,
    $s_\alpha = \sin(\pi \alpha / 2)$, $(u_1, u_2) = (\Re u, \Im u)$,
    $(f_1, f_2) = (\Re f, \Im f)$, and $(\lambda_1, \lambda_2) = (\Re \lambda, \Im \lambda)$. -/
@[expose] def IsGlobalWeakSolution (N : ℕ) (a α : ℝ) (lam : ℂ) (γ p : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  LocallyIntegrableOn u (Ici a ×ˢ univ) ∧
  LocallyIntegrableOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p)
    (Ici a ×ˢ univ) ∧
  ∀ (T : ℝ), 0 < T → ∀ (φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ), IsTestFunction a T φ →
    let rα : ℝ := Real.cos (Real.pi * α / 2)
    let sα : ℝ := Real.sin (Real.pi * α / 2)
    let Jφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
      MeasureTheory.hadamardIntegralRight (1 - α) T (fun s ↦ s * φ (s, q.2)) q.1
    let dJφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
      deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * φ (r, q.2)) s) q.1
    (lam.re * (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        (∫ x, (rα * (f x).re - sα * (f x).im) * Jφ (a, x)) =
      (∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2) -
        (∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q)) ∧
    (lam.im * (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        (∫ x, (sα * (f x).re + rα * (f x).im) * Jφ (a, x)) =
      (∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2) -
        (∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q))

end WeakSolution

end Papers.arxiv_2201_11229
