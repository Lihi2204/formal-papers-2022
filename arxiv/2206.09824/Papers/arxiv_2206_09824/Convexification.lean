module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.Basic
public import Papers.arxiv_2206_09824.SmoothDomainBridge
public import PaperLib.Analysis.Sobolev.HilbertSpace.SupercriticalJet

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Carleman Convexification Functional and Fréchet Derivative

Formalizes the Carleman weighted mismatch functional $J_{\lambda, \eta}$ (Eq. (4.1),
`main.tex` lines 1070–1075), its Fréchet derivative `carlemanFunctionalFDeriv`, and Fréchet
differentiability of $J_{\lambda, \eta}$ on the supercritical Hilbert–Sobolev space $H^p(\Omega)$
($p > \lceil d/2 \rceil + 2$) for all dimensions $d \ge 1$.

## Main declarations

* `hp_two_le`, `hp_one_le`, `hp_d_lt_two_sub_two`, `hp_d_lt_two_sub_one`, `hp_d_lt_two`:
  supercritical Sobolev order arithmetic deduced from $\lceil d/2 \rceil + 2 < p$.
* `carlemanFunctional`, `carlemanFunctional_def`, `carlemanFunctional_nonneg`: the Carleman
  weighted volume mismatch, boundary Cauchy penalty, and $H^p(\Omega)$ Tikhonov regularization
  functional.
* `partialSF`, `gradPF`, `partialSF_mul_add_inner_gradPF_eq_fderiv`: partial derivatives
  $\partial_s F$ and $\nabla_{\mathbf{p}} F$ of the nonlinearity $F(\mathbf{x}, s, \mathbf{p})$.
* `carlemanFunctionalFDeriv`, `carlemanFunctionalFDeriv_apply`: continuous linear Fréchet
  derivative $DJ_{\lambda, \eta}(v) \in (H^p(\Omega))^*$.
* `theorem_4_1_frechet_deriv`: Fréchet differentiability of $J_{\lambda, \eta}$ on $H^p(\Omega)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 4: mismatch functional Eq. (4.1) (`carlemanFunctional`) and
  Theorem 4.1 Part 1 (`theorem_4_1_frechet_deriv`, `main.tex` lines 1086–1105).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open BoundedContinuousFunction Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  Sobolev TauCeti.PDE Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Supercritical Sobolev Order Arithmetic and Integrability Helpers -/

section Helpers

/-- Supercritical order bound `2 ≤ p` deduced from `⌈d / 2⌉₊ + 2 < p`. -/
theorem hp_two_le {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : 2 ≤ p :=
  (Sobolev.dim_lt_two_mul_sub_two_of_ceil_div_two_add_two_lt hp).1

/-- Supercritical order bound `1 ≤ p` deduced from `⌈d / 2⌉₊ + 2 < p`. -/
theorem hp_one_le {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : 1 ≤ p := by
  have := hp_two_le hp; omega

/-- Supercritical dimension bound `d < 2 * (p - 2)` deduced from `⌈d / 2⌉₊ + 2 < p`. -/
theorem hp_d_lt_two_sub_two {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * (p - 2) :=
  (Sobolev.dim_lt_two_mul_sub_two_of_ceil_div_two_add_two_lt hp).2

/-- Supercritical dimension bound `d < 2 * (p - 1)` deduced from `⌈d / 2⌉₊ + 2 < p`. -/
theorem hp_d_lt_two_sub_one {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * (p - 1) := by
  have := hp_d_lt_two_sub_two hp; omega

/-- Supercritical dimension bound `d < 2 * p` deduced from `⌈d / 2⌉₊ + 2 < p`. -/
theorem hp_d_lt_two {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * p := by
  have := hp_d_lt_two_sub_two hp; omega

private lemma continuousOn_carlemanWeight_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∉ closure Ω) (lam β : ℝ) :
    ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := by
  intro x hx
  have hne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  exact (contDiffAt_carlemanWeight lam β hne).continuousAt.continuousWithinAt

private lemma integrable_volume_of_continuousOn_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

/-- Compatibility between the `SobolevHk` `Inner` instance and
`InnerProductSpace.toInner`. -/
theorem sobolevHk_inner_eq_toInner {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : TopologicalSpace.Opens E} {k : ℕ} (u v : Sobolev.SobolevHk Ω k) :
    ⟪u, v⟫_ℝ = @Inner.inner ℝ (Sobolev.SobolevHk Ω k) InnerProductSpace.toInner u v := by
  have hcore := @norm_add_sq_real (Sobolev.SobolevHk Ω k) _ _ u v
  have h0 := Sobolev.SobolevHk.norm_sq_eq (u + v)
  have h1 := Sobolev.SobolevHk.norm_sq_eq u
  have h2 := Sobolev.SobolevHk.norm_sq_eq v
  rw [Sobolev.SobolevHk.toWkp_add, TauCeti.Wkp.value_add, norm_add_sq_real] at h0
  simp_rw [map_add, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
  have hind := Sobolev.SobolevHk.inner_def u v
  linarith

end Helpers

/-! ### Carleman Weighted Mismatch Functional -/

section Functional

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Carleman weighted mismatch functional on the supercritical Hilbert–Sobolev space
$H^p(\Omega)$: $J_{\lambda, \eta}(v) = \int_\Omega e^{2\lambda r^{-\beta}}
|-\epsilon_0 \Delta v + F(\mathbf{x}, v, \nabla v)|^2 \, d\mathbf{x}
+ \lambda^4 \int_{\partial\Omega} e^{2\lambda r^{-\beta}}
(|v|^2 + \|\nabla v\|^2) \, d\sigma(\mathbf{x}) + \eta \|v\|_{H^p(\Omega)}^2$. -/
def carlemanFunctional (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ lam β η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) : ℝ :=
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  (∫ x in Ω, carlemanWeight lam β x₀ x *
    (-ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
        hΩ_lip v x +
      F (x,
        Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
        Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip v x)) ^ 2) +
  lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
    (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| ^ 2 +
      ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip v x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
  η * ‖v‖ ^ 2

/-- Unfolding identity for `carlemanFunctional`. -/
theorem carlemanFunctional_def (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ lam β η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
    carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v =
      (∫ x in Ω, carlemanWeight lam β x₀ x *
        (-ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip v x +
          F (x,
            Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x)) ^ 2) +
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
        (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| ^ 2 +
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      η * ‖v‖ ^ 2) := by rfl

/-- Nonnegativity of `carlemanFunctional` for nonnegative regularization parameter `η ≥ 0`. -/
theorem carlemanFunctional_nonneg (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ lam β : ℝ) {η : ℝ} (hη : 0 ≤ η) (x₀ : EuclideanSpace ℝ (Fin d))
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    0 ≤ carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v := by
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  rw [carlemanFunctional_def]
  have h1 : 0 ≤ ∫ x in Ω, carlemanWeight lam β x₀ x *
      (-ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip v x +
        F (x,
          Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v x)) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (carlemanWeight_pos lam β x₀ x).le (sq_nonneg _)
  have h2 : 0 ≤ lam ^ 4 * ∫ x, carlemanWeight lam β x₀ x *
      (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| ^ 2 +
        ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip v x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    refine mul_nonneg (by positivity) (integral_nonneg fun x ↦ ?_)
    exact mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)
  have h3 : 0 ≤ η * ‖v‖ ^ 2 := mul_nonneg hη (sq_nonneg _)
  linarith

end Functional

/-! ### Partial Derivatives of `F` and Fréchet Derivative of `carlemanFunctional` -/

section FrechetDerivative

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Scalar partial derivative $\partial_s F(\mathbf{x}, s, \mathbf{p})$ with respect to the
second argument $s \in \mathbb{R}$. -/
def partialSF (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ F z (0, (1 : ℝ), 0)

private def inrGradDir :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (ℝ × EuclideanSpace ℝ (Fin d))).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))

/-- Gradient vector $\nabla_{\mathbf{p}} F(\mathbf{x}, s, \mathbf{p}) \in \mathbb{R}^d$ with
respect to the third argument $\mathbf{p} \in \mathbb{R}^d$. -/
def gradPF (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    ((fderiv ℝ F z).comp inrGradDir)

/-- Pairing identity:
$\partial_s F(z)\, \delta s + \langle \nabla_{\mathbf{p}} F(z), \delta \mathbf{p} \rangle
= \mathrm{D}F(z)(0, \delta s, \delta \mathbf{p})$. -/
theorem partialSF_mul_add_inner_gradPF_eq_fderiv
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))
    (δs : ℝ) (δp : EuclideanSpace ℝ (Fin d)) :
    partialSF F z * δs + ⟪gradPF F z, δp⟫_ℝ = fderiv ℝ F z (0, δs, δp) := by
  have h1 : ⟪gradPF F z, δp⟫_ℝ = fderiv ℝ F z (0, 0, δp) := by
    rw [gradPF, InnerProductSpace.toDual_symm_apply]
    rfl
  have h2 : partialSF F z * δs = fderiv ℝ F z (0, δs, 0) := by
    rw [partialSF, mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1
    ext <;> simp
  have hsum : ((0, δs, 0) : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) +
      (0, 0, δp) = (0, δs, δp) := by
    ext <;> simp
  rw [h2, h1, ← map_add, hsum]

private lemma continuous_partialSF
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (partialSF F) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0, (1 : ℝ), 0) :
    EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private lemma continuous_gradPF
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (gradPF F) := by
  have hcomp : Continuous (fun z ↦ (fderiv ℝ F z).comp inrGradDir) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
      inrGradDir).continuous.comp (hF.continuous_fderiv one_ne_zero)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hcomp

private def carlemanRes (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ : ℝ) (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip v x +
    F (x,
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)

private def carlemanLinRes (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ : ℝ) (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip h x +
    partialSF F (x,
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x) *
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x +
    ⟪gradPF F (x,
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x),
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x⟫_ℝ

private def carlemanBdryPair (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x *
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x +
    ⟪SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x,
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x⟫_ℝ

private def carlemanBdryEnergy (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| ^ 2 +
    ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x‖ ^ 2

private lemma exists_jet_closure_bound (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    ∃ C_jet > 0, ∀ (h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p), ∀ x ∈ closure Ω,
      |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x| ≤ C_jet * ‖h‖ ∧
      ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x‖ ≤
        C_jet * ‖h‖ ∧
      |SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip h x| ≤
        C_jet * ‖h‖ := by
  let T₀ := SobolevHk.valBCFCLM (Ω := ⟨Ω, hΩ.isOpen⟩) (hp_d_lt_two hp) hΩ_lip
  let T₁ := SobolevHk.gradBCFCLM (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip
  let T₂ := SobolevHk.laplacianBCFCLM (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip
  refine ⟨‖T₀‖ + ‖T₁‖ + ‖T₂‖ + 1, by positivity, fun h x hx ↦ ?_⟩
  have h0 : |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x| ≤ ‖T₀‖ * ‖h‖ := by
    rw [SobolevHk.evalOnClosure_eq_of_mem_closure (hp_d_lt_two hp) hΩ_lip h hx,
      ← Real.norm_eq_abs]
    exact ((T₀ h).norm_coe_le_norm ⟨x, hx⟩).trans (T₀.le_opNorm h)
  have h1 : ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x‖ ≤
      ‖T₁‖ * ‖h‖ := by
    rw [SobolevHk.gradOnClosure_eq_of_mem_closure
      (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h hx]
    exact ((T₁ h).norm_coe_le_norm ⟨x, hx⟩).trans (T₁.le_opNorm h)
  have h2 : |SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip h x| ≤
      ‖T₂‖ * ‖h‖ := by
    rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure
      (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip h hx, ← Real.norm_eq_abs]
    exact ((T₂ h).norm_coe_le_norm ⟨x, hx⟩).trans (T₂.le_opNorm h)
  have hn : 0 ≤ ‖h‖ := norm_nonneg h
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg T₀, norm_nonneg T₁, norm_nonneg T₂]

private lemma evalOnClosure_add {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hdk : d < 2 * k)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (u v : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.evalOnClosure hdk hΩ_lip (u + v) x =
      SobolevHk.evalOnClosure hdk hΩ_lip u x + SobolevHk.evalOnClosure hdk hΩ_lip v x := by
  rw [SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip (u + v) hx,
    SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip u hx,
    SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip v hx, map_add]
  rfl

private lemma gradOnClosure_add {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (u v : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip (u + v) x =
      SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip u x +
        SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip v x := by
  rw [SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip (u + v) hx,
    SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip u hx,
    SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip v hx, map_add]
  rfl

private lemma laplacianOnClosure_add {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (u v : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip (u + v) x =
      SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip u x +
        SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip v x := by
  rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip (u + v) hx,
    SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip u hx,
    SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip v hx, map_add]
  rfl

private lemma evalOnClosure_smul {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hdk : d < 2 * k)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (c : ℝ) (u : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.evalOnClosure hdk hΩ_lip (c • u) x =
      c * SobolevHk.evalOnClosure hdk hΩ_lip u x := by
  rw [SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip (c • u) hx,
    SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip u hx, map_smul]
  rfl

private lemma gradOnClosure_smul {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (c : ℝ) (u : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip (c • u) x =
      c • SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip u x := by
  rw [SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip (c • u) hx,
    SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip u hx, map_smul]
  rfl

private lemma laplacianOnClosure_smul {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (c : ℝ) (u : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip (c • u) x =
      c * SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip u x := by
  rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip (c • u) hx,
    SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip u hx, map_smul]
  rfl

private lemma evalOnClosure_sub {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hdk : d < 2 * k)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (u v : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.evalOnClosure hdk hΩ_lip (u - v) x =
      SobolevHk.evalOnClosure hdk hΩ_lip u x - SobolevHk.evalOnClosure hdk hΩ_lip v x := by
  rw [SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip (u - v) hx,
    SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip u hx,
    SobolevHk.evalOnClosure_eq_of_mem_closure hdk hΩ_lip v hx, map_sub]
  rfl

private lemma gradOnClosure_sub {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (u v : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip (u - v) x =
      SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip u x -
        SobolevHk.gradOnClosure hk1 hdk1 hΩ_lip v x := by
  rw [SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip (u - v) hx,
    SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip u hx,
    SobolevHk.gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ_lip v hx, map_sub]
  rfl

private lemma laplacianOnClosure_sub {Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (u v : Sobolev.SobolevHk Ω₀ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip (u - v) x =
      SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip u x -
        SobolevHk.laplacianOnClosure hk2 hdk2 hΩ_lip v x := by
  rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip (u - v) hx,
    SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip u hx,
    SobolevHk.laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ_lip v hx, map_sub]
  rfl

private lemma carlemanLinRes_add (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ : ℝ) (v h₁ h₂ : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    carlemanLinRes hΩ hΩ_lip hp F ε₀ v (h₁ + h₂) x =
      carlemanLinRes hΩ hΩ_lip hp F ε₀ v h₁ x +
        carlemanLinRes hΩ hΩ_lip hp F ε₀ v h₂ x := by
  rw [carlemanLinRes, carlemanLinRes, carlemanLinRes,
    laplacianOnClosure_add _ _ _ _ _ hx, evalOnClosure_add _ _ _ _ hx,
    gradOnClosure_add _ _ _ _ _ hx, inner_add_right]
  ring

private lemma carlemanLinRes_smul (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ c : ℝ) (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    carlemanLinRes hΩ hΩ_lip hp F ε₀ v (c • h) x =
      c * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x := by
  rw [carlemanLinRes, carlemanLinRes,
    laplacianOnClosure_smul _ _ _ _ _ hx, evalOnClosure_smul _ _ _ _ hx,
    gradOnClosure_smul _ _ _ _ _ hx, inner_smul_right]
  ring

private lemma carlemanBdryPair_add_right (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (v h₁ h₂ : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    carlemanBdryPair hΩ hΩ_lip hp v (h₁ + h₂) x =
      carlemanBdryPair hΩ hΩ_lip hp v h₁ x + carlemanBdryPair hΩ hΩ_lip hp v h₂ x := by
  rw [carlemanBdryPair, carlemanBdryPair, carlemanBdryPair,
    evalOnClosure_add _ _ _ _ hx, gradOnClosure_add _ _ _ _ _ hx, inner_add_right]
  ring

private lemma carlemanBdryPair_smul_right (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (c : ℝ)
    (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    carlemanBdryPair hΩ hΩ_lip hp v (c • h) x =
      c * carlemanBdryPair hΩ hΩ_lip hp v h x := by
  rw [carlemanBdryPair, carlemanBdryPair,
    evalOnClosure_smul _ _ _ _ hx, gradOnClosure_smul _ _ _ _ _ hx, inner_smul_right]
  ring

private lemma continuousOn_carlemanRes (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (ε₀ : ℝ) (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    ContinuousOn (carlemanRes hΩ hΩ_lip hp F ε₀ v) (closure Ω) := by
  have hv0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip v
  have hv1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v
  have hv2 := SobolevHk.continuousOn_laplacianOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip v
  exact (continuousOn_const.mul hv2).add
    (hF.comp_continuousOn (continuousOn_id.prodMk (hv0.prodMk hv1)))

private lemma continuousOn_carlemanLinRes (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ε₀ : ℝ) (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    ContinuousOn (carlemanLinRes hΩ hΩ_lip hp F ε₀ v h) (closure Ω) := by
  have hv0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip v
  have hv1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v
  have hh0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip h
  have hh1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h
  have hh2 := SobolevHk.continuousOn_laplacianOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip h
  have hz : ContinuousOn (fun x ↦ (x,
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))
      (closure Ω) := continuousOn_id.prodMk (hv0.prodMk hv1)
  exact (((continuousOn_const.mul hh2).add
    (((continuous_partialSF hF).comp_continuousOn hz).mul hh0)).add
    (((continuous_gradPF hF).comp_continuousOn hz).inner hh1))

private lemma continuousOn_carlemanBdryPair (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    ContinuousOn (carlemanBdryPair hΩ hΩ_lip hp v h) (closure Ω) := by
  have hv0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip v
  have hv1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v
  have hh0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip h
  have hh1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h
  exact (hv0.mul hh0).add (hv1.inner hh1)

private lemma continuousOn_carlemanBdryEnergy (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    ContinuousOn (carlemanBdryEnergy hΩ hΩ_lip hp v) (closure Ω) := by
  have hv0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip v
  have hv1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v
  exact (hv0.norm.pow 2).add (hv1.norm.pow 2)

private def carlemanFunctionalFDerivLinear (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ε₀ lam β η : ℝ)
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p →ₗ[ℝ] ℝ where
  toFun h :=
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
    2 * (∫ x in Ω, carlemanWeight lam β x₀ x *
      carlemanRes hΩ hΩ_lip hp F ε₀ v x * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x) +
    2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v h x
      ∂(TauCeti.PDE.surfaceMeasure Ω)) +
    2 * η * ⟪v, h⟫_ℝ
  map_add' h₁ h₂ := by
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
    have hw := continuousOn_carlemanWeight_closure hx₀ lam β
    have hR := continuousOn_carlemanRes hΩ hΩ_lip hp hF.continuous ε₀ v
    have hv1 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        carlemanRes hΩ hΩ_lip hp F ε₀ v x *
        carlemanLinRes hΩ hΩ_lip hp F ε₀ v h₁ x) Ω volume :=
      integrable_volume_of_continuousOn_closure hΩ
        ((hw.mul hR).mul (continuousOn_carlemanLinRes hΩ hΩ_lip hp hF ε₀ v h₁))
    have hv2 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        carlemanRes hΩ hΩ_lip hp F ε₀ v x *
        carlemanLinRes hΩ hΩ_lip hp F ε₀ v h₂ x) Ω volume :=
      integrable_volume_of_continuousOn_closure hΩ
        ((hw.mul hR).mul (continuousOn_carlemanLinRes hΩ hΩ_lip hp hF ε₀ v h₂))
    have hs1 : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        carlemanBdryPair hΩ hΩ_lip hp v h₁ x) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hw.mul (continuousOn_carlemanBdryPair hΩ hΩ_lip hp v h₁))
    have hs2 : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        carlemanBdryPair hΩ hΩ_lip hp v h₂ x) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hw.mul (continuousOn_carlemanBdryPair hΩ hΩ_lip hp v h₂))
    have hvol :
        (∫ x in Ω, carlemanWeight lam β x₀ x *
          carlemanRes hΩ hΩ_lip hp F ε₀ v x *
          carlemanLinRes hΩ hΩ_lip hp F ε₀ v (h₁ + h₂) x) =
        (∫ x in Ω, carlemanWeight lam β x₀ x *
          carlemanRes hΩ hΩ_lip hp F ε₀ v x * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h₁ x) +
        (∫ x in Ω, carlemanWeight lam β x₀ x *
          carlemanRes hΩ hΩ_lip hp F ε₀ v x * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h₂ x) := by
      rw [← integral_add hv1 hv2]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      rw [carlemanLinRes_add hΩ hΩ_lip hp F ε₀ v h₁ h₂ (subset_closure hxΩ)]
      ring
    have hbdry :
        (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v (h₁ + h₂) x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v h₁ x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v h₂ x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
      rw [← integral_add hs1 hs2]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      rw [carlemanBdryPair_add_right hΩ hΩ_lip hp v h₁ h₂ (frontier_subset_closure hxF)]
      ring
    dsimp only
    rw [hvol, hbdry, sobolevHk_inner_eq_toInner v (h₁ + h₂),
      sobolevHk_inner_eq_toInner v h₁, sobolevHk_inner_eq_toInner v h₂, inner_add_right]
    ring
  map_smul' c h := by
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
    have hvol :
        (∫ x in Ω, carlemanWeight lam β x₀ x *
          carlemanRes hΩ hΩ_lip hp F ε₀ v x *
          carlemanLinRes hΩ hΩ_lip hp F ε₀ v (c • h) x) =
        c * (∫ x in Ω, carlemanWeight lam β x₀ x *
          carlemanRes hΩ hΩ_lip hp F ε₀ v x * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      rw [carlemanLinRes_smul hΩ hΩ_lip hp F ε₀ c v h (subset_closure hxΩ)]
      ring
    have hbdry :
        (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v (c • h) x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        c * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v h x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      rw [carlemanBdryPair_smul_right hΩ hΩ_lip hp c v h (frontier_subset_closure hxF)]
      ring
    dsimp only [RingHom.id_apply, smul_eq_mul]
    rw [hvol, hbdry, sobolevHk_inner_eq_toInner v (c • h), sobolevHk_inner_eq_toInner v h,
      inner_smul_right]
    ring

private lemma exists_fderiv_bound (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ε₀ lam β η : ℝ)
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    ∃ C_op : ℝ, ∀ h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p,
      ‖carlemanFunctionalFDerivLinear hd hΩ hx₀ hp hF ε₀ lam β η v h‖ ≤ C_op * ‖h‖ := by
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_of_one_le hd hΩ
  obtain ⟨C_jet, _, hjet⟩ := exists_jet_closure_bound hΩ hΩ_lip hp
  have hv0 := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip v
  have hv1 := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v
  have hz : ContinuousOn (fun x ↦ (x,
      SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
      SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))
      (closure Ω) := continuousOn_id.prodMk (hv0.prodMk hv1)
  have hA_cont := (continuousOn_carlemanWeight_closure hx₀ lam β).mul
    (continuousOn_carlemanRes hΩ hΩ_lip hp hF.continuous ε₀ v)
  have hpS_cont := (continuous_partialSF hF).comp_continuousOn hz
  have hpG_cont := (continuous_gradPF hF).comp_continuousOn hz
  have hB_cont := (continuousOn_carlemanWeight_closure hx₀ lam β).mul (hv0.norm.add hv1.norm)
  obtain ⟨M_A, hM_A⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hA_cont
  obtain ⟨M_S, hM_S⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hpS_cont
  obtain ⟨M_G, hM_G⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hpG_cont
  obtain ⟨M_B, hM_B⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hB_cont
  let M_A' := max M_A 0
  let M_S' := max M_S 0
  let M_G' := max M_G 0
  let M_B' := max M_B 0
  let K_vol := M_A' * (|ε₀| + M_S' + M_G') * C_jet
  let K_bdry := M_B' * C_jet
  refine ⟨2 * (volume.real Ω * K_vol) + 2 * lam ^ 4 *
    ((TauCeti.PDE.surfaceMeasure Ω).real univ * K_bdry) + 2 * |η| * ‖v‖, fun h ↦ ?_⟩
  have hn : 0 ≤ ‖h‖ := norm_nonneg h
  have hvol_bound :
      ‖∫ x in Ω, carlemanWeight lam β x₀ x *
        carlemanRes hΩ hΩ_lip hp F ε₀ v x * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x‖ ≤
      (volume.real Ω * K_vol) * ‖h‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_le :
        (∫ x in Ω, ‖carlemanWeight lam β x₀ x *
          carlemanRes hΩ hΩ_lip hp F ε₀ v x * carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x‖) ≤
        ∫ _x in Ω, K_vol * ‖h‖ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrableOn_const (hs := hΩ.isBounded.measure_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      have hx := subset_closure hxΩ
      obtain ⟨h0, h1, h2⟩ := hjet h x hx
      have hA_le : ‖carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x‖ ≤ M_A' :=
        (hM_A x hx).trans (le_max_left _ _)
      have hS_le : ‖partialSF F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v x)‖ ≤ M_S' :=
        (hM_S x hx).trans (le_max_left _ _)
      have hG_le : ‖gradPF F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v x)‖ ≤ M_G' :=
        (hM_G x hx).trans (le_max_left _ _)
      have hlin_le : ‖carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x‖ ≤
          (|ε₀| + M_S' + M_G') * (C_jet * ‖h‖) := by
        rw [Real.norm_eq_abs, carlemanLinRes]
        have ht1 : |-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip h x| ≤ |ε₀| * (C_jet * ‖h‖) := by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have ht2 : |partialSF F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x) *
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x| ≤ M_S' * (C_jet * ‖h‖) := by
          rw [abs_mul]; exact mul_le_mul hS_le h0 (abs_nonneg _) (le_max_right _ _)
        have ht3 : |⟪gradPF F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x),
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip h x⟫_ℝ| ≤ M_G' * (C_jet * ‖h‖) := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          exact mul_le_mul hG_le h1 (norm_nonneg _) (le_max_right _ _)
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        linarith
      rw [norm_mul]
      calc ‖carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x‖ *
              ‖carlemanLinRes hΩ hΩ_lip hp F ε₀ v h x‖
          ≤ M_A' * ((|ε₀| + M_S' + M_G') * (C_jet * ‖h‖)) :=
            mul_le_mul hA_le hlin_le (norm_nonneg _) (le_max_right _ _)
        _ = K_vol * ‖h‖ := by dsimp [K_vol]; ring
    refine hint_le.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]; ring
  have hbdry_bound :
      ‖∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v h x
        ∂(TauCeti.PDE.surfaceMeasure Ω)‖ ≤
      ((TauCeti.PDE.surfaceMeasure Ω).real univ * K_bdry) * ‖h‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_le :
        (∫ x, ‖carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v h x‖
          ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
        ∫ _x, K_bdry * ‖h‖ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      have hx := frontier_subset_closure hxF
      obtain ⟨h0, h1, _⟩ := hjet h x hx
      have hB_le : ‖carlemanWeight lam β x₀ x *
          (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| +
            ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x‖)‖ ≤ M_B' :=
        (hM_B x hx).trans (le_max_left _ _)
      have hw_nonneg : 0 ≤ carlemanWeight lam β x₀ x := (carlemanWeight_pos lam β x₀ x).le
      have hB_eq : ‖carlemanWeight lam β x₀ x *
          (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| +
            ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x‖)‖ =
          carlemanWeight lam β x₀ x *
            (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| +
              ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                hΩ_lip v x‖) :=
        Real.norm_of_nonneg (mul_nonneg hw_nonneg (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nonneg]
      have hpair : |carlemanBdryPair hΩ hΩ_lip hp v h x| ≤
          (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| +
            ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x‖) * (C_jet * ‖h‖) := by
        rw [carlemanBdryPair]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have hp1 : |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| *
            |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x| ≤
            |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| * (C_jet * ‖h‖) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        have hp2 : |⟪SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x⟫_ℝ| ≤
            ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x‖ *
              (C_jet * ‖h‖) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        linarith
      calc carlemanWeight lam β x₀ x * |carlemanBdryPair hΩ hΩ_lip hp v h x|
          ≤ carlemanWeight lam β x₀ x *
              ((|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| +
                ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                  hΩ_lip v x‖) * (C_jet * ‖h‖)) :=
            mul_le_mul_of_nonneg_left hpair hw_nonneg
        _ = (carlemanWeight lam β x₀ x *
              (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x| +
                ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                  hΩ_lip v x‖)) * (C_jet * ‖h‖) := by ring
        _ ≤ M_B' * (C_jet * ‖h‖) :=
            mul_le_mul_of_nonneg_right (hB_eq ▸ hB_le) (by positivity)
        _ = K_bdry * ‖h‖ := by dsimp [K_bdry]; ring
    refine hint_le.trans_eq ?_
    rw [integral_const, smul_eq_mul]; ring
  have hinner_bound : ‖2 * η * ⟪v, h⟫_ℝ‖ ≤ (2 * |η| * ‖v‖) * ‖h‖ := by
    have habs : |⟪v, h⟫_ℝ| ≤ ‖v‖ * ‖h‖ := by
      rw [sobolevHk_inner_eq_toInner]
      exact abs_real_inner_le_norm v h
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_ofNat]
    calc 2 * |η| * |⟪v, h⟫_ℝ| ≤ 2 * |η| * (‖v‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (2 * |η| * ‖v‖) * ‖h‖ := by ring
  dsimp only [carlemanFunctionalFDerivLinear, LinearMap.coe_mk, AddHom.coe_mk]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul (2 : ℝ), norm_mul (2 * lam ^ 4)]
  have h2_norm : ‖(2 : ℝ)‖ = 2 := by norm_num
  have h2lam_norm : ‖2 * lam ^ 4‖ = 2 * lam ^ 4 := Real.norm_of_nonneg (by positivity)
  rw [h2_norm, h2lam_norm]
  have h1 := mul_le_mul_of_nonneg_left hvol_bound (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left hbdry_bound (by positivity : 0 ≤ 2 * lam ^ 4)
  linarith

/-- Continuous linear Fréchet derivative $DJ_{\lambda, \eta}(v) \in (H^p(\Omega))^*$ of the
Carleman weighted mismatch functional at $v \in H^p(\Omega)$. -/
def carlemanFunctionalFDeriv (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ε₀ lam β η : ℝ)
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p →L[ℝ] ℝ :=
  (carlemanFunctionalFDerivLinear hd hΩ hx₀ hp hF ε₀ lam β η v).mkContinuous
    (Classical.choose (exists_fderiv_bound hd hΩ hx₀ hp hF ε₀ lam β η v))
    (Classical.choose_spec (exists_fderiv_bound hd hΩ hx₀ hp hF ε₀ lam β η v))

/-- Evaluation formula for `carlemanFunctionalFDeriv`. -/
@[simp]
theorem carlemanFunctionalFDeriv_apply (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ε₀ lam β η : ℝ)
    (v h : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    carlemanFunctionalFDeriv hd hΩ hx₀ hp hF ε₀ lam β η v h =
      (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
      2 * (∫ x in Ω, carlemanWeight lam β x₀ x *
        (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip v x +
          F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x)) *
        (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip h x +
          partialSF F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x) *
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x +
          ⟪gradPF F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v x),
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip h x⟫_ℝ)) +
      2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
        (SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x *
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x +
          ⟪SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x⟫_ℝ)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      2 * η * ⟪v, h⟫_ℝ) := by
  rw [carlemanFunctionalFDeriv, LinearMap.mkContinuous_apply]
  rfl

private lemma carlemanFunctional_bregman_eq (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (ε₀ lam β η : ℝ)
    (u v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
    carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ u -
      carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v -
      carlemanFunctionalFDeriv hd hΩ hx₀ hp hF ε₀ lam β η v (u - v) =
    (∫ x in Ω, carlemanWeight lam β x₀ x *
      ((-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip (u - v) x +
        (F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x) -
         F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))) ^ 2 +
      2 * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
        (F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x) -
         F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x) -
         fderiv ℝ F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)
          (0,
           SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u - v) x,
           SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
             hΩ_lip (u - v) x)))) +
    lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp (u - v) x
      ∂(TauCeti.PDE.surfaceMeasure Ω)) +
    η * ‖u - v‖ ^ 2 := by
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  have hw := continuousOn_carlemanWeight_closure hx₀ lam β
  have hRu := continuousOn_carlemanRes hΩ hΩ_lip hp hF.continuous ε₀ u
  have hRv := continuousOn_carlemanRes hΩ hΩ_lip hp hF.continuous ε₀ v
  have hL := continuousOn_carlemanLinRes hΩ hΩ_lip hp hF ε₀ v (u - v)
  have hvol_u : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
      carlemanRes hΩ hΩ_lip hp F ε₀ u x ^ 2) Ω volume :=
    integrable_volume_of_continuousOn_closure hΩ (hw.mul (hRu.pow 2))
  have hvol_v : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
      carlemanRes hΩ hΩ_lip hp F ε₀ v x ^ 2) Ω volume :=
    integrable_volume_of_continuousOn_closure hΩ (hw.mul (hRv.pow 2))
  have hvol_d : IntegrableOn (fun x ↦ 2 * (carlemanWeight lam β x₀ x *
      carlemanRes hΩ hΩ_lip hp F ε₀ v x *
      carlemanLinRes hΩ hΩ_lip hp F ε₀ v (u - v) x)) Ω volume :=
    integrable_volume_of_continuousOn_closure hΩ (((hw.mul hRv).mul hL).const_mul 2)
  have hvol_eq :
      (∫ x in Ω, carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ u x ^ 2) -
      (∫ x in Ω, carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x ^ 2) -
      2 * (∫ x in Ω, carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
        carlemanLinRes hΩ hΩ_lip hp F ε₀ v (u - v) x) =
      ∫ x in Ω, carlemanWeight lam β x₀ x *
        ((-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip (u - v) x +
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))) ^ 2 +
        2 * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x) -
           fderiv ℝ F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)
            (0,
             SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u - v) x,
             SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
               hΩ_lip (u - v) x))) := by
    have hvol_uv : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        carlemanRes hΩ hΩ_lip hp F ε₀ u x ^ 2 -
        carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x ^ 2) Ω volume :=
      hvol_u.sub hvol_v
    rw [← integral_const_mul, ← integral_sub hvol_u hvol_v,
      ← integral_sub hvol_uv hvol_d]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
    have hx := subset_closure hxΩ
    have hres_diff : carlemanRes hΩ hΩ_lip hp F ε₀ u x - carlemanRes hΩ hΩ_lip hp F ε₀ v x =
        -ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip (u - v) x +
        (F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x) -
         F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)) := by
      simp only [carlemanRes, laplacianOnClosure_sub (Ω₀ := ⟨Ω, hΩ.isOpen⟩) _ _ _ _ _ hx]
      ring
    have hRu_eq : carlemanRes hΩ hΩ_lip hp F ε₀ u x =
        carlemanRes hΩ hΩ_lip hp F ε₀ v x +
          (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip (u - v) x +
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))) := by
      linarith [hres_diff]
    have hlin_eq : carlemanLinRes hΩ hΩ_lip hp F ε₀ v (u - v) x =
        -ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip (u - v) x +
        fderiv ℝ F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)
          (0,
           SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u - v) x,
           SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
             hΩ_lip (u - v) x) := by
      rw [carlemanLinRes, add_assoc, partialSF_mul_add_inner_gradPF_eq_fderiv]
    rw [hRu_eq, hlin_eq]
    ring
  have hb_u : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
      carlemanBdryEnergy hΩ hΩ_lip hp u x) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
      (hw.mul (continuousOn_carlemanBdryEnergy hΩ hΩ_lip hp u))
  have hb_v : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
      carlemanBdryEnergy hΩ hΩ_lip hp v x) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
      (hw.mul (continuousOn_carlemanBdryEnergy hΩ hΩ_lip hp v))
  have hb_d : Integrable (fun x ↦ 2 * (carlemanWeight lam β x₀ x *
      carlemanBdryPair hΩ hΩ_lip hp v (u - v) x)) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
      ((hw.mul (continuousOn_carlemanBdryPair hΩ hΩ_lip hp v (u - v))).const_mul 2)
  have hbdry_eq :
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp u x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) -
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp v x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) -
      2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v (u - v) x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp (u - v) x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    have hsplit :
        lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp u x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp v x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v (u - v) x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        lam ^ 4 * ((∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp u x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp v x
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        2 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v (u - v) x
          ∂(TauCeti.PDE.surfaceMeasure Ω))) := by ring
    rw [hsplit]
    congr 1
    have hb_uv : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        carlemanBdryEnergy hΩ hΩ_lip hp u x -
        carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp v x)
        (TauCeti.PDE.surfaceMeasure Ω) := hb_u.sub hb_v
    rw [← integral_const_mul, ← integral_sub hb_u hb_v, ← integral_sub hb_uv hb_d]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
    have hx := frontier_subset_closure hxF
    dsimp only [carlemanBdryEnergy, carlemanBdryPair]
    have hev : SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip u x =
        SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x +
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u - v) x := by
      rw [evalOnClosure_sub _ _ _ _ hx]; ring
    have hgr : SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip u x =
        SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x +
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip (u - v) x := by
      rw [gradOnClosure_sub _ _ _ _ _ hx]; abel
    rw [hev, hgr, norm_add_sq_real, sq_abs, sq_abs, sq_abs]
    ring
  have hnorm_eq : η * ‖u‖ ^ 2 - η * ‖v‖ ^ 2 - 2 * η * ⟪v, u - v⟫_ℝ = η * ‖u - v‖ ^ 2 := by
    have hu : u = v + (u - v) := (add_sub_cancel v u).symm
    have hsq : ‖v + (u - v)‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
      rw [sobolevHk_inner_eq_toInner]
      exact norm_add_sq_real v (u - v)
    calc η * ‖u‖ ^ 2 - η * ‖v‖ ^ 2 - 2 * η * ⟪v, u - v⟫_ℝ
        = η * ‖v + (u - v)‖ ^ 2 - η * ‖v‖ ^ 2 - 2 * η * ⟪v, u - v⟫_ℝ := by rw [← hu]
      _ = η * (‖v‖ ^ 2 + 2 * ⟪v, u - v⟫_ℝ + ‖u - v‖ ^ 2) - η * ‖v‖ ^ 2 -
            2 * η * ⟪v, u - v⟫_ℝ := by rw [hsq]
      _ = η * ‖u - v‖ ^ 2 := by ring
  rw [carlemanFunctional_def, carlemanFunctional_def, carlemanFunctionalFDeriv_apply]
  change (∫ x in Ω, carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ u x ^ 2) +
    lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp u x
      ∂(TauCeti.PDE.surfaceMeasure Ω)) + η * ‖u‖ ^ 2 -
    ((∫ x in Ω, carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x ^ 2) +
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp v x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) + η * ‖v‖ ^ 2) -
    (2 * (∫ x in Ω, carlemanWeight lam β x₀ x * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
        carlemanLinRes hΩ hΩ_lip hp F ε₀ v (u - v) x) +
      2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryPair hΩ hΩ_lip hp v (u - v) x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) + 2 * η * ⟪v, u - v⟫_ℝ) = _
  linarith [hvol_eq, hbdry_eq, hnorm_eq]

private lemma norm_prod_triple_le (δs : ℝ) (δp : EuclideanSpace ℝ (Fin d)) :
    ‖(((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
      EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖ ≤ |δs| + ‖δp‖ := by
  have h1 : ‖((δs, δp) : ℝ × EuclideanSpace ℝ (Fin d))‖ ≤ |δs| + ‖δp‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  rw [Prod.norm_def, norm_zero]
  exact max_le (by positivity) h1

private lemma hasDerivAt_segment_triple (x : EuclideanSpace ℝ (Fin d))
    (s : ℝ) (p : EuclideanSpace ℝ (Fin d)) (δs : ℝ) (δp : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (x, s + τ * δs, p + τ • δp))
      (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
        EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) t := by
  have hs : HasDerivAt (fun τ : ℝ ↦ s + τ * δs) δs t := by
    simpa using ((hasDerivAt_id t).mul_const δs).const_add s
  have hp : HasDerivAt (fun τ : ℝ ↦ p + τ • δp) δp t := by
    simpa using ((hasDerivAt_id t).smul_const δp).const_add p
  exact (hasDerivAt_const t x).prodMk (hs.prodMk hp)

/-- For any smooth bounded domain $\Omega \subset \mathbb{R}^d$ ($d \ge 1$),
$x_0 \notin \overline{\Omega}$, $p > \lceil d/2 \rceil + 2$, $F \in C^2$, and real parameters
$\varepsilon_0, \lambda, \beta, \eta \in \mathbb{R}$, the Carleman weighted mismatch functional
`carlemanFunctional` is Fréchet differentiable on $H^p(\Omega)$ with Fréchet derivative
`carlemanFunctionalFDeriv`. -/
theorem theorem_4_1_frechet_deriv (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) (ε₀ lam β η : ℝ)
    (v : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    HasFDerivAt (carlemanFunctional hd hΩ hp F ε₀ lam β η x₀)
      (carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by norm_num)) ε₀ lam β η v) v := by
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_of_one_le hd hΩ
  obtain ⟨C_jet, hC_jet_pos, hjet⟩ := exists_jet_closure_bound hΩ hΩ_lip hp
  have hv0_cont := SobolevHk.continuousOn_evalOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_d_lt_two hp) hΩ_lip v
  have hv1_cont := SobolevHk.continuousOn_gradOnClosure (Ω := ⟨Ω, hΩ.isOpen⟩)
    (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v
  have hw_cont := continuousOn_carlemanWeight_closure hx₀ lam β
  have hRv_cont := continuousOn_carlemanRes hΩ hΩ_lip hp hF.continuous ε₀ v
  obtain ⟨B₀, hB₀⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hv0_cont
  obtain ⟨B₁, hB₁⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hv1_cont
  obtain ⟨Mw, hMw⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hw_cont
  obtain ⟨MR, hMR⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hRv_cont
  let B₀' := max B₀ 0 + 1
  let B₁' := max B₁ 0 + 1
  let Mw' := max Mw 0
  let MR' := max MR 0
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) :=
    closure Ω ×ˢ (Set.Icc (-B₀') B₀' ×ˢ Metric.closedBall 0 B₁')
  have hK_comp : IsCompact K :=
    hΩ.isBounded.isCompact_closure.prod (isCompact_Icc.prod (isCompact_closedBall 0 B₁'))
  have hDF_ucont : UniformContinuousOn (fderiv ℝ F) K :=
    hK_comp.uniformContinuousOn_of_continuous (hF1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨L₁_raw, hL₁_raw⟩ := hK_comp.exists_bound_of_continuousOn
    (hF1.continuous_fderiv one_ne_zero).continuousOn
  let L₁ := max L₁_raw 0
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let C_bdry2 := Mw' * (2 * C_jet ^ 2)
  let C_vol2 := Mw' * (|ε₀| * C_jet + 2 * L₁ * C_jet) ^ 2
  let C_vol1 := Mw' * (4 * (|ε₀| * C_jet + 2 * L₁ * C_jet) * C_jet + 4 * MR' * C_jet)
  let C_quad := volume.real Ω * C_vol2 +
    lam ^ 4 * ((TauCeti.PDE.surfaceMeasure Ω).real univ * C_bdry2) + |η|
  let C_lin := volume.real Ω * C_vol1 + 1
  let ε₁ := ε / (2 * C_lin)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hDF_ucont ε₁ hε₁
  let δ := min (1 / (2 * C_jet)) (min (δ₁ / (4 * C_jet)) (ε / (2 * (C_quad + 1))))
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, by positivity, fun y hy ↦ ?_⟩
  let h := y - v
  have hnorm_h : ‖h‖ < δ := by simpa [h, dist_eq_norm] using hy
  have hn_nonneg : 0 ≤ ‖h‖ := norm_nonneg h
  have h_small1 : C_jet * ‖h‖ ≤ 1 / 2 := by
    have h1 : ‖h‖ ≤ 1 / (2 * C_jet) := hnorm_h.le.trans (min_le_left _ _)
    calc C_jet * ‖h‖ ≤ C_jet * (1 / (2 * C_jet)) := mul_le_mul_of_nonneg_left h1 hC_jet_pos.le
      _ = 1 / 2 := by field_simp [hC_jet_pos.ne']
  have h_small2 : 2 * C_jet * ‖h‖ < δ₁ := by
    have h1 : ‖h‖ < δ₁ / (4 * C_jet) :=
      hnorm_h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc 2 * C_jet * ‖h‖ < 2 * C_jet * (δ₁ / (4 * C_jet)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = δ₁ / 2 := by field_simp [hC_jet_pos.ne']; ring
      _ < δ₁ := half_lt_self hδ₁_pos
  have h_small3 : (C_quad + 1) * ‖h‖ ≤ ε / 2 := by
    have h1 : ‖h‖ ≤ ε / (2 * (C_quad + 1)) :=
      hnorm_h.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc (C_quad + 1) * ‖h‖ ≤ (C_quad + 1) * (ε / (2 * (C_quad + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : C_quad + 1 ≠ 0)]
  rw [Real.norm_eq_abs, carlemanFunctional_bregman_eq hd hΩ hx₀ hp hF1]
  have h_pt_vol : ∀ x ∈ closure Ω,
      ‖carlemanWeight lam β x₀ x *
        ((-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip h x +
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip y x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip y x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))) ^ 2 +
        2 * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip y x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip y x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x) -
           fderiv ℝ F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)
            (0,
             SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x,
             SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
               hΩ_lip h x)))‖ ≤
      (C_vol2 * ‖h‖ + C_vol1 * ε₁) * ‖h‖ := by
    intro x hx
    obtain ⟨h0, h1, h2⟩ := hjet h x hx
    let s₀ := SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x
    let p₀ := SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x
    let δs := SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x
    let δp := SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip h x
    let γ : ℝ → EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) :=
      fun τ ↦ (x, s₀ + τ * δs, p₀ + τ • δp)
    have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ K := fun τ hτ ↦ by
      dsimp only [γ]
      refine ⟨hx, abs_le.mp ?_, mem_closedBall_zero_iff.mpr ?_⟩
      · have hs₀ : |s₀| ≤ B₀ := Real.norm_eq_abs _ ▸ hB₀ x hx
        have ht1 : |τ * δs| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hτ.1]
          calc τ * |δs| ≤ 1 * (C_jet * ‖h‖) := mul_le_mul hτ.2 h0 (abs_nonneg _) zero_le_one
            _ ≤ 1 := by linarith
        have hs₀' : |s₀| ≤ max B₀ 0 := hs₀.trans (le_max_left _ _)
        dsimp [B₀']
        linarith [(abs_add_le s₀ (τ * δs)).trans (add_le_add hs₀' ht1)]
      · have hp₀ : ‖p₀‖ ≤ B₁ := hB₁ x hx
        have hpt : ‖τ • δp‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hτ.1]
          calc τ * ‖δp‖ ≤ 1 * (C_jet * ‖h‖) := mul_le_mul hτ.2 h1 (norm_nonneg _) zero_le_one
            _ ≤ 1 := by linarith
        have hp₀' : ‖p₀‖ ≤ max B₁ 0 := hp₀.trans (le_max_left _ _)
        dsimp [B₁']
        linarith [(norm_add_le p₀ (τ • δp)).trans (add_le_add hp₀' hpt)]
    have hγ1 : γ 1 = (x,
        SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip y x,
        SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip y x) := by
      dsimp [γ, s₀, p₀, δs, δp, h]
      rw [one_mul, one_smul, evalOnClosure_sub _ _ _ _ hx, gradOnClosure_sub _ _ _ _ _ hx]
      ext <;> simp [add_sub_cancel]
    have hγ0 : γ 0 = (x, s₀, p₀) := by simp [γ]
    have hδ_norm : ‖(((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
        EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖ ≤ 2 * C_jet * ‖h‖ :=
      (norm_prod_triple_le δs δp).trans (by linarith)
    have hDF_close : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ F (γ τ) - fderiv ℝ F (γ 0)‖ ≤ ε₁ := by
      intro τ hτ
      have hdist : dist (γ τ) (γ 0) < δ₁ := by
        rw [dist_eq_norm]
        have hdiff : γ τ - γ 0 = τ • (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
            EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) := by
          ext <;> simp [γ]
        rw [hdiff, norm_smul, Real.norm_of_nonneg hτ.1]
        calc τ * ‖(((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
              EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖
            ≤ 1 * (2 * C_jet * ‖h‖) := mul_le_mul hτ.2 hδ_norm (norm_nonneg _) zero_le_one
          _ < δ₁ := by linarith
      rw [← dist_eq_norm]
      exact (hδ₁ (γ τ) (hγ_mem τ hτ) (γ 0) (hγ_mem 0 ⟨le_rfl, zero_le_one⟩) hdist).le
    have hΔF : |F (γ 1) - F (γ 0)| ≤ 2 * L₁ * C_jet * ‖h‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := F ∘ γ)
        (f' := fun τ ↦ fderiv ℝ F (γ τ)
          (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
            EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)))
        (s := Set.Icc (0 : ℝ) 1) (C := 2 * L₁ * C_jet * ‖h‖)
        (fun τ _ ↦ ((hF1.differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ
          (hasDerivAt_segment_triple x s₀ p₀ δs δp τ)).hasDerivWithinAt)
        (fun τ hτ ↦ by
          have h1' : ‖fderiv ℝ F (γ τ)‖ ≤ L₁ :=
            (hL₁_raw (γ τ) (hγ_mem τ hτ)).trans (le_max_left _ _)
          calc ‖fderiv ℝ F (γ τ) (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
                EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖
              ≤ ‖fderiv ℝ F (γ τ)‖ * ‖(((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
                  EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ L₁ * (2 * C_jet * ‖h‖) :=
                mul_le_mul h1' hδ_norm (norm_nonneg _) (le_max_right _ _)
            _ = 2 * L₁ * C_jet * ‖h‖ := by ring)
        (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa [Real.norm_eq_abs] using hmvt
    let g : ℝ → ℝ := fun τ ↦ F (γ τ) - τ * fderiv ℝ F (γ 0)
      (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
        EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))
    have hrem : |F (γ 1) - F (γ 0) - fderiv ℝ F (γ 0)
        (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
          EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))| ≤
        2 * C_jet * ε₁ * ‖h‖ := by
      have hg_eq : g 1 - g 0 = F (γ 1) - F (γ 0) - fderiv ℝ F (γ 0)
          (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
            EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) := by
        dsimp only [g]
        ring
      rw [← hg_eq]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g)
        (f' := fun τ ↦ (fderiv ℝ F (γ τ) - fderiv ℝ F (γ 0))
          (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
            EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)))
        (s := Set.Icc (0 : ℝ) 1) (C := 2 * C_jet * ε₁ * ‖h‖)
        (fun τ _ ↦ by
          have hd1 := ((hF1.differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ
            (hasDerivAt_segment_triple x s₀ p₀ δs δp τ))
          have hd2 := (hasDerivAt_id τ).mul_const (fderiv ℝ F (γ 0)
            (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
              EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)))
          refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
          simp)
        (fun τ hτ ↦
          calc ‖(fderiv ℝ F (γ τ) - fderiv ℝ F (γ 0))
                (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
                  EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖
              ≤ ‖fderiv ℝ F (γ τ) - fderiv ℝ F (γ 0)‖ *
                  ‖(((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
                    EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ε₁ * (2 * C_jet * ‖h‖) :=
                mul_le_mul (hDF_close τ hτ) hδ_norm (norm_nonneg _) hε₁.le
            _ = 2 * C_jet * ε₁ * ‖h‖ := by ring)
        (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa [Real.norm_eq_abs] using hmvt
    rw [← hγ1, ← hγ0]
    have hw_le : ‖carlemanWeight lam β x₀ x‖ ≤ Mw' := (hMw x hx).trans (le_max_left _ _)
    have hR_le : ‖carlemanRes hΩ hΩ_lip hp F ε₀ v x‖ ≤ MR' := (hMR x hx).trans (le_max_left _ _)
    have hsq_term : |-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
        hΩ_lip h x + (F (γ 1) - F (γ 0))| ≤ (|ε₀| * C_jet + 2 * L₁ * C_jet) * ‖h‖ := by
      have ht1 : |-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip h x| ≤ |ε₀| * (C_jet * ‖h‖) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have htri := (abs_add_le _ _).trans (add_le_add ht1 hΔF)
      linarith
    have hsq_term2 : (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
        hΩ_lip h x + (F (γ 1) - F (γ 0))) ^ 2 ≤
        ((|ε₀| * C_jet + 2 * L₁ * C_jet) * ‖h‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsq_term 2
    have hcross : |2 * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
        (F (γ 1) - F (γ 0) - fderiv ℝ F (γ 0)
          (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
            EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)))| ≤
        (4 * MR' * C_jet) * ε₁ * ‖h‖ := by
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      have hR_abs : |carlemanRes hΩ hΩ_lip hp F ε₀ v x| ≤ MR' := by
        simpa [Real.norm_eq_abs] using hR_le
      calc 2 * |carlemanRes hΩ hΩ_lip hp F ε₀ v x| * |F (γ 1) - F (γ 0) - _|
          ≤ 2 * MR' * (2 * C_jet * ε₁ * ‖h‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_abs zero_le_two) hrem
              (abs_nonneg _) (by positivity)
        _ = (4 * MR' * C_jet) * ε₁ * ‖h‖ := by ring
    rw [Real.norm_eq_abs] at hw_le
    rw [norm_mul, Real.norm_eq_abs (carlemanWeight lam β x₀ x)]
    have hinner_abs : |(-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip h x + (F (γ 1) - F (γ 0))) ^ 2 +
        2 * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
          (F (γ 1) - F (γ 0) - fderiv ℝ F (γ 0)
            (((0 : EuclideanSpace ℝ (Fin d)), δs, δp) :
              EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)))| ≤
        ((|ε₀| * C_jet + 2 * L₁ * C_jet) ^ 2 * ‖h‖ + (4 * MR' * C_jet) * ε₁) * ‖h‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      have hpow : ((|ε₀| * C_jet + 2 * L₁ * C_jet) * ‖h‖) ^ 2 =
          (|ε₀| * C_jet + 2 * L₁ * C_jet) ^ 2 * ‖h‖ * ‖h‖ := by ring
      linarith
    calc |carlemanWeight lam β x₀ x| * |_|
        ≤ Mw' * (((|ε₀| * C_jet + 2 * L₁ * C_jet) ^ 2 * ‖h‖ + (4 * MR' * C_jet) * ε₁) * ‖h‖) :=
          mul_le_mul hw_le hinner_abs (abs_nonneg _) (le_max_right _ _)
      _ ≤ (C_vol2 * ‖h‖ + C_vol1 * ε₁) * ‖h‖ := by
          dsimp [C_vol2, C_vol1]
          have hnonneg : 0 ≤ Mw' * (4 * (|ε₀| * C_jet + 2 * L₁ * C_jet) * C_jet * ε₁ * ‖h‖) := by
            have : 0 ≤ Mw' := le_max_right _ _
            positivity
          linarith
  have h_pt_bdry : ∀ x ∈ closure Ω,
      ‖carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp h x‖ ≤
        (C_bdry2 * ‖h‖) * ‖h‖ := by
    intro x hx
    obtain ⟨h0, h1, _⟩ := hjet h x hx
    have hw_le : |carlemanWeight lam β x₀ x| ≤ Mw' :=
      (Real.norm_eq_abs _ ▸ hMw x hx).trans (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs (carlemanWeight lam β x₀ x), Real.norm_eq_abs]
    have hE : |carlemanBdryEnergy hΩ hΩ_lip hp h x| ≤ 2 * C_jet ^ 2 * ‖h‖ * ‖h‖ := by
      rw [carlemanBdryEnergy, abs_of_nonneg (by positivity)]
      have hs1 : |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x| ^ 2 ≤ (C_jet * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hs2 : ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip h x‖ ^ 2 ≤ (C_jet * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [show (C_jet * ‖h‖) ^ 2 + (C_jet * ‖h‖) ^ 2 = 2 * C_jet ^ 2 * ‖h‖ * ‖h‖ by ring]
    calc |carlemanWeight lam β x₀ x| * |carlemanBdryEnergy hΩ hΩ_lip hp h x|
        ≤ Mw' * (2 * C_jet ^ 2 * ‖h‖ * ‖h‖) :=
          mul_le_mul hw_le hE (abs_nonneg _) (le_max_right _ _)
      _ = (C_bdry2 * ‖h‖) * ‖h‖ := by dsimp [C_bdry2]; ring
  have hvol_int_bound :
      ‖∫ x in Ω, carlemanWeight lam β x₀ x *
        ((-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip h x +
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip y x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip y x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x))) ^ 2 +
        2 * carlemanRes hΩ hΩ_lip hp F ε₀ v x *
          (F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip y x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip y x) -
           F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x) -
           fderiv ℝ F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip v x)
            (0,
             SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip h x,
             SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
               hΩ_lip h x)))‖ ≤
      (volume.real Ω * (C_vol2 * ‖h‖ + C_vol1 * ε₁)) * ‖h‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (C := (C_vol2 * ‖h‖ + C_vol1 * ε₁) * ‖h‖)
        (hs := hΩ.isBounded.measure_lt_top.ne)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      exact h_pt_vol x (subset_closure hxΩ)
    · rw [setIntegral_const, smul_eq_mul]; ring
  have hbdry_int_bound :
      ‖lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp h x
        ∂(TauCeti.PDE.surfaceMeasure Ω))‖ ≤
      (lam ^ 4 * ((TauCeti.PDE.surfaceMeasure Ω).real univ * C_bdry2) * ‖h‖) * ‖h‖ := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ lam ^ 4)]
    have h1 : ‖∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp h x
        ∂(TauCeti.PDE.surfaceMeasure Ω)‖ ≤
        ((TauCeti.PDE.surfaceMeasure Ω).real univ * (C_bdry2 * ‖h‖)) * ‖h‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const ((C_bdry2 * ‖h‖) * ‖h‖)) ?_).trans_eq ?_
      · filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
        exact h_pt_bdry x (frontier_subset_closure hxF)
      · rw [integral_const, smul_eq_mul]; ring
    calc lam ^ 4 * ‖∫ x, carlemanWeight lam β x₀ x * carlemanBdryEnergy hΩ hΩ_lip hp h x
          ∂(TauCeti.PDE.surfaceMeasure Ω)‖
        ≤ lam ^ 4 * (((TauCeti.PDE.surfaceMeasure Ω).real univ * (C_bdry2 * ‖h‖)) * ‖h‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (lam ^ 4 * ((TauCeti.PDE.surfaceMeasure Ω).real univ * C_bdry2) * ‖h‖) * ‖h‖ := by ring
  have hnorm_bound : |η * ‖h‖ ^ 2| ≤ (|η| * ‖h‖) * ‖h‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]
    exact le_of_eq (by ring)
  rw [Real.norm_eq_abs] at hvol_int_bound hbdry_int_bound
  have hC_lin_eq : C_lin * ε₁ = ε / 2 := by
    dsimp [ε₁]
    field_simp [(by positivity : C_lin ≠ 0)]
  have htot :
      (volume.real Ω * (C_vol2 * ‖h‖ + C_vol1 * ε₁)) * ‖h‖ +
      (lam ^ 4 * ((TauCeti.PDE.surfaceMeasure Ω).real univ * C_bdry2) * ‖h‖) * ‖h‖ +
      (|η| * ‖h‖) * ‖h‖ ≤ ε * ‖h‖ := by
    have h1 : (volume.real Ω * (C_vol2 * ‖h‖ + C_vol1 * ε₁)) * ‖h‖ +
        (lam ^ 4 * ((TauCeti.PDE.surfaceMeasure Ω).real univ * C_bdry2) * ‖h‖) * ‖h‖ +
        (|η| * ‖h‖) * ‖h‖ =
        (C_quad * ‖h‖ + (volume.real Ω * C_vol1) * ε₁) * ‖h‖ := by
      dsimp [C_quad]; ring
    have h2 : C_quad * ‖h‖ + (volume.real Ω * C_vol1) * ε₁ ≤ ε / 2 + ε / 2 := by
      have ha : C_quad * ‖h‖ ≤ (C_quad + 1) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hn_nonneg
      have hb : (volume.real Ω * C_vol1) * ε₁ ≤ C_lin * ε₁ :=
        mul_le_mul_of_nonneg_right (by dsimp [C_lin]; linarith) hε₁.le
      linarith
    rw [h1]
    calc (C_quad * ‖h‖ + (volume.real Ω * C_vol1) * ε₁) * ‖h‖
        ≤ (ε / 2 + ε / 2) * ‖h‖ := mul_le_mul_of_nonneg_right h2 hn_nonneg
      _ = ε * ‖h‖ := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith [hvol_int_bound, hbdry_int_bound, hnorm_bound, htot]

end FrechetDerivative

end Papers.arxiv_2206_09824
