module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Šindelka, Pavel Stránský, Pavel
   Cejnar, "Equations of motion governing the dynamics of the exceptional points of
   parameterically dependent nonhermitian Hamiltonians", arXiv:2212.14804 (v1),
   https://arxiv.org/abs/2212.14804, DOI: https://doi.org/10.1088/1751-8121/acc0ea. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Exceptional Point Equations of Motion

Core mathematical definitions and preliminary lemmas for Sections 1 and 2.1 of Šindelka, Stránský,
and Cejnar (2022), `arXiv:2212.14804v1`, governing exceptional points (EPs) of complex symmetric
parameter-dependent Hamiltonians.

## Main declarations

* `Papers.arxiv_2212_14804.augmentedHamiltonian`: the switching-parameter Hamiltonian
  $\hat{H}(\lambda, \delta) = \hat{H}_0 + \lambda \hat{V}_0 + \lambda \delta \hat{V}_1$.
* `Papers.arxiv_2212_14804.HasPartialsAt`: joint Fréchet differentiability of a matrix family
  $H : \mathbb{C} \times \mathbb{R} \to M_N(\mathbb{C})$ with specified $\mathbb{C}$-partial
  derivative $\partial_\lambda H$ and $\mathbb{R}$-partial derivative $\partial_\delta H$.
* `Papers.arxiv_2212_14804.BinaryEPBasis`: the seven fundamental eigensolution quantities
  $(\tilde{E}_m, |\tilde{c}_m), |\tilde{b}_m), f_m, E_j, |c_j))$ satisfying the eigenvalue,
  complementary Jordan-chain, $c$-biorthogonality, and closure identities for $M$ binary EPs and
  $N - 2M$ ordinary eigenstates.
* `Papers.arxiv_2212_14804.BinaryEPBasis.closure_mulVec`: vector expansion from closure.
* `Papers.arxiv_2212_14804.BinaryEPBasis.rescale`: rescaling invariance under nonzero factors
  $g_m \ne 0$.

## Source correspondence

* `jpa-paper.tex:77-96` (`\label{hat-H-lambda-take-1}`–`\label{hat-H-lambda-take-3}`)
* `jpa-paper.tex:125-232` (`\label{H-delta-def}`–`\label{entities}`)

## Formalization notes

None in Sections 1–2.1 (see `README.md`, `## Formalization Notes`, for Appendix A indexing notes).
-/

public section

namespace Papers.arxiv_2212_14804

open scoped Matrix

section AugmentedHamiltonian

variable {N : ℕ}

/-- The switching-parameter Hamiltonian
$\hat{H}(\lambda, \delta) = \hat{H}_0 + \lambda \hat{V}_0 + \lambda \delta \hat{V}_1$
interpolating between $\hat{H}_0 + \lambda \hat{V}_0$ at $\delta = 0$ and
$\hat{H}_0 + \lambda (\hat{V}_0 + \hat{V}_1)$ at $\delta = 1$. -/
def augmentedHamiltonian (H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) (delta : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  H₀ + lam • V₀ + (lam * (delta : ℂ)) • V₁

theorem augmentedHamiltonian_def (H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) (delta : ℝ) :
    augmentedHamiltonian H₀ V₀ V₁ lam delta =
      H₀ + lam • V₀ + (lam * (delta : ℂ)) • V₁ := by
  rw [augmentedHamiltonian]

@[simp]
theorem augmentedHamiltonian_zero (H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) :
    augmentedHamiltonian H₀ V₀ V₁ lam 0 = H₀ + lam • V₀ := by
  simp [augmentedHamiltonian]

@[simp]
theorem augmentedHamiltonian_one (H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) :
    augmentedHamiltonian H₀ V₀ V₁ lam 1 = H₀ + lam • (V₀ + V₁) := by
  simp [augmentedHamiltonian, smul_add, add_assoc]

@[simp]
theorem augmentedHamiltonian_apply (H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ)
    (lam : ℂ) (delta : ℝ) (i j : Fin N) :
    augmentedHamiltonian H₀ V₀ V₁ lam delta i j =
      H₀ i j + lam * V₀ i j + lam * (delta : ℂ) * V₁ i j := by
  simp [augmentedHamiltonian, mul_assoc]

/-- Complex symmetry of `H₀`, `V₀`, `V₁` is preserved by `augmentedHamiltonian`. -/
theorem isSymm_augmentedHamiltonian {H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ}
    (hH₀ : H₀.IsSymm) (hV₀ : V₀.IsSymm) (hV₁ : V₁.IsSymm) (lam : ℂ) (delta : ℝ) :
    (augmentedHamiltonian H₀ V₀ V₁ lam delta).IsSymm :=
  (hH₀.add (hV₀.smul lam)).add (hV₁.smul (lam * (delta : ℂ)))

/-- If `v` is a simultaneous eigenvector of `H₀` and `V₀`, its eigenvalue under
`augmentedHamiltonian H₀ V₀ V₁ lam 0` depends linearly on `lam`. -/
theorem augmentedHamiltonian_zero_mulVec_of_simultaneous {H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ}
    {v : Fin N → ℂ} {α β : ℂ} (hv₁ : H₀ *ᵥ v = α • v) (hv₂ : V₀ *ᵥ v = β • v) (lam : ℂ) :
    augmentedHamiltonian H₀ V₀ V₁ lam 0 *ᵥ v = (α + lam * β) • v := by
  rw [augmentedHamiltonian_zero, Matrix.add_mulVec, Matrix.smul_mulVec, hv₁, hv₂,
    smul_smul, add_smul]

end AugmentedHamiltonian

section CalculusHelpers

variable {N : ℕ}

/-- Componentwise characterization of `HasDerivAt` for functions into `Fin N → ℂ`. -/
theorem hasDerivAt_pi_iff {u' : Fin N → ℂ} {f : ℝ → Fin N → ℂ} {δ : ℝ} :
    HasDerivAt f u' δ ↔ ∀ i, HasDerivAt (fun t ↦ f t i) (u' i) δ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']
  refine forall_congr' fun i ↦ ?_
  have hclm : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i).comp
      (ContinuousLinearMap.toSpanSingleton ℝ u') =
      ContinuousLinearMap.toSpanSingleton ℝ (u' i) := by
    ext
    simp
  rw [hclm, hasDerivAt_iff_hasFDerivAt]

/-- Entrywise characterization of `HasDerivAt` for functions into `Matrix (Fin N) (Fin N) ℂ`. -/
theorem hasDerivAt_matrix_iff {H' : Matrix (Fin N) (Fin N) ℂ}
    {H : ℝ → Matrix (Fin N) (Fin N) ℂ} {δ : ℝ} :
    HasDerivAt H H' δ ↔ ∀ i j, HasDerivAt (fun t ↦ H t i j) (H' i j) δ := by
  let H₀ : ℝ → Fin N → Fin N → ℂ := fun t i j ↦ H t i j
  let H'₀ : Fin N → Fin N → ℂ := fun i j ↦ H' i j
  change HasDerivAt H₀ H'₀ δ ↔ ∀ i j, HasDerivAt (fun t ↦ H₀ t i j) (H'₀ i j) δ
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']
  refine forall_congr' fun i ↦ ?_
  have hclm : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℂ) i).comp
      (ContinuousLinearMap.toSpanSingleton ℝ H'₀) =
      ContinuousLinearMap.toSpanSingleton ℝ (H'₀ i) := by
    ext
    simp
  rw [hclm, ← hasDerivAt_iff_hasFDerivAt, hasDerivAt_pi_iff]

/-- Product rule for the complex bilinear `dotProduct` (`c`-product) of differentiable vector
curves `u v : ℝ → Fin N → ℂ`. -/
theorem HasDerivAt.dotProduct {u v : ℝ → Fin N → ℂ} {u' v' : Fin N → ℂ} {δ : ℝ}
    (hu : HasDerivAt u u' δ) (hv : HasDerivAt v v' δ) :
    HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u δ ⬝ᵥ v' + u' ⬝ᵥ v δ) δ := by
  have hu_i := hasDerivAt_pi_iff.mp hu
  have hv_i := hasDerivAt_pi_iff.mp hv
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun t ↦ u t i * v t i) (u δ i * v' i + u' i * v δ i) δ := fun i ↦ by
    convert (hu_i i).mul (hv_i i) using 1
    ring
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦ hterm i
  rw [Finset.sum_add_distrib] at hsum
  have hf : (fun t ↦ u t ⬝ᵥ v t) = ∑ i : Fin N, fun t ↦ u t i * v t i := by
    ext t
    rw [Finset.sum_apply]
    rfl
  have hd : u δ ⬝ᵥ v' + u' ⬝ᵥ v δ = ∑ x : Fin N, u δ x * v' x + ∑ x : Fin N, u' x * v δ x :=
    rfl
  rw [hf, hd]
  exact hsum

/-- Product rule for `Matrix.mulVec` of a differentiable matrix curve and vector curve. -/
theorem HasDerivAt.mulVec {H : ℝ → Matrix (Fin N) (Fin N) ℂ} {v : ℝ → Fin N → ℂ}
    {H' : Matrix (Fin N) (Fin N) ℂ} {v' : Fin N → ℂ} {δ : ℝ}
    (hH : HasDerivAt H H' δ) (hv : HasDerivAt v v' δ) :
    HasDerivAt (fun t ↦ H t *ᵥ v t) (H δ *ᵥ v' + H' *ᵥ v δ) δ := by
  rw [hasDerivAt_pi_iff]
  intro i
  have hrow : HasDerivAt (fun t ↦ H t i) (H' i) δ :=
    hasDerivAt_pi_iff.mpr fun j ↦ (hasDerivAt_matrix_iff.mp hH) i j
  change HasDerivAt (fun t ↦ H t i ⬝ᵥ v t) (H δ i ⬝ᵥ v' + H' i ⬝ᵥ v δ) δ
  exact HasDerivAt.dotProduct hrow hv

/-- Derivative of a complex symmetric matrix family remains complex symmetric. -/
theorem HasDerivAt.isSymm {H : ℝ → Matrix (Fin N) (Fin N) ℂ} {H' : Matrix (Fin N) (Fin N) ℂ}
    {δ : ℝ} (hH : HasDerivAt H H' δ) (hsymm : ∀ t, (H t).IsSymm) : H'.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have hij : HasDerivAt (fun t ↦ H t i j) (H' i j) δ := (hasDerivAt_matrix_iff.mp hH) i j
  have hji : HasDerivAt (fun t ↦ H t i j) (H' j i) δ := by
    have hfun : (fun t ↦ H t i j) = (fun t ↦ H t j i) := funext fun t ↦ (hsymm t).apply j i
    rw [hfun]
    exact (hasDerivAt_matrix_iff.mp hH) j i
  exact hji.unique hij

/-- Joint `ℝ`-Fréchet differentiability of `H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ` at `(z, δ)`
with `ℂ`-linear partial derivative `dH_lam` in the first variable and `ℝ`-partial derivative
`dH_delta` in the second variable (`\partial_\lambda H` and `\partial_\delta H`). -/
def HasPartialsAt (H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (δ : ℝ) : Prop :=
  ∃ L : (ℂ × ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ,
    (∀ u t, L (u, t) = u • dH_lam + t • dH_delta) ∧
      HasFDerivAt (fun p : ℂ × ℝ ↦ H p.1 p.2) L (z, δ)

theorem hasPartialsAt_iff (H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (δ : ℝ) :
    HasPartialsAt H dH_lam dH_delta z δ ↔
      ∃ L : (ℂ × ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ,
        (∀ u t, L (u, t) = u • dH_lam + t • dH_delta) ∧
          HasFDerivAt (fun p : ℂ × ℝ ↦ H p.1 p.2) L (z, δ) :=
  Iff.rfl

private lemma hasFDerivAt_matrix_entry {f : ℂ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {L : (ℂ × ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ} {p : ℂ × ℝ}
    (hf : HasFDerivAt f L p) (i j : Fin N) :
    HasFDerivAt (fun q ↦ f q i j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℂ) i).comp
          (⟨L.toLinearMap, L.continuous⟩ : (ℂ × ℝ) →L[ℝ] (Fin N → Fin N → ℂ)))) p := by
  let L' : (ℂ × ℝ) →L[ℝ] (Fin N → Fin N → ℂ) := ⟨L.toLinearMap, L.continuous⟩
  change HasFDerivAt (fun q i j ↦ f q i j) L' p at hf
  exact (hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hf) i)) j

/-- Chain rule for `δ ↦ H (lam δ) δ` (Eq. `V-delta-def`), yielding
`V(δ) = lamDot • ∂_λ H + ∂_δ H`. -/
theorem HasPartialsAt.comp_hasDerivAt {H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ} {lam : ℝ → ℂ} {lamDot : ℂ} {δ : ℝ}
    (hH : HasPartialsAt H dH_lam dH_delta (lam δ) δ) (hlam : HasDerivAt lam lamDot δ) :
    HasDerivAt (fun t ↦ H (lam t) t) (lamDot • dH_lam + dH_delta) δ := by
  rcases hH with ⟨L, hL, hf⟩
  have hprod : HasDerivAt (fun t : ℝ ↦ (lam t, t)) (lamDot, (1 : ℝ)) δ :=
    hlam.prodMk (hasDerivAt_id δ)
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hf_ij := hasFDerivAt_matrix_entry hf i j
  have hcomp : HasDerivAt (fun t ↦ H (lam t) t i j) (L (lamDot, 1) i j) δ := by
    convert HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (lam t, t)) δ hf_ij hprod using 1
    · simp [Function.comp_def]
    · simp; rfl
  simpa [hL lamDot 1, one_smul] using hcomp

private noncomputable def entryPartialsCLM (v₀ v₁ : ℂ) (z : ℂ) (δ : ℝ) : (ℂ × ℝ) →L[ℝ] ℂ :=
  (v₀ + (δ : ℂ) • v₁) • ContinuousLinearMap.fst ℝ ℂ ℝ +
    (z * v₁) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))

/-- The explicit augmented Hamiltonian `H₀ + λ V₀ + λ δ V₁` has partial derivatives
`∂_λ H = V₀ + δ • V₁` and `∂_δ H = λ • V₁` everywhere. -/
theorem hasPartialsAt_augmentedHamiltonian (H₀ V₀ V₁ : Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (δ : ℝ) :
    HasPartialsAt (augmentedHamiltonian H₀ V₀ V₁)
      (V₀ + (δ : ℂ) • V₁) (z • V₁) z δ := by
  let L₀ : Matrix (Fin N) (Fin N) ((ℂ × ℝ) →L[ℝ] ℂ) :=
    Matrix.of fun i j ↦ entryPartialsCLM (V₀ i j) (V₁ i j) z δ
  let L' : (ℂ × ℝ) →L[ℝ] (Fin N → Fin N → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ L₀ i j
  let L : (ℂ × ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ := ⟨L'.toLinearMap, L'.continuous⟩
  refine ⟨L, ?_, ?_⟩
  · intro u t
    ext i j
    change L' (u, t) i j = (u • (V₀ + (δ : ℂ) • V₁) + t • (z • V₁)) i j
    simp only [L', L₀, entryPartialsCLM, ContinuousLinearMap.pi_apply, Matrix.of_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring
  · change HasFDerivAt (fun p : ℂ × ℝ ↦ fun i j ↦ augmentedHamiltonian H₀ V₀ V₁ p.1 p.2 i j)
      L' (z, δ)
    rw [hasFDerivAt_pi']
    intro i
    rw [hasFDerivAt_pi']
    intro j
    have hLij : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℂ) i).comp L') =
        L₀ i j := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [L']
    rw [hLij]
    have hg₁ : HasFDerivAt (fun p : ℂ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℂ ℝ) (z, δ) :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
    have hg₂ : HasFDerivAt (fun p : ℂ × ℝ ↦ (p.2 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) (z, δ) :=
      Complex.ofRealCLM.hasFDerivAt.comp (z, δ) (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
    have hconst : HasFDerivAt (fun _ : ℂ × ℝ ↦ H₀ i j) 0 (z, δ) :=
      hasFDerivAt_const (𝕜 := ℝ) (H₀ i j) (z, δ)
    have hterm1 : HasFDerivAt (fun p : ℂ × ℝ ↦ p.1 * V₀ i j)
        (z • (0 : (ℂ × ℝ) →L[ℝ] ℂ) + V₀ i j • ContinuousLinearMap.fst ℝ ℂ ℝ) (z, δ) :=
      hg₁.mul (hasFDerivAt_const (𝕜 := ℝ) (V₀ i j) (z, δ))
    have hmul : HasFDerivAt (fun p : ℂ × ℝ ↦ p.1 * (p.2 : ℂ))
        (z • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) +
          (δ : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℝ) (z, δ) :=
      hg₁.mul hg₂
    have hterm2 : HasFDerivAt (fun p : ℂ × ℝ ↦ p.1 * (p.2 : ℂ) * V₁ i j)
        ((z * (δ : ℂ)) • (0 : (ℂ × ℝ) →L[ℝ] ℂ) +
          V₁ i j • (z • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) +
            (δ : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, δ) :=
      hmul.mul (hasFDerivAt_const (𝕜 := ℝ) (V₁ i j) (z, δ))
    have hsum := (hconst.add hterm1).add hterm2
    have hcongr : (fun p : ℂ × ℝ ↦ augmentedHamiltonian H₀ V₀ V₁ p.1 p.2 i j) =
        fun p : ℂ × ℝ ↦ H₀ i j + p.1 * V₀ i j + p.1 * (p.2 : ℂ) * V₁ i j := by
      ext p
      exact augmentedHamiltonian_apply H₀ V₀ V₁ p.1 p.2 i j
    rw [hcongr]
    convert hsum using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [L₀, Matrix.of_apply, entryPartialsCLM, add_apply, zero_add, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, smul_eq_mul, zero_apply]
    ring

end CalculusHelpers

section BinaryEPBasis

/-- Complete biorthogonal Jordan-pair spectral basis for an $N \times N$ complex matrix `H`
supporting `M` binary exceptional points and `N - 2 * M` ordinary non-EP eigenstates. -/
@[ext]
structure BinaryEPBasis {N M : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) where
  /-- Dimension bound $2M \le N$. -/
  hM : 2 * M ≤ N
  /-- Binary EP eigenvalues $\tilde{E}_m$. -/
  eigsEP : Fin M → ℂ
  /-- Self-orthogonal EP eigenvectors $|\tilde{c}_m)$. -/
  cEP : Fin M → Fin N → ℂ
  /-- Complementary Jordan vectors $|\tilde{b}_m)$. -/
  bEP : Fin M → Fin N → ℂ
  /-- Complementary coupling scalars $f_m$. -/
  fEP : Fin M → ℂ
  /-- Ordinary non-EP eigenvalues $E_j$. -/
  eigsOrd : Fin (N - 2 * M) → ℂ
  /-- Ordinary $c$-orthonormal eigenvectors $|c_j)$. -/
  cOrd : Fin (N - 2 * M) → Fin N → ℂ
  /-- EP eigenvalue equation $\hat{H} |\tilde{c}_m) = \tilde{E}_m |\tilde{c}_m)$. -/
  mulVec_cEP : ∀ m, H *ᵥ cEP m = eigsEP m • cEP m
  /-- Ordinary eigenvalue equation $\hat{H} |c_j) = E_j |c_j)$. -/
  mulVec_cOrd : ∀ j, H *ᵥ cOrd j = eigsOrd j • cOrd j
  /-- Complementary equation $(\hat{H} - \tilde{E}_m \hat{1}) |\tilde{b}_m) = f_m |\tilde{c}_m)$. -/
  sub_smul_mulVec_bEP :
    ∀ m, (H - eigsEP m • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ bEP m = fEP m • cEP m
  /-- Ordinary $c$-orthonormality $(c_j | c_{j'}) = \delta_{j j'}$. -/
  dot_cOrd_cOrd : ∀ j j', cOrd j ⬝ᵥ cOrd j' = if j = j' then 1 else 0
  /-- Orthogonality $(c_j | \tilde{c}_m) = 0$. -/
  dot_cOrd_cEP : ∀ j m, cOrd j ⬝ᵥ cEP m = 0
  /-- Orthogonality $(c_j | \tilde{b}_m) = 0$. -/
  dot_cOrd_bEP : ∀ j m, cOrd j ⬝ᵥ bEP m = 0
  /-- Self- and mutual $c$-orthogonality $(\tilde{c}_m | \tilde{c}_{m'}) = 0$. -/
  dot_cEP_cEP : ∀ m m', cEP m ⬝ᵥ cEP m' = 0
  /-- Biorthogonality $(\tilde{c}_m | \tilde{b}_{m'}) = \delta_{m m'}$. -/
  dot_cEP_bEP : ∀ m m', cEP m ⬝ᵥ bEP m' = if m = m' then 1 else 0
  /-- Self- and mutual $c$-orthogonality $(\tilde{b}_m | \tilde{b}_{m'}) = 0$. -/
  dot_bEP_bEP : ∀ m m', bEP m ⬝ᵥ bEP m' = 0
  /-- Completeness / closure identity
  $\sum_j |c_j)(c_j| + \sum_m (|\tilde{c}_m)(\tilde{b}_m| +
  |\tilde{b}_m)(\tilde{c}_m|) = \hat{1}$. -/
  closure :
    (∑ j, Matrix.vecMulVec (cOrd j) (cOrd j)) +
      ∑ m, (Matrix.vecMulVec (cEP m) (bEP m) +
        Matrix.vecMulVec (bEP m) (cEP m)) = 1

attribute [scoped simp] BinaryEPBasis.mulVec_cEP BinaryEPBasis.mulVec_cOrd
  BinaryEPBasis.dot_cOrd_cOrd BinaryEPBasis.dot_cOrd_cEP BinaryEPBasis.dot_cOrd_bEP
  BinaryEPBasis.dot_cEP_cEP BinaryEPBasis.dot_cEP_bEP BinaryEPBasis.dot_bEP_bEP

namespace BinaryEPBasis

variable {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (B : BinaryEPBasis (N := N) (M := M) H)

theorem dot_cOrd_cOrd_self (j : Fin (N - 2 * M)) : B.cOrd j ⬝ᵥ B.cOrd j = 1 := by
  simp

theorem dot_cOrd_cOrd_ne {j j' : Fin (N - 2 * M)} (h : j ≠ j') :
    B.cOrd j ⬝ᵥ B.cOrd j' = 0 := by
  simp [h]

@[simp]
theorem dot_cEP_cOrd (m : Fin M) (j : Fin (N - 2 * M)) : B.cEP m ⬝ᵥ B.cOrd j = 0 := by
  rw [dotProduct_comm, B.dot_cOrd_cEP]

@[simp]
theorem dot_bEP_cOrd (m : Fin M) (j : Fin (N - 2 * M)) : B.bEP m ⬝ᵥ B.cOrd j = 0 := by
  rw [dotProduct_comm, B.dot_cOrd_bEP]

@[simp]
theorem dot_bEP_cEP (m m' : Fin M) :
    B.bEP m ⬝ᵥ B.cEP m' = if m = m' then 1 else 0 := by
  rw [dotProduct_comm, B.dot_cEP_bEP]
  by_cases h : m = m'
  · simp [h]
  · simp [h, Ne.symm h]

theorem dot_cEP_bEP_self (m : Fin M) : B.cEP m ⬝ᵥ B.bEP m = 1 := by
  simp

theorem dot_bEP_cEP_self (m : Fin M) : B.bEP m ⬝ᵥ B.cEP m = 1 := by
  simp

theorem dot_cEP_bEP_ne {m m' : Fin M} (h : m ≠ m') : B.cEP m ⬝ᵥ B.bEP m' = 0 := by
  simp [h]

theorem dot_bEP_cEP_ne {m m' : Fin M} (h : m ≠ m') : B.bEP m ⬝ᵥ B.cEP m' = 0 := by
  simp [h]

/-- Action of `H` on the complementary vector `bEP m`:
`H *ᵥ bEP m = eigsEP m • bEP m + fEP m • cEP m`. -/
theorem mulVec_bEP (m : Fin M) : H *ᵥ B.bEP m = B.eigsEP m • B.bEP m + B.fEP m • B.cEP m := by
  have h := B.sub_smul_mulVec_bEP m
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h
  exact h.trans (add_comm _ _)

/-- When `H` is complex symmetric, `(cEP m | H *ᵥ v) = eigsEP m * (cEP m | v)`. -/
theorem dotProduct_H_cEP (hH : H.IsSymm) (v : Fin N → ℂ) (m : Fin M) :
    B.cEP m ⬝ᵥ (H *ᵥ v) = B.eigsEP m * (B.cEP m ⬝ᵥ v) := by
  rw [hH.dotProduct_mulVec_comm, B.mulVec_cEP, dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- When `H` is complex symmetric, `(cOrd j | H *ᵥ v) = eigsOrd j * (cOrd j | v)`. -/
theorem dotProduct_H_cOrd (hH : H.IsSymm) (v : Fin N → ℂ) (j : Fin (N - 2 * M)) :
    B.cOrd j ⬝ᵥ (H *ᵥ v) = B.eigsOrd j * (B.cOrd j ⬝ᵥ v) := by
  rw [hH.dotProduct_mulVec_comm, B.mulVec_cOrd, dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- When `H` is complex symmetric,
`(bEP m | H *ᵥ v) = eigsEP m * (bEP m | v) + fEP m * (cEP m | v)`. -/
theorem dotProduct_H_bEP (hH : H.IsSymm) (v : Fin N → ℂ) (m : Fin M) :
    B.bEP m ⬝ᵥ (H *ᵥ v) = B.eigsEP m * (B.bEP m ⬝ᵥ v) + B.fEP m * (B.cEP m ⬝ᵥ v) := by
  rw [hH.dotProduct_mulVec_comm, B.mulVec_bEP, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm v (B.bEP m), dotProduct_comm v (B.cEP m)]

/-- Applying `closure` to any vector `v : Fin N → ℂ` expands `v` in the biorthogonal basis. -/
theorem closure_mulVec (v : Fin N → ℂ) :
    v = (∑ j, (B.cOrd j ⬝ᵥ v) • B.cOrd j) +
      ∑ m, ((B.bEP m ⬝ᵥ v) • B.cEP m + (B.cEP m ⬝ᵥ v) • B.bEP m) := by
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A *ᵥ v) B.closure
  rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec] at h
  refine h.symm.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext i
    simp only [Matrix.mulVec_apply, Matrix.row_apply, Matrix.vecMulVec_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.add_mulVec]
    ext i
    simp only [Pi.add_apply, Matrix.mulVec_apply, Matrix.row_apply, Matrix.vecMulVec_apply,
      dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

/-- Rescaling invariance: transforming
`|\tilde{c}_m^{new}) = g_m |\tilde{c}_m)`, `|\tilde{b}_m^{new}) = g_m^{-1} |\tilde{b}_m)`,
and `f_m^{new} = g_m^{-2} f_m` for nonzero `g_m` preserves every `BinaryEPBasis` relation. -/
noncomputable def rescale (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) :
    BinaryEPBasis (N := N) (M := M) H where
  hM := B.hM
  eigsEP := B.eigsEP
  cEP m := g m • B.cEP m
  bEP m := (g m)⁻¹ • B.bEP m
  fEP m := (g m)⁻¹ ^ 2 * B.fEP m
  eigsOrd := B.eigsOrd
  cOrd := B.cOrd
  mulVec_cEP m := by
    rw [Matrix.mulVec_smul, B.mulVec_cEP, smul_comm]
  mulVec_cOrd := B.mulVec_cOrd
  sub_smul_mulVec_bEP m := by
    rw [Matrix.mulVec_smul, B.sub_smul_mulVec_bEP, smul_smul, smul_smul]
    congr 1
    have hgm : g m ≠ 0 := hg m
    field_simp [hgm]
  dot_cOrd_cOrd := B.dot_cOrd_cOrd
  dot_cOrd_cEP j m := by
    rw [dotProduct_smul, B.dot_cOrd_cEP, smul_zero]
  dot_cOrd_bEP j m := by
    rw [dotProduct_smul, B.dot_cOrd_bEP, smul_zero]
  dot_cEP_cEP m m' := by
    rw [smul_dotProduct, dotProduct_smul, B.dot_cEP_cEP, smul_zero, smul_zero]
  dot_cEP_bEP m m' := by
    rw [smul_dotProduct, dotProduct_smul, B.dot_cEP_bEP]
    split_ifs with h
    · subst h
      simp [hg m]
    · simp
  dot_bEP_bEP m m' := by
    rw [smul_dotProduct, dotProduct_smul, B.dot_bEP_bEP, smul_zero, smul_zero]
  closure := by
    have hsum : ∑ m : Fin M,
        (Matrix.vecMulVec (g m • B.cEP m) ((g m)⁻¹ • B.bEP m) +
          Matrix.vecMulVec ((g m)⁻¹ • B.bEP m) (g m • B.cEP m)) =
        ∑ m : Fin M,
          (Matrix.vecMulVec (B.cEP m) (B.bEP m) + Matrix.vecMulVec (B.bEP m) (B.cEP m)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
        Matrix.vecMulVec_smul, smul_smul, smul_smul, inv_mul_cancel₀ (hg m),
        mul_inv_cancel₀ (hg m), one_smul, one_smul]
    rw [hsum]
    exact B.closure

@[simp]
theorem rescale_cEP (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) (m : Fin M) :
    (B.rescale g hg).cEP m = g m • B.cEP m := by
  rw [rescale]

@[simp]
theorem rescale_bEP (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) (m : Fin M) :
    (B.rescale g hg).bEP m = (g m)⁻¹ • B.bEP m := by
  rw [rescale]

@[simp]
theorem rescale_fEP (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) (m : Fin M) :
    (B.rescale g hg).fEP m = (g m)⁻¹ ^ 2 * B.fEP m := by
  rw [rescale]

@[simp]
theorem rescale_eigsEP (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) :
    (B.rescale g hg).eigsEP = B.eigsEP := by
  rw [rescale]

@[simp]
theorem rescale_eigsOrd (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) :
    (B.rescale g hg).eigsOrd = B.eigsOrd := by
  rw [rescale]

@[simp]
theorem rescale_cOrd (g : Fin M → ℂ) (hg : ∀ m, g m ≠ 0) :
    (B.rescale g hg).cOrd = B.cOrd := by
  rw [rescale]

end BinaryEPBasis

end BinaryEPBasis

end Papers.arxiv_2212_14804
