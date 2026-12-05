module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.Monomial
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Spatial Differential Operators and Fourier Derivative Identities on $\mathbb{T}^2$

Formalization of Section 3.1 of Sally Zhu (under the direction
of Zhenhao Li), *On the Smoothness and Regularity of the Chess Billiard Flow and the Poincaré
Problem* (`arXiv:2210.13384v1`, `paper.tex`, lines 208–236):

- Coordinate partial derivatives $\partial_{x_i}$, second partial derivatives $\partial_{x_i}^2$,
  and the spatial Laplacian $\Delta = \partial_{x_0}^2 + \partial_{x_1}^2$ on the two-dimensional
  unit torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$;
- Regularity and continuity of spatial derivatives of $C^1$ and $C^2$ torus functions;
- Exact Fourier coefficient multiplier formulas:
  $\widehat{\partial_{x_i} f}(k) = 2\pi i k_i \hat{f}(k)$,
  $\widehat{\partial_{x_i}^2 f}(k) = -4\pi^2 k_i^2 \hat{f}(k)$, and
  $\widehat{\Delta f}(k) = -4\pi^2 (k_0^2 + k_1^2) \hat{f}(k)$;
- Concrete counterexample refuting the sign slip $-2\pi i k_j \hat{f}$ in Proposition 3.2;
- Concrete boundary-condition counterexample on $[0, 1]^2$ showing that homogeneous Dirichlet
  boundary conditions $u|_{\partial\Omega} = 0$ without periodicity fail the periodic Fourier
  derivative multiplier identity $\widehat{\partial_{x_1}^2 u}(k) = -4\pi^2 k_1^2 \hat{u}(k)$ used
  to
  derive Eq. `\ref{eq:3}`.

## Main declarations

- `Papers.arxiv_2210_13384.torusPartial`, `Papers.arxiv_2210_13384.torusPartialSq`,
  `Papers.arxiv_2210_13384.torusLaplacian`: spatial differential operators on
  `UnitAddTorus (Fin 2)`.
- `Papers.arxiv_2210_13384.torusPartial_coe`,
  `Papers.arxiv_2210_13384.contDiff_torusPartial_lift`,
  `Papers.arxiv_2210_13384.continuous_torusPartial`,
  `Papers.arxiv_2210_13384.continuous_torusPartialSq`,
  `Papers.arxiv_2210_13384.continuous_torusLaplacian`: lift derivative and continuity lemmas.
- `Papers.arxiv_2210_13384.mFourierCoeff_torusPartial`,
  `Papers.arxiv_2210_13384.mFourierCoeff_torusPartialSq`,
  `Papers.arxiv_2210_13384.mFourierCoeff_torusLaplacian`: Fourier multiplier identities on
  $\mathbb{T}^2$.
- `Papers.arxiv_2210_13384.counterexample_prop_fourierderivative_neg_sign`,
  `Papers.arxiv_2210_13384.counterexample_dirichlet_second_deriv_fourier`: sign-slip and
  Dirichlet-vs-periodic boundary condition counterexamples.

## Source correspondence

- `paper.tex` (`\label{prop:fourierderivative}`, lines 208–236):
  `Papers.arxiv_2210_13384.torusPartial`, `Papers.arxiv_2210_13384.torusPartialSq`,
  `Papers.arxiv_2210_13384.torusLaplacian`,
  `Papers.arxiv_2210_13384.mFourierCoeff_torusPartial`,
  `Papers.arxiv_2210_13384.mFourierCoeff_torusPartialSq`,
  `Papers.arxiv_2210_13384.mFourierCoeff_torusLaplacian`,
  `Papers.arxiv_2210_13384.counterexample_prop_fourierderivative_neg_sign`,
  `Papers.arxiv_2210_13384.counterexample_dirichlet_second_deriv_fourier`.

## Formalization Notes

1. In Proposition 3.2 (`\label{prop:fourierderivative}`, `paper.tex` lines 228–234), the spatial
   Fourier derivative formulas are stated with $-2\pi i k_j \hat{f}$, whereas the Fourier inversion
   convention on lines 212–218 yields $+2\pi i k_j \hat{f}$ (which line 236 subsequently uses).
   `counterexample_prop_fourierderivative_neg_sign` refutes the negative sign on $e^{2\pi i x_1}$.
2. Equation `\ref{eq:1}` (`paper.tex` line 161) states $u|_{\partial\Omega} = 0$, whereas Section 3
   expands $u$ and $f$ in periodic Fourier modes on $[0, 1]^2$ and uses integration by parts without
   boundary terms. `counterexample_dirichlet_second_deriv_fourier` demonstrates on
   $v(x_1, x_2) = x_1(1 - x_1)x_2(1 - x_2)$ that vanishing on $\partial([0, 1]^2)$ alone does not
   preserve $\widehat{\partial_{x_1}^2 v}(0, 0) = -4\pi^2 \cdot 0^2 \cdot \hat{v}(0, 0)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_13384

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff Real

/-! ### Spatial partial derivatives and Laplacian on $\mathbb{T}^2$ -/

section SpatialDerivatives

/-- Coordinate partial derivative $\partial_{x_i} f$ on the two-dimensional unit torus
`UnitAddTorus (Fin 2)`. -/
def torusPartial (i : Fin 2) (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  UnitAddTorus.lineDeriv f (Pi.single i 1)

/-- Definitional unfolding of `Papers.arxiv_2210_13384.torusPartial`. -/
lemma torusPartial_def (i : Fin 2) (f : UnitAddTorus (Fin 2) → ℂ) :
    torusPartial i f = UnitAddTorus.lineDeriv f (Pi.single i 1) := rfl

/-- Second coordinate partial derivative $\partial_{x_i}^2 f$ on `UnitAddTorus (Fin 2)`. -/
def torusPartialSq (i : Fin 2) (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  torusPartial i (torusPartial i f)

/-- Definitional unfolding of `Papers.arxiv_2210_13384.torusPartialSq`. -/
lemma torusPartialSq_def (i : Fin 2) (f : UnitAddTorus (Fin 2) → ℂ) :
    torusPartialSq i f = torusPartial i (torusPartial i f) := rfl

/-- Spatial Laplacian $\Delta f = \partial_{x_0}^2 f + \partial_{x_1}^2 f$ on
`UnitAddTorus (Fin 2)`. -/
def torusLaplacian (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  torusPartialSq 0 f + torusPartialSq 1 f

/-- Definitional unfolding of `Papers.arxiv_2210_13384.torusLaplacian`. -/
lemma torusLaplacian_def (f : UnitAddTorus (Fin 2) → ℂ) :
    torusLaplacian f = torusPartialSq 0 f + torusPartialSq 1 f := rfl

/-- At the lift image of `x : Fin 2 → ℝ`, `torusPartial i f` equals the directional Fréchet
derivative of the lift along `Pi.single i 1`. -/
theorem torusPartial_coe (i : Fin 2) {f : UnitAddTorus (Fin 2) → ℂ} (x : Fin 2 → ℝ)
    (hf : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x) :
    torusPartial i f (fun j ↦ (x j : UnitAddCircle)) =
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x (Pi.single i 1) := by
  rw [torusPartial_def]
  exact UnitAddTorus.lineDeriv_coe x (Pi.single i 1) hf

/-- If the periodic lift of `f` is `C^{m + 1}`, then the periodic lift of `torusPartial i f` is
`C^m`. -/
theorem contDiff_torusPartial_lift (i : Fin 2) {m : ℕ} {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
      fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) :
    ContDiff ℝ (m : WithTop ℕ∞)
      fun x : Fin 2 → ℝ ↦ torusPartial i f fun j ↦ (x j : UnitAddCircle) := by
  have heq : (fun x : Fin 2 → ℝ ↦ torusPartial i f fun j ↦ (x j : UnitAddCircle)) =
      fun x ↦ fderiv ℝ (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x
        (Pi.single i 1) := by
    funext x
    exact torusPartial_coe i x (hf.differentiable (by norm_cast) x)
  rw [heq]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- If the periodic lift of `f` is `C^1`, then `torusPartial i f` is continuous on
`UnitAddTorus (Fin 2)`. -/
theorem continuous_torusPartial (i : Fin 2) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) :
    Continuous (torusPartial i f) := by
  refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
  have heq : (fun x : Fin 2 → ℝ ↦ torusPartial i f fun j ↦ (x j : UnitAddCircle)) =
      fun x ↦ fderiv ℝ (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x
        (Pi.single i 1) := by
    funext x
    exact torusPartial_coe i x (hf.differentiable one_ne_zero x)
  change Continuous fun x : Fin 2 → ℝ ↦ torusPartial i f fun j ↦ (x j : UnitAddCircle)
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If the periodic lift of `f` is `C^2`, then `torusPartialSq i f` is continuous on
`UnitAddTorus (Fin 2)`. -/
theorem continuous_torusPartialSq (i : Fin 2) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) :
    Continuous (torusPartialSq i f) := by
  rw [torusPartialSq_def]
  exact continuous_torusPartial i (contDiff_torusPartial_lift i (m := 1) hf)

/-- If the periodic lift of `f` is `C^2`, then `torusLaplacian f` is continuous on
`UnitAddTorus (Fin 2)`. -/
theorem continuous_torusLaplacian {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) :
    Continuous (torusLaplacian f) := by
  rw [torusLaplacian_def]
  exact (continuous_torusPartialSq 0 hf).add (continuous_torusPartialSq 1 hf)

/-- Fourier coefficient formula for a first-order coordinate partial derivative on
`UnitAddTorus (Fin 2)`: differentiating in coordinate `i` multiplies the `k`-th Fourier
coefficient by `2 * π * I * k i`. -/
theorem mFourierCoeff_torusPartial (i : Fin 2) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (k : Fin 2 → ℤ) :
    mFourierCoeff (torusPartial i f) k =
      (2 * Real.pi * Complex.I * (k i : ℂ)) * mFourierCoeff f k := by
  have hf_cont : Continuous f :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hf.continuous
  have hg_cont : Continuous (torusPartial i f) := continuous_torusPartial i hf
  have hderiv : ∀ z : UnitAddTorus (Fin 2),
      HasDerivAt (fun t : ℝ ↦ f (z + fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j : ℝ) :
        UnitAddCircle))) (torusPartial i f z) 0 := by
    intro z
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have heq : (fun t : ℝ ↦ f ((fun j ↦ (x j : UnitAddCircle)) +
          fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j : ℝ) : UnitAddCircle))) =
        fun t ↦ (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle))
          (x + t • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) := by
      funext t
      congr 1
    rw [heq, torusPartial_coe i x (hf.differentiable one_ne_zero x)]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single i (1 : ℝ) : Fin 2 → ℝ))
        (Pi.single i (1 : ℝ)) 0 := by
      have hsm := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Fin 2 → ℝ)
      have hadd := hsm.const_add x
      simpa only [id_eq, one_smul, zero_smul, add_zero] using hadd
    have hF : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle))
        (fderiv ℝ (fun y : Fin 2 → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x)
        (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) := by
      simpa only [zero_smul, add_zero] using (hf.differentiable one_ne_zero x).hasFDerivAt
    exact hF.comp_hasDerivAt 0 hline
  have hsmul := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hf_cont hg_cont hderiv k
  have hsum : ∑ j : Fin 2, (k j : ℂ) * (((Pi.single i (1 : ℝ) : Fin 2 → ℝ) j : ℝ) : ℂ) =
      (k i : ℂ) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  simpa only [hsum, smul_eq_mul] using hsmul

/-- Fourier coefficient formula for a second-order coordinate partial derivative on
`UnitAddTorus (Fin 2)`. -/
theorem mFourierCoeff_torusPartialSq (i : Fin 2) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (k : Fin 2 → ℤ) :
    mFourierCoeff (torusPartialSq i f) k =
      -4 * (Real.pi : ℂ) ^ 2 * (k i : ℂ) ^ 2 * mFourierCoeff f k := by
  have hf1 : ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle) :=
    hf.of_le (by norm_cast)
  have hpf1 : ContDiff ℝ 1
      fun x : Fin 2 → ℝ ↦ torusPartial i f fun j ↦ (x j : UnitAddCircle) :=
    contDiff_torusPartial_lift i (m := 1) hf
  rw [torusPartialSq_def, mFourierCoeff_torusPartial i hpf1 k, mFourierCoeff_torusPartial i hf1 k]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (2 * Real.pi * Complex.I * (k i : ℂ)) *
        ((2 * Real.pi * Complex.I * (k i : ℂ)) * mFourierCoeff f k)
      = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (k i : ℂ) ^ 2 * mFourierCoeff f k := by ring
    _ = -4 * (Real.pi : ℂ) ^ 2 * (k i : ℂ) ^ 2 * mFourierCoeff f k := by rw [hI]; ring

/-- Fourier coefficient formula for the spatial Laplacian on `UnitAddTorus (Fin 2)`. -/
theorem mFourierCoeff_torusLaplacian {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (k : Fin 2 → ℤ) :
    mFourierCoeff (torusLaplacian f) k =
      -4 * (Real.pi : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * mFourierCoeff f k := by
  have h0_int : Integrable (torusPartialSq 0 f) :=
    (continuous_torusPartialSq 0 hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1_int : Integrable (torusPartialSq 1 f) :=
    (continuous_torusPartialSq 1 hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [torusLaplacian_def, UnitAddTorus.mFourierCoeff_add h0_int h1_int k,
    mFourierCoeff_torusPartialSq 0 hf k, mFourierCoeff_torusPartialSq 1 hf k]
  ring

/-- Counterexample showing that the minus sign `-2 * π * I * k_j * \hat{f}` in Proposition 3.2 of
the source is a sign slip: on `mFourier ![1, 0]`, the Fourier coefficient of `torusPartial 0 f`
at `![1, 0]` is `+2 * π * I`, not `-2 * π * I`. -/
theorem counterexample_prop_fourierderivative_neg_sign :
    let f : UnitAddTorus (Fin 2) → ℂ := ⇑(mFourier (![1, 0] : Fin 2 → ℤ))
    let k : Fin 2 → ℤ := ![1, 0]
    (ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) ∧
      mFourierCoeff (torusPartial 0 f) k = 2 * Real.pi * Complex.I ∧
      -(2 * Real.pi * Complex.I * (k 0 : ℂ)) * mFourierCoeff f k = -(2 * Real.pi * Complex.I) ∧
      mFourierCoeff (torusPartial 0 f) k ≠
        -(2 * Real.pi * Complex.I * (k 0 : ℂ)) * mFourierCoeff f k := by
  intro f k
  have hf_cd : ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle) :=
    (TauCeti.UnitAddTorus.contDiff_mFourier_coe k).of_le (mod_cast le_top)
  have hf_coeff : mFourierCoeff f k = 1 := by
    dsimp only [f]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_same]
  have hk0 : (k 0 : ℂ) = 1 := by simp [k]
  have hlhs : mFourierCoeff (torusPartial 0 f) k = 2 * Real.pi * Complex.I := by
    rw [mFourierCoeff_torusPartial 0 hf_cd k, hk0, hf_coeff]
    ring
  have hrhs : -(2 * Real.pi * Complex.I * (k 0 : ℂ)) * mFourierCoeff f k =
      -(2 * Real.pi * Complex.I) := by
    rw [hk0, hf_coeff]
    ring
  refine ⟨hf_cd, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  intro heq
  have h2 : (4 : ℂ) * Real.pi * Complex.I = 0 := by
    calc (4 : ℂ) * Real.pi * Complex.I
        = (2 * Real.pi * Complex.I) - (-(2 * Real.pi * Complex.I)) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have him := congrArg Complex.im h2
  simp [Real.pi_ne_zero] at him

/-- Boundary-condition counterexample on $[0, 1]^2$: the smooth function
$v(x_1, x_2) = x_1(1 - x_1)x_2(1 - x_2)$ vanishes identically on $\partial([0, 1]^2)$, yet
$\int_0^1 \int_0^1 \frac{\partial^2 v}{\partial x_1^2}(x_1, x_2)\,dx_2\,dx_1 = -1/3 \ne 0 =
-4\pi^2 \cdot 0^2 \cdot \int_0^1 \int_0^1 v(x_1, x_2)\,dx_2\,dx_1$. Thus homogeneous Dirichlet
boundary conditions $u|_{\partial\Omega} = 0$ in Eq. `\ref{eq:1}` without periodicity on
$\mathbb{T}^2$ do not satisfy the periodic Fourier derivative multiplier identity
$\widehat{\partial_{x_1}^2 u}(k) = -4\pi^2 k_1^2 \hat{u}(k)$ used to derive Eq. `\ref{eq:3}`. -/
theorem counterexample_dirichlet_second_deriv_fourier :
    let v : ℝ → ℝ → ℂ := fun x₁ x₂ ↦ ((x₁ * (1 - x₁) * x₂ * (1 - x₂) : ℝ) : ℂ)
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ v p.1 p.2) ∧
      (∀ x₁ x₂ : ℝ, x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1 → v x₁ x₂ = 0) ∧
      (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
        deriv (fun y ↦ deriv (fun z ↦ v z x₂) y) x₁) = -(1 / 3 : ℂ) ∧
      (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
        deriv (fun y ↦ deriv (fun z ↦ v z x₂) y) x₁) ≠
        -4 * (Real.pi : ℂ) ^ 2 * (0 : ℂ) ^ 2 *
          (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, v x₁ x₂) := by
  intro v
  have hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ v p.1 p.2) :=
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul contDiff_snd).mul
        (contDiff_const.sub contDiff_snd))
  have hbdry : ∀ x₁ x₂ : ℝ, x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1 → v x₁ x₂ = 0 := by
    rintro x₁ x₂ (rfl | rfl | rfl | rfl) <;> simp [v]
  have hd1 : ∀ (x₂ y : ℝ),
      deriv (fun z ↦ v z x₂) y = (((1 - 2 * y) * x₂ * (1 - x₂) : ℝ) : ℂ) := by
    intro x₂ y
    have hpoly : HasDerivAt (fun z : ℝ ↦ z * (1 - z) * x₂ * (1 - x₂))
        ((1 - 2 * y) * x₂ * (1 - x₂)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y :=
        (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)
      have hz : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 - 2 * y) y :=
        (((hasDerivAt_id y).mul h1).congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp)
      exact ((hz.mul_const x₂).mul_const (1 - x₂))
    exact hpoly.ofReal_comp.deriv
  have hd2 : ∀ (x₁ x₂ : ℝ),
      deriv (fun y ↦ deriv (fun z ↦ v z x₂) y) x₁ = ((-2 * x₂ * (1 - x₂) : ℝ) : ℂ) := by
    intro x₁ x₂
    have hfun : (fun y ↦ deriv (fun z ↦ v z x₂) y) =
        fun y ↦ (((1 - 2 * y) * x₂ * (1 - x₂) : ℝ) : ℂ) :=
      funext (hd1 x₂)
    rw [hfun]
    have hpoly : HasDerivAt (fun y : ℝ ↦ (1 - 2 * y) * x₂ * (1 - x₂))
        (-2 * x₂ * (1 - x₂)) x₁ := by
      have hy : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x₁ :=
        (((hasDerivAt_const x₁ (1 : ℝ)).sub ((hasDerivAt_id x₁).const_mul 2)).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
      exact ((hy.mul_const x₂).mul_const (1 - x₂))
    exact hpoly.ofReal_comp.deriv
  have hinner_real : (∫ x₂ in (0 : ℝ)..1, (-2 * x₂ * (1 - x₂))) = -(1 / 3 : ℝ) := by
    have hpoly : (fun x₂ : ℝ ↦ -2 * x₂ * (1 - x₂)) =
        fun x₂ : ℝ ↦ (-2) * x₂ - (-2) * x₂ ^ 2 := by
      funext x₂
      ring
    rw [hpoly, intervalIntegral.integral_sub
      (f := fun x₂ : ℝ ↦ (-2) * x₂) (g := fun x₂ : ℝ ↦ (-2) * x₂ ^ 2)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  have hinner : ∀ x₁ : ℝ,
      (∫ x₂ in (0 : ℝ)..1, deriv (fun y ↦ deriv (fun z ↦ v z x₂) y) x₁) = -(1 / 3 : ℂ) := by
    intro x₁
    simp_rw [hd2 x₁]
    rw [intervalIntegral.integral_ofReal, hinner_real]
    norm_num
  have hdouble : (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
      deriv (fun y ↦ deriv (fun z ↦ v z x₂) y) x₁) = -(1 / 3 : ℂ) := by
    simp_rw [hinner]
    rw [intervalIntegral.integral_const]
    simp
  refine ⟨hsmooth, hbdry, hdouble, ?_⟩
  rw [hdouble]
  norm_num

end SpatialDerivatives

end Papers.arxiv_2210_13384
