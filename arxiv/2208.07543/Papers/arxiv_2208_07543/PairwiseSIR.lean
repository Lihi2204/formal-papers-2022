module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Zoltán Kiss, Péter L. Simon, "On
   parameter identifiability in network-based epidemic models", arXiv:2208.07543,
   https://arxiv.org/abs/2208.07543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2208_07543.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Identifiability in the Pairwise SIR Model

Formalizes Section 4 of Kiss and Simon (`arXiv:2208.07543`) up to the asymptotic analysis of the
reduced curve $f(n)$: the four-dimensional closed pairwise SIR ordinary differential equation
system ($\kappa = (n-1)/n$), its disease-free steady state $(N, 0, 0, nN)$, Jacobian linearization
and characteristic polynomial $X^2(X + \gamma)(X - (\tau(n-2) - \gamma))$, unique linear
solvability for $(\tau, \gamma)$ when $n > 2$ is known, reduction to the single equation
$\lambda + \gamma = \gamma f(n)$, the boundary limits $f_2 = \lim_{n \to 2^+} f(n)$ and
$f_\infty = \lim_{n \to \infty} f(n)$, and the $\kappa = 1$ closure ODE linearization and
final-size formulas.

## Main declarations

- `Papers.arxiv_2208_07543.pairwiseSirField`: closed pairwise SIR vector field
  ($\kappa = (n-1)/n$) on `([S], [I], [SI], [SS])`.
- `Papers.arxiv_2208_07543.pairwiseSirDfe`: disease-free steady state `(N, 0, 0, n * N)`.
- `Papers.arxiv_2208_07543.pairwiseSirJacobian`,
  `Papers.arxiv_2208_07543.hasFDerivAt_pairwiseSirField_dfe`,
  `Papers.arxiv_2208_07543.charpoly_pairwiseSirJacobian`: Jacobian at the disease-free state
  and its characteristic polynomial $X^2(X + \gamma)(X - (\tau(n-2) - \gamma))$.
- `Papers.arxiv_2208_07543.pairwiseSirFinalSizeGeneral`,
  `Papers.arxiv_2208_07543.pairwiseSir_firstIntegral_finalSizeGeneral`,
  `Papers.arxiv_2208_07543.pairwiseSirFinalSizeGeneral_dfe`,
  `Papers.arxiv_2208_07543.pairwiseSirFinalSizeGeneral_exists_pos_of_si0_pos`,
  `Papers.arxiv_2208_07543.pairwiseSirSystem`,
  `Papers.arxiv_2208_07543.pairwiseSirSystem_iff_affineLinearSystem`,
  `Papers.arxiv_2208_07543.pairwiseSirDet_pos`,
  `Papers.arxiv_2208_07543.pairwiseSirSystem_iff_unique_tau_gamma`: ODE first-integral
  derivation on general initial states, algebraic DFE specialization, positive-`SI0` witness, and
  linear identifiability of $(\tau, \gamma)$ when $n > 2$ and $s_\infty \in (0, 1)$.
- `Papers.arxiv_2208_07543.pairwiseTauEig`, `Papers.arxiv_2208_07543.pairwiseTauFs`,
  `Papers.arxiv_2208_07543.pairwiseF`, `Papers.arxiv_2208_07543.pairwiseF2`,
  `Papers.arxiv_2208_07543.pairwiseFInf`: curve elimination and boundary constants.
- `Papers.arxiv_2208_07543.tendsto_pairwiseF_two_punctured`,
  `Papers.arxiv_2208_07543.tendsto_pairwiseF_two`,
  `Papers.arxiv_2208_07543.tendsto_pairwiseF_atTop`: limits of $f(n)$ as $n \to 2$ ($n \ne 2$),
  $n \to 2^+$, and $n \to \infty$.
- `Papers.arxiv_2208_07543.pairwiseKappaOneField`,
  `Papers.arxiv_2208_07543.hasFDerivAt_pairwiseKappaOneField_dfe`,
  `Papers.arxiv_2208_07543.charpoly_pairwiseKappaOneJacobian`,
  `Papers.arxiv_2208_07543.pairwiseKappaOneTauEig`,
  `Papers.arxiv_2208_07543.pairwiseKappaOneTauFsGeneral`,
  `Papers.arxiv_2208_07543.pairwiseKappaOne_firstIntegral_finalSize`,
  `Papers.arxiv_2208_07543.pairwiseKappaOneTauFs`: closure ODE linearization, first-integral
  derivation, and formulas for $\kappa = 1$.

## Source correspondence

- `param_unindent_cikk_arxiv.tex`, Section 4, Eqs. (3)–(15).

## Formalization Notes

- The reduced curve `pairwiseF` and Proposition 1 (`PairwiseProposition.lean`) operate on the
  epidemic domain $s_\infty \in (0, 1)$ and $n > 2$, so `tendsto_pairwiseF_two` formalizes the
  right-hand limit $n \to 2^+$, while `tendsto_pairwiseF_two_punctured` also verifies the two-sided
  punctured limit $\lim_{n \to 2} f(n) = f_2$. See `README.md#formalization-notes` for the
  proof-step uniformity note in Proposition 1.
-/

public section

namespace Papers.arxiv_2208_07543

open Filter Matrix Polynomial Set Topology

section PairwiseSirOde

/-- Closed pairwise SIR vector field with closure factor `κ = (n - 1) / n` on `Fin 4 → ℝ`,
ordered as `([S], [I], [SI], [SS])`. -/
@[expose] noncomputable def pairwiseSirField (τ γ n : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-τ * x 2,
    τ * x 2 - γ * x 1,
    -(τ + γ) * x 2 + τ * ((n - 1) / n) * (x 2 * (x 3 - x 2) / x 0),
    -2 * τ * ((n - 1) / n) * (x 3 * x 2 / x 0)]

theorem pairwiseSirField_def (τ γ n : ℝ) (x : Fin 4 → ℝ) :
    pairwiseSirField τ γ n x =
      ![-τ * x 2,
        τ * x 2 - γ * x 1,
        -(τ + γ) * x 2 + τ * ((n - 1) / n) * (x 2 * (x 3 - x 2) / x 0),
        -2 * τ * ((n - 1) / n) * (x 3 * x 2 / x 0)] :=
  rfl

@[simp]
theorem pairwiseSirField_zero (τ γ n : ℝ) (x : Fin 4 → ℝ) :
    pairwiseSirField τ γ n x 0 = -τ * x 2 := rfl

@[simp]
theorem pairwiseSirField_one (τ γ n : ℝ) (x : Fin 4 → ℝ) :
    pairwiseSirField τ γ n x 1 = τ * x 2 - γ * x 1 := rfl

@[simp]
theorem pairwiseSirField_two (τ γ n : ℝ) (x : Fin 4 → ℝ) :
    pairwiseSirField τ γ n x 2 =
      -(τ + γ) * x 2 + τ * ((n - 1) / n) * (x 2 * (x 3 - x 2) / x 0) := rfl

@[simp]
theorem pairwiseSirField_three (τ γ n : ℝ) (x : Fin 4 → ℝ) :
    pairwiseSirField τ γ n x 3 = -2 * τ * ((n - 1) / n) * (x 3 * x 2 / x 0) := rfl

/-- Disease-free equilibrium `([S], [I], [SI], [SS]) = (N, 0, 0, n * N)` of the pairwise SIR
model. -/
@[expose] def pairwiseSirDfe (n N : ℝ) : Fin 4 → ℝ :=
  ![N, 0, 0, n * N]

theorem pairwiseSirDfe_def (n N : ℝ) :
    pairwiseSirDfe n N = ![N, 0, 0, n * N] := rfl

@[simp]
theorem pairwiseSirDfe_zero (n N : ℝ) : pairwiseSirDfe n N 0 = N := rfl

@[simp]
theorem pairwiseSirDfe_one (n N : ℝ) : pairwiseSirDfe n N 1 = 0 := rfl

@[simp]
theorem pairwiseSirDfe_two (n N : ℝ) : pairwiseSirDfe n N 2 = 0 := rfl

@[simp]
theorem pairwiseSirDfe_three (n N : ℝ) : pairwiseSirDfe n N 3 = n * N := rfl

/-- `(N, 0, 0, n * N)` is an equilibrium of `pairwiseSirField`. -/
theorem pairwiseSirField_dfe (τ γ n N : ℝ) :
    pairwiseSirField τ γ n (pairwiseSirDfe n N) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Constant trajectory at `(N, 0, 0, n * N)` solves the closed pairwise SIR ODE system. -/
theorem pairwiseSirDfe_isOdeSolution (τ γ n N : ℝ) :
    IsOdeSolution (fun x (_ : Unit) ↦ pairwiseSirField τ γ n x) ()
      (fun _ ↦ pairwiseSirDfe n N) := by
  intro t
  dsimp only
  rw [pairwiseSirField_dfe]
  exact hasDerivAt_const t (pairwiseSirDfe n N)

/-- Jacobian matrix of `pairwiseSirField` at `(N, 0, 0, n * N)` in the coordinate ordering
`([S], [I], [SI], [SS])`. -/
@[expose] def pairwiseSirJacobian (τ γ n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => -τ
    | 1, 1 => -γ
    | 1, 2 => τ
    | 2, 2 => τ * (n - 2) - γ
    | 3, 2 => -2 * τ * (n - 1)
    | _, _ => 0

theorem pairwiseSirJacobian_def (τ γ n : ℝ) :
    pairwiseSirJacobian τ γ n =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 2 => -τ
        | 1, 1 => -γ
        | 1, 2 => τ
        | 2, 2 => τ * (n - 2) - γ
        | 3, 2 => -2 * τ * (n - 1)
        | _, _ => 0 := rfl

/-- Fréchet derivative of `pairwiseSirField` at `(N, 0, 0, n * N)` for `N ≠ 0` and `n ≠ 0`. -/
theorem hasFDerivAt_pairwiseSirField_dfe (τ γ n N : ℝ) (hN : N ≠ 0) (hn : n ≠ 0) :
    HasFDerivAt (pairwiseSirField τ γ n)
      (Matrix.toLin' (pairwiseSirJacobian τ γ n)).toContinuousLinearMap
      (pairwiseSirDfe n N) := by
  set x₀ := pairwiseSirDfe n N
  let proj4 (k : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hp0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (proj4 0) x₀ := (proj4 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (proj4 1) x₀ := (proj4 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (proj4 2) x₀ := (proj4 2).hasFDerivAt
  have hp3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (proj4 3) x₀ := (proj4 3).hasFDerivAt
  have hinv0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 0)⁻¹)
      ((-(N ^ 2)⁻¹) • proj4 0) x₀ := by
    have h := (hasFDerivAt_inv (𝕜 := ℝ) (x := N) hN).comp x₀ hp0
    refine h.congr_fderiv ?_
    ext v
    simp [proj4]
    ring
  have hq1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 3 - x 2) / x 0)
      ((x₀ 3 - x₀ 2) • ((-(N ^ 2)⁻¹) • proj4 0) + (x₀ 0)⁻¹ • (proj4 3 - proj4 2)) x₀ := by
    simpa only [div_eq_mul_inv] using (hp3.fun_sub hp2).fun_mul hinv0
  have hprod1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 * ((x 3 - x 2) / x 0))
      (n • proj4 2) x₀ := by
    refine (hp2.fun_mul hq1).congr_fderiv ?_
    ext v
    simp [x₀, proj4, mul_div_cancel_right₀ _ hN]
  have hq2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3 / x 0)
      (x₀ 3 • ((-(N ^ 2)⁻¹) • proj4 0) + (x₀ 0)⁻¹ • proj4 3) x₀ := by
    simpa only [div_eq_mul_inv] using hp3.fun_mul hinv0
  have hprod2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 3 / x 0) * x 2) (n • proj4 2) x₀ := by
    refine (hq2.fun_mul hp2).congr_fderiv ?_
    ext v
    simp [x₀, proj4, mul_div_cancel_right₀ _ hN]
  have hpi : HasFDerivAt (fun x (i : Fin 4) ↦ pairwiseSirField τ γ n x i)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        (proj4 i).comp
          (Matrix.toLin' (pairwiseSirJacobian τ γ n)).toContinuousLinearMap)
      x₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    match i with
    | ⟨0, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseSirField τ γ n x 0) _ x₀
      refine (hp2.const_mul (-τ)).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseSirJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
    | ⟨1, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseSirField τ γ n x 1) _ x₀
      refine ((hp2.const_mul τ).sub (hp1.const_mul γ)).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseSirJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
      ring
    | ⟨2, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseSirField τ γ n x 2) _ x₀
      have hrew : (fun x : Fin 4 → ℝ ↦ pairwiseSirField τ γ n x 2) =
          fun x ↦ -(τ + γ) * x 2 + τ * ((n - 1) / n) * (x 2 * ((x 3 - x 2) / x 0)) := by
        ext x
        simp [mul_div_assoc]
      rw [hrew]
      refine ((hp2.const_mul (-(τ + γ))).add
        (hprod1.const_mul (τ * ((n - 1) / n)))).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseSirJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
      field_simp [hn]
      ring
    | ⟨3, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseSirField τ γ n x 3) _ x₀
      have hrew : (fun x : Fin 4 → ℝ ↦ pairwiseSirField τ γ n x 3) =
          fun x ↦ -2 * τ * ((n - 1) / n) * ((x 3 / x 0) * x 2) := by
        ext x
        rw [pairwiseSirField_three]
        ring
      rw [hrew]
      refine (hprod2.const_mul (-2 * τ * ((n - 1) / n))).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseSirJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
      field_simp [hn]
  refine hpi.congr_fderiv ?_
  ext v i
  simp [proj4]

/-- Characteristic polynomial of `pairwiseSirJacobian τ γ n` is
`X ^ 2 * (X + C γ) * (X - C (τ * (n - 2) - γ))`. -/
theorem charpoly_pairwiseSirJacobian (τ γ n : ℝ) :
    (pairwiseSirJacobian τ γ n).charpoly =
      X ^ 2 * (X + C γ) * (X - C (τ * (n - 2) - γ)) := by
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 2 3
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := rfl
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := rfl
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := rfl
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := rfl
  rw [← Matrix.charpoly_reindex σ]
  have htri : ((pairwiseSirJacobian τ γ n).reindex σ σ).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [σ, Equiv.swap_apply_def, pairwiseSirJacobian]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  simp [Fin.prod_univ_four, σ, pairwiseSirJacobian, h0, h1, h2, h3,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- `λ = τ * (n - 2) - γ` is an eigenvalue of `pairwiseSirJacobian τ γ n`. -/
theorem aeval_charpoly_pairwiseSirJacobian (τ γ n : ℝ) :
    aeval (τ * (n - 2) - γ) (pairwiseSirJacobian τ γ n).charpoly = 0 := by
  rw [charpoly_pairwiseSirJacobian]
  simp

/-- Every real root `μ` of `pairwiseSirJacobian τ γ n` satisfies
`μ = 0 ∨ μ = -γ ∨ μ = τ * (n - 2) - γ`. -/
theorem root_charpoly_pairwiseSirJacobian_iff (τ γ n μ : ℝ) :
    aeval μ (pairwiseSirJacobian τ γ n).charpoly = 0 ↔
      μ = 0 ∨ μ = -γ ∨ μ = τ * (n - 2) - γ := by
  rw [charpoly_pairwiseSirJacobian]
  simp only [map_mul, map_pow, aeval_X, aeval_C, map_add, map_sub, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), add_eq_zero_iff_eq_neg, sub_eq_zero]
  tauto

end PairwiseSirOde

section PairwiseSirIdentifiability

/-- General initial-condition implicit final epidemic size relation for the closed pairwise SIR
model (`κ = (n - 1) / n`), relating `(S0, SI0, SS0)` at `t = 0` to `S_inf` as `t → ∞`. -/
@[expose] noncomputable def pairwiseSirFinalSizeGeneral (τ γ n S0 SI0 SS0 S_inf : ℝ) : Prop :=
  let κ : ℝ := (n - 1) / n
  τ * SS0 * S0 ^ (-2 * κ) * S_inf ^ κ - n * (τ + γ) * S_inf ^ (1 / n) =
    τ * (SI0 + SS0) * S0 ^ (-κ) - n * (τ + γ) * S0 ^ (1 / n)

theorem pairwiseSirFinalSizeGeneral_def (τ γ n S0 SI0 SS0 S_inf : ℝ) :
    pairwiseSirFinalSizeGeneral τ γ n S0 SI0 SS0 S_inf ↔
      τ * SS0 * S0 ^ (-2 * ((n - 1) / n)) * S_inf ^ ((n - 1) / n) -
          n * (τ + γ) * S_inf ^ (1 / n) =
        τ * (SI0 + SS0) * S0 ^ (-((n - 1) / n)) - n * (τ + γ) * S0 ^ (1 / n) :=
  Iff.rfl

/-- Derivation of `pairwiseSirFinalSizeGeneral` from two exact first integrals along an ODE
solution `x = ([S], [I], [SI], [SS])` of `pairwiseSirField` (`κ = (n - 1) / n`) with general
initial state `(S0, SI0, SS0)`: `[SS](t) * [S](t) ^ (-2κ)` is constant, reducing `[SI]` to a
second conserved quantity whose limits at `t = 0` and `t → ∞` yield the general final-size
equation. -/
theorem pairwiseSir_firstIntegral_finalSizeGeneral {τ γ n S0 SI0 SS0 S_inf : ℝ}
    {x : ℝ → Fin 4 → ℝ}
    (hτ : τ ≠ 0) (hn : n ≠ 0) (hS0_pos : 0 < S0) (hS_inf_pos : 0 < S_inf)
    (hode : IsOdeSolution (fun y (_ : Unit) ↦ pairwiseSirField τ γ n y) () x)
    (hS_pos : ∀ t : ℝ, 0 < x t 0)
    (hS0 : x 0 0 = S0) (hSI0 : x 0 2 = SI0) (hSS0 : x 0 3 = SS0)
    (hS_lim : Tendsto (fun t ↦ x t 0) atTop (nhds S_inf))
    (hSI_lim : Tendsto (fun t ↦ x t 2) atTop (nhds 0)) :
    pairwiseSirFinalSizeGeneral τ γ n S0 SI0 SS0 S_inf := by
  let S : ℝ → ℝ := fun t ↦ x t 0
  let SI : ℝ → ℝ := fun t ↦ x t 2
  let SS : ℝ → ℝ := fun t ↦ x t 3
  let κ : ℝ := (n - 1) / n
  have h1n_sub : 1 / n - 1 = -κ := by dsimp [κ]; field_simp [hn]; ring
  rw [isOdeSolution_def] at hode
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (-τ * SI t) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 0
    simpa [S, SI] using ht
  have hSI_deriv : ∀ t : ℝ,
      HasDerivAt SI (-(τ + γ) * SI t + τ * κ * (SI t * (SS t - SI t) / S t)) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 2
    simpa [S, SI, SS, κ] using ht
  have hSS_deriv : ∀ t : ℝ, HasDerivAt SS (-2 * τ * κ * (SS t * SI t / S t)) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 3
    simpa [S, SI, SS, κ] using ht
  let U : ℝ → ℝ := fun t ↦ SS t * S t ^ (-2 * κ)
  have hU_hasDeriv : ∀ t : ℝ, HasDerivAt U 0 t := by
    intro t
    have hSt_pos : 0 < S t := hS_pos t
    have hSt_ne : S t ≠ 0 := ne_of_gt hSt_pos
    have hpow := (hS_deriv t).rpow_const (p := -2 * κ) (Or.inl hSt_ne)
    refine ((hSS_deriv t).mul hpow).congr_deriv ?_
    have hpow_sub : S t ^ (-2 * κ - 1) = S t ^ (-2 * κ) / S t := by
      rw [Real.rpow_sub hSt_pos, Real.rpow_one]
    rw [hpow_sub]
    field_simp [hSt_ne]
    ring
  have hU_const : ∀ t : ℝ, U t = U 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hU_hasDeriv s).differentiableAt)
      (fun s ↦ (hU_hasDeriv s).deriv) t 0
  let C : ℝ := SS0 * S0 ^ (-2 * κ)
  have hSS_eq : ∀ t : ℝ, SS t = C * S t ^ (2 * κ) := by
    intro t
    have hSt_pos : 0 < S t := hS_pos t
    have hUt : U t = C := by
      rw [hU_const t]
      dsimp [U, C, SS, S]
      rw [hS0, hSS0]
    have hmul : S t ^ (-2 * κ) * S t ^ (2 * κ) = 1 := by
      rw [← Real.rpow_add hSt_pos, show -2 * κ + 2 * κ = 0 by ring, Real.rpow_zero]
    calc
      SS t = SS t * (S t ^ (-2 * κ) * S t ^ (2 * κ)) := by rw [hmul, mul_one]
      _ = U t * S t ^ (2 * κ) := by dsimp [U]; ring
      _ = C * S t ^ (2 * κ) := by rw [hUt]
  let W : ℝ → ℝ := fun t ↦
    SI t * S t ^ (-κ) - (n * (τ + γ) / τ) * S t ^ (1 / n) + C * S t ^ κ
  have hW_hasDeriv : ∀ t : ℝ, HasDerivAt W 0 t := by
    intro t
    have hSt_pos : 0 < S t := hS_pos t
    have hSt_ne : S t ≠ 0 := ne_of_gt hSt_pos
    have h1 := (hSI_deriv t).mul ((hS_deriv t).rpow_const (p := -κ) (Or.inl hSt_ne))
    have h2 := ((hS_deriv t).rpow_const (p := 1 / n) (Or.inl hSt_ne)).const_mul (n * (τ + γ) / τ)
    have h3 := ((hS_deriv t).rpow_const (p := κ) (Or.inl hSt_ne)).const_mul C
    refine ((h1.sub h2).add h3).congr_deriv ?_
    have hpow_negκ : S t ^ (-κ - 1) = S t ^ (-κ) / S t := by
      rw [Real.rpow_sub hSt_pos, Real.rpow_one]
    have hpow_1n : S t ^ (1 / n - 1) = S t ^ (-κ) := by rw [h1n_sub]
    have hpow_link : S t ^ (2 * κ) * S t ^ (-κ) / S t = S t ^ (κ - 1) := by
      rw [← Real.rpow_add hSt_pos, show 2 * κ + -κ = κ by ring,
        Real.rpow_sub hSt_pos κ 1, Real.rpow_one]
    rw [hpow_negκ, hpow_1n, hSS_eq t]
    have hlhs :
        ((-(τ + γ) * SI t + τ * κ * (SI t * (C * S t ^ (2 * κ) - SI t) / S t)) * S t ^ (-κ) +
            SI t * (-τ * SI t * -κ * (S t ^ (-κ) / S t)) -
          n * (τ + γ) / τ * (-τ * SI t * (1 / n) * S t ^ (-κ)) +
          C * (-τ * SI t * κ * S t ^ (κ - 1))) =
        τ * κ * C * SI t * (S t ^ (2 * κ) * S t ^ (-κ) / S t - S t ^ (κ - 1)) := by
      field_simp [hτ, hn, hSt_ne]
      ring
    rw [hlhs, hpow_link, sub_self, mul_zero]
  have hW_const : ∀ t : ℝ, W t = W 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hW_hasDeriv s).differentiableAt)
      (fun s ↦ (hW_hasDeriv s).deriv) t 0
  have hS0_pow_rel : S0 ^ (-2 * κ) * S0 ^ κ = S0 ^ (-κ) := by
    rw [← Real.rpow_add hS0_pos]
    congr 1
    ring
  have hW0 : W 0 = (SI0 + SS0) * S0 ^ (-κ) - (n * (τ + γ) / τ) * S0 ^ (1 / n) := by
    dsimp [W, SI, S, C]
    rw [hS0, hSI0]
    calc
      SI0 * S0 ^ (-κ) - (n * (τ + γ) / τ) * S0 ^ (1 / n) + SS0 * S0 ^ (-2 * κ) * S0 ^ κ
          = SI0 * S0 ^ (-κ) - (n * (τ + γ) / τ) * S0 ^ (1 / n) +
              SS0 * (S0 ^ (-2 * κ) * S0 ^ κ) := by ring
      _ = SI0 * S0 ^ (-κ) - (n * (τ + γ) / τ) * S0 ^ (1 / n) + SS0 * S0 ^ (-κ) := by
            rw [hS0_pow_rel]
      _ = (SI0 + SS0) * S0 ^ (-κ) - (n * (τ + γ) / τ) * S0 ^ (1 / n) := by ring
  have hS_inf_ne : S_inf ≠ 0 := ne_of_gt hS_inf_pos
  have hlim_negκ : Tendsto (fun t ↦ S t ^ (-κ)) atTop (nhds (S_inf ^ (-κ))) :=
    (Real.continuousAt_rpow_const S_inf (-κ) (Or.inl hS_inf_ne)).tendsto.comp hS_lim
  have hlim_1n : Tendsto (fun t ↦ S t ^ (1 / n)) atTop (nhds (S_inf ^ (1 / n))) :=
    (Real.continuousAt_rpow_const S_inf (1 / n) (Or.inl hS_inf_ne)).tendsto.comp hS_lim
  have hlim_κ : Tendsto (fun t ↦ S t ^ κ) atTop (nhds (S_inf ^ κ)) :=
    (Real.continuousAt_rpow_const S_inf κ (Or.inl hS_inf_ne)).tendsto.comp hS_lim
  have hW_lim : Tendsto W atTop
      (nhds (0 * S_inf ^ (-κ) - (n * (τ + γ) / τ) * S_inf ^ (1 / n) + C * S_inf ^ κ)) :=
    ((hSI_lim.mul hlim_negκ).sub (tendsto_const_nhds.mul hlim_1n)).add
      (tendsto_const_nhds.mul hlim_κ)
  have hW_eq := tendsto_nhds_unique hW_lim (tendsto_const_nhds.congr (fun t ↦ (hW_const t).symm))
  rw [hW0, zero_mul, zero_sub] at hW_eq
  have hmul := congrArg (τ * ·) hW_eq
  rw [pairwiseSirFinalSizeGeneral_def]
  dsimp [C, κ] at hmul
  field_simp [hτ] at hmul
  rw [show -(2 * (n - 1) / n) = -2 * ((n - 1) / n) by ring] at hmul
  linarith

/-- Algebraic specialization of `pairwiseSirFinalSizeGeneral` to the disease-free initial limit
`(S0, SI0, SS0) = (N, 0, n * N)` and `S_inf = N * s_inf` (`n ≠ 0`, `N > 0`, `s_inf > 0`): yields
`τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) = 0`. -/
theorem pairwiseSirFinalSizeGeneral_dfe {τ γ n N s_inf : ℝ}
    (hn : n ≠ 0) (hN : 0 < N) (hs_inf : 0 < s_inf) :
    pairwiseSirFinalSizeGeneral τ γ n N 0 (n * N) (N * s_inf) ↔
      τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) = 0 := by
  set κ : ℝ := (n - 1) / n
  have hκ_sub : 1 - κ = 1 / n := by dsimp [κ]; field_simp [hn]; ring
  have hκ_add : κ + 1 / n = 1 := by linarith
  have hN_pow1 : N * N ^ (-2 * κ) * N ^ κ = N ^ (1 / n) := by
    calc
      N * N ^ (-2 * κ) * N ^ κ = N ^ (1 : ℝ) * N ^ (-2 * κ) * N ^ κ := by rw [Real.rpow_one]
      _ = N ^ (1 + -2 * κ + κ) := by rw [Real.rpow_add hN, Real.rpow_add hN]
      _ = N ^ (1 / n) := by rw [show 1 + -2 * κ + κ = 1 / n by linarith [hκ_sub]]
  have hN_pow2 : N * N ^ (-κ) = N ^ (1 / n) := by
    calc
      N * N ^ (-κ) = N ^ (1 : ℝ) * N ^ (-κ) := by rw [Real.rpow_one]
      _ = N ^ (1 + -κ) := by rw [Real.rpow_add hN]
      _ = N ^ (1 / n) := by rw [show 1 + -κ = 1 / n by linarith [hκ_sub]]
  have hN_pow_pos : 0 < N ^ (1 / n) := Real.rpow_pos_of_pos hN _
  have hs_1n_pos : 0 < s_inf ^ (1 / n) := Real.rpow_pos_of_pos hs_inf _
  have hs_κ_1n : s_inf ^ κ * s_inf ^ (1 / n) = s_inf := by
    rw [← Real.rpow_add hs_inf, hκ_add, Real.rpow_one]
  have hs_2n : s_inf ^ (1 / n) * s_inf ^ (1 / n) = s_inf ^ (2 / n) := by
    rw [← Real.rpow_add hs_inf, show 1 / n + 1 / n = 2 / n by ring]
  rw [pairwiseSirFinalSizeGeneral_def, zero_add]
  change (τ * (n * N) * N ^ (-2 * κ) * (N * s_inf) ^ κ -
      n * (τ + γ) * (N * s_inf) ^ (1 / n) =
    τ * (n * N) * N ^ (-κ) - n * (τ + γ) * N ^ (1 / n)) ↔
      τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) = 0
  rw [Real.mul_rpow hN.le hs_inf.le, Real.mul_rpow hN.le hs_inf.le]
  have hlhs_eq :
      τ * (n * N) * N ^ (-2 * κ) * (N ^ κ * s_inf ^ κ) -
          n * (τ + γ) * (N ^ (1 / n) * s_inf ^ (1 / n)) =
        n * N ^ (1 / n) * (τ * s_inf ^ κ - (τ + γ) * s_inf ^ (1 / n)) := by
    calc
      τ * (n * N) * N ^ (-2 * κ) * (N ^ κ * s_inf ^ κ) -
          n * (τ + γ) * (N ^ (1 / n) * s_inf ^ (1 / n))
          = n * τ * (N * N ^ (-2 * κ) * N ^ κ) * s_inf ^ κ -
              n * N ^ (1 / n) * ((τ + γ) * s_inf ^ (1 / n)) := by ring
      _ = n * τ * N ^ (1 / n) * s_inf ^ κ -
            n * N ^ (1 / n) * ((τ + γ) * s_inf ^ (1 / n)) := by rw [hN_pow1]
      _ = n * N ^ (1 / n) * (τ * s_inf ^ κ - (τ + γ) * s_inf ^ (1 / n)) := by ring
  have hrhs_eq :
      τ * (n * N) * N ^ (-κ) - n * (τ + γ) * N ^ (1 / n) =
        n * N ^ (1 / n) * (τ - (τ + γ)) := by
    calc
      τ * (n * N) * N ^ (-κ) - n * (τ + γ) * N ^ (1 / n)
          = n * τ * (N * N ^ (-κ)) - n * N ^ (1 / n) * (τ + γ) := by ring
      _ = n * τ * N ^ (1 / n) - n * N ^ (1 / n) * (τ + γ) := by rw [hN_pow2]
      _ = n * N ^ (1 / n) * (τ - (τ + γ)) := by ring
  rw [hlhs_eq, hrhs_eq, mul_right_inj' (mul_ne_zero hn (ne_of_gt hN_pow_pos)), ← sub_eq_zero]
  have hscaled :
      (τ * s_inf ^ κ - (τ + γ) * s_inf ^ (1 / n) - (τ - (τ + γ))) * s_inf ^ (1 / n) =
        τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) := by
    calc
      (τ * s_inf ^ κ - (τ + γ) * s_inf ^ (1 / n) - (τ - (τ + γ))) * s_inf ^ (1 / n)
          = τ * (s_inf ^ κ * s_inf ^ (1 / n)) -
              (τ + γ) * (s_inf ^ (1 / n) * s_inf ^ (1 / n)) + γ * s_inf ^ (1 / n) := by ring
      _ = τ * s_inf - (τ + γ) * s_inf ^ (2 / n) + γ * s_inf ^ (1 / n) := by
            rw [hs_κ_1n, hs_2n]
      _ = τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) := by ring
  constructor
  · intro h
    rw [← hscaled, h, zero_mul]
  · intro h
    rw [← hscaled] at h
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hs_1n_pos)

/-- Joint non-vacuity of `pairwiseSirFinalSizeGeneral` for strictly positive initial infection
`SI0 > 0` and nontrivial epidemic `0 < s_inf < 1` (`n > 2`, `γ > 0`). -/
theorem pairwiseSirFinalSizeGeneral_exists_pos_of_si0_pos {γ n SI0 s_inf : ℝ}
    (hγ : 0 < γ) (hn : 2 < n) (hSI0 : 0 < SI0) (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    ∃ τ > 0, pairwiseSirFinalSizeGeneral τ γ n 1 SI0 n s_inf := by
  have hn0 : 0 < n := by linarith
  have h1n_lt_κ : 1 / n < (n - 1) / n := by
    rw [div_lt_div_iff_of_pos_right hn0]
    linarith
  have hpow_lt : s_inf ^ ((n - 1) / n) < s_inf ^ (1 / n) :=
    Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 h1n_lt_κ
  have hpow1_lt : s_inf ^ (1 / n) < 1 :=
    Real.rpow_lt_one hs0.le hs1 (div_pos zero_lt_one hn0)
  set a := s_inf ^ ((n - 1) / n)
  set b := s_inf ^ (1 / n)
  set denom := n * (a - b) - SI0
  have hden_neg : denom < 0 := by
    dsimp [denom]
    nlinarith
  have hnum_neg : n * γ * (b - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hn0 hγ) (sub_neg.mpr hpow1_lt)
  let τ := n * γ * (b - 1) / denom
  refine ⟨τ, div_pos_of_neg_of_neg hnum_neg hden_neg, ?_⟩
  rw [pairwiseSirFinalSizeGeneral_def]
  simp only [Real.one_rpow, mul_one]
  change τ * n * a - n * (τ + γ) * b = τ * (SI0 + n) - n * (τ + γ)
  have hden_ne : denom ≠ 0 := ne_of_lt hden_neg
  dsimp [τ]
  field_simp [hden_ne]
  dsimp [denom]
  ring

/-- Coupled eigenvalue and final-size system for the pairwise SIR model (`κ = (n - 1) / n`). -/
@[expose] noncomputable def pairwiseSirSystem (lam s_inf τ γ n : ℝ) : Prop :=
  τ * (n - 2) - γ = lam ∧
    τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) = 0

theorem pairwiseSirSystem_def (lam s_inf τ γ n : ℝ) :
    pairwiseSirSystem lam s_inf τ γ n ↔
      τ * (n - 2) - γ = lam ∧
        τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) = 0 :=
  Iff.rfl

/-- Determinant of the linear `(τ, γ)` system in `pairwiseSirSystem` for fixed `n`. -/
@[expose] noncomputable def pairwiseSirDet (s_inf n : ℝ) : ℝ :=
  (n - 2) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) + (s_inf - s_inf ^ (2 / n))

theorem pairwiseSirDet_def (s_inf n : ℝ) :
    pairwiseSirDet s_inf n =
      (n - 2) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) + (s_inf - s_inf ^ (2 / n)) :=
  rfl

/-- For `n > 2` and `s_inf ∈ (0, 1)`, `pairwiseSirDet s_inf n` is strictly positive. -/
theorem pairwiseSirDet_pos {s_inf n : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    0 < pairwiseSirDet s_inf n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  set b := s_inf ^ (1 / n)
  have hb0 : 0 < b := Real.rpow_pos_of_pos hs0 _
  have hb1 : b < 1 := Real.rpow_lt_one hs0.le hs1 (div_pos zero_lt_one hn0)
  have hb2 : s_inf ^ (2 / n) = b ^ 2 := by
    dsimp [b]
    rw [← Real.rpow_natCast (s_inf ^ (1 / n)) 2, ← Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  have hbn : s_inf = b ^ n := by
    dsimp [b]
    rw [← Real.rpow_mul hs0.le, one_div_mul_cancel (ne_of_gt hn0), Real.rpow_one]
  have hbn1 : b ^ (n - 1) ≠ 1 :=
    ne_of_lt (Real.rpow_lt_one hb0.le hb1 hn1)
  have hamgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos
    (div_pos zero_lt_one hn1) (div_pos hn2 hn1)
    (Real.rpow_nonneg hb0.le (n - 1)) zero_le_one
    (by field_simp [ne_of_gt hn1]; ring)).mpr hbn1
  have hgeom : (b ^ (n - 1)) ^ (1 / (n - 1)) * (1 : ℝ) ^ ((n - 2) / (n - 1)) = b := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul hb0.le, mul_one_div_cancel (ne_of_gt hn1),
      Real.rpow_one]
  rw [hgeom] at hamgm
  have hscaled : (n - 1) * b < b ^ (n - 1) + (n - 2) := by
    have := mul_lt_mul_of_pos_left hamgm hn1
    field_simp [ne_of_gt hn1] at this
    linarith
  have hmul_b : 0 < b * ((n - 2) * (1 - b) + (b ^ (n - 1) - b)) := by
    apply mul_pos hb0
    linarith
  have hpow_n : b * b ^ (n - 1) = b ^ n := by
    calc
      b * b ^ (n - 1) = b ^ (1 : ℝ) * b ^ (n - 1) := by rw [Real.rpow_one]
      _ = b ^ (1 + (n - 1)) := (Real.rpow_add hb0 _ _).symm
      _ = b ^ n := by ring_nf
  have h1 : s_inf ^ (1 / n) = b := rfl
  rw [pairwiseSirDet_def, hb2, h1, hbn]
  linarith [hmul_b, hpow_n]

/-- When `n > 2` and `s_inf ∈ (0, 1)`, `pairwiseSirSystem` uniquely determines `(τ, γ)`. -/
theorem pairwiseSirSystem_iff_unique_tau_gamma {lam s_inf n τ γ : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    pairwiseSirSystem lam s_inf τ γ n ↔
      τ = lam * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / pairwiseSirDet s_inf n ∧
      γ = -lam * (s_inf - s_inf ^ (2 / n)) / pairwiseSirDet s_inf n := by
  have hdet : pairwiseSirDet s_inf n ≠ 0 :=
    ne_of_gt (pairwiseSirDet_pos hs0 hs1 hn)
  rw [pairwiseSirSystem_def, pairwiseSirDet_def]
  rw [pairwiseSirDet_def] at hdet
  constructor
  · rintro ⟨h1, h2⟩
    have hγ_eq : γ * ((n - 2) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) + (s_inf - s_inf ^ (2 / n))) =
        -lam * (s_inf - s_inf ^ (2 / n)) := by
      calc
        γ * ((n - 2) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) + (s_inf - s_inf ^ (2 / n)))
            = (n - 2) * (τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)))
              - (τ * (n - 2) - γ - lam) * (s_inf - s_inf ^ (2 / n))
              - lam * (s_inf - s_inf ^ (2 / n)) := by ring
        _ = -lam * (s_inf - s_inf ^ (2 / n)) := by rw [h2, h1]; ring
    have hγ := eq_div_of_mul_eq hdet hγ_eq
    have hτ_eq : τ * ((n - 2) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) + (s_inf - s_inf ^ (2 / n))) =
        lam * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) := by
      calc
        τ * ((n - 2) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) + (s_inf - s_inf ^ (2 / n)))
            = (τ * (n - 2) - γ) * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) +
              (τ * (s_inf - s_inf ^ (2 / n)) + γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n))) := by ring
        _ = lam * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) := by rw [h1, h2]; ring
    exact ⟨eq_div_of_mul_eq hdet hτ_eq, hγ⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, ← sub_div, div_eq_iff hdet]
      ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
      left
      ring

/-- Leading-eigenvalue curve `τ = (lam + γ) / (n - 2)` in the `(n, τ)` plane. -/
@[expose] noncomputable def pairwiseTauEig (lam γ n : ℝ) : ℝ :=
  (lam + γ) / (n - 2)

theorem pairwiseTauEig_def (lam γ n : ℝ) :
    pairwiseTauEig lam γ n = (lam + γ) / (n - 2) := rfl

/-- Final-size curve `τ = γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / (s_inf ^ (2 / n) - s_inf)`
in the `(n, τ)` plane. -/
@[expose] noncomputable def pairwiseTauFs (γ s_inf n : ℝ) : ℝ :=
  γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / (s_inf ^ (2 / n) - s_inf)

theorem pairwiseTauFs_def (γ s_inf n : ℝ) :
    pairwiseTauFs γ s_inf n =
      γ * (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / (s_inf ^ (2 / n) - s_inf) := rfl

/-- Reduced single-variable function `f(n) = ((s_inf ^ (1 / n) - s_inf ^ (2 / n)) /
(s_inf ^ (2 / n) - s_inf)) * (n - 2)` in the pairwise SIR model. -/
@[expose] noncomputable def pairwiseF (s_inf n : ℝ) : ℝ :=
  (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / (s_inf ^ (2 / n) - s_inf) * (n - 2)

theorem pairwiseF_def (s_inf n : ℝ) :
    pairwiseF s_inf n =
      (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / (s_inf ^ (2 / n) - s_inf) * (n - 2) := rfl

/-- Lower boundary limit `f_2 = 2 * (s_inf - sqrt s_inf) / (s_inf * log s_inf)` as `n → 2`. -/
@[expose] noncomputable def pairwiseF2 (s_inf : ℝ) : ℝ :=
  2 * (s_inf - Real.sqrt s_inf) / (s_inf * Real.log s_inf)

theorem pairwiseF2_def (s_inf : ℝ) :
    pairwiseF2 s_inf = 2 * (s_inf - Real.sqrt s_inf) / (s_inf * Real.log s_inf) := rfl

/-- Upper asymptotic limit `f_∞ = log s_inf / (s_inf - 1)` as `n → ∞`. -/
@[expose] noncomputable def pairwiseFInf (s_inf : ℝ) : ℝ :=
  Real.log s_inf / (s_inf - 1)

theorem pairwiseFInf_def (s_inf : ℝ) :
    pairwiseFInf s_inf = Real.log s_inf / (s_inf - 1) := rfl

/-- For `s_inf ∈ (0, 1)` and `n > 2`, the denominator `s_inf ^ (2 / n) - s_inf` is strictly
positive. -/
theorem pairwiseF_denom_pos {s_inf n : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    0 < s_inf ^ (2 / n) - s_inf := by
  have hlt : 2 / n < 1 := (div_lt_one (by linarith)).mpr hn
  have hpow : s_inf ^ (1 : ℝ) < s_inf ^ (2 / n) := Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hlt
  rw [Real.rpow_one] at hpow
  linarith

/-- For `s_inf ∈ (0, 1)` and `n > 2`, `pairwiseSirSystem` is an instance of the general
affine-in-`τ` linear system `affineLinearSystem` with `l(n) = n - 2` and
`A(n) = (s_inf ^ (1 / n) - s_inf ^ (2 / n)) / (s_inf ^ (2 / n) - s_inf)`. -/
theorem pairwiseSirSystem_iff_affineLinearSystem {lam s_inf τ γ n : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    pairwiseSirSystem lam s_inf τ γ n ↔
      affineLinearSystem (fun m ↦ m - 2)
        (fun m ↦ (s_inf ^ (1 / m) - s_inf ^ (2 / m)) / (s_inf ^ (2 / m) - s_inf))
        lam n τ γ := by
  have hden : s_inf ^ (2 / n) - s_inf ≠ 0 := ne_of_gt (pairwiseF_denom_pos hs0 hs1 hn)
  rw [pairwiseSirSystem_def, affineLinearSystem_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [sub_eq_zero]
    field_simp [hden]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [sub_eq_zero] at h2
    have hmul := congrArg ((s_inf ^ (2 / n) - s_inf) * ·) h2
    field_simp [hden] at hmul
    linarith

/-- Eliminating `τ` between `pairwiseTauEig` and `pairwiseTauFs` reduces the system to
`lam + γ = γ * pairwiseF s_inf n`. -/
theorem pairwiseTauEig_eq_pairwiseTauFs_iff {lam γ s_inf n : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    pairwiseTauEig lam γ n = pairwiseTauFs γ s_inf n ↔ lam + γ = γ * pairwiseF s_inf n := by
  have hn2 : n - 2 ≠ 0 := by linarith
  have hden : s_inf ^ (2 / n) - s_inf ≠ 0 :=
    ne_of_gt (pairwiseF_denom_pos hs0 hs1 hn)
  rw [pairwiseTauEig_def, pairwiseTauFs_def, pairwiseF_def]
  rw [div_eq_div_iff hn2 hden]
  constructor <;> intro h <;>
    (field_simp [hden] at *; linarith)

/-- For all `s_inf ∈ (0, 1)` and `n > 2`, `1 < pairwiseF s_inf n`. -/
theorem one_lt_pairwiseF {s_inf n : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    1 < pairwiseF s_inf n := by
  have hden : 0 < s_inf ^ (2 / n) - s_inf := pairwiseF_denom_pos hs0 hs1 hn
  have hdet : 0 < pairwiseSirDet s_inf n := pairwiseSirDet_pos hs0 hs1 hn
  rw [pairwiseSirDet_def] at hdet
  rw [pairwiseF_def, div_mul_eq_mul_div, one_lt_div hden]
  linarith [hdet]

/-- Intended-domain non-vacuity: for any `γ > 0`, `s_inf ∈ (0, 1)`, and `n > 2`, there exist
`lam > 0` and `τ > 0` solving `pairwiseSirSystem lam s_inf τ γ n`. -/
theorem pairwiseSir_exists_positive_solution {γ s_inf n : ℝ}
    (hγ : 0 < γ) (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 2 < n) :
    let τ := pairwiseTauFs γ s_inf n
    let lam := τ * (n - 2) - γ
    0 < τ ∧ 0 < lam ∧ pairwiseSirSystem lam s_inf τ γ n := by
  intro τ lam
  have hden : 0 < s_inf ^ (2 / n) - s_inf := pairwiseF_denom_pos hs0 hs1 hn
  have hnum : 0 < s_inf ^ (1 / n) - s_inf ^ (2 / n) := by
    have hlt : 1 / n < 2 / n := div_lt_div_of_pos_right one_lt_two (by linarith)
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hlt)
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    rw [pairwiseTauFs_def]
    exact div_pos (mul_pos hγ hnum) hden
  have hlam_eq : lam = γ * (pairwiseF s_inf n - 1) := by
    dsimp [lam, τ]
    rw [pairwiseTauFs_def, pairwiseF_def]
    ring
  have hlam_pos : 0 < lam := by
    rw [hlam_eq]
    exact mul_pos hγ (sub_pos.mpr (one_lt_pairwiseF hs0 hs1 hn))
  refine ⟨hτ_pos, hlam_pos, ?_⟩
  rw [pairwiseSirSystem_def]
  refine ⟨rfl, ?_⟩
  dsimp [τ]
  rw [pairwiseTauFs_def]
  field_simp [ne_of_gt hden]
  ring

/-- Two-sided punctured limit `lim_{n → 2, n ≠ 2} pairwiseF s_inf n = pairwiseF2 s_inf` for
`s_inf ∈ (0, 1)`. -/
theorem tendsto_pairwiseF_two_punctured {s_inf : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    Tendsto (pairwiseF s_inf) (nhdsWithin 2 {2}ᶜ) (nhds (pairwiseF2 s_inf)) := by
  have hlog_ne : Real.log s_inf ≠ 0 := ne_of_lt (Real.log_neg hs0 hs1)
  have hden_ne : s_inf * Real.log s_inf ≠ 0 := mul_ne_zero (ne_of_gt hs0) hlog_ne
  have hnhds : Tendsto (fun n : ℝ ↦ n) (nhdsWithin 2 {2}ᶜ) (nhds 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hdiv1 : Tendsto (fun n : ℝ ↦ 1 / n) (nhdsWithin 2 {2}ᶜ) (nhds ((1 : ℝ) / 2)) :=
    tendsto_const_nhds.div hnhds (by norm_num)
  have hdiv2 : Tendsto (fun n : ℝ ↦ 2 / n) (nhdsWithin 2 {2}ᶜ) (nhds ((2 : ℝ) / 2)) :=
    tendsto_const_nhds.div hnhds (by norm_num)
  have h1 : Tendsto (fun n : ℝ ↦ s_inf ^ (1 / n) - s_inf ^ (2 / n))
      (nhdsWithin 2 {2}ᶜ) (nhds (Real.sqrt s_inf - s_inf)) := by
    have ha : Tendsto (fun n : ℝ ↦ s_inf ^ (1 / n)) (nhdsWithin 2 {2}ᶜ)
        (nhds (s_inf ^ ((1 : ℝ) / 2))) :=
      (Real.continuousAt_const_rpow (ne_of_gt hs0)).tendsto.comp hdiv1
    have hb : Tendsto (fun n : ℝ ↦ s_inf ^ (2 / n)) (nhdsWithin 2 {2}ᶜ)
        (nhds (s_inf ^ ((2 : ℝ) / 2))) :=
      (Real.continuousAt_const_rpow (ne_of_gt hs0)).tendsto.comp hdiv2
    rw [Real.sqrt_eq_rpow]
    simpa [div_self (by norm_num : (2 : ℝ) ≠ 0)] using ha.sub hb
  have hderiv : HasDerivAt (fun x : ℝ ↦ s_inf ^ x) (s_inf ^ (1 : ℝ) * Real.log s_inf) 1 := by
    simpa [mul_comm] using ((hasDerivAt_id (1 : ℝ)).const_rpow hs0)
  have hgt1 : ∀ᶠ n : ℝ in nhdsWithin 2 {2}ᶜ, (1 : ℝ) < n :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds one_lt_two)
  have hslope : Tendsto (fun n : ℝ ↦ (s_inf ^ (2 / n) - s_inf) / (2 / n - 1))
      (nhdsWithin 2 {2}ᶜ) (nhds (s_inf * Real.log s_inf)) := by
    have h2n : Tendsto (fun n : ℝ ↦ 2 / n) (nhdsWithin 2 {2}ᶜ) (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hdiv2
      · filter_upwards [self_mem_nhdsWithin, hgt1] with n hn_ne hn1
        intro h
        apply hn_ne
        have hn0 : n ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn1)
        rw [mem_singleton_iff, div_eq_one_iff_eq hn0] at h
        exact h.symm
    have hbase := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp h2n
    simpa [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul,
      Real.rpow_one] using hbase
  have h2 : Tendsto (fun n : ℝ ↦ (n - 2) / (s_inf ^ (2 / n) - s_inf))
      (nhdsWithin 2 {2}ᶜ) (nhds (-2 / (s_inf * Real.log s_inf))) := by
    have hinv : Tendsto (fun n : ℝ ↦ 1 / ((s_inf ^ (2 / n) - s_inf) / (2 / n - 1)) * (n / -1))
        (nhdsWithin 2 {2}ᶜ) (nhds (1 / (s_inf * Real.log s_inf) * (2 / -1))) :=
      (tendsto_const_nhds.div hslope hden_ne).mul (hnhds.div_const (-1 : ℝ))
    have hlim_eq : 1 / (s_inf * Real.log s_inf) * (2 / -1) = -2 / (s_inf * Real.log s_inf) := by
      ring
    rw [hlim_eq] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hgt1] with n hn_ne hn1
    have hn0 : n ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn1)
    have h2n_ne_one : 2 / n ≠ 1 := by
      intro h
      apply hn_ne
      rw [mem_singleton_iff]
      exact (div_eq_one_iff_eq hn0).mp h |>.symm
    have h2n_ne : 2 / n - 1 ≠ 0 := sub_ne_zero.mpr h2n_ne_one
    have hden' : s_inf ^ (2 / n) - s_inf ≠ 0 := by
      rcases lt_or_gt_of_ne h2n_ne_one with hlt | hgt
      · have hpow := Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hlt
        rw [Real.rpow_one] at hpow
        exact ne_of_gt (sub_pos.mpr hpow)
      · have hpow := Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hgt
        rw [Real.rpow_one] at hpow
        exact ne_of_lt (sub_neg.mpr hpow)
    field_simp [h2n_ne, hden']
    ring
  have hprod := h1.mul h2
  refine (hprod.congr' ?_).trans (le_of_eq (congrArg nhds ?_))
  · filter_upwards [self_mem_nhdsWithin] with n _
    rw [pairwiseF_def]
    ring
  · rw [pairwiseF2_def]
    field_simp [hden_ne]
    ring

/-- Right-hand limit `lim_{n → 2⁺} pairwiseF s_inf n = pairwiseF2 s_inf` for `s_inf ∈ (0, 1)`. -/
theorem tendsto_pairwiseF_two {s_inf : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    Tendsto (pairwiseF s_inf) (nhdsWithin 2 (Ioi 2)) (nhds (pairwiseF2 s_inf)) :=
  (tendsto_pairwiseF_two_punctured hs0 hs1).mono_left
    (nhdsWithin_mono 2 fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))

/-- `lim_{n → ∞} pairwiseF s_inf n = pairwiseFInf s_inf` for `s_inf ∈ (0, 1)`. -/
theorem tendsto_pairwiseF_atTop {s_inf : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    Tendsto (pairwiseF s_inf) atTop (nhds (pairwiseFInf s_inf)) := by
  have hs1_ne : s_inf - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hs1)
  have h1s_ne : 1 - s_inf ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
  have hdiv1 : Tendsto (fun n : ℝ ↦ 1 / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv2 : Tendsto (fun n : ℝ ↦ 2 / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv_atTop : Tendsto (fun n : ℝ ↦ 1 / n) atTop (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hdiv1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact div_pos zero_lt_one hn
  have hderiv : HasDerivAt (fun x : ℝ ↦ s_inf ^ x) (s_inf ^ (0 : ℝ) * Real.log s_inf) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_rpow hs0)
  have hslope : Tendsto (fun n : ℝ ↦ (s_inf ^ (1 / n) - 1) / (1 / n))
      atTop (nhds (Real.log s_inf)) := by
    have hbase := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
      (tendsto_nhdsWithin_mono_right (fun _ hx ↦ ne_of_gt hx) hinv_atTop)
    simpa [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul,
      Real.rpow_zero] using hbase
  have h1n : Tendsto (fun n : ℝ ↦ s_inf ^ (1 / n)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (ne_of_gt hs0)).tendsto.comp hdiv1
  have h2n : Tendsto (fun n : ℝ ↦ s_inf ^ (2 / n)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (ne_of_gt hs0)).tendsto.comp hdiv2
  have htail : Tendsto (fun n : ℝ ↦ (1 - 2 / n) / (s_inf ^ (2 / n) - s_inf))
      atTop (nhds (1 / (1 - s_inf))) := by
    have hnum : Tendsto (fun n : ℝ ↦ 1 - 2 / n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv2
    have hden : Tendsto (fun n : ℝ ↦ s_inf ^ (2 / n) - s_inf) atTop (nhds (1 - s_inf)) :=
      h2n.sub tendsto_const_nhds
    exact hnum.div hden h1s_ne
  have hprod := ((hslope.mul h1n).mul htail).neg
  refine (hprod.congr' ?_).trans (le_of_eq (congrArg nhds ?_))
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with n hn
    have hn_ne : n ≠ 0 := ne_of_gt (by linarith)
    have hden' : s_inf ^ (2 / n) - s_inf ≠ 0 := ne_of_gt (pairwiseF_denom_pos hs0 hs1 hn)
    have h2n_eq : s_inf ^ (2 / n) = (s_inf ^ (1 / n)) ^ 2 := by
      rw [← Real.rpow_natCast (s_inf ^ (1 / n)) 2, ← Real.rpow_mul hs0.le]
      congr 1
      push_cast
      ring
    rw [pairwiseF_def]
    rw [h2n_eq] at hden' ⊢
    field_simp [hn_ne, hden']
    ring
  · rw [pairwiseFInf_def]
    field_simp [hs1_ne, h1s_ne]
    ring

end PairwiseSirIdentifiability

section PairwiseKappaOne

/-- Closed pairwise SIR vector field with closure factor `κ = 1` on `Fin 4 → ℝ`, ordered as
`([S], [I], [SI], [SS])`. -/
@[expose] noncomputable def pairwiseKappaOneField (τ γ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-τ * x 2,
    τ * x 2 - γ * x 1,
    -(τ + γ) * x 2 + τ * (x 2 * (x 3 - x 2) / x 0),
    -2 * τ * (x 3 * x 2 / x 0)]

theorem pairwiseKappaOneField_def (τ γ : ℝ) (x : Fin 4 → ℝ) :
    pairwiseKappaOneField τ γ x =
      ![-τ * x 2,
        τ * x 2 - γ * x 1,
        -(τ + γ) * x 2 + τ * (x 2 * (x 3 - x 2) / x 0),
        -2 * τ * (x 3 * x 2 / x 0)] := rfl

@[simp]
theorem pairwiseKappaOneField_zero (τ γ : ℝ) (x : Fin 4 → ℝ) :
    pairwiseKappaOneField τ γ x 0 = -τ * x 2 := rfl

@[simp]
theorem pairwiseKappaOneField_one (τ γ : ℝ) (x : Fin 4 → ℝ) :
    pairwiseKappaOneField τ γ x 1 = τ * x 2 - γ * x 1 := rfl

@[simp]
theorem pairwiseKappaOneField_two (τ γ : ℝ) (x : Fin 4 → ℝ) :
    pairwiseKappaOneField τ γ x 2 =
      -(τ + γ) * x 2 + τ * (x 2 * (x 3 - x 2) / x 0) := rfl

@[simp]
theorem pairwiseKappaOneField_three (τ γ : ℝ) (x : Fin 4 → ℝ) :
    pairwiseKappaOneField τ γ x 3 = -2 * τ * (x 3 * x 2 / x 0) := rfl

/-- `(N, 0, 0, n * N)` is an equilibrium of `pairwiseKappaOneField`. -/
theorem pairwiseKappaOneField_dfe (τ γ n N : ℝ) :
    pairwiseKappaOneField τ γ (pairwiseSirDfe n N) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Jacobian matrix of `pairwiseKappaOneField` at `(N, 0, 0, n * N)`. -/
@[expose] def pairwiseKappaOneJacobian (τ γ n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => -τ
    | 1, 1 => -γ
    | 1, 2 => τ
    | 2, 2 => τ * (n - 1) - γ
    | 3, 2 => -2 * τ * n
    | _, _ => 0

theorem pairwiseKappaOneJacobian_def (τ γ n : ℝ) :
    pairwiseKappaOneJacobian τ γ n =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 2 => -τ
        | 1, 1 => -γ
        | 1, 2 => τ
        | 2, 2 => τ * (n - 1) - γ
        | 3, 2 => -2 * τ * n
        | _, _ => 0 := rfl

/-- Fréchet derivative of `pairwiseKappaOneField` at `(N, 0, 0, n * N)` for `N ≠ 0`. -/
theorem hasFDerivAt_pairwiseKappaOneField_dfe (τ γ n N : ℝ) (hN : N ≠ 0) :
    HasFDerivAt (pairwiseKappaOneField τ γ)
      (Matrix.toLin' (pairwiseKappaOneJacobian τ γ n)).toContinuousLinearMap
      (pairwiseSirDfe n N) := by
  set x₀ := pairwiseSirDfe n N
  let proj4 (k : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hp0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (proj4 0) x₀ := (proj4 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (proj4 1) x₀ := (proj4 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (proj4 2) x₀ := (proj4 2).hasFDerivAt
  have hp3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (proj4 3) x₀ := (proj4 3).hasFDerivAt
  have hinv0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 0)⁻¹)
      ((-(N ^ 2)⁻¹) • proj4 0) x₀ := by
    refine ((hasFDerivAt_inv (𝕜 := ℝ) (x := N) hN).comp x₀ hp0).congr_fderiv ?_
    ext v
    simp [proj4]
    ring
  have hq1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 3 - x 2) / x 0)
      ((x₀ 3 - x₀ 2) • ((-(N ^ 2)⁻¹) • proj4 0) + (x₀ 0)⁻¹ • (proj4 3 - proj4 2)) x₀ := by
    simpa only [div_eq_mul_inv] using (hp3.fun_sub hp2).fun_mul hinv0
  have hprod1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 * ((x 3 - x 2) / x 0))
      (n • proj4 2) x₀ := by
    refine (hp2.fun_mul hq1).congr_fderiv ?_
    ext v
    simp [x₀, proj4, mul_div_cancel_right₀ _ hN]
  have hq2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3 / x 0)
      (x₀ 3 • ((-(N ^ 2)⁻¹) • proj4 0) + (x₀ 0)⁻¹ • proj4 3) x₀ := by
    simpa only [div_eq_mul_inv] using hp3.fun_mul hinv0
  have hprod2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 3 / x 0) * x 2) (n • proj4 2) x₀ := by
    refine (hq2.fun_mul hp2).congr_fderiv ?_
    ext v
    simp [x₀, proj4, mul_div_cancel_right₀ _ hN]
  have hpi : HasFDerivAt (fun x (i : Fin 4) ↦ pairwiseKappaOneField τ γ x i)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        (proj4 i).comp
          (Matrix.toLin' (pairwiseKappaOneJacobian τ γ n)).toContinuousLinearMap)
      x₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    match i with
    | ⟨0, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseKappaOneField τ γ x 0) _ x₀
      refine (hp2.const_mul (-τ)).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseKappaOneJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
    | ⟨1, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseKappaOneField τ γ x 1) _ x₀
      refine ((hp2.const_mul τ).sub (hp1.const_mul γ)).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseKappaOneJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
      ring
    | ⟨2, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseKappaOneField τ γ x 2) _ x₀
      have hrew : (fun x : Fin 4 → ℝ ↦ pairwiseKappaOneField τ γ x 2) =
          fun x ↦ -(τ + γ) * x 2 + τ * (x 2 * ((x 3 - x 2) / x 0)) := by
        ext x
        simp [mul_div_assoc]
      rw [hrew]
      refine ((hp2.const_mul (-(τ + γ))).add (hprod1.const_mul τ)).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseKappaOneJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
      ring
    | ⟨3, _⟩ =>
      change HasFDerivAt (fun x : Fin 4 → ℝ ↦ pairwiseKappaOneField τ γ x 3) _ x₀
      have hrew : (fun x : Fin 4 → ℝ ↦ pairwiseKappaOneField τ γ x 3) =
          fun x ↦ -2 * τ * ((x 3 / x 0) * x 2) := by
        ext x
        rw [pairwiseKappaOneField_three]
        ring
      rw [hrew]
      refine (hprod2.const_mul (-2 * τ)).congr_fderiv ?_
      ext v
      dsimp [proj4, pairwiseKappaOneJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_four]
      ring
  refine hpi.congr_fderiv ?_
  ext v i
  simp [proj4]

/-- Characteristic polynomial of `pairwiseKappaOneJacobian τ γ n` is
`X ^ 2 * (X + C γ) * (X - C (τ * (n - 1) - γ))`. -/
theorem charpoly_pairwiseKappaOneJacobian (τ γ n : ℝ) :
    (pairwiseKappaOneJacobian τ γ n).charpoly =
      X ^ 2 * (X + C γ) * (X - C (τ * (n - 1) - γ)) := by
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 2 3
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := rfl
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := rfl
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := rfl
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := rfl
  rw [← Matrix.charpoly_reindex σ]
  have htri : ((pairwiseKappaOneJacobian τ γ n).reindex σ σ).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [σ, Equiv.swap_apply_def, pairwiseKappaOneJacobian]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  simp [Fin.prod_univ_four, σ, pairwiseKappaOneJacobian, h0, h1, h2, h3,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- Leading-eigenvalue curve `τ = (lam_L + γ) / (n - 1)` for the pairwise model closed with
`κ = 1`. -/
@[expose] noncomputable def pairwiseKappaOneTauEig (lam_L γ n : ℝ) : ℝ :=
  (lam_L + γ) / (n - 1)

theorem pairwiseKappaOneTauEig_def (lam_L γ n : ℝ) :
    pairwiseKappaOneTauEig lam_L γ n = (lam_L + γ) / (n - 1) := rfl

/-- General initial-condition final-size curve for the pairwise model with `κ = 1`. -/
@[expose] noncomputable def pairwiseKappaOneTauFsGeneral (γ S0 SS0 SI0 S_inf : ℝ) : ℝ :=
  γ * S_inf * (Real.log S_inf - Real.log S0) /
    ((SS0 / S0 ^ 2) * S_inf ^ 2 - S_inf * (Real.log S_inf - Real.log S0) -
      (SI0 / S0 + SS0 / S0) * S_inf)

theorem pairwiseKappaOneTauFsGeneral_def (γ S0 SS0 SI0 S_inf : ℝ) :
    pairwiseKappaOneTauFsGeneral γ S0 SS0 SI0 S_inf =
      γ * S_inf * (Real.log S_inf - Real.log S0) /
        ((SS0 / S0 ^ 2) * S_inf ^ 2 - S_inf * (Real.log S_inf - Real.log S0) -
          (SI0 / S0 + SS0 / S0) * S_inf) := rfl

/-- Disease-free initial-condition final-size curve
`τ = γ * log s_inf / (n * s_inf - log s_inf - n)` for the pairwise model with `κ = 1`. -/
@[expose] noncomputable def pairwiseKappaOneTauFs (γ s_inf n : ℝ) : ℝ :=
  γ * Real.log s_inf / (n * s_inf - Real.log s_inf - n)

theorem pairwiseKappaOneTauFs_def (γ s_inf n : ℝ) :
    pairwiseKappaOneTauFs γ s_inf n =
      γ * Real.log s_inf / (n * s_inf - Real.log s_inf - n) := rfl

/-- Specializing `pairwiseKappaOneTauFsGeneral` to `(S0, SS0, SI0) = (N, n * N, 0)` and
`S_inf = N * s_inf` (`N > 0`, `s_inf > 0`) yields `pairwiseKappaOneTauFs γ s_inf n`. -/
theorem pairwiseKappaOneTauFsGeneral_dfe {γ n N s_inf : ℝ}
    (hN : 0 < N) (hs0 : 0 < s_inf) :
    pairwiseKappaOneTauFsGeneral γ N (n * N) 0 (N * s_inf) =
      pairwiseKappaOneTauFs γ s_inf n := by
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hs_ne : s_inf ≠ 0 := ne_of_gt hs0
  rw [pairwiseKappaOneTauFsGeneral_def, pairwiseKappaOneTauFs_def]
  rw [Real.log_mul hN_ne hs_ne, add_sub_cancel_left]
  have hnum : γ * (N * s_inf) * Real.log s_inf = (N * s_inf) * (γ * Real.log s_inf) := by ring
  have hden : (n * N / N ^ 2) * (N * s_inf) ^ 2 - (N * s_inf) * Real.log s_inf -
      (0 / N + n * N / N) * (N * s_inf) =
      (N * s_inf) * (n * s_inf - Real.log s_inf - n) := by
    field_simp [hN_ne]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hN_ne hs_ne)]

/-- Derivation of the general initial-condition final epidemic size formula for the pairwise SIR
model with closure `κ = 1` from two exact first integrals along an ODE solution
`x = ([S], [I], [SI], [SS])`: `[SS](t) / [S](t) ^ 2` is constant, reducing `[SI]` to a second
conserved quantity whose limits at `t = 0` and `t → ∞` yield
`τ = pairwiseKappaOneTauFsGeneral γ S0 SS0 SI0 S_inf`. -/
theorem pairwiseKappaOne_firstIntegral_finalSize {τ γ S0 SS0 SI0 S_inf : ℝ}
    {x : ℝ → Fin 4 → ℝ}
    (hτ : τ ≠ 0) (hS0_pos : 0 < S0) (hS_inf_pos : 0 < S_inf)
    (hode : IsOdeSolution (fun y (_ : Unit) ↦ pairwiseKappaOneField τ γ y) () x)
    (hS_pos : ∀ t : ℝ, 0 < x t 0)
    (hS0 : x 0 0 = S0) (hSI0 : x 0 2 = SI0) (hSS0 : x 0 3 = SS0)
    (hS_lim : Tendsto (fun t ↦ x t 0) atTop (nhds S_inf))
    (hSI_lim : Tendsto (fun t ↦ x t 2) atTop (nhds 0))
    (hden : (SS0 / S0 ^ 2) * S_inf ^ 2 - S_inf * (Real.log S_inf - Real.log S0) -
      (SI0 / S0 + SS0 / S0) * S_inf ≠ 0) :
    τ = pairwiseKappaOneTauFsGeneral γ S0 SS0 SI0 S_inf := by
  let S : ℝ → ℝ := fun t ↦ x t 0
  let SI : ℝ → ℝ := fun t ↦ x t 2
  let SS : ℝ → ℝ := fun t ↦ x t 3
  rw [isOdeSolution_def] at hode
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (-τ * SI t) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 0
    simpa [S, SI] using ht
  have hSI_deriv : ∀ t : ℝ,
      HasDerivAt SI (-(τ + γ) * SI t + τ * (SI t * (SS t - SI t) / S t)) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 2
    simpa [S, SI, SS] using ht
  have hSS_deriv : ∀ t : ℝ, HasDerivAt SS (-2 * τ * (SS t * SI t / S t)) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 3
    simpa [S, SI, SS] using ht
  let U : ℝ → ℝ := fun t ↦ SS t / S t ^ 2
  have hU_hasDeriv : ∀ t : ℝ, HasDerivAt U 0 t := by
    intro t
    have hSt_ne : S t ≠ 0 := ne_of_gt (hS_pos t)
    have hS2 : HasDerivAt (fun s ↦ S s ^ 2) (2 * S t ^ (2 - 1) * (-τ * SI t)) t :=
      (hS_deriv t).pow 2
    refine ((hSS_deriv t).div hS2 (pow_ne_zero 2 hSt_ne)).congr_deriv ?_
    field_simp [hSt_ne]
    ring
  have hU_const : ∀ t : ℝ, U t = U 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hU_hasDeriv s).differentiableAt)
      (fun s ↦ (hU_hasDeriv s).deriv) t 0
  have hSS_eq : ∀ t : ℝ, SS t = (SS0 / S0 ^ 2) * S t ^ 2 := by
    intro t
    have hSt_ne : S t ≠ 0 := ne_of_gt (hS_pos t)
    have hUt : U t = SS0 / S0 ^ 2 := by
      rw [hU_const t]
      dsimp [U, SS, S]
      rw [hS0, hSS0]
    calc
      SS t = (SS t / S t ^ 2) * S t ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hSt_ne)).symm
      _ = U t * S t ^ 2 := rfl
      _ = (SS0 / S0 ^ 2) * S t ^ 2 := by rw [hUt]
  let W : ℝ → ℝ := fun t ↦
    SI t / S t - ((τ + γ) / τ) * Real.log (S t) + (SS0 / S0 ^ 2) * S t
  have hW_hasDeriv : ∀ t : ℝ, HasDerivAt W 0 t := by
    intro t
    have hSt_ne : S t ≠ 0 := ne_of_gt (hS_pos t)
    have h1 := (hSI_deriv t).div (hS_deriv t) hSt_ne
    have h2 := ((hS_deriv t).log hSt_ne).const_mul ((τ + γ) / τ)
    have h3 := (hS_deriv t).const_mul (SS0 / S0 ^ 2)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    rw [hSS_eq t]
    field_simp [hτ, hSt_ne]
    ring
  have hW_const : ∀ t : ℝ, W t = W 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hW_hasDeriv s).differentiableAt)
      (fun s ↦ (hW_hasDeriv s).deriv) t 0
  have hW0 : W 0 = SI0 / S0 - ((τ + γ) / τ) * Real.log S0 + (SS0 / S0 ^ 2) * S0 := by
    dsimp [W, SI, S]
    rw [hS0, hSI0]
  have hS_inf_ne : S_inf ≠ 0 := ne_of_gt hS_inf_pos
  have hS0_ne : S0 ≠ 0 := ne_of_gt hS0_pos
  have hlim_div : Tendsto (fun t ↦ SI t / S t) atTop (nhds (0 / S_inf)) :=
    hSI_lim.div hS_lim hS_inf_ne
  have hlim_log : Tendsto (fun t ↦ Real.log (S t)) atTop (nhds (Real.log S_inf)) :=
    (Real.continuousAt_log hS_inf_ne).tendsto.comp hS_lim
  have hW_lim : Tendsto W atTop
      (nhds (0 / S_inf - ((τ + γ) / τ) * Real.log S_inf + (SS0 / S0 ^ 2) * S_inf)) :=
    ((hlim_div.sub (tendsto_const_nhds.mul hlim_log)).add (tendsto_const_nhds.mul hS_lim))
  have hW_eq := tendsto_nhds_unique hW_lim (tendsto_const_nhds.congr (fun t ↦ (hW_const t).symm))
  rw [hW0, zero_div, zero_sub] at hW_eq
  have hmul : τ * ((SS0 / S0 ^ 2) * S_inf ^ 2 - S_inf * (Real.log S_inf - Real.log S0) -
      (SI0 / S0 + SS0 / S0) * S_inf) = γ * S_inf * (Real.log S_inf - Real.log S0) := by
    have hdiff : τ * ((SS0 / S0 ^ 2) * S_inf ^ 2 - S_inf * (Real.log S_inf - Real.log S0) -
        (SI0 / S0 + SS0 / S0) * S_inf) - γ * S_inf * (Real.log S_inf - Real.log S0) =
        τ * S_inf * ((-((τ + γ) / τ * Real.log S_inf) + SS0 / S0 ^ 2 * S_inf) -
          (SI0 / S0 - (τ + γ) / τ * Real.log S0 + SS0 / S0 ^ 2 * S0)) := by
      field_simp [hτ, hS0_ne]
      ring
    rw [hW_eq, sub_self, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  rw [pairwiseKappaOneTauFsGeneral_def]
  exact eq_div_of_mul_eq hden hmul

end PairwiseKappaOne

end Papers.arxiv_2208_07543
