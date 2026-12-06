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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2208_07543.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Identifiability in the Compartmental SIR Model

Formalizes Section 3 of Kiss and Simon (`arXiv:2208.07543`): the well-mixed compartmental SIR
ordinary differential equation system, its disease-free equilibrium $(S, I) = (N, 0)$, Jacobian
linearization and characteristic polynomial yielding the leading eigenvalue
$\lambda = \tau n - \gamma$, derivation of the implicit final epidemic size relation from the
first integral along ODE trajectories and its rearrangement
$\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$, unique solvability for $(\tau, \gamma)$ when
$n$ is known, and strong unidentifiability of $(\tau, n)$ when $\gamma$ is given.

## Main declarations

- `Papers.arxiv_2208_07543.compartmentalSirField`: compartmental SIR vector field on `(S, I)`.
- `Papers.arxiv_2208_07543.compartmentalSirDfe`: disease-free steady state `(N, 0)`.
- `Papers.arxiv_2208_07543.compartmentalSirJacobian`,
  `Papers.arxiv_2208_07543.hasFDerivAt_compartmentalSirField_dfe`,
  `Papers.arxiv_2208_07543.charpoly_compartmentalSirJacobian`: Jacobian at `(N, 0)` and its
  characteristic polynomial $X(X - (\tau n - \gamma))$.
- `Papers.arxiv_2208_07543.compartmentalSir_firstIntegral_finalSize`,
  `Papers.arxiv_2208_07543.compartmentalSirFinalSizeRel_iff`: derivation of the implicit final
  epidemic size equation from an ODE solution and equivalence with
  $\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$.
- `Papers.arxiv_2208_07543.compartmentalSirSystem`,
  `Papers.arxiv_2208_07543.compartmentalSirSystem_iff_affineLinearSystem`,
  `Papers.arxiv_2208_07543.compartmentalSirSystem_iff_unique_tau_gamma`: coupled eigenvalue and
  final-size system and unique determination of $(\tau, \gamma)$ when $n \ne 0$ and
  $r_\infty \in (0, 1)$.
- `Papers.arxiv_2208_07543.compartmentalSir_infinitelyStronglyUnidentifiable`: infinite strong
  unidentifiability of $(\tau, n) \in (0, \infty)^2$.

## Source correspondence

- `param_unindent_cikk_arxiv.tex`, Section 3, Eqs. (1)–(2).

## Formalization Notes

- In Section 3, line 197 and Eq. (2) (line 202), the source writes
  $\tau n r_\infty = \gamma \ln(1 - r_\infty)$ and $\tau n r_\infty - \gamma \ln(1 - r_\infty) = 0$
  for the rearrangement of $R_\infty = N - S_0 \exp(-\tau n R_\infty / (N \gamma))$ with $S_0 = N$.
  Since $\ln(1 - r_\infty) = -\tau n r_\infty / \gamma$, the exact rearrangement is
  $\tau n r_\infty + \gamma \ln(1 - r_\infty) = 0$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_07543

open Filter Matrix Polynomial Set Topology

section CompartmentalSirOde

/-- Right-hand side of the compartmental SIR model on `Fin 2 → ℝ`, with `x 0 = S` and
`x 1 = I`. -/
@[expose] noncomputable def compartmentalSirField (τ γ n N : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-τ * n * x 1 * (x 0 / N), τ * n * x 1 * (x 0 / N) - γ * x 1]

theorem compartmentalSirField_def (τ γ n N : ℝ) (x : Fin 2 → ℝ) :
    compartmentalSirField τ γ n N x =
      ![-τ * n * x 1 * (x 0 / N), τ * n * x 1 * (x 0 / N) - γ * x 1] :=
  rfl

@[simp]
theorem compartmentalSirField_zero (τ γ n N : ℝ) (x : Fin 2 → ℝ) :
    compartmentalSirField τ γ n N x 0 = -τ * n * x 1 * (x 0 / N) :=
  rfl

@[simp]
theorem compartmentalSirField_one (τ γ n N : ℝ) (x : Fin 2 → ℝ) :
    compartmentalSirField τ γ n N x 1 = τ * n * x 1 * (x 0 / N) - γ * x 1 :=
  rfl

/-- Disease-free equilibrium `(S, I) = (N, 0)` of the compartmental SIR model. -/
@[expose] def compartmentalSirDfe (N : ℝ) : Fin 2 → ℝ :=
  ![N, 0]

theorem compartmentalSirDfe_def (N : ℝ) :
    compartmentalSirDfe N = ![N, 0] :=
  rfl

@[simp]
theorem compartmentalSirDfe_zero (N : ℝ) : compartmentalSirDfe N 0 = N :=
  rfl

@[simp]
theorem compartmentalSirDfe_one (N : ℝ) : compartmentalSirDfe N 1 = 0 :=
  rfl

/-- `(N, 0)` is an equilibrium of `compartmentalSirField`. -/
theorem compartmentalSirField_dfe (τ γ n N : ℝ) :
    compartmentalSirField τ γ n N (compartmentalSirDfe N) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Constant trajectory at `(N, 0)` solves the compartmental SIR ODE system. -/
theorem compartmentalSirDfe_isOdeSolution (τ γ n N : ℝ) :
    IsOdeSolution (fun x (_ : Unit) ↦ compartmentalSirField τ γ n N x) ()
      (fun _ ↦ compartmentalSirDfe N) := by
  intro t
  dsimp only
  rw [compartmentalSirField_dfe]
  exact hasDerivAt_const t (compartmentalSirDfe N)

/-- Jacobian matrix of `compartmentalSirField` at the disease-free equilibrium `(N, 0)`. -/
@[expose] def compartmentalSirJacobian (τ γ n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -τ * n
    | 1, 0 => 0
    | 1, 1 => τ * n - γ

theorem compartmentalSirJacobian_def (τ γ n : ℝ) :
    compartmentalSirJacobian τ γ n =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => -τ * n
        | 1, 0 => 0
        | 1, 1 => τ * n - γ :=
  rfl

/-- Fréchet derivative of `compartmentalSirField` at `(N, 0)` for `N ≠ 0`. -/
theorem hasFDerivAt_compartmentalSirField_dfe (τ γ n N : ℝ) (hN : N ≠ 0) :
    HasFDerivAt (compartmentalSirField τ γ n N)
      (Matrix.toLin' (compartmentalSirJacobian τ γ n)).toContinuousLinearMap
      (compartmentalSirDfe N) := by
  set x₀ := compartmentalSirDfe N
  let proj2 (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) (proj2 0) x₀ := (proj2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) (proj2 1) x₀ := (proj2 1).hasFDerivAt
  have hdiv : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 / N) ((1 / N) • proj2 0) x₀ := by
    have h : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 / N) (N⁻¹ • proj2 0) x₀ := by
      simpa only [div_eq_mul_inv] using hp0.mul_const N⁻¹
    refine h.congr_fderiv ?_
    ext v
    simp [proj2, one_div]
  have hprod : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 * (x 0 / N)) (proj2 1) x₀ := by
    refine (hp1.fun_mul hdiv).congr_fderiv ?_
    ext v
    simp [x₀, proj2, div_self hN]
  have hpi : HasFDerivAt (fun x (i : Fin 2) ↦ compartmentalSirField τ γ n N x i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        (proj2 i).comp
          (Matrix.toLin' (compartmentalSirJacobian τ γ n)).toContinuousLinearMap)
      x₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasFDerivAt (fun x : Fin 2 → ℝ ↦ compartmentalSirField τ γ n N x 0) _ x₀
      have hrew : (fun x : Fin 2 → ℝ ↦ compartmentalSirField τ γ n N x 0) =
          fun x ↦ -τ * n * (x 1 * (x 0 / N)) := by
        ext x
        simp
        ring
      rw [hrew]
      refine (hprod.const_mul (-τ * n)).congr_fderiv ?_
      ext v
      dsimp [proj2, compartmentalSirJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_two]
    · change HasFDerivAt (fun x : Fin 2 → ℝ ↦ compartmentalSirField τ γ n N x 1) _ x₀
      have hrew : (fun x : Fin 2 → ℝ ↦ compartmentalSirField τ γ n N x 1) =
          fun x ↦ τ * n * (x 1 * (x 0 / N)) - γ * x 1 := by
        ext x
        simp
        ring
      rw [hrew]
      refine ((hprod.const_mul (τ * n)).fun_sub (hp1.const_mul γ)).congr_fderiv ?_
      ext v
      dsimp [proj2, compartmentalSirJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [Fin.sum_univ_two]
      ring
  refine hpi.congr_fderiv ?_
  ext v i
  simp [proj2]

/-- Characteristic polynomial of `compartmentalSirJacobian τ γ n` is `X * (X - (τ * n - γ))`. -/
theorem charpoly_compartmentalSirJacobian (τ γ n : ℝ) :
    (compartmentalSirJacobian τ γ n).charpoly = X * (X - C (τ * n - γ)) := by
  have htri : (compartmentalSirJacobian τ γ n).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij; simp [compartmentalSirJacobian]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  simp [Fin.prod_univ_two, compartmentalSirJacobian]

/-- `λ = τ * n - γ` is an eigenvalue (root of the characteristic polynomial) of the Jacobian at
the disease-free equilibrium. -/
theorem aeval_charpoly_compartmentalSirJacobian (τ γ n : ℝ) :
    aeval (τ * n - γ) (compartmentalSirJacobian τ γ n).charpoly = 0 := by
  rw [charpoly_compartmentalSirJacobian]
  simp

/-- Every real root `μ` of the characteristic polynomial of `compartmentalSirJacobian` equals
either `0` or `τ * n - γ`; in particular, when `τ * n > γ`, `τ * n - γ` is the strictly
largest eigenvalue. -/
theorem root_charpoly_compartmentalSirJacobian_iff (τ γ n μ : ℝ) :
    aeval μ (compartmentalSirJacobian τ γ n).charpoly = 0 ↔ μ = 0 ∨ μ = τ * n - γ := by
  rw [charpoly_compartmentalSirJacobian]
  simp [sub_eq_zero]

end CompartmentalSirOde

section CompartmentalSirIdentifiability

/-- Implicit final epidemic size equation `R_inf = N - S0 * exp(-τ * n * R_inf / (N * γ))`. -/
@[expose] def compartmentalSirFinalSizeRaw (τ γ n N S0 R_inf : ℝ) : Prop :=
  R_inf = N - S0 * Real.exp (-τ * n * R_inf / (N * γ))

theorem compartmentalSirFinalSizeRaw_def (τ γ n N S0 R_inf : ℝ) :
    compartmentalSirFinalSizeRaw τ γ n N S0 R_inf ↔
      R_inf = N - S0 * Real.exp (-τ * n * R_inf / (N * γ)) :=
  Iff.rfl

/-- Dimensionless final epidemic size relation `τ * n * r_inf + γ * log (1 - r_inf) = 0` for
`r_inf = R_inf / N`. -/
@[expose] def compartmentalSirFinalSizeRel (τ γ n r_inf : ℝ) : Prop :=
  τ * n * r_inf + γ * Real.log (1 - r_inf) = 0

theorem compartmentalSirFinalSizeRel_def (τ γ n r_inf : ℝ) :
    compartmentalSirFinalSizeRel τ γ n r_inf ↔
      τ * n * r_inf + γ * Real.log (1 - r_inf) = 0 :=
  Iff.rfl

/-- Derivation of the implicit final epidemic size equation from an ODE solution `x = (S, I)` of
`compartmentalSirField`: if `S(t) > 0` for all `t`, `(S(0), I(0)) = (S0, N - S0)`,
`S(t) → N - R_inf` (`N - R_inf > 0`), and `I(t) → 0` as `t → ∞`, then
`R_inf = N - S0 * exp(-τ * n * R_inf / (N * γ))`. -/
theorem compartmentalSir_firstIntegral_finalSize {τ γ n N S0 R_inf : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hN : N ≠ 0) (hγ : γ ≠ 0)
    (hode : IsOdeSolution (fun y (_ : Unit) ↦ compartmentalSirField τ γ n N y) () x)
    (hS_pos : ∀ t : ℝ, 0 < x t 0)
    (hS0 : x 0 0 = S0) (hI0 : x 0 1 = N - S0)
    (hS_lim : Tendsto (fun t ↦ x t 0) atTop (nhds (N - R_inf)))
    (hI_lim : Tendsto (fun t ↦ x t 1) atTop (nhds 0))
    (hS_inf_pos : 0 < N - R_inf) :
    compartmentalSirFinalSizeRaw τ γ n N S0 R_inf := by
  let S : ℝ → ℝ := fun t ↦ x t 0
  let I : ℝ → ℝ := fun t ↦ x t 1
  let c : ℝ := τ * n / (N * γ)
  let V : ℝ → ℝ := fun t ↦ Real.log (S t) - c * (S t + I t)
  rw [isOdeSolution_def] at hode
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (-τ * n * I t * (S t / N)) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 0
    simpa [S, I] using ht
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (τ * n * I t * (S t / N) - γ * I t) t := by
    intro t
    have ht := hasDerivAt_pi.mp (hode t) 1
    simpa [S, I] using ht
  have hV_deriv : ∀ t : ℝ, deriv V t = 0 := by
    intro t
    have hlog : HasDerivAt (fun s ↦ Real.log (S s))
        ((-τ * n * I t * (S t / N)) / S t) t :=
      (hS_deriv t).log (ne_of_gt (hS_pos t))
    have hsum : HasDerivAt (fun s ↦ c * (S s + I s))
        (c * ((-τ * n * I t * (S t / N)) + (τ * n * I t * (S t / N) - γ * I t))) t :=
      ((hS_deriv t).add (hI_deriv t)).const_mul c
    have hV : HasDerivAt V
        ((-τ * n * I t * (S t / N)) / S t -
          c * ((-τ * n * I t * (S t / N)) + (τ * n * I t * (S t / N) - γ * I t))) t :=
      hlog.sub hsum
    have hzero : (-τ * n * I t * (S t / N)) / S t -
        c * ((-τ * n * I t * (S t / N)) + (τ * n * I t * (S t / N) - γ * I t)) = 0 := by
      have hSt : S t ≠ 0 := ne_of_gt (hS_pos t)
      dsimp [c]
      field_simp [hN, hγ, hSt]
      ring
    rw [hzero] at hV
    exact hV.deriv
  have hV_const : ∀ t : ℝ, V t = V 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ by
      have hlog := ((hS_deriv s).log (ne_of_gt (hS_pos s))).differentiableAt
      have hsum := (((hS_deriv s).add (hI_deriv s)).const_mul c).differentiableAt
      exact hlog.sub hsum) hV_deriv t 0
  have hV_lim : Tendsto V atTop (nhds (Real.log (N - R_inf) - c * ((N - R_inf) + 0))) :=
    ((Real.continuousAt_log (ne_of_gt hS_inf_pos)).tendsto.comp hS_lim).sub
      (tendsto_const_nhds.mul (hS_lim.add hI_lim))
  have hV_eq : Real.log (N - R_inf) - c * ((N - R_inf) + 0) = V 0 :=
    tendsto_nhds_unique hV_lim (tendsto_const_nhds.congr (fun t ↦ (hV_const t).symm))
  have hSI0 : S0 + I 0 = N := by
    dsimp [I]
    linarith [hI0]
  have hlog_eq : Real.log (N - R_inf) = Real.log S0 - τ * n * R_inf / (N * γ) := by
    dsimp [V, S] at hV_eq
    rw [hS0, hSI0] at hV_eq
    dsimp [c] at hV_eq
    linarith [show c * ((N - R_inf) + 0) - c * N = -(τ * n * R_inf / (N * γ)) by
      dsimp [c]; ring]
  have hS0_pos : 0 < S0 := hS0 ▸ hS_pos 0
  have hexp : N - R_inf = S0 * Real.exp (-τ * n * R_inf / (N * γ)) := by
    calc
      N - R_inf = Real.exp (Real.log (N - R_inf)) := (Real.exp_log hS_inf_pos).symm
      _ = Real.exp (Real.log S0 + (-τ * n * R_inf / (N * γ))) := by
        rw [hlog_eq]
        ring_nf
      _ = Real.exp (Real.log S0) * Real.exp (-τ * n * R_inf / (N * γ)) := Real.exp_add _ _
      _ = S0 * Real.exp (-τ * n * R_inf / (N * γ)) := by rw [Real.exp_log hS0_pos]
  rw [compartmentalSirFinalSizeRaw_def]
  linarith

/-- For `S0 = N ≠ 0`, `γ ≠ 0`, and `r_inf = R_inf / N < 1`, the implicit final size equation
is equivalent to `τ * n * r_inf + γ * log (1 - r_inf) = 0`. -/
theorem compartmentalSirFinalSizeRel_iff {τ γ n N R_inf : ℝ}
    (hN : N ≠ 0) (hγ : γ ≠ 0) (hr1 : R_inf / N < 1) :
    compartmentalSirFinalSizeRaw τ γ n N N R_inf ↔
      compartmentalSirFinalSizeRel τ γ n (R_inf / N) := by
  set r := R_inf / N
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hR : R_inf = N * r := by simp [r, mul_div_cancel₀ _ hN]
  rw [compartmentalSirFinalSizeRaw_def, compartmentalSirFinalSizeRel_def, hR]
  have hexp_eq : -τ * n * (N * r) / (N * γ) = -(τ * n * r / γ) := by
    field_simp [hN, hγ]
  rw [hexp_eq]
  constructor
  · intro h
    have hsub : 1 - r = Real.exp (-(τ * n * r / γ)) := by
      have h' : N * (1 - r) = N * Real.exp (-(τ * n * r / γ)) := by linarith
      exact mul_left_cancel₀ hN h'
    have hlog : Real.log (1 - r) = -(τ * n * r / γ) := by
      rw [hsub, Real.log_exp]
    have hmul : γ * Real.log (1 - r) = -(τ * n * r) := by
      rw [hlog]
      field_simp [hγ]
    linarith
  · intro h
    have hlog : Real.log (1 - r) = -(τ * n * r / γ) := by
      have : γ * Real.log (1 - r) = -(τ * n * r) := by linarith
      field_simp [hγ]
      linarith
    have hsub : 1 - r = Real.exp (-(τ * n * r / γ)) := by
      rw [← hlog, Real.exp_log h1r]
    linarith [congrArg (N * ·) hsub]

/-- Coupled parameter identification system for the compartmental SIR model given observed
leading eigenvalue `lam` and final epidemic fraction `r_inf`. -/
@[expose] def compartmentalSirSystem (lam r_inf τ γ n : ℝ) : Prop :=
  τ * n - γ = lam ∧ τ * n * r_inf + γ * Real.log (1 - r_inf) = 0

theorem compartmentalSirSystem_def (lam r_inf τ γ n : ℝ) :
    compartmentalSirSystem lam r_inf τ γ n ↔
      τ * n - γ = lam ∧ τ * n * r_inf + γ * Real.log (1 - r_inf) = 0 :=
  Iff.rfl

/-- For `n ≠ 0` and `r_inf ≠ 0`, `compartmentalSirSystem` is an instance of the general
affine-in-`τ` linear system `affineLinearSystem` with `l(n) = n` and
`A(n) = -log (1 - r_inf) / (n * r_inf)`. -/
theorem compartmentalSirSystem_iff_affineLinearSystem {lam r_inf τ γ n : ℝ}
    (hn : n ≠ 0) (hr : r_inf ≠ 0) :
    compartmentalSirSystem lam r_inf τ γ n ↔
      affineLinearSystem id (fun m ↦ -Real.log (1 - r_inf) / (m * r_inf)) lam n τ γ := by
  rw [compartmentalSirSystem_def, affineLinearSystem_def]
  have hnr : n * r_inf ≠ 0 := mul_ne_zero hn hr
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    rw [sub_eq_zero]
    field_simp [hnr]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    rw [sub_eq_zero] at h2
    have hmul := congrArg (n * r_inf * ·) h2
    field_simp [hnr] at hmul
    linarith

/-- For `r_inf ∈ (0, 1)`, the determinant factor `r_inf + log (1 - r_inf)` is strictly negative,
and hence nonzero. -/
theorem compartmentalSir_det_factor_neg {r_inf : ℝ} (hr0 : 0 < r_inf) (hr1 : r_inf < 1) :
    r_inf + Real.log (1 - r_inf) < 0 := by
  have h1r : 0 < 1 - r_inf := sub_pos.mpr hr1
  have hne : 1 - r_inf ≠ 1 := by linarith
  have hlog := Real.log_lt_sub_one_of_pos h1r hne
  linarith

/-- When `n ≠ 0` and `r_inf ∈ (0, 1)`, the compartmental SIR system uniquely determines `(τ, γ)`. -/
theorem compartmentalSirSystem_iff_unique_tau_gamma {lam r_inf n τ γ : ℝ}
    (hn : n ≠ 0) (hr0 : 0 < r_inf) (hr1 : r_inf < 1) :
    compartmentalSirSystem lam r_inf τ γ n ↔
      τ = lam * Real.log (1 - r_inf) / (n * (r_inf + Real.log (1 - r_inf))) ∧
      γ = -(lam * r_inf) / (r_inf + Real.log (1 - r_inf)) := by
  have hdet_factor : r_inf + Real.log (1 - r_inf) ≠ 0 :=
    ne_of_lt (compartmentalSir_det_factor_neg hr0 hr1)
  constructor
  · rintro ⟨h1, h2⟩
    have hγ_eq : γ * (r_inf + Real.log (1 - r_inf)) = -(lam * r_inf) := by
      have hτn : τ * n = lam + γ := by linarith
      calc
        γ * (r_inf + Real.log (1 - r_inf))
            = (lam + γ) * r_inf + γ * Real.log (1 - r_inf) - lam * r_inf := by ring
        _ = τ * n * r_inf + γ * Real.log (1 - r_inf) - lam * r_inf := by rw [← hτn]
        _ = 0 - lam * r_inf := by rw [h2]
        _ = -(lam * r_inf) := by ring
    have hγ : γ = -(lam * r_inf) / (r_inf + Real.log (1 - r_inf)) :=
      eq_div_of_mul_eq hdet_factor hγ_eq
    refine ⟨?_, hγ⟩
    have hτn : τ * n = lam + γ := by linarith
    have hτ : τ = (lam + γ) / n := eq_div_of_mul_eq hn hτn
    rw [hτ, hγ]
    field_simp [hn, hdet_factor]
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · field_simp [hn, hdet_factor]
      ring
    · field_simp [hn, hdet_factor]
      ring

/-- Rescaling invariance: in the compartmental SIR system, `(τ, n)` enters solely through the
product `τ * n`, so `(τ / c, c * n)` is a solution for every `c ≠ 0`. -/
theorem compartmentalSirSystem_scale_tau_n {lam r_inf τ γ n c : ℝ} (hc : c ≠ 0)
    (h : compartmentalSirSystem lam r_inf τ γ n) :
    compartmentalSirSystem lam r_inf (τ / c) γ (c * n) := by
  rcases h with ⟨h1, h2⟩
  have hprod : (τ / c) * (c * n) = τ * n := by field_simp [hc]
  exact ⟨by rw [hprod]; exact h1, by rw [hprod]; exact h2⟩

/-- Strong unidentifiability of `(τ, n)` in the compartmental SIR model: whenever at least one
positive solution `(τ₀, n₀) ∈ (0, ∞) × (0, ∞)` exists, the exact solution set in
`(0, ∞) × (0, ∞)` is infinite. -/
theorem compartmentalSir_infinitelyStronglyUnidentifiable {lam γ r_inf τ₀ n₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hn₀ : 0 < n₀) (hsol : compartmentalSirSystem lam r_inf τ₀ γ n₀) :
    InfinitelyStronglyUnidentifiableOn (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦
        (p.1 * p.2 - γ - lam, p.1 * p.2 * r_inf + γ * Real.log (1 - r_inf))) := by
  have hinj : Set.InjOn (fun c : ℝ ↦ (τ₀ / c, c * n₀)) (Ioi (0 : ℝ)) := by
    intro c₁ _ c₂ _ h
    have h2 : c₁ * n₀ = c₂ * n₀ := (Prod.mk.inj h).2
    exact mul_right_cancel₀ (ne_of_gt hn₀) h2
  have hsub : (fun c : ℝ ↦ (τ₀ / c, c * n₀)) '' Ioi (0 : ℝ) ⊆
      {p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) |
        (p.1 * p.2 - γ - lam, p.1 * p.2 * r_inf + γ * Real.log (1 - r_inf)) = 0} := by
    rintro _ ⟨c, hc, rfl⟩
    have hc_ne : c ≠ 0 := ne_of_gt hc
    obtain ⟨h1, h2⟩ := compartmentalSirSystem_scale_tau_n hc_ne hsol
    refine ⟨⟨div_pos hτ₀ hc, mul_pos hc hn₀⟩, Prod.ext ?_ h2⟩
    exact sub_eq_zero.mpr h1
  exact Set.infinite_of_injOn_mapsTo hinj (fun _ hx ↦ hsub ⟨_, hx, rfl⟩) (Set.Ioi_infinite (0 : ℝ))

/-- Intended-domain non-vacuity: for any `γ > 0` and `r_inf ∈ (0, 1)`, the realized growth rate
`lam = -(γ * log (1 - r_inf)) / r_inf - γ` is strictly positive and admits positive solutions
`(τ, n) ∈ (0, ∞)²`. -/
theorem compartmentalSir_exists_positive_solution {γ r_inf : ℝ}
    (hγ : 0 < γ) (hr0 : 0 < r_inf) (hr1 : r_inf < 1) :
    let lam := -(γ * Real.log (1 - r_inf)) / r_inf - γ
    0 < lam ∧ ∃ τ > 0, ∃ n > 0, compartmentalSirSystem lam r_inf τ γ n := by
  intro lam
  have hdet_neg := compartmentalSir_det_factor_neg hr0 hr1
  have hr_ne : r_inf ≠ 0 := ne_of_gt hr0
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    rw [sub_pos, lt_div_iff₀ hr0]
    nlinarith
  refine ⟨hlam_pos, 1, zero_lt_one, -(γ * Real.log (1 - r_inf)) / r_inf, ?_, ?_, ?_⟩
  · apply div_pos _ hr0
    nlinarith
  · dsimp [lam]
    ring
  · field_simp [hr_ne]
    ring

end CompartmentalSirIdentifiability

end Papers.arxiv_2208_07543
