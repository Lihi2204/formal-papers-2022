module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoliang Li, "Cournot duopoly games with isoelastic demands and diseconomies of scale",
arXiv:2203.09972 (v1), https://arxiv.org/abs/2203.09972. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2203_09972.ModelsAndEquilibria

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jury/Schur Local Stability and Exact Equilibrium Jacobians

This module develops the Jury/Schur local asymptotic stability framework for planar and
one-dimensional discrete-time Cournot duopoly systems (`IsJuryStable2D`, `IsSchurStable1D`,
`IsLocallyStableAt`, `IsLocallyStable1DAt`), proves the equivalence of `IsJuryStable2D` with
having all complex eigenvalues strictly inside the open unit disk, and computes the exact
Fréchet derivatives (Jacobian matrices) of all five duopoly models (`GR`, `GB`, `GL`, `GA`, `GG`)
at their unique positive Nash equilibria under both quadratic and linear costs.

## Main declarations

- `IsJuryStable2D`, `IsSchurStable1D`, `ofLin2D`, `IsLocallyStableAt`, `IsLocallyStable1DAt`:
  Jury/Schur stability predicates and Fréchet-derivative stability definitions.
- `isJuryStable2D_iff_eigenvalues_norm_lt_one`: equivalence between the 2D Jury conditions and
  all complex eigenvalues having modulus strictly less than $1$.
- `hasDerivAt_rationalResp`, `hasDerivAt_rationalResp_at_quadEq`,
  `hasDerivAt_linRationalResp_at_linEq`: exact implicit and explicit derivatives of the rational
  reaction functions at equilibrium.
- `hasFDerivAt_stepGR_at_quadEq`, `hasFDerivAt_stepGB_at_quadEq`, `hasFDerivAt_stepGL_at_quadEq`,
  `hasFDerivAt_stepGA_at_quadEq`, `hasFDerivAt_stepGG_at_quadEq` and linear counterparts: exact
  Jacobian matrices at `quadEq` and `linEq`.

## Source correspondence

- `duopoly_G.tex` Section 2 (`\label{eq:gr-system}`,
  `\label{eq:semi-lb}`, `\label{eq:semi-gl}`, `\label{eq:semi-gg}`): Jacobian matrices and Jury
  local stability inequalities for Models `GR`, `GB`, `GL`, `GA`, and `GG`.
-/

public section

namespace Papers.arxiv_2203_09972

open scoped Matrix

noncomputable section

/-! ### Jury / Schur Local Stability Criteria and Spectral Equivalence -/

/-- Two-dimensional Jury/Schur stability condition (`\label{eq:semi-lb}`, `\label{eq:semi-gl}`,
`\label{eq:semi-gg}`) for a $2 \times 2$ real Jacobian matrix $J$:
$1 + \mathrm{Tr}(J) + \mathrm{Det}(J) > 0$,
$1 - \mathrm{Tr}(J) + \mathrm{Det}(J) > 0$, and $1 - \mathrm{Det}(J) > 0$. -/
def IsJuryStable2D (J : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < 1 + J.trace + J.det ∧ 0 < 1 - J.trace + J.det ∧ 0 < 1 - J.det

theorem isJuryStable2D_iff (J : Matrix (Fin 2) (Fin 2) ℝ) :
    IsJuryStable2D J ↔
      0 < 1 + J.trace + J.det ∧ 0 < 1 - J.trace + J.det ∧ 0 < 1 - J.det := by
  unfold IsJuryStable2D; rfl

/-- One-dimensional Schur stability condition (`\label{eq:gr-system}`): $|d| < 1$, written
$1 + d > 0 \wedge 1 - d > 0$. -/
def IsSchurStable1D (d : ℝ) : Prop :=
  0 < 1 + d ∧ 0 < 1 - d

theorem isSchurStable1D_iff (d : ℝ) :
    IsSchurStable1D d ↔ 0 < 1 + d ∧ 0 < 1 - d := by
  unfold IsSchurStable1D; rfl

/-- Continuous linear map on `ℝ × ℝ` represented by a $2 \times 2$ real matrix `J`. -/
def ofLin2D (J : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((J 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (J 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((J 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (J 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Local asymptotic stability of a smooth planar map $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R} \times \mathbb{R}$ at an equilibrium $p$: the Fréchet derivative of $f$ at $p$ is
represented by a $2 \times 2$ real Jacobian matrix $J$ satisfying `IsJuryStable2D J`. -/
def IsLocallyStableAt (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ J : Matrix (Fin 2) (Fin 2) ℝ, HasFDerivAt f (ofLin2D J) p ∧ IsJuryStable2D J

/-- Local asymptotic stability of a smooth 1D map $f : \mathbb{R} \to \mathbb{R}$ at $p$. -/
def IsLocallyStable1DAt (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt f d p ∧ IsSchurStable1D d

/-- Equivalence between 1D Schur stability of $d$ and 2D Jury stability of
$\begin{pmatrix} d & 0 \\ r & 0 \end{pmatrix}$. -/
theorem isJuryStable2D_rankOne_iff (d r : ℝ) :
    IsJuryStable2D !![d, 0; r, 0] ↔ IsSchurStable1D d := by
  unfold IsJuryStable2D IsSchurStable1D
  have htr : (!![d, 0; r, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = d := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : (!![d, 0; r, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
    simp [Matrix.det_fin_two]
  rw [htr, hdet]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith, by norm_num⟩

/-- Reduction of `IsLocallyStableAt f p` to `IsJuryStable2D J` once `HasFDerivAt f (ofLin2D J) p`
is established. -/
theorem isLocallyStableAt_iff_of_hasFDerivAt {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hf : HasFDerivAt f (ofLin2D J) p) :
    IsLocallyStableAt f p ↔ IsJuryStable2D J := by
  constructor
  · rintro ⟨J', hf', hstab⟩
    have heq := hf.unique hf'
    have h00 : J 0 0 = J' 0 0 := by
      simpa [ofLin2D] using congrArg Prod.fst (DFunLike.congr_fun heq (1, 0))
    have h01 : J 0 1 = J' 0 1 := by
      simpa [ofLin2D] using congrArg Prod.fst (DFunLike.congr_fun heq (0, 1))
    have h10 : J 1 0 = J' 1 0 := by
      simpa [ofLin2D] using congrArg Prod.snd (DFunLike.congr_fun heq (1, 0))
    have h11 : J 1 1 = J' 1 1 := by
      simpa [ofLin2D] using congrArg Prod.snd (DFunLike.congr_fun heq (0, 1))
    have hmat : J = J' := by
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    rwa [hmat]
  · intro hstab
    exact ⟨J, hf, hstab⟩

/-- Reduction of `IsLocallyStable1DAt f p` to `IsSchurStable1D d` once `HasDerivAt f d p` is
established. -/
theorem isLocallyStable1DAt_iff_of_hasDerivAt {f : ℝ → ℝ} {p d : ℝ} (hf : HasDerivAt f d p) :
    IsLocallyStable1DAt f p ↔ IsSchurStable1D d := by
  constructor
  · rintro ⟨d', hf', hstab⟩
    have heq := hf.unique hf'
    rwa [heq]
  · intro hstab
    exact ⟨d, hf, hstab⟩

/-- Spectral characterization of `IsJuryStable2D`: a $2 \times 2$ real matrix $J$ satisfies
$1 + \mathrm{Tr}(J) + \mathrm{Det}(J) > 0$,
$1 - \mathrm{Tr}(J) + \mathrm{Det}(J) > 0$, and $1 - \mathrm{Det}(J) > 0$
if and only if every root $\mu \in \mathbb{C}$ of its characteristic polynomial
$\mu^2 - \mathrm{Tr}(J)\mu + \mathrm{Det}(J) = 0$ satisfies $\|\mu\| < 1$. -/
theorem isJuryStable2D_iff_eigenvalues_norm_lt_one (J : Matrix (Fin 2) (Fin 2) ℝ) :
    IsJuryStable2D J ↔
      ∀ μ : ℂ, μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 → ‖μ‖ < 1 := by
  set T : ℝ := J.trace
  set D : ℝ := J.det
  unfold IsJuryStable2D
  change (0 < 1 + T + D ∧ 0 < 1 - T + D ∧ 0 < 1 - D) ↔
    ∀ μ : ℂ, μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 → ‖μ‖ < 1
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  constructor
  · rintro ⟨h1, h2, h3⟩ μ hchar
    have hre : μ.re ^ 2 - μ.im ^ 2 - T * μ.re + D = 0 := by
      have h := congrArg Complex.re hchar
      simp [sq] at h
      linarith
    have him : μ.im * (2 * μ.re - T) = 0 := by
      have h := congrArg Complex.im hchar
      simp [sq] at h
      linarith
    have hlt1 : ‖μ‖ ^ 2 < 1 := by
      rcases mul_eq_zero.mp him with him0 | hre_eq
      · rw [hnorm_sq, him0, zero_pow (by norm_num), add_zero]
        have hquad : μ.re ^ 2 - T * μ.re + D = 0 := by
          rw [him0] at hre
          nlinarith
        have hlo : -1 < μ.re := by
          by_contra hle
          push Not at hle
          have hT_lo : -2 < T := by linarith
          have : 0 ≤ (μ.re + 1) * (μ.re - (T + 1)) := by
            have : μ.re - (T + 1) ≤ 0 := by linarith
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) this
          linarith [show (μ.re + 1) * (μ.re - (T + 1)) =
            (μ.re ^ 2 - T * μ.re + D) - (1 + T + D) by ring]
        have hhi : μ.re < 1 := by
          by_contra hge
          push Not at hge
          have hT_hi : T < 2 := by linarith
          have : 0 ≤ (μ.re - 1) * (μ.re - (T - 1)) := by
            have : 0 ≤ μ.re - (T - 1) := by linarith
            exact mul_nonneg (by linarith) this
          linarith [show (μ.re - 1) * (μ.re - (T - 1)) =
            (μ.re ^ 2 - T * μ.re + D) - (1 - T + D) by ring]
        nlinarith
      · have hre_val : T = 2 * μ.re := by linarith
        rw [hnorm_sq]
        nlinarith
    have hnonneg : 0 ≤ ‖μ‖ := norm_nonneg μ
    nlinarith
  · intro heig
    by_cases hdisc : 0 ≤ T ^ 2 - 4 * D
    · set s := Real.sqrt (T ^ 2 - 4 * D)
      have hs_sq : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc
      let μ₁ : ℂ := (((T + s) / 2 : ℝ) : ℂ)
      let μ₂ : ℂ := (((T - s) / 2 : ℝ) : ℂ)
      have hroot1 : μ₁ ^ 2 - (T : ℂ) * μ₁ + (D : ℂ) = 0 := by
        dsimp [μ₁]
        norm_cast
        nlinarith [hs_sq]
      have hroot2 : μ₂ ^ 2 - (T : ℂ) * μ₂ + (D : ℂ) = 0 := by
        dsimp [μ₂]
        norm_cast
        nlinarith [hs_sq]
      have hn1 : |(T + s) / 2| < 1 := by
        have hnorm1 : ‖μ₁‖ = |(T + s) / 2| := by
          dsimp [μ₁]
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [← hnorm1]
        exact heig μ₁ hroot1
      have hn2 : |(T - s) / 2| < 1 := by
        have hnorm2 : ‖μ₂‖ = |(T - s) / 2| := by
          dsimp [μ₂]
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [← hnorm2]
        exact heig μ₂ hroot2
      rw [abs_lt] at hn1 hn2
      have hfac1 : 1 + T + D = (1 + (T + s) / 2) * (1 + (T - s) / 2) := by
        nlinarith [hs_sq]
      have hfac2 : 1 - T + D = (1 - (T + s) / 2) * (1 - (T - s) / 2) := by
        nlinarith [hs_sq]
      have hfacD : D = ((T + s) / 2) * ((T - s) / 2) := by
        nlinarith [hs_sq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hfac1]; exact mul_pos (by linarith) (by linarith)
      · rw [hfac2]; exact mul_pos (by linarith) (by linarith)
      · have hprod_lt : ((T + s) / 2) * ((T - s) / 2) < 1 := by nlinarith
        linarith
    · push Not at hdisc
      set ω := Real.sqrt (4 * D - T ^ 2)
      have hω_sq : ω ^ 2 = 4 * D - T ^ 2 := Real.sq_sqrt (by linarith)
      let μ : ℂ := ⟨T / 2, ω / 2⟩
      have hroot : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 := by
        apply Complex.ext
        · simp [μ, sq]
          nlinarith [hω_sq]
        · simp [μ, sq]
          ring
      have hn : ‖μ‖ < 1 := heig μ hroot
      have hnsq : ‖μ‖ ^ 2 < 1 := by nlinarith [norm_nonneg μ]
      rw [hnorm_sq] at hnsq
      have hD_eq : (T / 2) ^ 2 + (ω / 2) ^ 2 = D := by nlinarith [hω_sq]
      have hD_lt : D < 1 := by
        dsimp [μ] at hnsq
        linarith
      refine ⟨?_, ?_, by linarith⟩
      · have : 0 < (T + 2) ^ 2 + ω ^ 2 := by
          have : 0 < ω ^ 2 := by linarith
          positivity
        nlinarith [hω_sq]
      · have : 0 < (T - 2) ^ 2 + ω ^ 2 := by
          have : 0 < ω ^ 2 := by linarith
          positivity
        nlinarith [hω_sq]

/-! ### Derivatives of Reaction Functions and Exact Equilibrium Jacobians -/

private lemma hasDerivAt_fst_prod (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt

private lemma hasDerivAt_snd_prod (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private lemma hasFDerivAt_gradTerm {c : ℝ} {p : ℝ × ℝ} (hQ : p.1 + p.2 ≠ 0) :
    HasFDerivAt (fun x : ℝ × ℝ => gradTerm c x.1 x.2)
      ((p.2 * (p.2 - p.1) / (p.1 + p.2) ^ 3 - 4 * c * p.1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * (p.1 - p.2) / (p.1 + p.2) ^ 3) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx1 := hasDerivAt_fst_prod p
  have hx2 := hasDerivAt_snd_prod p
  have hnum : HasFDerivAt (fun x : ℝ × ℝ => x.1 * x.2)
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert hx1.mul hx2 using 1
    ext <;> simp [add_comm]
  have hsum : HasFDerivAt (fun x : ℝ × ℝ => x.1 + x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p := hx1.add hx2
  have hden : HasFDerivAt (fun x : ℝ × ℝ => (x.1 + x.2) ^ 2)
      ((2 * (p.1 + p.2)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    convert hsum.pow 2 using 1
    ext <;> simp <;> ring
  have hinv : HasFDerivAt (fun x : ℝ × ℝ => ((x.1 + x.2) ^ 2)⁻¹)
      ((-(((p.1 + p.2) ^ 2) ^ 2)⁻¹) • ((2 * (p.1 + p.2)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hasDerivAt_inv (pow_ne_zero 2 hQ)).comp_hasFDerivAt p hden
  have hquad : HasFDerivAt (fun x : ℝ × ℝ => 2 * c * x.1 ^ 2)
      ((4 * c * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hp := (hx1.pow 2).const_mul (2 * c)
    convert hp using 1
    ext <;> simp; ring
  have hsub := (hnum.mul hinv).sub hquad
  have hfn : (fun x : ℝ × ℝ => gradTerm c x.1 x.2) =
      (fun x : ℝ × ℝ => x.1 * x.2 * ((x.1 + x.2) ^ 2)⁻¹ - 2 * c * x.1 ^ 2) := by
    ext x
    rw [gradTerm_def, div_eq_mul_inv]
  rw [hfn]
  convert hsub using 1
  ext <;> simp <;> field_simp [hQ] <;> ring

private lemma hasFDerivAt_linGradTerm {c : ℝ} {p : ℝ × ℝ} (hQ : p.1 + p.2 ≠ 0) :
    HasFDerivAt (fun x : ℝ × ℝ => linGradTerm c x.1 x.2)
      ((p.2 * (p.2 - p.1) / (p.1 + p.2) ^ 3 - c) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * (p.1 - p.2) / (p.1 + p.2) ^ 3) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx1 := hasDerivAt_fst_prod p
  have hx2 := hasDerivAt_snd_prod p
  have hsum : HasFDerivAt (fun x : ℝ × ℝ => x.1 + x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p := hx1.add hx2
  have hden : HasFDerivAt (fun x : ℝ × ℝ => (x.1 + x.2) ^ 2)
      ((2 * (p.1 + p.2)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    convert hsum.pow 2 using 1
    ext <;> simp <;> ring
  have hinv : HasFDerivAt (fun x : ℝ × ℝ => ((x.1 + x.2) ^ 2)⁻¹)
      ((-(((p.1 + p.2) ^ 2) ^ 2)⁻¹) • ((2 * (p.1 + p.2)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hasDerivAt_inv (pow_ne_zero 2 hQ)).comp_hasFDerivAt p hden
  have hmul := hx1.mul ((hx2.mul hinv).sub_const c)
  have hfn : (fun x : ℝ × ℝ => linGradTerm c x.1 x.2) =
      (fun x : ℝ × ℝ => x.1 * (x.2 * ((x.1 + x.2) ^ 2)⁻¹ - c)) := by
    ext x
    rw [linGradTerm_def, div_eq_mul_inv]
  rw [hfn]
  convert hmul using 1
  ext <;> simp <;> field_simp [hQ] <;> ring

private lemma hasFDerivAt_lmaResp {c : ℝ} (hc : 0 < c) (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => lmaResp c x.2 x.1)
      (((1 + c * (p.2 + p.1) ^ 2 - 2 * c * (2 * p.2 + p.1) * (p.2 + p.1)) /
          (2 * (1 + c * (p.2 + p.1) ^ 2) ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((2 * (1 + c * (p.2 + p.1) ^ 2) - 2 * c * (2 * p.2 + p.1) * (p.2 + p.1)) /
          (2 * (1 + c * (p.2 + p.1) ^ 2) ^ 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx1 := hasDerivAt_fst_prod p
  have hx2 := hasDerivAt_snd_prod p
  have hnum : HasFDerivAt (fun x : ℝ × ℝ => 2 * x.2 + x.1)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hx2.const_mul 2).add hx1
  have hsum : HasFDerivAt (fun x : ℝ × ℝ => x.2 + x.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) p := hx2.add hx1
  have hden : HasFDerivAt (fun x : ℝ × ℝ => 2 * (1 + c * (x.2 + x.1) ^ 2))
      ((4 * c * (p.2 + p.1)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h1 := ((hsum.pow 2).const_mul c).const_add 1 |>.const_mul 2
    convert h1 using 1
    ext <;> simp <;> ring
  have hden_ne : 2 * (1 + c * (p.2 + p.1) ^ 2) ≠ 0 := by positivity
  have hinv : HasFDerivAt (fun x : ℝ × ℝ => (2 * (1 + c * (x.2 + x.1) ^ 2))⁻¹)
      ((-((2 * (1 + c * (p.2 + p.1) ^ 2)) ^ 2)⁻¹) • ((4 * c * (p.2 + p.1)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt p hden
  have hdiv := hnum.mul hinv
  have hfn : (fun x : ℝ × ℝ => lmaResp c x.2 x.1) =
      (fun x : ℝ × ℝ => (2 * x.2 + x.1) * (2 * (1 + c * (x.2 + x.1) ^ 2))⁻¹) := by
    ext x
    rw [lmaResp_def, div_eq_mul_inv]
  rw [hfn]
  convert hdiv using 1
  have hden1 : 1 + c * (p.2 + p.1) ^ 2 ≠ 0 := by positivity
  ext <;> simp <;> field_simp [hden_ne, hden1] <;> ring

private lemma hasFDerivAt_linLmaResp {c : ℝ} (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => linLmaResp c x.2 x.1)
      (((1 - 2 * c * (p.2 + p.1)) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((2 - 2 * c * (p.2 + p.1)) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx1 := hasDerivAt_fst_prod p
  have hx2 := hasDerivAt_snd_prod p
  have hsum : HasFDerivAt (fun x : ℝ × ℝ => x.2 + x.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) p := hx2.add hx1
  have hlin : HasFDerivAt (fun x : ℝ × ℝ => 1 - c * (x.2 + x.1))
      ((-c) • (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h := (hsum.const_mul c).const_sub 1
    convert h using 1
    ext <;> simp
  have hprod := hsum.mul hlin
  have htot := (hx2.add hprod).const_smul ((1 : ℝ) / 2)
  have hfn : (fun x : ℝ × ℝ => linLmaResp c x.2 x.1) =
      (fun x : ℝ × ℝ => ((1 : ℝ) / 2) • (x.2 + (x.2 + x.1) * (1 - c * (x.2 + x.1)))) := by
    ext x
    rw [linLmaResp_def, smul_eq_mul]
    ring
  rw [hfn]
  convert htot using 1
  ext <;> simp <;> ring

private lemma differentiableAt_rationalResp {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    DifferentiableAt ℝ (rationalResp c) y := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ => 8 * c * z ^ 2 + 27) y := by
    fun_prop
  have hpos_rad : 0 < 8 * c * y ^ 2 + 27 := by positivity
  have h2 : DifferentiableAt ℝ (fun z : ℝ => Real.sqrt (8 * c * z ^ 2 + 27)) y := by
    have hfn : (fun z : ℝ => Real.sqrt (8 * c * z ^ 2 + 27)) =
        fun z : ℝ => Real.rpow (8 * c * z ^ 2 + 27) ((1 : ℝ) / 2) :=
      funext fun z => Real.sqrt_eq_rpow _
    rw [hfn]
    exact (h1.hasDerivAt.rpow_const (Or.inl hpos_rad.ne')).differentiableAt
  have h3 : DifferentiableAt ℝ (cardanoInner c) y := by
    have hfn : cardanoInner c = fun z : ℝ =>
        c ^ 2 * z * (4 * c * z ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * z ^ 2 + 27) + 27) := by
      ext z; exact cardanoInner_def c z
    rw [hfn]
    fun_prop
  have hpos_in : 0 < cardanoInner c y := by
    rw [cardanoInner_def]
    have : 0 ≤ 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) := by positivity
    have : 0 < 4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27 := by linarith
    positivity
  have h4 : DifferentiableAt ℝ (cardanoM c) y := by
    have hfn : cardanoM c = fun z : ℝ => Real.rpow (cardanoInner c z) ((1 : ℝ) / 3) := by
      ext z; exact cardanoM_def c z
    rw [hfn]
    exact (h3.hasDerivAt.rpow_const (Or.inl hpos_in.ne')).differentiableAt
  have hpos_M : 0 < cardanoM c y := by
    rw [cardanoM_def]
    exact Real.rpow_pos_of_pos hpos_in _
  have hM_ne : 3 * cardanoM c y ≠ 0 := by positivity
  have hfn : rationalResp c = fun z : ℝ =>
      Real.rpow 2 ((1 : ℝ) / 3) * cardanoM c z / (6 * c) +
        Real.rpow 4 ((1 : ℝ) / 3) * c * z ^ 2 / (3 * cardanoM c z) - 2 * z / 3 := by
    ext z
    exact rationalResp_def c z
  rw [hfn]
  fun_prop (disch := assumption)

/-- Implicit derivative formula for `rationalResp c` at any $y > 0$:
$$R'(y) = \frac{1 - 4 c R(y)(R(y) + y)}{2 c (R(y) + y)(3 R(y) + y)}.$$ -/
theorem hasDerivAt_rationalResp {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (rationalResp c)
      ((1 - 4 * c * rationalResp c y * (rationalResp c y + y)) /
        (2 * c * (rationalResp c y + y) * (3 * rationalResp c y + y))) y := by
  have hdiff := differentiableAt_rationalResp hc hy
  have hR := hdiff.hasDerivAt
  set r' : ℝ := deriv (rationalResp c) y
  have hfoc_ev : (fun z => rationalFOC c (rationalResp c z) z) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact rationalFOC_rationalResp hc hz
  have hfoc_der : HasDerivAt (fun z => rationalFOC c (rationalResp c z) z) 0 y :=
    (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hfoc_ev
  have hsum : HasDerivAt (fun z => rationalResp c z + z) (r' + 1) y :=
    hR.add (hasDerivAt_id y)
  have hsq : HasDerivAt (fun z => (rationalResp c z + z) ^ 2)
      (2 * (rationalResp c y + y) * (r' + 1)) y := by
    convert hsum.pow 2 using 1
    ring
  have hprod : HasDerivAt (fun z => 2 * c * rationalResp c z * (rationalResp c z + z) ^ 2)
      (2 * c * r' * (rationalResp c y + y) ^ 2 +
        2 * c * rationalResp c y * (2 * (rationalResp c y + y) * (r' + 1))) y := by
    have h1 := (hR.const_mul (2 * c)).mul hsq
    convert h1 using 1
  have hcalc : HasDerivAt (fun z => rationalFOC c (rationalResp c z) z)
      (1 - (2 * c * r' * (rationalResp c y + y) ^ 2 +
        2 * c * rationalResp c y * (2 * (rationalResp c y + y) * (r' + 1)))) y := by
    have hfn : (fun z => rationalFOC c (rationalResp c z) z) =
        (fun z => z - 2 * c * rationalResp c z * (rationalResp c z + z) ^ 2) := by
      ext z
      exact rationalFOC_def c (rationalResp c z) z
    rw [hfn]
    exact (hasDerivAt_id y).fun_sub hprod
  have hzero : 1 - (2 * c * r' * (rationalResp c y + y) ^ 2 +
      2 * c * rationalResp c y * (2 * (rationalResp c y + y) * (r' + 1))) = 0 :=
    (hfoc_der.unique hcalc).symm
  have hRpos : 0 < rationalResp c y := rationalResp_pos hc hy
  have hden : 2 * c * (rationalResp c y + y) * (3 * rationalResp c y + y) ≠ 0 := by positivity
  have hr'_eq : r' = (1 - 4 * c * rationalResp c y * (rationalResp c y + y)) /
      (2 * c * (rationalResp c y + y) * (3 * rationalResp c y + y)) := by
    rw [eq_div_iff hden]
    linarith [show r' * (2 * c * (rationalResp c y + y) * (3 * rationalResp c y + y)) =
      2 * c * r' * (rationalResp c y + y) ^ 2 +
        2 * c * rationalResp c y * (2 * (rationalResp c y + y) * (r' + 1)) -
        4 * c * rationalResp c y * (rationalResp c y + y) by ring]
  rwa [← hr'_eq]

private lemma quad_uvQ_props {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < Real.sqrt c₁ ∧ 0 < Real.sqrt c₂ ∧
      0 < 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) ∧
      (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))) ^ 2 = 1 / (2 * Real.sqrt c₁ * Real.sqrt c₂) := by
  refine ⟨Real.sqrt_pos.mpr hc₁, Real.sqrt_pos.mpr hc₂,
    one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  rw [one_div_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul hc₁.le]
  ring

/-- Derivative of `rationalResp c₂` at the quadratic-cost equilibrium output $(q_1^*) =
(\text{quadEq } c_1\; c_2)_1$:
$$R_2'(q_1^*) = \frac{\sqrt{c_1}(\sqrt{c_1}-\sqrt{c_2})}{\sqrt{c_2}(3\sqrt{c_1}+\sqrt{c_2})}.$$ -/
theorem hasDerivAt_rationalResp_at_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasDerivAt (rationalResp c₂)
      (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
        (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)))
      (quadEq c₁ c₂).1 := by
  have hpos := quadEq_pos hc₁ hc₂
  have hraw := hasDerivAt_rationalResp hc₂ hpos.1
  rw [rationalResp_quadEq hc₁ hc₂] at hraw
  convert hraw using 1
  have hsum : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 =
      1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
    rw [add_comm]
    exact quadEq_sum hc₁ hc₂
  rw [hsum, quadEq_def]
  obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ_props hc₁ hc₂
  have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
  generalize Real.sqrt c₁ = u, Real.sqrt c₂ = v,
    1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) = Q at hu hv hQ hQsq hc2 ⊢
  rw [hc2]
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have h3uv : 3 * u + v ≠ 0 := by positivity
  have hden1 : 2 * v ^ 2 * Q * (3 * (u / (u + v) * Q) + v / (u + v) * Q) ≠ 0 := by
    have hpos3 : 0 < 3 * (u / (u + v) * Q) + v / (u + v) * Q := by positivity
    positivity
  have hden2 : v * (3 * u + v) ≠ 0 := by positivity
  rw [div_eq_div_iff hden2 hden1]
  have hQ2_mul : Q * Q = 1 / (2 * u * v) := by
    linarith [show Q ^ 2 = Q * Q by ring]
  calc
    u * (u - v) * (2 * v ^ 2 * Q * (3 * (u / (u + v) * Q) + v / (u + v) * Q))
        = u * (u - v) * (2 * v ^ 2 * ((3 * u + v) / (u + v)) * (Q * Q)) := by ring
    _ = u * (u - v) * (2 * v ^ 2 * ((3 * u + v) / (u + v)) * (1 / (2 * u * v))) := by
          rw [hQ2_mul]
    _ = (1 - 4 * v ^ 2 * (u / (u + v)) * (1 / (2 * u * v))) * (v * (3 * u + v)) := by
          field_simp [hu.ne', hv.ne', huv]
          ring
    _ = (1 - 4 * v ^ 2 * (u / (u + v) * Q) * Q) * (v * (3 * u + v)) := by
          rw [← hQ2_mul]
          ring

/-- Derivative of `linRationalResp c₂` at the linear-cost equilibrium output
$(q_1^{\mathrm{lin}}) = (\text{linEq } c_1\; c_2)_1$:
$$(R_2^{\mathrm{lin}})'(q_1^{\mathrm{lin}}) = \frac{c_1 - c_2}{2 c_2}.$$ -/
theorem hasDerivAt_linRationalResp_at_linEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasDerivAt (linRationalResp c₂) ((c₁ - c₂) / (2 * c₂)) (linEq c₁ c₂).1 := by
  have hpos := linEq_pos hc₁ hc₂
  have hdiv : HasDerivAt (fun z => z / c₂) (1 / c₂) (linEq c₁ c₂).1 :=
    (hasDerivAt_id _).div_const c₂
  have harg_pos : 0 < (linEq c₁ c₂).1 / c₂ := div_pos hpos.1 hc₂
  have hsqrt : HasDerivAt (fun z => Real.sqrt (z / c₂) - z)
      (1 / c₂ * ((1 : ℝ) / 2) * ((linEq c₁ c₂).1 / c₂) ^ ((1 : ℝ) / 2 - 1) - 1)
      (linEq c₁ c₂).1 := by
    have hfn : (fun z => Real.sqrt (z / c₂) - z) =
        fun z => (z / c₂) ^ ((1 : ℝ) / 2) - z :=
      funext fun z => by rw [Real.sqrt_eq_rpow]
    rw [hfn]
    exact (hdiv.rpow_const (Or.inl harg_pos.ne')).fun_sub (hasDerivAt_id _)
  refine (hsqrt.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun z => linRationalResp_def c₂ z))).congr_deriv ?_
  have hrpow_val : ((linEq c₁ c₂).1 / c₂) ^ ((1 : ℝ) / 2 - 1) = c₁ + c₂ := by
    rw [linEq_def]
    have h1 : c₂ / (c₁ + c₂) ^ 2 / c₂ = (1 / (c₁ + c₂)) ^ 2 := by
      field_simp [hc₂.ne', (add_pos hc₁ hc₂).ne']
    have h2 : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
    rw [h1, h2, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (one_div_nonneg.mpr (add_pos hc₁ hc₂).le)]
    field_simp [(add_pos hc₁ hc₂).ne']
  rw [hrpow_val]
  field_simp [hc₂.ne', (add_pos hc₁ hc₂).ne']
  ring

/-- Diagonal gradient entry $\partial_{q_1} G_1$ at `quadEq c₁ c₂`. -/
def quadGrad11 (c₁ c₂ : ℝ) : ℝ :=
  -Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
    ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))

/-- Cross gradient entry $\partial_{q_2} G_1$ at `quadEq c₁ c₂`. -/
def quadGrad12 (c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
    ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))

/-- Cross gradient entry $\partial_{q_1} G_2$ at `quadEq c₁ c₂`. -/
def quadGrad21 (c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
    ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))

/-- Diagonal gradient entry $\partial_{q_2} G_2$ at `quadEq c₁ c₂`. -/
def quadGrad22 (c₁ c₂ : ℝ) : ℝ :=
  -Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂) /
    ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))

/-- Rational best-response derivative $R_2'(q_1^*)$ at `quadEq c₁ c₂`. -/
def quadRat21 (c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
    (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂))

/-- LMA cross derivative $\partial_{q_1} S_2$ at `quadEq c₁ c₂`. -/
def quadLma21 (c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
    ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂))

/-- LMA self derivative $\partial_{q_2} S_2$ at `quadEq c₁ c₂`. -/
def quadLma22 (c₁ c₂ : ℝ) : ℝ :=
  2 * c₁ / ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂))

/-- Diagonal gradient entry $\partial_{q_1} G_1^{\mathrm{lin}}$ at `linEq c₁ c₂`. -/
def linGrad11 (c₁ c₂ : ℝ) : ℝ := -2 * c₁ * c₂ / (c₁ + c₂)

/-- Cross gradient entry $\partial_{q_2} G_1^{\mathrm{lin}}$ at `linEq c₁ c₂`. -/
def linGrad12 (c₁ c₂ : ℝ) : ℝ := c₂ * (c₂ - c₁) / (c₁ + c₂)

/-- Cross gradient entry $\partial_{q_1} G_2^{\mathrm{lin}}$ at `linEq c₁ c₂`. -/
def linGrad21 (c₁ c₂ : ℝ) : ℝ := c₁ * (c₁ - c₂) / (c₁ + c₂)

/-- Diagonal gradient entry $\partial_{q_2} G_2^{\mathrm{lin}}$ at `linEq c₁ c₂`. -/
def linGrad22 (c₁ c₂ : ℝ) : ℝ := -2 * c₁ * c₂ / (c₁ + c₂)

/-- Linear-cost rational best-response derivative $(R_2^{\mathrm{lin}})'$ at `linEq c₁ c₂`. -/
def linRat21 (c₁ c₂ : ℝ) : ℝ := (c₁ - c₂) / (2 * c₂)

/-- Linear-cost LMA cross derivative $\partial_{q_1} S_2^{\mathrm{lin}}$ at `linEq c₁ c₂`. -/
def linLma21 (c₁ c₂ : ℝ) : ℝ := (c₁ - c₂) / (2 * (c₁ + c₂))

/-- Linear-cost LMA self derivative $\partial_{q_2} S_2^{\mathrm{lin}}$ at `linEq c₁ c₂`. -/
def linLma22 (c₁ c₂ : ℝ) : ℝ := c₁ / (c₁ + c₂)

theorem quadGrad11_def (c₁ c₂ : ℝ) :
    quadGrad11 c₁ c₂ = -Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
      ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))) := by
  unfold quadGrad11; rfl

theorem quadGrad12_def (c₁ c₂ : ℝ) :
    quadGrad12 c₁ c₂ = Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
      ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))) := by
  unfold quadGrad12; rfl

theorem quadGrad21_def (c₁ c₂ : ℝ) :
    quadGrad21 c₁ c₂ = Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
      ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))) := by
  unfold quadGrad21; rfl

theorem quadGrad22_def (c₁ c₂ : ℝ) :
    quadGrad22 c₁ c₂ = -Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂) /
      ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))) := by
  unfold quadGrad22; rfl

theorem quadRat21_def (c₁ c₂ : ℝ) :
    quadRat21 c₁ c₂ = Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
      (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)) := by
  unfold quadRat21; rfl

theorem quadLma21_def (c₁ c₂ : ℝ) :
    quadLma21 c₁ c₂ = Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
      ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂)) := by
  unfold quadLma21; rfl

theorem quadLma22_def (c₁ c₂ : ℝ) :
    quadLma22 c₁ c₂ =
      2 * c₁ / ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂)) := by
  unfold quadLma22; rfl

theorem linGrad11_def (c₁ c₂ : ℝ) : linGrad11 c₁ c₂ = -2 * c₁ * c₂ / (c₁ + c₂) := by
  unfold linGrad11; rfl

theorem linGrad12_def (c₁ c₂ : ℝ) : linGrad12 c₁ c₂ = c₂ * (c₂ - c₁) / (c₁ + c₂) := by
  unfold linGrad12; rfl

theorem linGrad21_def (c₁ c₂ : ℝ) : linGrad21 c₁ c₂ = c₁ * (c₁ - c₂) / (c₁ + c₂) := by
  unfold linGrad21; rfl

theorem linGrad22_def (c₁ c₂ : ℝ) : linGrad22 c₁ c₂ = -2 * c₁ * c₂ / (c₁ + c₂) := by
  unfold linGrad22; rfl

theorem linRat21_def (c₁ c₂ : ℝ) : linRat21 c₁ c₂ = (c₁ - c₂) / (2 * c₂) := by
  unfold linRat21; rfl

theorem linLma21_def (c₁ c₂ : ℝ) : linLma21 c₁ c₂ = (c₁ - c₂) / (2 * (c₁ + c₂)) := by
  unfold linLma21; rfl

theorem linLma22_def (c₁ c₂ : ℝ) : linLma22 c₁ c₂ = c₁ / (c₁ + c₂) := by
  unfold linLma22; rfl

private lemma hasFDerivAt_gradTerm1_at_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (fun x : ℝ × ℝ => gradTerm c₁ x.1 x.2)
      ((quadGrad11 c₁ c₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (quadGrad12 c₁ c₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (quadEq c₁ c₂) := by
  have hpos := quadEq_pos hc₁ hc₂
  have hraw := hasFDerivAt_gradTerm (c := c₁) (p := quadEq c₁ c₂) (add_pos hpos.1 hpos.2).ne'
  refine hraw.congr_fderiv ?_
  have h11 : ((quadEq c₁ c₂).2 * ((quadEq c₁ c₂).2 - (quadEq c₁ c₂).1) /
      ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 3 - 4 * c₁ * (quadEq c₁ c₂).1) =
      quadGrad11 c₁ c₂ := by
    have hsum : (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 =
        1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := quadEq_sum hc₁ hc₂
    rw [hsum, quadEq_def]
    unfold quadGrad11
    obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ_props hc₁ hc₂
    have hc1 : c₁ = (Real.sqrt c₁) ^ 2 := (Real.sq_sqrt hc₁.le).symm
    set u := Real.sqrt c₁
    set v := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v Q
    rw [hc1]
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    have hQ3 : Q ^ 3 = Q * (1 / (2 * u * v)) := by
      calc
        Q ^ 3 = Q * Q ^ 2 := by ring
        _ = Q * (1 / (2 * u * v)) := by rw [hQsq]
    rw [hQ3]
    field_simp [hu.ne', hv.ne', hQ.ne', huv]
    rw [hQsq]
    field_simp [hu.ne', hv.ne']
    ring
  have h12 : ((quadEq c₁ c₂).1 * ((quadEq c₁ c₂).1 - (quadEq c₁ c₂).2) /
      ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 3) = quadGrad12 c₁ c₂ := by
    have hsum : (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 =
        1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := quadEq_sum hc₁ hc₂
    rw [hsum, quadEq_def]
    unfold quadGrad12
    obtain ⟨hu, hv, hQ, _⟩ := quad_uvQ_props hc₁ hc₂
    set u := Real.sqrt c₁
    set v := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v Q
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    field_simp [hu.ne', hv.ne', hQ.ne', huv]
  rw [h11, h12]

private lemma hasFDerivAt_gradTerm2_at_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (fun x : ℝ × ℝ => gradTerm c₂ x.2 x.1)
      ((quadGrad21 c₁ c₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (quadGrad22 c₁ c₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (quadEq c₁ c₂) := by
  have hpos := quadEq_pos hc₁ hc₂
  have hswap : HasFDerivAt (fun x : ℝ × ℝ => (x.2, x.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (quadEq c₁ c₂) :=
    (hasDerivAt_snd_prod _).prodMk (hasDerivAt_fst_prod _)
  have hbase := hasFDerivAt_gradTerm (c := c₂)
    (p := ((quadEq c₁ c₂).2, (quadEq c₁ c₂).1)) (add_pos hpos.2 hpos.1).ne'
  have hcomp := hbase.comp (quadEq c₁ c₂) hswap
  refine hcomp.congr_fderiv ?_
  have h21 : ((quadEq c₁ c₂).2 * ((quadEq c₁ c₂).2 - (quadEq c₁ c₂).1) /
      ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 3) = quadGrad21 c₁ c₂ := by
    have hsum : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 =
        1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
      rw [add_comm]; exact quadEq_sum hc₁ hc₂
    rw [hsum, quadEq_def]
    unfold quadGrad21
    obtain ⟨hu, hv, hQ, _⟩ := quad_uvQ_props hc₁ hc₂
    set u := Real.sqrt c₁
    set v' := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v' Q
    have huv : u + v' ≠ 0 := (add_pos hu hv).ne'
    field_simp [hu.ne', hv.ne', hQ.ne', huv]
  have h22 : ((quadEq c₁ c₂).1 * ((quadEq c₁ c₂).1 - (quadEq c₁ c₂).2) /
      ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 3 - 4 * c₂ * (quadEq c₁ c₂).2) =
      quadGrad22 c₁ c₂ := by
    have hsum : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 =
        1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
      rw [add_comm]; exact quadEq_sum hc₁ hc₂
    rw [hsum, quadEq_def]
    unfold quadGrad22
    obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ_props hc₁ hc₂
    have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
    set u := Real.sqrt c₁
    set v' := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v' Q
    rw [hc2]
    have huv : u + v' ≠ 0 := (add_pos hu hv).ne'
    have hQ3 : Q ^ 3 = Q * (1 / (2 * u * v')) := by
      calc
        Q ^ 3 = Q * Q ^ 2 := by ring
        _ = Q * (1 / (2 * u * v')) := by rw [hQsq]
    rw [hQ3]
    field_simp [hu.ne', hv.ne', hQ.ne', huv]
    rw [hQsq]
    field_simp [hu.ne', hv.ne']
    ring
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul]
  dsimp
  rw [h22, h21]
  ring

private lemma hasFDerivAt_lmaResp2_at_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (fun x : ℝ × ℝ => lmaResp c₂ x.2 x.1)
      ((quadLma21 c₁ c₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (quadLma22 c₁ c₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (quadEq c₁ c₂) := by
  have hraw := hasFDerivAt_lmaResp hc₂ (quadEq c₁ c₂)
  refine hraw.congr_fderiv ?_
  have h21 : ((1 + c₂ * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2 -
      2 * c₂ * (2 * (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1)) /
      (2 * (1 + c₂ * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) ^ 2)) = quadLma21 c₁ c₂ := by
    have hsum : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 =
        1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
      rw [add_comm]; exact quadEq_sum hc₁ hc₂
    rw [hsum, quadEq_def]
    unfold quadLma21
    obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ_props hc₁ hc₂
    have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
    set u := Real.sqrt c₁
    set v := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v Q
    rw [hc2]
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    have h2uv : 2 * u + v ≠ 0 := by positivity
    field_simp [hu.ne', hv.ne', huv, h2uv]
    rw [hQsq]
    field_simp [hu.ne', hv.ne']
    ring
  have h22 : ((2 * (1 + c₂ * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) -
      2 * c₂ * (2 * (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1)) /
      (2 * (1 + c₂ * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) ^ 2)) = quadLma22 c₁ c₂ := by
    have hsum : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 =
        1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
      rw [add_comm]; exact quadEq_sum hc₁ hc₂
    rw [hsum, quadEq_def]
    unfold quadLma22
    obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ_props hc₁ hc₂
    have hc1 : c₁ = (Real.sqrt c₁) ^ 2 := (Real.sq_sqrt hc₁.le).symm
    have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
    set u := Real.sqrt c₁
    set v := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v Q
    rw [hc1, hc2]
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    have h2uv : 2 * u + v ≠ 0 := by positivity
    field_simp [hu.ne', hv.ne', huv, h2uv]
    rw [hQsq]
    field_simp [hu.ne', hv.ne']
    ring
  rw [h21, h22]

/-- Exact derivative of the 1D quadratic-cost Model `GR` map `stepGR1D c₁ c₂ K` at
$(q_1^*) = (\text{quadEq } c_1\; c_2)_1$. -/
theorem hasDerivAt_stepGR1D_at_quadEq {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasDerivAt (stepGR1D c₁ c₂ K)
      (1 + K * (quadGrad11 c₁ c₂ + quadGrad12 c₁ c₂ * quadRat21 c₁ c₂))
      (quadEq c₁ c₂).1 := by
  have hR := hasDerivAt_rationalResp_at_quadEq hc₁ hc₂
  have hpair := (hasDerivAt_id (quadEq c₁ c₂).1).hasFDerivAt.prodMk hR.hasFDerivAt
  have hg1 := hasFDerivAt_gradTerm1_at_quadEq hc₁ hc₂
  have heq_pt : ((quadEq c₁ c₂).1, rationalResp c₂ (quadEq c₁ c₂).1) = quadEq c₁ c₂ := by
    rw [rationalResp_quadEq hc₁ hc₂]
  rw [← heq_pt] at hg1
  have hcomp := (hg1.comp (quadEq c₁ c₂).1 hpair).hasDerivAt
  refine (((hasDerivAt_id (quadEq c₁ c₂).1).add (hcomp.const_mul K)).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun z => stepGR1D_def c₁ c₂ K z))).congr_deriv ?_
  simp [quadRat21, smul_eq_mul]

/-- Exact Jacobian matrix of quadratic-cost Model `GB` at `quadEq c₁ c₂`. -/
theorem hasFDerivAt_stepGB_at_quadEq {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (stepGB c₁ c₂ K)
      (ofLin2D !![1 + K * quadGrad11 c₁ c₂, K * quadGrad12 c₁ c₂;
        quadRat21 c₁ c₂, 0]) (quadEq c₁ c₂) := by
  have hg1 := hasFDerivAt_gradTerm1_at_quadEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (quadEq c₁ c₂)).add (hg1.const_mul K)
  have h2 := (hasDerivAt_rationalResp_at_quadEq hc₁ hc₂).comp_hasFDerivAt
    (quadEq c₁ c₂) (hasDerivAt_fst_prod (quadEq c₁ c₂))
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => stepGB_def c₁ c₂ K x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D, quadRat21]; ring

/-- Exact Jacobian matrix of quadratic-cost Model `GL` at `quadEq c₁ c₂`. -/
theorem hasFDerivAt_stepGL_at_quadEq {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (stepGL c₁ c₂ K)
      (ofLin2D !![1 + K * quadGrad11 c₁ c₂, K * quadGrad12 c₁ c₂;
        quadLma21 c₁ c₂, quadLma22 c₁ c₂]) (quadEq c₁ c₂) := by
  have hg1 := hasFDerivAt_gradTerm1_at_quadEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (quadEq c₁ c₂)).add (hg1.const_mul K)
  have h2 := hasFDerivAt_lmaResp2_at_quadEq hc₁ hc₂
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => stepGL_def c₁ c₂ K x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D]; ring

/-- Exact Jacobian matrix of quadratic-cost Model `GA` at `quadEq c₁ c₂`. -/
theorem hasFDerivAt_stepGA_at_quadEq {c₁ c₂ K L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (stepGA c₁ c₂ K L)
      (ofLin2D !![1 + K * quadGrad11 c₁ c₂, K * quadGrad12 c₁ c₂;
        L * quadRat21 c₁ c₂, 1 - L]) (quadEq c₁ c₂) := by
  have hg1 := hasFDerivAt_gradTerm1_at_quadEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (quadEq c₁ c₂)).add (hg1.const_mul K)
  have hR := (hasDerivAt_rationalResp_at_quadEq hc₁ hc₂).comp_hasFDerivAt
    (quadEq c₁ c₂) (hasDerivAt_fst_prod (quadEq c₁ c₂))
  have h2 := ((hasDerivAt_snd_prod (quadEq c₁ c₂)).const_mul (1 - L)).add (hR.const_mul L)
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => stepGA_def c₁ c₂ K L x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D, quadRat21] <;> ring

/-- Exact Jacobian matrix of quadratic-cost Model `GG` at `quadEq c₁ c₂`. -/
theorem hasFDerivAt_stepGG_at_quadEq {c₁ c₂ K₁ K₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (stepGG c₁ c₂ K₁ K₂)
      (ofLin2D !![1 + K₁ * quadGrad11 c₁ c₂, K₁ * quadGrad12 c₁ c₂;
        K₂ * quadGrad21 c₁ c₂, 1 + K₂ * quadGrad22 c₁ c₂]) (quadEq c₁ c₂) := by
  have hg1 := hasFDerivAt_gradTerm1_at_quadEq hc₁ hc₂
  have hg2 := hasFDerivAt_gradTerm2_at_quadEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (quadEq c₁ c₂)).add (hg1.const_mul K₁)
  have h2 := (hasDerivAt_snd_prod (quadEq c₁ c₂)).add (hg2.const_mul K₂)
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => stepGG_def c₁ c₂ K₁ K₂ x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D] <;> ring

private lemma hasFDerivAt_linGradTerm1_at_linEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (fun x : ℝ × ℝ => linGradTerm c₁ x.1 x.2)
      ((linGrad11 c₁ c₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (linGrad12 c₁ c₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (linEq c₁ c₂) := by
  have hpos := linEq_pos hc₁ hc₂
  have hraw := hasFDerivAt_linGradTerm (c := c₁) (p := linEq c₁ c₂) (add_pos hpos.1 hpos.2).ne'
  refine hraw.congr_fderiv ?_
  have h11 : ((linEq c₁ c₂).2 * ((linEq c₁ c₂).2 - (linEq c₁ c₂).1) /
      ((linEq c₁ c₂).1 + (linEq c₁ c₂).2) ^ 3 - c₁) = linGrad11 c₁ c₂ := by
    unfold linGrad11
    rw [linEq_def]
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  have h12 : ((linEq c₁ c₂).1 * ((linEq c₁ c₂).1 - (linEq c₁ c₂).2) /
      ((linEq c₁ c₂).1 + (linEq c₁ c₂).2) ^ 3) = linGrad12 c₁ c₂ := by
    unfold linGrad12
    rw [linEq_def]
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  rw [h11, h12]

private lemma hasFDerivAt_linGradTerm2_at_linEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (fun x : ℝ × ℝ => linGradTerm c₂ x.2 x.1)
      ((linGrad21 c₁ c₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (linGrad22 c₁ c₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (linEq c₁ c₂) := by
  have hpos := linEq_pos hc₁ hc₂
  have hswap : HasFDerivAt (fun x : ℝ × ℝ => (x.2, x.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (linEq c₁ c₂) :=
    (hasDerivAt_snd_prod _).prodMk (hasDerivAt_fst_prod _)
  have hbase := hasFDerivAt_linGradTerm (c := c₂)
    (p := ((linEq c₁ c₂).2, (linEq c₁ c₂).1)) (add_pos hpos.2 hpos.1).ne'
  have hcomp := hbase.comp (linEq c₁ c₂) hswap
  refine hcomp.congr_fderiv ?_
  have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
  have h21 : ((linEq c₁ c₂).2 * ((linEq c₁ c₂).2 - (linEq c₁ c₂).1) /
      ((linEq c₁ c₂).2 + (linEq c₁ c₂).1) ^ 3) = linGrad21 c₁ c₂ := by
    unfold linGrad21
    rw [linEq_def]
    field_simp [hne]
  have h22 : ((linEq c₁ c₂).1 * ((linEq c₁ c₂).1 - (linEq c₁ c₂).2) /
      ((linEq c₁ c₂).2 + (linEq c₁ c₂).1) ^ 3 - c₂) = linGrad22 c₁ c₂ := by
    unfold linGrad22
    rw [linEq_def]
    field_simp [hne]
    ring
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul]
  dsimp
  rw [h21, h22]
  ring

private lemma hasFDerivAt_linLmaResp2_at_linEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (fun x : ℝ × ℝ => linLmaResp c₂ x.2 x.1)
      ((linLma21 c₁ c₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (linLma22 c₁ c₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (linEq c₁ c₂) := by
  have hraw := hasFDerivAt_linLmaResp (c := c₂) (linEq c₁ c₂)
  refine hraw.congr_fderiv ?_
  have h21 : ((1 - 2 * c₂ * ((linEq c₁ c₂).2 + (linEq c₁ c₂).1)) / 2) = linLma21 c₁ c₂ := by
    unfold linLma21
    rw [linEq_def]
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  have h22 : ((2 - 2 * c₂ * ((linEq c₁ c₂).2 + (linEq c₁ c₂).1)) / 2) = linLma22 c₁ c₂ := by
    unfold linLma22
    rw [linEq_def]
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  rw [h21, h22]

/-- Exact derivative of the 1D linear-cost Model `GR` map `linStepGR1D c₁ c₂ K` at
$(\text{linEq } c_1\; c_2)_1$. -/
theorem hasDerivAt_linStepGR1D_at_linEq {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasDerivAt (linStepGR1D c₁ c₂ K)
      (1 + K * (linGrad11 c₁ c₂ + linGrad12 c₁ c₂ * linRat21 c₁ c₂))
      (linEq c₁ c₂).1 := by
  have hR := hasDerivAt_linRationalResp_at_linEq hc₁ hc₂
  have hpair := (hasDerivAt_id (linEq c₁ c₂).1).hasFDerivAt.prodMk hR.hasFDerivAt
  have hg1 := hasFDerivAt_linGradTerm1_at_linEq hc₁ hc₂
  have hlinR : linRationalResp c₂ (linEq c₁ c₂).1 = (linEq c₁ c₂).2 := by
    rw [linRationalResp_def, linEq_def]
    have h1 : c₂ / (c₁ + c₂) ^ 2 / c₂ = (1 / (c₁ + c₂)) ^ 2 := by
      field_simp [hc₂.ne', (add_pos hc₁ hc₂).ne']
    rw [h1, Real.sqrt_sq (one_div_nonneg.mpr (add_pos hc₁ hc₂).le)]
    field_simp [(add_pos hc₁ hc₂).ne']
    ring
  have heq_pt : ((linEq c₁ c₂).1, linRationalResp c₂ (linEq c₁ c₂).1) = linEq c₁ c₂ := by
    rw [hlinR]
  rw [← heq_pt] at hg1
  have hcomp := (hg1.comp (linEq c₁ c₂).1 hpair).hasDerivAt
  refine (((hasDerivAt_id (linEq c₁ c₂).1).add (hcomp.const_mul K)).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun z => linStepGR1D_def c₁ c₂ K z))).congr_deriv ?_
  simp [linRat21, smul_eq_mul]

/-- Exact Jacobian matrix of linear-cost Model `GB` at `linEq c₁ c₂`. -/
theorem hasFDerivAt_linStepGB_at_linEq {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (linStepGB c₁ c₂ K)
      (ofLin2D !![1 + K * linGrad11 c₁ c₂, K * linGrad12 c₁ c₂;
        linRat21 c₁ c₂, 0]) (linEq c₁ c₂) := by
  have hg1 := hasFDerivAt_linGradTerm1_at_linEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (linEq c₁ c₂)).add (hg1.const_mul K)
  have h2 := (hasDerivAt_linRationalResp_at_linEq hc₁ hc₂).comp_hasFDerivAt
    (linEq c₁ c₂) (hasDerivAt_fst_prod (linEq c₁ c₂))
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => linStepGB_def c₁ c₂ K x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D, linRat21]; ring

/-- Exact Jacobian matrix of linear-cost Model `GL` at `linEq c₁ c₂`. -/
theorem hasFDerivAt_linStepGL_at_linEq {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (linStepGL c₁ c₂ K)
      (ofLin2D !![1 + K * linGrad11 c₁ c₂, K * linGrad12 c₁ c₂;
        linLma21 c₁ c₂, linLma22 c₁ c₂]) (linEq c₁ c₂) := by
  have hg1 := hasFDerivAt_linGradTerm1_at_linEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (linEq c₁ c₂)).add (hg1.const_mul K)
  have h2 := hasFDerivAt_linLmaResp2_at_linEq hc₁ hc₂
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => linStepGL_def c₁ c₂ K x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D]; ring

/-- Exact Jacobian matrix of linear-cost Model `GA` at `linEq c₁ c₂`. -/
theorem hasFDerivAt_linStepGA_at_linEq {c₁ c₂ K L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (linStepGA c₁ c₂ K L)
      (ofLin2D !![1 + K * linGrad11 c₁ c₂, K * linGrad12 c₁ c₂;
        L * linRat21 c₁ c₂, 1 - L]) (linEq c₁ c₂) := by
  have hg1 := hasFDerivAt_linGradTerm1_at_linEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (linEq c₁ c₂)).add (hg1.const_mul K)
  have hR := (hasDerivAt_linRationalResp_at_linEq hc₁ hc₂).comp_hasFDerivAt
    (linEq c₁ c₂) (hasDerivAt_fst_prod (linEq c₁ c₂))
  have h2 := ((hasDerivAt_snd_prod (linEq c₁ c₂)).const_mul (1 - L)).add (hR.const_mul L)
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => linStepGA_def c₁ c₂ K L x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D, linRat21] <;> ring

/-- Exact Jacobian matrix of linear-cost Model `GG` at `linEq c₁ c₂`. -/
theorem hasFDerivAt_linStepGG_at_linEq {c₁ c₂ K₁ K₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasFDerivAt (linStepGG c₁ c₂ K₁ K₂)
      (ofLin2D !![1 + K₁ * linGrad11 c₁ c₂, K₁ * linGrad12 c₁ c₂;
        K₂ * linGrad21 c₁ c₂, 1 + K₂ * linGrad22 c₁ c₂]) (linEq c₁ c₂) := by
  have hg1 := hasFDerivAt_linGradTerm1_at_linEq hc₁ hc₂
  have hg2 := hasFDerivAt_linGradTerm2_at_linEq hc₁ hc₂
  have h1 := (hasDerivAt_fst_prod (linEq c₁ c₂)).add (hg1.const_mul K₁)
  have h2 := (hasDerivAt_snd_prod (linEq c₁ c₂)).add (hg2.const_mul K₂)
  refine ((h1.prodMk h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun x => linStepGG_def c₁ c₂ K₁ K₂ x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext <;> simp [ofLin2D] <;> ring

end

end Papers.arxiv_2203_09972
