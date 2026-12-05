module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08907.Defs
public import Papers.arxiv_2207_08907.SimilarityODE
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Similarity Solution of the Variable-Latent-Heat Stefan Problem and Parametric Evolution Form

This module formalizes Section 4 of Briozzo, Rogers, and Tarzia (`arXiv:2207.08907`), deriving the
explicit similarity solution of the one-phase Stefan problem with time-dependent latent heat
`L(t) = L0 * √t` and phase-change temperature `Tm(t) = Tm0 * √t`, together with the explicit
Hopf-Cole potential `Θ(y, t)` and parametric representation of the nonlinear evolution problem.

## Main declarations

* `Papers.arxiv_2207_08907.similarityStefanTemp`,
  `Papers.arxiv_2207_08907.similarityStefanBoundary`,
  `Papers.arxiv_2207_08907.theorem_4_1_existence`,
  `Papers.arxiv_2207_08907.theorem_4_1_uniqueness`, and
  `Papers.arxiv_2207_08907.theorem_4_1` — explicit similarity solution and
  uniqueness within the similarity ansatz (Theorem 4.1).
* `Papers.arxiv_2207_08907.corollary_4_2` and
  `Papers.arxiv_2207_08907.remark_4_4_fixedFaceTemp` — physical parameter bound
  (Corollary 4.2) and fixed-face temperature formula (Remark 4.4).
* `Papers.arxiv_2207_08907.similarityTheta`, `Papers.arxiv_2207_08907.similarityC0`,
  `Papers.arxiv_2207_08907.similarityC1`, `Papers.arxiv_2207_08907.similarityX0`,
  `Papers.arxiv_2207_08907.similarityX1`, `Papers.arxiv_2207_08907.similarityXStarParametric`,
  and `Papers.arxiv_2207_08907.similarityPsiParametric` — explicit potential, moving boundary
  constants, and parametric formulas (Theorem 4.5).
* `Papers.arxiv_2207_08907.contDiffOn_similarityStefanBoundary`,
  `Papers.arxiv_2207_08907.contDiffOn_similarityStefanTemp`, and
  `Papers.arxiv_2207_08907.contDiffOn_similarityTheta` — `C^3` smoothness on `t > 0`.
* `Papers.arxiv_2207_08907.printedSimilarityEvolutionAux`,
  `Papers.arxiv_2207_08907.printed_eq_4_23_counterexample`,
  `Papers.arxiv_2207_08907.printed_eq_4_23_root_counterexample`, and
  `Papers.arxiv_2207_08907.printed_eq_4_21_4_22_zero_limit_counterexample` — literal printed
  `(4.23)` (`\eqref{ache1}`) formula and counterexamples for the missing `t` factor in `H(t)` and
  the singular `t = 0` lower integration limit in `(4.21)(ii)` and `(4.22)`.

## Source correspondence

* `main.tex`: Section 4, equations `\eqref{d1}`–`\eqref{front0}`,
  unlabeled `(4.28)` (`main.tex:534–535`), and `\eqref{ce1}`–`\eqref{ce}` (`main.tex:542–559`).

## Formalization notes

* Compiled `[theorem]`-counter numbering in Section 4 (`main.tex:78–90`) assigns `Theorem 4.1`
  (`main.tex:463`), `Corollary 4.2` (`main.tex:480`), `Remark 4.3` (`main.tex:487`), `Remark 4.4`
  (`main.tex:492`), and `Theorem 4.5` (`main.tex:499`).
* `theorem_4_1` and `theorem_4_1_uniqueness` prove uniqueness within the similarity ansatz
  `T(y, t) = 2 * √t * η(y / (2 * √t))`, `S(t) = 2 * γ' * √t` (`γ' > 0`), matching Section 4's
  derivation (`\eqref{d1}`–`\eqref{d81}`).
* Literal printed `H(t)` in `(4.23)` (`\label{ache1}`, `main.tex:511`) omits the factor `t` in the
  denominator of its first term, and the lower integration limit `0` in `(4.21)(ii)` (`\label{c41}`,
  `main.tex:505`) and `(4.22)` (`\label{c51}`, `main.tex:509`) is singular (`X0*(t) → +∞` as
  `t → 0⁺`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open MeasureTheory Set Filter
open scoped Topology

/-! ### Explicit similarity Stefan solution, Corollary 4.2, and Remark 4.4 -/

/-- Coefficient `A = (q - L0 * γ) / (√π * erf γ)` in the explicit similarity temperature. -/
def similarityStefanCoeffA (q L0 γ : ℝ) : ℝ :=
  (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ)

theorem similarityStefanCoeffA_def (q L0 γ : ℝ) :
    similarityStefanCoeffA q L0 γ = (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) := rfl

/-- Explicit similarity temperature field `T(y, t)` of the variable-latent-heat Stefan problem. -/
def similarityStefanTemp (q L0 γ y t : ℝ) : ℝ :=
  similarityStefanCoeffA q L0 γ *
      (2 * Real.sqrt t * Real.exp (-(y ^ 2 / (4 * t))) +
        Real.sqrt Real.pi * y * TauCeti.Real.erf (y / (2 * Real.sqrt t))) -
    q * y

theorem similarityStefanTemp_def (q L0 γ y t : ℝ) :
    similarityStefanTemp q L0 γ y t =
      similarityStefanCoeffA q L0 γ *
          (2 * Real.sqrt t * Real.exp (-(y ^ 2 / (4 * t))) +
            Real.sqrt Real.pi * y * TauCeti.Real.erf (y / (2 * Real.sqrt t))) -
        q * y := rfl

/-- Explicit similarity free boundary `S(t) = 2 * γ * √t`. -/
def similarityStefanBoundary (γ t : ℝ) : ℝ := 2 * γ * Real.sqrt t

theorem similarityStefanBoundary_def (γ t : ℝ) :
    similarityStefanBoundary γ t = 2 * γ * Real.sqrt t :=
  rfl

/-- For `t > 0`, `similarityStefanTemp` coincides with
`2 * √t * similarityProfile A (-q) (y / (2 * √t))`. -/
theorem similarityStefanTemp_eq_profile (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityStefanTemp q L0 γ y t =
      2 * Real.sqrt t *
        similarityProfile (similarityStefanCoeffA q L0 γ) (-q) (y / (2 * Real.sqrt t)) := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [similarityProfile_def, similarityBasisPhi_def, similarityBasisPsi_def]
  simp only [similarityStefanTemp]
  have harg : -((y / (2 * Real.sqrt t)) ^ 2) = -(y ^ 2 / (4 * t)) := by
    rw [div_pow]
    have hden : (2 * Real.sqrt t) ^ 2 = 4 * t := by
      calc
        (2 * Real.sqrt t) ^ 2 = 4 * Real.sqrt t ^ 2 := by ring
        _ = 4 * t := by rw [hsq]
    rw [hden]
  rw [harg]
  field_simp
  ring

/-- First spatial derivative `T_y(y, t)` for `t > 0`. -/
theorem hasDerivAt_similarityStefanTemp_y (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z ↦ similarityStefanTemp q L0 γ z t)
      (deriv (similarityProfile (similarityStefanCoeffA q L0 γ) (-q))
        (y / (2 * Real.sqrt t))) y := by
  have heq : (fun z ↦ similarityStefanTemp q L0 γ z t) =
      fun z ↦ 2 * Real.sqrt t *
        similarityProfile (similarityStefanCoeffA q L0 γ) (-q) (z / (2 * Real.sqrt t)) :=
    funext fun z ↦ similarityStefanTemp_eq_profile q L0 γ z ht
  rw [heq]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 : HasDerivAt (fun z : ℝ ↦ z / (2 * Real.sqrt t)) (1 / (2 * Real.sqrt t)) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const (2 * Real.sqrt t)⁻¹
  have h2 := ((hasDerivAt_similarityProfile (similarityStefanCoeffA q L0 γ) (-q)
    (y / (2 * Real.sqrt t))).comp y h1).const_mul (2 * Real.sqrt t)
  rw [deriv_similarityProfile]
  exact h2.congr_deriv (by field_simp)

theorem deriv_similarityStefanTemp_y (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y =
      deriv (similarityProfile (similarityStefanCoeffA q L0 γ) (-q)) (y / (2 * Real.sqrt t)) :=
  (hasDerivAt_similarityStefanTemp_y q L0 γ y ht).deriv

/-- Second spatial derivative `T_{yy}(y, t)` for `t > 0`. -/
theorem hasDerivAt_similarityStefanTemp_yy (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ similarityStefanTemp q L0 γ w t) z)
      ((1 / (2 * Real.sqrt t)) *
        deriv (deriv (similarityProfile (similarityStefanCoeffA q L0 γ) (-q)))
          (y / (2 * Real.sqrt t))) y := by
  have heq : (fun z ↦ deriv (fun w ↦ similarityStefanTemp q L0 γ w t) z) =
      fun z ↦ deriv (similarityProfile (similarityStefanCoeffA q L0 γ) (-q))
        (z / (2 * Real.sqrt t)) :=
    funext fun z ↦ deriv_similarityStefanTemp_y q L0 γ z ht
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ ↦ z / (2 * Real.sqrt t)) (1 / (2 * Real.sqrt t)) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const (2 * Real.sqrt t)⁻¹
  have h2 := (hasDerivAt_deriv_similarityProfile (similarityStefanCoeffA q L0 γ) (-q)
    (y / (2 * Real.sqrt t))).comp y h1
  rw [deriv_deriv_similarityProfile]
  exact h2.congr_deriv (by ring)

theorem deriv_similarityStefanTemp_yy (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun z ↦ deriv (fun w ↦ similarityStefanTemp q L0 γ w t) z) y =
      (1 / (2 * Real.sqrt t)) *
        deriv (deriv (similarityProfile (similarityStefanCoeffA q L0 γ) (-q)))
          (y / (2 * Real.sqrt t)) :=
  (hasDerivAt_similarityStefanTemp_yy q L0 γ y ht).deriv

/-- Temporal derivative `T_t(y, t)` for `t > 0`. -/
theorem hasDerivAt_similarityStefanTemp_t (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ similarityStefanTemp q L0 γ y τ)
      ((1 / Real.sqrt t) *
        (similarityProfile (similarityStefanCoeffA q L0 γ) (-q) (y / (2 * Real.sqrt t)) -
          (y / (2 * Real.sqrt t)) *
            deriv (similarityProfile (similarityStefanCoeffA q L0 γ) (-q))
              (y / (2 * Real.sqrt t)))) t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hcongr : (fun τ ↦ similarityStefanTemp q L0 γ y τ) =ᶠ[𝓝 t]
      (fun τ ↦ 2 * Real.sqrt τ *
        similarityProfile (similarityStefanCoeffA q L0 γ) (-q) (y / (2 * Real.sqrt τ))) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact similarityStefanTemp_eq_profile q L0 γ y hτ
  rw [hcongr.hasDerivAt_iff]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h1 : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) (2 * (1 / (2 * Real.sqrt t))) t :=
    hsqrt.const_mul 2
  have hinv : HasDerivAt (fun τ ↦ (2 * Real.sqrt τ)⁻¹)
      (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2) t :=
    h1.inv (by positivity)
  have harg : HasDerivAt (fun τ ↦ y / (2 * Real.sqrt τ))
      (y * (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2)) t :=
    (hinv.const_mul y).congr_deriv (by ring)
  have hprof := (hasDerivAt_similarityProfile (similarityStefanCoeffA q L0 γ) (-q)
    (y / (2 * Real.sqrt t))).comp t harg
  rw [deriv_similarityProfile]
  refine (h1.fun_mul hprof).congr_deriv ?_
  dsimp only [Function.comp_apply]
  field_simp
  ring

/-- Existence of the explicit similarity solution to the variable-latent-heat Stefan problem. -/
theorem theorem_4_1_existence {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    IsStefanSolution q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      (similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0))
      (similarityStefanBoundary (similarityRoot hq hL0 hTm0)) := by
  let γ := similarityRoot hq hL0 hTm0
  have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have hGF : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ := similarityRoot_eq hq hL0 hTm0
  have herf : TauCeti.Real.erf γ ≠ 0 := (TauCeti.Real.erf_pos hγ).ne'
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  have hd : Real.sqrt Real.pi * TauCeti.Real.erf γ ≠ 0 := mul_ne_zero hπ herf
  refine
    { hq := hq
      hS_pos := fun t ht ↦ by
        simp only [similarityStefanBoundary]
        positivity
      hS0 := by simp [similarityStefanBoundary]
      hS_diff := fun t ht ↦
        ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * γ)).differentiableAt
      hTy_diff := fun t ht y _ ↦
        (hasDerivAt_similarityStefanTemp_y q L0 γ y ht).differentiableAt
      hTyy_diff := fun t ht y _ ↦
        (hasDerivAt_similarityStefanTemp_yy q L0 γ y ht).differentiableAt
      hTt_diff := fun y t hdom ↦
        (hasDerivAt_similarityStefanTemp_t q L0 γ y
          ((inMovingDomain_iff _ _ _).mp hdom).1).differentiableAt
      hpde := fun y t hdom ↦ ?_
      hStefan_flux := fun t ht ↦ ?_
      hStefan_temp := fun t ht ↦ ?_
      hFixed_flux := fun t ht ↦ ?_ }
  · have ht : 0 < t := ((inMovingDomain_iff _ _ _).mp hdom).1
    rw [(hasDerivAt_similarityStefanTemp_t q L0 γ y ht).deriv,
      deriv_similarityStefanTemp_yy q L0 γ y ht]
    have hode := similarityProfile_ode (similarityStefanCoeffA q L0 γ) (-q) (y / (2 * Real.sqrt t))
    set ξ := y / (2 * Real.sqrt t)
    set η := similarityProfile (similarityStefanCoeffA q L0 γ) (-q)
    have h1 : (1 / Real.sqrt t) * (η ξ - ξ * deriv η ξ) =
        (1 / (2 * Real.sqrt t)) * (2 * η ξ - 2 * ξ * deriv η ξ) := by ring
    rw [h1]
    congr 1
    linarith
  · have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hSderiv : deriv (similarityStefanBoundary γ) t = γ / Real.sqrt t := by
      have h1 : HasDerivAt (similarityStefanBoundary γ) (γ / Real.sqrt t) t :=
        ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * γ)).congr_deriv (by field_simp)
      exact h1.deriv
    rw [deriv_similarityStefanTemp_y q L0 γ _ ht, hSderiv]
    have harg : similarityStefanBoundary γ t / (2 * Real.sqrt t) = γ := by
      simp only [similarityStefanBoundary]
      field_simp
    rw [harg, deriv_similarityProfile]
    simp only [similarityStefanCoeffA]
    have hcancel : (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) *
        (Real.sqrt Real.pi * TauCeti.Real.erf γ) = q - L0 * γ :=
      div_mul_cancel₀ _ hd
    rw [hcancel]
    have hmul : L0 * Real.sqrt t * (γ / Real.sqrt t) = L0 * γ := by field_simp
    linarith
  · have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [similarityStefanTemp_eq_profile q L0 γ _ ht]
    have harg : similarityStefanBoundary γ t / (2 * Real.sqrt t) = γ := by
      simp only [similarityStefanBoundary]
      field_simp
    rw [harg]
    rw [similarityProfile_def, similarityBasisPhi_def, similarityBasisPsi_def]
    simp only [similarityStefanCoeffA]
    have hexp : Real.exp (-γ ^ 2) * Real.exp (γ ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprof : (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) *
        (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) + -q * γ =
        Tm0 / 2 := by
      have hGF' : q - L0 * γ =
          (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ :=
        hGF
      rw [hGF']
      have halg : (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi *
          TauCeti.Real.erf γ / (Real.sqrt Real.pi * TauCeti.Real.erf γ) =
          (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) := by
        field_simp
      rw [halg]
      calc
        (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) *
            (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) + -q * γ
            = (Tm0 / 2 + L0 * γ ^ 2) * (Real.exp (-γ ^ 2) * Real.exp (γ ^ 2)) +
                ((Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi *
                  TauCeti.Real.erf γ) * γ - q * γ := by ring
        _ = (Tm0 / 2 + L0 * γ ^ 2) * 1 + (q - L0 * γ) * γ - q * γ := by rw [hexp, ← hGF']
        _ = Tm0 / 2 := by ring
    rw [hprof]
    ring
  · rw [deriv_similarityStefanTemp_y q L0 γ 0 ht]
    simp [deriv_similarityProfile]

private lemma wronskian_exp_deriv_zero_sol {η f : ℝ → ℝ} {ξ : ℝ}
    (hη : HasDerivAt η (deriv η ξ) ξ)
    (hη' : HasDerivAt (deriv η) (deriv (deriv η) ξ) ξ)
    (hf : HasDerivAt f (deriv f ξ) ξ)
    (hf' : HasDerivAt (deriv f) (deriv (deriv f) ξ) ξ)
    (hodeη : (1 / 2) * deriv (deriv η) ξ + ξ * deriv η ξ - η ξ = 0)
    (hodef : (1 / 2) * deriv (deriv f) ξ + ξ * deriv f ξ - f ξ = 0) :
    deriv (fun x ↦ (deriv η x * f x - η x * deriv f x) * Real.exp (x ^ 2)) ξ = 0 := by
  have h1 : HasDerivAt (fun x ↦ deriv η x * f x - η x * deriv f x)
      (deriv (deriv η) ξ * f ξ + deriv η ξ * deriv f ξ -
        (deriv η ξ * deriv f ξ + η ξ * deriv (deriv f) ξ)) ξ :=
    (hη'.fun_mul hf).fun_sub (hη.fun_mul hf')
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
  have h2 := (Real.hasDerivAt_exp (ξ ^ 2)).comp ξ hsq
  have hd2 := (h1.fun_mul h2).deriv
  dsimp only [Function.comp] at hd2
  rw [hd2]
  have hη2 : deriv (deriv η) ξ = 2 * η ξ - 2 * ξ * deriv η ξ := by linarith
  have hf2 : deriv (deriv f) ξ = 2 * f ξ - 2 * ξ * deriv f ξ := by linarith
  rw [hη2, hf2]
  ring

private lemma eq_on_Ioo_of_deriv_eq_zero {g : ℝ → ℝ} {b : ℝ}
    (hg_diff : ∀ x ∈ Ioo 0 b, DifferentiableAt ℝ g x)
    (hderiv : ∀ x ∈ Ioo 0 b, deriv g x = 0)
    {ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Ioo 0 b) (hξ : ξ ∈ Ioo 0 b) :
    g ξ = g ξ₀ := by
  have aux : ∀ {u v : ℝ}, u ∈ Ioo 0 b → v ∈ Ioo 0 b → u < v → g v = g u := by
    intro u v hu hv huv
    have hsub_Icc : Icc u v ⊆ Ioo 0 b := fun x hx ↦ ⟨hu.1.trans_le hx.1, hx.2.trans_lt hv.2⟩
    have hsub_Ioo : Ioo u v ⊆ Ioo 0 b := fun x hx ↦ ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g huv
      (fun x hx ↦ (hg_diff x (hsub_Icc hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_diff x (hsub_Ioo hx)).differentiableWithinAt)
    rw [hderiv c (hsub_Ioo hc)] at hslope
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    have hsub : g v - g u = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith
  rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
  · exact (aux hξ hξ₀ hlt).symm
  · rfl
  · exact aux hξ₀ hξ hgt

/-- Uniqueness of the explicit similarity solution within the similarity ansatz. -/
theorem theorem_4_1_uniqueness {q L0 Tm0 γ' : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hγ' : 0 < γ') {η : ℝ → ℝ}
    (hSol : IsStefanSolution q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      (fun y t ↦ 2 * Real.sqrt t * η (y / (2 * Real.sqrt t)))
      (similarityStefanBoundary γ')) :
    γ' = similarityRoot hq hL0 hTm0 ∧
      ∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ' t),
        2 * Real.sqrt t * η (y / (2 * Real.sqrt t)) =
          similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0) y t := by
  let T : ℝ → ℝ → ℝ := fun y t ↦ 2 * Real.sqrt t * η (y / (2 * Real.sqrt t))
  let S : ℝ → ℝ := similarityStefanBoundary γ'
  have hS1 : S 1 = 2 * γ' := by
    simp [S, similarityStefanBoundary, Real.sqrt_one]
  have hη_diff_Icc : ∀ ξ ∈ Icc 0 γ', DifferentiableAt ℝ η ξ := by
    intro ξ hξ
    have hy_mem : 2 * ξ ∈ Icc 0 (S 1) := by
      rw [hS1]
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hT_diff := hSol.hTy_diff 1 zero_lt_one (2 * ξ) hy_mem
    have heq : η = fun w : ℝ ↦ (1 / 2) * T (2 * w) 1 := by
      ext w
      simp only [T, Real.sqrt_one]
      have h2w : 2 * w / (2 * 1) = w := by ring
      rw [h2w]
      ring
    rw [heq]
    have hcomp : DifferentiableAt ℝ (fun w : ℝ ↦ T (2 * w) 1) ξ :=
      hT_diff.comp ξ (differentiable_id.const_mul 2 ξ)
    exact hcomp.const_mul (1 / 2)
  have hTy_at1 : ∀ ξ ∈ Icc 0 γ', deriv (fun z ↦ T z 1) (2 * ξ) = deriv η ξ := by
    intro ξ hξ
    have h1 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) (2 * ξ) :=
      (hasDerivAt_id (2 * ξ)).div_const 2
    have hhalf : (2 * ξ) / 2 = ξ := by ring
    have hη_at : HasDerivAt η (deriv η ξ) ((2 * ξ) / 2) := by
      rw [hhalf]
      exact (hη_diff_Icc ξ hξ).hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ T z 1) (2 * (deriv η ξ * (1 / 2))) (2 * ξ) := by
      simpa [T, Real.sqrt_one] using (hη_at.comp (2 * ξ) h1).const_mul 2
    rw [h2.deriv]
    ring
  have hη'_diff_Ioo : ∀ ξ ∈ Ioo 0 γ', DifferentiableAt ℝ (deriv η) ξ := by
    intro ξ hξ
    have hy_mem : 2 * ξ ∈ Ioo 0 (S 1) := by
      rw [hS1]
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hTyy_diff := hSol.hTyy_diff 1 zero_lt_one (2 * ξ) hy_mem
    have hcongr : (fun z ↦ deriv (fun w ↦ T w 1) z) =ᶠ[𝓝 (2 * ξ)] (fun z ↦ deriv η (z / 2)) := by
      filter_upwards [Ioo_mem_nhds hy_mem.1 hy_mem.2] with z hz
      rw [hS1] at hz
      have hz_mem : z / 2 ∈ Icc 0 γ' := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2z : 2 * (z / 2) = z := by ring
      simpa [h2z] using hTy_at1 (z / 2) hz_mem
    have hhalf_diff : DifferentiableAt ℝ (fun z ↦ deriv η (z / 2)) (2 * ξ) :=
      hTyy_diff.congr_of_eventuallyEq hcongr.symm
    have heq : deriv η = fun w : ℝ ↦ deriv η ((2 * w) / 2) := by
      ext w
      ring_nf
    rw [heq]
    exact hhalf_diff.comp ξ (differentiable_id.const_mul 2 ξ)
  have hTyy_at1 : ∀ ξ ∈ Ioo 0 γ',
      deriv (fun z ↦ deriv (fun w ↦ T w 1) z) (2 * ξ) = (1 / 2) * deriv (deriv η) ξ := by
    intro ξ hξ
    have hy_mem : 2 * ξ ∈ Ioo 0 (S 1) := by
      rw [hS1]
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hcongr : (fun z ↦ deriv (fun w ↦ T w 1) z) =ᶠ[𝓝 (2 * ξ)] (fun z ↦ deriv η (z / 2)) := by
      filter_upwards [Ioo_mem_nhds hy_mem.1 hy_mem.2] with z hz
      rw [hS1] at hz
      have hz_mem : z / 2 ∈ Icc 0 γ' := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2z : 2 * (z / 2) = z := by ring
      simpa [h2z] using hTy_at1 (z / 2) hz_mem
    rw [hcongr.deriv_eq]
    have h1 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) (2 * ξ) :=
      (hasDerivAt_id (2 * ξ)).div_const 2
    have hhalf : (2 * ξ) / 2 = ξ := by ring
    have hη'_at : HasDerivAt (deriv η) (deriv (deriv η) ξ) ((2 * ξ) / 2) := by
      rw [hhalf]
      exact (hη'_diff_Ioo ξ hξ).hasDerivAt
    have h2 := (hη'_at.comp (2 * ξ) h1).congr_deriv (mul_comm _ _)
    exact h2.deriv
  have hTt_at1 : ∀ ξ ∈ Ioo 0 γ',
      deriv (fun τ ↦ T (2 * ξ) τ) 1 = η ξ - ξ * deriv η ξ := by
    intro ξ hξ
    have hsqrt : HasDerivAt Real.sqrt (1 / 2) 1 := by
      simpa [Real.sqrt_one] using Real.hasDerivAt_sqrt one_ne_zero
    have h1 : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) 1 1 :=
      (hsqrt.const_mul 2).congr_deriv (by ring)
    have hinv : HasDerivAt (fun τ ↦ (2 * Real.sqrt τ)⁻¹) (-(1 : ℝ) / 4) 1 :=
      (h1.inv (by norm_num [Real.sqrt_one])).congr_deriv (by norm_num [Real.sqrt_one])
    have harg : HasDerivAt (fun τ ↦ (2 * ξ) / (2 * Real.sqrt τ)) (-(ξ / 2)) 1 :=
      (hinv.const_mul (2 * ξ)).congr_deriv (by ring)
    have hη_at : HasDerivAt η (deriv η ξ) ((2 * ξ) / (2 * Real.sqrt 1)) := by
      simpa [Real.sqrt_one] using (hη_diff_Icc ξ ⟨hξ.1.le, hξ.2.le⟩).hasDerivAt
    have hcomp : HasDerivAt (fun τ ↦ η ((2 * ξ) / (2 * Real.sqrt τ)))
        (deriv η ξ * (-(ξ / 2))) 1 :=
      hη_at.comp 1 harg
    have hprod := h1.fun_mul hcomp
    simp only [T, Real.sqrt_one] at hprod ⊢
    rw [hprod.deriv]
    norm_num
    ring
  have hode : ∀ ξ ∈ Ioo 0 γ', (1 / 2) * deriv (deriv η) ξ + ξ * deriv η ξ - η ξ = 0 := by
    intro ξ hξ
    have hdom : InMovingDomain S (2 * ξ) 1 := by
      rw [inMovingDomain_iff]
      refine ⟨zero_lt_one, by linarith [hξ.1], ?_⟩
      rw [hS1]
      linarith [hξ.2]
    have hp := hSol.hpde (2 * ξ) 1 hdom
    rw [hTt_at1 ξ hξ, hTyy_at1 ξ hξ] at hp
    linarith
  let ξ₀ : ℝ := γ' / 2
  have hξ₀ : ξ₀ ∈ Ioo 0 γ' := ⟨half_pos hγ', half_lt_self hγ'⟩
  have hφ : Differentiable ℝ similarityBasisPhi :=
    fun x ↦ (hasDerivAt_similarityBasisPhi x).differentiableAt
  have hφ' : Differentiable ℝ (deriv similarityBasisPhi) :=
    fun x ↦ (hasDerivAt_deriv_similarityBasisPhi x).differentiableAt
  have hψ : Differentiable ℝ similarityBasisPsi := differentiable_id
  have hψ_deriv : ∀ x : ℝ, deriv similarityBasisPsi x = 1 :=
    fun x ↦ (hasDerivAt_id x).deriv
  have hψ' : Differentiable ℝ (deriv similarityBasisPsi) := by
    have heq : deriv similarityBasisPsi = fun _ : ℝ ↦ (1 : ℝ) := funext hψ_deriv
    rw [heq]
    exact differentiable_const 1
  have hexp_diff : Differentiable ℝ (fun x : ℝ ↦ Real.exp (x ^ 2)) :=
    Real.differentiable_exp.comp (differentiable_pow 2)
  let g₁ : ℝ → ℝ := fun x ↦
    (deriv η x * similarityBasisPhi x - η x * deriv similarityBasisPhi x) * Real.exp (x ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦
    (deriv η x * similarityBasisPsi x - η x * deriv similarityBasisPsi x) * Real.exp (x ^ 2)
  have hg₁_diff : ∀ x ∈ Ioo 0 γ', DifferentiableAt ℝ g₁ x := fun x hx ↦
    ((((hη'_diff_Ioo x hx).mul (hφ x)).sub
      ((hη_diff_Icc x ⟨hx.1.le, hx.2.le⟩).mul (hφ' x))).mul (hexp_diff x))
  have hg₂_diff : ∀ x ∈ Ioo 0 γ', DifferentiableAt ℝ g₂ x := fun x hx ↦
    ((((hη'_diff_Ioo x hx).mul (hψ x)).sub
      ((hη_diff_Icc x ⟨hx.1.le, hx.2.le⟩).mul (hψ' x))).mul (hexp_diff x))
  have hg₁_const : ∀ ξ ∈ Ioo 0 γ', g₁ ξ = g₁ ξ₀ := fun ξ hξ ↦
    eq_on_Ioo_of_deriv_eq_zero hg₁_diff
      (fun x hx ↦ wronskian_exp_deriv_zero_sol
        (hη_diff_Icc x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
        (hη'_diff_Ioo x hx).hasDerivAt
        (hφ x).hasDerivAt (hφ' x).hasDerivAt
        (hode x hx) (similarityBasisPhi_ode x)) hξ₀ hξ
  have hg₂_const : ∀ ξ ∈ Ioo 0 γ', g₂ ξ = g₂ ξ₀ := fun ξ hξ ↦
    eq_on_Ioo_of_deriv_eq_zero hg₂_diff
      (fun x hx ↦ wronskian_exp_deriv_zero_sol
        (hη_diff_Icc x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
        (hη'_diff_Ioo x hx).hasDerivAt
        (hψ x).hasDerivAt (hψ' x).hasDerivAt
        (hode x hx) (similarityBasisPsi_ode x)) hξ₀ hξ
  let A₀ : ℝ := -g₂ ξ₀
  let B₀ : ℝ := g₁ ξ₀
  have hη_Ioo : ∀ ξ ∈ Ioo 0 γ', η ξ = similarityProfile A₀ B₀ ξ := by
    intro ξ hξ
    have h1 := hg₁_const ξ hξ
    have h2 := hg₂_const ξ hξ
    have hexp_mul : Real.exp (-ξ ^ 2) * Real.exp (ξ ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hcomb : similarityBasisPhi ξ * g₂ ξ - similarityBasisPsi ξ * g₁ ξ =
        similarityBasisPhi ξ * (-A₀) - similarityBasisPsi ξ * B₀ := by
      rw [h1, h2]
      dsimp [A₀, B₀]
      ring
    dsimp [g₁, g₂] at hcomb
    rw [deriv_similarityBasisPhi, hψ_deriv ξ, similarityBasisPhi_def,
      similarityBasisPsi_def] at hcomb
    have hcomb' : -η ξ * (Real.exp (-ξ ^ 2) * Real.exp (ξ ^ 2)) =
        -(A₀ * (Real.exp (-ξ ^ 2) + Real.sqrt Real.pi * ξ * TauCeti.Real.erf ξ) + B₀ * ξ) := by
      linear_combination hcomb
    rw [hexp_mul] at hcomb'
    rw [similarityProfile_def, similarityBasisPhi_def, similarityBasisPsi_def]
    linarith
  have hη_on : ∀ ξ ∈ Icc 0 γ', η ξ = similarityProfile A₀ B₀ ξ := by
    intro ξ hξ
    rcases eq_or_lt_of_le hξ.1 with rfl | hpos
    · have ht1 : Tendsto η (𝓝[>] 0) (𝓝 (η 0)) :=
        (hη_diff_Icc 0 hξ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (similarityProfile A₀ B₀) (𝓝[>] 0)
          (𝓝 (similarityProfile A₀ B₀ 0)) :=
        (hasDerivAt_similarityProfile A₀ B₀ 0).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hev : η =ᶠ[𝓝[>] 0] similarityProfile A₀ B₀ := by
        filter_upwards [Ioo_mem_nhdsGT hγ'] with x hx
        exact hη_Ioo x hx
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    · rcases eq_or_lt_of_le hξ.2 with hξ_eq | hlt
      · rw [hξ_eq]
        have ht1 : Tendsto η (𝓝[<] γ') (𝓝 (η γ')) :=
          (hη_diff_Icc γ' ⟨hγ'.le, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (similarityProfile A₀ B₀) (𝓝[<] γ')
            (𝓝 (similarityProfile A₀ B₀ γ')) :=
          (hasDerivAt_similarityProfile A₀ B₀ γ').continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have hev : η =ᶠ[𝓝[<] γ'] similarityProfile A₀ B₀ := by
          filter_upwards [Ioo_mem_nhdsLT hγ'] with x hx
          exact hη_Ioo x hx
        exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
      · exact hη_Ioo ξ ⟨hpos, hlt⟩
  have hderiv_Icc : ∀ ξ ∈ Icc 0 γ', deriv η ξ = deriv (similarityProfile A₀ B₀) ξ := by
    intro ξ hξ
    have h1 : HasDerivWithinAt η (deriv η ξ) (Icc 0 γ') ξ :=
      (hη_diff_Icc ξ hξ).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt η (deriv (similarityProfile A₀ B₀) ξ) (Icc 0 γ') ξ := by
      have hp : HasDerivWithinAt (similarityProfile A₀ B₀)
          (deriv (similarityProfile A₀ B₀) ξ) (Icc 0 γ') ξ := by
        rw [deriv_similarityProfile]
        exact (hasDerivAt_similarityProfile A₀ B₀ ξ).hasDerivWithinAt
      exact hp.congr (fun x hx ↦ hη_on x hx) (hη_on ξ hξ)
    exact (uniqueDiffOn_Icc hγ' ξ hξ).eq_deriv (Icc 0 γ') h1 h2
  have hB : B₀ = -q := by
    have hf0 := hSol.hFixed_flux 1 zero_lt_one
    rw [show (0 : ℝ) = 2 * 0 by ring, hTy_at1 0 ⟨le_rfl, hγ'.le⟩,
      hderiv_Icc 0 ⟨le_rfl, hγ'.le⟩, deriv_similarityProfile_zero] at hf0
    exact hf0
  have hderiv_γ' : deriv η γ' = deriv (similarityProfile A₀ B₀) γ' :=
    hderiv_Icc γ' ⟨hγ'.le, le_rfl⟩
  have hSderiv1 : deriv (similarityStefanBoundary γ') 1 = γ' := by
    have h1 : HasDerivAt (similarityStefanBoundary γ') γ' 1 :=
      ((Real.hasDerivAt_sqrt one_ne_zero).const_mul (2 * γ')).congr_deriv
        (by simp only [Real.sqrt_one]; ring)
    exact h1.deriv
  have hA : A₀ = similarityStefanCoeffA q L0 γ' := by
    have hsf := hSol.hStefan_flux 1 zero_lt_one
    change -deriv (fun z ↦ T z 1) (S 1) =
      L0 * Real.sqrt 1 * deriv (similarityStefanBoundary γ') 1 at hsf
    rw [hS1, hTy_at1 γ' ⟨hγ'.le, le_rfl⟩, hSderiv1] at hsf
    simp only [Real.sqrt_one] at hsf
    rw [hderiv_γ', deriv_similarityProfile, hB] at hsf
    have herf : TauCeti.Real.erf γ' ≠ 0 := (TauCeti.Real.erf_pos hγ').ne'
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    have hd : Real.sqrt Real.pi * TauCeti.Real.erf γ' ≠ 0 := mul_ne_zero hπ herf
    simp only [similarityStefanCoeffA]
    rw [eq_div_iff hd]
    linarith
  have hGF : transcendentalG q L0 γ' = transcendentalF L0 Tm0 γ' := by
    have hst := hSol.hStefan_temp 1 zero_lt_one
    simp only [similarityStefanBoundary, Real.sqrt_one] at hst
    have hhalf : 2 * γ' * 1 / (2 * 1) = γ' := by ring
    rw [hhalf, hη_on γ' ⟨hγ'.le, le_rfl⟩, hA, hB] at hst
    rw [similarityProfile_def, similarityBasisPhi_def, similarityBasisPsi_def] at hst
    simp only [similarityStefanCoeffA] at hst
    have hst' : 2 * ((q - L0 * γ') / (Real.sqrt Real.pi * TauCeti.Real.erf γ') *
        (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') + -q * γ') =
        Tm0 := by
      linarith
    have herf : TauCeti.Real.erf γ' ≠ 0 := (TauCeti.Real.erf_pos hγ').ne'
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    have hd : Real.sqrt Real.pi * TauCeti.Real.erf γ' ≠ 0 := mul_ne_zero hπ herf
    have hexp : Real.exp (-γ' ^ 2) * Real.exp (γ' ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := congrArg (fun z ↦ z * (Real.sqrt Real.pi * TauCeti.Real.erf γ')) hst'
    have hdiv : (q - L0 * γ') / (Real.sqrt Real.pi * TauCeti.Real.erf γ') *
        (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') *
        (Real.sqrt Real.pi * TauCeti.Real.erf γ') =
        (q - L0 * γ') * (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') := by
      field_simp
    have hmul2 : 2 * ((q - L0 * γ') / (Real.sqrt Real.pi * TauCeti.Real.erf γ') *
        (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') + -q * γ') *
        (Real.sqrt Real.pi * TauCeti.Real.erf γ') =
        2 * ((q - L0 * γ') * (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ')) +
          2 * (-q * γ') * (Real.sqrt Real.pi * TauCeti.Real.erf γ') := by
      linear_combination 2 * hdiv
    rw [hmul2] at hmul
    have hmul3 := congrArg (fun z ↦ z * Real.exp (γ' ^ 2)) hmul
    rw [transcendentalG_def, transcendentalF_def]
    have halg : (2 * ((q - L0 * γ') *
        (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ')) +
        2 * (-q * γ') * (Real.sqrt Real.pi * TauCeti.Real.erf γ')) * Real.exp (γ' ^ 2) =
        2 * (q - L0 * γ') * (Real.exp (-γ' ^ 2) * Real.exp (γ' ^ 2)) -
          2 * L0 * γ' ^ 2 * Real.exp (γ' ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ' := by
      ring
    rw [halg, hexp] at hmul3
    linarith
  have hγ_eq : γ' = similarityRoot hq hL0 hTm0 := similarityRoot_unique hq hL0 hTm0 hγ' hGF
  refine ⟨hγ_eq, ?_⟩
  intro t ht y hy
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hξ_mem : y / (2 * Real.sqrt t) ∈ Icc 0 γ' := by
    refine ⟨div_nonneg hy.1 (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hy2 : y ≤ 2 * γ' * Real.sqrt t := hy.2
    linarith
  rw [similarityStefanTemp_eq_profile q L0 (similarityRoot hq hL0 hTm0) y ht,
    hη_on _ hξ_mem, hA, hB, ← hγ_eq]

/-- Combined existence of the explicit similarity solution and uniqueness within the similarity
ansatz `T(y, t) = 2 * √t * η(y / (2 * √t))`, `S(t) = 2 * γ' * √t` (`γ' > 0`). -/
theorem theorem_4_1 {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    IsStefanSolution q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      (similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0))
      (similarityStefanBoundary (similarityRoot hq hL0 hTm0)) ∧
      ∀ {γ' : ℝ} {η : ℝ → ℝ}, 0 < γ' →
        IsStefanSolution q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
          (fun y t ↦ 2 * Real.sqrt t * η (y / (2 * Real.sqrt t)))
          (similarityStefanBoundary γ') →
        γ' = similarityRoot hq hL0 hTm0 ∧
          ∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ' t),
            2 * Real.sqrt t * η (y / (2 * Real.sqrt t)) =
              similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0) y t :=
  ⟨theorem_4_1_existence hq hL0 hTm0,
    fun hγ' hSol ↦ theorem_4_1_uniqueness hq hL0 hTm0 hγ' hSol⟩

/-- Physical inequality satisfied by the similarity root `γ`. -/
theorem corollary_4_2 {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    L0 * similarityRoot hq hL0 hTm0 +
      Real.sqrt Real.pi * (Tm0 / 2) * TauCeti.Real.erf (similarityRoot hq hL0 hTm0) < q := by
  set γ := similarityRoot hq hL0 hTm0
  have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have hGF : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ := similarityRoot_eq hq hL0 hTm0
  rw [transcendentalG_def, transcendentalF_def] at hGF
  have hexp : 1 < Real.exp (γ ^ 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have herf : 0 < TauCeti.Real.erf γ := TauCeti.Real.erf_pos hγ
  have hπ : 0 < Real.sqrt Real.pi := by positivity
  have hfac : Tm0 / 2 < (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) := by
    nlinarith [show 0 < L0 * γ ^ 2 by positivity]
  have hprod : (Tm0 / 2) * (Real.sqrt Real.pi * TauCeti.Real.erf γ) <
      (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ := by
    have h := mul_lt_mul_of_pos_right hfac (mul_pos hπ herf)
    linarith
  linarith

/-- Fixed-face temperature `T(0, t)` at `y = 0`. -/
theorem remark_4_4_fixedFaceTemp (q L0 γ t : ℝ) :
    similarityStefanTemp q L0 γ 0 t =
      2 * (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) * Real.sqrt t := by
  simp [similarityStefanTemp, similarityStefanCoeffA]
  ring

/-! ### Explicit Hopf-Cole potential `Θ(y, t)` and parametric evolution formulas -/

/-- Cumulative interface function `C(t) = γ * (L0 - Tm0) * t` for the similarity solution. -/
theorem stefanCumulativeC_similarity_eq (L0 Tm0 γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stefanCumulativeC (fun τ ↦ L0 * Real.sqrt τ) (fun τ ↦ Tm0 * Real.sqrt τ)
      (similarityStefanBoundary γ) t = γ * (L0 - Tm0) * t := by
  rw [stefanCumulativeC_def]
  have h0 : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  refine (intervalIntegral.integral_congr_ae (g := fun _ : ℝ ↦ γ * (L0 - Tm0)) ?_).trans ?_
  · filter_upwards [h0] with τ _ hτ_mem
    rw [uIoc_of_le ht] at hτ_mem
    have hpos : 0 < τ := hτ_mem.1
    have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hSderiv : deriv (similarityStefanBoundary γ) τ = γ / Real.sqrt τ := by
      have h1 : HasDerivAt (similarityStefanBoundary γ) (γ / Real.sqrt τ) τ :=
        ((Real.hasDerivAt_sqrt hpos.ne').const_mul (2 * γ)).congr_deriv (by field_simp)
      exact h1.deriv
    rw [hSderiv]
    field_simp
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring

private def similarityAntideriv (q L0 γ u t : ℝ) : ℝ :=
  -2 * q * (u ^ 2 / (4 * t) - γ ^ 2) * t +
    2 * similarityStefanCoeffA q L0 γ *
      ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf (u / (2 * Real.sqrt t)) +
        Real.sqrt Real.pi * ((u ^ 2 / (4 * t)) * TauCeti.Real.erf (u / (2 * Real.sqrt t))) +
        (u / (2 * Real.sqrt t)) * Real.exp (-(u ^ 2 / (4 * t)))) * t

private lemma hasDerivAt_similarityAntideriv (q L0 γ u : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z ↦ similarityAntideriv q L0 γ z t) (similarityStefanTemp q L0 γ u t) u := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  set ξ : ℝ → ℝ := fun z ↦ z / (2 * Real.sqrt t)
  have hξ : ∀ z, HasDerivAt ξ (1 / (2 * Real.sqrt t)) z := fun z ↦ by
    simpa [ξ, div_eq_mul_inv] using (hasDerivAt_id z).mul_const (2 * Real.sqrt t)⁻¹
  have herf_z : HasDerivAt (fun z ↦ TauCeti.Real.erf (ξ z))
      ((2 / Real.sqrt Real.pi * Real.exp (-(ξ u ^ 2))) * (1 / (2 * Real.sqrt t))) u :=
    (TauCeti.Real.hasDerivAt_erf (ξ u)).comp u (hξ u)
  have hξ2 : HasDerivAt (fun z ↦ ξ z ^ 2) (2 * ξ u * (1 / (2 * Real.sqrt t))) u :=
    ((hasDerivAt_pow 2 (ξ u)).comp u (hξ u)).congr_deriv (by ring)
  have hexp_z := (Real.hasDerivAt_exp (-(ξ u ^ 2))).comp u hξ2.fun_neg
  have hP : HasDerivAt (fun z ↦
      (Real.sqrt Real.pi / 2) * TauCeti.Real.erf (ξ z) +
        Real.sqrt Real.pi * (ξ z ^ 2 * TauCeti.Real.erf (ξ z)) +
        ξ z * Real.exp (-(ξ z ^ 2)))
      ((Real.sqrt Real.pi / 2) *
          ((2 / Real.sqrt Real.pi * Real.exp (-(ξ u ^ 2))) * (1 / (2 * Real.sqrt t))) +
        Real.sqrt Real.pi *
          ((2 * ξ u * (1 / (2 * Real.sqrt t))) * TauCeti.Real.erf (ξ u) +
            ξ u ^ 2 * ((2 / Real.sqrt Real.pi * Real.exp (-(ξ u ^ 2))) * (1 / (2 * Real.sqrt t)))) +
        ((1 / (2 * Real.sqrt t)) * Real.exp (-(ξ u ^ 2)) +
          ξ u * (Real.exp (-(ξ u ^ 2)) * (-(2 * ξ u * (1 / (2 * Real.sqrt t))))))) u :=
    ((herf_z.const_mul (Real.sqrt Real.pi / 2)).fun_add
      ((hξ2.fun_mul herf_z).const_mul (Real.sqrt Real.pi))).fun_add
      ((hξ u).fun_mul hexp_z)
  have hq_part : HasDerivAt (fun z : ℝ ↦ -2 * q * (z ^ 2 / (4 * t) - γ ^ 2) * t)
      (-2 * q * (2 * u / (4 * t)) * t) u := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / (4 * t) - γ ^ 2) (2 * u / (4 * t)) u := by
      simpa using ((hasDerivAt_pow 2 u).div_const (4 * t)).sub_const (γ ^ 2)
    simpa [mul_assoc] using (h1.const_mul (-2 * q)).mul_const t
  have hcongr : (fun z ↦ similarityAntideriv q L0 γ z t) =
      fun z ↦ -2 * q * (z ^ 2 / (4 * t) - γ ^ 2) * t +
        2 * similarityStefanCoeffA q L0 γ *
          ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf (ξ z) +
            Real.sqrt Real.pi * (ξ z ^ 2 * TauCeti.Real.erf (ξ z)) +
            ξ z * Real.exp (-(ξ z ^ 2))) * t := by
    ext z
    simp only [similarityAntideriv, ξ]
    have hdiv : (z / (2 * Real.sqrt t)) ^ 2 = z ^ 2 / (4 * t) := by
      rw [div_pow]
      have hden : (2 * Real.sqrt t) ^ 2 = 4 * t := by
        calc
          (2 * Real.sqrt t) ^ 2 = 4 * Real.sqrt t ^ 2 := by ring
          _ = 4 * t := by rw [hsq]
      rw [hden]
    rw [hdiv]
  rw [hcongr]
  refine (hq_part.fun_add
    ((hP.const_mul (2 * similarityStefanCoeffA q L0 γ)).mul_const t)).congr_deriv ?_
  simp only [similarityStefanTemp, ξ]
  have hdiv : (u / (2 * Real.sqrt t)) ^ 2 = u ^ 2 / (4 * t) := by
    rw [div_pow]
    have hden : (2 * Real.sqrt t) ^ 2 = 4 * t := by
      calc
        (2 * Real.sqrt t) ^ 2 = 4 * Real.sqrt t ^ 2 := by ring
        _ = 4 * t := by rw [hsq]
    rw [hden]
  rw [hdiv]
  set A := similarityStefanCoeffA q L0 γ
  set E := Real.exp (-(u ^ 2 / (4 * t)))
  set R := TauCeti.Real.erf (u / (2 * Real.sqrt t))
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp
  have hsq3 : Real.sqrt t ^ 3 = t * Real.sqrt t := by
    calc
      Real.sqrt t ^ 3 = Real.sqrt t ^ 2 * Real.sqrt t := by ring
      _ = t * Real.sqrt t := by rw [hsq]
  simp only [hsq3]
  linear_combination 4 * u ^ 2 * A * E * hsq

/-- Explicit integral `∫_{S(t)}^y T(u, t) du` for the similarity temperature field (`t > 0`). -/
theorem integral_similarityStefanTemp_eq (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ u in similarityStefanBoundary γ t..y, similarityStefanTemp q L0 γ u t =
      -2 * q * (y ^ 2 / (4 * t) - γ ^ 2) * t +
        2 * similarityStefanCoeffA q L0 γ *
          ((Real.sqrt Real.pi / 2) *
              (TauCeti.Real.erf (y / (2 * Real.sqrt t)) - TauCeti.Real.erf γ) +
            Real.sqrt Real.pi *
              ((y ^ 2 / (4 * t)) * TauCeti.Real.erf (y / (2 * Real.sqrt t)) -
                γ ^ 2 * TauCeti.Real.erf γ) +
            (y / (2 * Real.sqrt t)) * Real.exp (-(y ^ 2 / (4 * t))) -
            γ * Real.exp (-γ ^ 2)) * t := by
  have hint : IntervalIntegrable (fun u ↦ similarityStefanTemp q L0 γ u t) volume
      (similarityStefanBoundary γ t) y :=
    (Continuous.intervalIntegrable
      (by
        refine Continuous.sub ?_ (continuous_const.mul continuous_id)
        refine continuous_const.mul (Continuous.add ?_ ?_)
        · refine continuous_const.mul (Real.continuous_exp.comp ?_)
          fun_prop
        · refine (continuous_const.mul continuous_id).mul (TauCeti.Real.continuous_erf.comp ?_)
          fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_similarityAntideriv q L0 γ u ht) hint]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [similarityAntideriv, similarityStefanBoundary]
  have h1 : 2 * γ * Real.sqrt t / (2 * Real.sqrt t) = γ := by field_simp
  have h2 : (2 * γ * Real.sqrt t) ^ 2 / (4 * t) = γ ^ 2 := by
    calc
      (2 * γ * Real.sqrt t) ^ 2 / (4 * t) = (4 * γ ^ 2 * Real.sqrt t ^ 2) / (4 * t) := by ring
      _ = (4 * γ ^ 2 * t) / (4 * t) := by rw [hsq]
      _ = γ ^ 2 := by field_simp
  rw [h1, h2]
  ring

/-- Explicit Hopf-Cole potential `Θ(y, t) = C(t) - ∫_{S(t)}^y T(u, t) du` for the similarity
solution. -/
def similarityTheta (q L0 Tm0 γ y t : ℝ) : ℝ :=
  γ * (L0 - Tm0) * t + 2 * q * (y ^ 2 / (4 * t) - γ ^ 2) * t -
    2 * similarityStefanCoeffA q L0 γ *
      ((Real.sqrt Real.pi / 2) * (TauCeti.Real.erf (y / (2 * Real.sqrt t)) - TauCeti.Real.erf γ) +
        Real.sqrt Real.pi *
          ((y ^ 2 / (4 * t)) * TauCeti.Real.erf (y / (2 * Real.sqrt t)) -
            γ ^ 2 * TauCeti.Real.erf γ) +
        (y / (2 * Real.sqrt t)) * Real.exp (-(y ^ 2 / (4 * t))) -
        γ * Real.exp (-γ ^ 2)) * t

theorem similarityTheta_def (q L0 Tm0 γ y t : ℝ) :
    similarityTheta q L0 Tm0 γ y t =
      γ * (L0 - Tm0) * t + 2 * q * (y ^ 2 / (4 * t) - γ ^ 2) * t -
        2 * similarityStefanCoeffA q L0 γ *
          ((Real.sqrt Real.pi / 2) *
              (TauCeti.Real.erf (y / (2 * Real.sqrt t)) - TauCeti.Real.erf γ) +
            Real.sqrt Real.pi *
              ((y ^ 2 / (4 * t)) * TauCeti.Real.erf (y / (2 * Real.sqrt t)) -
                γ ^ 2 * TauCeti.Real.erf γ) +
            (y / (2 * Real.sqrt t)) * Real.exp (-(y ^ 2 / (4 * t))) -
            γ * Real.exp (-γ ^ 2)) * t := rfl

/-- Verification that `hopfColePotential` evaluates to `similarityTheta` for `t > 0`. -/
theorem hopfColePotential_similarity_eq (q L0 Tm0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    hopfColePotential (fun τ ↦ γ * (L0 - Tm0) * τ) (similarityStefanTemp q L0 γ)
      (similarityStefanBoundary γ) y t =
      similarityTheta q L0 Tm0 γ y t := by
  rw [hopfColePotential_def, integral_similarityStefanTemp_eq q L0 γ y ht]
  simp only [similarityTheta]
  ring

@[simp]
theorem similarityTheta_self (q L0 Tm0 γ : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityTheta q L0 Tm0 γ (similarityStefanBoundary γ t) t = γ * (L0 - Tm0) * t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [similarityTheta, similarityStefanBoundary]
  have h1 : 2 * γ * Real.sqrt t / (2 * Real.sqrt t) = γ := by field_simp
  have h2 : (2 * γ * Real.sqrt t) ^ 2 / (4 * t) = γ ^ 2 := by
    calc
      (2 * γ * Real.sqrt t) ^ 2 / (4 * t) = (4 * γ ^ 2 * Real.sqrt t ^ 2) / (4 * t) := by ring
      _ = (4 * γ ^ 2 * t) / (4 * t) := by rw [hsq]
      _ = γ ^ 2 := by field_simp
  rw [h1, h2]
  ring

/-- At `y = 0`, `Θ(0, t) = q * t` whenever `γ > 0` solves `G(γ) = F(γ)`. -/
theorem similarityTheta_zero_eq {q L0 Tm0 γ : ℝ} (hγ : 0 < γ)
    (heq : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ) (t : ℝ) :
    similarityTheta q L0 Tm0 γ 0 t = q * t := by
  have herf : TauCeti.Real.erf γ ≠ 0 := (TauCeti.Real.erf_pos hγ).ne'
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  have hd : Real.sqrt Real.pi * TauCeti.Real.erf γ ≠ 0 := mul_ne_zero hπ herf
  have hexp : Real.exp (-γ ^ 2) * Real.exp (γ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hA_erf : similarityStefanCoeffA q L0 γ * (Real.sqrt Real.pi * TauCeti.Real.erf γ) =
      q - L0 * γ :=
    div_mul_cancel₀ _ hd
  have hA_phi : similarityStefanCoeffA q L0 γ *
      (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) =
      Tm0 / 2 + q * γ := by
    simp only [similarityStefanCoeffA]
    rw [transcendentalG_def, transcendentalF_def] at heq
    rw [heq]
    have halg : (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi *
        TauCeti.Real.erf γ / (Real.sqrt Real.pi * TauCeti.Real.erf γ) =
        (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) := by
      field_simp
    rw [halg]
    calc
      (Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) *
          (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ)
          = (Tm0 / 2 + L0 * γ ^ 2) * (Real.exp (-γ ^ 2) * Real.exp (γ ^ 2)) +
              ((Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi *
                TauCeti.Real.erf γ) * γ := by ring
      _ = (Tm0 / 2 + L0 * γ ^ 2) * 1 + (q - L0 * γ) * γ := by rw [hexp, ← heq]
      _ = Tm0 / 2 + q * γ := by ring
  simp only [similarityTheta, zero_pow (by decide : 2 ≠ 0), zero_div, TauCeti.Real.erf_zero,
    zero_mul, zero_sub]
  have hcomb : γ * (L0 - Tm0) + 2 * q * (-γ ^ 2) -
      2 * (similarityStefanCoeffA q L0 γ *
        ((Real.sqrt Real.pi / 2) * -TauCeti.Real.erf γ +
          Real.sqrt Real.pi * -(γ ^ 2 * TauCeti.Real.erf γ) - γ * Real.exp (-γ ^ 2))) = q := by
    have hsplit : similarityStefanCoeffA q L0 γ *
        ((Real.sqrt Real.pi / 2) * -TauCeti.Real.erf γ +
          Real.sqrt Real.pi * -(γ ^ 2 * TauCeti.Real.erf γ) - γ * Real.exp (-γ ^ 2)) =
        -(1 / 2) * (similarityStefanCoeffA q L0 γ * (Real.sqrt Real.pi * TauCeti.Real.erf γ)) -
          γ * (similarityStefanCoeffA q L0 γ *
            (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ)) := by ring
    rw [hsplit, hA_erf, hA_phi]
    ring
  linear_combination t * hcomb

/-- Positivity of `Θ(y, t)` on `0 ≤ y ≤ S(t)` when `0 ≤ Tm0 < L0` and `t > 0`. -/
theorem similarityTheta_pos {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0)
    (hLT : Tm0 < L0) {t y : ℝ} (ht : 0 < t)
    (hy : y ∈ Icc 0 (similarityStefanBoundary (similarityRoot hq hL0 hTm0) t)) :
    0 < similarityTheta q L0 Tm0 (similarityRoot hq hL0 hTm0) y t := by
  set γ := similarityRoot hq hL0 hTm0
  have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have hγ_lt : γ < q / L0 := similarityRoot_lt hq hL0 hTm0
  have hSol := theorem_4_1_existence hq hL0 hTm0
  rw [← hopfColePotential_similarity_eq q L0 Tm0 γ y ht, hopfColePotential_def,
    intervalIntegral.integral_symm, sub_neg_eq_add]
  have hC : 0 < γ * (L0 - Tm0) * t := by
    have : 0 < L0 - Tm0 := by linarith
    positivity
  have hA_pos : 0 < similarityStefanCoeffA q L0 γ := by
    simp only [similarityStefanCoeffA]
    have hnum : 0 < q - L0 * γ := by
      have := (lt_div_iff₀ hL0).mp hγ_lt
      linarith
    have herf : 0 < TauCeti.Real.erf γ := TauCeti.Real.erf_pos hγ
    have hπ : 0 < Real.sqrt Real.pi := by positivity
    positivity
  have hT_anti : AntitoneOn (fun u ↦ similarityStefanTemp q L0 γ u t)
      (Icc 0 (similarityStefanBoundary γ t)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (similarityStefanBoundary γ t)) ?_ ?_ ?_
    · exact fun u _ ↦
        (hasDerivAt_similarityStefanTemp_y q L0 γ u ht).continuousAt.continuousWithinAt
    · exact fun u _ ↦
        (hasDerivAt_similarityStefanTemp_y q L0 γ u ht).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [deriv_similarityStefanTemp_y q L0 γ u ht, deriv_similarityProfile]
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hξ_le : u / (2 * Real.sqrt t) ≤ γ := by
        rw [div_le_iff₀ (by positivity)]
        have hu2 : u ≤ 2 * γ * Real.sqrt t := hu.2.le
        linarith
      have herf_le : TauCeti.Real.erf (u / (2 * Real.sqrt t)) ≤ TauCeti.Real.erf γ :=
        TauCeti.Real.strictMono_erf.monotone hξ_le
      have hπ : 0 < Real.sqrt Real.pi := by positivity
      have hπ_ne : Real.sqrt Real.pi ≠ 0 := by positivity
      have herf : TauCeti.Real.erf γ ≠ 0 := (TauCeti.Real.erf_pos hγ).ne'
      have hd : Real.sqrt Real.pi * TauCeti.Real.erf γ ≠ 0 := mul_ne_zero hπ_ne herf
      have hbound : similarityStefanCoeffA q L0 γ *
          (Real.sqrt Real.pi * TauCeti.Real.erf (u / (2 * Real.sqrt t))) ≤
          similarityStefanCoeffA q L0 γ * (Real.sqrt Real.pi * TauCeti.Real.erf γ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herf_le hπ.le) hA_pos.le
      have hcancel : similarityStefanCoeffA q L0 γ * (Real.sqrt Real.pi * TauCeti.Real.erf γ) =
          q - L0 * γ :=
        div_mul_cancel₀ _ hd
      linarith [show 0 < L0 * γ by positivity]
  have hint_nonneg : 0 ≤ ∫ u in y..similarityStefanBoundary γ t,
      similarityStefanTemp q L0 γ u t := by
    refine intervalIntegral.integral_nonneg hy.2 fun u hu ↦ ?_
    have hu_mem : u ∈ Icc 0 (similarityStefanBoundary γ t) := ⟨hy.1.trans hu.1, hu.2⟩
    have hge : similarityStefanTemp q L0 γ (similarityStefanBoundary γ t) t ≤
        similarityStefanTemp q L0 γ u t :=
      hT_anti hu_mem ⟨(hSol.hS_pos t ht).le, le_rfl⟩ hu.2
    have hS_val : similarityStefanTemp q L0 γ (similarityStefanBoundary γ t) t =
        Tm0 * Real.sqrt t := hSol.hStefan_temp t ht
    rw [hS_val] at hge
    exact le_trans (by positivity) hge
  linarith

/-! ### `C^3` smoothness of the similarity fields on `t > 0` -/

private lemma contDiffOn_sqrt_Ioi : ContDiffOn ℝ 3 Real.sqrt (Ioi (0 : ℝ)) := by
  have heq : Real.sqrt = fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) := by
    ext t
    exact Real.sqrt_eq_rpow t
  rw [heq]
  intro t ht
  exact (Real.contDiffAt_rpow_const (Or.inl ht.ne')).contDiffWithinAt

private lemma contDiff_erf_three : ContDiff ℝ 3 TauCeti.Real.erf := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨TauCeti.Real.differentiable_erf, by simp, ?_⟩
  rw [TauCeti.Real.deriv_erf]
  exact contDiff_const.mul ((contDiff_id.pow 2).neg.exp)

private lemma contDiffOn_sqrt_snd :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.sqrt p.2) {p : ℝ × ℝ | 0 < p.2} :=
  contDiffOn_sqrt_Ioi.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp)

private lemma contDiffOn_similarityArg :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1 / (2 * Real.sqrt p.2)) {p : ℝ × ℝ | 0 < p.2} :=
  contDiff_fst.contDiffOn.div (contDiffOn_const.mul contDiffOn_sqrt_snd) fun _ hp ↦ by
    have : 0 < Real.sqrt _ := Real.sqrt_pos.mpr hp
    positivity

private lemma contDiffOn_similarityQuad :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (4 * p.2)) {p : ℝ × ℝ | 0 < p.2} :=
  (contDiff_fst.contDiffOn.pow 2).div (contDiffOn_const.mul contDiff_snd.contDiffOn)
    fun _ (hp : 0 < _) ↦ by positivity

private lemma contDiffOn_erf_similarity :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ TauCeti.Real.erf (p.1 / (2 * Real.sqrt p.2)))
      {p : ℝ × ℝ | 0 < p.2} :=
  contDiff_erf_three.comp_contDiffOn contDiffOn_similarityArg

/-- `C^3` smoothness of the similarity free boundary `S(t) = 2 * γ * √t` on `t > 0`. -/
theorem contDiffOn_similarityStefanBoundary (γ : ℝ) :
    ContDiffOn ℝ 3 (similarityStefanBoundary γ) (Ioi (0 : ℝ)) :=
  (contDiffOn_const.mul contDiffOn_sqrt_Ioi).congr fun _ _ ↦ rfl

/-- `C^3` smoothness of the similarity temperature field `(y, t) ↦ T(y, t)` on `t > 0`. -/
theorem contDiffOn_similarityStefanTemp (q L0 γ : ℝ) :
    ContDiffOn ℝ 3 (Function.uncurry (similarityStefanTemp q L0 γ)) {p : ℝ × ℝ | 0 < p.2} := by
  have hterm1 : ContDiffOn ℝ 3
      (fun p : ℝ × ℝ ↦ 2 * Real.sqrt p.2 * Real.exp (-(p.1 ^ 2 / (4 * p.2))))
      {p : ℝ × ℝ | 0 < p.2} :=
    (contDiffOn_const.mul contDiffOn_sqrt_snd).mul contDiffOn_similarityQuad.neg.exp
  have hterm2 : ContDiffOn ℝ 3
      (fun p : ℝ × ℝ ↦ Real.sqrt Real.pi * p.1 *
        TauCeti.Real.erf (p.1 / (2 * Real.sqrt p.2))) {p : ℝ × ℝ | 0 < p.2} :=
    (contDiffOn_const.mul contDiff_fst.contDiffOn).mul contDiffOn_erf_similarity
  exact ((contDiffOn_const.mul (hterm1.add hterm2)).sub
    (contDiffOn_const.mul contDiff_fst.contDiffOn)).congr fun _ _ ↦ rfl

/-- `C^3` smoothness of the similarity Hopf-Cole potential `(y, t) ↦ Θ(y, t)` on `t > 0`. -/
theorem contDiffOn_similarityTheta (q L0 Tm0 γ : ℝ) :
    ContDiffOn ℝ 3 (Function.uncurry (similarityTheta q L0 Tm0 γ)) {p : ℝ × ℝ | 0 < p.2} := by
  have hp1 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ γ * (L0 - Tm0) * p.2) {p : ℝ × ℝ | 0 < p.2} :=
    contDiffOn_const.mul contDiff_snd.contDiffOn
  have hp2 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ 2 * q * (p.1 ^ 2 / (4 * p.2) - γ ^ 2) * p.2)
      {p : ℝ × ℝ | 0 < p.2} :=
    (contDiffOn_const.mul (contDiffOn_similarityQuad.sub contDiffOn_const)).mul
      contDiff_snd.contDiffOn
  have hp3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
      2 * similarityStefanCoeffA q L0 γ *
        ((Real.sqrt Real.pi / 2) *
            (TauCeti.Real.erf (p.1 / (2 * Real.sqrt p.2)) - TauCeti.Real.erf γ) +
          Real.sqrt Real.pi *
            ((p.1 ^ 2 / (4 * p.2)) * TauCeti.Real.erf (p.1 / (2 * Real.sqrt p.2)) -
              γ ^ 2 * TauCeti.Real.erf γ) +
          (p.1 / (2 * Real.sqrt p.2)) * Real.exp (-(p.1 ^ 2 / (4 * p.2))) -
          γ * Real.exp (-γ ^ 2)) * p.2) {p : ℝ × ℝ | 0 < p.2} :=
    (contDiffOn_const.mul
      (((((contDiffOn_const.mul (contDiffOn_erf_similarity.sub contDiffOn_const)).add
        (contDiffOn_const.mul ((contDiffOn_similarityQuad.mul contDiffOn_erf_similarity).sub
          contDiffOn_const))).add
        (contDiffOn_similarityArg.mul contDiffOn_similarityQuad.neg.exp)).sub
          contDiffOn_const))).mul contDiff_snd.contDiffOn
  exact ((hp1.add hp2).sub hp3).congr fun _ _ ↦ rfl

/-! ### Moving boundary constants and parametric evolution formulas -/

/-- Similarity constant `C0` for the left moving boundary `X0*(t) = C0 / (δ * √t)`. -/
def similarityC0 (q L0 Tm0 γ : ℝ) : ℝ :=
  (2 * similarityStefanCoeffA q L0 γ) /
    (γ * (L0 - Tm0) - 2 * q * γ ^ 2 +
      2 * similarityStefanCoeffA q L0 γ *
        ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf γ +
          Real.sqrt Real.pi * γ ^ 2 * TauCeti.Real.erf γ +
          γ * Real.exp (-γ ^ 2)))

theorem similarityC0_def (q L0 Tm0 γ : ℝ) :
    similarityC0 q L0 Tm0 γ =
      (2 * similarityStefanCoeffA q L0 γ) /
        (γ * (L0 - Tm0) - 2 * q * γ ^ 2 +
          2 * similarityStefanCoeffA q L0 γ *
            ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf γ +
              Real.sqrt Real.pi * γ ^ 2 * TauCeti.Real.erf γ +
              γ * Real.exp (-γ ^ 2))) :=
  rfl

/-- Similarity constant `C1 = Tm0 / (γ * (L0 - Tm0))` for the right moving boundary `X1*(t)`. -/
def similarityC1 (L0 Tm0 γ : ℝ) : ℝ :=
  Tm0 / (γ * (L0 - Tm0))

theorem similarityC1_def (L0 Tm0 γ : ℝ) :
    similarityC1 L0 Tm0 γ = Tm0 / (γ * (L0 - Tm0)) :=
  rfl

/-- When `γ > 0` solves `G(γ) = F(γ)`, `C0` simplifies to `2 * A / q`. -/
theorem similarityC0_eq_of_root {q L0 Tm0 γ : ℝ} (hγ : 0 < γ)
    (heq : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ) :
    similarityC0 q L0 Tm0 γ = 2 * similarityStefanCoeffA q L0 γ / q := by
  have h0 := similarityTheta_zero_eq hγ heq 1
  simp only [similarityTheta, zero_pow (by decide : 2 ≠ 0), zero_div, TauCeti.Real.erf_zero,
    zero_mul, zero_sub, mul_one] at h0
  have hden : γ * (L0 - Tm0) - 2 * q * γ ^ 2 +
      2 * similarityStefanCoeffA q L0 γ *
        ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf γ +
          Real.sqrt Real.pi * γ ^ 2 * TauCeti.Real.erf γ +
          γ * Real.exp (-γ ^ 2)) = q := by
    linarith
  simp only [similarityC0, hden]

/-- Left moving boundary `X0*(t)` of the nonlinear evolution problem for the similarity
solution. -/
def similarityX0 (δ q L0 Tm0 γ t : ℝ) : ℝ :=
  stefanToBurgers δ (fun τ ↦ γ * (L0 - Tm0) * τ) (similarityStefanTemp q L0 γ)
    (similarityStefanBoundary γ) 0 t

theorem similarityX0_def (δ q L0 Tm0 γ t : ℝ) :
    similarityX0 δ q L0 Tm0 γ t =
      stefanToBurgers δ (fun τ ↦ γ * (L0 - Tm0) * τ) (similarityStefanTemp q L0 γ)
        (similarityStefanBoundary γ) 0 t :=
  rfl

/-- Right moving boundary `X1*(t)` of the nonlinear evolution problem for the similarity
solution. -/
def similarityX1 (δ L0 Tm0 γ t : ℝ) : ℝ :=
  Tm0 / (δ * γ * (L0 - Tm0) * Real.sqrt t)

theorem similarityX1_def (δ L0 Tm0 γ t : ℝ) :
    similarityX1 δ L0 Tm0 γ t = Tm0 / (δ * γ * (L0 - Tm0) * Real.sqrt t) :=
  rfl

/-- Explicit formula `X0*(t) = C0 / (δ * √t)` for `t > 0`. -/
theorem similarityX0_eq (δ q L0 Tm0 γ : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityX0 δ q L0 Tm0 γ t = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t) := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [similarityX0, stefanToBurgers_def, hopfColePotential_similarity_eq q L0 Tm0 γ 0 ht,
    remark_4_4_fixedFaceTemp q L0 γ t]
  simp only [similarityC0, similarityStefanCoeffA, similarityTheta,
    zero_pow (by decide : 2 ≠ 0), zero_div, TauCeti.Real.erf_zero, zero_mul, zero_sub]
  set A := (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ)
  set D := γ * (L0 - Tm0) - 2 * q * γ ^ 2 +
    2 * A * ((Real.sqrt Real.pi / 2) * TauCeti.Real.erf γ +
      Real.sqrt Real.pi * γ ^ 2 * TauCeti.Real.erf γ + γ * Real.exp (-γ ^ 2))
  have hθ : γ * (L0 - Tm0) * t + 2 * q * -γ ^ 2 * t -
      2 * A * ((Real.sqrt Real.pi / 2) * -TauCeti.Real.erf γ +
        Real.sqrt Real.pi * -(γ ^ 2 * TauCeti.Real.erf γ) + 0 - γ * Real.exp (-γ ^ 2)) * t =
      D * t := by
    dsimp [D]
    ring
  rw [hθ]
  have hnum : 2 * (q - L0 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) * Real.sqrt t =
      2 * A * Real.sqrt t := by
    dsimp [A]
    ring
  rw [hnum]
  calc
    2 * A * Real.sqrt t / (δ * (D * t)) =
        2 * A * Real.sqrt t / (δ * (D * (Real.sqrt t * Real.sqrt t))) := by
      rw [Real.mul_self_sqrt ht.le]
    _ = 2 * A / D / (δ * Real.sqrt t) := by
      field_simp

/-- Explicit formula `X1*(t) = C1 / (δ * √t)`. -/
theorem similarityX1_eq (δ L0 Tm0 γ t : ℝ) :
    similarityX1 δ L0 Tm0 γ t = similarityC1 L0 Tm0 γ / (δ * Real.sqrt t) := by
  simp only [similarityX1, similarityC1]
  rw [div_div]
  ring_nf

/-- Parametric spatial coordinate `x*(y, t) = T(y, t) / (δ * Θ(y, t))`. -/
def similarityXStarParametric (δ q L0 Tm0 γ y t : ℝ) : ℝ :=
  similarityStefanTemp q L0 γ y t / (δ * similarityTheta q L0 Tm0 γ y t)

theorem similarityXStarParametric_def (δ q L0 Tm0 γ y t : ℝ) :
    similarityXStarParametric δ q L0 Tm0 γ y t =
      similarityStefanTemp q L0 γ y t / (δ * similarityTheta q L0 Tm0 γ y t) := rfl

/-- Parametric profile `Ψ(x*(y, t), t) = δ Θ(y, t)^2 / (T_y(y, t) Θ(y, t) + T(y, t)^2)`. -/
def similarityPsiParametric (δ q L0 Tm0 γ y t : ℝ) : ℝ :=
  δ * similarityTheta q L0 Tm0 γ y t ^ 2 /
    (deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y * similarityTheta q L0 Tm0 γ y t +
      similarityStefanTemp q L0 γ y t ^ 2)

theorem similarityPsiParametric_def (δ q L0 Tm0 γ y t : ℝ) :
    similarityPsiParametric δ q L0 Tm0 γ y t =
      δ * similarityTheta q L0 Tm0 γ y t ^ 2 /
        (deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y * similarityTheta q L0 Tm0 γ y t +
          similarityStefanTemp q L0 γ y t ^ 2) :=
  rfl

/-- Agreement of `stefanToBurgers` with the explicit parametric coordinate `x*(y, t)`. -/
theorem stefanToBurgers_similarity_eq (δ q L0 Tm0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    stefanToBurgers δ (fun τ ↦ γ * (L0 - Tm0) * τ) (similarityStefanTemp q L0 γ)
      (similarityStefanBoundary γ) y t =
      similarityXStarParametric δ q L0 Tm0 γ y t := by
  rw [stefanToBurgers_def, hopfColePotential_similarity_eq q L0 Tm0 γ y ht]
  rfl

/-- Agreement of `stefanToEvolutionPsi` with the explicit parametric profile `Ψ(x*(y, t), t)`. -/
theorem stefanToEvolutionPsi_similarity_eq (δ q L0 Tm0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    stefanToEvolutionPsi δ (fun τ ↦ γ * (L0 - Tm0) * τ) (similarityStefanTemp q L0 γ)
      (similarityStefanBoundary γ) y t =
      similarityPsiParametric δ q L0 Tm0 γ y t := by
  rw [stefanToEvolutionPsi_def, hopfColePotential_similarity_eq q L0 Tm0 γ y ht]
  rfl

/-- For `t = 1`, `Θ(2ξ, 1) = -(η'(ξ) + 2 ξ η(ξ))` where `η(ξ) = similarityProfile A (-q) ξ`. -/
theorem similarityTheta_unit_eq_neg_deriv_add {q L0 Tm0 : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (ξ : ℝ) :
    similarityTheta q L0 Tm0 (similarityRoot hq hL0 hTm0) (2 * ξ) 1 =
      -(deriv (similarityProfile (similarityStefanCoeffA q L0 (similarityRoot hq hL0 hTm0))
          (-q)) ξ +
        2 * ξ * similarityProfile (similarityStefanCoeffA q L0 (similarityRoot hq hL0 hTm0))
          (-q) ξ) := by
  set γ := similarityRoot hq hL0 hTm0; set A := similarityStefanCoeffA q L0 γ
  set η := similarityProfile A (-q)
  set g : ℝ → ℝ := fun x ↦ similarityTheta q L0 Tm0 γ (2 * x) 1 + deriv η x + 2 * x * η x
  have hθ : ∀ y : ℝ, HasDerivAt (fun z ↦ similarityTheta q L0 Tm0 γ z 1)
      (-similarityStefanTemp q L0 γ y 1) y := fun y ↦ by
    have heq : (fun z ↦ similarityTheta q L0 Tm0 γ z 1) = fun z ↦
        similarityTheta q L0 Tm0 γ 0 1 + similarityAntideriv q L0 γ 0 1 -
          similarityAntideriv q L0 γ z 1 := by
      ext z; simp only [similarityTheta_def, similarityAntideriv]; ring
    rw [heq]; exact ((hasDerivAt_const y _).sub
      (hasDerivAt_similarityAntideriv q L0 γ y zero_lt_one)).congr_deriv (by ring)
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
    have h1 := (hθ (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have h3 := ((hasDerivAt_id x).const_mul 2).fun_mul (hasDerivAt_similarityProfile A (-q) x)
    refine ((h1.fun_add (hasDerivAt_deriv_similarityProfile A (-q) x)).fun_add h3).congr_deriv ?_
    rw [similarityStefanTemp_eq_profile q L0 γ (2 * x) zero_lt_one]
    simp only [id_eq, Real.sqrt_one, show 2 * x / (2 * 1) = x by ring,
      similarityProfile_def, similarityBasisPhi_def, similarityBasisPsi_def]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hg x).differentiableAt)
    (fun x ↦ (hg x).deriv) ξ 0
  have hg0 : g 0 = 0 := by
    dsimp only [g, η]
    rw [mul_zero, zero_mul, add_zero, similarityTheta_zero_eq (similarityRoot_pos hq hL0 hTm0)
      (similarityRoot_eq hq hL0 hTm0) 1, deriv_similarityProfile_zero]; ring
  linarith [hconst, hg0]

/-- Exact boundary value of `T_y(y, 1) Θ(y, 1) + T(y, 1)^2` at `y = 2 * γ`. -/
theorem similarityJacobianDenom_unit_at_boundary {q L0 Tm0 : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    deriv (fun z ↦ similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0) z 1)
        (2 * similarityRoot hq hL0 hTm0) *
        similarityTheta q L0 Tm0 (similarityRoot hq hL0 hTm0)
          (2 * similarityRoot hq hL0 hTm0) 1 +
      similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0)
        (2 * similarityRoot hq hL0 hTm0) 1 ^ 2 =
      Tm0 ^ 2 - L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 := by
  set γ := similarityRoot hq hL0 hTm0
  have hSol : IsStefanSolution q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      (similarityStefanTemp q L0 γ) (similarityStefanBoundary γ) :=
        theorem_4_1_existence hq hL0 hTm0
  have hT := hSol.hStefan_temp 1 zero_lt_one; have hF := hSol.hStefan_flux 1 zero_lt_one
  have hΘ := similarityTheta_self q L0 Tm0 γ zero_lt_one
  have hd : deriv (similarityStefanBoundary γ) 1 = γ :=
    (((Real.hasDerivAt_sqrt one_ne_zero).const_mul (2 * γ)).congr_deriv
      (by simp [Real.sqrt_one]; ring)).deriv
  simp only [similarityStefanBoundary_def, Real.sqrt_one, mul_one] at hT hF hΘ
  rw [hd] at hF
  rw [hΘ, hT, show deriv (fun z ↦ similarityStefanTemp q L0 γ z 1) (2 * γ) = -L0 * γ by linarith]
  ring

/-- Exact algebraic characterization for positivity of `T_y(y, 1) Θ(y, 1) + T(y, 1)^2` on
`[0, 2 * γ]`. -/
theorem similarityJacobianDenom_unit_pos_iff {q L0 Tm0 : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0) :
    (∀ y ∈ Icc 0 (2 * similarityRoot hq hL0 hTm0),
      0 < deriv (fun z ↦ similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0) z 1) y *
        similarityTheta q L0 Tm0 (similarityRoot hq hL0 hTm0) y 1 +
        similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0) y 1 ^ 2) ↔
      L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2 := by
  set γ := similarityRoot hq hL0 hTm0; have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  constructor
  · intro h; have hb := h (2 * γ) ⟨by linarith, le_rfl⟩
    rw [similarityJacobianDenom_unit_at_boundary hq hL0 hTm0] at hb; linarith
  · intro hcond
    have hTm0_pos : 0 < Tm0 := by
      have := mul_pos (mul_pos hL0 (sub_pos.mpr hLT)) (sq_pos_of_pos hγ); nlinarith
    set A := similarityStefanCoeffA q L0 γ; set η := similarityProfile A (-q)
    have hA_pos : 0 < A := div_pos
      (by nlinarith [(lt_div_iff₀ hL0).mp (similarityRoot_lt hq hL0 hTm0)])
      (mul_pos (by positivity) (TauCeti.Real.erf_pos hγ))
    have hη'_le : ∀ ξ ∈ Icc 0 γ, deriv η ξ ≤ -L0 * γ := fun ξ hξ ↦ by
      rw [deriv_similarityProfile]; have hπ : 0 < Real.sqrt Real.pi := by positivity
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (TauCeti.Real.strictMono_erf.monotone hξ.2) hπ.le) hA_pos.le
      have hc : A * (Real.sqrt Real.pi * TauCeti.Real.erf γ) = q - L0 * γ :=
        div_mul_cancel₀ _ (mul_ne_zero hπ.ne' (TauCeti.Real.erf_pos hγ).ne')
      linarith
    have hη_pos : ∀ ξ ∈ Icc 0 γ, 0 < η ξ := fun ξ hξ ↦ by
      have h := (theorem_4_1_existence hq hL0 hTm0).hStefan_temp 1 zero_lt_one
      change similarityStefanTemp q L0 γ (similarityStefanBoundary γ 1) 1 = Tm0 * Real.sqrt 1 at h
      rw [similarityStefanBoundary_def, Real.sqrt_one, mul_one,
        similarityStefanTemp_eq_profile q L0 γ (2 * γ) zero_lt_one] at h
      simp only [Real.sqrt_one, show 2 * γ / (2 * 1) = γ by ring] at h
      have hanti : AntitoneOn η (Icc 0 γ) := antitoneOn_of_deriv_nonpos (convex_Icc 0 γ)
        (fun x _ ↦ (hasDerivAt_similarityProfile A (-q) x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_similarityProfile A (-q) x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; linarith [hη'_le x ⟨hx.1.le, hx.2.le⟩, mul_pos hL0 hγ]
      linarith [hanti hξ ⟨hγ.le, le_rfl⟩ hξ.2]
    let r : ℝ → ℝ := fun ξ ↦ -deriv η ξ / η ξ
    let f : ℝ → ℝ := fun ξ ↦ r ξ ^ 2 - 2 * ξ * r ξ
    have hD_eq : ∀ ξ ∈ Icc 0 γ,
        deriv (fun z ↦ similarityStefanTemp q L0 γ z 1) (2 * ξ) *
            similarityTheta q L0 Tm0 γ (2 * ξ) 1 +
          similarityStefanTemp q L0 γ (2 * ξ) 1 ^ 2 = η ξ ^ 2 * (4 - f ξ) := fun ξ hξ ↦ by
      have hη_ne : η ξ ≠ 0 := (hη_pos ξ hξ).ne'
      have h2x : 2 * ξ / (2 * Real.sqrt 1) = ξ := by simp [Real.sqrt_one]
      rw [deriv_similarityStefanTemp_y q L0 γ (2 * ξ) zero_lt_one, h2x,
        similarityTheta_unit_eq_neg_deriv_add hq hL0 hTm0 ξ,
        similarityStefanTemp_eq_profile q L0 γ (2 * ξ) zero_lt_one, h2x]
      simp only [Real.sqrt_one, f, r]
      change deriv η ξ * -(deriv η ξ + 2 * ξ * η ξ) + (2 * 1 * η ξ) ^ 2 = _
      field_simp [hη_ne]; ring
    have hf_deriv : ∀ ξ ∈ Icc 0 γ, HasDerivAt f (2 * (r ξ - ξ) * (f ξ - 3) - 2 * ξ) ξ := by
      intro ξ hξ; have hη_ne : η ξ ≠ 0 := (hη_pos ξ hξ).ne'
      have hr : HasDerivAt r (f ξ - 2) ξ := by
        refine ((hasDerivAt_deriv_similarityProfile A (-q) ξ).neg.div
          ((hasDerivAt_similarityProfile A (-q) ξ).congr_deriv
            (deriv_similarityProfile A (-q) ξ).symm) hη_ne).congr_deriv ?_
        have hode := similarityProfile_ode A (-q) ξ
        rw [deriv_deriv_similarityProfile] at hode
        change (1 / 2) * (A * (2 * Real.exp (-ξ ^ 2))) + ξ * deriv η ξ - η ξ = 0 at hode
        have hd2 : A * (2 * Real.exp (-ξ ^ 2)) = 2 * η ξ - 2 * ξ * deriv η ξ := by linarith
        have hη_ne' : similarityProfile A (-q) ξ ≠ 0 := hη_ne
        dsimp only [f, r]
        rw [hd2]
        dsimp only [η]
        simp only [Pi.neg_apply]
        field_simp [hη_ne']
        ring
      refine ((hr.pow 2).sub (((hasDerivAt_id ξ).const_mul 2).fun_mul hr)).congr_deriv ?_
      simp only [f, id_eq]; ring
    have hf_lt4 : ∀ ξ ∈ Icc 0 γ, f ξ < 4 := by
      by_contra hnot; push Not at hnot; obtain ⟨ξ₀, hξ₀, hfξ₀⟩ := hnot
      obtain ⟨ξm, hξm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ₀, le_rfl, hξ₀.2⟩
        fun x hx ↦ (hf_deriv x ⟨hξ₀.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt
      have hξm_Icc : ξm ∈ Icc 0 γ := ⟨hξ₀.1.trans hξm.1, hξm.2⟩
      have hfγ : f γ < 4 := by
        have hDγ := hD_eq γ ⟨hγ.le, le_rfl⟩
        rw [similarityJacobianDenom_unit_at_boundary hq hL0 hTm0] at hDγ
        nlinarith [sq_pos_of_pos (hη_pos γ ⟨hγ.le, le_rfl⟩)]
      have hfξm : 4 ≤ f ξm := hfξ₀.trans (hmax ⟨le_rfl, hξ₀.2⟩)
      have hξm_lt : ξm < γ := lt_of_le_of_ne hξm.2 (fun h ↦ by rw [h] at hfξm; linarith)
      have hd := hf_deriv ξm hξm_Icc
      have hdf_nonpos : deriv f ξm ≤ 0 := by
        rw [hd.deriv]
        refine le_of_tendsto (((hasDerivAt_iff_tendsto_slope).mp hd).mono_left
          (nhdsWithin_mono ξm fun _ (hx : _ ∈ Ioi ξm) ↦ hx.ne')) ?_
        filter_upwards [Ioo_mem_nhdsGT hξm_lt] with x hx
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hmax ⟨hξm.1.trans hx.1.le, hx.2.le⟩)) (sub_pos.mpr hx.1).le
      have hr_pos : 0 < r ξm := div_pos
        (neg_pos.mpr (lt_of_le_of_lt (hη'_le ξm hξm_Icc) (by nlinarith))) (hη_pos ξm hξm_Icc)
      have hr_gt : 2 * ξm < r ξm := by
        have hmul : r ξm * (r ξm - 2 * ξm) = f ξm := by simp [f]; ring
        nlinarith
      have hdf_pos : 0 < deriv f ξm := by
        rw [hd.deriv]; have h0 : 0 ≤ ξm := hξm_Icc.1; nlinarith
      linarith
    intro y hy; have hξ : y / 2 ∈ Icc 0 γ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [show y = 2 * (y / 2) by ring, hD_eq (y / 2) hξ]
    exact mul_pos (sq_pos_of_pos (hη_pos (y / 2) hξ)) (sub_pos.mpr (hf_lt4 (y / 2) hξ))

/-! ### Printed equations (4.21)–(4.23) formalization notes and counterexamples -/

/-- Literal printed specialization of `H(t)` in equation `(4.23)` (`\label{ache1}`,
`main.tex:511–512`), omitting the factor `t` in the denominator of the first term
`-(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2))`. -/
def printedSimilarityEvolutionAux
    (δ L0 Tm0 γ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2)) + δ * (Tm0 / L0) * (1 / Ψ (X1 t) t) -
    δ / Ψ (X1 t) t + Tm0 ^ 2 / (γ ^ 2 * (L0 - Tm0) ^ 2 * t) +
    δ / Ψ (X0 t) t - δ ^ 2 * X0 t ^ 2

theorem printedSimilarityEvolutionAux_def
    (δ L0 Tm0 γ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) :
    printedSimilarityEvolutionAux δ L0 Tm0 γ Ψ X0 X1 t =
      -(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2)) + δ * (Tm0 / L0) * (1 / Ψ (X1 t) t) -
        δ / Ψ (X1 t) t + Tm0 ^ 2 / (γ ^ 2 * (L0 - Tm0) ^ 2 * t) +
        δ / Ψ (X0 t) t - δ ^ 2 * X0 t ^ 2 :=
  rfl

/-- Counterexample showing the missing factor `t` in the denominator of the first term of the
specialized auxiliary function `H(t)` in equation `(4.23)` (`\label{ache1}`, `main.tex:511–512`). -/
theorem printed_eq_4_23_counterexample :
    let Tm0 : ℝ := 1;
    let L0 : ℝ := 2;
    let γ : ℝ := 1;
    let t : ℝ := 2;
    -(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2)) ≠
      -(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2 * t)) := by
  norm_num

/-- Counterexample on the actual similarity root `γ` (`q = 1`, `L0 = 2`, `Tm0 = 1`, `δ = 1`,
`t = 2`): for any `Ψ`, `X0`, `X1`, the literal printed formula `(4.23)` (`\label{ache1}`,
`main.tex:511–512`) differs from `evolutionSourceAux` specialized to `(L, Tm, C)`. -/
theorem printed_eq_4_23_root_counterexample
    (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) :
    let γ := similarityRoot (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1)
    printedSimilarityEvolutionAux 1 2 1 γ Ψ X0 X1 2 ≠
      evolutionSourceAux 1 (fun τ ↦ 2 * Real.sqrt τ) (fun τ ↦ 1 * Real.sqrt τ)
        (fun τ ↦ γ * (2 - 1) * τ) Ψ X0 X1 2 := by
  intro γ h
  have hγ : 0 < γ := similarityRoot_pos (by norm_num) (by norm_num) (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [printedSimilarityEvolutionAux_def, evolutionSourceAux_def] at h
  have h1 : (1 * Real.sqrt 2) ^ 3 / ((2 * Real.sqrt 2) * (γ * (2 - 1) * 2) ^ 2) =
      1 / (4 * γ ^ 2) := by
    have hnum : (1 * Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      calc
        (1 * Real.sqrt 2) ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hsq]
    rw [hnum]
    field_simp
    ring
  have h2 : 1 * (1 * Real.sqrt 2 / (2 * Real.sqrt 2)) * (1 / Ψ (X1 2) 2) =
      1 * (1 / 2 : ℝ) * (1 / Ψ (X1 2) 2) := by
    have hdiv : 1 * Real.sqrt 2 / (2 * Real.sqrt 2) = (1 / 2 : ℝ) := by field_simp
    rw [hdiv]
  have h3 : (1 * Real.sqrt 2) ^ 2 / (γ * (2 - 1) * 2) ^ 2 = 1 / (2 * γ ^ 2) := by
    have hnum : (1 * Real.sqrt 2) ^ 2 = 2 := by rw [one_mul, hsq]
    rw [hnum]
    field_simp
    ring
  have h4 : (1 : ℝ) ^ 3 / (2 * γ ^ 2 * (2 - 1) ^ 2) = 1 / (2 * γ ^ 2) := by ring
  have h5 : (1 : ℝ) ^ 2 / (γ ^ 2 * (2 - 1) ^ 2 * 2) = 1 / (2 * γ ^ 2) := by ring
  rw [h1, h2, h3, h4, h5] at h
  have hdiff : 1 / (2 * γ ^ 2) = 1 / (4 * γ ^ 2) := by linarith
  have hmul : (1 / (2 * γ ^ 2)) * γ ^ 2 = (1 / (4 * γ ^ 2)) * γ ^ 2 :=
    congrArg (fun z ↦ z * γ ^ 2) hdiff
  field_simp at hmul
  linarith

/-- Counterexample showing that for every valid parameter tuple `(δ, q, L0, Tm0)` (`δ > 0`,
`q > 0`, `L0 > 0`, `Tm0 ≥ 0`), `X0*(t) = C0 / (δ * √t)` has `C0 / δ > 0` and diverges to `+∞` as
`t → 0⁺`, so the lower integration limit `0` in `(4.21)(ii)` (`\label{c41}`, `main.tex:505`) and
`(4.22)` (`\label{c51}`, `main.tex:509`) is singular and requires a positive basepoint `t0 > 0`. -/
theorem printed_eq_4_21_4_22_zero_limit_counterexample {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    let γ := similarityRoot hq hL0 hTm0
    0 < similarityC0 q L0 Tm0 γ / δ ∧
      Filter.Tendsto (similarityX0 δ q L0 Tm0 γ) (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
  intro γ
  have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have hγ_lt : γ < q / L0 := similarityRoot_lt hq hL0 hTm0
  have heq : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ :=
    similarityRoot_eq hq hL0 hTm0
  have hA_pos : 0 < similarityStefanCoeffA q L0 γ := by
    simp only [similarityStefanCoeffA]
    have hnum : 0 < q - L0 * γ := by
      have := (lt_div_iff₀ hL0).mp hγ_lt
      linarith
    have herf : 0 < TauCeti.Real.erf γ := TauCeti.Real.erf_pos hγ
    have hπ : 0 < Real.sqrt Real.pi := by positivity
    positivity
  have hC0_pos : 0 < similarityC0 q L0 Tm0 γ / δ := by
    rw [similarityC0_eq_of_root hγ heq]
    positivity
  refine ⟨hC0_pos, ?_⟩
  have hsqrt_tendsto : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    have hsc : ContinuousWithinAt Real.sqrt (Ioi (0 : ℝ)) 0 :=
      Real.continuous_sqrt.continuousWithinAt
    rw [ContinuousWithinAt, Real.sqrt_zero] at hsc
    exact tendsto_nhdsWithin_iff.mpr
      ⟨hsc, Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ Real.sqrt_pos.mpr ht⟩
  have hinv_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ (similarityC0 q L0 Tm0 γ / δ) * (Real.sqrt t)⁻¹)
        (nhdsWithin 0 (Ioi 0)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hC0_pos
      (tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto)
  refine hinv_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [similarityX0_eq δ q L0 Tm0 γ ht]
  ring

end Papers.arxiv_2207_08907
