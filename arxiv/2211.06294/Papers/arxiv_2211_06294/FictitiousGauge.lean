module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.ContinuumLimit

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stress-Velocity System, Erratum 2a, and Fictitious Medium Gauge Equivalence

Formalizes Section 4.3 (lines 585--639) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`)
under standard Lean axioms:

1. **Stress-velocity rewrite and Erratum 2a (lines 585--592, )**:
   first-order system `IsStressVelSol`, `erratum2a_counterexample` refuting $\sigma = k u$, and
   repaired equivalence `isSpatialModSol_iff_isStressVelSol` / bijection
   `spatialModSolEquivStressVelSol` with $\sigma = k u'$.
2. **Fictitious non-modulated equivalence (, , ,
   lines 593--639)**: `psiVec`, `(phaseIntegral, phaseFactor)`, `continuous_phaseIntegrand`,
   `fictitiousTransform`, `invFictitiousTransform`, `IsFictitiousSol`, `fictitiousSolEquiv`,
   and the time-dependent reconstruction formula `progWaveAnsatz_invFictitiousTransform_eq`.

## Main declarations

* `Papers.arxiv_2211_06294.IsStressVelSol`,
  `Papers.arxiv_2211_06294.isStressVelSol_iff_separate_derivs`,
  `Papers.arxiv_2211_06294.isSpatialModSol_iff_isStressVelSol`,
  `Papers.arxiv_2211_06294.spatialModSolEquivStressVelSol`,
  `Papers.arxiv_2211_06294.erratum2a_counterexample`.
* `Papers.arxiv_2211_06294.psiVec`, `Papers.arxiv_2211_06294.phaseIntegral`,
  `Papers.arxiv_2211_06294.phaseFactor`,
  `Papers.arxiv_2211_06294.continuous_phaseIntegrand`,
  `Papers.arxiv_2211_06294.fictitiousTransform`,
  `Papers.arxiv_2211_06294.invFictitiousTransform`,
  `Papers.arxiv_2211_06294.IsFictitiousSol`,
  `Papers.arxiv_2211_06294.fictitiousSolEquiv`,
  `Papers.arxiv_2211_06294.progWaveAnsatz_invFictitiousTransform_eq`.

## Source correspondence

`main.tex` (`arXiv:2211.06294v1`), Section 4.3 (lines
585--639): , , , .

## Formalization Notes

* **Section 4.3, line 586 (`arXiv:2211.06294v1`)**: `main.tex` writes $\sigma = k u$ instead of
  $\sigma = k u'$ when recasting spatial ODEs into lines 588--591 (`erratum2a_counterexample`,
  `isSpatialModSol_iff_isStressVelSol`).
-/

public section

namespace Papers.arxiv_2211_06294

noncomputable section

/-! ### Section 4.3: Stress-Velocity System, Erratum 2a, and Fictitious Equivalence -/

section StressVelocityAndFictitious

/-- First-order stress-velocity ODE system (`lines 588--591`, `line 607`):
`(v + c σ / k)' = -i Ω σ / k` and `(σ + c ρ v)' = -i Ω ρ v`. -/
def IsStressVelSol (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, HasDerivAt (fun y ↦ v y + (c : ℂ) * (σ y / (k y : ℂ)))
      (-Complex.I * Ω * (σ x / (k x : ℂ))) x ∧
    HasDerivAt (fun y ↦ σ y + (c : ℂ) * ((ρ y : ℂ) * v y))
      (-Complex.I * Ω * ((ρ x : ℂ) * v x)) x

theorem isStressVelSol_def (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ) :
    IsStressVelSol k ρ c Ω v σ = ∀ x : ℝ,
      HasDerivAt (fun y ↦ v y + (c : ℂ) * (σ y / (k y : ℂ)))
        (-Complex.I * Ω * (σ x / (k x : ℂ))) x ∧
      HasDerivAt (fun y ↦ σ y + (c : ℂ) * ((ρ y : ℂ) * v y))
        (-Complex.I * Ω * ((ρ x : ℂ) * v x)) x := by rfl

@[simp, grind =] theorem isStressVelSol_iff (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ) :
    IsStressVelSol k ρ c Ω v σ ↔ ∀ x : ℝ,
      HasDerivAt (fun y ↦ v y + (c : ℂ) * (σ y / (k y : ℂ)))
        (-Complex.I * Ω * (σ x / (k x : ℂ))) x ∧
      HasDerivAt (fun y ↦ σ y + (c : ℂ) * ((ρ y : ℂ) * v y))
        (-Complex.I * Ω * ((ρ x : ℂ) * v x)) x := by rfl

/-- Expanded derivative form of `IsStressVelSol` when `v`, `σ`, `k`, and `ρ` are differentiable
(`k ≠ 0`). -/
theorem isStressVelSol_iff_separate_derivs {k ρ : ℝ → ℝ} (hk : ∀ x, DifferentiableAt ℝ k x)
    (hk0 : ∀ x, k x ≠ 0) (hρ : ∀ x, DifferentiableAt ℝ ρ x) {c : ℝ} {Ω : ℂ} {v σ : ℝ → ℂ}
    (hv : ∀ x, DifferentiableAt ℝ v x) (hσ : ∀ x, DifferentiableAt ℝ σ x) :
    IsStressVelSol k ρ c Ω v σ ↔ ∀ x : ℝ,
      deriv v x + (c : ℂ) * deriv (fun y ↦ σ y / (k y : ℂ)) x =
        -Complex.I * Ω * (σ x / (k x : ℂ)) ∧
      deriv σ x + (c : ℂ) * deriv (fun y ↦ (ρ y : ℂ) * v y) x =
        -Complex.I * Ω * ((ρ x : ℂ) * v x) := by
  have h1 : ∀ x, DifferentiableAt ℝ (fun y ↦ σ y / (k y : ℂ)) x := fun x ↦
    (hσ x).div (hk x).hasDerivAt.ofReal_comp.differentiableAt (Complex.ofReal_ne_zero.2 (hk0 x))
  have h2 : ∀ x, DifferentiableAt ℝ (fun y ↦ (ρ y : ℂ) * v y) x := fun x ↦
    (hρ x).hasDerivAt.ofReal_comp.differentiableAt.mul (hv x)
  rw [isStressVelSol_iff]; refine forall_congr' fun x ↦ ?_
  have hd1 := (hv x).hasDerivAt.fun_add ((h1 x).hasDerivAt.const_mul (c : ℂ))
  have hd2 := (hσ x).hasDerivAt.fun_add ((h2 x).hasDerivAt.const_mul (c : ℂ))
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨(ha.unique hd1).symm, (hb.unique hd2).symm⟩,
    fun ⟨ha, hb⟩ ↦ ⟨ha ▸ hd1, hb ▸ hd2⟩⟩

/-- Forward direction (repaired `σ = k u'`): any spatial solution `(u, p)` gives a
stress-velocity solution `(v, σ) = (p / ρ, k u')`. -/
theorem isStressVelSol_of_isSpatialModSol {k ρ : ℝ → ℝ} (hk0 : ∀ x, k x ≠ 0)
    (hρ0 : ∀ x, ρ x ≠ 0) {c : ℝ} {Ω : ℂ} {u p : ℝ → ℂ} (hsol : IsSpatialModSol k ρ c Ω u p) :
    IsStressVelSol k ρ c Ω (fun x ↦ p x / (ρ x : ℂ)) (fun x ↦ (k x : ℂ) * deriv u x) := by
  rw [isSpatialModSol_iff] at hsol
  intro x
  have hkc : ∀ y, (k y : ℂ) ≠ 0 := fun y ↦ Complex.ofReal_ne_zero.2 (hk0 y)
  have hρc : ∀ y, (ρ y : ℂ) ≠ 0 := fun y ↦ Complex.ofReal_ne_zero.2 (hρ0 y)
  have heq1 : (fun y ↦ p y / (ρ y : ℂ) + (c : ℂ) * (((k y : ℂ) * deriv u y) / (k y : ℂ))) =
      fun y ↦ -Complex.I * Ω * u y := funext fun y ↦ by
    rw [mul_div_cancel_left₀ _ (hkc y), (hsol y).2.2.1]; ring
  have heq2 : (fun y ↦ (k y : ℂ) * deriv u y + (c : ℂ) * ((ρ y : ℂ) * (p y / (ρ y : ℂ)))) =
      fun y ↦ (k y : ℂ) * deriv u y + (c : ℂ) * p y := funext fun y ↦ by
    rw [mul_div_cancel₀ _ (hρc y)]
  refine ⟨?_, ?_⟩
  · rw [heq1, mul_div_cancel_left₀ _ (hkc x)]
    simpa only [mul_assoc] using (hsol x).1.hasDerivAt.const_mul (-Complex.I * Ω)
  · rw [heq2]
    refine ((hsol x).2.2.2.fun_add ((hsol x).2.1.hasDerivAt.const_mul (c : ℂ))).congr_deriv ?_
    rw [mul_div_cancel₀ _ (hρc x)]; ring

/-- Backward direction (repaired `σ = k u'`): when `Ω ≠ 0`, `k ≠ 0`, `ρ ≠ 0`, and `ρ * v` is
differentiable, any `(v, σ)` solving `IsStressVelSol` recovers `(u, p)` solving `IsSpatialModSol`.
-/
theorem isSpatialModSol_of_isStressVelSol {k ρ : ℝ → ℝ} (hk0 : ∀ x, k x ≠ 0)
    (hρ0 : ∀ x, ρ x ≠ 0) {c : ℝ} {Ω : ℂ} (hΩ : Ω ≠ 0) {v σ : ℝ → ℂ}
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ (ρ y : ℂ) * v y) x)
    (hsv : IsStressVelSol k ρ c Ω v σ) :
    let u : ℝ → ℂ := fun x ↦ (v x + (c : ℂ) * (σ x / (k x : ℂ))) / (-Complex.I * Ω)
    let p : ℝ → ℂ := fun x ↦ (ρ x : ℂ) * v x
    IsSpatialModSol k ρ c Ω u p ∧
      (∀ x, p x / (ρ x : ℂ) = v x) ∧ (∀ x, (k x : ℂ) * deriv u x = σ x) := by
  intro u p
  have hden : -Complex.I * Ω ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hΩ
  have hkc : ∀ y, (k y : ℂ) ≠ 0 := fun y ↦ Complex.ofReal_ne_zero.2 (hk0 y)
  have hρc : ∀ y, (ρ y : ℂ) ≠ 0 := fun y ↦ Complex.ofReal_ne_zero.2 (hρ0 y)
  have hu_hd : ∀ y, HasDerivAt u (σ y / (k y : ℂ)) y := fun y ↦
    ((hsv y).1.div_const (-Complex.I * Ω)).congr_deriv (by field_simp [hden])
  have hku : (fun y ↦ (k y : ℂ) * deriv u y) = σ := funext fun y ↦ by
    rw [(hu_hd y).deriv, mul_div_cancel₀ _ (hkc y)]
  refine ⟨(isSpatialModSol_iff k ρ c Ω u p).2 fun x ↦
      ⟨(hu_hd x).differentiableAt, hp_diff x, ?_, ?_⟩,
    fun x ↦ mul_div_cancel_left₀ _ (hρc x), fun x ↦ congrFun hku x⟩
  · dsimp only [p, u]
    rw [mul_div_cancel_left₀ _ (hρc x), (hu_hd x).deriv]; field_simp [hden]; ring
  · rw [hku]; simpa only [add_sub_cancel_right] using
      (hsv x).2.fun_sub ((hp_diff x).hasDerivAt.const_mul (c : ℂ))

/-- Exact equivalence (, lines 574--591) with repaired stress `σ = k u'`:
`(v, σ)` solves `IsStressVelSol` (with `ρ * v` differentiable) iff it arises as
`(p / ρ, k u')` from a spatial solution `(u, p)` of `IsSpatialModSol`. -/
theorem isSpatialModSol_iff_isStressVelSol {k ρ : ℝ → ℝ} (hk0 : ∀ x, k x ≠ 0)
    (hρ0 : ∀ x, ρ x ≠ 0) {c : ℝ} {Ω : ℂ} (hΩ : Ω ≠ 0) (v σ : ℝ → ℂ) :
    (∃ u p : ℝ → ℂ, (∀ x, p x / (ρ x : ℂ) = v x) ∧
        (∀ x, (k x : ℂ) * deriv u x = σ x) ∧ IsSpatialModSol k ρ c Ω u p) ↔
      IsStressVelSol k ρ c Ω v σ ∧ ∀ x, DifferentiableAt ℝ (fun y ↦ (ρ y : ℂ) * v y) x := by
  have hρc : ∀ y, (ρ y : ℂ) ≠ 0 := fun y ↦ Complex.ofReal_ne_zero.2 (hρ0 y)
  constructor
  · rintro ⟨u, p, hpv, hku, hsol⟩
    have hsv := isStressVelSol_of_isSpatialModSol hk0 hρ0 hsol
    have hv_eq : (fun x ↦ p x / (ρ x : ℂ)) = v := funext hpv
    have hσ_eq : (fun x ↦ (k x : ℂ) * deriv u x) = σ := funext hku
    rw [hv_eq, hσ_eq] at hsv
    refine ⟨hsv, fun x ↦ ?_⟩
    have hp_eq : (fun y ↦ (ρ y : ℂ) * v y) = p := funext fun y ↦ by
      rw [← hpv y, mul_div_cancel₀ _ (hρc y)]
    rw [hp_eq]
    exact ((isSpatialModSol_iff k ρ c Ω u p).1 hsol x).2.1
  · rintro ⟨hsv, hp_diff⟩
    obtain ⟨hsp, hpv, hku⟩ := isSpatialModSol_of_isStressVelSol hk0 hρ0 hΩ hp_diff hsv
    exact ⟨_, _, hpv, hku, hsp⟩

/-- Exact bijection (, lines 574--591) between spatial ODE solutions `(u, p)`
and stress-velocity solutions `(v, σ)` (with `ρ * v` differentiable) under `k ≠ 0, ρ ≠ 0, Ω ≠ 0`.
-/
def spatialModSolEquivStressVelSol {k ρ : ℝ → ℝ} (hk0 : ∀ x, k x ≠ 0) (hρ0 : ∀ x, ρ x ≠ 0)
    {c : ℝ} {Ω : ℂ} (hΩ : Ω ≠ 0) :
    { up : (ℝ → ℂ) × (ℝ → ℂ) // IsSpatialModSol k ρ c Ω up.1 up.2 } ≃
      { vs : (ℝ → ℂ) × (ℝ → ℂ) // IsStressVelSol k ρ c Ω vs.1 vs.2 ∧
        ∀ x, DifferentiableAt ℝ (fun y ↦ (ρ y : ℂ) * vs.1 y) x } where
  toFun up :=
    ⟨(fun x ↦ up.1.2 x / (ρ x : ℂ), fun x ↦ (k x : ℂ) * deriv up.1.1 x),
      isStressVelSol_of_isSpatialModSol hk0 hρ0 up.2, fun x ↦ by
        have hρc : ∀ y, (ρ y : ℂ) ≠ 0 := fun y ↦ Complex.ofReal_ne_zero.2 (hρ0 y)
        have hp_eq : (fun y ↦ (ρ y : ℂ) * (up.1.2 y / (ρ y : ℂ))) = up.1.2 :=
          funext fun y ↦ mul_div_cancel₀ _ (hρc y)
        rw [hp_eq]; exact ((isSpatialModSol_iff k ρ c Ω up.1.1 up.1.2).1 up.2 x).2.1⟩
  invFun vs :=
    ⟨(fun x ↦ (vs.1.1 x + (c : ℂ) * (vs.1.2 x / (k x : ℂ))) / (-Complex.I * Ω),
        fun x ↦ (ρ x : ℂ) * vs.1.1 x),
      (isSpatialModSol_of_isStressVelSol hk0 hρ0 hΩ vs.2.2 vs.2.1).1⟩
  left_inv up := by
    apply Subtype.ext; ext x
    · have hkc : (k x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hk0 x)
      have hden : -Complex.I * Ω ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hΩ
      have heq := ((isSpatialModSol_iff k ρ c Ω up.1.1 up.1.2).1 up.2 x).2.2.1
      dsimp only
      rw [mul_div_cancel_left₀ _ hkc, heq]
      field_simp [hden]; ring
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hρ0 x))
  right_inv vs := by
    apply Subtype.ext; ext x
    · exact (isSpatialModSol_of_isStressVelSol hk0 hρ0 hΩ vs.2.2 vs.2.1).2.1 x
    · exact (isSpatialModSol_of_isStressVelSol hk0 hρ0 hΩ vs.2.2 vs.2.1).2.2 x

/-- **Erratum 2a (`main.tex`, line 586)**: on `k ≡ 1`, `ρ ≡ 1`, `c = 0`, `Ω = 1` with spatial
solution `u(x) = exp(i x)`, `p(x) = -i exp(i x)`, `σ = k u` violates both stress-velocity ODEs
(lines 589--590), whereas `σ = k u'` satisfies `IsStressVelSol`. -/
theorem erratum2a_counterexample :
    let k : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x)
    let p : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (Complex.I * x)
    let v : ℝ → ℂ := fun x ↦ p x / (ρ x : ℂ)
    let σ_paper : ℝ → ℂ := fun x ↦ (k x : ℂ) * u x
    let σ_repaired : ℝ → ℂ := fun x ↦ (k x : ℂ) * deriv u x
    IsSpatialModSol k ρ 0 1 u p ∧
      ¬ IsStressVelSol k ρ 0 1 v σ_paper ∧
      deriv v 0 + (0 : ℂ) * deriv (fun y ↦ σ_paper y / (k y : ℂ)) 0 ≠
        -Complex.I * 1 * (σ_paper 0 / (k 0 : ℂ)) ∧
      deriv σ_paper 0 + (0 : ℂ) * deriv (fun y ↦ (ρ y : ℂ) * v y) 0 ≠
        -Complex.I * 1 * ((ρ 0 : ℂ) * v 0) ∧
      IsStressVelSol k ρ 0 1 v σ_repaired := by
  intro k ρ u p v σ_paper σ_repaired
  have hu_d : ∀ x : ℝ, HasDerivAt u (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x :=
    fun x ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I x := by
        simpa only [Complex.ofReal_one, mul_one, id_eq] using
          (hasDerivAt_id x).ofReal_comp.const_mul Complex.I
      simpa only [mul_comm] using hlin.cexp
  have hp_d : ∀ x : ℝ, HasDerivAt p (Complex.exp (Complex.I * (x : ℂ))) x := fun x ↦
    ((hu_d x).const_mul (-Complex.I)).congr_deriv
      (by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul])
  have hderiv_u : (fun y ↦ (k y : ℂ) * deriv u y) = fun y ↦ Complex.I * u y := funext fun y ↦ by
    simp [k, (hu_d y).deriv]; rfl
  have hsp : IsSpatialModSol k ρ 0 1 u p := (isSpatialModSol_iff k ρ 0 1 u p).2 fun x ↦ by
    refine ⟨(hu_d x).differentiableAt, (hp_d x).differentiableAt, by simp [ρ, p, u], ?_⟩
    rw [hderiv_u]; refine ((hu_d x).const_mul Complex.I).congr_deriv ?_
    simp only [p, Complex.ofReal_zero, zero_mul, sub_zero]; ring
  have hv_eq : v = p := funext fun y ↦ by simp [v, ρ]
  have hσp_eq : σ_paper = u := funext fun y ↦ by simp [σ_paper, k]
  refine ⟨hsp, ?_, ?_, ?_,
    isStressVelSol_of_isSpatialModSol (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) hsp⟩
  · intro hsv; have h0 := (hsv 0).1
    rw [show (fun y ↦ v y + ((0 : ℝ) : ℂ) * (σ_paper y / (k y : ℂ))) = p from funext fun y ↦ by
      simp [hv_eq]] at h0
    have heq := h0.unique (hp_d 0)
    simp only [σ_paper, k, u, Complex.ofReal_zero, Complex.ofReal_one, mul_zero,
      Complex.exp_zero, mul_one, div_one] at heq
    have := congrArg Complex.im heq; norm_num at this
  · rw [hv_eq, (hp_d 0).deriv]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, σ_paper, k, u, Complex.ofReal_one,
      mul_zero, Complex.exp_zero, one_mul, div_one, ne_eq]
    intro heq; have := congrArg Complex.re heq; norm_num at this
  · rw [hσp_eq, (hu_d 0).deriv]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hv_eq, p, ρ, Complex.ofReal_one,
      mul_zero, Complex.exp_zero, mul_one, ne_eq]
    intro heq; have := congrArg Complex.re heq; norm_num at this

/-- Auxiliary vector `ψ(x) = (v(x) + c σ(x) / k(x), σ(x) + c ρ(x) v(x))` (`lines 594--597`). -/
def psiVec (k ρ : ℝ → ℝ) (c : ℝ) (v σ : ℝ → ℂ) (x : ℝ) : ℂ × ℂ :=
  (v x + (c : ℂ) * (σ x / (k x : ℂ)), σ x + (c : ℂ) * ((ρ x : ℂ) * v x))

theorem psiVec_def (k ρ : ℝ → ℝ) (c : ℝ) (v σ : ℝ → ℂ) :
    psiVec k ρ c v σ =
      fun x ↦ (v x + (c : ℂ) * (σ x / (k x : ℂ)), σ x + (c : ℂ) * ((ρ x : ℂ) * v x)) := by rfl

@[simp, grind =] theorem psiVec_apply (k ρ : ℝ → ℝ) (c : ℝ) (v σ : ℝ → ℂ) (x : ℝ) :
    psiVec k ρ c v σ x =
      (v x + (c : ℂ) * (σ x / (k x : ℂ)), σ x + (c : ℂ) * ((ρ x : ℂ) * v x)) := by rfl

/-- Derivative form of `IsStressVelSol`: `ψ'(x) = -i Ω (σ(x)/k(x), ρ(x) v(x))` (`lines 599--602`).
-/
theorem hasDerivAt_psiVec_of_isStressVelSol {k ρ : ℝ → ℝ} {c : ℝ} {Ω : ℂ} {v σ : ℝ → ℂ}
    (hsv : IsStressVelSol k ρ c Ω v σ) (x : ℝ) :
    HasDerivAt (psiVec k ρ c v σ)
      (-Complex.I * Ω * (σ x / (k x : ℂ)), -Complex.I * Ω * ((ρ x : ℂ) * v x)) x :=
  (hsv x).1.prodMk (hsv x).2

private theorem fictitious_pointwise_denom {k ρ : ℝ → ℝ} {c x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hs : localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) :
    (localSoundSpeed k ρ x : ℂ) ≠ 0 ∧ (ρ x : ℂ) ≠ 0 ∧
      (localSoundSpeed k ρ x : ℂ) ^ 2 - (c : ℂ) ^ 2 ≠ 0 ∧
      (k x : ℂ) = (localSoundSpeed k ρ x : ℂ) ^ 2 * (ρ x : ℂ) :=
  ⟨Complex.ofReal_ne_zero.2 (localSoundSpeed_pos hk hρ).ne',
    Complex.ofReal_ne_zero.2 hρ.ne',
    by simpa only [Complex.ofReal_sub, Complex.ofReal_pow] using
      Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hs),
    by exact_mod_cast (by rw [sq_localSoundSpeed hk.le hρ, div_mul_cancel₀ _ hρ.ne'] :
      k x = localSoundSpeed k ρ x ^ 2 * ρ x)⟩

/-- Algebraic ODE rewrite (`lines 603--606`). -/
theorem psiVec_ode_algebra {k ρ : ℝ → ℝ} {c : ℝ} {Ω : ℂ} {v σ : ℝ → ℂ} {x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hs : localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) :
    let s := localSoundSpeed k ρ x;
    let ψ := psiVec k ρ c v σ x;
    -Complex.I * Ω * (σ x / (k x : ℂ)) =
        (Complex.I * Ω * (c : ℂ) / ((s ^ 2 - c ^ 2 : ℝ) : ℂ)) * ψ.1 -
          (Complex.I * Ω * (s ^ 2 : ℂ) / ((s ^ 2 - c ^ 2 : ℝ) : ℂ)) * (ψ.2 / (k x : ℂ)) ∧
      -Complex.I * Ω * ((ρ x : ℂ) * v x) =
        (Complex.I * Ω * (c : ℂ) / ((s ^ 2 - c ^ 2 : ℝ) : ℂ)) * ψ.2 -
          (Complex.I * Ω * (s ^ 2 : ℂ) / ((s ^ 2 - c ^ 2 : ℝ) : ℂ)) * ((ρ x : ℂ) * ψ.1) := by
  intro s ψ
  obtain ⟨hs_ne, hρc, hd, hk_eq⟩ := fictitious_pointwise_denom hk hρ hs
  dsimp only [ψ]; rw [psiVec_apply, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [hk_eq]; dsimp only [s]
  constructor <;> (field_simp [hs_ne, hρc, hd]; ring)

/-- Phase gauge integral `∫ t in 0..x, c / (s(t)^2 - c^2)` (, line 613). -/
def phaseIntegral (k ρ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)

theorem phaseIntegral_def (k ρ : ℝ → ℝ) (c : ℝ) :
    phaseIntegral k ρ c = fun x ↦ ∫ t in (0 : ℝ)..x, c / (localSoundSpeed k ρ t ^ 2 - c ^ 2) :=
  by rfl

@[simp, grind =] theorem phaseIntegral_apply (k ρ : ℝ → ℝ) (c x : ℝ) :
    phaseIntegral k ρ c x = ∫ t in (0 : ℝ)..x, c / (localSoundSpeed k ρ t ^ 2 - c ^ 2) := by rfl

theorem phaseIntegral_zero (k ρ : ℝ → ℝ) (c : ℝ) : phaseIntegral k ρ c 0 = 0 := by
  simp [phaseIntegral_apply]

/-- Phase gauge factor `exp (-i Ω ∫₀ˣ c / (s^2 - c^2))` (, line 613). -/
def phaseFactor (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * Ω * (phaseIntegral k ρ c x : ℂ))

theorem phaseFactor_def (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) :
    phaseFactor k ρ c Ω = fun x ↦ Complex.exp (-Complex.I * Ω * (phaseIntegral k ρ c x : ℂ)) := by
  rfl

@[simp, grind =] theorem phaseFactor_apply (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (x : ℝ) :
    phaseFactor k ρ c Ω x = Complex.exp (-Complex.I * Ω * (phaseIntegral k ρ c x : ℂ)) := by rfl

theorem phaseFactor_zero (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) : phaseFactor k ρ c Ω 0 = 1 := by
  simp [phaseFactor_apply]

theorem phaseFactor_ne_zero (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (x : ℝ) :
    phaseFactor k ρ c Ω x ≠ 0 := Complex.exp_ne_zero _

/-- Continuity of the phase gauge integrand `c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)` on `ℝ`. -/
theorem continuous_phaseIntegrand {k ρ : ℝ → ℝ} (hk : Continuous k) (hρ : Continuous ρ)
    (hρ0 : ∀ t, ρ t ≠ 0) {c : ℝ} (hs : ∀ t, localSoundSpeed k ρ t ^ 2 ≠ c ^ 2) :
    Continuous (fun t : ℝ ↦ c / (localSoundSpeed k ρ t ^ 2 - c ^ 2)) := by
  have hs_cont : Continuous (localSoundSpeed k ρ) := by
    rw [localSoundSpeed_def]; exact (hk.div hρ hρ0).sqrt
  exact continuous_const.div ((hs_cont.pow 2).sub continuous_const) fun t ↦ sub_ne_zero.2 (hs t)

/-- Derivative of `phaseIntegral` via the fundamental theorem of calculus. -/
theorem hasDerivAt_phaseIntegral {k ρ : ℝ → ℝ} (hk : Continuous k) (hρ : Continuous ρ)
    (hρ0 : ∀ t, ρ t ≠ 0) {c : ℝ} (hs : ∀ t, localSoundSpeed k ρ t ^ 2 ≠ c ^ 2) (x : ℝ) :
    HasDerivAt (phaseIntegral k ρ c) (c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) x :=
  ((continuous_phaseIntegrand hk hρ hρ0 hs).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- Derivative of `phaseFactor`: `(phaseFactor)' = (-i Ω c / (s(x)^2 - c^2)) * phaseFactor`. -/
theorem hasDerivAt_phaseFactor {k ρ : ℝ → ℝ} (hk : Continuous k) (hρ : Continuous ρ)
    (hρ0 : ∀ t, ρ t ≠ 0) {c : ℝ} (hs : ∀ t, localSoundSpeed k ρ t ^ 2 ≠ c ^ 2) (Ω : ℂ) (x : ℝ) :
    HasDerivAt (phaseFactor k ρ c Ω)
      ((-Complex.I * Ω * ((c / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ)) *
        phaseFactor k ρ c Ω x) x := by
  simpa only [phaseFactor_def, mul_comm] using
    (((hasDerivAt_phaseIntegral hk hρ hρ0 hs x).ofReal_comp).const_mul (-Complex.I * Ω)).cexp

/-- Forward gauge change of variables `(v, σ) ↦ (V, S)` (, lines 610--614). -/
def fictitiousTransform (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun x ↦ (v x + (c : ℂ) * (σ x / (k x : ℂ))) * phaseFactor k ρ c Ω x,
   fun x ↦ (σ x + (c : ℂ) * ((ρ x : ℂ) * v x)) * phaseFactor k ρ c Ω x)

theorem fictitiousTransform_def (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ) :
    fictitiousTransform k ρ c Ω v σ =
      (fun x ↦ (v x + (c : ℂ) * (σ x / (k x : ℂ))) * phaseFactor k ρ c Ω x,
       fun x ↦ (σ x + (c : ℂ) * ((ρ x : ℂ) * v x)) * phaseFactor k ρ c Ω x) := by rfl

@[simp, grind =] theorem fictitiousTransform_fst (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ)
    (x : ℝ) :
    (fictitiousTransform k ρ c Ω v σ).1 x =
      (v x + (c : ℂ) * (σ x / (k x : ℂ))) * phaseFactor k ρ c Ω x := by rfl

@[simp, grind =] theorem fictitiousTransform_snd (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (v σ : ℝ → ℂ)
    (x : ℝ) :
    (fictitiousTransform k ρ c Ω v σ).2 x =
      (σ x + (c : ℂ) * ((ρ x : ℂ) * v x)) * phaseFactor k ρ c Ω x := by rfl

/-- Inverse gauge transformation `(V, S) ↦ (v, σ)` (, lines 629--639). -/
def invFictitiousTransform (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun x ↦ (V x - (c : ℂ) * (S x / (k x : ℂ))) *
      ((localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ) *
      (phaseFactor k ρ c Ω x)⁻¹,
   fun x ↦ (S x - (c : ℂ) * ((ρ x : ℂ) * V x)) *
      ((localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ) *
      (phaseFactor k ρ c Ω x)⁻¹)

theorem invFictitiousTransform_def (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ) :
    invFictitiousTransform k ρ c Ω V S =
      (fun x ↦ (V x - (c : ℂ) * (S x / (k x : ℂ))) *
          ((localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ) *
          (phaseFactor k ρ c Ω x)⁻¹,
       fun x ↦ (S x - (c : ℂ) * ((ρ x : ℂ) * V x)) *
          ((localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ) *
          (phaseFactor k ρ c Ω x)⁻¹) := by rfl

@[simp, grind =] theorem invFictitiousTransform_fst (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ)
    (x : ℝ) :
    (invFictitiousTransform k ρ c Ω V S).1 x =
      (V x - (c : ℂ) * (S x / (k x : ℂ))) *
        ((localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ) *
        (phaseFactor k ρ c Ω x)⁻¹ := by rfl

@[simp, grind =] theorem invFictitiousTransform_snd (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ)
    (x : ℝ) :
    (invFictitiousTransform k ρ c Ω V S).2 x =
      (S x - (c : ℂ) * ((ρ x : ℂ) * V x)) *
        ((localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ) *
        (phaseFactor k ρ c Ω x)⁻¹ := by rfl

/-- Left inverse `invFictitiousTransform (fictitiousTransform (v, σ)) = (v, σ)`. -/
theorem invFictitiousTransform_fictitiousTransform {k ρ : ℝ → ℝ} (hk : ∀ x, 0 < k x)
    (hρ : ∀ x, 0 < ρ x) {c : ℝ} (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ)
    (v σ : ℝ → ℂ) :
    let P := fictitiousTransform k ρ c Ω v σ
    invFictitiousTransform k ρ c Ω P.1 P.2 = (v, σ) := by
  ext x <;> dsimp only <;>
    simp only [invFictitiousTransform_fst, invFictitiousTransform_snd,
      fictitiousTransform_fst, fictitiousTransform_snd] <;>
    · obtain ⟨hs_ne, hρc, hd, hk_eq⟩ := fictitious_pointwise_denom (hk x) (hρ x) (hs x)
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, hk_eq]
      field_simp [hs_ne, hρc, phaseFactor_ne_zero k ρ c Ω x, hd]; ring

/-- Right inverse `fictitiousTransform (invFictitiousTransform (V, S)) = (V, S)`. -/
theorem fictitiousTransform_invFictitiousTransform {k ρ : ℝ → ℝ} (hk : ∀ x, 0 < k x)
    (hρ : ∀ x, 0 < ρ x) {c : ℝ} (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ)
    (V S : ℝ → ℂ) :
    let p := invFictitiousTransform k ρ c Ω V S
    fictitiousTransform k ρ c Ω p.1 p.2 = (V, S) := by
  ext x <;> dsimp only <;>
    simp only [fictitiousTransform_fst, fictitiousTransform_snd,
      invFictitiousTransform_fst, invFictitiousTransform_snd] <;>
    · obtain ⟨hs_ne, hρc, hd, hk_eq⟩ := fictitious_pointwise_denom (hk x) (hρ x) (hs x)
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, hk_eq]
      field_simp [hs_ne, hρc, phaseFactor_ne_zero k ρ c Ω x, hd]; ring

/-- Fictitious non-modulated spatial ODE system (, `lines 616--625`). -/
def IsFictitiousSol (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, HasDerivAt V (-Complex.I * Ω * (S x / (fictitiousStiff k ρ c x : ℂ))) x ∧
    HasDerivAt S (-Complex.I * Ω * ((fictitiousDensity k ρ c x : ℂ) * V x)) x

theorem isFictitiousSol_def (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ) :
    IsFictitiousSol k ρ c Ω V S = ∀ x : ℝ,
      HasDerivAt V (-Complex.I * Ω * (S x / (fictitiousStiff k ρ c x : ℂ))) x ∧
      HasDerivAt S (-Complex.I * Ω * ((fictitiousDensity k ρ c x : ℂ) * V x)) x := by rfl

@[simp, grind =] theorem isFictitiousSol_iff (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ) :
    IsFictitiousSol k ρ c Ω V S ↔ ∀ x : ℝ,
      HasDerivAt V (-Complex.I * Ω * (S x / (fictitiousStiff k ρ c x : ℂ))) x ∧
      HasDerivAt S (-Complex.I * Ω * ((fictitiousDensity k ρ c x : ℂ) * V x)) x := by rfl

private theorem fictitious_ode_algebra {k ρ : ℝ → ℝ} {c : ℝ} {Ω : ℂ} {v σ : ℝ → ℂ} {x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hs : localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) :
    let P := fictitiousTransform k ρ c Ω v σ;
    -Complex.I * Ω * (P.2 x / (fictitiousStiff k ρ c x : ℂ)) =
        (-Complex.I * Ω * (σ x / (k x : ℂ)) +
          (-Complex.I * Ω * ((c / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ)) *
            (v x + (c : ℂ) * (σ x / (k x : ℂ)))) * phaseFactor k ρ c Ω x ∧
      -Complex.I * Ω * ((fictitiousDensity k ρ c x : ℂ) * P.1 x) =
        (-Complex.I * Ω * ((ρ x : ℂ) * v x) +
          (-Complex.I * Ω * ((c / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ)) *
            (σ x + (c : ℂ) * ((ρ x : ℂ) * v x))) * phaseFactor k ρ c Ω x := by
  intro P
  obtain ⟨hs_ne, hρc, hd, hk_eq⟩ := fictitious_pointwise_denom hk hρ hs
  dsimp only [P]
  rw [fictitiousTransform_fst, fictitiousTransform_snd, fictitiousStiff_apply,
    fictitiousDensity_apply]
  push_cast; rw [hk_eq]
  constructor <;> (field_simp [hs_ne, hρc, hd]; ring)

/-- **Main forward equivalence**: `fictitiousTransform k ρ c Ω v σ` solves
`IsFictitiousSol` iff `(v, σ)` solves `IsStressVelSol`. -/
theorem isFictitiousSol_fictitiousTransform_iff {k ρ : ℝ → ℝ} (hkc : Continuous k)
    (hρc : Continuous ρ) (hk : ∀ x, 0 < k x) (hρ : ∀ x, 0 < ρ x) {c : ℝ}
    (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ) (v σ : ℝ → ℂ) :
    let P := fictitiousTransform k ρ c Ω v σ
    IsFictitiousSol k ρ c Ω P.1 P.2 ↔ IsStressVelSol k ρ c Ω v σ := by
  intro P
  have hρ0 : ∀ t, ρ t ≠ 0 := fun t ↦ (hρ t).ne'
  have hE := phaseFactor_ne_zero k ρ c Ω
  have hEd := fun x ↦ hasDerivAt_phaseFactor hkc hρc hρ0 hs Ω x
  have hEd_inv : ∀ x, HasDerivAt (fun y ↦ (phaseFactor k ρ c Ω y)⁻¹)
      ((Complex.I * Ω * ((c / (localSoundSpeed k ρ x ^ 2 - c ^ 2) : ℝ) : ℂ)) *
        (phaseFactor k ρ c Ω x)⁻¹) x := fun x ↦ by
    have hinv : (fun y ↦ (phaseFactor k ρ c Ω y)⁻¹) =
        fun y ↦ Complex.exp (Complex.I * Ω * (phaseIntegral k ρ c y : ℂ)) := funext fun y ↦ by
      rw [phaseFactor_apply, ← Complex.exp_neg]; congr 1; ring
    rw [hinv]
    refine (((hasDerivAt_phaseIntegral hkc hρc hρ0 hs x).ofReal_comp).const_mul
      (Complex.I * Ω)).cexp.congr_deriv ?_
    rw [phaseFactor_apply, ← Complex.exp_neg]; ring_nf
  have hprod1 : (fun y ↦ v y + (c : ℂ) * (σ y / (k y : ℂ))) =
      fun y ↦ P.1 y * (phaseFactor k ρ c Ω y)⁻¹ := funext fun y ↦ by
    dsimp only [P]; rw [fictitiousTransform_fst, mul_assoc, mul_inv_cancel₀ (hE y), mul_one]
  have hprod2 : (fun y ↦ σ y + (c : ℂ) * ((ρ y : ℂ) * v y)) =
      fun y ↦ P.2 y * (phaseFactor k ρ c Ω y)⁻¹ := funext fun y ↦ by
    dsimp only [P]; rw [fictitiousTransform_snd, mul_assoc, mul_inv_cancel₀ (hE y), mul_one]
  constructor
  · intro hfict x
    have ha := fictitious_ode_algebra (hk x) (hρ x) (hs x) (Ω := Ω) (v := v) (σ := σ)
    refine ⟨?_, ?_⟩
    · rw [hprod1]; refine ((hfict x).1.fun_mul (hEd_inv x)).congr_deriv ?_
      rw [ha.1]; dsimp only [P]; rw [fictitiousTransform_fst]; field_simp [hE x]; ring
    · rw [hprod2]; refine ((hfict x).2.fun_mul (hEd_inv x)).congr_deriv ?_
      rw [ha.2]; dsimp only [P]; rw [fictitiousTransform_snd]; field_simp [hE x]; ring
  · intro hsv x
    have ha := fictitious_ode_algebra (hk x) (hρ x) (hs x) (Ω := Ω) (v := v) (σ := σ)
    exact ⟨((hsv x).1.fun_mul (hEd x)).congr_deriv (by rw [ha.1]; ring),
      ((hsv x).2.fun_mul (hEd x)).congr_deriv (by rw [ha.2]; ring)⟩

/-- **Main inverse equivalence**: `invFictitiousTransform k ρ c Ω V S` solves
`IsStressVelSol` iff `(V, S)` solves `IsFictitiousSol`. -/
theorem isStressVelSol_invFictitiousTransform_iff {k ρ : ℝ → ℝ} (hkc : Continuous k)
    (hρc : Continuous ρ) (hk : ∀ x, 0 < k x) (hρ : ∀ x, 0 < ρ x) {c : ℝ}
    (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ) (V S : ℝ → ℂ) :
    let p := invFictitiousTransform k ρ c Ω V S
    IsStressVelSol k ρ c Ω p.1 p.2 ↔ IsFictitiousSol k ρ c Ω V S := by
  intro p
  have hiff := isFictitiousSol_fictitiousTransform_iff hkc hρc hk hρ hs Ω p.1 p.2
  have hinv := fictitiousTransform_invFictitiousTransform hk hρ hs Ω V S
  dsimp only at hiff; rw [congrArg Prod.fst hinv, congrArg Prod.snd hinv] at hiff; exact hiff.symm

/-- **Exact bijection (, line 627)** between eigenmodes of the progressively
modulated medium and eigenmodes of the fictitious non-modulated medium. -/
def fictitiousSolEquiv {k ρ : ℝ → ℝ} (hkc : Continuous k) (hρc : Continuous ρ)
    (hk : ∀ x, 0 < k x) (hρ : ∀ x, 0 < ρ x) {c : ℝ}
    (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ) :
    {p : (ℝ → ℂ) × (ℝ → ℂ) // IsStressVelSol k ρ c Ω p.1 p.2} ≃
      {P : (ℝ → ℂ) × (ℝ → ℂ) // IsFictitiousSol k ρ c Ω P.1 P.2} where
  toFun p := ⟨fictitiousTransform k ρ c Ω p.1.1 p.1.2,
    (isFictitiousSol_fictitiousTransform_iff hkc hρc hk hρ hs Ω p.1.1 p.1.2).2 p.2⟩
  invFun P := ⟨invFictitiousTransform k ρ c Ω P.1.1 P.1.2,
    (isStressVelSol_invFictitiousTransform_iff hkc hρc hk hρ hs Ω P.1.1 P.1.2).2 P.2⟩
  left_inv p := Subtype.ext (invFictitiousTransform_fictitiousTransform hk hρ hs Ω p.1.1 p.1.2)
  right_inv P := Subtype.ext (fictitiousTransform_invFictitiousTransform hk hρ hs Ω P.1.1 P.1.2)

@[simp] theorem coe_fictitiousSolEquiv {k ρ : ℝ → ℝ} (hkc : Continuous k) (hρc : Continuous ρ)
    (hk : ∀ x, 0 < k x) (hρ : ∀ x, 0 < ρ x) {c : ℝ}
    (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ)
    (p : {p : (ℝ → ℂ) × (ℝ → ℂ) // IsStressVelSol k ρ c Ω p.1 p.2}) :
    (fictitiousSolEquiv hkc hρc hk hρ hs Ω p).1 =
      fictitiousTransform k ρ c Ω p.1.1 p.1.2 := by rfl

@[simp] theorem coe_fictitiousSolEquiv_symm {k ρ : ℝ → ℝ} (hkc : Continuous k)
    (hρc : Continuous ρ) (hk : ∀ x, 0 < k x) (hρ : ∀ x, 0 < ρ x) {c : ℝ}
    (hs : ∀ x, localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) (Ω : ℂ)
    (P : {P : (ℝ → ℂ) × (ℝ → ℂ) // IsFictitiousSol k ρ c Ω P.1 P.2}) :
    ((fictitiousSolEquiv hkc hρc hk hρ hs Ω).symm P).1 =
      invFictitiousTransform k ρ c Ω P.1.1 P.1.2 := by rfl

/-- Time-dependent modulated velocity reconstruction formula (, `lines 629--639`). -/
theorem progWaveAnsatz_invFictitiousTransform_eq (k ρ : ℝ → ℝ) (c : ℝ) (Ω : ℂ) (V S : ℝ → ℂ)
    (x t : ℝ) :
    let x_t := x - c * t
    progWaveAnsatz c Ω (invFictitiousTransform k ρ c Ω V S).1 x t =
      (V x_t - (c : ℂ) * (S x_t / (k x_t : ℂ))) *
        ((localSoundSpeed k ρ x_t ^ 2 / (localSoundSpeed k ρ x_t ^ 2 - c ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * Ω * ((t : ℂ) - (phaseIntegral k ρ c x_t : ℂ))) := by
  intro x_t
  rw [progWaveAnsatz_apply, invFictitiousTransform_fst, phaseFactor_apply, ← Complex.exp_neg,
    mul_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; ring

end StressVelocityAndFictitious

end

end Papers.arxiv_2211_06294
