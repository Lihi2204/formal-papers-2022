module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2212_11280.LimitingTranscritical
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth Local Transcritical Bifurcation Branches, `(ii.52)` Sufficiency, and
Formalization Note #5

Local `C^∞` Crandall-Rabinowitz / Implicit Function Theorem transcritical bifurcation branches at
`(lamCrit2x2, (1, 1))`, second-order derivative formulas, `(ii.52)` backward-bifurcation parameter
sufficiency for `Φ` (`(ii.41)`), duality transfer to `Ψ` (`(ii.42)`), and formal disproofs for
Formalization Note #5 (`LG-MH-Z4.tex:2080–2097`) in Section 2.5 (`\label{th2.7}`,
`(ii.49)`–`(ii.52)`) of `arXiv:2212.11280v1`, proved under standard Lean axioms. -/

public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral Real Set Topology
open scoped ContDiff

/-! ### 1. Hadamard Desingularization and Exact Second-Order Derivatives of `Φ` -/

/-- Hadamard desingularization `∫ t in 0..1, ∂_x Φ(λ, 1 + t * (x - 1))` of `phiLim2x2`. -/
noncomputable def phiHadamard (A₁ A₂ B₁ B₂ lam x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, phiLim2x2Deriv A₁ A₂ B₁ B₂ lam (1 + t * (x - 1))

theorem phiHadamard_def (A₁ A₂ B₁ B₂ lam x : ℝ) :
    phiHadamard A₁ A₂ B₁ B₂ lam x =
      ∫ t in (0 : ℝ)..1, phiLim2x2Deriv A₁ A₂ B₁ B₂ lam (1 + t * (x - 1)) := by rfl

@[simp] theorem phiHadamard_one (A₁ A₂ B₁ B₂ lam : ℝ) :
    phiHadamard A₁ A₂ B₁ B₂ lam 1 = phiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1 := by simp [phiHadamard]

private lemma contDiff_phiLim2x2Deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₁ A₂ B₁ B₂ : ℝ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) {l y : E → ℝ}
    (hl : ContDiff ℝ (⊤ : ℕ∞) l) (hy : ContDiff ℝ (⊤ : ℕ∞) y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ (l p) (y p)) := by
  let Efn : E → ℝ := fun p ↦ exp ((1 - y p) * l p * A₁)
  let Dfn : E → ℝ := fun p ↦ B₁ * Efn p + B₂
  have hE : ContDiff ℝ (⊤ : ℕ∞) Efn := (((contDiff_const.sub hy).mul hl).mul contDiff_const).exp
  have hD : ContDiff ℝ (⊤ : ℕ∞) Dfn := (contDiff_const.mul hE).add contDiff_const
  have hD_ne : ∀ p, Dfn p ≠ 0 := fun p ↦ (add_pos (mul_pos hB₁ (exp_pos _)) hB₂).ne'
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ B₂ * (Efn p - 1) / Dfn p * l p * B₁) :=
    (((contDiff_const.mul (hE.sub contDiff_const)).div hD hD_ne).mul hl).mul contDiff_const
  have hHx : ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ -(l p ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * Efn p) / Dfn p ^ 2) :=
    (((((hl.pow 2).mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
      contDiff_const |>.mul hE).neg.div (hD.pow 2) (fun p ↦ pow_ne_zero 2 (hD_ne p))
  have hExp : ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ A₂ * exp (B₂ * (Efn p - 1) / Dfn p * l p * B₁)) :=
    contDiff_const.mul hH.exp
  have hMain : ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ A₂ * exp (B₂ * (Efn p - 1) / Dfn p * l p * B₁) + A₁ +
        y p * A₂ * exp (B₂ * (Efn p - 1) / Dfn p * l p * B₁) *
          (-(l p ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * Efn p) / Dfn p ^ 2)) :=
    (hExp.add contDiff_const).add (((hy.mul contDiff_const).mul hH.exp).mul hHx)
  simpa only [phiLim2x2Deriv_apply] using hMain

/-- Smoothness (`C^∞`) of `(x, lam) ↦ phiHadamard A₁ A₂ B₁ B₂ lam x` on `ℝ × ℝ`. -/
theorem contDiff_phiHadamard {A₁ A₂ B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ ↦ phiHadamard A₁ A₂ B₁ B₂ u.2 u.1) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ p.1.2 (1 + p.2 * (p.1.1 - 1))) :=
    contDiff_phiLim2x2Deriv_comp A₁ A₂ B₁ B₂ hB₁ hB₂ (contDiff_snd.comp contDiff_fst)
      (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub contDiff_const)))
  simpa only [phiHadamard_def] using hF.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)

/-- Hadamard factorization `(x - 1) * phiHadamard A₁ A₂ B₁ B₂ lam x = phiLim2x2 A₁ A₂ B₁ B₂ lam x`.
-/
theorem sub_one_mul_phiHadamard {A₁ A₂ B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (lam x : ℝ) :
    (x - 1) * phiHadamard A₁ A₂ B₁ B₂ lam x = phiLim2x2 A₁ A₂ B₁ B₂ lam x := by
  have hcont : Continuous (fun t : ℝ ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ lam (1 + t * (x - 1))) :=
    (contDiff_phiLim2x2Deriv_comp A₁ A₂ B₁ B₂ hB₁ hB₂ contDiff_const
      (contDiff_const.add (contDiff_id.mul contDiff_const))).continuous
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (x - 1) * phiLim2x2Deriv A₁ A₂ B₁ B₂ lam (1 + t * (x - 1)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hcont).intervalIntegrable 0 1
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s ↦ phiLim2x2 A₁ A₂ B₁ B₂ lam (1 + s * (x - 1)))
      ((x - 1) * phiLim2x2Deriv A₁ A₂ B₁ B₂ lam (1 + t * (x - 1))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * (x - 1)) (x - 1) t :=
      (((hasDerivAt_id' t).mul_const (x - 1)).const_add 1).congr_deriv (by ring)
    exact ((hasDerivAt_phiLim2x2 hB₁ hB₂ lam (1 + t * (x - 1))).comp t hlin).congr_deriv (by ring)
  rw [phiHadamard_def, ← integral_const_mul, integral_eq_sub_of_hasDerivAt hd hint]
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel, phiLim2x2_one, sub_zero]

/-- Zero equivalence `phiLim2x2 ... lam x = 0 ↔ x = 1 ∨ phiHadamard ... lam x = 0`. -/
theorem phiLim2x2_eq_zero_iff_phiHadamard {A₁ A₂ B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (lam x : ℝ) :
    phiLim2x2 A₁ A₂ B₁ B₂ lam x = 0 ↔ x = 1 ∨ phiHadamard A₁ A₂ B₁ B₂ lam x = 0 := by
  rw [← sub_one_mul_phiHadamard hB₁ hB₂ lam x, mul_eq_zero, sub_eq_zero]

/-- Exact closed-form second spatial derivative `∂²Φ/∂x²(λ, 1)` (`LG-MH-Z4.tex:2024`). -/
noncomputable def phiSecondDerivXX (A₁ A₂ B₁ B₂ lam : ℝ) : ℝ :=
  lam ^ 2 * (A₁ * A₂ * B₁ * B₂ / (B₁ + B₂) ^ 2) *
    ((B₁ + B₂) * (lam * A₁ - 2) + lam * A₁ * B₁ * (lam * B₂ - 2))

/-- Exact spatial second derivative `HasDerivAt (phiLim2x2Deriv ... lam) (phiSecondDerivXX ...) 1`
matching `LG-MH-Z4.tex:2024`. -/
theorem hasDerivAt_phiLim2x2Deriv_x_one {A₁ A₂ B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (lam : ℝ) :
    HasDerivAt (fun x ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ lam x)
      (phiSecondDerivXX A₁ A₂ B₁ B₂ lam) 1 := by
  have hB : B₁ + B₂ ≠ 0 := (add_pos hB₁ hB₂).ne'
  have hfn : (fun x ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ lam x) = fun x ↦
      let E := exp ((1 - x) * lam * A₁); let D := B₁ * E + B₂
      let H := B₂ * (E - 1) / D * lam * B₁
      let Hx := -(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * E) / D ^ 2
      A₂ * exp H + A₁ + x * A₂ * exp H * Hx := funext fun x ↦ phiLim2x2Deriv_apply _ _ _ _ _ x
  rw [hfn, phiSecondDerivXX]
  have hE : HasDerivAt (fun x ↦ exp ((1 - x) * lam * A₁)) (-(lam * A₁)) 1 := by
    have ha : HasDerivAt (fun x ↦ (1 - x) * lam * A₁) (-(lam * A₁)) 1 := by
      simpa using (((hasDerivAt_const 1 (1 : ℝ)).fun_sub (hasDerivAt_id' 1)).mul_const
        lam).mul_const A₁
    simpa using ha.exp
  have hD : HasDerivAt (fun x ↦ B₁ * exp ((1 - x) * lam * A₁) + B₂) (-(B₁ * lam * A₁)) 1 :=
    ((hE.const_mul B₁).add_const B₂).congr_deriv (by ring)
  have hD1 : B₁ * exp ((1 - (1 : ℝ)) * lam * A₁) + B₂ = B₁ + B₂ := by simp
  have hH_val : B₂ * (exp ((1 - (1 : ℝ)) * lam * A₁) - 1) /
      (B₁ * exp ((1 - (1 : ℝ)) * lam * A₁) + B₂) * lam * B₁ = 0 := by simp
  set hx0 : ℝ := -(lam ^ 2 * A₁ * B₁ * B₂ / (B₁ + B₂))
  have hH : HasDerivAt (fun x ↦ B₂ * (exp ((1 - x) * lam * A₁) - 1) /
      (B₁ * exp ((1 - x) * lam * A₁) + B₂) * lam * B₁) hx0 1 := by
    have hq := (((hE.sub_const 1).const_mul B₂).fun_div hD (hD1 ▸ hB)).mul_const lam |>.mul_const B₁
    simp only [sub_self, zero_mul, exp_zero, mul_one] at hq
    exact hq.congr_deriv (by dsimp only [hx0]; field_simp [hB]; ring)
  have hexpH : HasDerivAt (fun x ↦ exp (B₂ * (exp ((1 - x) * lam * A₁) - 1) /
      (B₁ * exp ((1 - x) * lam * A₁) + B₂) * lam * B₁)) hx0 1 := by simpa [hH_val] using hH.exp
  set hxx0 : ℝ := -(lam ^ 3 * A₁ ^ 2 * B₁ * B₂ * (B₁ - B₂) / (B₁ + B₂) ^ 2)
  have hHx : HasDerivAt (fun x ↦ -(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) *
      exp ((1 - x) * lam * A₁)) / (B₁ * exp ((1 - x) * lam * A₁) + B₂) ^ 2) hxx0 1 := by
    have hD2 : HasDerivAt (fun x ↦ (B₁ * exp ((1 - x) * lam * A₁) + B₂) ^ 2)
        (2 * (B₁ + B₂) * (-(B₁ * lam * A₁))) 1 := by
      have hp := hD.pow 2
      simp only [sub_self, zero_mul, exp_zero, mul_one] at hp
      exact hp.congr_deriv (by ring)
    have hnum : HasDerivAt (fun x ↦ -(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) *
        exp ((1 - x) * lam * A₁))) (lam ^ 3 * A₁ ^ 2 * B₁ * B₂ * (B₁ + B₂)) 1 := by
      have hc := hE.const_mul (-(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂)))
      simpa only [mul_neg, neg_mul] using hc.congr_deriv (by ring)
    have hd := hnum.fun_div hD2 (by simp [hB])
    simp only [sub_self, zero_mul, exp_zero, mul_one] at hd
    exact hd.congr_deriv (by dsimp only [hxx0]; field_simp [hB]; ring)
  have hHx1 : -(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * exp ((1 - (1 : ℝ)) * lam * A₁)) /
      (B₁ * exp ((1 - (1 : ℝ)) * lam * A₁) + B₂) ^ 2 = hx0 := by
    simp only [sub_self, zero_mul, exp_zero, mul_one, hx0]; field_simp [hB]
  have hterm := (((hasDerivAt_id' 1).mul_const A₂).fun_mul hexpH).fun_mul hHx
  have hmain := ((hexpH.const_mul A₂).add_const A₁).add hterm
  simp only [one_mul, hH_val, exp_zero, mul_one, hHx1] at hmain
  exact hmain.congr_deriv (by dsimp only [hx0, hxx0]; field_simp [hB]; ring)

/-- Mixed partial derivative `∂²Φ/(∂λ ∂x)(λ, 1) = ∂_λ(phiLim2x2Deriv ... · 1)(λ)`
(`LG-MH-Z4.tex:2027`). -/
theorem hasDerivAt_phiLim2x2Deriv_lam_one {A₁ A₂ B₁ B₂ : ℝ} (hB : B₁ + B₂ ≠ 0) (lam : ℝ) :
    HasDerivAt (fun l ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ l 1)
      (-2 * lam * A₁ * A₂ * B₁ * B₂ / (B₁ + B₂)) lam := by
  have hfn : (fun l ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ l 1) =
      fun l ↦ A₁ + A₂ - l ^ 2 * (A₁ * A₂ * B₁ * B₂ / (B₁ + B₂)) :=
    funext fun l ↦ phiLim2x2Deriv_one hB l
  rw [hfn]
  exact ((hasDerivAt_const lam (A₁ + A₂)).sub
    ((hasDerivAt_pow 2 lam).mul_const (A₁ * A₂ * B₁ * B₂ / (B₁ + B₂)))).congr_deriv
    (by field_simp [hB]; ring)

/-- Derivative `∂Φ/∂λ(λ, 1) = 0` (`LG-MH-Z4.tex:2014`). -/
theorem hasDerivAt_phiLim2x2_lam_one (A₁ A₂ B₁ B₂ lam : ℝ) :
    HasDerivAt (fun l ↦ phiLim2x2 A₁ A₂ B₁ B₂ l 1) 0 lam := by
  have hfn : (fun l ↦ phiLim2x2 A₁ A₂ B₁ B₂ l 1) = fun _ ↦ 0 :=
    funext fun l ↦ phiLim2x2_one A₁ A₂ B₁ B₂ l
  rw [hfn]; exact hasDerivAt_const lam (0 : ℝ)

/-- Spatial derivative `HasDerivAt (phiHadamard ... lam) ((1 / 2) * phiSecondDerivXX ...) 1`. -/
theorem hasDerivAt_phiHadamard_x_one {A₁ A₂ B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (lam : ℝ) :
    HasDerivAt (fun x ↦ phiHadamard A₁ A₂ B₁ B₂ lam x)
      ((1 / 2) * phiSecondDerivXX A₁ A₂ B₁ B₂ lam) 1 := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ phiLim2x2Deriv A₁ A₂ B₁ B₂ lam (1 + t * (x - 1))
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F.uncurry :=
    contDiff_phiLim2x2Deriv_comp A₁ A₂ B₁ B₂ hB₁ hB₂ contDiff_const
      (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (x₀ := 1) Filter.univ_mem
    (hF_cd.of_le (by simp)).contDiffOn
  have hpt : ∀ t : ℝ, fderiv ℝ (fun x ↦ F x t) 1 =
      (t * phiSecondDerivXX A₁ A₂ B₁ B₂ lam) • ContinuousLinearMap.id ℝ ℝ := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + t * (x - 1)) t 1 :=
      (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul t).const_add 1 |>.congr_deriv (by ring)
    have hphi_at : HasDerivAt (phiLim2x2Deriv A₁ A₂ B₁ B₂ lam)
        (phiSecondDerivXX A₁ A₂ B₁ B₂ lam) (1 + t * (1 - 1)) := by
      simpa only [sub_self, mul_zero, add_zero] using
        hasDerivAt_phiLim2x2Deriv_x_one (A₁ := A₁) (A₂ := A₂) hB₁ hB₂ lam
    have hd : HasDerivAt (fun x ↦ F x t) (t * phiSecondDerivXX A₁ A₂ B₁ B₂ lam) 1 :=
      (hphi_at.comp 1 hlin).congr_deriv (by ring)
    rw [hd.hasFDerivAt.fderiv]
    ext; simp [smul_eq_mul, mul_comm]
  have hint : ∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F x t) 1 =
      ((1 / 2) * phiSecondDerivXX A₁ A₂ B₁ B₂ lam) • ContinuousLinearMap.id ℝ ℝ := by
    simp_rw [hpt, intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const,
      integral_id]; norm_num
  rw [hint] at hfd
  have hres : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, F x t)
      ((1 / 2) * phiSecondDerivXX A₁ A₂ B₁ B₂ lam) 1 := by
    simpa using hfd.hasDerivAt
  simpa only [phiHadamard_def, F] using hres

/-! ### 2. `C^∞` Local Transcritical Branch for `Φ` (`(ii.41)`) and `(ii.52)` Sufficiency -/

/-- Bifurcation slope formula `λ₁` for `Φ(λ, x) = 0` at a critical parameter `λ₀` (`(ii.51)`). -/
noncomputable def phiBranchSlopeAt (A₁ _A₂ B₁ B₂ lam₀ : ℝ) : ℝ :=
  lam₀ / (4 * (B₁ + B₂)) *
    ((B₁ + B₂) * (lam₀ * A₁ - 2) + lam₀ * A₁ * B₁ * (lam₀ * B₂ - 2))

/-- First-order transcritical bifurcation slope `λ₁` for `Φ` at `lamCrit2x2` (`(ii.51)`). -/
noncomputable def lam₁_phi (A₁ A₂ B₁ B₂ : ℝ) : ℝ :=
  phiBranchSlopeAt A₁ A₂ B₁ B₂ (lamCrit2x2 A₁ A₂ B₁ B₂)

theorem lam₁_phi_def (A₁ A₂ B₁ B₂ : ℝ) :
    lam₁_phi A₁ A₂ B₁ B₂ =
      let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
      lam₀ / (4 * (B₁ + B₂)) *
        ((B₁ + B₂) * (lam₀ * A₁ - 2) + lam₀ * A₁ * B₁ * (lam₀ * B₂ - 2)) := by rfl

private lemma fderiv_phiHadamard_data {A₁ A₂ B₁ B₂ lam₀ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam₀ : lam₀ ≠ 0) :
    let g : ℝ × ℝ → ℝ := fun u ↦ phiHadamard A₁ A₂ B₁ B₂ u.2 u.1
    (fderiv ℝ g (1, lam₀) ∘L .inr ℝ ℝ ℝ).IsInvertible ∧
      -(fderiv ℝ g (1, lam₀) ∘L .inr ℝ ℝ ℝ).inverse ∘L (fderiv ℝ g (1, lam₀) ∘L .inl ℝ ℝ ℝ) =
        (phiBranchSlopeAt A₁ A₂ B₁ B₂ lam₀) • ContinuousLinearMap.id ℝ ℝ := by
  intro g
  set dx := (1 / 2) * phiSecondDerivXX A₁ A₂ B₁ B₂ lam₀
  set dl := -2 * lam₀ * A₁ * A₂ * B₁ * B₂ / (B₁ + B₂)
  have hB : B₁ + B₂ ≠ 0 := (add_pos hB₁ hB₂).ne'
  have hdl_ne : dl ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) hlam₀) hA₁.ne') hA₂.ne') hB₁.ne') hB₂.ne') hB
  have hfd : HasFDerivAt g (fderiv ℝ g (1, lam₀)) (1, lam₀) :=
    ((contDiff_phiHadamard hB₁ hB₂).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hdx_in : HasDerivAt (fun x : ℝ ↦ (x, lam₀)) (1, 0) 1 :=
    (hasDerivAt_id' (1 : ℝ)).prodMk (hasDerivAt_const (1 : ℝ) lam₀)
  have hdx_fd' : HasDerivAt (fun x ↦ g (x, lam₀)) (fderiv ℝ g (1, lam₀) (1, 0)) 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, lam₀)) 1 hfd hdx_in
  have hdl_fd' : HasDerivAt (fun l ↦ g (1, l)) (fderiv ℝ g (1, lam₀) (0, 1)) lam₀ :=
    hfd.comp_hasDerivAt lam₀ ((hasDerivAt_const lam₀ (1 : ℝ)).prodMk (hasDerivAt_id' lam₀))
  have heq1 : fderiv ℝ g (1, lam₀) (1, 0) = dx :=
    hdx_fd'.unique (hasDerivAt_phiHadamard_x_one hB₁ hB₂ lam₀)
  have heq2 : fderiv ℝ g (1, lam₀) (0, 1) = dl := hdl_fd'.unique <| by
    simpa only [g, phiHadamard_one] using hasDerivAt_phiLim2x2Deriv_lam_one hB lam₀
  have hL : fderiv ℝ g (1, lam₀) ∘L .inl ℝ ℝ ℝ = dx • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [ContinuousLinearMap.inl_apply, heq1]
  have hR : fderiv ℝ g (1, lam₀) ∘L .inr ℝ ℝ ℝ = dl • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [ContinuousLinearMap.inr_apply, heq2]
  have hinv_L : (fderiv ℝ g (1, lam₀) ∘L .inr ℝ ℝ ℝ) ∘L (dl⁻¹ • ContinuousLinearMap.id ℝ ℝ) =
      .id ℝ ℝ := by rw [hR]; ext; simp [hdl_ne]
  have hinv_R : (dl⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L (fderiv ℝ g (1, lam₀) ∘L .inr ℝ ℝ ℝ) =
      .id ℝ ℝ := by rw [hR]; ext; simp [hdl_ne]
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hinv_L hinv_R, ?_⟩
  rw [ContinuousLinearMap.inverse_eq hinv_L hinv_R, hL]
  ext; simp only [neg_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  dsimp only [dx, dl, phiSecondDerivXX, phiBranchSlopeAt]
  field_simp [hB, hlam₀, hA₁.ne', hA₂.ne', hB₁.ne', hB₂.ne']; ring

private noncomputable def phiBifBranchAt {A₁ A₂ B₁ B₂ lam₀ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam₀ : lam₀ ≠ 0) : ℝ → ℝ :=
  ((contDiff_phiHadamard (A₁ := A₁) (A₂ := A₂) hB₁ hB₂).contDiffAt
    (x := (1, lam₀))).implicitFunction (by simp)
    (fderiv_phiHadamard_data hA₁ hA₂ hB₁ hB₂ hlam₀).1

private lemma phiHadamard_zero_of_sq {A₁ A₂ B₁ B₂ lam₀ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hsq : lam₀ ^ 2 = (lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2) :
    phiHadamard A₁ A₂ B₁ B₂ lam₀ 1 = 0 := by
  have hB : B₁ + B₂ ≠ 0 := (add_pos hB₁ hB₂).ne'
  rw [phiHadamard_one, phiLim2x2Deriv_one hB, hsq, lamCrit2x2_sq hA₁ hA₂ hB₁ hB₂]
  field_simp [hA₁.ne', hA₂.ne', hB₁.ne', hB₂.ne', hB]; ring

private lemma phiBifBranchAt_props {A₁ A₂ B₁ B₂ lam₀ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam₀ : lam₀ ≠ 0)
    (hsq : lam₀ ^ 2 = (lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2) :
    phiBifBranchAt hA₁ hA₂ hB₁ hB₂ hlam₀ 1 = lam₀ ∧
      ContDiffAt ℝ ∞ (phiBifBranchAt hA₁ hA₂ hB₁ hB₂ hlam₀) 1 ∧
      HasStrictDerivAt (phiBifBranchAt hA₁ hA₂ hB₁ hB₂ hlam₀)
        (phiBranchSlopeAt A₁ A₂ B₁ B₂ lam₀) 1 ∧
      (∀ᶠ x in 𝓝 (1 : ℝ),
        phiLim2x2 A₁ A₂ B₁ B₂ (phiBifBranchAt hA₁ hA₂ hB₁ hB₂ hlam₀ x) x = 0) ∧
      (∀ᶠ v : ℝ × ℝ in 𝓝 (1, lam₀), phiLim2x2 A₁ A₂ B₁ B₂ v.2 v.1 = 0 ↔
        v.1 = 1 ∨ phiBifBranchAt hA₁ hA₂ hB₁ hB₂ hlam₀ v.1 = v.2) := by
  have hcd := (contDiff_phiHadamard (A₁ := A₁) (A₂ := A₂) hB₁ hB₂).contDiffAt (x := (1, lam₀))
  have hif := (fderiv_phiHadamard_data hA₁ hA₂ hB₁ hB₂ hlam₀).1
  refine ⟨ContDiffAt.implicitFunction_apply_self _ _ _,
    ContDiffAt.contDiffAt_implicitFunction _ _ _, ?_, ?_, ?_⟩
  · have hs := ContDiffAt.hasStrictFDerivAt_implicitFunction hcd (by simp) hif
    rw [(fderiv_phiHadamard_data hA₁ hA₂ hB₁ hB₂ hlam₀).2] at hs
    dsimp only [phiBifBranchAt]; simpa using hs.hasStrictDerivAt
  · filter_upwards [ContDiffAt.eventually_apply_implicitFunction hcd (by simp) hif] with x hx
    dsimp only [phiBifBranchAt]
    rw [← sub_one_mul_phiHadamard hB₁ hB₂, hx, phiHadamard_zero_of_sq hA₁ hA₂ hB₁ hB₂ hsq,
      mul_zero]
  · filter_upwards [ContDiffAt.eventually_apply_eq_iff_implicitFunction hcd (by simp) hif] with v hv
    rw [phiLim2x2_eq_zero_iff_phiHadamard hB₁ hB₂, ← phiHadamard_zero_of_sq hA₁ hA₂ hB₁ hB₂ hsq]
    exact or_congr_right hv

/-- Smooth (`C^∞`) local transcritical bifurcation branch `x ↦ λ(x)` of `phiLim2x2` at
`(1, lamCrit2x2 A₁ A₂ B₁ B₂)` (`\label{th2.7}`, `(ii.51)`). -/
noncomputable def phiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) : ℝ → ℝ :=
  phiBifBranchAt hA₁ hA₂ hB₁ hB₂ (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂).ne'

theorem phiBifBranch_one {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    phiBifBranch hA₁ hA₂ hB₁ hB₂ 1 = lamCrit2x2 A₁ A₂ B₁ B₂ :=
  (phiBifBranchAt_props hA₁ hA₂ hB₁ hB₂ _ rfl).1

theorem contDiffAt_phiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) : ContDiffAt ℝ ∞ (phiBifBranch hA₁ hA₂ hB₁ hB₂) 1 :=
  (phiBifBranchAt_props hA₁ hA₂ hB₁ hB₂ _ rfl).2.1

theorem hasStrictDerivAt_phiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    HasStrictDerivAt (phiBifBranch hA₁ hA₂ hB₁ hB₂) (lam₁_phi A₁ A₂ B₁ B₂) 1 :=
  (phiBifBranchAt_props hA₁ hA₂ hB₁ hB₂ _ rfl).2.2.1

theorem hasDerivAt_phiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    HasDerivAt (phiBifBranch hA₁ hA₂ hB₁ hB₂) (lam₁_phi A₁ A₂ B₁ B₂) 1 :=
  (hasStrictDerivAt_phiBifBranch hA₁ hA₂ hB₁ hB₂).hasDerivAt

theorem eventually_phiLim2x2_phiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    ∀ᶠ x in 𝓝 (1 : ℝ), phiLim2x2 A₁ A₂ B₁ B₂ (phiBifBranch hA₁ hA₂ hB₁ hB₂ x) x = 0 :=
  (phiBifBranchAt_props hA₁ hA₂ hB₁ hB₂ _ rfl).2.2.2.1

theorem eventually_phiLim2x2_eq_zero_iff {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (1, lamCrit2x2 A₁ A₂ B₁ B₂),
      phiLim2x2 A₁ A₂ B₁ B₂ v.2 v.1 = 0 ↔
        v.1 = 1 ∨ phiBifBranch hA₁ hA₂ hB₁ hB₂ v.1 = v.2 :=
  (phiBifBranchAt_props hA₁ hA₂ hB₁ hB₂ _ rfl).2.2.2.2

/-- Simplified algebraic form of `lam₁_phi A₁ A₂ B₁ B₂` isolating parameter asymmetries. -/
theorem lam₁_phi_eq_sub {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) :
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    lam₁_phi A₁ A₂ B₁ B₂ =
      lam₀ / (4 * (B₁ + B₂)) * ((B₁ + B₂) * ((A₁ - A₂) / A₂) + lam₀ * A₁ * (B₂ - B₁)) := by
  intro lam₀
  have hsq : lam₀ ^ 2 * A₁ * B₁ * B₂ = (A₁ + A₂) * (B₁ + B₂) / A₂ := by
    rw [show lam₀ = lamCrit2x2 A₁ A₂ B₁ B₂ by rfl, lamCrit2x2_sq hA₁ hA₂ hB₁ hB₂]
    field_simp [hA₁.ne', hA₂.ne', hB₁.ne', hB₂.ne']
  rw [lam₁_phi_def]; dsimp only
  calc lam₀ / (4 * (B₁ + B₂)) *
        ((B₁ + B₂) * (lam₀ * A₁ - 2) + lam₀ * A₁ * B₁ * (lam₀ * B₂ - 2))
      = lam₀ / (4 * (B₁ + B₂)) *
          ((lam₀ ^ 2 * A₁ * B₁ * B₂) - 2 * (B₁ + B₂) + lam₀ * A₁ * (B₂ - B₁)) := by ring
    _ = lam₀ / (4 * (B₁ + B₂)) *
          ((A₁ + A₂) * (B₁ + B₂) / A₂ - 2 * (B₁ + B₂) + lam₀ * A₁ * (B₂ - B₁)) := by rw [hsq]
    _ = lam₀ / (4 * (B₁ + B₂)) *
          ((B₁ + B₂) * ((A₁ - A₂) / A₂) + lam₀ * A₁ * (B₂ - B₁)) := by
        congr 1; field_simp [hA₂.ne']; ring

/-- Sharp parameter asymmetry condition implying `lam₁_phi A₁ A₂ B₁ B₂ < 0`. -/
theorem lam₁_phi_neg_of_asym {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (h : (A₁ ≤ A₂ ∧ B₂ < B₁) ∨ (A₁ < A₂ ∧ B₂ ≤ B₁)) :
    lam₁_phi A₁ A₂ B₁ B₂ < 0 := by
  rw [lam₁_phi_eq_sub hA₁ hA₂ hB₁ hB₂]
  have hlam₀ : 0 < lamCrit2x2 A₁ A₂ B₁ B₂ := lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have h1 : (B₁ + B₂) * ((A₁ - A₂) / A₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith) hA₂.le)
    linarith [mul_neg_of_pos_of_neg (mul_pos hlam₀ hA₁) (by linarith : B₂ - B₁ < 0)]
  · have h1 : (B₁ + B₂) * ((A₁ - A₂) / A₂) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hA₂)
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hlam₀ hA₁).le (by linarith : B₂ - B₁ ≤ 0)]

/-- Estimates `(ii.52)`: if `2 * A₁ < A₂`, `2 * B₂ < B₁`, and `2 / 3 < B₂ / A₁ < 3 / 2`, then
`lam₀ * A₁ < 2`, `lam₀ * B₂ < 2`, and `lam₁_phi A₁ A₂ B₁ B₂ < 0` (`LG-MH-Z4.tex:2044–2055`). -/
theorem phi_ii52_sufficient {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hA : 2 * A₁ < A₂) (hB : 2 * B₂ < B₁) (hlo : 2 / 3 < B₂ / A₁)
    (hhi : B₂ / A₁ < 3 / 2) :
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    lam₀ * A₁ < 2 ∧ lam₀ * B₂ < 2 ∧ lam₁_phi A₁ A₂ B₁ B₂ < 0 := by
  intro lam₀
  have hlam₀ : 0 < lam₀ := lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂
  have hA_r : A₁ / A₂ + 1 < 3 / 2 := by
    have h1 : A₁ / A₂ < 1 / 2 := (div_lt_iff₀ hA₂).mpr (by linarith)
    linarith
  have hB_r : 1 + B₂ / B₁ < 3 / 2 := by
    have h1 : B₂ / B₁ < 1 / 2 := (div_lt_iff₀ hB₁).mpr (by linarith)
    linarith
  have hAB_lo : A₁ / B₂ < 3 / 2 := (div_lt_iff₀ hB₂).mpr (by linarith [(lt_div_iff₀ hA₁).mp hlo])
  have h12 : (A₁ / A₂ + 1) * (1 + B₂ / B₁) < (3 / 2) * (3 / 2) :=
    mul_lt_mul' hA_r.le hB_r (by positivity) (by norm_num)
  have h1_sq : (lam₀ * A₁) ^ 2 < 4 := by
    have heq : (lam₀ * A₁) ^ 2 = (A₁ / A₂ + 1) * (1 + B₂ / B₁) * (A₁ / B₂) := by
      rw [mul_pow, show lam₀ = lamCrit2x2 A₁ A₂ B₁ B₂ by rfl, lamCrit2x2_sq hA₁ hA₂ hB₁ hB₂]
      field_simp [hA₁.ne', hA₂.ne', hB₁.ne', hB₂.ne']
    rw [heq]; linarith [mul_lt_mul' h12.le hAB_lo (by positivity) (by norm_num)]
  have h2_sq : (lam₀ * B₂) ^ 2 < 4 := by
    have heq : (lam₀ * B₂) ^ 2 = (A₁ / A₂ + 1) * (1 + B₂ / B₁) * (B₂ / A₁) := by
      rw [mul_pow, show lam₀ = lamCrit2x2 A₁ A₂ B₁ B₂ by rfl, lamCrit2x2_sq hA₁ hA₂ hB₁ hB₂]
      field_simp [hA₁.ne', hA₂.ne', hB₁.ne', hB₂.ne']
    rw [heq]; linarith [mul_lt_mul' h12.le hhi (by positivity) (by norm_num)]
  refine ⟨by nlinarith [mul_pos hlam₀ hA₁], by nlinarith [mul_pos hlam₀ hB₂],
    lam₁_phi_neg_of_asym hA₁ hA₂ hB₁ hB₂ (.inl ⟨by linarith, by linarith⟩)⟩

/-- Open-set witness `B₂ = A₁`, `B₁ = A₂`, `2 * A₁ < A₂` satisfying `(ii.52)`
(`LG-MH-Z4.tex:2056`). -/
theorem phi_ii52_witness {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA : 2 * A₁ < A₂) :
    let B₁ := A₂; let B₂ := A₁
    2 * A₁ < A₂ ∧ 2 * B₂ < B₁ ∧ 2 / 3 < B₂ / A₁ ∧ B₂ / A₁ < 3 / 2 ∧
      lam₁_phi A₁ A₂ B₁ B₂ < 0 := by
  have hA₂ : 0 < A₂ := by linarith
  have hdiv : A₁ / A₁ = 1 := div_self hA₁.ne'
  refine ⟨hA, hA, by rw [hdiv]; norm_num, by rw [hdiv]; norm_num,
    (phi_ii52_sufficient hA₁ hA₂ hA₂ hA₁ hA hA (by rw [hdiv]; norm_num)
      (by rw [hdiv]; norm_num)).2.2⟩

private lemma exists_subcritical_of_branch {f : ℝ → ℝ → ℝ} {lamBranch : ℝ → ℝ} {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (h1 : lamBranch 1 = lam₀) (hcd : ContDiffAt ℝ ∞ lamBranch 1)
    (hd : HasDerivAt lamBranch lam₁ 1) (hl1 : lam₁ ≠ 0)
    (hz : ∀ᶠ x in 𝓝 (1 : ℝ), f (lamBranch x) x = 0) :
    ∃ δ > 0, ∀ lam ∈ Ioo (lam₀ - δ) lam₀, ∃ x : ℝ, 0 < x ∧ x ≠ 1 ∧ f lam x = 0 := by
  have hcd1 : ContDiffAt ℝ (1 : ℕ∞) lamBranch 1 := hcd.of_le (by simp)
  have hcont : ∀ᶠ x in 𝓝 (1 : ℝ), ContinuousAt lamBranch x :=
    (hcd1.eventually (by simp)).mono fun _ hx ↦ hx.continuousAt
  have hpos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < lamBranch x :=
    (h1 ▸ hcd.continuousAt.tendsto).eventually (Ioi_mem_nhds hlam₀)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp (hcont.and (hpos.and hz))
  set r : ℝ := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have hgood : ∀ x ∈ Icc (1 - r) (1 + r),
      0 < x ∧ ContinuousAt lamBranch x ∧ f (lamBranch x) x = 0 := fun x hx ↦ by
    obtain ⟨hc, _, hfx⟩ := hr₀ (y := x) (by rw [Real.dist_eq, abs_lt]; exact
      ⟨by linarith [hx.1, hr_lt], by linarith [hx.2, hr_lt]⟩)
    exact ⟨by linarith [hx.1, min_le_right (r₀ / 2) (1 / 2)], hc, hfx⟩
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hmem : ∀ s : ℝ, |s| ≤ r → 1 + s ∈ Icc (1 - r) (1 + r) := fun s hs ↦
    ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  have hx₁_ex : ∃ x₁ ∈ Icc (1 - r) (1 + r), lamBranch x₁ < lam₀ := by
    rcases lt_or_gt_of_ne hl1 with hneg | hpos1
    · obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hslope.eventually (gt_mem_nhds hneg)))
      set d := min (r / 2) (r₁ / 2)
      have hd_pos : 0 < d := by positivity
      have hsl := hr₁ (y := 1 + d) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos))
        (fun h ↦ by linarith [mem_singleton_iff.mp h])
      rw [slope_def_field, h1, add_sub_cancel_left, div_lt_iff₀ hd_pos, zero_mul] at hsl
      exact ⟨1 + d, hmem d (by rw [abs_of_pos hd_pos]; linarith [min_le_left (r / 2) (r₁ / 2)]),
        by linarith⟩
    · obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hslope.eventually (lt_mem_nhds hpos1)))
      set d := min (r / 2) (r₁ / 2)
      have hd_pos : 0 < d := by positivity
      have hsl := hr₁ (y := 1 - d) (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos))
        (fun h ↦ by linarith [mem_singleton_iff.mp h])
      rw [slope_def_field, h1, sub_sub_cancel_left, div_pos_iff] at hsl
      refine ⟨1 - d, hmem (-d) (by
        rw [abs_neg, abs_of_pos hd_pos]; linarith [min_le_left (r / 2) (r₁ / 2)]), ?_⟩
      rcases hsl with ⟨hnum, hden⟩ | ⟨hnum, _⟩ <;> linarith
  obtain ⟨x₁, hx₁_mem, hx₁_lt⟩ := hx₁_ex
  refine ⟨lam₀ - lamBranch x₁, by linarith, fun lam hlam ↦ ?_⟩
  have hivt : ∃ x ∈ uIcc 1 x₁, lamBranch x = lam := by
    have hlam_lo : lamBranch x₁ ≤ lam := by linarith [hlam.1]
    rcases le_total 1 x₁ with hle | hle
    · obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hle (fun y hy ↦ (hgood y
        ⟨by linarith [hy.1], hy.2.trans hx₁_mem.2⟩).2.1.continuousWithinAt)
        ⟨hlam_lo, h1 ▸ hlam.2.le⟩
      exact ⟨x, uIcc_of_le hle ▸ hx, he⟩
    · obtain ⟨x, hx, he⟩ := intermediate_value_Icc hle (fun y hy ↦ (hgood y
        ⟨hx₁_mem.1.trans hy.1, by linarith [hy.2]⟩).2.1.continuousWithinAt)
        ⟨hlam_lo, h1 ▸ hlam.2.le⟩
      exact ⟨x, uIcc_of_ge hle ▸ hx, he⟩
  obtain ⟨x, hx_mem, hxeq⟩ := hivt
  have hx_sub : x ∈ Icc (1 - r) (1 + r) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx₁_mem hx_mem
  exact ⟨x, (hgood x hx_sub).1, fun he ↦ by subst he; rw [h1] at hxeq; linarith [hlam.2],
    hxeq ▸ (hgood x hx_sub).2.2⟩

section II41
variable {T t01 t11 t21 t31 t02 t12 t22 t32 : ℝ} {α β : ℝ → ℝ}
  (hw : AdmissibleWeights T α β)
  (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21) (ht21 : t21 < t31)
  (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22) (ht22 : t22 < t32) (ht32 : t32 ≤ T)
  (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → α t = 0)
  (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → β t = 0)
include hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32 hα hβ

/-- Initial-data trajectory `ii41BranchState` parametrizing the `(ii.41)` local transcritical
coexistence branch near `(lamCrit2x2, (1, 1))`. -/
noncomputable def ii41BranchState (_T : ℝ) (α β : ℝ → ℝ) (A₁ B₁ B₂ : ℝ)
    (lamBranch : ℝ → ℝ) (x : ℝ) : ℝ → ℝ × ℝ := fun t ↦
  volterraFlow (lamBranch x) α β 0 t
    ((B₁ + B₂) / (B₂ + B₁ * exp ((1 - x) * lamBranch x * A₁)), x)

/-- Theorem 2.7 local `C^∞` transcritical bifurcation branch and local uniqueness for `(ii.41)`
around `(lamCrit2x2, (1, 1))` (`\label{th2.7}`, `LG-MH-Z4.tex:1968–1994`). -/
theorem theorem2_7_bifurcation_ii41
    (hA₁ : 0 < ∫ s in t01..t11, α s) (hA₂ : 0 < ∫ s in t02..t12, α s)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s) :
    let A₁ := ∫ s in t01..t11, α s; let A₂ := ∫ s in t02..t12, α s
    let B₁ := ∫ s in t21..t31, β s; let B₂ := ∫ s in t22..t32, β s
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    let lamBranch := phiBifBranch hA₁ hA₂ hB₁ hB₂
    ContDiffAt ℝ ∞ lamBranch 1 ∧ lamBranch 1 = lam₀ ∧
      HasDerivAt lamBranch (lam₁_phi A₁ A₂ B₁ B₂) 1 ∧
      (∀ᶠ x in 𝓝 (1 : ℝ), 0 < lamBranch x ∧ 0 < x ∧
        IsCoexistenceState T (lamBranch x) α β (ii41BranchState T α β A₁ B₁ B₂ lamBranch x) ∧
        (x ≠ 1 → IsNontrivialCoexistenceState T (lamBranch x) α β
          (ii41BranchState T α β A₁ B₁ B₂ lamBranch x))) ∧
      (∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (lam₀, (1, 1)), ∀ z : ℝ → ℝ × ℝ,
        IsNontrivialCoexistenceState T q.1 α β z → z 0 = q.2 →
          q.1 = lamBranch q.2.2 ∧ q.2.2 ≠ 1 ∧
            z = ii41BranchState T α β A₁ B₁ B₂ lamBranch q.2.2) := by
  intro A₁ A₂ B₁ B₂ lam₀ lamBranch
  refine ⟨contDiffAt_phiBifBranch hA₁ hA₂ hB₁ hB₂, phiBifBranch_one hA₁ hA₂ hB₁ hB₂,
    hasDerivAt_phiBifBranch hA₁ hA₂ hB₁ hB₂, ?_, ?_⟩
  · have hlam_pos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < lamBranch x :=
      ((phiBifBranch_one hA₁ hA₂ hB₁ hB₂) ▸
        (contDiffAt_phiBifBranch hA₁ hA₂ hB₁ hB₂).continuousAt.tendsto).eventually
        (Ioi_mem_nhds (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂))
    filter_upwards [hlam_pos, Ioi_mem_nhds zero_lt_one,
      eventually_phiLim2x2_phiBifBranch hA₁ hA₂ hB₁ hB₂] with x hlamx hxx hphi
    let E := coexistenceStateEquivPhiZeros_ii41 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
      ht22 ht32 hα hβ hlamx hB₁ hB₂
    have hz_eq : (E.symm ⟨x, hxx, hphi⟩).1 = ii41BranchState T α β A₁ B₁ B₂ lamBranch x :=
      funext fun t ↦ by
        rw [eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 (E.symm ⟨x, hxx, hphi⟩).2.2
          (E.symm ⟨x, hxx, hphi⟩).2.1.2 0 t, coexistenceStateEquivPhiZeros_ii41_symm_zero]
        rfl
    have hcoex : IsCoexistenceState T (lamBranch x) α β
        (ii41BranchState T α β A₁ B₁ B₂ lamBranch x) :=
      hz_eq ▸ (E.symm ⟨x, hxx, hphi⟩).2
    refine ⟨hlamx, hxx, hcoex, fun hne ↦ ⟨hcoex, fun h0 ↦ hne ?_⟩⟩
    have h0' : (E.symm ⟨x, hxx, hphi⟩).1 0 = (1, 1) := by rw [hz_eq, h0]
    rw [coexistenceStateEquivPhiZeros_ii41_symm_zero] at h0'; exact (Prod.mk.inj h0').2
  · have hq1 : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (lam₀, (1, 1)), 0 < q.1 :=
      continuousAt_fst.tendsto.eventually (Ioi_mem_nhds (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂))
    have hmap : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.2, q.1)) (lam₀, (1, 1)) :=
      (continuous_snd.comp continuous_snd).continuousAt.prodMk continuousAt_fst
    have hpair : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (lam₀, (1, 1)),
        phiLim2x2 A₁ A₂ B₁ B₂ q.1 q.2.2 = 0 ↔ q.2.2 = 1 ∨ lamBranch q.2.2 = q.1 :=
      hmap.tendsto.eventually (eventually_phiLim2x2_eq_zero_iff hA₁ hA₂ hB₁ hB₂)
    filter_upwards [hq1, hpair] with q hq_pos hiff z hz_nt hz0
    let E := coexistenceStateEquivPhiZeros_ii41 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
      ht22 ht32 hα hβ hq_pos hB₁ hB₂
    let zSub : {z : ℝ → ℝ × ℝ // IsCoexistenceState T q.1 α β z} := ⟨z, hz_nt.1⟩
    have hcoord : (E zSub).1 = q.2.2 := by
      rw [coexistenceStateEquivPhiZeros_ii41_apply]; exact congrArg Prod.snd hz0
    have hz_init : z 0 = ((B₁ + B₂) / (B₂ + B₁ * exp ((1 - q.2.2) * q.1 * A₁)), q.2.2) := by
      have hleft : (E.symm (E zSub)).1 0 = z 0 := congrArg (fun w ↦ w.1 0) (E.left_inv zSub)
      rw [← hleft, coexistenceStateEquivPhiZeros_ii41_symm_zero, hcoord]
    have hne1 : q.2.2 ≠ 1 := fun heq1 ↦ hz_nt.2 <| by
      rw [hz_init, heq1, sub_self, zero_mul, zero_mul, exp_zero, mul_one, add_comm,
        div_self (add_pos hB₂ hB₁).ne']
    have hlam_eq : q.1 = lamBranch q.2.2 :=
      ((hiff.mp (hcoord ▸ (E zSub).2.2)).resolve_left hne1).symm
    refine ⟨hlam_eq, hne1, funext fun t ↦ ?_⟩
    rw [eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz_nt.1.2 hz_nt.1.1.2 0 t, hz_init,
      hlam_eq]; rfl

/-- Subcritical existence along the `(ii.41)` branch whenever `lam₁_phi ≠ 0`: nontrivial
`T`-periodic coexistence states exist for all `lam` in an interval `(lam₀ - δ, lam₀)` below
`lamCrit2x2` (`\label{th2.7}`, `LG-MH-Z4.tex:1889–1891`). -/
theorem theorem2_7_subcritical_ii41
    (hA₁ : 0 < ∫ s in t01..t11, α s) (hA₂ : 0 < ∫ s in t02..t12, α s)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s)
    (hl1 : lam₁_phi (∫ s in t01..t11, α s) (∫ s in t02..t12, α s)
      (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) ≠ 0) :
    let lam₀ := lamCrit2x2 (∫ s in t01..t11, α s) (∫ s in t02..t12, α s)
      (∫ s in t21..t31, β s) (∫ s in t22..t32, β s)
    ∃ δ > 0, ∀ lam ∈ Ioo (lam₀ - δ) lam₀,
      ∃ z : ℝ → ℝ × ℝ, IsNontrivialCoexistenceState T lam α β z := by
  intro lam₀
  have hlam₀_pos : 0 < lam₀ := lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂
  obtain ⟨δ₀, hδ₀_pos, hsub⟩ := exists_subcritical_of_branch hlam₀_pos
    (phiBifBranch_one hA₁ hA₂ hB₁ hB₂) (contDiffAt_phiBifBranch hA₁ hA₂ hB₁ hB₂)
    (hasDerivAt_phiBifBranch hA₁ hA₂ hB₁ hB₂) hl1
    (eventually_phiLim2x2_phiBifBranch hA₁ hA₂ hB₁ hB₂)
  refine ⟨min δ₀ (lam₀ / 2), by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := by
    linarith [hlam.1, min_le_right δ₀ (lam₀ / 2), hlam₀_pos]
  obtain ⟨x, hx_pos, hx_ne1, hphi⟩ := hsub lam
    ⟨by linarith [hlam.1, min_le_left δ₀ (lam₀ / 2)], hlam.2⟩
  let E := coexistenceStateEquivPhiZeros_ii41 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
    ht22 ht32 hα hβ hlam_pos hB₁ hB₂
  refine ⟨(E.symm ⟨x, hx_pos, hphi⟩).1, (E.symm ⟨x, hx_pos, hphi⟩).2, fun h0 ↦ hx_ne1 ?_⟩
  rw [coexistenceStateEquivPhiZeros_ii41_symm_zero] at h0; exact (Prod.mk.inj h0).2

end II41

/-! ### 3. Duality Transfer to `Ψ` (`(ii.42)`) and True Second-Order Formulas -/

/-- Closed-form spatial derivative `∂_x Ψ(λ, x)` of `psiLim2x2` via exact duality. -/
noncomputable def psiLim2x2Deriv (A₁ A₂ B₁ B₂ lam x : ℝ) : ℝ :=
  phiLim2x2Deriv B₁ B₂ A₁ A₂ (-lam) x

@[simp] theorem psiLim2x2Deriv_one {A₁ A₂ B₁ B₂ : ℝ} (hA : A₁ + A₂ ≠ 0) (lam : ℝ) :
    psiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1 = B₁ + B₂ - lam ^ 2 * (A₁ * A₂ * B₁ * B₂ / (A₁ + A₂)) := by
  rw [psiLim2x2Deriv, phiLim2x2Deriv_one hA (-lam)]; ring

/-- Spatial derivative identity `HasDerivAt (psiLim2x2 ... lam) (psiLim2x2Deriv ... lam x) x`. -/
theorem hasDerivAt_psiLim2x2 {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (lam x : ℝ) :
    HasDerivAt (psiLim2x2 A₁ A₂ B₁ B₂ lam) (psiLim2x2Deriv A₁ A₂ B₁ B₂ lam x) x := by
  simpa only [show psiLim2x2 A₁ A₂ B₁ B₂ lam = phiLim2x2 B₁ B₂ A₁ A₂ (-lam) from
    funext fun s ↦ psiLim2x2_eq_phiLim2x2 _ _ _ _ _ s, psiLim2x2Deriv] using
    hasDerivAt_phiLim2x2 (A₁ := B₁) (A₂ := B₂) hA₁ hA₂ (-lam) x

/-- Hadamard desingularization of `psiLim2x2`. -/
noncomputable def psiHadamard (A₁ A₂ B₁ B₂ lam x : ℝ) : ℝ :=
  phiHadamard B₁ B₂ A₁ A₂ (-lam) x

@[simp] theorem psiHadamard_one (A₁ A₂ B₁ B₂ lam : ℝ) :
    psiHadamard A₁ A₂ B₁ B₂ lam 1 = psiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1 := by
  simp [psiHadamard, psiLim2x2Deriv]

/-- Hadamard factorization `(x - 1) * psiHadamard A₁ A₂ B₁ B₂ lam x = psiLim2x2 A₁ A₂ B₁ B₂ lam x`.
-/
theorem sub_one_mul_psiHadamard {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (lam x : ℝ) :
    (x - 1) * psiHadamard A₁ A₂ B₁ B₂ lam x = psiLim2x2 A₁ A₂ B₁ B₂ lam x := by
  rw [psiHadamard, psiLim2x2_eq_phiLim2x2, sub_one_mul_phiHadamard hA₁ hA₂]

/-- True second spatial derivative `∂²Ψ/∂x²(λ, 1)` (correcting `LG-MH-Z4.tex:2080`). -/
noncomputable def psiSecondDerivXX (A₁ A₂ B₁ B₂ lam : ℝ) : ℝ :=
  lam ^ 2 * (A₁ * A₂ * B₁ * B₂ / (A₁ + A₂) ^ 2) *
    ((A₁ + A₂) * (-(lam * B₁) - 2) + lam * A₁ * B₁ * (lam * A₂ + 2))

theorem psiSecondDerivXX_eq_phiSecondDerivXX (A₁ A₂ B₁ B₂ lam : ℝ) :
    psiSecondDerivXX A₁ A₂ B₁ B₂ lam = phiSecondDerivXX B₁ B₂ A₁ A₂ (-lam) := by
  rw [psiSecondDerivXX, phiSecondDerivXX]; ring

/-- True spatial second derivative `HasDerivAt (psiLim2x2Deriv ... lam) (psiSecondDerivXX ...) 1`.
-/
theorem hasDerivAt_psiLim2x2Deriv_x_one {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (lam : ℝ) :
    HasDerivAt (fun x ↦ psiLim2x2Deriv A₁ A₂ B₁ B₂ lam x)
      (psiSecondDerivXX A₁ A₂ B₁ B₂ lam) 1 := by
  rw [psiSecondDerivXX_eq_phiSecondDerivXX]
  exact hasDerivAt_phiLim2x2Deriv_x_one hA₁ hA₂ (-lam)

/-- Mixed partial derivative `∂²Ψ/(∂λ ∂x)(λ, 1)` (`LG-MH-Z4.tex:2083`). -/
theorem hasDerivAt_psiLim2x2Deriv_lam_one {A₁ A₂ B₁ B₂ : ℝ} (hA : A₁ + A₂ ≠ 0) (lam : ℝ) :
    HasDerivAt (fun l ↦ psiLim2x2Deriv A₁ A₂ B₁ B₂ l 1)
      (-2 * lam * A₁ * A₂ * B₁ * B₂ / (A₁ + A₂)) lam := by
  have hfn : (fun l ↦ psiLim2x2Deriv A₁ A₂ B₁ B₂ l 1) =
      fun l ↦ B₁ + B₂ - l ^ 2 * (A₁ * A₂ * B₁ * B₂ / (A₁ + A₂)) :=
    funext fun l ↦ psiLim2x2Deriv_one hA l
  rw [hfn]
  exact ((hasDerivAt_const lam (B₁ + B₂)).sub
    ((hasDerivAt_pow 2 lam).mul_const (A₁ * A₂ * B₁ * B₂ / (A₁ + A₂)))).congr_deriv
    (by field_simp [hA]; ring)

/-- True first-order transcritical bifurcation slope `λ₁(Ψ)` at `lamCrit2x2`
(correcting `LG-MH-Z4.tex:2087`). -/
noncomputable def lam₁_psi (A₁ A₂ B₁ B₂ : ℝ) : ℝ :=
  let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
  lam₀ / (4 * (A₁ + A₂)) *
    ((A₁ + A₂) * (-(lam₀ * B₁) - 2) + lam₀ * A₁ * B₁ * (lam₀ * A₂ + 2))

theorem lam₁_psi_def (A₁ A₂ B₁ B₂ : ℝ) :
    lam₁_psi A₁ A₂ B₁ B₂ =
      let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
      lam₀ / (4 * (A₁ + A₂)) *
        ((A₁ + A₂) * (-(lam₀ * B₁) - 2) + lam₀ * A₁ * B₁ * (lam₀ * A₂ + 2)) := by rfl

theorem lam₁_psi_eq_neg_phiBranchSlopeAt (A₁ A₂ B₁ B₂ : ℝ) :
    lam₁_psi A₁ A₂ B₁ B₂ = -phiBranchSlopeAt B₁ B₂ A₁ A₂ (-lamCrit2x2 A₁ A₂ B₁ B₂) := by
  rw [lam₁_psi_def, phiBranchSlopeAt]; ring

/-- Simplified algebraic form of `lam₁_psi A₁ A₂ B₁ B₂` isolating parameter asymmetries. -/
theorem lam₁_psi_eq_sub {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) :
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    lam₁_psi A₁ A₂ B₁ B₂ =
      lam₀ / (4 * (A₁ + A₂)) * ((A₁ + A₂) * ((B₁ - B₂) / B₂) + lam₀ * B₁ * (A₁ - A₂)) := by
  intro lam₀
  have hsq : lam₀ ^ 2 * A₁ * A₂ * B₁ = (A₁ + A₂) * (B₁ + B₂) / B₂ := by
    rw [show lam₀ = lamCrit2x2 A₁ A₂ B₁ B₂ by rfl, lamCrit2x2_sq hA₁ hA₂ hB₁ hB₂]
    field_simp [hA₁.ne', hA₂.ne', hB₁.ne', hB₂.ne']
  rw [lam₁_psi_def]; dsimp only
  calc lam₀ / (4 * (A₁ + A₂)) *
        ((A₁ + A₂) * (-(lam₀ * B₁) - 2) + lam₀ * A₁ * B₁ * (lam₀ * A₂ + 2))
      = lam₀ / (4 * (A₁ + A₂)) *
          ((lam₀ ^ 2 * A₁ * A₂ * B₁) - 2 * (A₁ + A₂) + lam₀ * B₁ * (A₁ - A₂)) := by ring
    _ = lam₀ / (4 * (A₁ + A₂)) *
          ((A₁ + A₂) * (B₁ + B₂) / B₂ - 2 * (A₁ + A₂) + lam₀ * B₁ * (A₁ - A₂)) := by rw [hsq]
    _ = lam₀ / (4 * (A₁ + A₂)) *
          ((A₁ + A₂) * ((B₁ - B₂) / B₂) + lam₀ * B₁ * (A₁ - A₂)) := by
        congr 1; field_simp [hB₂.ne']; ring

/-- Sharp parameter asymmetry condition implying `lam₁_psi A₁ A₂ B₁ B₂ < 0`. -/
theorem lam₁_psi_neg_of_asym {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (h : (B₁ ≤ B₂ ∧ A₁ < A₂) ∨ (B₁ < B₂ ∧ A₁ ≤ A₂)) :
    lam₁_psi A₁ A₂ B₁ B₂ < 0 := by
  rw [lam₁_psi_eq_sub hA₁ hA₂ hB₁ hB₂]
  have hlam₀ : 0 < lamCrit2x2 A₁ A₂ B₁ B₂ := lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rcases h with ⟨hB, hA⟩ | ⟨hB, hA⟩
  · have h1 : (A₁ + A₂) * ((B₁ - B₂) / B₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith) hB₂.le)
    linarith [mul_neg_of_pos_of_neg (mul_pos hlam₀ hB₁) (by linarith : A₁ - A₂ < 0)]
  · have h1 : (A₁ + A₂) * ((B₁ - B₂) / B₂) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hB₂)
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hlam₀ hB₁).le (by linarith : A₁ - A₂ ≤ 0)]

/-- Smooth (`C^∞`) local transcritical bifurcation branch `x ↦ λ(x)` of `psiLim2x2` at
`(1, lamCrit2x2 A₁ A₂ B₁ B₂)` via duality from `phiBifBranchAt`. -/
noncomputable def psiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) : ℝ → ℝ :=
  fun x ↦ -phiBifBranchAt hB₁ hB₂ hA₁ hA₂
    (neg_ne_zero.mpr (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂).ne') x

theorem psiBifBranch_one {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    psiBifBranch hA₁ hA₂ hB₁ hB₂ 1 = lamCrit2x2 A₁ A₂ B₁ B₂ := by
  have h := (phiBifBranchAt_props hB₁ hB₂ hA₁ hA₂ (neg_ne_zero.mpr
    (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂).ne') (by rw [neg_sq, lamCrit2x2_swap])).1
  simp [psiBifBranch, h]

theorem contDiffAt_psiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) : ContDiffAt ℝ ∞ (psiBifBranch hA₁ hA₂ hB₁ hB₂) 1 :=
  (phiBifBranchAt_props hB₁ hB₂ hA₁ hA₂ _ (by rw [neg_sq, lamCrit2x2_swap])).2.1.neg

theorem hasStrictDerivAt_psiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    HasStrictDerivAt (psiBifBranch hA₁ hA₂ hB₁ hB₂) (lam₁_psi A₁ A₂ B₁ B₂) 1 := by
  rw [lam₁_psi_eq_neg_phiBranchSlopeAt]
  exact (phiBifBranchAt_props hB₁ hB₂ hA₁ hA₂ _ (by rw [neg_sq, lamCrit2x2_swap])).2.2.1.neg

theorem hasDerivAt_psiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    HasDerivAt (psiBifBranch hA₁ hA₂ hB₁ hB₂) (lam₁_psi A₁ A₂ B₁ B₂) 1 :=
  (hasStrictDerivAt_psiBifBranch hA₁ hA₂ hB₁ hB₂).hasDerivAt

theorem eventually_psiLim2x2_psiBifBranch {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    ∀ᶠ x in 𝓝 (1 : ℝ), psiLim2x2 A₁ A₂ B₁ B₂ (psiBifBranch hA₁ hA₂ hB₁ hB₂ x) x = 0 := by
  filter_upwards [(phiBifBranchAt_props hB₁ hB₂ hA₁ hA₂ _
    (by rw [neg_sq, lamCrit2x2_swap])).2.2.2.1] with x hx
  simpa only [psiLim2x2_eq_phiLim2x2, psiBifBranch, neg_neg] using hx

theorem eventually_psiLim2x2_eq_zero_iff {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (1, lamCrit2x2 A₁ A₂ B₁ B₂),
      psiLim2x2 A₁ A₂ B₁ B₂ v.2 v.1 = 0 ↔
        v.1 = 1 ∨ psiBifBranch hA₁ hA₂ hB₁ hB₂ v.1 = v.2 := by
  have hmap : ContinuousAt (fun v : ℝ × ℝ ↦ (v.1, -v.2)) (1, lamCrit2x2 A₁ A₂ B₁ B₂) :=
    continuousAt_fst.prodMk continuousAt_snd.neg
  filter_upwards [hmap.tendsto.eventually (phiBifBranchAt_props hB₁ hB₂ hA₁ hA₂
    (neg_ne_zero.mpr (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂).ne')
    (by rw [neg_sq, lamCrit2x2_swap])).2.2.2.2] with v hv
  simpa only [psiLim2x2_eq_phiLim2x2, psiBifBranch, neg_eq_iff_eq_neg] using hv

/-- Positive sufficiency witness `(1, 1, 1, 8)` giving `lam₀ = 3 / 2` and `lam₁_psi = -21 / 64 < 0`.
-/
theorem lam₁_psi_neg_witness :
    let h1 : (0 : ℝ) < 1 := zero_lt_one; let h8 : (0 : ℝ) < 8 := Nat.cast_pos.mpr (Nat.succ_pos 7)
    lamCrit2x2 1 1 1 8 = 3 / 2 ∧ lam₁_psi 1 1 1 8 = -21 / 64 ∧ lam₁_psi 1 1 1 8 < 0 ∧
      HasDerivAt (psiBifBranch h1 h1 h1 h8) (-21 / 64) 1 := by
  have hlam₀ : lamCrit2x2 1 1 1 8 = 3 / 2 := by
    rw [lamCrit2x2_def, show ((1 : ℝ) + 1) * (1 + 8) / (1 * 1 * 1 * 8) = (3 / 2) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have hl1 : lam₁_psi 1 1 1 8 = -21 / 64 := by rw [lam₁_psi_def]; dsimp only; rw [hlam₀]; norm_num
  exact ⟨hlam₀, hl1, by linarith, hl1 ▸ hasDerivAt_psiBifBranch zero_lt_one zero_lt_one
    zero_lt_one (by norm_num)⟩

section II42
variable {T t01 t11 t21 t31 t02 t12 t22 t32 : ℝ} {α β : ℝ → ℝ}
  (hw : AdmissibleWeights T α β)
  (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21) (ht21 : t21 < t31)
  (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22) (ht22 : t22 < t32) (ht32 : t32 ≤ T)
  (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → β t = 0)
  (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → α t = 0)
include hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32 hβ hα

/-- Initial-data trajectory `ii42BranchState` parametrizing the `(ii.42)` local transcritical
coexistence branch near `(lamCrit2x2, (1, 1))`. -/
noncomputable def ii42BranchState (_T : ℝ) (α β : ℝ → ℝ) (A₁ A₂ B₁ : ℝ)
    (lamBranch : ℝ → ℝ) (x : ℝ) : ℝ → ℝ × ℝ := fun t ↦
  volterraFlow (lamBranch x) α β 0 t
    (x, (A₁ + A₂) / (A₂ + A₁ * exp ((x - 1) * lamBranch x * B₁)))

/-- Theorem 2.7 local `C^∞` transcritical bifurcation branch and local uniqueness for `(ii.42)`
around `(lamCrit2x2, (1, 1))` (`\label{th2.7}`, `LG-MH-Z4.tex:2060–2097`). -/
theorem theorem2_7_bifurcation_ii42
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (hB₁ : 0 < ∫ s in t01..t11, β s) (hB₂ : 0 < ∫ s in t02..t12, β s) :
    let A₁ := ∫ s in t21..t31, α s; let A₂ := ∫ s in t22..t32, α s
    let B₁ := ∫ s in t01..t11, β s; let B₂ := ∫ s in t02..t12, β s
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    let lamBranch := psiBifBranch hA₁ hA₂ hB₁ hB₂
    ContDiffAt ℝ ∞ lamBranch 1 ∧ lamBranch 1 = lam₀ ∧
      HasDerivAt lamBranch (lam₁_psi A₁ A₂ B₁ B₂) 1 ∧
      (∀ᶠ x in 𝓝 (1 : ℝ), 0 < lamBranch x ∧ 0 < x ∧
        IsCoexistenceState T (lamBranch x) α β (ii42BranchState T α β A₁ A₂ B₁ lamBranch x) ∧
        (x ≠ 1 → IsNontrivialCoexistenceState T (lamBranch x) α β
          (ii42BranchState T α β A₁ A₂ B₁ lamBranch x))) ∧
      (∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (lam₀, (1, 1)), ∀ z : ℝ → ℝ × ℝ,
        IsNontrivialCoexistenceState T q.1 α β z → z 0 = q.2 →
          q.1 = lamBranch q.2.1 ∧ q.2.1 ≠ 1 ∧
            z = ii42BranchState T α β A₁ A₂ B₁ lamBranch q.2.1) := by
  intro A₁ A₂ B₁ B₂ lam₀ lamBranch
  refine ⟨contDiffAt_psiBifBranch hA₁ hA₂ hB₁ hB₂, psiBifBranch_one hA₁ hA₂ hB₁ hB₂,
    hasDerivAt_psiBifBranch hA₁ hA₂ hB₁ hB₂, ?_, ?_⟩
  · have hlam_pos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < lamBranch x :=
      ((psiBifBranch_one hA₁ hA₂ hB₁ hB₂) ▸
        (contDiffAt_psiBifBranch hA₁ hA₂ hB₁ hB₂).continuousAt.tendsto).eventually
        (Ioi_mem_nhds (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂))
    filter_upwards [hlam_pos, Ioi_mem_nhds zero_lt_one,
      eventually_psiLim2x2_psiBifBranch hA₁ hA₂ hB₁ hB₂] with x hlamx hxx hpsi
    let E := coexistenceStateEquivPsiZeros_ii42 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
      ht22 ht32 hβ hα hlamx hA₁ hA₂
    have hz_eq : (E.symm ⟨x, hxx, hpsi⟩).1 = ii42BranchState T α β A₁ A₂ B₁ lamBranch x :=
      funext fun t ↦ by
        rw [eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 (E.symm ⟨x, hxx, hpsi⟩).2.2
          (E.symm ⟨x, hxx, hpsi⟩).2.1.2 0 t, coexistenceStateEquivPsiZeros_ii42_symm_zero]
        rfl
    have hcoex : IsCoexistenceState T (lamBranch x) α β
        (ii42BranchState T α β A₁ A₂ B₁ lamBranch x) :=
      hz_eq ▸ (E.symm ⟨x, hxx, hpsi⟩).2
    refine ⟨hlamx, hxx, hcoex, fun hne ↦ ⟨hcoex, fun h0 ↦ hne ?_⟩⟩
    have h0' : (E.symm ⟨x, hxx, hpsi⟩).1 0 = (1, 1) := by rw [hz_eq, h0]
    rw [coexistenceStateEquivPsiZeros_ii42_symm_zero] at h0'; exact (Prod.mk.inj h0').1
  · have hq1 : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (lam₀, (1, 1)), 0 < q.1 :=
      continuousAt_fst.tendsto.eventually (Ioi_mem_nhds (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂))
    have hmap : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.1)) (lam₀, (1, 1)) :=
      (continuous_fst.comp continuous_snd).continuousAt.prodMk continuousAt_fst
    have hpair : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (lam₀, (1, 1)),
        psiLim2x2 A₁ A₂ B₁ B₂ q.1 q.2.1 = 0 ↔ q.2.1 = 1 ∨ lamBranch q.2.1 = q.1 :=
      hmap.tendsto.eventually (eventually_psiLim2x2_eq_zero_iff hA₁ hA₂ hB₁ hB₂)
    filter_upwards [hq1, hpair] with q hq_pos hiff z hz_nt hz0
    let E := coexistenceStateEquivPsiZeros_ii42 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
      ht22 ht32 hβ hα hq_pos hA₁ hA₂
    let zSub : {z : ℝ → ℝ × ℝ // IsCoexistenceState T q.1 α β z} := ⟨z, hz_nt.1⟩
    have hcoord : (E zSub).1 = q.2.1 := by
      rw [coexistenceStateEquivPsiZeros_ii42_apply]; exact congrArg Prod.fst hz0
    have hz_init : z 0 = (q.2.1, (A₁ + A₂) / (A₂ + A₁ * exp ((q.2.1 - 1) * q.1 * B₁))) := by
      have hleft : (E.symm (E zSub)).1 0 = z 0 := congrArg (fun w ↦ w.1 0) (E.left_inv zSub)
      rw [← hleft, coexistenceStateEquivPsiZeros_ii42_symm_zero, hcoord]
    have hne1 : q.2.1 ≠ 1 := fun heq1 ↦ hz_nt.2 <| by
      rw [hz_init, heq1, sub_self, zero_mul, zero_mul, exp_zero, mul_one, add_comm,
        div_self (add_pos hA₂ hA₁).ne']
    have hlam_eq : q.1 = lamBranch q.2.1 :=
      ((hiff.mp (hcoord ▸ (E zSub).2.2)).resolve_left hne1).symm
    refine ⟨hlam_eq, hne1, funext fun t ↦ ?_⟩
    rw [eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz_nt.1.2 hz_nt.1.1.2 0 t, hz_init,
      hlam_eq]; rfl

/-- Subcritical existence along the `(ii.42)` branch whenever `lam₁_psi ≠ 0`. -/
theorem theorem2_7_subcritical_ii42
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (hB₁ : 0 < ∫ s in t01..t11, β s) (hB₂ : 0 < ∫ s in t02..t12, β s)
    (hl1 : lam₁_psi (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
      (∫ s in t01..t11, β s) (∫ s in t02..t12, β s) ≠ 0) :
    let lam₀ := lamCrit2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
      (∫ s in t01..t11, β s) (∫ s in t02..t12, β s)
    ∃ δ > 0, ∀ lam ∈ Ioo (lam₀ - δ) lam₀,
      ∃ z : ℝ → ℝ × ℝ, IsNontrivialCoexistenceState T lam α β z := by
  intro lam₀
  have hlam₀_pos : 0 < lam₀ := lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂
  obtain ⟨δ₀, hδ₀_pos, hsub⟩ := exists_subcritical_of_branch hlam₀_pos
    (psiBifBranch_one hA₁ hA₂ hB₁ hB₂) (contDiffAt_psiBifBranch hA₁ hA₂ hB₁ hB₂)
    (hasDerivAt_psiBifBranch hA₁ hA₂ hB₁ hB₂) hl1
    (eventually_psiLim2x2_psiBifBranch hA₁ hA₂ hB₁ hB₂)
  refine ⟨min δ₀ (lam₀ / 2), by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := by
    linarith [hlam.1, min_le_right δ₀ (lam₀ / 2), hlam₀_pos]
  obtain ⟨x, hx_pos, hx_ne1, hpsi⟩ := hsub lam
    ⟨by linarith [hlam.1, min_le_left δ₀ (lam₀ / 2)], hlam.2⟩
  let E := coexistenceStateEquivPsiZeros_ii42 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
    ht22 ht32 hβ hα hlam_pos hA₁ hA₂
  refine ⟨(E.symm ⟨x, hx_pos, hpsi⟩).1, (E.symm ⟨x, hx_pos, hpsi⟩).2, fun h0 ↦ hx_ne1 ?_⟩
  rw [coexistenceStateEquivPsiZeros_ii42_symm_zero] at h0; exact (Prod.mk.inj h0).1

end II42

/-! ### 4. Formalization Note #5 Disproofs (`LG-MH-Z4.tex:2080–2097`) -/

/-- The formula for `∂²Ψ/∂x²(λ₀, 1)` printed in `LG-MH-Z4.tex:2080` (with wrong sign `- 2` in
`(λ₀ A₂ - 2)`). -/
noncomputable def paperPsiSecondDerivXX (A₁ A₂ B₁ B₂ lam₀ : ℝ) : ℝ :=
  lam₀ ^ 2 * (A₁ * A₂ * B₁ * B₂ / (A₁ + A₂) ^ 2) *
    ((A₁ + A₂) * (-(lam₀ * B₁) - 2) + lam₀ * A₁ * B₁ * (lam₀ * A₂ - 2))

/-- The formula for `λ₁` in the `(ii.42)` case printed in `LG-MH-Z4.tex:2087`. -/
noncomputable def paperPsiLam1 (A₁ A₂ B₁ B₂ lam₀ : ℝ) : ℝ :=
  lam₀ / (4 * (A₁ + A₂)) * (-(B₁ + B₂) * (lam₀ * A₁ + 2) + lam₀ * A₁ * B₁ * (lam₀ * B₂ - 2))

/-- For all positive weights, the `LG-MH-Z4.tex:2080` formula is strictly smaller than the true
second derivative `psiSecondDerivXX`. -/
theorem erratum5_psi_second_deriv_ne_all {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    paperPsiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ < psiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ ∧
      paperPsiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ ≠ psiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ := by
  intro lam₀
  have hlam₀ : 0 < lam₀ := lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂
  have hdiff : psiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ - paperPsiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ =
      4 * lam₀ ^ 3 * A₁ ^ 2 * A₂ * B₁ ^ 2 * B₂ / (A₁ + A₂) ^ 2 := by
    dsimp only [psiSecondDerivXX, paperPsiSecondDerivXX]; field_simp [(add_pos hA₁ hA₂).ne']; ring
  have hpos : 0 < psiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ -
      paperPsiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ := by rw [hdiff]; positivity
  exact ⟨by linarith, by linarith⟩

/-- Formalization Note #5 disproof 1 (`LG-MH-Z4.tex:2080`): at `(1, 1, 1, 1)` (`lam₀ = 2`), the true
`∂²Ψ/∂x²(2, 1)` equals `0`, whereas `paperPsiSecondDerivXX 1 1 1 1 2 = -8` (`0 ≠ -8`). -/
theorem erratum5_psi_second_deriv_disproof :
    let lam₀ := lamCrit2x2 1 1 1 1
    lam₀ = 2 ∧ HasDerivAt (fun x ↦ psiLim2x2Deriv 1 1 1 1 lam₀ x) 0 1 ∧
      paperPsiSecondDerivXX 1 1 1 1 lam₀ = -8 ∧ (0 : ℝ) ≠ -8 := by
  have hlam₀ : lamCrit2x2 1 1 1 1 = 2 := by
    rw [lamCrit2x2_diag zero_lt_one zero_lt_one]; norm_num
  have htrue : psiSecondDerivXX 1 1 1 1 (lamCrit2x2 1 1 1 1) = 0 := by
    rw [psiSecondDerivXX, hlam₀]; norm_num
  have hpap : paperPsiSecondDerivXX 1 1 1 1 (lamCrit2x2 1 1 1 1) = -8 := by
    dsimp only [paperPsiSecondDerivXX]; rw [hlam₀]; norm_num
  refine ⟨hlam₀, ?_, hpap, by norm_num⟩
  simpa only [htrue] using hasDerivAt_psiLim2x2Deriv_x_one (A₂ := 1) (B₁ := 1) (B₂ := 1)
    zero_lt_one zero_lt_one (lamCrit2x2 1 1 1 1)

/-- Formalization Note #5 disproof 2 (`LG-MH-Z4.tex:2087`): at `(1, 1, 1, 1)` (`lam₀ = 2`), the true
branch derivative `λ'(1)` equals `0`, whereas `paperPsiLam1 1 1 1 1 2 = -2` (`0 ≠ -2`). -/
theorem erratum5_psi_lam1_formula_disproof :
    let h1 : (0 : ℝ) < 1 := zero_lt_one; let lam₀ := lamCrit2x2 1 1 1 1
    lam₀ = 2 ∧ HasDerivAt (psiBifBranch h1 h1 h1 h1) 0 1 ∧
      paperPsiLam1 1 1 1 1 lam₀ = -2 ∧ (0 : ℝ) ≠ -2 := by
  have hlam₀ : lamCrit2x2 1 1 1 1 = 2 := by
    rw [lamCrit2x2_diag zero_lt_one zero_lt_one]; norm_num
  have hdiag : lam₁_psi 1 1 1 1 = 0 := by
    rw [lam₁_psi_eq_sub zero_lt_one zero_lt_one zero_lt_one zero_lt_one]; simp
  have hpap : paperPsiLam1 1 1 1 1 (lamCrit2x2 1 1 1 1) = -2 := by
    dsimp only [paperPsiLam1]; rw [hlam₀]; norm_num
  exact ⟨hlam₀, hdiag ▸ hasDerivAt_psiBifBranch zero_lt_one zero_lt_one zero_lt_one zero_lt_one,
    hpap, by norm_num⟩

/-- Formalization Note #5 disproof 3 (`LG-MH-Z4.tex:2089–2097`): at
`(A₁, A₂, B₁, B₂) = (1, 2, 3/2, 1/2)`, all hypotheses `B₂ < A₁ < B₁`, `A₁ < A₂`, and
`λ₀² B₂² < 4` hold (`lam₀ = 2`), yet the true branch slope is `+1 / 2 > 0` (NOT `< 0`), and
`lam₀ < psiBifBranch x` for `x > 1` near `1`. -/
theorem erratum5_psi_neg_criteria_counterexample :
    let A₁ : ℝ := 1; let A₂ : ℝ := 2; let B₁ : ℝ := 3 / 2; let B₂ : ℝ := 1 / 2
    let hA₁ : 0 < A₁ := zero_lt_one
    let hA₂ : 0 < A₂ := zero_lt_two
    let hB₁ : 0 < B₁ := div_pos (Nat.cast_pos.mpr (Nat.succ_pos 2)) zero_lt_two
    let hB₂ : 0 < B₂ := div_pos zero_lt_one zero_lt_two
    let lam₀ := lamCrit2x2 A₁ A₂ B₁ B₂
    B₂ < A₁ ∧ A₁ < B₁ ∧ A₁ < A₂ ∧ lam₀ = 2 ∧ lam₀ ^ 2 * B₂ ^ 2 < 4 ∧
      HasDerivAt (psiBifBranch hA₁ hA₂ hB₁ hB₂) (1 / 2) 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (∀ᶠ x in 𝓝[>] (1 : ℝ), lam₀ < psiBifBranch hA₁ hA₂ hB₁ hB₂ x) ∧
      paperPsiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ ≠ psiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ ∧
      paperPsiLam1 A₁ A₂ B₁ B₂ lam₀ ≠ 1 / 2 := by
  intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ lam₀
  have hlam₀ : lam₀ = 2 := by
    dsimp only [lam₀]; rw [lamCrit2x2_def]
    rw [show ((1 : ℝ) + 2) * (3 / 2 + 1 / 2) / (1 * 2 * (3 / 2) * (1 / 2)) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have htrue : lam₁_psi A₁ A₂ B₁ B₂ = 1 / 2 := by
    rw [lam₁_psi_def]; dsimp only; rw [show lamCrit2x2 A₁ A₂ B₁ B₂ = 2 from hlam₀]; norm_num
  have hd : HasDerivAt (psiBifBranch hA₁ hA₂ hB₁ hB₂) (1 / 2) 1 :=
    htrue ▸ hasDerivAt_psiBifBranch hA₁ hA₂ hB₁ hB₂
  have hev_gt : ∀ᶠ x in 𝓝[>] (1 : ℝ), lam₀ < psiBifBranch hA₁ hA₂ hB₁ hB₂ x := by
    have h1 := psiBifBranch_one hA₁ hA₂ hB₁ hB₂
    have hright : ∀ᶠ x in 𝓝[>] (1 : ℝ), 0 < slope (psiBifBranch hA₁ hA₂ hB₁ hB₂) 1 x :=
      nhdsWithin_mono (1 : ℝ) (s := Ioi (1 : ℝ)) (t := ({1} : Set ℝ)ᶜ)
        (fun _ hx h ↦ hx.ne' (mem_singleton_iff.mp h))
        ((hasDerivAt_iff_tendsto_slope.mp hd).eventually
          (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [hright, self_mem_nhdsWithin] with x hxs hx1
    rw [slope_def_field, h1] at hxs
    have hpos : 0 < x - 1 := sub_pos.mpr hx1
    rw [div_pos_iff] at hxs
    rcases hxs with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact sub_pos.mp hnum
    · exact absurd hpos hden.not_gt
  have h2xx : paperPsiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ ≠ psiSecondDerivXX A₁ A₂ B₁ B₂ lam₀ := by
    dsimp only [paperPsiSecondDerivXX, psiSecondDerivXX]; rw [hlam₀]; norm_num
  have h2l1 : paperPsiLam1 A₁ A₂ B₁ B₂ lam₀ ≠ 1 / 2 := by
    dsimp only [paperPsiLam1]; rw [hlam₀]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, hlam₀, by rw [hlam₀]; norm_num, hd,
    by norm_num, hev_gt, h2xx, h2l1⟩

end Papers.arxiv_2212_11280
