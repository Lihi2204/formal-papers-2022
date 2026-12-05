module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00406.StronglyConvexStep

/-!
# Strongly Convex Q-Linear Iterate Convergence of SNSPP (Theorem 5.4)

Formalizes Theorem 5.4 (`thm:str_convex_case`, `spp_article.tex:626-640`, proof
`spp_article.tex:1324-1446`) of `arXiv:2204.00406` (`v1`) under standard Lean axioms:

* Option I inexactness constant `c(α)` (`stronglyConvexOptionIConst`) and single-step expected
  squared-distance recursion (`optionI_inner_step_expectation_le`) building on the shared step
  and variance helpers in `Papers.arxiv_2204_00406.StronglyConvexStep`.
* One-epoch second-moment contraction (`stronglyConvex_snspp_optionI_epoch_le`,
  `spp_article.tex:1438-1443`) under Option I when `φ` is `μ_φ`-strongly convex (`0 ≤ μ_φ`),
  `ψ = f + φ` is `μ`-strongly convex (`0 < μ`), `μ_φ I - M_N ⪰ μ I`, the constant step size
  satisfies `α ≤ [L + √(2/b) m L̄]⁻¹`, and inner tolerances satisfy
  `ε_k^s ≤ δ_s ‖F_nat(x̃^s)‖` with `(1 + α μ_φ) δ_s ≤ min (2 α μ) (1 / 2)`.
* Theorem 5.4 (`thm:str_convex_case`, `stronglyConvex_snspp_iterate_convergence`): when
  `0 < δ_s → 0`, there exist `C ≥ 0` and `S₀ : ℕ` such that for all `s ≥ S₀`,
  `E[‖x̃^{s+1} - x⋆‖^2] ≤ (1 - 2 α μ / (1 + α (μ_φ + μ)) + C δ_s) E[‖x̃^s - x⋆‖^2]`, and
  `E[‖x̃^s - x⋆‖^2] → 0` Q-linearly as `s → ∞`.

## Main declarations

* `Papers.arxiv_2204_00406.stronglyConvexOptionIConst`
* `Papers.arxiv_2204_00406.stronglyConvex_snspp_optionI_epoch_le`
* `Papers.arxiv_2204_00406.stronglyConvex_snspp_iterate_convergence`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  (lines 626--640, proof lines 1324--1446):
  `stronglyConvexOptionIConst`, `stronglyConvex_snspp_optionI_epoch_le`,
  `stronglyConvex_snspp_iterate_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2204_00406

/-! ### Theorem 5.4 (`thm:str_convex_case`): Option I Q-Linear Iterate Convergence -/

/-- Inexactness error constant `c(α)` in the Option I strong-convexity analysis
(`spp_article.tex:1433`, evaluated at `ρ₁ = δ_s` with `0 < δ_s ≤ 1`). -/
def stronglyConvexOptionIConst {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (L μPhi : ℝ) (α : ℝ≥0) (b : ℕ) : ℝ :=
  ((1 + (α : ℝ) * μPhi) + (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2) *
    (aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 * (α : ℝ) ^ 2

/-- Unfolded definition of `stronglyConvexOptionIConst`. -/
theorem stronglyConvexOptionIConst_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (L μPhi : ℝ) (α : ℝ≥0) (b : ℕ) :
    stronglyConvexOptionIConst P MA L μPhi α b =
      ((1 + (α : ℝ) * μPhi) + (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2) *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 * (α : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem stronglyConvexOptionIConst_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (L μPhi : ℝ) (α : ℝ≥0) (b : ℕ) :
    stronglyConvexOptionIConst P MA L μPhi α b =
      ((1 + (α : ℝ) * μPhi) + (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2) *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 * (α : ℝ) ^ 2 := by rfl

private lemma stronglyConvexOptionIConst_nonneg {N n : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (MA : MainAssumptions P) {L μPhi : ℝ}
    (hL : 0 ≤ L) (hμPhi : 0 ≤ μPhi) (α : ℝ≥0) (b : ℕ) :
    0 ≤ stronglyConvexOptionIConst P MA L μPhi α b := by
  rw [stronglyConvexOptionIConst_apply]
  positivity [aBar_nonneg P, lBar_nonneg MA, mBar_nonneg MA]

private lemma inexact_step_sq_terms_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L μPhi : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμPhi : 0 ≤ μPhi)
    {α : ℝ≥0} (hα : 0 < α) {ε δs ρ₁ : ℝ} (hb : 0 < b)
    (κ : Fin b → Fin N) (x xTilde xPlus xStar : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ)
    (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hε_nn : 0 ≤ ε) (hδ_nn : 0 ≤ δs)
    (htol : ε ≤ δs * ‖fNat (gradFFull P) P.phi xTilde‖)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    let hatXPlus := snsppUpdate P MA.gamma α κ x xTilde
      ((isInexactSNSSPStep_iff P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ).mp hstep).2.choose
    (α : ℝ) ^ 2 * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 +
      (1 + (α : ℝ) * μPhi) * (ρ₁⁻¹ - 1) * ‖hatXPlus - xPlus‖ ^ 2 ≤
    ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 + (1 + (α : ℝ) * μPhi) * ρ₁⁻¹) *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 := by
  intro hatXPlus
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hstep' := (isInexactSNSSPStep_iff P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ).mp hstep
  have herr_x : ‖hatXPlus - xPlus‖ ≤
      (α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε := by
    rw [norm_sub_rev]
    exact norm_snsppUpdate_sub_exact_le P hα (muStar_pos MA) hb hstep'.1 hstep'.2.choose_spec.2
  have htol_le : ε ≤ δs * (2 + L) * ‖xTilde - xStar‖ := by
    have h1 := htol.trans (mul_le_mul_of_nonneg_left
      (norm_fNat_le_of_isMinOn hL hxStar_dom hxStar_min xTilde) hδ_nn)
    linarith [show δs * ((2 + L) * ‖xTilde - xStar‖) = δs * (2 + L) * ‖xTilde - xStar‖ by ring]
  have htol_sq : ε ^ 2 ≤ δs ^ 2 * (2 + L) ^ 2 * ‖xTilde - xStar‖ ^ 2 := by
    refine (pow_le_pow_left₀ hε_nn htol_le 2).trans_eq ?_; ring
  have hconst_sq : (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) ^ 2 =
      aBar P / (muStar MA ^ 2 * (b : ℝ)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (aBar_nonneg P), Real.sq_sqrt hb'.le]
  have hhat_sq : ‖hatXPlus - xPlus‖ ^ 2 ≤
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) *
        (δs ^ 2 * (2 + L) ^ 2 * ‖xTilde - xStar‖ ^ 2) := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) herr_x 2
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (aBar_nonneg P), Real.sq_sqrt hb'.le] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left htol_sq (by positivity [aBar_nonneg P]))
  have hhat_bnd : (1 + (α : ℝ) * μPhi) * (ρ₁⁻¹ - 1) * ‖hatXPlus - xPlus‖ ^ 2 ≤
      (1 + (α : ℝ) * μPhi) * ρ₁⁻¹ *
        ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
        δs ^ 2 * ‖xTilde - xStar‖ ^ 2 := by
    have h1 : ρ₁⁻¹ - 1 ≤ ρ₁⁻¹ := by linarith
    have h1a : 0 ≤ 1 + (α : ℝ) * μPhi :=
      add_nonneg zero_le_one (mul_nonneg α.coe_nonneg hμPhi)
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h1a) hhat_sq (sq_nonneg _)
      (mul_nonneg h1a (inv_nonneg.mpr hρ₁.1.le))
    refine h3.trans_eq ?_; ring
  have hh_bnd : (α : ℝ) ^ 2 * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
      (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 ≤
      (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 *
        ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
        δs ^ 2 * ‖xTilde - xStar‖ ^ 2 := by
    have h1 : (α : ℝ) ^ 2 * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 =
        ((α : ℝ) ^ 2 * (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 *
          (aBar P / (muStar MA ^ 2 * (b : ℝ)))) * ε ^ 2 := by
      rw [mul_pow, mul_pow, hconst_sq]; ring
    have hpos : 0 ≤ (α : ℝ) ^ 2 * (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (div_nonneg (aBar_nonneg P) (mul_nonneg (sq_nonneg _) hb'.le))
    rw [h1]
    exact (mul_le_mul_of_nonneg_left htol_sq hpos).trans_eq (by ring)
  linarith [show ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 + (1 + (α : ℝ) * μPhi) * ρ₁⁻¹) *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 =
    (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 +
    (1 + (α : ℝ) * μPhi) * ρ₁⁻¹ *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 by ring]

private lemma optionI_inexact_step_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L μPhi : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμPhi : 0 ≤ μPhi)
    {α : ℝ≥0} (hα : 0 < α) {ε δs : ℝ} (hb : 0 < b)
    (κ : Fin b → Fin N) (x xTilde xPlus xStar : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ)
    (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hε_nn : 0 ≤ ε) (hδ_s : δs ∈ Set.Ioo (0 : ℝ) 1)
    (htol : ε ≤ δs * ‖fNat (gradFFull P) P.phi xTilde‖) :
    let hatXPlus := snsppUpdate P MA.gamma α κ x xTilde
      ((isInexactSNSSPStep_iff P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ).mp hstep).2.choose
    (α : ℝ) ^ 2 * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 +
      (1 + (α : ℝ) * μPhi) * (δs⁻¹ - 1) * ‖hatXPlus - xPlus‖ ^ 2 ≤
    stronglyConvexOptionIConst P MA L μPhi α b * δs * ‖xTilde - xStar‖ ^ 2 := by
  intro hatXPlus
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h0 := inexact_step_sq_terms_le MA hL hμPhi hα hb κ x xTilde xPlus xStar hstep
    hxStar_dom hxStar_min hε_nn hδ_s.1.le htol hδ_s
  dsimp only at h0
  rw [stronglyConvexOptionIConst_apply]
  have hinv_cancel : ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 +
      (1 + (α : ℝ) * μPhi) * δs⁻¹) *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 =
      ((1 + (α : ℝ) * μPhi) + (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 * δs) *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 * (α : ℝ) ^ 2 *
        δs * ‖xTilde - xStar‖ ^ 2 := by
    field_simp [hδ_s.1.ne']; ring
  have hδ_le1 : (1 + (α : ℝ) * μPhi) + (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 * δs ≤
      (1 + (α : ℝ) * μPhi) + (1 + (α : ℝ) * (lBar P MA + mBar P MA)) ^ 2 :=
    add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) hδ_s.2.le) _
  have hpos1 : 0 ≤ (aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 * (α : ℝ) ^ 2 * δs :=
    mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (aBar_nonneg P) (mul_nonneg (sq_nonneg _) hb'.le))
      (sq_nonneg _)) (sq_nonneg _)) hδ_s.1.le
  have hmul1 := mul_le_mul_of_nonneg_right hδ_le1 hpos1
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg ‖xTilde - xStar‖)
  rw [hinv_cancel] at h0
  exact h0.trans (by simpa only [mul_assoc] using hmul2)

private lemma combine_optionI_step_real {α μPhi μ δs dNext dCurr psiDiff err termM
    varTerm stepSqTerm tolTerm hatErr errConst dTilde : ℝ}
    (hs1 : (1 + α * μPhi) * (1 - δs) * dNext - dCurr ≤
      2 * α * psiDiff + 2 * α * err + α * termM + varTerm - stepSqTerm + tolTerm +
        (1 + α * μPhi) * (δs⁻¹ - 1) * hatErr)
    (hpsi : 2 * α * psiDiff ≤ -α * μ * dNext)
    (hmet : α * termM ≤ α * ((μPhi - μ) * dCurr))
    (hinex : tolTerm + (1 + α * μPhi) * (δs⁻¹ - 1) * hatErr ≤ errConst * δs * dTilde) :
    (1 + α * (μPhi + μ) - (1 + α * μPhi) * δs) * dNext ≤
      (1 + α * (μPhi - μ)) * dCurr + 2 * α * err + varTerm - stepSqTerm +
        errConst * δs * dTilde := by
  have hlhs : (1 + α * (μPhi + μ) - (1 + α * μPhi) * δs) * dNext =
      (1 + α * μPhi) * (1 - δs) * dNext + α * μ * dNext := by ring
  have hrhs : (1 + α * (μPhi - μ)) * dCurr = dCurr + α * ((μPhi - μ) * dCurr) := by ring
  linarith only [hs1, hpsi, hmet, hinex, hlhs, hrhs]

private lemma optionI_inner_step_ae_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P} {L μPhi μ : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    (hμPhi : 0 ≤ μPhi)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hmetric : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, (fullM P MA.gamma).toEuclideanLin v⟫_ℝ ≤ (μPhi - μ) * ‖v‖ ^ 2)
    {innerLen : ℕ} {innerLen_pos : 0 < innerLen} {α : ℝ≥0} {hα : 0 < α}
    {b : ℕ} {hb_pos : 0 < b} {hb_le : b ≤ N} {option : SNSPPOption}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      option PMeas ℱ)
    {δ : ℕ → ℝ}
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    {s k : ℕ} (hk : k < innerLen) (hδ_s : δ s ∈ Set.Ioo (0 : ℝ) 1)
    {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ (lBar P MA = 0 ∨ innerLen = 1)))
    (hxInner_k : MemLp (run.xInner s k) 2 PMeas)
    (hxTilde : MemLp (run.xTilde s) 2 PMeas) :
    ∀ᵐ ω ∂PMeas,
      (1 + (α : ℝ) * (μPhi + μ) - (1 + (α : ℝ) * μPhi) * δ s) *
          ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 ≤
        (1 + (α : ℝ) * (μPhi - μ)) * ‖run.xInner s k ω - xStar‖ ^ 2 +
          2 * (α : ℝ) *
            stochStepErr P MA.gamma (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) xStar +
          ((α : ℝ) / ρ₂) *
            ‖gradFFull P (run.xInner s k ω) -
              sampledGradF P (run.S s k ω) (run.xInner s k ω) -
              vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 -
          (1 - (L + ρ₂) * (α : ℝ)) * ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 +
          stronglyConvexOptionIConst P MA L μPhi α b * δ s * ‖run.xTilde s ω - xStar‖ ^ 2 := by
  have hS_meas : Measurable (run.S s k) := (run.S_meas s k).mono (ℱ.le _) le_rfl
  have hg_ae_zero : ρ₂ = 0 → ∀ᵐ ω ∂PMeas,
      gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
        vrShift P (run.S s k ω) (run.xTilde s ω) = 0 := by
    intro rfl
    rcases hρ₂ with h | ⟨_, hl0 | hm1⟩
    · linarith
    · have hv := integral_vrGrad_norm_sq_lipschitz_le run hk hxInner_k hxTilde
      rw [hl0] at hv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, zero_mul] at hv
      have hint := integrable_norm_vrGrad_sub_sq_of_memLp MA hxInner_k hxTilde hS_meas
      simp_rw [← norm_grad_sub_vrShift_sq_eq] at hint
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp
        (le_antisymm hv (integral_nonneg fun _ ↦ sq_nonneg _))
      filter_upwards [hae] with ω hω
      have hsq0 : ‖gradFFull P (run.xInner s k ω) -
          sampledGradF P (run.S s k ω) (run.xInner s k ω) -
          vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 = 0 := hω
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
    · have hk0 : k = 0 := by omega
      subst hk0
      refine .of_forall fun ω ↦ ?_
      rw [run.xInner_zero s ω, vrShift_apply]; abel
  have hρ₂_ae : ∀ᵐ ω ∂PMeas, 0 < ρ₂ ∨ (ρ₂ = 0 ∧
      gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
        vrShift P (run.S s k ω) (run.xTilde s ω) = 0) := by
    rcases hρ₂ with h | ⟨rfl, _⟩
    · exact .of_forall fun _ ↦ Or.inl h
    · filter_upwards [hg_ae_zero rfl] with ω hω; exact Or.inr ⟨rfl, hω⟩
  filter_upwards [hρ₂_ae] with ω hρ₂_ω
  have hs1 := strongConvex_snspp_step_pointwise_general MA hL hμPhi hphi_sc hα hb_pos
    (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) (run.xInner s (k + 1) ω)
    (run.step_spec s k ω hk) hxStar_dom hδ_s hρ₂_ω
  dsimp only at hs1
  have hquad := half_mul_norm_sq_le_psiObjReal_sub_of_isMinOn hpsi_sc hxStar_dom hxStar_min
    (run.phi_xInner_ne_top s (k + 1) ω (Nat.succ_le_of_lt hk))
  have hpsi_2a : 2 * (α : ℝ) * (psiObjReal P xStar - psiObjReal P (run.xInner s (k + 1) ω)) ≤
      -(α : ℝ) * μ * ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 * (α : ℝ))
    linarith only [h1, show 2 * (α : ℝ) * ((μ / 2) * ‖run.xInner s (k + 1) ω - xStar‖ ^ 2) =
      (α : ℝ) * μ * ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 by ring]
  have hmet_a : (α : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (xStar - run.xInner s k ω) ^ 2 ≤
      (α : ℝ) * ((μPhi - μ) * ‖run.xInner s k ω - xStar‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ α.coe_nonneg
    rw [Matrix.weightedNorm_sq_of_posSemidef (fullM_posSemidef_and_norm_le MA).1, norm_sub_rev]
    exact hmetric (xStar - run.xInner s k ω)
  have h_inex := optionI_inexact_step_le MA hL hμPhi hα hb_pos (run.S s k ω)
    (run.xInner s k ω) (run.xTilde s ω) (run.xInner s (k + 1) ω) xStar
    (run.step_spec s k ω hk) hxStar_dom hxStar_min (run.tol_nonneg s k ω)
    hδ_s (htol s k ω hk)
  dsimp only at h_inex
  exact combine_optionI_step_real hs1 hpsi_2a hmet_a h_inex

private lemma optionI_inner_step_expectation_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P} {L μPhi μ : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    (hμPhi : 0 ≤ μPhi)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hmetric : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, (fullM P MA.gamma).toEuclideanLin v⟫_ℝ ≤ (μPhi - μ) * ‖v‖ ^ 2)
    {innerLen : ℕ} {innerLen_pos : 0 < innerLen} {α : ℝ≥0} {hα : 0 < α}
    {b : ℕ} {hb_pos : 0 < b} {hb_le : b ≤ N} {option : SNSPPOption}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      option PMeas ℱ)
    {δ : ℕ → ℝ}
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    {s k : ℕ} (hk : k < innerLen) (hδ_s : δ s ∈ Set.Ioo (0 : ℝ) 1)
    {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ (lBar P MA = 0 ∨ innerLen = 1)))
    (hxInner_k : MemLp (run.xInner s k) 2 PMeas)
    (hxInner_k1 : MemLp (run.xInner s (k + 1)) 2 PMeas)
    (hxTilde : MemLp (run.xTilde s) 2 PMeas) :
    (1 + (α : ℝ) * (μPhi + μ) - (1 + (α : ℝ) * μPhi) * δ s) *
        ∫ ω, ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 ∂PMeas ≤
      (1 + (α : ℝ) * (μPhi - μ)) * ∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 ∂PMeas +
        ((α : ℝ) / ρ₂) *
          ∫ ω, ‖gradFFull P (run.xInner s k ω) -
            sampledGradF P (run.S s k ω) (run.xInner s k ω) -
            vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas -
        (1 - (L + ρ₂) * (α : ℝ)) *
          ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂PMeas +
        stronglyConvexOptionIConst P MA L μPhi α b * δ s *
          ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
  have hS_meas : Measurable (run.S s k) := (run.S_meas s k).mono (ℱ.le _) le_rfl
  have hpt := optionI_inner_step_ae_le hL hμPhi hphi_sc hpsi_sc hxStar_dom hxStar_min hmetric
    run htol hk hδ_s hρ₂ hxInner_k hxTilde
  have hd_k1 : Integrable (fun ω ↦ ‖run.xInner s (k + 1) ω - xStar‖ ^ 2) PMeas :=
    (hxInner_k1.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_k : Integrable (fun ω ↦ ‖run.xInner s k ω - xStar‖ ^ 2) PMeas :=
    (hxInner_k.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_t : Integrable (fun ω ↦ ‖run.xTilde s ω - xStar‖ ^ 2) PMeas :=
    (hxTilde.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hstep_sq : Integrable (fun ω ↦ ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2) PMeas :=
    (hxInner_k1.sub hxInner_k).integrable_norm_pow (by norm_num)
  have herr_int := integrable_stochStepErr_of_memLp MA hb_pos hxInner_k hxTilde hS_meas xStar
  have hvar_int : Integrable (fun ω ↦ ‖gradFFull P (run.xInner s k ω) -
      sampledGradF P (run.S s k ω) (run.xInner s k ω) -
      vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2) PMeas := by
    simp_rw [norm_grad_sub_vrShift_sq_eq]
    exact integrable_norm_vrGrad_sub_sq_of_memLp MA hxInner_k hxTilde hS_meas
  have herr_zero : ∫ ω, stochStepErr P MA.gamma (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω)
      xStar ∂PMeas = 0 := by
    have hcond := condExp_stochStepErr_ae_eq_zero MA hb_pos (ℱ.le (s * innerLen + k))
      (run.xInner_meas s k hk.le)
      ((run.xTilde_meas s).mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl)
      hS_meas (run.S_indep s k) (run.S_law s k)
      (isAdmissibleSampling_uniformWithReplacement hb_pos P.N_pos) xStar herr_int
    rw [← integral_condExp (ℱ.le (s * innerLen + k)), integral_congr_ae hcond, Pi.zero_def,
      integral_zero]
  have hint_mono := integral_mono_ae
    (hd_k1.const_mul _)
    (((((hd_k.const_mul _).add (herr_int.const_mul _)).add (hvar_int.const_mul _)).sub
      (hstep_sq.const_mul _)).add (hd_t.const_mul _))
    hpt
  rw [integral_const_mul] at hint_mono
  have hrhs_eq :
      (∫ ω, (1 + (α : ℝ) * (μPhi - μ)) * ‖run.xInner s k ω - xStar‖ ^ 2 +
          2 * (α : ℝ) *
            stochStepErr P MA.gamma (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) xStar +
          ((α : ℝ) / ρ₂) *
            ‖gradFFull P (run.xInner s k ω) -
              sampledGradF P (run.S s k ω) (run.xInner s k ω) -
              vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 -
          (1 - (L + ρ₂) * (α : ℝ)) * ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 +
          stronglyConvexOptionIConst P MA L μPhi α b * δ s *
            ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas) =
        (1 + (α : ℝ) * (μPhi - μ)) * ∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 ∂PMeas +
          ((α : ℝ) / ρ₂) *
            ∫ ω, ‖gradFFull P (run.xInner s k ω) -
              sampledGradF P (run.S s k ω) (run.xInner s k ω) -
              vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas -
          (1 - (L + ρ₂) * (α : ℝ)) *
            ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂PMeas +
          stronglyConvexOptionIConst P MA L μPhi α b * δ s *
            ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
    rw [integral_add _ (hd_t.const_mul _), integral_sub _ (hstep_sq.const_mul _),
      integral_add _ (hvar_int.const_mul _),
      integral_add (hd_k.const_mul _) (herr_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, herr_zero, mul_zero, add_zero]
    · exact (hd_k.const_mul _).add (herr_int.const_mul _)
    · exact ((hd_k.const_mul _).add (herr_int.const_mul _)).add (hvar_int.const_mul _)
    · exact (((hd_k.const_mul _).add (herr_int.const_mul _)).add (hvar_int.const_mul _)).sub
        (hstep_sq.const_mul _)
  exact hint_mono.trans_eq hrhs_eq

/-- One-epoch second-moment contraction inequality under Option I (`spp_article.tex:1438-1443`)
for any epoch `s` satisfying `(1 + α * μPhi) * δ s ≤ min (2 * α * μ) (1 / 2)`. -/
theorem stronglyConvex_snspp_optionI_epoch_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (_CA : ConjugateAssumptions P MA)
    {L μPhi μ : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    (hμPhi : 0 ≤ μPhi)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hmetric : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, (fullM P MA.gamma).toEuclideanLin v⟫_ℝ ≤ (μPhi - μ) * ‖v‖ ^ 2)
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen) {α : ℝ≥0} (hα : 0 < α)
    {b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ N)
    (hα_le : (α : ℝ) * (L + Real.sqrt (2 / (b : ℝ)) * (innerLen : ℝ) * lBar P MA) ≤ 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      .optionI PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ s, 0 < δ s)
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    {s : ℕ} (hs_small : (1 + (α : ℝ) * μPhi) * δ s ≤ min (2 * (α : ℝ) * μ) (1 / 2)) :
    (1 + (α : ℝ) * (μPhi + μ) - (1 + (α : ℝ) * μPhi) * δ s) *
        ∫ ω, ‖run.xTilde (s + 1) ω - xStar‖ ^ 2 ∂PMeas ≤
      (1 + (α : ℝ) * (μPhi - μ) +
        stronglyConvexOptionIConst P MA L μPhi α b * (innerLen : ℝ) * δ s) *
        ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hm' : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have h1aμ : 1 ≤ 1 + (α : ℝ) * μPhi := by linarith [mul_nonneg α.coe_nonneg hμPhi]
  have hδ_le_half : δ s ≤ 1 / 2 := by nlinarith [le_min_iff.mp hs_small, hδ_pos s]
  have hδ_s : δ s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos s, by linarith⟩
  obtain ⟨hxInner_lp, hxTilde_lp, _, _⟩ :=
    memLp_of_relTol_lt run (fun t ↦ (hδ_pos t).le) htol
  let B : ℝ := lBar P MA *
    Real.sqrt (((innerLen : ℝ) * ((innerLen : ℝ) - 1)) / (2 * (b : ℝ)))
  have hB_nonneg : 0 ≤ B := by positivity [lBar_nonneg MA]
  have h2B_le : 2 * B ≤ Real.sqrt (2 / (b : ℝ)) * (innerLen : ℝ) * lBar P MA := by
    have hsq : (2 * B) ^ 2 ≤ (Real.sqrt (2 / (b : ℝ)) * (innerLen : ℝ) * lBar P MA) ^ 2 := by
      have hm1 : (innerLen : ℝ) - 1 ≤ (innerLen : ℝ) := by linarith
      have harg_nn : 0 ≤ ((innerLen : ℝ) * ((innerLen : ℝ) - 1)) / (2 * (b : ℝ)) := by
        have : (1 : ℝ) ≤ innerLen := by exact_mod_cast innerLen_pos
        positivity
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hb'.le),
        Real.sq_sqrt harg_nn]
      have hid : (2 : ℝ) ^ 2 * (lBar P MA ^ 2 *
          (((innerLen : ℝ) * ((innerLen : ℝ) - 1)) / (2 * (b : ℝ)))) =
          (2 / (b : ℝ)) * ((innerLen : ℝ) * ((innerLen : ℝ) - 1)) * lBar P MA ^ 2 := by
        field_simp [hb'.ne']
      rw [hid]
      have hmul : (innerLen : ℝ) * ((innerLen : ℝ) - 1) ≤ (innerLen : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_two hb'.le)) (sq_nonneg _)
    nlinarith [show 0 ≤ Real.sqrt (2 / (b : ℝ)) * (innerLen : ℝ) * lBar P MA by
      positivity [lBar_nonneg MA]]
  let ρ₂ : ℝ := B
  have hρ₂_cond : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ (lBar P MA = 0 ∨ innerLen = 1)) := by
    rcases eq_or_lt_of_le hB_nonneg with h0 | hpos
    · right; refine ⟨h0.symm, ?_⟩
      rcases mul_eq_zero.mp h0.symm with hl0 | hsq0
      · exact Or.inl hl0
      · right
        have harg0 : ((innerLen : ℝ) * ((innerLen : ℝ) - 1)) / (2 * (b : ℝ)) ≤ 0 :=
          (Real.sqrt_eq_zero'.mp hsq0)
        have hprod0 : (innerLen : ℝ) * ((innerLen : ℝ) - 1) ≤ 0 := by
          have := mul_le_mul_of_nonneg_right harg0 (by positivity : 0 ≤ 2 * (b : ℝ))
          rwa [div_mul_cancel₀ _ (by positivity : (2 * (b : ℝ)) ≠ 0), zero_mul] at this
        have hm1_le : (innerLen : ℝ) - 1 ≤ 0 := nonpos_of_mul_nonpos_right hprod0 hm'
        have hm_le1 : innerLen ≤ 1 := by exact_mod_cast (show (innerLen : ℝ) ≤ 1 by linarith)
        omega
    · exact Or.inl hpos
  let d : ℕ → ℝ := fun k ↦ ∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 ∂PMeas
  let stepSq : ℕ → ℝ := fun k ↦ ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂PMeas
  let varTerm : ℕ → ℝ := fun k ↦
    ∫ ω, ‖gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
      vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas
  let aLhs : ℝ := 1 + (α : ℝ) * (μPhi + μ) - (1 + (α : ℝ) * μPhi) * δ s
  let aRhs : ℝ := 1 + (α : ℝ) * (μPhi - μ)
  let errS : ℝ := stronglyConvexOptionIConst P MA L μPhi α b * δ s *
    ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas
  have hsum_step : ∑ k ∈ Finset.range innerLen, (aLhs * d (k + 1)) ≤
      ∑ k ∈ Finset.range innerLen,
        (aRhs * d k + ((α : ℝ) / ρ₂) * varTerm k - (1 - (L + ρ₂) * (α : ℝ)) * stepSq k + errS) :=
    Finset.sum_le_sum fun k hk ↦ optionI_inner_step_expectation_le hL hμPhi hphi_sc hpsi_sc
      hxStar_dom hxStar_min hmetric run htol (Finset.mem_range.mp hk) hδ_s hρ₂_cond
      (hxInner_lp s k (Finset.mem_range.mp hk).le)
      (hxInner_lp s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
      (hxTilde_lp s)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_step
  have hvar_sum : ((α : ℝ) / ρ₂) * ∑ k ∈ Finset.range innerLen, varTerm k ≤
      (B * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k := by
    rcases hρ₂_cond with hρ₂_pos | ⟨hρ₂_0, _⟩
    · have h1 : ∑ k ∈ Finset.range innerLen, varTerm k ≤
          (lBar P MA ^ 2 / (b : ℝ)) *
            ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂PMeas := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ integral_vrGrad_norm_sq_lipschitz_le run
          (Finset.mem_range.mp hk) (hxInner_lp s k (Finset.mem_range.mp hk).le) (hxTilde_lp s)
      have hint_swap :
          ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂PMeas =
          ∫ ω, ∑ k ∈ Finset.range innerLen, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂PMeas :=
        (integral_finsetSum _ fun k hk ↦
          ((hxInner_lp s k (Finset.mem_range.mp hk).le).sub
            (hxTilde_lp s)).integrable_norm_pow (by norm_num)).symm
      have hint_step :
          ∑ k ∈ Finset.range innerLen, stepSq k =
          ∫ ω, ∑ k ∈ Finset.range innerLen,
            ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂PMeas :=
        (integral_finsetSum _ fun k hk ↦
          ((hxInner_lp s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).sub
            (hxInner_lp s k (Finset.mem_range.mp hk).le)).integrable_norm_pow (by norm_num)).symm
      have htel : ∫ ω, ∑ k ∈ Finset.range innerLen, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂PMeas ≤
          ((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2) *
            ∫ ω, ∑ k ∈ Finset.range innerLen,
              ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂PMeas := by
        rw [← integral_const_mul]
        refine integral_mono_ae
          (integrable_finsetSum _ fun k hk ↦
            ((hxInner_lp s k (Finset.mem_range.mp hk).le).sub
              (hxTilde_lp s)).integrable_norm_pow (by norm_num))
          ((integrable_finsetSum _ fun k hk ↦
            ((hxInner_lp s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).sub
              (hxInner_lp s k (Finset.mem_range.mp hk).le)).integrable_norm_pow
              (by norm_num)).const_mul _)
          (.of_forall fun ω ↦ ?_)
        simpa only [run.xInner_zero s ω] using
          sum_range_norm_sub_zero_sq_le (fun k ↦ run.xInner s k ω) innerLen
      have h2 := mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left (hint_swap ▸ hint_step ▸ htel)
          (div_nonneg (sq_nonneg _) hb'.le)))
        (div_nonneg α.coe_nonneg hρ₂_pos.le)
      refine h2.trans_eq ?_
      have hB_sq : B ^ 2 =
        lBar P MA ^ 2 * (((innerLen : ℝ) * ((innerLen : ℝ) - 1)) / (2 * (b : ℝ))) := by
        have harg_nn : 0 ≤ ((innerLen : ℝ) * ((innerLen : ℝ) - 1)) / (2 * (b : ℝ)) := by
          have : (1 : ℝ) ≤ innerLen := by exact_mod_cast innerLen_pos
          positivity
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt harg_nn]
      have hρ₂_eq : ρ₂ = B := rfl
      rw [hρ₂_eq] at hρ₂_pos ⊢
      calc ((α : ℝ) / B) * ((lBar P MA ^ 2 / (b : ℝ)) *
              (((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2) *
                ∑ k ∈ Finset.range innerLen, stepSq k))
          = ((α : ℝ) / B) * (B ^ 2) * ∑ k ∈ Finset.range innerLen, stepSq k := by
              rw [hB_sq]; field_simp [hb'.ne']
        _ = (B * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k := by
              field_simp [hρ₂_pos.ne']
    · rw [hρ₂_0]
      simp only [div_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hB_nonneg α.coe_nonneg)
        (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hstep_cancel :
      ((α : ℝ) / ρ₂) * ∑ k ∈ Finset.range innerLen, varTerm k -
        (1 - (L + ρ₂) * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k ≤ 0 := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range innerLen, stepSq k :=
      Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef_le : (L + ρ₂ + B) * (α : ℝ) ≤ 1 := by
      have : L + ρ₂ + B ≤ L + Real.sqrt (2 / (b : ℝ)) * (innerLen : ℝ) * lBar P MA := by
        dsimp only [ρ₂]; linarith only [h2B_le]
      exact (mul_le_mul_of_nonneg_right this α.coe_nonneg).trans (by rwa [mul_comm])
    have h1 : (B * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k -
        (1 - (L + ρ₂) * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k =
        -((1 - (L + ρ₂ + B) * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k) := by ring
    have h2 : 0 ≤ (1 - (L + ρ₂ + B) * (α : ℝ)) * ∑ k ∈ Finset.range innerLen, stepSq k :=
      mul_nonneg (sub_nonneg.mpr hcoef_le) hsum_nn
    linarith only [hvar_sum, h1, h2]
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have ha_le : aRhs ≤ aLhs := by
    have h1 := (le_min_iff.mp hs_small).1
    dsimp only [aRhs, aLhs]; linarith
  have hsplit_succ : ∑ k ∈ Finset.range innerLen, d (k + 1) =
      (∑ k ∈ Finset.Ico 1 innerLen, d k) + d innerLen := by
    have h1 := Finset.sum_range_succ' d innerLen
    have h2 := Finset.sum_range_succ d innerLen
    have h3 := Finset.sum_range_eq_add_Ico d innerLen_pos
    linarith
  have hsplit_base : ∑ k ∈ Finset.range innerLen, d k =
      d 0 + ∑ k ∈ Finset.Ico 1 innerLen, d k := by
    rw [Finset.sum_range_eq_add_Ico d innerLen_pos]
  have hico_le : aRhs * ∑ k ∈ Finset.Ico 1 innerLen, d k ≤
      aLhs * ∑ k ∈ Finset.Ico 1 innerLen, d k :=
    mul_le_mul_of_nonneg_right ha_le (Finset.sum_nonneg fun k _ ↦ hd_nn k)
  have hd_m : d innerLen = ∫ ω, ‖run.xTilde (s + 1) ω - xStar‖ ^ 2 ∂PMeas := by
    dsimp only [d]; congr 1; ext ω; rw [run.xTilde_succ s ω, snsppOuterOptionI_apply]
  have hd_0 : d 0 = ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
    dsimp only [d]; congr 1; ext ω; rw [run.xInner_zero s ω]
  dsimp only [aLhs, aRhs, errS] at hsum_step hsplit_succ hsplit_base hico_le
  rw [hsplit_succ, hsplit_base, hd_m, hd_0] at hsum_step
  linarith

/-- Theorem 5.4 (`thm:str_convex_case`, `spp_article.tex:626-640`): under `(A1)` and `(A4)`, if `φ`
and `ψ = f + φ` are `μ_φ`- and `μ`-strongly convex (`0 ≤ μ_φ`, `0 < μ`) with
`μ_φ I - M_N ⪰ μ I`, and `SNSPP` runs with Option I, constant step size
`α ≤ [L + √(2/b) m L̄]⁻¹`, constant batch size `b`, and relative tolerances
`ε_k^s ≤ δ_s ‖F_nat(x̃^s)‖` with `0 < δ_s → 0`, then `{x̃^s}` converges Q-linearly in mean square
to `xStar`. -/
theorem stronglyConvex_snspp_iterate_convergence {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    {L μPhi μ : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    (hμPhi : 0 ≤ μPhi) (hμ : 0 < μ)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hmetric : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, (fullM P MA.gamma).toEuclideanLin v⟫_ℝ ≤ (μPhi - μ) * ‖v‖ ^ 2)
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen) {α : ℝ≥0} (hα : 0 < α)
    {b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ N)
    (hα_le : (α : ℝ) * (L + Real.sqrt (2 / (b : ℝ)) * (innerLen : ℝ) * lBar P MA) ≤ 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      .optionI PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ s, 0 < δ s) (hδ_tendsto : Tendsto δ atTop (𝓝 0))
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖) :
    (∃ C : ℝ, 0 ≤ C ∧ ∃ S₀ : ℕ, ∀ s ≥ S₀,
      ∫ ω, ‖run.xTilde (s + 1) ω - xStar‖ ^ 2 ∂PMeas ≤
        (1 - 2 * (α : ℝ) * μ / (1 + (α : ℝ) * (μPhi + μ)) + C * δ s) *
          ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas) ∧
    Tendsto (fun s ↦ ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas) atTop (𝓝 0) := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  let cAlpha := stronglyConvexOptionIConst P MA L μPhi α b
  have hcAlpha_nn : 0 ≤ cAlpha := stronglyConvexOptionIConst_nonneg P MA hL.nonneg hμPhi α b
  let C : ℝ := 2 * (1 + (α : ℝ) * μPhi + cAlpha * (innerLen : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  let rate0 : ℝ := 2 * (α : ℝ) * μ / (1 + (α : ℝ) * (μPhi + μ))
  have hden0_pos : 0 < 1 + (α : ℝ) * (μPhi + μ) := by positivity
  have hrate0_pos : 0 < rate0 := div_pos (by positivity) hden0_pos
  have hev1 : ∀ᶠ s in atTop,
      (1 + (α : ℝ) * μPhi) * δ s ≤ min (2 * (α : ℝ) * μ) (1 / 2) := by
    have hlim : Tendsto (fun s ↦ (1 + (α : ℝ) * μPhi) * δ s) atTop (𝓝 0) := by
      simpa using hδ_tendsto.const_mul (1 + (α : ℝ) * μPhi)
    exact ((tendsto_order.mp hlim).2 (min (2 * (α : ℝ) * μ) (1 / 2))
      (lt_min (by positivity) (by norm_num))).mono fun s hs ↦ hs.le
  have hev2 : ∀ᶠ s in atTop, C * δ s ≤ rate0 / 2 := by
    have hlim : Tendsto (fun s ↦ C * δ s) atTop (𝓝 0) := by simpa using hδ_tendsto.const_mul C
    exact ((tendsto_order.mp hlim).2 (rate0 / 2) (half_pos hrate0_pos)).mono fun s hs ↦ hs.le
  rw [eventually_atTop] at hev1 hev2
  obtain ⟨S₁, hS₁⟩ := hev1
  obtain ⟨S₂, hS₂⟩ := hev2
  let S₀ : ℕ := max S₁ S₂
  have hstep_rate : ∀ s ≥ S₀,
      ∫ ω, ‖run.xTilde (s + 1) ω - xStar‖ ^ 2 ∂PMeas ≤
        (1 - rate0 + C * δ s) * ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
    intro s hs
    have hs1 := hS₁ s (le_trans (le_max_left S₁ S₂) hs)
    have hep := stronglyConvex_snspp_optionI_epoch_le MA CA hL hμPhi hphi_sc hpsi_sc
      hxStar_dom hxStar_min hmetric innerLen_pos hα hb_pos hb_le hα_le run hδ_pos htol hs1
    let aLhs : ℝ := 1 + (α : ℝ) * (μPhi + μ) - (1 + (α : ℝ) * μPhi) * δ s
    have haLhs_ge : 1 / 2 ≤ aLhs := by
      have := (le_min_iff.mp hs1).2
      dsimp only [aLhs]; linarith [mul_nonneg α.coe_nonneg hμPhi, mul_nonneg α.coe_nonneg hμ.le]
    have haLhs_pos : 0 < aLhs := by linarith
    have haLhs_le : aLhs ≤ 1 + (α : ℝ) * (μPhi + μ) := by
      dsimp only [aLhs]; linarith [mul_nonneg (by positivity : 0 ≤
        1 + (α : ℝ) * μPhi) (hδ_pos s).le]
    have hd_nn : 0 ≤ ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := integral_nonneg fun _ ↦ sq_nonneg _
    have hdiv : ∫ ω, ‖run.xTilde (s + 1) ω - xStar‖ ^ 2 ∂PMeas ≤
        ((1 + (α : ℝ) * (μPhi - μ) + cAlpha * (innerLen : ℝ) * δ s) / aLhs) *
          ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
      rw [div_mul_eq_mul_div, le_div_iff₀' haLhs_pos]
      exact hep
    have hcoef_le : (1 + (α : ℝ) * (μPhi - μ) + cAlpha * (innerLen : ℝ) * δ s) / aLhs ≤
        1 - rate0 + C * δ s := by
      rw [div_le_iff₀ haLhs_pos]
      have hnum_eq : 1 + (α : ℝ) * (μPhi - μ) + cAlpha * (innerLen : ℝ) * δ s =
          aLhs - 2 * (α : ℝ) * μ + (1 + (α : ℝ) * μPhi + cAlpha * (innerLen : ℝ)) * δ s := by
        dsimp only [aLhs]; ring
      have hrate_mul : rate0 * aLhs ≤ 2 * (α : ℝ) * μ := by
        dsimp only [rate0]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden0_pos]
        exact mul_le_mul_of_nonneg_left haLhs_le (by positivity)
      have hC_mul : (1 + (α : ℝ) * μPhi + cAlpha * (innerLen : ℝ)) * δ s ≤ C * δ s * aLhs := by
        have h1 : (1 + (α : ℝ) * μPhi + cAlpha * (innerLen : ℝ)) * δ s =
            C * δ s * (1 / 2) := by dsimp only [C]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left haLhs_ge (mul_nonneg hC_nn (hδ_pos s).le)
      have hrhs_eq : (1 - rate0 + C * δ s) * aLhs = aLhs - rate0 * aLhs + C * δ s * aLhs := by
        ring
      rw [hnum_eq, hrhs_eq]
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hcoef_le hd_nn)
  refine ⟨⟨C, hC_nn, S₀, hstep_rate⟩, ?_⟩
  let q : ℝ := 1 - rate0 / 2
  have hrate0_le_two : rate0 ≤ 2 := by
    dsimp only [rate0]
    rw [div_le_iff₀ hden0_pos]
    nlinarith [mul_nonneg α.coe_nonneg hμPhi, mul_nonneg α.coe_nonneg hμ.le]
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; linarith
  have hq_lt_one : q < 1 := by dsimp only [q]; linarith
  let dSeq : ℕ → ℝ := fun s ↦ ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas
  have hd_iter : ∀ t : ℕ, dSeq (S₀ + t) ≤ q ^ t * dSeq S₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      have h1 := hstep_rate (S₀ + t) (Nat.le_add_right S₀ t)
      have h2 := hS₂ (S₀ + t) (le_trans (le_max_right S₁ S₂) (Nat.le_add_right S₀ t))
      have hq_ge : 1 - rate0 + C * δ (S₀ + t) ≤ q := by dsimp only [q]; linarith
      have hd_nn : 0 ≤ dSeq (S₀ + t) := integral_nonneg fun _ ↦ sq_nonneg _
      have h3 : dSeq (S₀ + t + 1) ≤ q * dSeq (S₀ + t) :=
        h1.trans (mul_le_mul_of_nonneg_right hq_ge hd_nn)
      exact h3.trans (mul_le_mul_of_nonneg_left ih hq_nonneg)
  have htend_shift : Tendsto (fun t ↦ dSeq (S₀ + t)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℕ ↦ q ^ t * dSeq S₀) atTop (𝓝 (0 * dSeq S₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const _
    rw [zero_mul] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (.of_forall fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) (.of_forall hd_iter)
  have htend_dSeq : Tendsto dSeq atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat S₀).mp ?_
    simpa only [Nat.add_comm S₀] using htend_shift
  exact htend_dSeq

end Papers.arxiv_2204_00406
