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
# Strongly Convex Q-Linear Objective Convergence of SNSPP (Theorem 5.3)

Formalizes Theorem 5.3 (`thm:str_convex_case_obj`, `spp_article.tex:608-625`, proof
`spp_article.tex:1485-1540`) of `arXiv:2204.00406` (`v1`) under standard Lean axioms:

* Option II inexactness constant `c̃(α)` (`stronglyConvexOptionIIConst`, `spp_article.tex:1505`)
  and single-step expected recursion building on `Papers.arxiv_2204_00406.StronglyConvexStep`.
* Explicit one-epoch objective contraction (`stronglyConvex_snspp_obj_epoch_explicit_le`,
  Appendix C, `spp_article.tex:1517-1536`) for convex `f_i` (`γ_i = 0`) and Option II, covering
  both `0 < lBar P MA` and `lBar P MA = 0`.
* Theorem 5.3 (`thm:str_convex_case_obj`, `stronglyConvex_snspp_obj_convergence`): existence of
  `m₀ > 0` and `δ₀ > 0` (uniform across probability spaces) such that for all `m ≥ m₀` and
  `0 < δ_s ≤ δ₀`, `E[ψ(x̃^{s+1}) - ψ⋆] ≤ (1 - θ) E[ψ(x̃^s) - ψ⋆]` and `E[ψ(x̃^s) - ψ⋆] → 0`.
* Remark C.1 (`stronglyConvex_snspp_obj_epoch_le_of_phi_strongConvex`, `spp_article.tex:1538-1540`):
  when `φ` is `μ_φ`-strongly convex with `0 < μ_φ` and `ρ₁ ≤ min (1/2) (α μ_φ / (1 + α μ_φ))`,
  `1 ≤ (1 + α μ_φ)(1 - ρ₁)`, improving the inner factor to `1 - 2 lBar / (ρ₂ b)`.

## Main declarations

* `Papers.arxiv_2204_00406.stronglyConvexOptionIIConst`
* `Papers.arxiv_2204_00406.stronglyConvex_snspp_obj_epoch_explicit_le`
* `Papers.arxiv_2204_00406.stronglyConvex_snspp_obj_convergence`
* `Papers.arxiv_2204_00406.stronglyConvex_snspp_obj_epoch_le_of_phi_strongConvex`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  (lines 608--625, proof lines 1485--1536):
  `stronglyConvexOptionIIConst`, `stronglyConvex_snspp_obj_epoch_explicit_le`,
  `stronglyConvex_snspp_obj_convergence`.
* Remark C.1 (lines 1538--1540):
  `stronglyConvex_snspp_obj_epoch_le_of_phi_strongConvex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2204_00406

/-! ### Option II Inexactness Constant and Convexity/Metric Reductions -/

/-- Inexactness error constant `c̃(α)` in the Option II objective-value analysis
(`spp_article.tex:1505`). -/
def stronglyConvexOptionIIConst {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (L μPhi ρ₁ : ℝ) (α : ℝ≥0) (b : ℕ) : ℝ :=
  ((1 + (α : ℝ) * lBar P MA) ^ 2 + (1 + (α : ℝ) * μPhi) * ρ₁⁻¹) *
    ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2

/-- Unfolded definition of `stronglyConvexOptionIIConst`. -/
theorem stronglyConvexOptionIIConst_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (L μPhi ρ₁ : ℝ) (α : ℝ≥0) (b : ℕ) :
    stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b =
      ((1 + (α : ℝ) * lBar P MA) ^ 2 + (1 + (α : ℝ) * μPhi) * ρ₁⁻¹) *
        ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 := by rfl

@[simp, grind =]
theorem stronglyConvexOptionIIConst_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (L μPhi ρ₁ : ℝ) (α : ℝ≥0) (b : ℕ) :
    stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b =
      ((1 + (α : ℝ) * lBar P MA) ^ 2 + (1 + (α : ℝ) * μPhi) * ρ₁⁻¹) *
        ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 := by rfl

/-- Nonnegativity of `stronglyConvexOptionIIConst` when `0 ≤ μPhi` and `0 ≤ ρ₁`. -/
theorem stronglyConvexOptionIIConst_nonneg {N n : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (MA : MainAssumptions P) (L : ℝ) {μPhi ρ₁ : ℝ}
    (hμPhi : 0 ≤ μPhi) (hρ₁ : 0 ≤ ρ₁) (α : ℝ≥0) (b : ℕ) :
    0 ≤ stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b := by
  rw [stronglyConvexOptionIIConst_apply]
  positivity [aBar_nonneg P, lBar_nonneg MA]

private lemma fullM_eq_zero_of_gamma_eq_zero {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {γ : Fin N → ℝ} (hgamma : ∀ i : Fin N, γ i = 0) :
    fullM P γ = 0 := by
  rw [fullM_apply]
  simp only [hgamma, zero_smul, Finset.sum_const_zero, smul_zero]

private lemma mBar_eq_zero_of_gamma_eq_zero {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P}
    (hgamma : ∀ i : Fin N, MA.gamma i = 0) :
    mBar P MA = 0 := by
  rw [mBar_def]
  have hsup : (Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩
      fun i : Fin N ↦ MA.gamma i) = 0 := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun i _ ↦ (hgamma i).le
    · rw [← hgamma ⟨0, P.N_pos⟩]
      exact Finset.le_sup' (f := fun i : Fin N ↦ MA.gamma i) (Finset.mem_univ ⟨0, P.N_pos⟩)
  rw [hsup, zero_mul]

private lemma convexOn_fFull_of_convexOn {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i)) :
    ConvexOn ℝ Set.univ (fFull P) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [fFull_apply, smul_eq_mul]
  have hsum : ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin (a • x + b • y)) ≤
      ∑ i : Fin N, (a * P.f i ((P.A i).toEuclideanLin x) +
        b * P.f i ((P.A i).toEuclideanLin y)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    exact (hf_conv i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine h1.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma optionII_inexact_step_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P}
    (hgamma : ∀ i : Fin N, MA.gamma i = 0) {L μPhi : ℝ}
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
    stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b * δs ^ 2 * ‖xTilde - xStar‖ ^ 2 := by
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
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (aBar_nonneg P),
      Real.sq_sqrt hb'.le] at ha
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
      (1 + (α : ℝ) * lBar P MA) ^ 2 *
        ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
        δs ^ 2 * ‖xTilde - xStar‖ ^ 2 := by
    rw [mBar_eq_zero_of_gamma_eq_zero hgamma, add_zero]
    have h1 : (α : ℝ) ^ 2 * ((1 + (α : ℝ) * lBar P MA) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 =
        ((α : ℝ) ^ 2 * (1 + (α : ℝ) * lBar P MA) ^ 2 *
          (aBar P / (muStar MA ^ 2 * (b : ℝ)))) * ε ^ 2 := by
      rw [mul_pow, mul_pow, hconst_sq]; ring
    have hpos : 0 ≤ (α : ℝ) ^ 2 * (1 + (α : ℝ) * lBar P MA) ^ 2 *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (div_nonneg (aBar_nonneg P) (mul_nonneg (sq_nonneg _) hb'.le))
    rw [h1]
    exact (mul_le_mul_of_nonneg_left htol_sq hpos).trans_eq (by ring)
  rw [stronglyConvexOptionIIConst_apply]
  linarith [show ((1 + (α : ℝ) * lBar P MA) ^ 2 + (1 + (α : ℝ) * μPhi) * ρ₁⁻¹) *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 =
    (1 + (α : ℝ) * lBar P MA) ^ 2 *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 +
    (1 + (α : ℝ) * μPhi) * ρ₁⁻¹ *
      ((α : ℝ) ^ 2 * aBar P / (muStar MA ^ 2 * (b : ℝ))) * (2 + L) ^ 2 *
      δs ^ 2 * ‖xTilde - xStar‖ ^ 2 by ring]

/-! ### Single-Step and One-Epoch Objective-Value Recursions -/

private lemma optionII_inner_step_expectation_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P}
    (hgamma : ∀ i : Fin N, MA.gamma i = 0) {L μPhi : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμPhi : 0 ≤ μPhi)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {innerLen : ℕ} {innerLen_pos : 0 < innerLen} {α : ℝ≥0} {hα : 0 < α}
    {b : ℕ} {hb_pos : 0 < b} {hb_le : b ≤ N} {option : SNSPPOption}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      option PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_nn : ∀ s, 0 ≤ δ s)
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    {s k : ℕ} (hk : k < innerLen) {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ₂ : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ lBar P MA = 0))
    (hα_le : (α : ℝ) * (L + ρ₂) ≤ 1)
    (hxInner_k : MemLp (run.xInner s k) 2 PMeas)
    (hxInner_k1 : MemLp (run.xInner s (k + 1)) 2 PMeas)
    (hxTilde : MemLp (run.xTilde s) 2 PMeas)
    (hpsi_k1 : Integrable (fun ω ↦ psiObjReal P (run.xInner s (k + 1) ω)) PMeas) :
    (1 + (α : ℝ) * μPhi) * (1 - ρ₁) *
        ∫ ω, ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 ∂PMeas +
      2 * (α : ℝ) *
        ∫ ω, (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
      ∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 ∂PMeas +
        ((α : ℝ) / ρ₂) *
          ∫ ω, ‖gradFFull P (run.xInner s k ω) -
            sampledGradF P (run.S s k ω) (run.xInner s k ω) -
            vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas +
        stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b * δ s ^ 2 *
          ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
  have hS_meas : Measurable (run.S s k) := (run.S_meas s k).mono (ℱ.le _) le_rfl
  have hM0 : fullM P MA.gamma = 0 := fullM_eq_zero_of_gamma_eq_zero hgamma
  have hg_ae_zero : ρ₂ = 0 → ∀ᵐ ω ∂PMeas,
      gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
        vrShift P (run.S s k ω) (run.xTilde s ω) = 0 := by
    intro rfl
    rcases hρ₂ with h | ⟨_, hl0⟩
    · linarith
    · have hv := integral_vrGrad_norm_sq_lipschitz_le run hk hxInner_k hxTilde
      rw [hl0] at hv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        zero_mul] at hv
      have hint := integrable_norm_vrGrad_sub_sq_of_memLp MA hxInner_k hxTilde hS_meas
      simp_rw [← norm_grad_sub_vrShift_sq_eq] at hint
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp
        (le_antisymm hv (integral_nonneg fun _ ↦ sq_nonneg _))
      filter_upwards [hae] with ω hω
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hω)
  have hρ₂_ae : ∀ᵐ ω ∂PMeas, 0 < ρ₂ ∨ (ρ₂ = 0 ∧
      gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
        vrShift P (run.S s k ω) (run.xTilde s ω) = 0) := by
    rcases hρ₂ with h | ⟨rfl, _⟩
    · exact .of_forall fun _ ↦ Or.inl h
    · filter_upwards [hg_ae_zero rfl] with ω hω; exact Or.inr ⟨rfl, hω⟩
  have hpt : ∀ᵐ ω ∂PMeas,
      (1 + (α : ℝ) * μPhi) * (1 - ρ₁) * ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 +
        2 * (α : ℝ) * (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar) ≤
      ‖run.xInner s k ω - xStar‖ ^ 2 +
        2 * (α : ℝ) *
          stochStepErr P MA.gamma (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) xStar +
        ((α : ℝ) / ρ₂) *
          ‖gradFFull P (run.xInner s k ω) -
            sampledGradF P (run.S s k ω) (run.xInner s k ω) -
            vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 +
        stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b * δ s ^ 2 *
          ‖run.xTilde s ω - xStar‖ ^ 2 := by
    filter_upwards [hρ₂_ae] with ω hρ₂_ω
    have hs1 := strongConvex_snspp_step_pointwise_general MA hL hμPhi hphi_sc hα hb_pos
      (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) (run.xInner s (k + 1) ω)
      (run.step_spec s k ω hk) hxStar_dom hρ₁ hρ₂_ω
    dsimp only at hs1
    have hwn0 : Matrix.weightedNorm (fullM P MA.gamma)
        (xStar - run.xInner s k ω) ^ 2 = 0 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef (fullM_posSemidef_and_norm_le MA).1,
        hM0, map_zero, LinearMap.zero_apply, inner_zero_right]
    rw [hwn0, mul_zero, add_zero] at hs1
    have h_inex := optionII_inexact_step_le hgamma hL hμPhi hα hb_pos (run.S s k ω)
      (run.xInner s k ω) (run.xTilde s ω) (run.xInner s (k + 1) ω) xStar
      (run.step_spec s k ω hk) hxStar_dom hxStar_min (run.tol_nonneg s k ω)
      (hδ_nn s) (htol s k ω hk) hρ₁
    dsimp only at h_inex
    have hstep_drop :
        0 ≤ (1 - (L + ρ₂) * (α : ℝ)) * ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 := by
      refine mul_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
      rwa [mul_comm]
    linarith only [hs1, h_inex, hstep_drop]
  have hd_k1 : Integrable (fun ω ↦ ‖run.xInner s (k + 1) ω - xStar‖ ^ 2) PMeas :=
    (hxInner_k1.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_k : Integrable (fun ω ↦ ‖run.xInner s k ω - xStar‖ ^ 2) PMeas :=
    (hxInner_k.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_t : Integrable (fun ω ↦ ‖run.xTilde s ω - xStar‖ ^ 2) PMeas :=
    (hxTilde.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hf_k1 : Integrable (fun ω ↦ psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar)
      PMeas := hpsi_k1.sub (integrable_const _)
  have herr_int := integrable_stochStepErr_of_memLp MA hb_pos hxInner_k hxTilde hS_meas xStar
  have hvar_int : Integrable (fun ω ↦ ‖gradFFull P (run.xInner s k ω) -
      sampledGradF P (run.S s k ω) (run.xInner s k ω) -
      vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2) PMeas := by
    simp_rw [norm_grad_sub_vrShift_sq_eq]
    exact integrable_norm_vrGrad_sub_sq_of_memLp MA hxInner_k hxTilde hS_meas
  have herr_zero : ∫ ω, stochStepErr P MA.gamma (run.S s k ω) (run.xInner s k ω)
      (run.xTilde s ω) xStar ∂PMeas = 0 := by
    have hcond := condExp_stochStepErr_ae_eq_zero MA hb_pos (ℱ.le (s * innerLen + k))
      (run.xInner_meas s k hk.le)
      ((run.xTilde_meas s).mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl)
      hS_meas (run.S_indep s k) (run.S_law s k)
      (isAdmissibleSampling_uniformWithReplacement hb_pos P.N_pos) xStar herr_int
    rw [← integral_condExp (ℱ.le (s * innerLen + k)), integral_congr_ae hcond, Pi.zero_def,
      integral_zero]
  have hint_mono := integral_mono_ae
    ((hd_k1.const_mul _).add (hf_k1.const_mul _))
    (((hd_k.add (herr_int.const_mul _)).add (hvar_int.const_mul _)).add (hd_t.const_mul _))
    hpt
  have hlhs_eq :
      (∫ ω, (1 + (α : ℝ) * μPhi) * (1 - ρ₁) * ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 +
          2 * (α : ℝ) * (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar) ∂PMeas) =
        (1 + (α : ℝ) * μPhi) * (1 - ρ₁) *
            ∫ ω, ‖run.xInner s (k + 1) ω - xStar‖ ^ 2 ∂PMeas +
          2 * (α : ℝ) *
            ∫ ω, (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar) ∂PMeas := by
    rw [integral_add (hd_k1.const_mul _) (hf_k1.const_mul _),
      integral_const_mul, integral_const_mul]
  have hrhs_eq :
      (∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 +
          2 * (α : ℝ) *
            stochStepErr P MA.gamma (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) xStar +
          ((α : ℝ) / ρ₂) *
            ‖gradFFull P (run.xInner s k ω) -
              sampledGradF P (run.S s k ω) (run.xInner s k ω) -
              vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 +
          stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b * δ s ^ 2 *
            ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas) =
        ∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 ∂PMeas +
          ((α : ℝ) / ρ₂) *
            ∫ ω, ‖gradFFull P (run.xInner s k ω) -
              sampledGradF P (run.S s k ω) (run.xInner s k ω) -
              vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas +
          stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b * δ s ^ 2 *
            ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas := by
    rw [integral_add _ (hd_t.const_mul _), integral_add _ (hvar_int.const_mul _),
      integral_add hd_k (herr_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      herr_zero, mul_zero, add_zero]
    · exact hd_k.add (herr_int.const_mul _)
    · exact (hd_k.add (herr_int.const_mul _)).add (hvar_int.const_mul _)
  exact hlhs_eq.symm.trans_le (hint_mono.trans_eq hrhs_eq)

private lemma optionII_epoch_sum_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P}
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    (hgamma : ∀ i : Fin N, MA.gamma i = 0) {L μPhi μ : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    (hμPhi : 0 ≤ μPhi) (hμ : 0 < μ)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {innerLen : ℕ} {innerLen_pos : 0 < innerLen} {α : ℝ≥0} {hα : 0 < α}
    {b : ℕ} {hb_pos : 0 < b} {hb_le : b ≤ N}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      .optionII PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_nn : ∀ s, 0 ≤ δ s)
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    {ρ₁ ρ₂ cBeta : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ₂ : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ lBar P MA = 0))
    (hα_le : (α : ℝ) * (L + ρ₂) ≤ 1)
    (hcBeta_nn : 0 ≤ cBeta)
    (hcBeta : 1 - (1 + (α : ℝ) * μPhi) * (1 - ρ₁) ≤ (μ / 2) * cBeta)
    (hcoef_pos : 0 < 2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + cBeta))
    (s : ℕ) :
    ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
      ((1 + stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b * (innerLen : ℝ) * δ s ^ 2) *
          (2 / μ) +
        4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1)) /
        ((2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + cBeta)) *
          (innerLen : ℝ)) *
        ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hm' : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  obtain ⟨hxInner_lp, hxTilde_lp, hpsi_inner_int, hpsi_tilde_int⟩ :=
    memLp_of_relTol_lt run hδ_nn htol
  let β : ℝ := (1 + (α : ℝ) * μPhi) * (1 - ρ₁)
  let errConst : ℝ := stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b
  let varCoef : ℝ := 4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ))
  let d : ℕ → ℝ := fun k ↦ ∫ ω, ‖run.xInner s k ω - xStar‖ ^ 2 ∂PMeas
  let f : ℕ → ℝ := fun k ↦ ∫ ω, (psiObjReal P (run.xInner s k ω) - psiObjReal P xStar) ∂PMeas
  let dTilde : ℝ := ∫ ω, ‖run.xTilde s ω - xStar‖ ^ 2 ∂PMeas
  let fTilde : ℝ := ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas
  have hβ_nn : 0 ≤ β := mul_nonneg (by positivity) (sub_nonneg.mpr hρ₁.2.le)
  have herrConst_nn : 0 ≤ errConst :=
    stronglyConvexOptionIIConst_nonneg P MA L hμPhi hρ₁.1.le α b
  have hvarCoef_nn : 0 ≤ varCoef := by
    dsimp only [varCoef]
    rcases hρ₂ with hρ₂_pos | ⟨rfl, hl0⟩
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) α.coe_nonneg) (lBar_nonneg MA))
        (mul_nonneg hρ₂_pos.le hb'.le)
    · simp [hl0]
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hf_nn : ∀ k ≤ innerLen, 0 ≤ f k := fun k hk ↦ integral_nonneg fun ω ↦
    sub_nonneg.mpr (hxStar_min (run.phi_xInner_ne_top s k ω hk))
  have hf_quad : ∀ k ≤ innerLen, (μ / 2) * d k ≤ f k := by
    intro k hk
    have hd_int : Integrable (fun ω ↦ ‖run.xInner s k ω - xStar‖ ^ 2) PMeas :=
      ((hxInner_lp s k hk).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
    have hf_int : Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω) - psiObjReal P xStar)
        PMeas := (hpsi_inner_int s k hk).sub (integrable_const _)
    have hpt : ∀ᵐ ω ∂PMeas, (μ / 2) * ‖run.xInner s k ω - xStar‖ ^ 2 ≤
        psiObjReal P (run.xInner s k ω) - psiObjReal P xStar := .of_forall fun ω ↦
      half_mul_norm_sq_le_psiObjReal_sub_of_isMinOn hpsi_sc hxStar_dom hxStar_min
        (run.phi_xInner_ne_top s k ω hk)
    simpa only [integral_const_mul] using integral_mono_ae (hd_int.const_mul _) hf_int hpt
  have hd0 : d 0 = dTilde := by
    dsimp only [d, dTilde]; congr 1; ext ω; rw [run.xInner_zero s ω]
  have hf0 : f 0 = fTilde := by
    dsimp only [f, fTilde]; congr 1; ext ω; rw [run.xInner_zero s ω]
  have hvar_bound : ∀ k < innerLen,
      ((α : ℝ) / ρ₂) * ∫ ω, ‖gradFFull P (run.xInner s k ω) -
          sampledGradF P (run.S s k ω) (run.xInner s k ω) -
          vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas ≤
        varCoef * (f k + fTilde) := by
    intro k hk
    rcases hρ₂ with hρ₂_pos | ⟨rfl, hl0⟩
    · have hv := integral_vrGrad_norm_sq_convex_le run hf_conv hxStar_dom hxStar_min hk
        (hxInner_lp s k hk.le) (hxTilde_lp s) (hpsi_inner_int s k hk.le) (hpsi_tilde_int s)
      have h1 := mul_le_mul_of_nonneg_left hv (div_nonneg α.coe_nonneg hρ₂_pos.le)
      refine h1.trans_eq ?_
      dsimp only [varCoef, f, fTilde]
      ring
    · simp only [div_zero, zero_mul, varCoef, hl0, mul_zero]
      exact le_rfl
  have hstep_base : β * d 1 + 2 * (α : ℝ) * f 1 ≤
      dTilde + varCoef * (fTilde + fTilde) + errConst * δ s ^ 2 * dTilde := by
    have h0 := optionII_inner_step_expectation_le hgamma hL hμPhi hphi_sc hxStar_dom hxStar_min
      run hδ_nn htol innerLen_pos hρ₁ hρ₂ hα_le (hxInner_lp s 0 (Nat.zero_le _))
      (hxInner_lp s 1 innerLen_pos) (hxTilde_lp s) (hpsi_inner_int s 1 innerLen_pos)
    have hv0 := hvar_bound 0 innerLen_pos
    simp only [Nat.zero_add] at h0
    dsimp only [β, errConst, d, f, dTilde, fTilde] at h0 hv0 hd0 hf0 ⊢
    rw [hd0] at h0
    rw [hf0] at hv0
    linarith only [h0, hv0]
  have hstep_ico : ∀ k ∈ Finset.Ico 1 innerLen,
      β * d (k + 1) + 2 * (α : ℝ) * f (k + 1) ≤
        β * d k + (varCoef + cBeta) * f k + varCoef * fTilde + errConst * δ s ^ 2 * dTilde := by
    intro k hk
    have hk_lt : k < innerLen := (Finset.mem_Ico.mp hk).2
    have hst := optionII_inner_step_expectation_le hgamma hL hμPhi hphi_sc hxStar_dom hxStar_min
      run hδ_nn htol hk_lt hρ₁ hρ₂ hα_le (hxInner_lp s k hk_lt.le)
      (hxInner_lp s (k + 1) (Nat.succ_le_of_lt hk_lt)) (hxTilde_lp s)
      (hpsi_inner_int s (k + 1) (Nat.succ_le_of_lt hk_lt))
    have hv := hvar_bound k hk_lt
    have h1β : (1 - β) * d k ≤ cBeta * f k := by
      have h1 : (1 - β) * d k ≤ ((μ / 2) * cBeta) * d k :=
        mul_le_mul_of_nonneg_right hcBeta (hd_nn k)
      have h2 : cBeta * ((μ / 2) * d k) ≤ cBeta * f k :=
        mul_le_mul_of_nonneg_left (hf_quad k hk_lt.le) hcBeta_nn
      linarith only [h1, h2]
    dsimp only [β, errConst, d, f, dTilde, fTilde] at hst hv h1β ⊢
    linarith only [hst, hv, h1β]
  have hsum_ico := Finset.sum_le_sum hstep_ico
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul] at hsum_ico
  have hm_sub : ((innerLen - 1 : ℕ) : ℝ) = (innerLen : ℝ) - 1 := by
    rw [Nat.cast_sub innerLen_pos, Nat.cast_one]
  rw [hm_sub] at hsum_ico
  have hsum_d_succ :
      d 1 + ∑ k ∈ Finset.Ico 1 innerLen, d (k + 1) =
        (∑ k ∈ Finset.Ico 1 innerLen, d k) + d innerLen := by
    have h1 := Finset.sum_range_succ' d innerLen
    have h2 := Finset.sum_range_succ d innerLen
    have h3 := Finset.sum_range_eq_add_Ico d innerLen_pos
    have h4 := Finset.sum_range_eq_add_Ico (fun k ↦ d (k + 1)) innerLen_pos
    linarith
  have hsum_f_succ :
      f 1 + ∑ k ∈ Finset.Ico 1 innerLen, f (k + 1) =
        ∑ k ∈ Finset.range innerLen, f (k + 1) :=
    (Finset.sum_range_eq_add_Ico (fun k ↦ f (k + 1)) innerLen_pos).symm
  have hsum_f_le : ∑ k ∈ Finset.Ico 1 innerLen, f k ≤
      ∑ k ∈ Finset.range innerLen, f (k + 1) := by
    have h1 : (∑ k ∈ Finset.Ico 1 innerLen, f k) + f innerLen =
        ∑ k ∈ Finset.range innerLen, f (k + 1) := by
      have ha := Finset.sum_range_succ' f innerLen
      have hb := Finset.sum_range_succ f innerLen
      have hc := Finset.sum_range_eq_add_Ico f innerLen_pos
      linarith
    linarith [hf_nn innerLen le_rfl]
  have hsum_comb : β * d innerLen + 2 * (α : ℝ) * ∑ k ∈ Finset.range innerLen, f (k + 1) ≤
      (1 + errConst * (innerLen : ℝ) * δ s ^ 2) * dTilde +
        (varCoef + cBeta) * ∑ k ∈ Finset.range innerLen, f (k + 1) +
        varCoef * ((innerLen : ℝ) + 1) * fTilde := by
    have hadd := add_le_add hstep_base hsum_ico
    have hlhs : β * d 1 + 2 * (α : ℝ) * f 1 +
        (β * ∑ k ∈ Finset.Ico 1 innerLen, d (k + 1) +
          2 * (α : ℝ) * ∑ k ∈ Finset.Ico 1 innerLen, f (k + 1)) =
        β * ((∑ k ∈ Finset.Ico 1 innerLen, d k) + d innerLen) +
          2 * (α : ℝ) * ∑ k ∈ Finset.range innerLen, f (k + 1) := by
      rw [← hsum_f_succ, ← hsum_d_succ]; ring
    have hf_mono : (varCoef + cBeta) * ∑ k ∈ Finset.Ico 1 innerLen, f k ≤
        (varCoef + cBeta) * ∑ k ∈ Finset.range innerLen, f (k + 1) :=
      mul_le_mul_of_nonneg_left hsum_f_le (add_nonneg hvarCoef_nn hcBeta_nn)
    rw [hlhs] at hadd
    linarith only [hadd, hf_mono]
  have hβ_drop : 0 ≤ β * d innerLen := mul_nonneg hβ_nn (hd_nn innerLen)
  have hsum_psi : (2 * (α : ℝ) - (varCoef + cBeta)) *
      ∑ k ∈ Finset.range innerLen, f (k + 1) ≤
      (1 + errConst * (innerLen : ℝ) * δ s ^ 2) * dTilde +
        varCoef * ((innerLen : ℝ) + 1) * fTilde := by
    linarith only [hsum_comb, hβ_drop]
  have hjensen : (innerLen : ℝ) *
      ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
      ∑ k ∈ Finset.range innerLen, f (k + 1) := by
    have hpt_j : ∀ ω : Ω, psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar ≤
        (innerLen : ℝ)⁻¹ * ∑ k ∈ Finset.range innerLen,
          (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar) := by
      intro ω
      have hj := run.psiObjReal_xTilde_optionII_le rfl (convexOn_fFull_of_convexOn hf_conv) s ω
      have hconst : (innerLen : ℝ)⁻¹ * ∑ _k ∈ Finset.range innerLen, psiObjReal P xStar =
          psiObjReal P xStar := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hm'.ne']
      rw [Finset.sum_sub_distrib, mul_sub, hconst]
      exact sub_le_sub_right hj _
    have hint_next : Integrable (fun ω ↦ psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar)
        PMeas := (hpsi_tilde_int (s + 1)).sub (integrable_const _)
    have hint_sum : Integrable (fun ω ↦ (innerLen : ℝ)⁻¹ * ∑ k ∈ Finset.range innerLen,
        (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar)) PMeas :=
      (integrable_finsetSum _ fun k hk ↦
        (hpsi_inner_int s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).sub
          (integrable_const _)).const_mul _
    have hswap :
        ∫ ω, ∑ k ∈ Finset.range innerLen,
          (psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P xStar) ∂PMeas =
        ∑ k ∈ Finset.range innerLen, f (k + 1) :=
      integral_finsetSum (Finset.range innerLen) fun k hk ↦
        (hpsi_inner_int s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).sub
          (integrable_const _)
    have hint_j := integral_mono_ae hint_next hint_sum (.of_forall hpt_j)
    rw [integral_const_mul, hswap] at hint_j
    have hmul := mul_le_mul_of_nonneg_left hint_j hm'.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul] at hmul
  have hlhs_j : (2 * (α : ℝ) - (varCoef + cBeta)) * (innerLen : ℝ) *
      ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
      (2 * (α : ℝ) - (varCoef + cBeta)) * ∑ k ∈ Finset.range innerLen, f (k + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hjensen hcoef_pos.le
  have hdTilde_bnd : dTilde ≤ (2 / μ) * fTilde := by
    have hq := hf_quad 0 (Nat.zero_le _)
    rw [hd0, hf0] at hq
    have h1 := mul_le_mul_of_nonneg_left hq (div_nonneg zero_le_two hμ.le)
    rwa [← mul_assoc, div_mul_div_cancel₀ hμ.ne', div_self (two_ne_zero), one_mul] at h1
  have hrhs_f : (1 + errConst * (innerLen : ℝ) * δ s ^ 2) * dTilde +
      varCoef * ((innerLen : ℝ) + 1) * fTilde ≤
      ((1 + errConst * (innerLen : ℝ) * δ s ^ 2) * (2 / μ) +
        varCoef * ((innerLen : ℝ) + 1)) * fTilde := by
    have hcoef_nn : 0 ≤ 1 + errConst * (innerLen : ℝ) * δ s ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hdTilde_bnd hcoef_nn
    linarith only [h1]
  have hden_pos : 0 < (2 * (α : ℝ) - (varCoef + cBeta)) * (innerLen : ℝ) :=
    mul_pos hcoef_pos hm'
  have hfinal := (hlhs_j.trans hsum_psi).trans hrhs_f
  dsimp only [errConst, varCoef, fTilde] at hfinal hden_pos
  rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
  exact hfinal

/-! ### Theorem 5.3 (`thm:str_convex_case_obj`): Explicit and Asymptotic Convergence -/

/-- Explicit single-epoch contraction inequality for Theorem 5.3 (`thm:str_convex_case_obj`,
Appendix C, `spp_article.tex:1517-1536`), valid for both `0 < lBar P MA` and `lBar P MA = 0`. -/
theorem stronglyConvex_snspp_obj_epoch_explicit_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    (hgamma : ∀ i : Fin N, MA.gamma i = 0)
    {L μ : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμ : 0 < μ)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen) {α : ℝ≥0} (hα : 0 < α)
    {b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ N)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_le : (α : ℝ) * (L + (lBar P MA / (b : ℝ)) * (4 / (1 - 2 * θ) + 3)) ≤ 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      .optionII PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_nn : ∀ s, 0 ≤ δ s)
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    {s : ℕ}
    (hcond :
      let ρ₁ : ℝ := if lBar P MA = 0 then min (1 / 2) ((α : ℝ) * μ * (θ / 2))
        else min (1 / 2) ((α : ℝ) * μ / (4 / (1 - 2 * θ) + 3))
      let denom : ℝ := if lBar P MA = 0 then 1 - θ / 2 else 4 / (7 - 6 * θ)
      (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b * (innerLen : ℝ) * δ s ^ 2) /
        (μ * (α : ℝ) * denom * (innerLen : ℝ)) ≤ θ) :
    ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
      (1 - θ) * ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hm' : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have h1m2θ_pos : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have h7m6θ_pos : 0 < 7 - 6 * θ := by linarith [hθ.2]
  have hfTilde_nn : 0 ≤ ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar_min (run.phi_xTilde_ne_top s ω))
  rcases eq_or_lt_of_le (lBar_nonneg MA) with hl0 | hl_pos
  · have hl0' : lBar P MA = 0 := hl0.symm
    let ρ₁ : ℝ := min (1 / 2) ((α : ℝ) * μ * (θ / 2))
    let denom : ℝ := 1 - θ / 2
    have hρ₁_pos : 0 < ρ₁ := lt_min (by norm_num) (by positivity [hθ.1])
    have hρ₁_lt : ρ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hcBeta_eq : 1 - (1 + (α : ℝ) * 0) * (1 - ρ₁) = (μ / 2) * (2 * ρ₁ / μ) := by
      field_simp [hμ.ne']; ring
    have hcBeta_le : 2 * ρ₁ / μ ≤ (α : ℝ) * θ := by
      have hle : ρ₁ ≤ (α : ℝ) * μ * (θ / 2) := min_le_right _ _
      rw [div_le_iff₀ hμ]
      linarith
    have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith [hθ.2]
    have hcoef_pos : 0 < 2 * (α : ℝ) -
        (4 * (α : ℝ) * lBar P MA / (0 * (b : ℝ)) + 2 * ρ₁ / μ) := by
      rw [hl0']
      simp only [mul_zero, zero_div, zero_add]
      linarith [hcBeta_le, show (α : ℝ) * θ < 2 * (α : ℝ) by nlinarith [hθ.2]]
    have hα_le0 : (α : ℝ) * (L + 0) ≤ 1 := by
      simpa only [hl0', zero_div, zero_mul] using hα_le
    have hep := optionII_epoch_sum_le hf_conv hgamma hL le_rfl hμ
      (isStrongConvexEReal_phi_zero P) hpsi_sc hxStar_dom hxStar_min run hδ_nn htol
      ⟨hρ₁_pos, hρ₁_lt⟩ (Or.inr ⟨rfl, hl0'⟩) hα_le0
      (div_nonneg (mul_nonneg zero_le_two hρ₁_pos.le) hμ.le) hcBeta_eq.le hcoef_pos s
    rw [hl0'] at hep
    simp only [mul_zero, zero_div, zero_add, zero_mul, add_zero] at hep
    have hden_ge : 2 * (α : ℝ) * denom ≤ 2 * (α : ℝ) - 2 * ρ₁ / μ := by
      dsimp only [denom]; linarith [hcBeta_le]
    have hcond0 : (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
        (innerLen : ℝ) * δ s ^ 2) / (μ * (α : ℝ) * denom * (innerLen : ℝ)) ≤ θ := by
      simpa only [hl0', ↓reduceIte] using hcond
    have hrate_le : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
        (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
        ((2 * (α : ℝ) - 2 * ρ₁ / μ) * (innerLen : ℝ)) ≤ 1 - θ := by
      have hnum_nn : 0 ≤ (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ) := by
        have hc := stronglyConvexOptionIIConst_nonneg P MA L le_rfl hρ₁_pos.le α b
        positivity
      have hden_mul_pos : 0 < 2 * (α : ℝ) * denom * (innerLen : ℝ) := by positivity
      have h1 : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
          ((2 * (α : ℝ) - 2 * ρ₁ / μ) * (innerLen : ℝ)) ≤
          ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
            (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
            (2 * (α : ℝ) * denom * (innerLen : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_mul_pos
          (mul_le_mul_of_nonneg_right hden_ge hm'.le)
      have h2 : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
          (2 * (α : ℝ) * denom * (innerLen : ℝ)) =
          (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
            (innerLen : ℝ) * δ s ^ 2) /
            (μ * (α : ℝ) * denom * (innerLen : ℝ)) := by
        field_simp [hμ.ne', hα'.ne', hdenom_pos.ne', hm'.ne']
      have hθ_le : θ ≤ 1 - θ := by linarith [hθ.2]
      exact h1.trans (h2.symm ▸ hcond0.trans hθ_le)
    exact hep.trans (mul_le_mul_of_nonneg_right hrate_le hfTilde_nn)
  · have hl_ne : lBar P MA ≠ 0 := hl_pos.ne'
    let K : ℝ := 4 / (1 - 2 * θ) + 3
    have hK_eq : K = (7 - 6 * θ) / (1 - 2 * θ) := by
      dsimp only [K]; field_simp [h1m2θ_pos.ne']; ring
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    let ρ₂ : ℝ := (lBar P MA / (b : ℝ)) * K
    have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; positivity
    let ρ₁ : ℝ := min (1 / 2) ((α : ℝ) * μ / K)
    let denom : ℝ := 4 / (7 - 6 * θ)
    have hρ₁_pos : 0 < ρ₁ := lt_min (by norm_num) (by positivity)
    have hρ₁_lt : ρ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hcBeta_eq : 1 - (1 + (α : ℝ) * 0) * (1 - ρ₁) = (μ / 2) * (2 * ρ₁ / μ) := by
      field_simp [hμ.ne']; ring
    have hdiv_K : lBar P MA / (ρ₂ * (b : ℝ)) = 1 / K := by
      dsimp only [ρ₂]; field_simp [hl_ne, hb'.ne', hK_pos.ne']
    have hcBeta_le : 2 * ρ₁ / μ ≤ 2 * (α : ℝ) * (lBar P MA / (ρ₂ * (b : ℝ))) := by
      have hle : ρ₁ ≤ (α : ℝ) * μ / K := min_le_right _ _
      rw [hdiv_K, div_le_iff₀ hμ]
      calc 2 * ρ₁ ≤ 2 * ((α : ℝ) * μ / K) := by linarith
        _ = 2 * (α : ℝ) * (1 / K) * μ := by ring
    have hdenom_eq : 1 - 3 * (lBar P MA / (ρ₂ * (b : ℝ))) = denom := by
      rw [hdiv_K, hK_eq]
      dsimp only [denom]
      field_simp [h1m2θ_pos.ne', h7m6θ_pos.ne']
      ring
    have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
    have hcoef_eq_ge : 2 * (α : ℝ) * denom ≤
        2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ) := by
      have h1 : 4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) =
          4 * (α : ℝ) * (lBar P MA / (ρ₂ * (b : ℝ))) := by ring
      nlinarith [h1, hcBeta_le, hdenom_eq]
    have hcoef_pos : 0 < 2 * (α : ℝ) -
        (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ) :=
      lt_of_lt_of_le (by positivity) hcoef_eq_ge
    have hep := optionII_epoch_sum_le hf_conv hgamma hL le_rfl hμ
      (isStrongConvexEReal_phi_zero P) hpsi_sc hxStar_dom hxStar_min run hδ_nn htol
      ⟨hρ₁_pos, hρ₁_lt⟩ (Or.inl hρ₂_pos) hα_le
      (div_nonneg (mul_nonneg zero_le_two hρ₁_pos.le) hμ.le) hcBeta_eq.le hcoef_pos s
    have hcond_pos : (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
        (innerLen : ℝ) * δ s ^ 2) / (μ * (α : ℝ) * denom * (innerLen : ℝ)) ≤ θ := by
      simpa only [hl_ne, ↓reduceIte] using hcond
    have h1_le : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
        (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
        ((2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ)) *
          (innerLen : ℝ)) ≤ θ := by
      have hnum_nn : 0 ≤ (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ) := by
        have hc := stronglyConvexOptionIIConst_nonneg P MA L le_rfl hρ₁_pos.le α b
        positivity
      have hden_mul_pos : 0 < 2 * (α : ℝ) * denom * (innerLen : ℝ) := by positivity
      have h1 : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
          ((2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ)) *
            (innerLen : ℝ)) ≤
          ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
            (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
            (2 * (α : ℝ) * denom * (innerLen : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_mul_pos
          (mul_le_mul_of_nonneg_right hcoef_eq_ge hm'.le)
      have h2 : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ)) /
          (2 * (α : ℝ) * denom * (innerLen : ℝ)) =
          (1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
            (innerLen : ℝ) * δ s ^ 2) /
            (μ * (α : ℝ) * denom * (innerLen : ℝ)) := by
        field_simp [hμ.ne', hα'.ne', hdenom_pos.ne', hm'.ne']
      exact h1.trans (h2.symm ▸ hcond_pos)
    have h2_le : (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1)) /
        ((2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ)) *
          (innerLen : ℝ)) ≤ 1 - 2 * θ := by
      have hnum_nn : 0 ≤ 4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1) := by
        positivity
      have hden_mul_pos : 0 < 2 * (α : ℝ) * denom * (innerLen : ℝ) := by positivity
      have h1 : (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1)) /
          ((2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ)) *
            (innerLen : ℝ)) ≤
          (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1)) /
            (2 * (α : ℝ) * denom * (innerLen : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_mul_pos
          (mul_le_mul_of_nonneg_right hcoef_eq_ge hm'.le)
      have hm_ratio : ((innerLen : ℝ) + 1) / (innerLen : ℝ) ≤ 2 := by
        have hm1 : (1 : ℝ) ≤ innerLen := by exact_mod_cast innerLen_pos
        rw [div_le_iff₀ hm']; linarith
      have hK_alg : 2 * (lBar P MA / (ρ₂ * (b : ℝ))) / denom = (1 - 2 * θ) / 2 := by
        rw [hdiv_K, hK_eq]
        dsimp only [denom]
        field_simp [h1m2θ_pos.ne', h7m6θ_pos.ne']
        ring
      have h2 : (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1)) /
          (2 * (α : ℝ) * denom * (innerLen : ℝ)) =
          (2 * (lBar P MA / (ρ₂ * (b : ℝ))) / denom) *
            (((innerLen : ℝ) + 1) / (innerLen : ℝ)) := by
        field_simp [hα'.ne', hdenom_pos.ne', hm'.ne', hb'.ne', hρ₂_pos.ne']
        ring
      rw [h2, hK_alg] at h1
      exact h1.trans (by nlinarith [h1m2θ_pos])
    have hsplit : ((1 + stronglyConvexOptionIIConst P MA L 0 ρ₁ α b *
          (innerLen : ℝ) * δ s ^ 2) * (2 / μ) +
        4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) * ((innerLen : ℝ) + 1)) /
        ((2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 2 * ρ₁ / μ)) *
          (innerLen : ℝ)) ≤ 1 - θ := by
      rw [add_div]
      linarith only [h1_le, h2_le]
    exact hep.trans (mul_le_mul_of_nonneg_right hsplit hfTilde_nn)

/-- Theorem 5.3 (`thm:str_convex_case_obj`, `spp_article.tex:608-623`): under `(A1)` when each
`f_i` is convex (`γ_i = 0`) and `ψ = f + φ` is `μ`-strongly convex (`μ > 0`), for Option II with
constant step size `α ≤ [L + (L̄/b)(4/(1 - 2θ) + 3)]⁻¹` (`θ ∈ (0, 1/2)`), there exist `m₀ > 0`
and `δ₀ > 0` such that for all `m ≥ m₀` and `0 < δ_s ≤ δ₀`, `{ψ(x̃^s)}` converges Q-linearly
in expectation to `ψ(xStar)` with rate `1 - θ`. -/
theorem stronglyConvex_snspp_obj_convergence.{u} {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    (hgamma : ∀ i : Fin N, MA.gamma i = 0)
    {L μ : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμ : 0 < μ)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {α : ℝ≥0} (hα : 0 < α) {b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ N)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_le : (α : ℝ) * (L + (lBar P MA / (b : ℝ)) * (4 / (1 - 2 * θ) + 3)) ≤ 1) :
    ∃ (m₀ : ℕ) (δ₀ : ℝ), 0 < m₀ ∧ 0 < δ₀ ∧
      ∀ (innerLen : ℕ) (innerLen_pos : 0 < innerLen), m₀ ≤ innerLen →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω}
          [IsProbabilityMeasure PMeas] {ℱ : Filtration ℕ mΩ}
          (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα)
            b hb_pos hb_le .optionII PMeas ℱ)
          {δ : ℕ → ℝ}, (∀ s, 0 < δ s) → (∀ s, δ s ≤ δ₀) →
          (∀ s k ω, k < innerLen →
            run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖) →
          (∀ s : ℕ,
            ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
              (1 - θ) * ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas) ∧
          (∀ s : ℕ,
            ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas ≤
              (1 - θ) ^ s * (psiObjReal P run.x0 - psiObjReal P xStar)) ∧
          Tendsto (fun s ↦ ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas)
            atTop (𝓝 0) := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have h1m2θ_pos : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have h7m6θ_pos : 0 < 7 - 6 * θ := by linarith [hθ.2]
  let ρ₁ : ℝ := if lBar P MA = 0 then min (1 / 2) ((α : ℝ) * μ * (θ / 2))
    else min (1 / 2) ((α : ℝ) * μ / (4 / (1 - 2 * θ) + 3))
  let denom : ℝ := if lBar P MA = 0 then 1 - θ / 2 else 4 / (7 - 6 * θ)
  have hρ₁_pos : 0 < ρ₁ := by
    dsimp only [ρ₁]
    split_ifs
    · exact lt_min (by norm_num) (by positivity [hθ.1])
    · exact lt_min (by norm_num) (by positivity)
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    split_ifs
    · linarith [hθ.2]
    · positivity
  let cTilde : ℝ := stronglyConvexOptionIIConst P MA L 0 ρ₁ α b
  have hcTilde_nn : 0 ≤ cTilde :=
    stronglyConvexOptionIIConst_nonneg P MA L le_rfl hρ₁_pos.le α b
  let m₀ : ℕ := Nat.ceil (2 / (μ * (α : ℝ) * denom * θ)) + 1
  let δ₀ : ℝ := Real.sqrt (θ * μ * (α : ℝ) * denom / (2 * (cTilde + 1)))
  have hm₀_pos : 0 < m₀ := Nat.succ_pos _
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity [hθ.1])
  refine ⟨m₀, δ₀, hm₀_pos, hδ₀_pos, fun innerLen innerLen_pos hm_ge {Ω} {mΩ} {PMeas} _
      {ℱ} run δ hδ_pos hδ_le htol ↦ ?_⟩
  have hm' : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have hden_pos : 0 < μ * (α : ℝ) * denom := by positivity
  have hm_thresh : 2 / (μ * (α : ℝ) * denom * θ) ≤ (innerLen : ℝ) := by
    have h1 : 2 / (μ * (α : ℝ) * denom * θ) ≤ (Nat.ceil (2 / (μ * (α : ℝ) * denom * θ)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (2 / (μ * (α : ℝ) * denom * θ)) : ℝ) ≤ (innerLen : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hm_ge
    exact h1.trans h2
  have hpart1 : 1 / (μ * (α : ℝ) * denom * (innerLen : ℝ)) ≤ θ / 2 := by
    rw [div_le_iff₀ (mul_pos hden_pos hm')]
    have hmul := mul_le_mul_of_nonneg_left hm_thresh (mul_nonneg hden_pos.le hθ.1.le)
    have hid : μ * (α : ℝ) * denom * θ * (2 / (μ * (α : ℝ) * denom * θ)) = 2 := by
      field_simp [hden_pos.ne', hθ.1.ne']
    rw [hid] at hmul
    linarith
  have hep_all : ∀ s : ℕ,
      ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
        (1 - θ) * ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas := by
    intro s
    have hδ_sq : δ s ^ 2 ≤ θ * μ * (α : ℝ) * denom / (2 * (cTilde + 1)) := by
      have h1 := pow_le_pow_left₀ (hδ_pos s).le (hδ_le s) 2
      rwa [Real.sq_sqrt (by positivity [hθ.1])] at h1
    have hpart2 : cTilde * δ s ^ 2 / (μ * (α : ℝ) * denom) ≤ θ / 2 := by
      have h1 : cTilde * δ s ^ 2 / (μ * (α : ℝ) * denom) ≤
          cTilde * (θ * μ * (α : ℝ) * denom / (2 * (cTilde + 1))) /
            (μ * (α : ℝ) * denom) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sq hcTilde_nn) hden_pos.le
      have h2 : cTilde * (θ * μ * (α : ℝ) * denom / (2 * (cTilde + 1))) /
          (μ * (α : ℝ) * denom) = (cTilde / (cTilde + 1)) * (θ / 2) := by
        field_simp [hden_pos.ne', (show 0 < cTilde + 1 by positivity).ne']
      have h3 : (cTilde / (cTilde + 1)) * (θ / 2) ≤ 1 * (θ / 2) :=
        mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity [hθ.1])
      linarith [h1, h2, h3]
    have hcond : (1 + cTilde * (innerLen : ℝ) * δ s ^ 2) /
        (μ * (α : ℝ) * denom * (innerLen : ℝ)) ≤ θ := by
      have hid : (1 + cTilde * (innerLen : ℝ) * δ s ^ 2) /
          (μ * (α : ℝ) * denom * (innerLen : ℝ)) =
          1 / (μ * (α : ℝ) * denom * (innerLen : ℝ)) +
            cTilde * δ s ^ 2 / (μ * (α : ℝ) * denom) := by
        field_simp [hden_pos.ne', hm'.ne']
      rw [hid]
      linarith [hpart1, hpart2]
    exact stronglyConvex_snspp_obj_epoch_explicit_le MA hf_conv hgamma hL hμ hpsi_sc
      hxStar_dom hxStar_min innerLen_pos hα hb_pos hb_le hθ hα_le run (fun t ↦ (hδ_pos t).le)
      htol hcond
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith [hθ.2]
  have h1mθ_lt : 1 - θ < 1 := by linarith [hθ.1]
  have hgeom : ∀ s : ℕ,
      ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas ≤
        (1 - θ) ^ s * (psiObjReal P run.x0 - psiObjReal P xStar) := by
    intro s
    induction s with
    | zero =>
      simp_rw [run.xTilde_zero]
      rw [integral_const, probReal_univ, one_smul, pow_zero, one_mul]
    | succ s ih =>
      rw [pow_succ', mul_assoc]
      exact (hep_all s).trans (mul_le_mul_of_nonneg_left ih h1mθ_nn)
  refine ⟨hep_all, hgeom, ?_⟩
  have hpow : Tendsto (fun s : ℕ ↦ (1 - θ) ^ s * (psiObjReal P run.x0 - psiObjReal P xStar))
      atTop (𝓝 (0 * (psiObjReal P run.x0 - psiObjReal P xStar))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1mθ_nn h1mθ_lt).mul_const _
  rw [zero_mul] at hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (.of_forall fun s ↦ integral_nonneg fun ω ↦
      sub_nonneg.mpr (hxStar_min (run.phi_xTilde_ne_top s ω)))
    (.of_forall hgeom)

/-! ### Remark C.1: Tightened Rate when `φ` is Strongly Convex (`μ_φ > 0`) -/

/-- Remark C.1 (`spp_article.tex:1538-1540`): when `φ` is `μ_φ`-strongly convex with `0 < μ_φ`
and `ρ₁ ≤ min (1 / 2) (α μ_φ / (1 + α μ_φ))`, we have `1 ≤ (1 + α μ_φ) (1 - ρ₁)` and the
single-epoch recursion strengthens the inner factor from `1 - 3 L̄ / (ρ₂ b)` to
`1 - 2 L̄ / (ρ₂ b)`. -/
theorem stronglyConvex_snspp_obj_epoch_le_of_phi_strongConvex {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    (hgamma : ∀ i : Fin N, MA.gamma i = 0)
    {L μPhi μ : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    (hμPhi : 0 < μPhi) (hμ : 0 < μ)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi)
    (hpsi_sc : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen) {α : ℝ≥0} (hα : 0 < α)
    {b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ N)
    {ρ₁ ρ₂ : ℝ} (hρ₁_pos : 0 < ρ₁)
    (hρ₁_le : ρ₁ ≤ min (1 / 2) ((α : ℝ) * μPhi / (1 + (α : ℝ) * μPhi)))
    (hρ₂ : 2 * lBar P MA / (b : ℝ) < ρ₂ ∨ (ρ₂ = 0 ∧ lBar P MA = 0))
    (hα_le : (α : ℝ) * (L + ρ₂) ≤ 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α) (fun _ _ ↦ hα) b hb_pos hb_le
      .optionII PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_nn : ∀ s, 0 ≤ δ s)
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖)
    (s : ℕ) :
    1 ≤ (1 + (α : ℝ) * μPhi) * (1 - ρ₁) ∧
      ∫ ω, (psiObjReal P (run.xTilde (s + 1) ω) - psiObjReal P xStar) ∂PMeas ≤
        ((1 + stronglyConvexOptionIIConst P MA L μPhi ρ₁ α b *
            (innerLen : ℝ) * δ s ^ 2) /
            (μ * (α : ℝ) * (1 - 2 * lBar P MA / (ρ₂ * (b : ℝ))) * (innerLen : ℝ)) +
          2 * lBar P MA * ((innerLen : ℝ) + 1) /
            (ρ₂ * (b : ℝ) * (1 - 2 * lBar P MA / (ρ₂ * (b : ℝ))) * (innerLen : ℝ))) *
          ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hm' : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have h1aμ_pos : 0 < 1 + (α : ℝ) * μPhi := by positivity
  have hρ₁_lt : ρ₁ < 1 := (hρ₁_le.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hβ_ge : 1 ≤ (1 + (α : ℝ) * μPhi) * (1 - ρ₁) := by
    have hle := (le_min_iff.mp hρ₁_le).2
    have hmul := (le_div_iff₀ h1aμ_pos).mp hle
    linarith
  have hρ₂' : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ lBar P MA = 0) := by
    rcases hρ₂ with h | h
    · exact Or.inl (lt_of_le_of_lt (by positivity [lBar_nonneg MA]) h)
    · exact Or.inr h
  have hden_pos : 0 < 1 - 2 * lBar P MA / (ρ₂ * (b : ℝ)) := by
    rcases hρ₂ with hρ₂_lt | ⟨rfl, hl0⟩
    · have hρ₂_pos : 0 < ρ₂ := lt_of_le_of_lt (by positivity [lBar_nonneg MA]) hρ₂_lt
      have hmul : 2 * lBar P MA < ρ₂ * (b : ℝ) := by
        have h1 := (div_lt_iff₀ hb').mp hρ₂_lt
        linarith
      rw [sub_pos, div_lt_one (mul_pos hρ₂_pos hb')]
      exact hmul
    · simp [hl0]
  have hcoef_pos : 0 < 2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 0) := by
    have hid : 2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 0) =
        2 * (α : ℝ) * (1 - 2 * lBar P MA / (ρ₂ * (b : ℝ))) := by ring
    rw [hid]
    exact mul_pos (by positivity) hden_pos
  have hep := optionII_epoch_sum_le hf_conv hgamma hL hμPhi.le hμ hphi_sc hpsi_sc
    hxStar_dom hxStar_min run hδ_nn htol ⟨hρ₁_pos, hρ₁_lt⟩ hρ₂' hα_le le_rfl
    (by linarith) hcoef_pos s
  refine ⟨hβ_ge, hep.trans_eq ?_⟩
  congr 1
  have hden_eq : (2 * (α : ℝ) - (4 * (α : ℝ) * lBar P MA / (ρ₂ * (b : ℝ)) + 0)) *
      (innerLen : ℝ) =
      2 * (α : ℝ) * (1 - 2 * lBar P MA / (ρ₂ * (b : ℝ))) * (innerLen : ℝ) := by ring
  rw [hden_eq, add_div]
  congr 1
  · field_simp [hμ.ne', hα'.ne', hden_pos.ne', hm'.ne']
  · rcases hρ₂' with hρ₂_pos | ⟨rfl, hl0⟩
    · field_simp [hα'.ne', hden_pos.ne', hm'.ne', hρ₂_pos.ne', hb'.ne']; ring
    · simp [hl0]

end Papers.arxiv_2204_00406
