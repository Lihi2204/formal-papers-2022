module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256 (v1),
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.WassersteinExpansion
public import Papers.arxiv_2209_01256.TaylorRemainder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexamples for Source Statement Discrepancies

Formalization of explicit, non-vacuous counterexamples on genuine carriers (`K = 2`,
`AdvDist 2`, `EuclideanSpace ℝ (Fin 2)`, `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))`,
and `Matrix (Fin 2) (Fin 2) ℝ`) for the four statement discrepancies in
`BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`).

## Main declarations

- `Papers.arxiv_2209_01256.erratum_zero_signal_prob_counterexample`: counterexample to the
  unrestricted signal-probability division in Propositions 3.1 and 3.2 (`\label{p:firstorder}`,
  lines 464–509) when $\hat{a}(-i) = 0$.
- `Papers.arxiv_2209_01256.erratum_upperbound_nonneg_grad_counterexample`: smooth supersolution
  satisfying every hypothesis of Lemma 4.1 and Proposition 4.1
  (`\label{prop:upperbound}`, lines 596–660) whose spatial gradient has a negative coordinate,
  so $\beta^*_0(\delta_{x^*}) = \partial_x \phi(0, x^*) \notin \mathcal{P}([2])$.
- `Papers.arxiv_2209_01256.erratum_remark42_missing_hatAdv_counterexample`: counterexample to
  Remark 4.2 Eq. (4.10) (`\label{eq:originalPDE2}`, lines 750–754), which omits the signal
  weights $\hat{a}(i)$ and $\hat{a}(-i)$ present in Eq. (3.8) and Eq. (4.11).
- `Papers.arxiv_2209_01256.erratum_example51_uniform_matrix_counterexample`: counterexample to
  Example 5.1 (line 816), showing that the uniform-adversary second-moment
  matrix has $(i, i)$ diagonal entry $0$ rather than $1/2$, together with the exact matrix
  formula.

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  - Sec. 3, Props. `\label{p:firstorder}` & `\label{p:secondorder}` (L464–509):
    `erratum_zero_signal_prob_counterexample`.
  - Sec. 4, Eq. `\label{eq:simplepde}` & Prop. `\label{prop:upperbound}` (L596–660):
    `erratum_upperbound_nonneg_grad_counterexample`.
  - Sec. 4, Remark 4.2 Eq. `\label{eq:originalPDE2}` (L750–754):
    `erratum_remark42_missing_hatAdv_counterexample`.
  - Sec. 5, Example 5.1 (L816):
    `erratum_example51_uniform_matrix_counterexample`.

## Formalization notes

See `Papers/arxiv_2209_01256/README.md` (`## Formalization Notes`) for full mathematical
discussion of all four items.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators ContDiff

namespace Papers.arxiv_2209_01256

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev P₂2 : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))
private abbrev Prob2 : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))
private abbrev Meas2 : Type := Measure (EuclideanSpace ℝ (Fin 2))
private abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℝ

private def diracW2 (x : E2) : P₂2 :=
  TauCeti.WassersteinSpace.mk (diracProba x) (TauCeti.hasFiniteMoment_dirac 2 x)

private lemma coe_diracW2 (x : E2) : (diracW2 x : Prob2) = diracProba x :=
  TauCeti.WassersteinSpace.coe_mk _ _

private lemma integral_diracW2 (x : E2) (f : E2 → ℝ) :
    ∫ z, f z ∂((diracW2 x : Prob2) : Meas2) = f x := by
  rw [coe_diracW2]
  simp [diracProba]

/-! ### Erratum 1: Unguarded Zero-Probability Signal Conditioning (Propositions 3.1 & 3.2) -/

section ErratumOne

private lemma isWassersteinC1_coord0 :
    IsWassersteinC1 (fun m : P₂2 ↦ ∫ x, x (0 : Fin 2) ∂((m : Prob2) : Meas2))
      (fun _ x ↦ x (0 : Fin 2)) (fun _ _ ↦ basisVec 2 0) := by
  have hproj : ∀ x : E2, HasFDerivAt (fun z : E2 ↦ z 0) (innerSL ℝ (basisVec 2 0)) x := by
    intro x
    have heq : (fun z : E2 ↦ z 0) = innerSL ℝ (basisVec 2 0) := by
      ext z
      simp [innerSL_apply_apply, PiLp.inner_apply, basisVec_apply]
    rw [heq]
    exact (innerSL ℝ (basisVec 2 0)).hasFDerivAt
  have hnorm_b : ‖basisVec 2 (0 : Fin 2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [basisVec_apply]
  have hC2 := isWassersteinC2_integral (K := 2) (φ := fun x : E2 ↦ x 0)
    (grad := fun _ ↦ basisVec 2 0) (hess := fun _ ↦ 0) hproj
    (fun x ↦ by
      rw [map_zero]
      exact hasFDerivAt_const (basisVec 2 0) x)
    continuous_const (C := 2) zero_le_two
    (fun x ↦ by
      have hx0 : |x (0 : Fin 2)| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
      rw [hnorm_b]
      nlinarith [sq_nonneg (‖x‖ - 1)])
    (fun _ _ _ ↦ by simp only [Matrix.zero_apply, abs_zero]; positivity)
  exact hC2.1

/-- Counterexample to the unrestricted division by $\hat{a}(\pm i)$ in Propositions 3.1 and 3.2
(`\label{p:firstorder}`, `BEZ_verification_sep1.tex` L464–509): for
$K = 2$, $a = \delta_{\{0\}}$, $i = 0$, and $u(\mu) = \int x^0 \, d\mu(x)$, one has
$\hat{a}(-0) = 0$ and $\mathcal{V}_{a, -0} = 0$, whereas on $m_1 = \delta_{e_0}$ the rescaled
update collapses to $\delta_0$ so $\sqrt{T}(u(A^{a, m_1}_{-0, \sqrt{T}}) - u(m_1)) = -\sqrt{T}
\to -\infty \neq 0$. -/
theorem erratum_zero_signal_prob_counterexample :
    let a : AdvDist 2 := diracAdv ({(0 : Fin 2)} : Finset (Fin 2))
    let i : Fin 2 := 0
    let u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun m ↦ ∫ x, x i ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2)))
    let m₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      TauCeti.WassersteinSpace.mk (diracProba 0) (TauCeti.hasFiniteMoment_dirac 2 0)
    let m₁ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      TauCeti.WassersteinSpace.mk (diracProba (basisVec 2 i))
        (TauCeti.hasFiniteMoment_dirac 2 (basisVec 2 i))
    IsWassersteinC1 u (fun _ x ↦ x i) (fun _ _ ↦ basisVec 2 i) ∧
    hatAdv a (i, false) = 0 ∧
    advMeanShiftNeg a i = 0 ∧
    (∀ T : ℕ, rescaledUpdateW m₀ a (i, false) T = m₀ ∧
      u (rescaledUpdateW m₀ a (i, false) T) - u m₀ = 0) ∧
    (∀ T : ℕ, u (rescaledUpdateW m₁ a (i, false) T) - u m₁ = -1) ∧
    Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m₁ a (i, false) T) - u m₁))
      atTop atBot ∧
    ¬ Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m₁ a (i, false) T) - u m₁))
      atTop (𝓝 ⟪advMeanShiftNeg a i,
        expectVec (fun _ ↦ basisVec 2 i)
          (m₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))⟫_ℝ) := by
  dsimp only
  let a : AdvDist 2 := diracAdv ({(0 : Fin 2)} : Finset (Fin 2))
  let i : Fin 2 := 0
  let u : P₂2 → ℝ := fun m ↦ ∫ x, x i ∂((m : Prob2) : Meas2)
  let m₀ : P₂2 := diracW2 0
  let m₁ : P₂2 := diracW2 (basisVec 2 i)
  change IsWassersteinC1 u (fun _ x ↦ x i) (fun _ _ ↦ basisVec 2 i) ∧
    hatAdv a (i, false) = 0 ∧
    advMeanShiftNeg a i = 0 ∧
    (∀ T : ℕ, rescaledUpdateW m₀ a (i, false) T = m₀ ∧
      u (rescaledUpdateW m₀ a (i, false) T) - u m₀ = 0) ∧
    (∀ T : ℕ, u (rescaledUpdateW m₁ a (i, false) T) - u m₁ = -1) ∧
    Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m₁ a (i, false) T) - u m₁))
      atTop atBot ∧
    ¬ Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m₁ a (i, false) T) - u m₁))
      atTop (𝓝 ⟪advMeanShiftNeg a i, expectVec (fun _ ↦ basisVec 2 i) (m₁ : Prob2)⟫_ℝ)
  have hhat0 : hatAdv a (i, false) = 0 := by
    rw [hatAdv_diracAdv]
    simp [i, signalOf_def]
  have hshift0 : advMeanShiftNeg a i = 0 := by
    ext k
    rw [advMeanShiftNeg_apply]
    simp [hhat0]
  have hup_eq : ∀ (m : P₂2) (T : ℕ), rescaledUpdateW m a (i, false) T = m₀ := fun m T ↦ by
    apply TauCeti.WassersteinSpace.ext
    rw [coe_rescaledUpdateW, rescaledUpdate_eq_zero _ a hhat0 T, coe_diracW2]
  have hu_m₀ : u m₀ = 0 := by
    simpa [u, m₀] using integral_diracW2 (0 : E2) (fun x : E2 ↦ x i)
  have hu_m₁ : u m₁ = 1 := by
    have h1 := integral_diracW2 (basisVec 2 i) (fun x : E2 ↦ x i)
    simpa [u, m₁, basisVec_apply] using h1
  have hdiff_m₁ : ∀ T : ℕ, u (rescaledUpdateW m₁ a (i, false) T) - u m₁ = -1 := fun T ↦ by
    rw [hup_eq m₁ T, hu_m₀, hu_m₁]
    norm_num
  have hdiv : Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m₁ a (i, false) T) - u m₁))
      atTop atBot := by
    have heq : (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m₁ a (i, false) T) - u m₁)) =
        fun T : ℕ ↦ -Real.sqrt (T : ℝ) := funext fun T ↦ by
      rw [hdiff_m₁ T]
      ring
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨isWassersteinC1_coord0, hhat0, hshift0, ?_, hdiff_m₁, hdiv,
    not_tendsto_nhds_of_tendsto_atBot hdiv _⟩
  intro T
  refine ⟨hup_eq m₀ T, ?_⟩
  rw [hup_eq m₀ T, sub_self]

end ErratumOne

/-! ### Erratum 2: Missing Nonnegativity $\partial_{x^i}\phi \ge 0$ in Eq. (4.1) / Prop. 4.1 -/

section ErratumTwo

private def phiCounter (t : ℝ) (x : E2) : ℝ :=
  x 0 + (x 0 - x 1) ^ 2 + 1 / 4 + 4 * (1 - t)

private def xNegGrad : E2 :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else 1)

private def proj0E2 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private def proj1E2 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
private def diffCoord01 : E2 →L[ℝ] ℝ := proj0E2 - proj1E2

private lemma diffCoord01_apply (x : E2) : diffCoord01 x = x 0 - x 1 := rfl

private lemma contDiff_phiCounter : ContDiff ℝ ∞ (Function.uncurry phiCounter) := by
  have hp0 : ContDiff ℝ ∞ (fun q : ℝ × E2 ↦ proj0E2 q.2) :=
    proj0E2.contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ ∞ (fun q : ℝ × E2 ↦ proj1E2 q.2) :=
    proj1E2.contDiff.comp contDiff_snd
  exact ((hp0.add ((hp0.sub hp1).pow 2)).add contDiff_const).add
    (contDiff_const.mul (contDiff_const.sub contDiff_fst))

private lemma hasFDerivAt_phiCounter_space (t : ℝ) (x : E2) :
    HasFDerivAt (phiCounter t)
      (proj0E2 + ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 (2 * (x 0 - x 1))) x := by
  have hp0 : HasFDerivAt (fun z : E2 ↦ proj0E2 z) proj0E2 x := proj0E2.hasFDerivAt
  have hd : HasFDerivAt (fun z : E2 ↦ diffCoord01 z) diffCoord01 x := diffCoord01.hasFDerivAt
  have hsq : HasFDerivAt (fun z : E2 ↦ (diffCoord01 z) ^ 2)
      (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 (2 * (x 0 - x 1))) x := by
    refine ((hasDerivAt_pow 2 (diffCoord01 x)).comp_hasFDerivAt x hd).congr_fderiv ?_
    ext v
    simp [diffCoord01_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have hc : HasFDerivAt (fun _ : E2 ↦ (1 / 4 + 4 * (1 - t) : ℝ)) 0 x :=
    hasFDerivAt_const (𝕜 := ℝ) (1 / 4 + 4 * (1 - t) : ℝ) x
  have hsum : HasFDerivAt
      (fun z : E2 ↦ proj0E2 z + (diffCoord01 z) ^ 2 + (1 / 4 + 4 * (1 - t)))
      (proj0E2 + ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 (2 * (x 0 - x 1))) x :=
    (((hp0.add hsq).add hc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (add_zero _)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [phiCounter, proj0E2, diffCoord01_apply]
  exact add_assoc _ _ _

private lemma fderiv_phiCounter_space (t : ℝ) (x : E2) :
    fderiv ℝ (phiCounter t) x =
      proj0E2 + ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 (2 * (x 0 - x 1)) :=
  (hasFDerivAt_phiCounter_space t x).fderiv

private lemma hasFDerivAt_fderiv_phiCounter_space (t : ℝ) (x : E2) :
    HasFDerivAt (fderiv ℝ (phiCounter t))
      ((ContinuousLinearMap.toSpanSingleton ℝ diffCoord01).comp
        (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 2)) x := by
  have hc2 : HasFDerivAt (fun z : E2 ↦ (2 : ℝ) * diffCoord01 z)
      (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 2) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) ((2 : ℝ) * 1) (diffCoord01 x) :=
      HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id (diffCoord01 x))
    refine (h1.comp_hasFDerivAt x diffCoord01.hasFDerivAt).congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hlin : HasFDerivAt
      (fun z : E2 ↦ ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 ((2 : ℝ) * diffCoord01 z))
      ((ContinuousLinearMap.toSpanSingleton ℝ diffCoord01).comp
        (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 2)) x :=
    (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01).hasFDerivAt.comp x hc2
  have hconst : HasFDerivAt (fun _ : E2 ↦ proj0E2) 0 x := hasFDerivAt_const (𝕜 := ℝ) proj0E2 x
  have hsum : HasFDerivAt
      (fun z : E2 ↦
        proj0E2 + ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 ((2 : ℝ) * diffCoord01 z))
      ((ContinuousLinearMap.toSpanSingleton ℝ diffCoord01).comp
        (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 2)) x :=
    ((hconst.add hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (zero_add _)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [fderiv_phiCounter_space, diffCoord01_apply]

private lemma fderiv2_phiCounter_space (t : ℝ) (x : E2) :
    fderiv ℝ (fderiv ℝ (phiCounter t)) x =
      (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01).comp
        (ContinuousLinearMap.toSpanSingleton ℝ diffCoord01 2) :=
  (hasFDerivAt_fderiv_phiCounter_space t x).fderiv

private lemma deriv_phiCounter_time (t : ℝ) (x : E2) :
    deriv (fun τ ↦ phiCounter τ x) t = -4 := by
  have hd : HasDerivAt (fun τ : ℝ ↦ phiCounter τ x) (-4) t := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (0 - 1) t :=
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
    have hmul : HasDerivAt (fun τ : ℝ ↦ 4 * (1 - τ)) (4 * (0 - 1)) t :=
      HasDerivAt.const_mul (4 : ℝ) hsub
    have h1 : HasDerivAt (fun τ : ℝ ↦
        (x 0 + (x 0 - x 1) ^ 2 + 1 / 4) + 4 * (1 - τ)) (0 + 4 * (0 - 1)) t :=
      HasDerivAt.add (hasDerivAt_const t (x 0 + (x 0 - x 1) ^ 2 + 1 / 4)) hmul
    simpa [phiCounter] using h1
  exact hd.deriv

private lemma hasDerivativeGrowth_phiCounter : HasDerivativeGrowth phiCounter 1 := by
  rw [hasDerivativeGrowth_iff]
  refine ⟨zero_lt_one, contDiff_phiCounter.continuous.continuousOn,
    ⟨1, zero_lt_one, (contDiff_phiCounter.of_le (by norm_num)).contDiffOn⟩, fun t ht x ↦ ?_⟩
  have hdt2 : iteratedDeriv 2 (fun τ ↦ phiCounter τ x) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun τ ↦ phiCounter τ x) = fun _ ↦ (-4 : ℝ) :=
      funext fun τ ↦ deriv_phiCounter_time τ x
    rw [hfun]
    simp
  have hdx3 : iteratedFDeriv ℝ 3 (phiCounter t) x = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_left]
    have hiter2 : iteratedFDeriv ℝ 2 (phiCounter t) =
        fun _ ↦ iteratedFDeriv ℝ 2 (phiCounter t) x := by
      ext y m
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
        fderiv2_phiCounter_space, fderiv2_phiCounter_space]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ E2) ℝ).symm
      (fderiv ℝ (iteratedFDeriv ℝ 2 (phiCounter t)) x) = 0
    rw [hiter2, fderiv_const_apply, map_zero]
  have hdtx : fderiv ℝ (fun τ ↦ fderiv ℝ (phiCounter τ) x) t = 0 := by
    have hfun : (fun τ ↦ fderiv ℝ (phiCounter τ) x) =
        fun _ ↦ fderiv ℝ (phiCounter t) x :=
      funext fun τ ↦ by rw [fderiv_phiCounter_space, fderiv_phiCounter_space]
    rw [hfun, fderiv_const_apply]
  rw [hdt2, hdx3, hdtx]
  simp only [abs_zero, norm_zero, add_zero, one_mul]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  exact ⟨Real.rpow_nonneg h1t _, inv_nonneg.mpr h1t⟩

private lemma inner_hessian_phiCounter_le_two (t : ℝ) (x : E2) (j : Finset (Fin 2)) :
    ⟪subsetVec 2 j,
      Matrix.toEuclideanLin (hessianMatrix phiCounter t x) (subsetVec 2 j)⟫_ℝ ≤ 2 := by
  rw [inner_toEuclideanLin_hessianMatrix_eq_fderiv2, fderiv2_phiCounter_space]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, diffCoord01_apply, smul_eq_mul]
  have h0 : subsetVec 2 j 0 = if (0 : Fin 2) ∈ j then (1 : ℝ) else 0 := subsetVec_apply 2 j 0
  have h1 : subsetVec 2 j 1 = if (1 : Fin 2) ∈ j then (1 : ℝ) else 0 := subsetVec_apply 2 j 1
  rw [h0, h1]
  by_cases hmem0 : (0 : Fin 2) ∈ j <;> by_cases hmem1 : (1 : Fin 2) ∈ j <;> simp [hmem0, hmem1]

private lemma trace_hessian_mul_rankOne (H : Mat2) (v : E2) :
    (H * Matrix.of (fun p q : Fin 2 ↦ v p * v q)).trace =
      ⟪v, Matrix.toEuclideanLin H v⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma pde_supersol_phiCounter (t : ℝ) (x : E2) (i : Fin 2) (a : AdvDist 2) :
    deriv (fun τ ↦ phiCounter τ x) t + (1 / 2 : ℝ) *
      (hessianMatrix phiCounter t x * ∑ j : Finset (Fin 2), a.1 j •
        ((if i ∈ j then (1 : ℝ) else 0) •
          Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 jᶜ p * subsetVec 2 jᶜ q) +
         (if i ∉ j then (1 : ℝ) else 0) •
          Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 j p * subsetVec 2 j q))).trace ≤ 0 := by
  rw [deriv_phiCounter_time, Matrix.mul_sum, Matrix.trace_sum]
  have hsum : ∑ j : Finset (Fin 2),
      (hessianMatrix phiCounter t x * (a.1 j •
        ((if i ∈ j then (1 : ℝ) else 0) •
          Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 jᶜ p * subsetVec 2 jᶜ q) +
         (if i ∉ j then (1 : ℝ) else 0) •
          Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 j p * subsetVec 2 j q)))).trace ≤ 2 := by
    calc ∑ j : Finset (Fin 2),
          (hessianMatrix phiCounter t x * (a.1 j •
            ((if i ∈ j then (1 : ℝ) else 0) •
              Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 jᶜ p * subsetVec 2 jᶜ q) +
             (if i ∉ j then (1 : ℝ) else 0) •
              Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 j p * subsetVec 2 j q)))).trace
        ≤ ∑ j : Finset (Fin 2), a.1 j * 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (a.2.nonneg j)
          by_cases hij : i ∈ j
          · simp only [hij, ↓reduceIte, one_smul, not_true_eq_false, zero_smul, add_zero]
            rw [trace_hessian_mul_rankOne]
            exact inner_hessian_phiCounter_le_two t x jᶜ
          · simp only [hij, ↓reduceIte, zero_smul, not_false_eq_true, one_smul, zero_add]
            rw [trace_hessian_mul_rankOne]
            exact inner_hessian_phiCounter_le_two t x j
      _ = 2 := by
          rw [← Finset.sum_mul, a.2.sum_eq_one, one_mul]
  linarith

/-- Counterexample to the omission of $\partial_{x^i}\phi(t, x) \ge 0$ in Eq. (4.1) and
Proposition 4.1 (`\label{eq:simplepde}`, `BEZ_verification_sep1.tex`
L596–660): for $K = 2$, $\phi(t, x) = x_0 + (x_0 - x_1)^2 + \frac{1}{4} + 4(1 - t)$ is smooth,
satisfies the terminal condition $\phi(1, x) \ge \max_i x^i$, unit shift equivariance, the
supersolution PDE inequality, and the derivative blowup bound `HasDerivativeGrowth φ 1`, yet at
$x^* = (0, 1)$ one has $\partial_{x^0}\phi(0, x^*) = -1 < 0$, so
$\beta^*_0(\delta_{x^*}) = \partial_x \phi(0, x^*)$ is not a probability distribution. -/
theorem erratum_upperbound_nonneg_grad_counterexample :
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ x 0 + (x 0 - x 1) ^ 2 + 1 / 4 + 4 * (1 - t)
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else 1)
    ContDiff ℝ ∞ (Function.uncurry φ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), maxCoord x ≤ φ 1 x) ∧
    (∀ (t c : ℝ) (x : EuclideanSpace ℝ (Fin 2)), φ t (x + c • onesVec 2) = φ t x + c) ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (a : AdvDist 2),
      deriv (fun τ ↦ φ τ x) t + (1 / 2 : ℝ) *
        (hessianMatrix φ t x * ∑ j : Finset (Fin 2), a.1 j •
          ((if i ∈ j then (1 : ℝ) else 0) •
            Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 jᶜ p * subsetVec 2 jᶜ q) +
           (if i ∉ j then (1 : ℝ) else 0) •
            Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 j p * subsetVec 2 j q))).trace ≤ 0) ∧
    HasDerivativeGrowth φ 1 ∧
    spatialGrad φ 0 xStar 0 = -1 ∧
    ¬ ProbabilityTheory.IsProbDist (fun i : Fin 2 ↦ spatialGrad φ 0 xStar i) := by
  dsimp only
  change ContDiff ℝ ∞ (Function.uncurry phiCounter) ∧
    (∀ x : E2, maxCoord x ≤ phiCounter 1 x) ∧
    (∀ (t c : ℝ) (x : E2), phiCounter t (x + c • onesVec 2) = phiCounter t x + c) ∧
    (∀ (t : ℝ) (x : E2) (i : Fin 2) (a : AdvDist 2),
      deriv (fun τ ↦ phiCounter τ x) t + (1 / 2 : ℝ) *
        (hessianMatrix phiCounter t x * ∑ j : Finset (Fin 2), a.1 j •
          ((if i ∈ j then (1 : ℝ) else 0) •
            Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 jᶜ p * subsetVec 2 jᶜ q) +
           (if i ∉ j then (1 : ℝ) else 0) •
            Matrix.of (fun p q : Fin 2 ↦ subsetVec 2 j p * subsetVec 2 j q))).trace ≤ 0) ∧
    HasDerivativeGrowth phiCounter 1 ∧
    spatialGrad phiCounter 0 xNegGrad 0 = -1 ∧
    ¬ ProbabilityTheory.IsProbDist (fun i : Fin 2 ↦ spatialGrad phiCounter 0 xNegGrad i)
  have hterm : ∀ x : E2, maxCoord x ≤ phiCounter 1 x := fun x ↦ by
    refine maxCoord_le (by decide) fun i ↦ ?_
    dsimp only [phiCounter]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · nlinarith [sq_nonneg (x 0 - x 1)]
    · nlinarith [sq_nonneg (x 0 - x 1 + 1 / 2)]
  have hshift : ∀ (t c : ℝ) (x : E2),
      phiCounter t (x + c • onesVec 2) = phiCounter t x + c := fun t c x ↦ by
    dsimp only [phiCounter]
    have h0 : (x + c • onesVec 2) 0 = x 0 + c := by simp
    have h1 : (x + c • onesVec 2) 1 = x 1 + c := by simp
    rw [h0, h1]
    ring
  have hgrad0 : spatialGrad phiCounter 0 xNegGrad 0 = -1 := by
    rw [spatialGrad_apply, fderiv_phiCounter_space]
    simp [xNegGrad, proj0E2, diffCoord01_apply, basisVec_apply]
    norm_num
  refine ⟨contDiff_phiCounter, hterm, hshift, pde_supersol_phiCounter,
    hasDerivativeGrowth_phiCounter, hgrad0, fun hprob ↦ ?_⟩
  have hnn := hprob.nonneg 0
  linarith

end ErratumTwo

/-! ### Erratum 3: Omitted $\hat{a}(\pm i)$ Weights in Remark 4.2 Eq. (4.10) -/

section ErratumThree

private def advEps2 (ε : ℝ) : Finset (Fin 2) → ℝ :=
  fun j ↦ if j = ({(0 : Fin 2)} : Finset (Fin 2)) then 1 - ε
    else if j = ({(1 : Fin 2)} : Finset (Fin 2)) then ε else 0

private lemma isProbDist_advEps2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ProbabilityTheory.IsProbDist (advEps2 ε) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp only [advEps2]
    split_ifs <;> linarith
  · have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by
      decide
    rw [huniv]
    have h01 : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {(1 : Fin 2)} := by decide
    have h10 : ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
    have hu0 : (Finset.univ : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
    have hu1 : (Finset.univ : Finset (Fin 2)) ≠ {(1 : Fin 2)} := by decide
    simp [advEps2, h01, h10, hu0, hu1]

private def aEps2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : AdvDist 2 :=
  ⟨advEps2 ε, isProbDist_advEps2 hε0 hε1⟩

private lemma hatAdv_aEps2_true {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    hatAdv (aEps2 hε0 hε1) (0, true) = 1 - ε := by
  rw [hatAdv_true]
  have hfil : Finset.univ.filter (fun j : Finset (Fin 2) ↦ (0 : Fin 2) ∈ j) =
      {({(0 : Fin 2)} : Finset (Fin 2)), Finset.univ} := by
    decide
  rw [hfil, Finset.sum_pair (by decide)]
  have hu0 : (Finset.univ : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
  have hu1 : (Finset.univ : Finset (Fin 2)) ≠ {(1 : Fin 2)} := by decide
  simp [aEps2, advEps2, hu0, hu1]

private lemma hatAdv_aEps2_false {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    hatAdv (aEps2 hε0 hε1) (0, false) = ε := by
  rw [hatAdv_false]
  have hfil : Finset.univ.filter (fun j : Finset (Fin 2) ↦ (0 : Fin 2) ∉ j) =
      {∅, ({(1 : Fin 2)} : Finset (Fin 2))} := by
    decide
  rw [hfil, Finset.sum_pair (by decide)]
  have hne : ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
  simp [aEps2, advEps2, hne]

private lemma advMeanShiftPos_aEps2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlt : ε < 1) :
    advMeanShiftPos (aEps2 hε0 hε1) 0 = basisVec 2 1 := by
  ext k
  rw [advMeanShiftPos_apply]
  have hfil : Finset.univ.filter (fun j : Finset (Fin 2) ↦ (0 : Fin 2) ∈ j) =
      {({(0 : Fin 2)} : Finset (Fin 2)), Finset.univ} := by
    decide
  rw [hfil, Finset.sum_pair (by decide), hatAdv_aEps2_true]
  have hne : (1 - ε) ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hc : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {(1 : Fin 2)} := by decide
  have hu0 : (Finset.univ : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
  have hu1 : (Finset.univ : Finset (Fin 2)) ≠ {(1 : Fin 2)} := by decide
  fin_cases k <;> simp [aEps2, advEps2, hc, hne, hu0, hu1, basisVec_apply]

private lemma advMeanShiftNeg_aEps2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    advMeanShiftNeg (aEps2 hε0.le hε1) 0 = basisVec 2 1 := by
  ext k
  rw [advMeanShiftNeg_apply]
  have hfil : Finset.univ.filter (fun j : Finset (Fin 2) ↦ (0 : Fin 2) ∉ j) =
      {∅, ({(1 : Fin 2)} : Finset (Fin 2))} := by
    decide
  rw [hfil, Finset.sum_pair (by decide), hatAdv_aEps2_false]
  have hne : ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {(0 : Fin 2)} := by decide
  fin_cases k <;> simp [aEps2, advEps2, hne, hε0.ne', basisVec_apply]

private lemma inner_basisVec_one_id :
    ⟪basisVec 2 (1 : Fin 2), Matrix.toEuclideanLin (1 : Mat2) (basisVec 2 1)⟫_ℝ = 1 := by
  rw [PiLp.inner_apply]
  simp [basisVec_apply]

/-- Counterexample to Remark 4.2 Eq. (4.10) (`\label{eq:originalPDE2}`, `BEZ_verification_sep1.tex`
L750–754), which omits the signal-probability weights $\hat{a}(i)$ and $\hat{a}(-i)$ present in
Eq. (3.8) and Eq. (4.11): for $K = 2$, $i = 0$, $H_{xx} = 0$, $H_{mm} = I_2$, and
$a_\varepsilon = (1 - \varepsilon)\delta_{\{0\}} + \varepsilon\delta_{\{1\}}$ with
$\varepsilon \in (0, 1)$, both signal probabilities $\hat{a}_\varepsilon(0) = 1 - \varepsilon > 0$
$\hat{a}_\varepsilon(-0) = \varepsilon > 0$ are strictly positive, the weighted generator equals
$1/2$ (matching $a_0 = \delta_{\{0\}}$), whereas the unweighted formula in Eq. (4.10) equals $1$
for all $\varepsilon \in (0, 1)$ and has right-hand limit $1 \neq 1/2$ as $\varepsilon \to 0^+$. -/
theorem erratum_remark42_missing_hatAdv_counterexample :
    let i : Fin 2 := 0
    let Hxx : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Hmm : Matrix (Fin 2) (Fin 2) ℝ := 1
    let weightedGen : AdvDist 2 → ℝ := fun a ↦
      (1 / 2 : ℝ) * hatAdv a (i, true) *
        (⟪advMeanShiftPos a i, Matrix.toEuclideanLin Hmm (advMeanShiftPos a i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            (a.1 j / hatAdv a (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) * hatAdv a (i, false) *
        (⟪advMeanShiftNeg a i, Matrix.toEuclideanLin Hmm (advMeanShiftNeg a i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            (a.1 j / hatAdv a (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ)
    let unweightedGenEq410 : AdvDist 2 → ℝ := fun a ↦
      (1 / 2 : ℝ) *
        (⟪advMeanShiftPos a i, Matrix.toEuclideanLin Hmm (advMeanShiftPos a i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            (a.1 j / hatAdv a (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) *
        (⟪advMeanShiftNeg a i, Matrix.toEuclideanLin Hmm (advMeanShiftNeg a i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            (a.1 j / hatAdv a (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ)
    let a₀ : AdvDist 2 := diracAdv ({(0 : Fin 2)} : Finset (Fin 2))
    let aFam : ℝ → AdvDist 2 := fun ε ↦
      if h : 0 ≤ ε ∧ ε ≤ 1 then ⟨fun j ↦ if j = ({(0 : Fin 2)} : Finset (Fin 2)) then 1 - ε
        else if j = ({(1 : Fin 2)} : Finset (Fin 2)) then ε else 0, by
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp only; split_ifs <;> linarith [h.1, h.2]
        · have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
              {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by decide
          rw [huniv]
          simp [show ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {(1 : Fin 2)} by decide,
            show ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {(0 : Fin 2)} by decide,
            show (Finset.univ : Finset (Fin 2)) ≠ {(0 : Fin 2)} by decide,
            show (Finset.univ : Finset (Fin 2)) ≠ {(1 : Fin 2)} by decide]⟩ else a₀
    hatAdv a₀ (i, true) = 1 ∧
    hatAdv a₀ (i, false) = 0 ∧
    advMeanShiftPos a₀ i = basisVec 2 1 ∧
    advMeanShiftNeg a₀ i = 0 ∧
    weightedGen a₀ = 1 / 2 ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      0 < hatAdv (aFam ε) (i, true) ∧ 0 < hatAdv (aFam ε) (i, false) ∧
      weightedGen (aFam ε) = 1 / 2 ∧ unweightedGenEq410 (aFam ε) = 1) ∧
    Tendsto (fun ε : ℝ ↦ weightedGen (aFam ε)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun ε : ℝ ↦ unweightedGenEq410 (aFam ε)) (𝓝[>] 0) (𝓝 1) ∧
    (1 / 2 : ℝ) ≠ 1 := by
  dsimp only
  let i : Fin 2 := 0
  let Hxx : Mat2 := 0
  let Hmm : Mat2 := 1
  let a₀ : AdvDist 2 := diracAdv ({(0 : Fin 2)} : Finset (Fin 2))
  let aFam : ℝ → AdvDist 2 := fun ε ↦
    if h : 0 ≤ ε ∧ ε ≤ 1 then aEps2 h.1 h.2 else a₀
  have ha₀_eq : a₀ = aEps2 le_rfl zero_le_one := by
    ext j
    by_cases hj0 : j = ({(0 : Fin 2)} : Finset (Fin 2))
    · subst hj0; simp [a₀, aEps2, advEps2]
    · by_cases hj1 : j = ({(1 : Fin 2)} : Finset (Fin 2))
      · subst hj1; simp [a₀, aEps2, advEps2, hj0]
      · simp [a₀, aEps2, advEps2, hj0, hj1]
  have hhat_pos0 : hatAdv a₀ (i, true) = 1 := by
    rw [ha₀_eq]; simpa using hatAdv_aEps2_true le_rfl zero_le_one
  have hhat_neg0 : hatAdv a₀ (i, false) = 0 := by
    rw [ha₀_eq]; exact hatAdv_aEps2_false le_rfl zero_le_one
  have hshift_pos0 : advMeanShiftPos a₀ i = basisVec 2 1 := by
    rw [ha₀_eq]; exact advMeanShiftPos_aEps2 le_rfl zero_le_one zero_lt_one
  have hshift_neg0 : advMeanShiftNeg a₀ i = 0 := by
    ext k
    rw [advMeanShiftNeg_apply]
    simp [hhat_neg0]
  have hw0 :
      (1 / 2 : ℝ) * hatAdv a₀ (i, true) *
        (⟪advMeanShiftPos a₀ i, Matrix.toEuclideanLin Hmm (advMeanShiftPos a₀ i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            (a₀.1 j / hatAdv a₀ (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) * hatAdv a₀ (i, false) *
        (⟪advMeanShiftNeg a₀ i, Matrix.toEuclideanLin Hmm (advMeanShiftNeg a₀ i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            (a₀.1 j / hatAdv a₀ (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ) = 1 / 2 := by
    rw [hhat_pos0, hhat_neg0, hshift_pos0, hshift_neg0]
    dsimp only [Hmm]
    rw [inner_basisVec_one_id]
    norm_num
  have hfam_props : ∀ ε : ℝ, 0 < ε → ε < 1 →
      0 < hatAdv (aFam ε) (i, true) ∧ 0 < hatAdv (aFam ε) (i, false) ∧
      ((1 / 2 : ℝ) * hatAdv (aFam ε) (i, true) *
        (⟪advMeanShiftPos (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftPos (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) * hatAdv (aFam ε) (i, false) *
        (⟪advMeanShiftNeg (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftNeg (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ) = 1 / 2) ∧
      ((1 / 2 : ℝ) *
        (⟪advMeanShiftPos (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftPos (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) *
        (⟪advMeanShiftNeg (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftNeg (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ) = 1) := by
    intro ε hε0 hε1
    have hmem : 0 ≤ ε ∧ ε ≤ 1 := ⟨hε0.le, hε1.le⟩
    have haε : aFam ε = aEps2 hmem.1 hmem.2 := by dsimp only [aFam]; split_ifs; rfl
    rw [haε]
    have hp := hatAdv_aEps2_true hmem.1 hmem.2
    have hn := hatAdv_aEps2_false hmem.1 hmem.2
    have hsp := advMeanShiftPos_aEps2 hmem.1 hmem.2 hε1
    have hsn := advMeanShiftNeg_aEps2 hε0 hmem.2
    refine ⟨by rw [hp]; linarith, by rw [hn]; linarith, ?_, ?_⟩
    · dsimp only [i, Hxx, Hmm]
      simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero,
        Finset.sum_const_zero, add_zero, hp, hn, hsp, hsn, inner_basisVec_one_id]
      ring
    · dsimp only [i, Hxx, Hmm]
      simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero,
        Finset.sum_const_zero, add_zero, hsp, hsn, inner_basisVec_one_id]
      norm_num
  have htend_w : Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℝ) * hatAdv (aFam ε) (i, true) *
        (⟪advMeanShiftPos (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftPos (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) * hatAdv (aFam ε) (i, false) *
        (⟪advMeanShiftNeg (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftNeg (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hfam_props ε hε.1 hε.2).2.2.1.symm
  have htend_uw : Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℝ) *
        (⟪advMeanShiftPos (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftPos (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∈ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, true)) *
              ⟪subsetVec 2 jᶜ, Matrix.toEuclideanLin Hxx (subsetVec 2 jᶜ)⟫_ℝ) +
      (1 / 2 : ℝ) *
        (⟪advMeanShiftNeg (aFam ε) i,
            Matrix.toEuclideanLin Hmm (advMeanShiftNeg (aFam ε) i)⟫_ℝ +
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin 2) ↦ i ∉ j),
            ((aFam ε).1 j / hatAdv (aFam ε) (i, false)) *
              ⟪subsetVec 2 j, Matrix.toEuclideanLin Hxx (subsetVec 2 j)⟫_ℝ))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hfam_props ε hε.1 hε.2).2.2.2.symm
  exact ⟨hhat_pos0, hhat_neg0, hshift_pos0, hshift_neg0, hw0, hfam_props, htend_w, htend_uw,
    by norm_num⟩

end ErratumThree

/-! ### Erratum 4: Uniform-Adversary Second-Moment Matrix in Example 5.1 -/

section ErratumFour

private lemma isProbDist_uniform2 :
    ProbabilityTheory.IsProbDist (fun _ : Finset (Fin 2) ↦ (1 / 4 : ℝ)) := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  have hcard : Fintype.card (Finset (Fin 2)) = 4 := by decide
  simp [hcard]

/-- Counterexample to Example 5.1 (`BEZ_verification_sep1.tex` L816): for $K = 2$,
$i = 0$, and $a_t$ uniform on $\{0, 1\}^2$ ($a_t(j) = 1/4$), the true second-moment matrix
$\sum_j a_t(j) (\mathbf{1}_{0 \in j} e_{j^c} e_{j^c}^\top + \mathbf{1}_{0 \notin j} e_j e_j^\top)$
has $(0, 0)$ entry $0$ and equals $\frac{1}{4} e_{\{0\}^c} e_{\{0\}^c}^\top +
\frac{1}{4}(I_2 - e_0 e_0^\top)$, whereas the claimed matrix $\frac{1}{4} e_{[2]} e_{[2]}^\top +
\frac{1}{4} I_2$ has $(0, 0)$ entry $1/2 \neq 0$. -/
theorem erratum_example51_uniform_matrix_counterexample :
    let aUnif : AdvDist 2 := ⟨fun _ ↦ (1 / 4 : ℝ),
      ⟨fun _ ↦ by norm_num, by simp [show Fintype.card (Finset (Fin 2)) = 4 by decide]⟩⟩
    let i : Fin 2 := 0
    let rankOne : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun v ↦ Matrix.of fun p q ↦ v p * v q
    let matTrue : Matrix (Fin 2) (Fin 2) ℝ :=
      ∑ j : Finset (Fin 2), aUnif.1 j •
        ((if i ∈ j then (1 : ℝ) else 0) • rankOne (subsetVec 2 jᶜ) +
         (if i ∉ j then (1 : ℝ) else 0) • rankOne (subsetVec 2 j))
    let matClaimed : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 4 : ℝ) • rankOne (onesVec 2) + (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let matExact : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 4 : ℝ) • rankOne (subsetVec 2 ({i}ᶜ)) +
        (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - rankOne (basisVec 2 i))
    matTrue 0 0 = 0 ∧
    matClaimed 0 0 = 1 / 2 ∧
    matTrue ≠ matClaimed ∧
    matTrue = matExact := by
  dsimp only
  let aUnif : AdvDist 2 := ⟨fun _ ↦ (1 / 4 : ℝ), isProbDist_uniform2⟩
  let i : Fin 2 := 0
  let rankOne : E2 → Mat2 := fun v ↦ Matrix.of fun p q ↦ v p * v q
  let matTrue : Mat2 :=
    ∑ j : Finset (Fin 2), aUnif.1 j •
      ((if i ∈ j then (1 : ℝ) else 0) • rankOne (subsetVec 2 jᶜ) +
       (if i ∉ j then (1 : ℝ) else 0) • rankOne (subsetVec 2 j))
  let matClaimed : Mat2 :=
    (1 / 4 : ℝ) • rankOne (onesVec 2) + (1 / 4 : ℝ) • (1 : Mat2)
  let matExact : Mat2 :=
    (1 / 4 : ℝ) • rankOne (subsetVec 2 ({i}ᶜ)) +
      (1 / 4 : ℝ) • ((1 : Mat2) - rankOne (basisVec 2 i))
  have htrue00 : matTrue 0 0 = 0 := by
    dsimp only [matTrue, rankOne, aUnif, i]
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (0 : Fin 2) ∈ j <;> simp [hj, subsetVec_apply]
  have hclaimed00 : matClaimed 0 0 = 1 / 2 := by
    dsimp only [matClaimed, rankOne]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, onesVec_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  have hne : matTrue ≠ matClaimed := fun h ↦ by
    have h00 : matTrue 0 0 = matClaimed 0 0 := congrFun (congrFun h 0) 0
    linarith
  have hexact : matTrue = matExact := by
    ext p q
    dsimp only [matTrue, matExact, rankOne, aUnif, i]
    rw [Matrix.sum_apply]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by
      decide
    rw [huniv]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    have hc0 : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {(1 : Fin 2)} := by decide
    fin_cases p <;> fin_cases q <;> simp [hc0, subsetVec_apply, basisVec_apply]
  exact ⟨htrue00, hclaimed00, hne, hexact⟩

end ErratumFour

end Papers.arxiv_2209_01256
