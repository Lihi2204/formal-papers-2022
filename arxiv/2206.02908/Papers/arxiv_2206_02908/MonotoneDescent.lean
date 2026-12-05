module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02908.DampingBound

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Monotone Energy Descent and $L^1$/$L^q$ Compatibility for Algorithm 1

This module formalizes in Lean with standard Lean axioms the $L^1$/$L^q$ compatibility lemmas for
material distributions and Proposition 3.3 (monotone energy descent, full-sequence monotonicity, and
summability/vanishing of the descent increments) from Section 3.6 of Georgios Papanikos and
Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT reconstruction, sensor
denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.divXRayDual_congr_exp`,
  `Papers.arxiv_2206_02908.optimalPhotonCount_matLpToL1_eq`,
  `Papers.arxiv_2206_02908.memBV_matLpToL1_iff`,
  `Papers.arxiv_2206_02908.boxAdmissibleToLp_matLpToL1_eq`,
  `Papers.arxiv_2206_02908.matLpToL1_boxAdmissibleToLp_eq`: $L^1$/$L^q$ invariance of
  $\mathscr{D}^*$, $y_{\boldsymbol{w}}$, and $\mathrm{BV}(\Omega)$ regularity together with
  round-trip identities between `matLpToL1` and `boxAdmissibleToLp`.
* `Papers.arxiv_2206_02908.monotone_descent_step`,
  `Papers.arxiv_2206_02908.monotone_descent_iterates`,
  `Papers.arxiv_2206_02908.summable_descentTermA`,
  `Papers.arxiv_2206_02908.tendsto_descentTermA_zero`: Proposition 3.3 monotone energy descent
  $F(y^k, \boldsymbol{w}^k) + (\eta / \omega_k) A_k^\varepsilon \le F(y^k, \boldsymbol{w}^{k-1})
  \le F(y^{k-1}, \boldsymbol{w}^{k-1})$, full-sequence monotonicity, and summability/vanishing of
  $A_k^\varepsilon$.

## Source correspondence

* Section 3.6, Proposition 3.3: `monotone_descent_step`,
  `monotone_descent_iterates`, `summable_descentTermA`, `tendsto_descentTermA_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter Function Matrix
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02908

/-! ### 1. $L^1$/$L^q$ Compatibility Identities -/

section Compatibility

private lemma divXRay_matLpToL1_ae {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    divXRay hΩb hdisj 1 (matLpToL1 hΩb q w i) =ᵐ[rayMeasure Ω ξ] divXRay hΩb hdisj q (w i) :=
  (coeFn_divXRay hΩb hdisj 1 _).trans
    ((divXRayRaw_congr_ae (coeFn_matLpToL1 hΩb q w i)).trans (coeFn_divXRay hΩb hdisj q _).symm)

private lemma expectedIntensityRaw_matLpToL1_ae {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    expectedIntensityRaw hΩb hdisj I₀ g (matLpToL1 hΩb q w) =ᵐ[energyRayMeasure Ω ξ Emin Emax]
      expectedIntensityRaw hΩb hdisj I₀ g w := by
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_all_iff.mpr fun i ↦ divXRay_matLpToL1_ae hΩb hdisj w i)] with _ hEr
  rw [expectedIntensityRaw_def, expectedIntensityRaw_def]
  congr 2; exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [hEr i])

private lemma polyCTForwardRaw_matLpToL1_ae {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (matLpToL1 hΩb q w) =ᵐ[rayMeasure Ω ξ]
      polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w := by
  filter_upwards [ae_all_iff.mpr fun i ↦ divXRay_matLpToL1_ae hΩb hdisj w i] with _ hr
  rw [polyCTForwardRaw_def, polyCTForwardRaw_def]; congr 1 with E
  rw [expectedIntensityRaw_def, expectedIntensityRaw_def]
  congr 2; exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [hr i])

/-- Exponent invariance of `divXRayDual`: if two ray-space $L^p$ and $L^q$ classes agree a.e.,
then their dual X-ray backprojections agree a.e. on $\Omega$. -/
theorem divXRayDual_congr_exp {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h₁ : Lp ℝ p (rayMeasure Ω ξ)} {h₂ : Lp ℝ q (rayMeasure Ω ξ)}
    (heq : (h₁ : RaySpace n → ℝ) =ᵐ[rayMeasure Ω ξ] h₂) :
    (divXRayDual hΩb hdisj p h₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      divXRayDual hΩb hdisj q h₂ :=
  (coeFn_divXRayDual hΩb hdisj p h₁).trans
    ((divXRayDualRaw_congr_ae hdisj heq).trans (coeFn_divXRayDual hΩb hdisj q h₂).symm)

/-- Invariance of `optimalPhotonCount` under embedding `matLpToL1 hΩb q`. -/
theorem optimalPhotonCount_matLpToL1_eq {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ
        f (matLpToL1 hΩb q w) =
      optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ
        f w := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hmat_nn : IsNonnegMaterial (matLpToL1 hΩb q w) := by
    rw [isNonnegMaterial_def] at hw ⊢
    exact fun i ↦ (coeFn_matLpToL1 hΩb q w i).mp ((hw i).mono fun _ hz hEq ↦ by rwa [hEq])
  ext1
  have hI_ae := expectedIntensityRaw_matLpToL1_ae hΩb hdisj Emin Emax I₀ g w
  have hF_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (matLpToL1 hΩb q w) Er.2 =
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (polyCTForwardRaw_matLpToL1_ae hΩb hdisj Emin Emax I₀ g w)
  filter_upwards [coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hmat_nn,
    coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ f hw,
    hI_ae, hF_snd] with Er h1 h2 hI hF
  rw [h1, h2, optimalPhotonCountRaw_def, optimalPhotonCountRaw_def, hI,
    optimalTotalPhotonCountRaw_def, optimalTotalPhotonCountRaw_def, hF]

/-- Componentwise equivalence of `TauCeti.MemBV` across `matLpToL1 hΩb q`. -/
theorem memBV_matLpToL1_iff {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    TauCeti.MemBV volume Ω (matLpToL1 hΩb q w i) ↔ TauCeti.MemBV volume Ω (w i) := by
  have hae := coeFn_matLpToL1 hΩb q w i
  rw [TauCeti.memBV_iff, TauCeti.memBV_iff, TauCeti.totalVariationOn_congr_ae hae]
  exact and_congr_left fun _ ↦ integrable_congr hae

/-- Round-trip identity: lifting `matLpToL1 hΩb q w` back to $(L^q(\Omega))^{N_{\mathrm{mat}}}$
recovers `w`. -/
theorem boxAdmissibleToLp_matLpToL1_eq {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (hw : IsBoxAdmissible (matLpToL1 hΩb q w)) :
    boxAdmissibleToLp hΩb q hw = w := by
  funext i; ext1
  exact (coeFn_boxAdmissibleToLp hΩb q hw i).trans (coeFn_matLpToL1 hΩb q w i)

/-- Round-trip identity: embedding `boxAdmissibleToLp hΩb q hw` into
$(L^1(\Omega))^{N_{\mathrm{mat}}}$ recovers `w`. -/
theorem matLpToL1_boxAdmissibleToLp_eq {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsBoxAdmissible w) :
    matLpToL1 hΩb q (boxAdmissibleToLp hΩb q hw) = w := by
  funext i; ext1
  exact (coeFn_matLpToL1 hΩb q (boxAdmissibleToLp hΩb q hw) i).trans
    (coeFn_boxAdmissibleToLp hΩb q hw i)

end Compatibility

/-! ### 2. Monotone Energy Descent and Summability (Proposition 3.3) -/

section MonotoneDescent

variable {n Nmat : ℕ} [Fact (2 ≤ n)] [NeZero Nmat]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
  (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
  (hg_meas : ∀ i, Measurable (g i))
  (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
  (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
  {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
  (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)

include hg_int_pos in
/-- **Proposition 3.3 (, single-step estimate)**: for a single
iteration of Algorithm 1 starting from `(yPrev, wPrev)` with simplex-admissible
`wPrev ∈ (BV(Ω))^{N_mat}` and damping `ω > 0`, if the curvature bound
`C_k ≤ ((1 - η) / ω) A_k^ε` holds for `η : ℝ`, then `F(yCurr, wCurr) < ⊤` and
$$F(y_{\mathrm{curr}}, \boldsymbol{w}_{\mathrm{curr}}) + \frac{\eta}{\omega} A^\varepsilon \le
  F(y_{\mathrm{curr}}, \boldsymbol{w}_{\mathrm{prev}}) \le
  F(y_{\mathrm{prev}}, \boldsymbol{w}_{\mathrm{prev}}).$$ -/
theorem monotone_descent_step {σ α β ε η ω : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hω : 0 < ω)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (yPrev : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {wPrev : MaterialDistributionLp Ω 2 Nmat}
    (hwPrev_adm : IsSimplexAdmissible wPrev)
    (hwPrev_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wPrev i))
    (hcurv :
      let wCurr := emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
        hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω wPrev
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd wPrev
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) wPrev wCurr ≤
        ((1 - η) / ω) * descentTermA b ε wPrev wCurr) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    let yCurr := optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
      hg_nonneg hσ f wPrev
    let wCurr := emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
      hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω wPrev
    let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
      hg_bdd hσ f hf_bdd wPrev
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr (matLpToL1 hΩb 2 wCurr) < ⊤ ∧
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr (matLpToL1 hΩb 2 wCurr) +
          ((η / ω * descentTermA b ε wPrev wCurr : ℝ) : EReal) ≤
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr (matLpToL1 hΩb 2 wPrev) ∧
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr (matLpToL1 hΩb 2 wPrev) ≤
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yPrev (matLpToL1 hΩb 2 wPrev) := by
  have := isFiniteMeasure_domainMeasure hΩb
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) Emin Emax
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  let yCurr := optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
    hg_nonneg hσ f wPrev
  let wCurr := emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
    hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω wPrev
  let pCurr := emStepSubgrad hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
    hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω wPrev
  let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
    hg_bdd hσ f hf_bdd wPrev
  let a := backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
    hg_bdd wPrev
  let wPrevL1 := matLpToL1 hΩb 2 wPrev
  let wCurrL1 := matLpToL1 hΩb 2 wCurr
  have hwCurr_adm : IsSimplexAdmissible wCurr :=
    emStepW_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω wPrev
  have hwPrev_box : IsBoxAdmissible wPrev := hwPrev_adm.isBoxAdmissible
  have hwCurr_box : IsBoxAdmissible wCurr := hwCurr_adm.isBoxAdmissible
  have hwPrevL1_adm : IsSimplexAdmissible wPrevL1 :=
    (isSimplexAdmissible_matLpToL1_iff hΩb 2 wPrev).mpr hwPrev_adm
  have hwCurrL1_adm : IsSimplexAdmissible wCurrL1 :=
    (isSimplexAdmissible_matLpToL1_iff hΩb 2 wCurr).mpr hwCurr_adm
  have hyOpt_eq : optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
      hg_nonneg hσ f wPrevL1 = yCurr :=
    optimalPhotonCount_matLpToL1_eq hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
      hg_nonneg hσ f hwPrev_adm.isNonnegMaterial
  have hY_step :
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wPrevL1 ≤
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yPrev wPrevL1 := by
    rw [← hyOpt_eq]
    exact variationalEnergy_optimalPhotonCount_le hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g
      hg_meas hg_nonneg hσ α β f yPrev hwPrevL1_adm.isNonnegMaterial
  have hdata_prev_lt : dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr wPrevL1 < ⊤ := by
    rw [← hyOpt_eq]
    exact (optimalPhotonCount_identities_and_minimality hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn
      hI₀_int g hg_meas hg_nonneg hσ f hwPrevL1_adm.isNonnegMaterial).2.2.2.1
  let qVal : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * σ ^ 2)) *
    (∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax yCurr r) ^ 2) ∂rayMeasure Ω ξ)
  have hdata_split (u : MaterialDistributionLp Ω 1 Nmat) :
      dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr u =
        qVal + klFidelity hΩb hdisj Emin Emax I₀ g yCurr u :=
    dataFidelity_eq_quad_add_klFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr u
  have hkl_congr (u : MaterialDistributionLp Ω 2 Nmat) :
      klFidelity hΩb hdisj Emin Emax I₀ g yCurr (matLpToL1 hΩb 2 u) =
        klFidelity hΩb hdisj Emin Emax I₀ g yCurr u := by
    rw [klFidelity_def, klFidelity_def]
    refine lintegral_congr_ae ?_
    filter_upwards [expectedIntensityRaw_matLpToL1_ae hΩb hdisj Emin Emax I₀ g u] with Er hI
    rw [hI]
  have hqVal_lt : qVal < ⊤ := (ENNReal.add_lt_top.mp (hdata_split wPrevL1 ▸ hdata_prev_lt)).1
  have hkl_prev_lt : klFidelity hΩb hdisj Emin Emax I₀ g yCurr wPrev < ⊤ := by
    rw [← hkl_congr wPrev]
    exact (ENNReal.add_lt_top.mp (hdata_split wPrevL1 ▸ hdata_prev_lt)).2
  have hy_nn : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, 0 ≤ yCurr Er := by
    filter_upwards [coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn
      hI₀_int g hg_meas hg_nonneg hσ f hwPrev_adm.isNonnegMaterial,
      expectedIntensityRaw_nonneg_ae hΩb hdisj Emin Emax I₀ hI₀_nn g wPrev] with Er hy hI
    rw [hy, optimalPhotonCountRaw_def]
    exact mul_nonneg hI (Real.exp_pos _).le
  have hy_zero : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, I₀ Er.1 = 0 → yCurr Er = 0 := by
    filter_upwards [coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn
      hI₀_int g hg_meas hg_nonneg hσ f hwPrev_adm.isNonnegMaterial] with Er hy hI0
    rw [hy, optimalPhotonCountRaw_def, expectedIntensityRaw_def, hI0, zero_mul, zero_mul]
  obtain ⟨hkl_curr_lt, hkl_taylor⟩ := klFidelity_taylor_upper hΩb hdisj Emin Emax I₀ g
    hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg hg_bdd hwPrev_box hwCurr_box yCurr hy_nn hy_zero
    hkl_prev_lt
  have hdata_curr_lt : dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr wCurrL1 < ⊤ := by
    rw [hdata_split wCurrL1, hkl_congr wCurr]
    exact ENNReal.add_lt_top.mpr ⟨hqVal_lt, hkl_curr_lt⟩
  have hr1_prev_lt : regR1L2 hΩb wPrev < ⊤ :=
    (regR1L2_lt_top_iff hΩb wPrev).mpr ⟨hwPrev_adm, hwPrev_bv⟩
  have hr1_curr_lt : regR1L2 hΩb wCurr < ⊤ :=
    regR1L2_emStepW_lt_top hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
      hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω wPrev
  have hF_curr_lt : variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wCurrL1 < ⊤ := by
    rw [variationalEnergy_lt_top_iff (hα := hα)]
    have hcurr_bv := ((regR1L2_lt_top_iff hΩb wCurr).mp hr1_curr_lt).2
    exact ⟨hdata_curr_lt, hwCurrL1_adm, fun i ↦ (memBV_matLpToL1_iff hΩb wCurr i).mpr (hcurr_bv i)⟩
  have hF_prev_lt : variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wPrevL1 < ⊤ := by
    rw [variationalEnergy_lt_top_iff (hα := hα)]
    exact ⟨hdata_prev_lt, hwPrevL1_adm, fun i ↦ (memBV_matLpToL1_iff hΩb wPrev i).mpr (hwPrev_bv i)⟩
  -- Rewrite the linear KL sensitivity term via X-ray duality into `(b - a)` pairing.
  have hlin_dual :
      (∑ i : Fin Nmat, ∫ r,
        (∫ E, (yCurr (E, r) - expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r)) * g i E
          ∂energyMeasure Emin Emax) * divXRay hΩb hdisj 2 (wCurr i - wPrev i) r
        ∂rayMeasure Ω ξ) =
      ∑ i : Fin Nmat, ∫ z, (b i z - a i z) * (wCurr i z - wPrev i z) ∂domainMeasure Ω := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨Ci, hCi⟩ := hg_bdd i
    have hg_abs : ∀ᵐ E ∂energyMeasure Emin Emax, ‖g i E‖ ≤ max Ci 0 := by
      filter_upwards [hg_nonneg i, hCi] with _ h0 hC
      rw [Real.norm_of_nonneg h0]; exact hC.trans (le_max_left _ _)
    have hy_slice : ∀ᵐ r ∂rayMeasure Ω ξ,
        Integrable (fun E ↦ yCurr (E, r) * g i E) (energyMeasure Emin Emax) := by
      filter_upwards [(memLp_one_iff_integrable.mp (Lp.memLp yCurr)).prod_left_ae] with r hr
      exact (hr.bdd_mul (hg_meas i).aestronglyMeasurable hg_abs).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hI_slice : ∀ᵐ r ∂rayMeasure Ω ξ,
        Integrable (fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r) * g i E)
          (energyMeasure Emin Emax) := by
      have hI_int := memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax
        I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas hg_nonneg hwPrev_adm.isNonnegMaterial)
      filter_upwards [hI_int.prod_left_ae] with r hr
      exact (hr.bdd_mul (hg_meas i).aestronglyMeasurable hg_abs).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    let Y2 := weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
      hg_nonneg hg_bdd hσ f hf_bdd 2 wPrev i
    let I2 := weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
      hg_nonneg hg_bdd 2 wPrev i
    have hray_ae :
        (fun r ↦ (∫ E, (yCurr (E, r) - expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r)) * g i E
          ∂energyMeasure Emin Emax) * divXRay hΩb hdisj 2 (wCurr i - wPrev i) r) =ᵐ[rayMeasure Ω ξ]
        fun r ↦ divXRay hΩb hdisj 2 (wCurr i - wPrev i) r * (Y2 - I2) r := by
      filter_upwards [hy_slice, hI_slice,
        coeFn_weightedOptimalPhotonCountLp_eq_integral_optimalPhotonCount hΩb hdisj Emin Emax I₀ g
          hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd 2
          hwPrev_adm.isNonnegMaterial i,
        coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd 2 hwPrev_adm.isNonnegMaterial i,
        Lp.coeFn_sub Y2 I2] with r hyr hIr hY hI hsub
      have heq_sub :
          ∫ E, (yCurr (E, r) - expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r)) * g i E
            ∂energyMeasure Emin Emax = (Y2 - I2) r := by
        calc ∫ E, (yCurr (E, r) - expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r)) * g i E
              ∂energyMeasure Emin Emax
            = ∫ E, (yCurr (E, r) * g i E -
                expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r) * g i E)
                ∂energyMeasure Emin Emax :=
              integral_congr_ae (Eventually.of_forall fun _ ↦ sub_mul _ _ _)
          _ = (∫ E, yCurr (E, r) * g i E ∂energyMeasure Emin Emax) -
                (∫ E, expectedIntensityRaw hΩb hdisj I₀ g wPrev (E, r) * g i E
                  ∂energyMeasure Emin Emax) := integral_sub hyr hIr
          _ = Y2 r - I2 r := by rw [hY, ← weightedExpectedIntensityRaw_def, hI]
          _ = (Y2 - I2) r := by rw [hsub, Pi.sub_apply]
      rw [heq_sub, mul_comm]
    rw [integral_congr_ae hray_ae, divXRay_dual_pairing hΩb hdisj (wCurr i - wPrev i) (Y2 - I2)]
    have hY_congr : (Y2 : RaySpace n → ℝ) =ᵐ[rayMeasure Ω ξ]
        weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
          hg_nonneg hg_bdd hσ f hf_bdd ⊤ wPrev i :=
      (coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
        hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd 2 hwPrev_adm.isNonnegMaterial i).trans
        (coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ hwPrev_adm.isNonnegMaterial i).symm
    have hI_congr : (I2 : RaySpace n → ℝ) =ᵐ[rayMeasure Ω ξ]
        weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas
          hg_nonneg hg_bdd ⊤ wPrev i :=
      (coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
        hI₀_int hg_meas hg_nonneg hg_bdd 2 hwPrev_adm.isNonnegMaterial i).trans
        (coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd ⊤ hwPrev_adm.isNonnegMaterial i).symm
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wCurr i) (wPrev i),
      Lp.coeFn_sub (divXRayDual hΩb hdisj 2 Y2) (divXRayDual hΩb hdisj 2 I2),
      divXRayDual_congr_exp hΩb hdisj hY_congr,
      divXRayDual_congr_exp hΩb hdisj hI_congr] with z hwu hAB hDY hDI
    rw [map_sub, hAB, Pi.sub_apply]
    dsimp only [b, a]
    rw [backprojWeightedY_def, backprojWeightedI_def, ← hDY, ← hDI, hwu, Pi.sub_apply, mul_comm]
  -- Pair the simplified optimality condition `\eqref{eqn:ocSimplified}` with `wCurr - wPrev`.
  have hopt_id :
      ∑ i : Fin Nmat, ∫ z, (b i z - a i z) * (wCurr i z - wPrev i z) ∂domainMeasure Ω =
        -(1 / ω * descentTermA b ε wPrev wCurr) -
          α * ∑ i : Fin Nmat, ∫ z, pCurr i z * (wCurr i z - wPrev i z) ∂domainMeasure Ω +
          β * ∑ i : Fin Nmat,
            ∫ z, (wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z) ∂domainMeasure Ω := by
    have h_ae_term (i : Fin Nmat) :
        (fun z ↦ (b i z - a i z) * (wCurr i z - wPrev i z)) =ᵐ[domainMeasure Ω]
          fun z ↦ -(1 / ω) * (b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)) -
            α * (pCurr i z * (wCurr i z - wPrev i z)) +
            β * ((wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z)) := by
      filter_upwards [coeFn_emStepSubgrad_simplified hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int
        hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω hwPrev_box i]
        with z hoc
      dsimp only at hoc
      have hoc' : b i z * (wCurr i z - wPrev i z) / (ω * (wPrev i z + ε)) -
          (a i z - b i z) + α * pCurr i z - β * (wPrev i z - (Nmat : ℝ)⁻¹) = 0 := hoc
      have hhoc : b i z - a i z =
          -(b i z * (wCurr i z - wPrev i z) / (ω * (wPrev i z + ε))) -
            α * pCurr i z + β * (wPrev i z - (Nmat : ℝ)⁻¹) := by
        linarith [hoc']
      calc (b i z - a i z) * (wCurr i z - wPrev i z)
          = (-(b i z * (wCurr i z - wPrev i z) / (ω * (wPrev i z + ε))) -
              α * pCurr i z + β * (wPrev i z - (Nmat : ℝ)⁻¹)) * (wCurr i z - wPrev i z) := by
            rw [hhoc]
        _ = -(1 / ω) * (b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)) -
              α * (pCurr i z * (wCurr i z - wPrev i z)) +
              β * ((wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z)) := by
            simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    have hint_b (i : Fin Nmat) :
        Integrable (fun z ↦ b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε))
          (domainMeasure Ω) := by
      have hsq : Integrable (fun z ↦ (wCurr i z - wPrev i z) ^ 2) (domainMeasure Ω) :=
        (((Lp.memLp (wCurr i)).sub (Lp.memLp (wPrev i))).integrable_sq).congr
          (Eventually.of_forall fun _ ↦ rfl)
      have haesm : AEStronglyMeasurable
          (fun z ↦ b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)) (domainMeasure Ω) :=
        (((Lp.aestronglyMeasurable (b i)).mul
          (((Lp.aestronglyMeasurable (wCurr i)).sub
            (Lp.aestronglyMeasurable (wPrev i))).pow 2)).aemeasurable.div
          ((Lp.aestronglyMeasurable (wPrev i)).add aestronglyMeasurable_const).aemeasurable
          ).aestronglyMeasurable
      have hbn : ∀ᵐ z ∂domainMeasure Ω, |b i z| ≤ ‖b i‖ := by
        filter_upwards [ae_le_eLpNormEssSup (f := (b i : EuclideanSpace ℝ (Fin n) → ℝ))
          (μ := domainMeasure Ω)] with z hx
        have htop : eLpNormEssSup (b i : EuclideanSpace ℝ (Fin n) → ℝ) (domainMeasure Ω) ≠ ⊤ := by
          rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (b i))]
          exact Lp.eLpNorm_ne_top (b i)
        rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (b i))]
        simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono htop hx
      refine (hsq.const_mul (‖b i‖ / ε)).mono' haesm ?_
      filter_upwards [hbn, (isBoxAdmissible_def wPrev).mp hwPrev_box i] with z hbz hbox
      have hden_ge : ε ≤ wPrev i z + ε := by linarith [hbox.1]
      have hden_pos : 0 < wPrev i z + ε := lt_of_lt_of_le hε hden_ge
      rw [Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg (wCurr i z - wPrev i z)), abs_of_pos hden_pos]
      calc |b i z| * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)
          ≤ ‖b i‖ * (wCurr i z - wPrev i z) ^ 2 / ε :=
            div_le_div₀ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hbz (sq_nonneg _)) hε hden_ge
        _ = ‖b i‖ / ε * (wCurr i z - wPrev i z) ^ 2 := by ring
    have hint_p (i : Fin Nmat) :
        Integrable (fun z ↦ pCurr i z * (wCurr i z - wPrev i z)) (domainMeasure Ω) :=
      ((L2.integrable_inner (𝕜 := ℝ) (pCurr i) (wCurr i - wPrev i))).congr <|
        (Lp.coeFn_sub (wCurr i) (wPrev i)).mono fun z hz ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, Pi.sub_apply, mul_comm]
    have hint_w (i : Fin Nmat) :
        Integrable (fun z ↦ (wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z))
          (domainMeasure Ω) := by
      have hmem : MemLp (fun z ↦ wPrev i z - (Nmat : ℝ)⁻¹) 2 (domainMeasure Ω) :=
        (Lp.memLp (wPrev i)).sub (memLp_const _)
      have hdiff : MemLp (fun z ↦ wCurr i z - wPrev i z) 2 (domainMeasure Ω) :=
        (Lp.memLp (wCurr i)).sub (Lp.memLp (wPrev i))
      exact (memLp_one_iff_integrable.mp (hmem.mul hdiff)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hsplit (i : Fin Nmat) :
        ∫ z, (b i z - a i z) * (wCurr i z - wPrev i z) ∂domainMeasure Ω =
          -(1 / ω) * (∫ z, b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε) ∂domainMeasure Ω) -
            α * (∫ z, pCurr i z * (wCurr i z - wPrev i z) ∂domainMeasure Ω) +
            β * (∫ z, (wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z) ∂domainMeasure Ω) := by
      have hint_sub :
          Integrable (fun z ↦
            -(1 / ω) * (b i z * (wCurr i z - wPrev i z) ^ 2 / (wPrev i z + ε)) -
              α * (pCurr i z * (wCurr i z - wPrev i z))) (domainMeasure Ω) :=
        (((hint_b i).const_mul (-(1 / ω))).sub ((hint_p i).const_mul α)).congr
          (Eventually.of_forall fun _ ↦ rfl)
      rw [integral_congr_ae (h_ae_term i),
        integral_add hint_sub ((hint_w i).const_mul β),
        integral_sub ((hint_b i).const_mul (-(1 / ω))) ((hint_p i).const_mul α),
        integral_const_mul, integral_const_mul, integral_const_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [descentTermA_def]; ring
  -- Subdifferential inequality for `R₁` and concavity inequality for `R₂`.
  have hr1_ineq :
      -∑ i : Fin Nmat, ∫ z, pCurr i z * (wCurr i z - wPrev i z) ∂domainMeasure Ω ≤
        (regR1L2 hΩb wPrev).toReal - (regR1L2 hΩb wCurr).toReal := by
    have hsub := ((isSubgradientR1L2_iff hΩb).mp (isSubgradientR1L2_emStepW hΩb hdisj Emin Emax I₀ g
      hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω
      wPrev)).2 wPrev
    have hneg :
        ∑ i : Fin Nmat, ∫ z, pCurr i z * (wPrev i z - wCurr i z) ∂domainMeasure Ω =
          -∑ i : Fin Nmat, ∫ z, pCurr i z * (wCurr i z - wPrev i z) ∂domainMeasure Ω := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hneg, ← EReal.coe_toReal hr1_curr_lt.ne (regR1L2_ne_bot hΩb wCurr),
      ← EReal.coe_toReal hr1_prev_lt.ne (regR1L2_ne_bot hΩb wPrev), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hsub
    linarith
  have hr2_ineq :
      ∑ i : Fin Nmat, ∫ z, (wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z) ∂domainMeasure Ω ≤
        regR2 wPrevL1 - regR2 wCurrL1 := by
    have hconc :=
      regR2_sub_le_inner_deriv hΩb hwPrevL1_adm.isBoxAdmissible hwCurrL1_adm.isBoxAdmissible
    have heq_int :
        (∑ i : Fin Nmat, ∫ z, (-(wPrevL1 i z - (Nmat : ℝ)⁻¹)) * (wCurrL1 i z - wPrevL1 i z)
          ∂domainMeasure Ω) =
        -∑ i : Fin Nmat, ∫ z, (wPrev i z - (Nmat : ℝ)⁻¹) * (wCurr i z - wPrev i z)
          ∂domainMeasure Ω := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_matLpToL1 hΩb 2 wPrev i, coeFn_matLpToL1 hΩb 2 wCurr i] with z hp hc
      dsimp only [wPrevL1, wCurrL1]
      rw [hp, hc]; ring
    rw [heq_int] at hconc
    linarith
  -- Assemble the `toReal` energy descent inequality.
  have hreal_F_sub :
      (variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wCurrL1).toReal +
          η / ω * descentTermA b ε wPrev wCurr ≤
        (variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wPrevL1).toReal := by
    have hF_toReal (u : MaterialDistributionLp Ω 2 Nmat)
        (hdata : dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr (matLpToL1 hΩb 2 u) < ⊤)
        (hr1 : regR1L2 hΩb u < ⊤) :
        (variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr (matLpToL1 hΩb 2 u)).toReal =
          (dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr (matLpToL1 hΩb 2 u)).toReal +
            α * (regR1L2 hΩb u).toReal + β * regR2 (matLpToL1 hΩb 2 u) := by
      rw [variationalEnergy_def, regAlphaBeta_def, ← regR1L2_def hΩb u,
        ← EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hdata.ne)
          (EReal.coe_ennreal_ne_bot _),
        ← EReal.coe_toReal hr1.ne (regR1L2_ne_bot hΩb u),
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
      simp only [EReal.toReal_coe, EReal.toReal_coe_ennreal]
      ring
    have hdata_diff :
        (dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr wCurrL1).toReal -
            (dataFidelity hΩb hdisj Emin Emax I₀ g σ f yCurr wPrevL1).toReal =
          (klFidelity hΩb hdisj Emin Emax I₀ g yCurr wCurr).toReal -
            (klFidelity hΩb hdisj Emin Emax I₀ g yCurr wPrev).toReal := by
      rw [hdata_split wCurrL1, hdata_split wPrevL1, hkl_congr wCurr, hkl_congr wPrev,
        ENNReal.toReal_add hqVal_lt.ne hkl_curr_lt.ne,
        ENNReal.toReal_add hqVal_lt.ne hkl_prev_lt.ne]
      ring
    rw [hF_toReal wCurr hdata_curr_lt hr1_curr_lt, hF_toReal wPrev hdata_prev_lt hr1_prev_lt]
    have hcurv' : curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) wPrev wCurr ≤
        ((1 - η) / ω) * descentTermA b ε wPrev wCurr := hcurv
    have hC_eq :
        (1 / 2 : ℝ) * ∫ r, ∑ i : Fin Nmat, ∑ j : Fin Nmat,
          divXRay hΩb hdisj 2 (wCurr i - wPrev i) r * attenuationGramMatrix Emin Emax I₀ g i j *
            divXRay hΩb hdisj 2 (wCurr j - wPrev j) r ∂rayMeasure Ω ξ =
        curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) wPrev wCurr :=
      (curvatureTermC_def hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) wPrev wCurr).symm
    have hmul_a := mul_le_mul_of_nonneg_left hr1_ineq hα.le
    have hmul_b := mul_le_mul_of_nonneg_left hr2_ineq hβ
    have hstep1 : (klFidelity hΩb hdisj Emin Emax I₀ g yCurr wCurr).toReal -
        (klFidelity hΩb hdisj Emin Emax I₀ g yCurr wPrev).toReal ≤
        -(1 / ω * descentTermA b ε wPrev wCurr) +
          α * ((regR1L2 hΩb wPrev).toReal - (regR1L2 hΩb wCurr).toReal) +
          β * (regR2 wPrevL1 - regR2 wCurrL1) +
          ((1 - η) / ω) * descentTermA b ε wPrev wCurr := by
      linarith [hkl_taylor, hlin_dual, hopt_id, hC_eq, hcurv', hmul_a, hmul_b]
    have hcoeff_eq : -(1 / ω * descentTermA b ε wPrev wCurr) +
        ((1 - η) / ω) * descentTermA b ε wPrev wCurr =
        -(η / ω * descentTermA b ε wPrev wCurr) := by
      field_simp [hω.ne']; ring
    linarith [hdata_diff, hstep1, hcoeff_eq]
  have hF_step :
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wCurrL1 +
          ((η / ω * descentTermA b ε wPrev wCurr : ℝ) : EReal) ≤
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yCurr wPrevL1 := by
    rw [← EReal.coe_toReal hF_curr_lt.ne (variationalEnergy_ne_bot hΩb hdisj Emin Emax I₀ g σ
        hα.le β f yCurr wCurrL1),
      ← EReal.coe_toReal hF_prev_lt.ne (variationalEnergy_ne_bot hΩb hdisj Emin Emax I₀ g σ
        hα.le β f yCurr wPrevL1),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hreal_F_sub
  exact ⟨hF_curr_lt, hF_step, hY_step⟩

include hg_int_pos in
/-- **Proposition 3.3 (, iterate sequence)**: along `dampedEMIterates`
satisfying the curvature condition `C_{k+1} ≤ ((1 - η) / ω (k + 1)) A_{k+1}^ε` at every step,
for all `k : ℕ`, `F(y^{k+1}, w^{k+1}) < ⊤`,
$$F(y^{k+1}, \boldsymbol{w}^{k+1}) + \frac{\eta}{\omega_{k+1}} A_{k+1}^\varepsilon \le
  F(y^{k+1}, \boldsymbol{w}^k) \le F(y^k, \boldsymbol{w}^k),$$
and the full energy sequence `k ↦ F(y^k, w^k)` is antitone. -/
theorem monotone_descent_iterates {σ α β ε η : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i))
    (hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
        (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1))) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
    let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
    (∀ k : ℕ,
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
        hg_bdd hσ f hf_bdd (wSeq k)
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
          (matLpToL1 hΩb 2 (wSeq (k + 1))) < ⊤ ∧
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
            (matLpToL1 hΩb 2 (wSeq (k + 1))) +
            ((η / ω (k + 1) * descentTermA b ε (wSeq k) (wSeq (k + 1)) : ℝ) : EReal) ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
            (matLpToL1 hΩb 2 (wSeq k)) ∧
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
            (matLpToL1 hΩb 2 (wSeq k)) ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq k) (matLpToL1 hΩb 2 (wSeq k))) ∧
    Antitone (fun k : ℕ ↦
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq k) (matLpToL1 hΩb 2 (wSeq k))) := by
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
  let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
  have hstep : ∀ k : ℕ,
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
        hg_bdd hσ f hf_bdd (wSeq k)
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
          (matLpToL1 hΩb 2 (wSeq (k + 1))) < ⊤ ∧
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
            (matLpToL1 hΩb 2 (wSeq (k + 1))) +
            ((η / ω (k + 1) * descentTermA b ε (wSeq k) (wSeq (k + 1)) : ℝ) : EReal) ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
            (matLpToL1 hΩb 2 (wSeq k)) ∧
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
            (matLpToL1 hΩb 2 (wSeq k)) ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq k)
            (matLpToL1 hΩb 2 (wSeq k)) := by
    intro k
    have hwk_adm : IsSimplexAdmissible (wSeq k) :=
      dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
        hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k
    have hwk_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wSeq k i) := by
      cases k with
      | zero => simpa only [wSeq, dampedEMWSeq_zero] using hw₀_bv
      | succ j =>
        simpa only [wSeq, dampedEMWSeq_succ] using fun i ↦ emStepW_memBV hΩb hdisj Emin Emax I₀ g
          hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε
          (hω (j + 1)) (wSeq j) i
    simpa only [ySeq, wSeq, dampedEMYSeq_succ, dampedEMWSeq_succ] using
      monotone_descent_step hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ hα hβ hε (hω (k + 1)) f hf_bdd (ySeq k) hwk_adm hwk_bv
        (by simpa only [dampedEMWSeq_succ] using hcurv k)
  refine ⟨hstep, antitone_nat_of_succ_le fun k ↦ ?_⟩
  obtain ⟨_, h1, h2⟩ := hstep k
  obtain ⟨cbp, hcbp_pos, hcbp⟩ := exists_pos_lower_bound_backprojWeightedY hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hg_int_pos hσ f hf_bdd
  have hwk_adm : IsSimplexAdmissible (wSeq k) :=
    dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
      hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k
  have hA_nn : 0 ≤ descentTermA (backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
      hg_meas hg_nonneg hg_bdd hσ f hf_bdd (wSeq k)) ε (wSeq k) (wSeq (k + 1)) := by
    refine descentTermA_nonneg (fun i ↦ ?_) hε hwk_adm.isBoxAdmissible (wSeq (k + 1))
    rw [backprojWeightedY_def]
    exact (hcbp (wSeq k) hwk_adm.isBoxAdmissible i).mono fun _ h ↦ hcbp_pos.le.trans h
  have hterm_nn : (0 : EReal) ≤
      ((η / ω (k + 1) * descentTermA _ ε (wSeq k) (wSeq (k + 1)) : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (mul_nonneg (div_nonneg hη0.le (hω (k + 1)).le) hA_nn)
  exact (le_add_of_nonneg_right hterm_nn).trans (h1.trans h2)

include hg_int_pos in
/-- **Proposition 3.3 / Step 1**:
if the damping parameters `ω (k + 1)` are bounded above by `ω_hi`, then the descent increments
`k ↦ descentTermA (b_k) ε (wSeq k) (wSeq (k + 1))` are summable. -/
theorem summable_descentTermA {σ α β ε η ω_hi : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k) (hω_hi : ∀ k, ω (k + 1) ≤ ω_hi)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i))
    (hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
        (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1))) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
    Summable (fun k : ℕ ↦
      descentTermA
        (backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd (wSeq k))
        ε (wSeq k) (wSeq (k + 1))) := by
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  let ySeq := dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀
  let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
  let bSeq := fun k : ℕ ↦ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int
    hg_meas hg_nonneg hg_bdd hσ f hf_bdd (wSeq k)
  let A := fun k : ℕ ↦ descentTermA (bSeq k) ε (wSeq k) (wSeq (k + 1))
  let Fseq := fun k : ℕ ↦
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f (ySeq (k + 1))
      (matLpToL1 hΩb 2 (wSeq (k + 1)))
  obtain ⟨hstep, _⟩ := monotone_descent_iterates hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
    hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω y₀ hw₀_adm hw₀_bv
    hcurv
  obtain ⟨cbp, hcbp_pos, hcbp⟩ := exists_pos_lower_bound_backprojWeightedY hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hg_int_pos hσ f hf_bdd
  have hA_nn (k : ℕ) : 0 ≤ A k := by
    have hwk := dampedEMWSeq_isSimplexAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω hw₀_adm k
    refine descentTermA_nonneg (fun i ↦ ?_) hε hwk.isBoxAdmissible (wSeq (k + 1))
    dsimp only [bSeq]; rw [backprojWeightedY_def]
    exact (hcbp (wSeq k) hwk.isBoxAdmissible i).mono fun _ h ↦ hcbp_pos.le.trans h
  have hω_hi_pos : 0 < ω_hi := lt_of_lt_of_le (hω 1) (hω_hi 0)
  let L : ℝ := -(β / 2) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ
  have hF_lb (k : ℕ) : (L : EReal) ≤ Fseq k :=
    variationalEnergy_ge_lower_bound hΩb hdisj Emin Emax I₀ g σ hα hβ f _ _
  have hF_fin (k : ℕ) : Fseq k < ⊤ := (hstep k).1
  have hF_ne_bot (k : ℕ) : Fseq k ≠ ⊥ :=
    variationalEnergy_ne_bot hΩb hdisj Emin Emax I₀ g σ hα.le β f _ _
  have hE_diff (k : ℕ) :
      (η / ω_hi) * A (k + 1) ≤ (Fseq k).toReal - (Fseq (k + 1)).toReal := by
    have h12 := (hstep (k + 1)).2.1.trans (hstep (k + 1)).2.2
    change Fseq (k + 1) + ((η / ω (k + 2) * A (k + 1) : ℝ) : EReal) ≤ Fseq k at h12
    rw [← EReal.coe_toReal (hF_fin (k + 1)).ne (hF_ne_bot (k + 1)),
      ← EReal.coe_toReal (hF_fin k).ne (hF_ne_bot k), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h12
    have hcoef : η / ω_hi ≤ η / ω (k + 2) :=
      div_le_div_of_nonneg_left hη0.le (hω (k + 2)) (hω_hi (k + 1))
    have hscaled : η / ω_hi * A (k + 1) ≤ η / ω (k + 2) * A (k + 1) :=
      mul_le_mul_of_nonneg_right hcoef (hA_nn (k + 1))
    linarith
  have hsum_tail : Summable (fun k : ℕ ↦ (η / ω_hi) * A (k + 1)) := by
    refine summable_of_sum_range_le (fun k ↦ mul_nonneg (div_nonneg hη0.le hω_hi_pos.le)
      (hA_nn (k + 1))) (c := (Fseq 0).toReal - L) fun N ↦ ?_
    have htele : ∑ k ∈ Finset.range N, ((Fseq k).toReal - (Fseq (k + 1)).toReal) =
        (Fseq 0).toReal - (Fseq N).toReal := by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hLN : L ≤ (Fseq N).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hF_fin N).ne (hF_ne_bot N)]
      exact hF_lb N
    calc ∑ k ∈ Finset.range N, (η / ω_hi) * A (k + 1)
        ≤ ∑ k ∈ Finset.range N, ((Fseq k).toReal - (Fseq (k + 1)).toReal) :=
          Finset.sum_le_sum fun k _ ↦ hE_diff k
      _ = (Fseq 0).toReal - (Fseq N).toReal := htele
      _ ≤ (Fseq 0).toReal - L := by linarith
  have htail : Summable (fun k : ℕ ↦ A (k + 1)) := by
    have hc : (ω_hi / η) * (η / ω_hi) = 1 := by field_simp [hη0.ne', hω_hi_pos.ne']
    simpa only [← mul_assoc, hc, one_mul] using hsum_tail.mul_left (ω_hi / η)
  exact (summable_nat_add_iff 1).mp htail

include hg_int_pos in
/-- Corollary of `summable_descentTermA`: $A_{k+1}^\varepsilon \to 0$ as $k \to \infty$. -/
theorem tendsto_descentTermA_zero {σ α β ε η ω_hi : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hη0 : 0 < η)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k) (hω_hi : ∀ k, ω (k + 1) ≤ ω_hi)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w₀ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀_adm : IsSimplexAdmissible w₀)
    (hw₀_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w₀ i))
    (hcurv : ∀ k : ℕ,
      let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
        hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
      let b := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
        (wSeq k)
      curvatureTermC hΩb hdisj (attenuationGramMatrix Emin Emax I₀ g) (wSeq k) (wSeq (k + 1)) ≤
        ((1 - η) / ω (k + 1)) * descentTermA b ε (wSeq k) (wSeq (k + 1))) :
    let hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E :=
      hI₀_lb.mono fun _ h ↦ hcI.le.trans h
    let wSeq := dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀
    Tendsto (fun k : ℕ ↦
      descentTermA
        (backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd (wSeq k))
        ε (wSeq k) (wSeq (k + 1))) atTop (𝓝 0) :=
  (summable_descentTermA hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
    hI₀_lb hg_int_pos hσ hα hβ hε hη0 f hf_bdd ω hω hω_hi y₀ hw₀_adm hw₀_bv
    hcurv).tendsto_atTop_zero

end MonotoneDescent

end Papers.arxiv_2206_02908
