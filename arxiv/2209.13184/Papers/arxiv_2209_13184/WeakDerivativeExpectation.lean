module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v1),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.WeakDerivative
public import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Probabilistic Expectation Identities for Weak Derivative and ISWD Estimators

Formalizes the probabilistic expectation bridge and classical WD vs. ISWD unbiasedness in
expectation (Equations (6)–(10) and (14)–(15)) from Cheng Jie and Michael C. Fu, *Using Importance
Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v1`, Sections 2.1 and 3.2):
1. **Product-density law bridge**: `map_pi_eq_withDensity_prodDensity` and
   `integral_comp_eq_integral_mul_prodDensity`.
2. **Expectation equivalence of classical WD and ISWD estimators**:
   `integral_wdCoordEstimator_eq`, `integral_wdCoordEstimator_eq_integral_iswdCoordEstimator`,
   `integral_wdSumEstimator_eq_integral_iswdSumEstimator`, and
   `integral_wdIidEstimator_eq_integral_iswdIidEstimator`.
3. **Unbiasedness of WD and ISWD estimators in expectation**:
   `hasDerivAt_integral_wdCoordEstimator`, `hasDerivAt_integral_wdIidEstimator`,
   `sum_deriv_eq_integral_wdSumEstimator`, and `sum_deriv_eq_integral_iswdSumEstimator`.
-/

public section

namespace Papers.arxiv_2209_13184

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section ProductDensityBridge

/-- Joint law of independent real-valued random variables $X_1, \dots, X_N$ with marginal
Lebesgue densities $f_1, \dots, f_N$ equals `volume.withDensity` for `prodDensity f`. -/
theorem map_pi_eq_withDensity_prodDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Fin N → Ω → ℝ} {f : Fin N → ℝ → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hf_nonneg : ∀ j y, 0 ≤ f j y) (hf_meas : ∀ j, Measurable (f j))
    (hX_law : ∀ j, P.map (X j) = volume.withDensity (fun y ↦ ENNReal.ofReal (f j y))) :
    P.map (fun ω j ↦ X j ω) = volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x)) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map hX).mp hX_indep]
  have hprob : ∀ j,
      IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (f j y))) := fun j ↦ by
    rw [← hX_law j]; exact (Measure.isProbabilityMeasure_map_iff (hX j)).mpr inferInstance
  have hsf : ∀ j, SigmaFinite (volume.withDensity (fun y ↦ ENNReal.ofReal (f j y))) :=
    fun j ↦ let _ := hprob j; inferInstance
  have hpi : (Measure.pi fun j ↦ P.map (X j)) =
      Measure.pi fun j ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (f j y)) := by
    congr 1; funext j; exact hX_law j
  rw [hpi, TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℝ))
    (fun j ↦ (hf_meas j).ennreal_ofReal)]
  congr 1; ext x; simp only [prodDensity_apply]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hf_nonneg j (x j)).symm

/-- Expectation of $g(X_1, \dots, X_N)$ under joint product density `prodDensity f`. -/
theorem integral_comp_eq_integral_mul_prodDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {X : Fin N → Ω → ℝ} {f : Fin N → ℝ → ℝ} {g : (Fin N → ℝ) → ℝ}
    (hX : AEMeasurable (fun ω j ↦ X j ω) P)
    (hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y) (hf_meas : ∀ j, Measurable (f j))
    (hg_meas : AEStronglyMeasurable g
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x)))) :
    ∫ ω, g (fun j ↦ X j ω) ∂P = ∫ x : Fin N → ℝ, g x * prodDensity f x := by
  have hg_map : AEStronglyMeasurable g (P.map (fun ω j ↦ X j ω)) := by rwa [hX_law]
  rw [← integral_map hX hg_map, hX_law]
  have hprod_meas : Measurable (prodDensity f) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ (hf_meas j).comp (measurable_pi_apply j)
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hprod_meas.real_toNNReal]
  congr 1 with x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (prodDensity f x)
    (Finset.prod_nonneg fun j _ ↦ hf_nonneg j (x j)), mul_comm]

private lemma integrable_mul_prodDensity_of_withDensity {N : ℕ}
    {f : Fin N → ℝ → ℝ} {g : (Fin N → ℝ) → ℝ}
    (hf_nonneg : ∀ j y, 0 ≤ f j y) (hf_meas : ∀ j, Measurable (f j))
    (hg_int : Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x)))) :
    Integrable (fun x : Fin N → ℝ ↦ g x * prodDensity f x) := by
  have hprod_meas : Measurable (prodDensity f) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ (hf_meas j).comp (measurable_pi_apply j)
  have hg_int' :
      Integrable g (volume.withDensity (fun x ↦ ((prodDensity f x).toNNReal : ℝ≥0∞))) := by
    simpa only [ENNReal.ofReal] using hg_int
  have hsmul := (integrable_withDensity_iff_integrable_smul hprod_meas.real_toNNReal).mp hg_int'
  have heq : (fun x : Fin N → ℝ ↦ (prodDensity f x).toNNReal • g x) =
      fun x ↦ g x * prodDensity f x := by
    ext x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (prodDensity f x)
      (Finset.prod_nonneg fun j _ ↦ hf_nonneg j (x j)), mul_comm]
  rwa [heq] at hsmul

private lemma aemeasurable_update_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {X : Fin N → Ω → ℝ} {Z : Ω → ℝ} (i : Fin N)
    (hX : ∀ j, AEMeasurable (X j) P) (hZ : AEMeasurable Z P) :
    AEMeasurable (fun ω ↦ Function.update (fun j ↦ X j ω) i (Z ω)) P :=
  aemeasurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hZ
    · simpa [hj] using hX j

private lemma nonneg_update_coord {N : ℕ} {f : Fin N → ℝ → ℝ} {g : ℝ → ℝ} (i : Fin N)
    (hf : ∀ j y, 0 ≤ f j y) (hg : ∀ y, 0 ≤ g y) :
    ∀ j y, 0 ≤ Function.update f i g j y := fun j y ↦ by
  by_cases hj : j = i
  · subst hj; simpa using hg y
  · simpa [hj] using hf j y

private lemma measurable_update_coord {N : ℕ} {f : Fin N → ℝ → ℝ} {g : ℝ → ℝ} (i : Fin N)
    (hf : ∀ j, Measurable (f j)) (hg : Measurable g) :
    ∀ j, Measurable (Function.update f i g j) := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simpa [hj] using hf j

private lemma integral_finset_sum_and_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ) ∧
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    have ha_int := hf a (mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    exact ⟨by rw [integral_add ha_int (ih hs_int).2, (ih hs_int).1], ha_int.add (ih hs_int).2⟩

private lemma integrable_scaled_sub_prodDensity {N : ℕ}
    {f : Fin N → ℝ → ℝ} {fPos fNeg : ℝ → ℝ} {Y : (Fin N → ℝ) → ℝ} (i : Fin N) (c0 : ℝ)
    (hf : ∀ j y, 0 ≤ f j y) (hp : ∀ y, 0 ≤ fPos y) (hn : ∀ y, 0 ≤ fNeg y)
    (hfm : ∀ j, Measurable (f j)) (hpm : Measurable fPos) (hnm : Measurable fNeg)
    (hYp : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i fPos) x))))
    (hYn : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i fNeg) x)))) :
    Integrable (fun x : Fin N → ℝ ↦ c0 * (Y x *
      (prodDensity (Function.update f i fPos) x - prodDensity (Function.update f i fNeg) x))) := by
  have h1 := integrable_mul_prodDensity_of_withDensity
    (nonneg_update_coord i hf hp) (measurable_update_coord i hfm hpm) hYp
  have h2 := integrable_mul_prodDensity_of_withDensity
    (nonneg_update_coord i hf hn) (measurable_update_coord i hfm hnm) hYn
  have heq : (fun x : Fin N → ℝ ↦ c0 * (Y x *
      (prodDensity (Function.update f i fPos) x - prodDensity (Function.update f i fNeg) x))) =
      fun x ↦ c0 * (Y x * prodDensity (Function.update f i fPos) x -
        Y x * prodDensity (Function.update f i fNeg) x) := by ext x; ring
  rw [heq]; exact (h1.sub h2).const_mul c0

end ProductDensityBridge

section ExpectationAndEquivalence

private lemma integrable_wdCoordEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → ℝ) (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N)
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : AEMeasurable (XPos i) P)
    (hXNeg : AEMeasurable (XNeg i) P)
    (hPos_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x)))
    (hNeg_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x)))
    (hY_pos_int : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x))))
    (hY_neg_int : Integrable Y (volume.withDensity
      (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x)))) :
    Integrable (fun ω ↦
      wdCoordEstimator c Y i (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω)) P := by
  have hPos_map : Integrable Y (P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω))) :=
    hPos_law ▸ hY_pos_int
  have hNeg_map : Integrable Y (P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω))) :=
    hNeg_law ▸ hY_neg_int
  exact ((integrable_map_measure hPos_map.aestronglyMeasurable
    (aemeasurable_update_coord i hX hXPos)).mp hPos_map |>.sub
    ((integrable_map_measure hNeg_map.aestronglyMeasurable
      (aemeasurable_update_coord i hX hXNeg)).mp hNeg_map)).const_mul (c i)

/-- **Expectation of Classical Single-Coordinate WD Estimator** (`main.tex`, Section 2.1,
Equations (6)–(7)):
$\mathbb{E}_P\bigl[c_i \bigl(Y(X_1, \dots, X_i^+, \dots, X_N) -
Y(X_1, \dots, X_i^-, \dots, X_N)\bigr)\bigr] =
c_i \int Y(x)\bigl(f[i \mapsto f_i^+](x) - f[i \mapsto f_i^-](x)\bigr)\,dx$. -/
theorem integral_wdCoordEstimator_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → ℝ) (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N)
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : AEMeasurable (XPos i) P)
    (hXNeg : AEMeasurable (XNeg i) P)
    (hPos_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x)))
    (hNeg_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y) (hfPos_nonneg : ∀ y, 0 ≤ fPos i y)
    (hfNeg_nonneg : ∀ y, 0 ≤ fNeg i y) (hf_meas : ∀ j, Measurable (f j))
    (hfPos_meas : Measurable (fPos i)) (hfNeg_meas : Measurable (fNeg i))
    (hY_pos_int : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x))))
    (hY_neg_int : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x))))
        :
    ∫ ω, wdCoordEstimator c Y i (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      c i * ∫ x : Fin N → ℝ, Y x *
        (prodDensity (Function.update f i (fPos i)) x -
         prodDensity (Function.update f i (fNeg i)) x) := by
  have hPos_ae := aemeasurable_update_coord i hX hXPos
  have hNeg_ae := aemeasurable_update_coord i hX hXNeg
  have hfPos_nn := nonneg_update_coord i hf_nonneg hfPos_nonneg
  have hfNeg_nn := nonneg_update_coord i hf_nonneg hfNeg_nonneg
  have hfPos_m := measurable_update_coord i hf_meas hfPos_meas
  have hfNeg_m := measurable_update_coord i hf_meas hfNeg_meas
  have hPos_map : Integrable Y (P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω))) :=
    hPos_law ▸ hY_pos_int
  have hNeg_map : Integrable Y (P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω))) :=
    hNeg_law ▸ hY_neg_int
  have hYXPos_int : Integrable (fun ω ↦ Y (Function.update (fun j ↦ X j ω) i (XPos i ω))) P :=
    (integrable_map_measure hPos_map.aestronglyMeasurable hPos_ae).mp hPos_map
  have hYXNeg_int : Integrable (fun ω ↦ Y (Function.update (fun j ↦ X j ω) i (XNeg i ω))) P :=
    (integrable_map_measure hNeg_map.aestronglyMeasurable hNeg_ae).mp hNeg_map
  have hwd_eq :
      (fun ω ↦ wdCoordEstimator c Y i (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω)) =
      fun ω ↦ c i * (Y (Function.update (fun j ↦ X j ω) i (XPos i ω)) -
        Y (Function.update (fun j ↦ X j ω) i (XNeg i ω))) := by
    funext ω; exact wdCoordEstimator_apply _ _ _ _ _ _
  rw [hwd_eq, integral_const_mul, integral_sub hYXPos_int hYXNeg_int,
    integral_comp_eq_integral_mul_prodDensity hPos_ae hPos_law hfPos_nn hfPos_m
      hY_pos_int.aestronglyMeasurable,
    integral_comp_eq_integral_mul_prodDensity hNeg_ae hNeg_law hfNeg_nn hfNeg_m
      hY_neg_int.aestronglyMeasurable,
    ← integral_sub (integrable_mul_prodDensity_of_withDensity hfPos_nn hfPos_m hY_pos_int)
      (integrable_mul_prodDensity_of_withDensity hfNeg_nn hfNeg_m hY_neg_int)]
  congr 2; ext x; ring

/-- **Coordinatewise WD = ISWD in Expectation** (`main.tex`, Section 3.2, lines 450–494):
The single-coordinate classical WD estimator and single-coordinate ISWD estimator have the exact
same expectation under $P$. -/
theorem integral_wdCoordEstimator_eq_integral_iswdCoordEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → ℝ) (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N)
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : AEMeasurable (XPos i) P)
    (hXNeg : AEMeasurable (XNeg i) P)
    (hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x)))
    (hPos_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x)))
    (hNeg_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y) (hfPos_nonneg : ∀ y, 0 ≤ fPos i y)
    (hfNeg_nonneg : ∀ y, 0 ≤ fNeg i y) (hf_meas : ∀ j, Measurable (f j))
    (hfPos_meas : Measurable (fPos i)) (hfNeg_meas : Measurable (fNeg i))
    (hY_pos_int : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x))))
    (hY_neg_int : Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x))))
    (hiswd_meas : AEStronglyMeasurable (iswdCoordEstimator c f fPos fNeg Y i)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x))))
    (hsupp : ∀ x : Fin N → ℝ,
      Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x ≠ 0 → f i (x i) ≠ 0) :
    ∫ ω, wdCoordEstimator c Y i (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∫ ω, iswdCoordEstimator c f fPos fNeg Y i (fun j ↦ X j ω) ∂P := by
  rw [integral_wdCoordEstimator_eq c f fPos fNeg Y i hX hXPos hXNeg hPos_law hNeg_law
    hf_nonneg hfPos_nonneg hfNeg_nonneg hf_meas hfPos_meas hfNeg_meas hY_pos_int hY_neg_int,
    ← integral_iswdCoordEstimator_eq_wd c f fPos fNeg Y i hsupp]
  exact (integral_comp_eq_integral_mul_prodDensity (aemeasurable_pi_iff.mpr hX) hX_law
    hf_nonneg hf_meas hiswd_meas).symm

/-- **Equation (14) — Summed WD = ISWD in Expectation** (`main.tex`, Section 3.2,
lines 475–494):
$\mathbb{E}_P\bigl[\sum_{i=1}^N c_i (Y(X_1, \dots, X_i^+, \dots, X_N) -
Y(X_1, \dots, X_i^-, \dots, X_N))\bigr] =
\mathbb{E}_P\bigl[\sum_{i=1}^N c_i Y(X)\bigl(\frac{f_i^+(X_i)}{f_i(X_i)} -
\frac{f_i^-(X_i)}{f_i(X_i)}\bigr)\bigr]$. -/
theorem integral_wdSumEstimator_eq_integral_iswdSumEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → ℝ) (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ)
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg : ∀ i, AEMeasurable (XNeg i) P)
    (hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x)))
    (hPos_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x)))
    (hNeg_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y) (hfPos_nonneg : ∀ j y, 0 ≤ fPos j y)
    (hfNeg_nonneg : ∀ j y, 0 ≤ fNeg j y) (hf_meas : ∀ j, Measurable (f j))
    (hfPos_meas : ∀ j, Measurable (fPos j)) (hfNeg_meas : ∀ j, Measurable (fNeg j))
    (hY_pos_int : ∀ i, Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fPos i)) x))))
    (hY_neg_int : ∀ i, Integrable Y
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (Function.update f i (fNeg i)) x))))
    (hiswd_int : ∀ i, Integrable (iswdCoordEstimator c f fPos fNeg Y i)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity f x))))
    (hsupp : ∀ i : Fin N, ∀ x : Fin N → ℝ,
      Y x * (fPos i (x i) - fNeg i (x i)) * prodDensityExcept f i x ≠ 0 → f i (x i) ≠ 0) :
    ∫ ω, wdSumEstimator c Y (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∫ ω, iswdSumEstimator c f fPos fNeg Y (fun j ↦ X j ω) ∂P := by
  have hwd_int : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable
      (fun ω ↦ wdCoordEstimator c Y i (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω)) P :=
    fun i _ ↦ integrable_wdCoordEstimator c f fPos fNeg Y i hX (hXPos i) (hXNeg i)
      (hPos_law i) (hNeg_law i) (hY_pos_int i) (hY_neg_int i)
  have hiswd_comp_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ iswdCoordEstimator c f fPos fNeg Y i (fun j ↦ X j ω)) P := by
    intro i _
    have hmap : Integrable (iswdCoordEstimator c f fPos fNeg Y i) (P.map (fun ω j ↦ X j ω)) :=
      hX_law ▸ hiswd_int i
    exact (integrable_map_measure hmap.aestronglyMeasurable (aemeasurable_pi_iff.mpr hX)).mp hmap
  simp only [wdSumEstimator_apply, iswdSumEstimator_apply]
  rw [(integral_finset_sum_and_integrable Finset.univ hwd_int).1,
    (integral_finset_sum_and_integrable Finset.univ hiswd_comp_int).1]
  exact Finset.sum_congr rfl fun i _ ↦ integral_wdCoordEstimator_eq_integral_iswdCoordEstimator
    c f fPos fNeg Y i hX (hXPos i) (hXNeg i) hX_law (hPos_law i) (hNeg_law i)
    hf_nonneg (hfPos_nonneg i) (hfNeg_nonneg i) hf_meas (hfPos_meas i) (hfNeg_meas i)
    (hY_pos_int i) (hY_neg_int i) (hiswd_int i).aestronglyMeasurable (hsupp i)

/-- **Equations (10), (14), (15) — I.i.d. WD = ISWD in Expectation** (`main.tex`, Sections 2.1
and 3.2):
In the i.i.d. setting with common density $f$, positive/negative perturbation densities
$f^+, f^-$, and normalizing coefficient $c(\theta)$, the classical i.i.d. WD estimator and
single-run i.i.d. ISWD estimator have the exact same expectation under $P$. -/
theorem integral_wdIidEstimator_eq_integral_iswdIidEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (cθ : ℝ) (f fPos fNeg : ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ)
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg : ∀ i, AEMeasurable (XNeg i) P)
    (hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (fun _ ↦ f) x)))
    (hPos_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (prodDensity (Function.update (fun _ ↦ f) i fPos) x)))
    (hNeg_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (prodDensity (Function.update (fun _ ↦ f) i fNeg) x)))
    (hf_nonneg : ∀ y, 0 ≤ f y) (hfPos_nonneg : ∀ y, 0 ≤ fPos y) (hfNeg_nonneg : ∀ y, 0 ≤ fNeg y)
    (hf_meas : Measurable f) (hfPos_meas : Measurable fPos) (hfNeg_meas : Measurable fNeg)
    (hY_pos_int : ∀ i, Integrable Y
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (prodDensity (Function.update (fun _ ↦ f) i fPos) x))))
    (hY_neg_int : ∀ i, Integrable Y
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (prodDensity (Function.update (fun _ ↦ f) i fNeg) x))))
    (hiswd_int : ∀ i, Integrable
      (iswdCoordEstimator (fun _ ↦ cθ) (fun _ ↦ f) (fun _ ↦ fPos) (fun _ ↦ fNeg) Y i)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (fun _ ↦ f) x))))
    (hsupp : ∀ i : Fin N, ∀ x : Fin N → ℝ,
      Y x * (fPos (x i) - fNeg (x i)) * prodDensityExcept (fun _ ↦ f) i x ≠ 0 → f (x i) ≠ 0) :
    ∫ ω, wdIidEstimator cθ Y (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∫ ω, iswdIidEstimator cθ f fPos fNeg Y (fun j ↦ X j ω) ∂P := by
  simp only [wdIidEstimator_eq_wdSumEstimator, iswdIidEstimator_eq_iswdSumEstimator]
  exact integral_wdSumEstimator_eq_integral_iswdSumEstimator (fun _ ↦ cθ) (fun _ ↦ f)
    (fun _ ↦ fPos) (fun _ ↦ fNeg) Y hX hXPos hXNeg hX_law hPos_law hNeg_law
    (fun _ ↦ hf_nonneg) (fun _ ↦ hfPos_nonneg) (fun _ ↦ hfNeg_nonneg)
    (fun _ ↦ hf_meas) (fun _ ↦ hfPos_meas) (fun _ ↦ hfNeg_meas)
    hY_pos_int hY_neg_int hiswd_int hsupp

/-- **Unbiasedness of Classical Single-Coordinate WD Estimator** (Equations (6)–(7), `main.tex`,
Section 2.1, lines 212–259):
The expectation of `wdCoordEstimator` under $P$ equals the partial derivative
$\frac{\partial}{\partial \theta_i} \int Y(x) \prod_{j=1}^N f_j(x_j; \theta_j)\,dx$. -/
theorem hasDerivAt_integral_wdCoordEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (f fPos fNeg : Fin N → ℝ → ℝ → ℝ) (c : Fin N → ℝ → ℝ)
    (Θ : Fin N → ℝ) (i : Fin N) {S : Set ℝ} {ε : ℝ} {bound : (Fin N → ℝ) → ℝ}
    (hwd : HasWeakDensityDeriv (f i) (fPos i) (fNeg i) (c i) S (Θ i))
    (Y : (Fin N → ℝ) → ℝ) {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : AEMeasurable (XPos i) P)
    (hXNeg : AEMeasurable (XNeg i) P)
    (hPos_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x)))
    (hNeg_law : P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y (Θ j)) (hf_meas : ∀ j, Measurable (fun y ↦ f j y (Θ j)))
    (hY_pos_int : Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x))))
    (hY_neg_int : Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x))))
    (hε : 0 < ε)
    (h_meas : ∀ t ∈ Metric.ball (Θ i) ε, AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun j y ↦ f j y (Θ j)) x))
    (hbound_int : Integrable bound)
    (hderiv : ∀ x : Fin N → ℝ, x i ∉ S → ∀ t ∈ Metric.ball (Θ i) ε,
      ∃ d, HasDerivAt
        (fun s ↦ Y x * prodDensity
          (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y s)) x) d t ∧
        ‖d‖ ≤ bound x) :
    HasDerivAt
      (fun t ↦ ∫ x, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x)
      (∫ ω, wdCoordEstimator (fun j ↦ c j (Θ j)) Y i
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P)
      (Θ i) := by
  have hd_meas := (integrable_scaled_sub_prodDensity i (c i (Θ i)) hf_nonneg
    hwd.pos_nonneg hwd.neg_nonneg hf_meas hwd.pos_measurable hwd.neg_measurable
    hY_pos_int hY_neg_int).aestronglyMeasurable
  rw [integral_wdCoordEstimator_eq (fun j ↦ c j (Θ j))
    (fun j y ↦ f j y (Θ j)) (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y i
    hX hXPos hXNeg hPos_law hNeg_law hf_nonneg hwd.pos_nonneg hwd.neg_nonneg
    hf_meas hwd.pos_measurable hwd.neg_measurable hY_pos_int hY_neg_int]
  exact hasDerivAt_integral_prodDensity_coord f fPos fNeg c Θ i hwd Y hε
    h_meas h_int hd_meas hbound_int hderiv

/-- **Unbiasedness of Classical I.i.d. WD Estimator** (Equations (9)–(10), `main.tex`,
Section 2.1, lines 263–287):
In the i.i.d. setting with common density $f(\cdot; \theta)$, the expectation of
`wdIidEstimator` under $P$ equals
$\frac{d}{d\theta} \int Y(x) \prod_{j=1}^N f(x_j; \theta)\,dx$. -/
theorem hasDerivAt_integral_wdIidEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (f fPos fNeg : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (θ : ℝ) {S : Set ℝ} {ε : ℝ} {bound : (Fin N → ℝ) → ℝ}
    (hwd : HasWeakDensityDeriv f fPos fNeg c S θ) (Y : (Fin N → ℝ) → ℝ)
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg : ∀ i, AEMeasurable (XNeg i) P)
    (hPos_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ)) x)))
    (hNeg_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x)))
    (hf_nonneg : ∀ y, 0 ≤ f y θ) (hf_meas : Measurable (fun y ↦ f y θ))
    (hY_pos_int : ∀ i, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ)) x))))
    (hY_neg_int : ∀ i, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x))))
    (hε : 0 < ε)
    (h_meas : ∀ t ∈ Metric.ball θ ε, AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y t) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y θ) x))
    (hbound_int : Integrable bound)
    (hderiv : ∀ x : Fin N → ℝ, (∀ i : Fin N, x i ∉ S) → ∀ t ∈ Metric.ball θ ε,
      ∃ d, HasDerivAt (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) d t ∧
        ‖d‖ ≤ bound x) :
    HasDerivAt
      (fun t ↦ ∫ x, Y x * prodDensity (fun _ y ↦ f y t) x)
      (∫ ω, wdIidEstimator (c θ) Y (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P)
      θ := by
  have hcompl : ∀ᵐ x : Fin N → ℝ ∂volume, ∀ i : Fin N, x i ∉ S := by
    have hnull : volume {x : Fin N → ℝ | ¬ ∀ i : Fin N, x i ∉ S} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_iUnion_null fun i ↦ volume_eval_mem_eq_zero i hwd.null_except)
      push Not at hx; rcases hx with ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    exact ae_iff.mpr (by simpa using hnull)
  let g_i : Fin N → (Fin N → ℝ) → ℝ := fun i x ↦ c θ * (Y x *
    (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ)) x -
     prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x))
  have hg_int : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (g_i i) volume := fun i _ ↦
    integrable_scaled_sub_prodDensity i (c θ) (fun _ ↦ hf_nonneg)
      hwd.pos_nonneg hwd.neg_nonneg (fun _ ↦ hf_meas) hwd.pos_measurable hwd.neg_measurable
      (hY_pos_int i) (hY_neg_int i)
  have hae_θ_hasDeriv : ∀ᵐ x : Fin N → ℝ ∂volume,
      HasDerivAt (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) (∑ i : Fin N, g_i i x) θ := by
    filter_upwards [hcompl] with x hx
    have hd := (hasDerivAt_finset_prod_real univ
      (fun i _ ↦ hwd.hasDerivAt_density (x i) (hx i))).const_mul (Y x)
    convert hd using 1
    · rfl
    · rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      dsimp only [g_i]
      rw [prodDensity_update_eq (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ) x,
        prodDensity_update_eq (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ) x]
      simp only [prodDensityExcept_apply]; ring
  have hae_θ_eq : (fun x ↦ deriv (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) θ) =ᵐ[volume]
      fun x ↦ ∑ i : Fin N, g_i i x := hae_θ_hasDeriv.mono fun _ hx ↦ hx.deriv
  have hae_bound : ∀ᵐ x : Fin N → ℝ ∂volume, ∀ t ∈ Metric.ball θ ε,
      ‖deriv (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) t‖ ≤ bound x := by
    filter_upwards [hcompl] with x hx t ht
    obtain ⟨d, hd, hdb⟩ := hderiv x hx t ht; rwa [hd.deriv]
  have hae_deriv : ∀ᵐ x : Fin N → ℝ ∂volume, ∀ t ∈ Metric.ball θ ε,
      HasDerivAt (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x)
        (deriv (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) t) t := by
    filter_upwards [hcompl] with x hx t ht
    obtain ⟨d, hd, _⟩ := hderiv x hx t ht; rwa [hd.deriv]
  have hsum_g := integral_finset_sum_and_integrable Finset.univ hg_int
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds θ hε) (Filter.eventually_of_mem (Metric.ball_mem_nhds θ hε) h_meas)
    h_int (hsum_g.2.aestronglyMeasurable.congr hae_θ_eq.symm)
    hae_bound hbound_int hae_deriv
  rw [integral_congr_ae hae_θ_eq, hsum_g.1] at hparam
  have hwd_sum_eq :
      ∫ ω, wdIidEstimator (c θ) Y (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∑ i : Fin N, ∫ x : Fin N → ℝ, g_i i x := by
    simp only [wdIidEstimator_eq_wdSumEstimator, wdSumEstimator_apply]
    rw [(integral_finset_sum_and_integrable Finset.univ fun i _ ↦
      integrable_wdCoordEstimator (fun _ ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i hX (hXPos i) (hXNeg i)
        (hPos_law i) (hNeg_law i) (hY_pos_int i) (hY_neg_int i)).1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [g_i, integral_const_mul] using integral_wdCoordEstimator_eq (fun _ ↦ c θ)
      (fun _ y ↦ f y θ) (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i hX (hXPos i) (hXNeg i)
      (hPos_law i) (hNeg_law i) (fun _ ↦ hf_nonneg) hwd.pos_nonneg hwd.neg_nonneg
      (fun _ ↦ hf_meas) hwd.pos_measurable hwd.neg_measurable (hY_pos_int i) (hY_neg_int i)
  rw [hwd_sum_eq]; exact hparam.2

/-- **Summed Coordinatewise Derivatives = Expectation of Classical Multi-Parameter WD Estimator**
(Equation (8), `main.tex`, Section 2.1): under coordinatewise weak-derivative hypotheses for each
$i \in \{1, \dots, N\}$, the sum of partial derivatives equals the expectation of
`wdSumEstimator`. -/
theorem sum_deriv_eq_integral_wdSumEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (f fPos fNeg : Fin N → ℝ → ℝ → ℝ) (c : Fin N → ℝ → ℝ)
    (Θ : Fin N → ℝ) {S : Fin N → Set ℝ} {ε : Fin N → ℝ} {bound : Fin N → (Fin N → ℝ) → ℝ}
    (hwd : ∀ i : Fin N, HasWeakDensityDeriv (f i) (fPos i) (fNeg i) (c i) (S i) (Θ i))
    (Y : (Fin N → ℝ) → ℝ) {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg : ∀ i, AEMeasurable (XNeg i) P)
    (hPos_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x)))
    (hNeg_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y (Θ j)) (hf_meas : ∀ j, Measurable (fun y ↦ f j y (Θ j)))
    (hY_pos_int : ∀ i, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x))))
    (hY_neg_int : ∀ i, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x))))
    (hε : ∀ i, 0 < ε i)
    (h_meas : ∀ i, ∀ t ∈ Metric.ball (Θ i) (ε i), AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun j y ↦ f j y (Θ j)) x))
    (hbound_int : ∀ i, Integrable (bound i))
    (hderiv : ∀ i, ∀ x : Fin N → ℝ, x i ∉ S i → ∀ t ∈ Metric.ball (Θ i) (ε i),
      ∃ d, HasDerivAt
        (fun s ↦ Y x * prodDensity
          (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y s)) x) d t ∧
        ‖d‖ ≤ bound i x) :
    ∑ i : Fin N, deriv (fun t ↦ ∫ x, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) (Θ i) =
      ∫ ω, wdSumEstimator (fun j ↦ c j (Θ j)) Y
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P := by
  simp only [wdSumEstimator_apply]
  rw [(integral_finset_sum_and_integrable Finset.univ fun i _ ↦
    integrable_wdCoordEstimator (fun j ↦ c j (Θ j)) (fun j y ↦ f j y (Θ j))
      (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y i
      hX (hXPos i) (hXNeg i) (hPos_law i) (hNeg_law i) (hY_pos_int i) (hY_neg_int i)).1]
  exact Finset.sum_congr rfl fun i _ ↦
    (hasDerivAt_integral_wdCoordEstimator f fPos fNeg c Θ i (hwd i) Y hX (hXPos i) (hXNeg i)
      (hPos_law i) (hNeg_law i) hf_nonneg hf_meas (hY_pos_int i) (hY_neg_int i)
      (hε i) (h_meas i) h_int (hbound_int i) (hderiv i)).deriv

/-- **Summed Coordinatewise Derivatives = Expectation of Multi-Parameter ISWD Estimator**
(Equations (8) and (14), `main.tex`, Sections 2.1 and 3.2): under coordinatewise weak-derivative
and support hypotheses for each $i \in \{1, \dots, N\}$, the sum of partial derivatives equals
$\mathbb{E}_P[\mathrm{iswdSumEstimator}]$. -/
theorem sum_deriv_eq_integral_iswdSumEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (f fPos fNeg : Fin N → ℝ → ℝ → ℝ) (c : Fin N → ℝ → ℝ)
    (Θ : Fin N → ℝ) {S : Fin N → Set ℝ} {ε : Fin N → ℝ} {bound : Fin N → (Fin N → ℝ) → ℝ}
    (hwd : ∀ i : Fin N, HasWeakDensityDeriv (f i) (fPos i) (fNeg i) (c i) (S i) (Θ i))
    (Y : (Fin N → ℝ) → ℝ) {X XPos XNeg : Fin N → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hXPos : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg : ∀ i, AEMeasurable (XNeg i) P)
    (hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (fun j y ↦ f j y (Θ j)) x)))
    (hPos_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x)))
    (hNeg_law : ∀ i, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x)))
    (hf_nonneg : ∀ j y, 0 ≤ f j y (Θ j)) (hf_meas : ∀ j, Measurable (fun y ↦ f j y (Θ j)))
    (hY_pos_int : ∀ i, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fPos i y (Θ i))) x))))
    (hY_neg_int : ∀ i, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ fNeg i y (Θ i))) x))))
    (hiswd_int : ∀ i, Integrable
      (iswdCoordEstimator (fun j ↦ c j (Θ j)) (fun j y ↦ f j y (Θ j))
        (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y i)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (fun j y ↦ f j y (Θ j)) x))))
    (hsupp : ∀ i : Fin N, ∀ x : Fin N → ℝ,
      Y x * (fPos i (x i) (Θ i) - fNeg i (x i) (Θ i)) *
        prodDensityExcept (fun j y ↦ f j y (Θ j)) i x ≠ 0 → f i (x i) (Θ i) ≠ 0)
    (hε : ∀ i, 0 < ε i)
    (h_meas : ∀ i, ∀ t ∈ Metric.ball (Θ i) (ε i), AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) volume)
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity (fun j y ↦ f j y (Θ j)) x))
    (hbound_int : ∀ i, Integrable (bound i))
    (hderiv : ∀ i, ∀ x : Fin N → ℝ, x i ∉ S i → ∀ t ∈ Metric.ball (Θ i) (ε i),
      ∃ d, HasDerivAt
        (fun s ↦ Y x * prodDensity
          (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y s)) x) d t ∧
        ‖d‖ ≤ bound i x) :
    ∑ i : Fin N, deriv (fun t ↦ ∫ x, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) i (fun y ↦ f i y t)) x) (Θ i) =
      ∫ ω, iswdSumEstimator (fun j ↦ c j (Θ j)) (fun j y ↦ f j y (Θ j))
        (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y (fun j ↦ X j ω) ∂P := by
  rw [sum_deriv_eq_integral_wdSumEstimator f fPos fNeg c Θ hwd Y hX hXPos hXNeg
    hPos_law hNeg_law hf_nonneg hf_meas hY_pos_int hY_neg_int hε h_meas h_int hbound_int hderiv]
  exact integral_wdSumEstimator_eq_integral_iswdSumEstimator (fun j ↦ c j (Θ j))
    (fun j y ↦ f j y (Θ j)) (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y
    hX hXPos hXNeg hX_law hPos_law hNeg_law hf_nonneg (fun i ↦ (hwd i).pos_nonneg)
    (fun i ↦ (hwd i).neg_nonneg) hf_meas (fun i ↦ (hwd i).pos_measurable)
    (fun i ↦ (hwd i).neg_measurable) hY_pos_int hY_neg_int hiswd_int hsupp

end ExpectationAndEquivalence

end Papers.arxiv_2209_13184
