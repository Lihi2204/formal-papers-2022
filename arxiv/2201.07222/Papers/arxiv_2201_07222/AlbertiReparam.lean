module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.AlbertiExample
public import Papers.arxiv_2201_07222.LavrentievGap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Alberti's Example: Theorem 3.2 Assumptions, One-Endpoint Avoidance, and Explicit Reparametrization

This module formalizes Parts b)–d) of Example 5.1 (`\label{ex:alberti}`) from Section 5 of Carlo
Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals with
state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* Part b): `isFactoredLagrangianOn_albertiLag`, `hasConditionSOn_albertiLag`,
  `hasStructurePropsOn_albertiLag`, `hasConditionDOn_albertiLag_velDistLike`,
  `not_tendstoTopAtDomBoundary_albertiLag_velDistLike`,
  `not_tendstoTopAtDomBoundary_albertiLag_any` (and `Strict` counterparts).
* Part c): `noLavrentievGapAt_albertiLag_oneEndpoint`, `noLavrentievGapAt_albertiLag_rightEndpoint`,
  `noLavrentievPhenomenon_albertiLag_oneEndpoint`,
  `noLavrentievPhenomenon_albertiLag_rightEndpoint`,
  `not_bddOn_nhds_albertiLag` (and `Strict` counterparts).
* Part d): `albertiSwitch`, `albertiPhi`, `albertiTau`, `albertiPsiInv`, `albertiReparam`,
  `albertiPhi_albertiPsiInv`, `albertiPsiInv_albertiPhi`, `image_albertiPsiInv_Icc`,
  `albertiReparam_eq_piecewise`, `albertiReparam_zero`, `albertiReparam_one`,
  `lipschitzOnWith_albertiReparam`, `isLipschitzCurveOn_albertiReparam`,
  `albertiReparam_mem_rightEndpointTraj`, `factoredEnergy_albertiLag_albertiReparam`,
  `tendstoInW1pInterval_albertiReparam`, `albertiSwitch_albertiScalar`,
  `albertiPhi_switch_albertiScalar`, `albertiTau_albertiScalar`,
  `albertiReparam_zero_albertiScalar_pos`.

## Source correspondence

* Section 5, Example 5.1, Part b) (`Lavrentiev_1DIM_CONVEX2.tex`, lines 1485–1487):
  `isFactoredLagrangianOn_albertiLag`, `hasConditionSOn_albertiLag`,
  `hasStructurePropsOn_albertiLag`, `hasConditionDOn_albertiLag_velDistLike`,
  `not_tendstoTopAtDomBoundary_albertiLag_velDistLike`,
  `not_tendstoTopAtDomBoundary_albertiLag_any` (and `Strict` counterparts).
* Section 5, Example 5.1, Part c) (`Lavrentiev_1DIM_CONVEX2.tex`, lines 1488–1489):
  `noLavrentievGapAt_albertiLag_oneEndpoint`, `noLavrentievGapAt_albertiLag_rightEndpoint`,
  `noLavrentievPhenomenon_albertiLag_oneEndpoint`,
  `noLavrentievPhenomenon_albertiLag_rightEndpoint`,
  `not_bddOn_nhds_albertiLag` (and `Strict` counterparts).
* Section 5, Example 5.1, Part d) (`\label{fig:approx}`, `Lavrentiev_1DIM_CONVEX2.tex`,
  lines 1490–1520): `albertiSwitch`, `albertiPhi`, `albertiTau`, `albertiPsiInv`,
  `albertiReparam`, `albertiPhi_albertiPsiInv`, `albertiPsiInv_albertiPhi`,
  `image_albertiPsiInv_Icc`, `albertiReparam_eq_piecewise`, `albertiReparam_zero`,
  `albertiReparam_one`, `lipschitzOnWith_albertiReparam`, `isLipschitzCurveOn_albertiReparam`,
  `albertiReparam_mem_rightEndpointTraj`, `factoredEnergy_albertiLag_albertiReparam`,
  `tendstoInW1pInterval_albertiReparam`, `albertiSwitch_albertiScalar`,
  `albertiPhi_switch_albertiScalar`, `albertiTau_albertiScalar`,
  `albertiReparam_zero_albertiScalar_pos`.

## Formalization notes

* In Part b), the parenthetical refers to `(B'_{y,Λ})` with `0 < λ ≤ y'(0)`, whereas `(B'_{y,Λ})`
  requires `λ > ‖y'‖₁ / (T - t) = 1`; the intended `0 < ν₀ ≤ y'(0)` choice is `(B^w_{y,Λ})`,
  while both `(B^w_{y,Λ})` and `(B'_{y,Λ})` hold trivially because `Λ ≡ 0` on its effective domain.
* In Part d), the paper writes `\varphi_\nu([0, 1]) = [\tau_\nu, 1]`, which is a misprint for
  `\psi_\nu([0, 1]) = [\tau_\nu, 1]` (`image_albertiPsiInv_Icc`), as `\varphi_\nu(0) ≤ 0`.
  Moreover, `ν` must be large enough so that `φ_ν(t_ν) > 0` (guaranteed for every profile by
  `1 ≤ ν`; this fails for `y(s) = 1 - √(1 - s)` when `1 / 2 < ν ≤ 1 / √2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Local Fin 1 Euclidean Helpers -/

private def singleFin1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))

private lemma singleFin1CLM_apply (x : ℝ) : singleFin1CLM x = EuclideanSpace.single 0 x := by
  ext i; fin_cases i; simp [singleFin1CLM]

private def coordFin1CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ)

private lemma single_fin1_coord0 (x : ℝ) : (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by simp

private lemma norm_single_fin1 (x : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) x‖ = |x| := by simp

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [show v = EuclideanSpace.single 0 (v 0) by ext i; fin_cases i; simp]; simp

private lemma deriv_coord0 (z : ℝ → EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    deriv (fun t ↦ z t 0) s = deriv z s 0 := by
  by_cases hz : DifferentiableAt ℝ z s
  · exact (coordFin1CLM.hasFDerivAt.comp_hasDerivAt s hz.hasDerivAt).deriv
  · have hu : ¬ DifferentiableAt ℝ (fun t ↦ z t 0) s := fun h ↦ by
      have heq : singleFin1CLM ∘ (fun t ↦ z t 0) = z := by
        ext t i; fin_cases i; simp [singleFin1CLM_apply]
      exact hz (heq ▸ singleFin1CLM.differentiableAt.comp s h)
    simp [deriv_zero_of_not_differentiableAt hz, deriv_zero_of_not_differentiableAt hu]

private lemma deriv_albertiTraj_of_lt_one {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {s : ℝ}
    (hs : s ∈ Ico 0 1) : deriv (albertiTraj y) s = EuclideanSpace.single 0 (deriv y s) := by
  rw [albertiTraj_def, ← singleFin1CLM_apply]
  simpa [Function.comp_def, singleFin1CLM_apply] using
    (singleFin1CLM.hasFDerivAt.comp_hasDerivAt s (hy.differentiableAt hs).hasDerivAt).deriv

/-! ### 1. Part b) — Verification of Theorem 3.2 Assumptions and Failure of `(L_{y,Λ})` -/

section TheoremAssumptionsAndBoundary

private lemma isClosed_albertiLag_dom {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    IsClosed {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      (p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)) ∨ p.1 0 = 1} := by
  have hclosed :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_albertiLag hy 0)) 0
  have heq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        albertiLag y (0, p.1, p.2)) ⁻¹' Iic 0 =
      {p | (p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)) ∨ p.1 0 = 1} := by
    ext p; simp only [mem_preimage, mem_Iic, albertiLag_apply, mem_ofPred_eq]
    split_ifs with h
    · exact iff_of_true zero_le h
    · exact iff_of_false (fun hle ↦ ENNReal.zero_ne_top (top_unique hle)) h
  rwa [heq] at hclosed

private lemma isFactoredLagrangianOn_zero_top_dom
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    {D : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hD_meas : MeasurableSet D) (hfin : ∀ ω, Λ ω < ⊤ ↔ ω.2 ∈ D)
    (hzero : ∀ ω, ω.2 ∈ D → Λ ω = 0) :
    IsFactoredLagrangianOn 0 1 Λ albertiPsi := by
  classical
  rw [isFactoredLagrangianOn_iff]
  have hΛ : Λ = fun ω ↦ if ω.2 ∈ D then (0 : ℝ≥0∞) else ⊤ := by
    ext ω; split_ifs with h
    · exact hzero ω h
    · exact top_unique (not_lt.mp ((hfin ω).not.mpr h))
  have hmeas : Measurable Λ :=
    hΛ ▸ Measurable.ite (hD_meas.preimage measurable_snd) measurable_const measurable_const
  exact ⟨hmeas, albertiPsi_def ▸ measurable_const,
    fun s₁ _ s₂ _ z v ↦ (hfin (s₁, z, v)).trans (hfin (s₂, z, v)).symm⟩

/-- For any Alberti profile `y`, `(albertiLag y, albertiPsi)` satisfies the Basic Assumptions
`IsFactoredLagrangianOn 0 1`. -/
theorem isFactoredLagrangianOn_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    IsFactoredLagrangianOn 0 1 (albertiLag y) albertiPsi :=
  isFactoredLagrangianOn_zero_top_dom (isClosed_albertiLag_dom hy).measurableSet
    (fun ω ↦ by
      rw [albertiLag_apply]; split_ifs with h
      · exact iff_of_true ENNReal.zero_lt_top h
      · exact iff_of_false (not_lt.mpr le_top) h)
    (fun ω h ↦ by rw [albertiLag_apply]; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim)

/-- For any Alberti profile `y`, `(albertiLagStrict y, albertiPsi)` satisfies the Basic Assumptions
`IsFactoredLagrangianOn 0 1`. -/
theorem isFactoredLagrangianOn_albertiLagStrict {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    IsFactoredLagrangianOn 0 1 (albertiLagStrict y) albertiPsi := by
  have hlt1 : IsOpen {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | p.1 0 < 1} :=
    isOpen_Iio.preimage (coordFin1CLM.continuous.comp continuous_fst)
  have heq : {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)} =
      {p | (p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)) ∨ p.1 0 = 1} ∩
        {p | p.1 0 < 1} := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun hp ↦ ⟨Or.inl hp, hp.1.2⟩, fun ⟨hp, h⟩ ↦ hp.elim id fun e ↦ (h.ne e).elim⟩
  refine isFactoredLagrangianOn_zero_top_dom
    (heq ▸ (isClosed_albertiLag_dom hy).measurableSet.inter hlt1.measurableSet)
    (fun ω ↦ by
      rw [albertiLagStrict_apply]; split_ifs with h
      · exact iff_of_true ENNReal.zero_lt_top h
      · exact iff_of_false (not_lt.mpr le_top) h)
    (fun ω h ↦ by rw [albertiLagStrict_apply]; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim)

/-- `albertiLag y` is autonomous and therefore satisfies Condition (S) (`HasConditionSOn 1 0 1`). -/
theorem hasConditionSOn_albertiLag (y : ℝ → ℝ) : HasConditionSOn 1 0 1 (albertiLag y) :=
  hasConditionSOn_of_autonomous (Λ₀ := fun p ↦ albertiLag y (0, p.1, p.2))
    fun _ _ _ ↦ by simp [albertiLag_apply]

/-- `albertiLagStrict y` is autonomous and therefore satisfies Condition (S)
(`HasConditionSOn 1 0 1`). -/
theorem hasConditionSOn_albertiLagStrict (y : ℝ → ℝ) :
    HasConditionSOn 1 0 1 (albertiLagStrict y) :=
  hasConditionSOn_of_autonomous (Λ₀ := fun p ↦ albertiLagStrict y (0, p.1, p.2))
    fun _ _ _ ↦ by simp [albertiLagStrict_apply]

private lemma isRadiallyConvexVelOn_of_convexOn_vel {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hconv : ∀ s z, ConvexOn ℝ≥0 univ (fun v ↦ Λ (s, z, v))) :
    IsRadiallyConvexVelOn t T Λ := by
  rw [isRadiallyConvexVelOn_iff]
  refine Filter.Eventually.of_forall fun s z v r₁ _ r₂ _ a ha b hb hab ↦ ?_
  let a' : ℝ≥0 := Real.toNNReal a; let b' : ℝ≥0 := Real.toNNReal b
  have ha' : (a' : ℝ) = a := Real.coe_toNNReal a ha
  have hb' : (b' : ℝ) = b := Real.coe_toNNReal b hb
  have hineq := (hconv s z).2 (mem_univ (r₁ • v)) (mem_univ (r₂ • v)) a'.coe_nonneg
    b'.coe_nonneg (NNReal.coe_inj.mp (by simpa [ha', hb'] using hab))
  have hvec : a' • (r₁ • v) + b' • (r₂ • v) = (a * r₁ + b * r₂) • v := by
    simp [NNReal.smul_def, ha', hb', smul_smul, add_smul]
  have hrhs : a' • Λ (s, z, r₁ • v) + b' • Λ (s, z, r₂ • v) =
      ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v) := by
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]; rfl
  simpa [hvec, hrhs] using hineq

/-- `albertiLag y` satisfies the Structure Assumptions `HasStructurePropsOn 0 1`. -/
theorem hasStructurePropsOn_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    HasStructurePropsOn 0 1 (albertiLag y) := by
  rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff]
  refine ⟨fun s _ z v r hv hr0 hr1 ↦ ?_,
    isRadiallyConvexVelOn_of_convexOn_vel (convexOn_vel_albertiLag y)⟩
  rw [albertiLag_apply] at hv ⊢
  split_ifs at hv with hdom
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ?_).elim]; · exact ENNReal.zero_lt_top
    refine hdom.imp (fun ⟨hz, hvle⟩ ↦ ⟨hz, ?_⟩) id
    rw [PiLp.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hvle hr0.le).trans
      ((mul_le_mul_of_nonneg_right hr1 (hy.albertiSlope_pos hz).le).trans_eq (one_mul _))
  · exact (lt_irrefl ⊤ hv).elim

/-- `albertiLagStrict y` satisfies the Structure Assumptions `HasStructurePropsOn 0 1`. -/
theorem hasStructurePropsOn_albertiLagStrict {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    HasStructurePropsOn 0 1 (albertiLagStrict y) := by
  rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff]
  refine ⟨fun s _ z v r hv hr0 hr1 ↦ ?_,
    isRadiallyConvexVelOn_of_convexOn_vel (convexOn_vel_albertiLagStrict y)⟩
  rw [albertiLagStrict_apply] at hv ⊢
  split_ifs at hv with hdom
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ?_).elim]; · exact ENNReal.zero_lt_top
    refine ⟨hdom.1, ?_⟩; rw [PiLp.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hdom.2 hr0.le).trans
      ((mul_le_mul_of_nonneg_right hr1 (hy.albertiSlope_pos hdom.1).le).trans_eq (one_mul _))
  · exact (lt_irrefl ⊤ hv).elim

private lemma pos_velDistLike_of_ico {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (hcompl_gt : ∀ s z w, z 0 ∈ Ico 0 1 → Λ (s, z, w) = ⊤ → albertiSlope y (z 0) < w 0)
    {s : ℝ} {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ∈ Ico 0 1) :
    0 < setDistLike velDistLike (s, z, 0) (ambientDomCompl 0 1 Λ) := by
  refine (ENNReal.ofReal_pos.mpr (hy.albertiSlope_pos hz)).trans_le ?_
  rw [setDistLike_apply]; refine le_sInf fun x ⟨⟨s', z', w⟩, hcompl, hdx⟩ ↦ ?_; rw [← hdx]
  by_cases hsame : s = s' ∧ z = z'
  · rcases hsame with ⟨rfl, rfl⟩
    rw [velDistLike_apply]; simp only [and_self, ↓reduceIte, sub_zero, norm_fin1_eq_abs]
    have hlt := hcompl_gt s z w hz (mem_ambientDomCompl_iff.mp hcompl).2
    exact ENNReal.ofReal_le_ofReal (hlt.le.trans (le_abs_self (w 0)))
  · simp [velDistLike_apply, hsame]

/-- `albertiLag y` satisfies compatibility Condition (D) with respect to `velDistLike` on
`[0, 1]`. -/
theorem hasConditionDOn_albertiLag_velDistLike {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    HasConditionDOn 0 1 (albertiLag y) velDistLike := by
  refine hasConditionDOn_velDistLike_fin1_of_zero
    (hasStructurePropsOn_iff.mp (hasStructurePropsOn_albertiLag hy)).1 fun s z hdom ↦ ?_
  have hfin := (mem_effectiveDom_iff.mp hdom).2; simp only [albertiLag_apply] at hfin
  split_ifs at hfin with hor
  · rcases hor with ⟨hz, -⟩ | hz1
    · refine pos_velDistLike_of_ico hy (fun s' z' w hz' htop ↦ ?_) hz
      rw [albertiLag_apply] at htop; by_contra! hw
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨hz', hw⟩)).elim] at htop
      exact ENNReal.zero_ne_top htop
    · have htop : setDistLike velDistLike (s, z, 0) (ambientDomCompl 0 1 (albertiLag y)) = ⊤ := by
        rw [setDistLike_apply, sInf_eq_top]; rintro x ⟨⟨s', z', w⟩, hcompl, rfl⟩
        have hne : ¬ (s = s' ∧ z = z') := by
          rintro ⟨rfl, rfl⟩; have htw := (mem_ambientDomCompl_iff.mp hcompl).2
          rw [albertiLag_apply, ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inr hz1)).elim] at htw
          exact ENNReal.zero_ne_top htw
        simp [velDistLike_apply, hne]
      rw [htop]; exact ENNReal.zero_lt_top
  · exact (lt_irrefl ⊤ hfin).elim

/-- `albertiLagStrict y` satisfies compatibility Condition (D) with respect to `velDistLike` on
`[0, 1]`. -/
theorem hasConditionDOn_albertiLagStrict_velDistLike {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    HasConditionDOn 0 1 (albertiLagStrict y) velDistLike := by
  refine hasConditionDOn_velDistLike_fin1_of_zero
    (hasStructurePropsOn_iff.mp (hasStructurePropsOn_albertiLagStrict hy)).1 fun s z hdom ↦ ?_
  have hfin := (mem_effectiveDom_iff.mp hdom).2; simp only [albertiLagStrict_apply] at hfin
  split_ifs at hfin with hcond
  · refine pos_velDistLike_of_ico hy (fun s' z' w hz' htop ↦ ?_) hcond.1
    rw [albertiLagStrict_apply] at htop; by_contra! hw
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hz', hw⟩).elim] at htop
    exact ENNReal.zero_ne_top htop
  · exact (lt_irrefl ⊤ hfin).elim

private lemma not_tendstoTopAtDomBoundary_alberti_velDistLike {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (hfin_zero : ∀ v : EuclideanSpace ℝ (Fin 1), v 0 ≤ albertiSlope y 0 → Λ (0, 0, v) = 0)
    (htop_zero : ∀ w : EuclideanSpace ℝ (Fin 1), albertiSlope y 0 < w 0 → Λ (0, 0, w) = ⊤) :
    ¬ TendstoTopAtDomBoundary 0 1 Λ velDistLike (Icc 0 1 ×ˢ (albertiTraj y '' Icc 0 1)) := by
  rw [tendstoTopAtDomBoundary_iff]; intro hlim
  obtain ⟨ρ, hρ, hbound⟩ := hlim 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hρ)
  have h2k : 2 / ((k : ℝ) + 1) < ρ := by rw [div_eq_mul_one_div]; linarith
  let v := EuclideanSpace.single (0 : Fin 1) (albertiSlope y 0 - 1 / ((k : ℝ) + 1))
  let w := EuclideanSpace.single (0 : Fin 1) (albertiSlope y 0 + 1 / ((k : ℝ) + 1))
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hv0 : Λ (0, 0, v) = 0 := hfin_zero v (by simp only [v, single_fin1_coord0]; linarith)
  have hw_top : Λ (0, 0, w) = ⊤ := htop_zero w (by simp only [w, single_fin1_coord0]; linarith)
  have hdist_le : setDistLike velDistLike (0, (0 : EuclideanSpace ℝ (Fin 1)), v)
      (ambientDomCompl 0 1 Λ) ≤ ENNReal.ofReal ρ := by
    rw [setDistLike_apply]
    refine (sInf_le (mem_image_of_mem _
      (mem_ambientDomCompl_iff.mpr ⟨left_mem_Icc.mpr zero_le_one, hw_top⟩))).trans ?_
    rw [velDistLike_apply]; simp only [and_self, ↓reduceIte]
    rw [show w - v = EuclideanSpace.single 0 (2 / ((k : ℝ) + 1)) by
      ext i; fin_cases i; simp [w, v]; ring, norm_single_fin1, abs_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2k.le
  have hge := hbound 0 0 v (mem_effectiveDom_iff.mpr ⟨left_mem_Icc.mpr zero_le_one,
      hv0 ▸ ENNReal.zero_lt_top⟩) hdist_le
    ⟨left_mem_Icc.mpr zero_le_one, ⟨0, left_mem_Icc.mpr zero_le_one, hy.albertiTraj_zero⟩⟩
  rw [hv0, ENNReal.ofReal_one] at hge; simp at hge

/-- For any Alberti profile `y`, `albertiLag y` fails `(L_{y,Λ})` with respect to `velDistLike`. -/
theorem not_tendstoTopAtDomBoundary_albertiLag_velDistLike {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ¬ TendstoTopAtDomBoundary 0 1 (albertiLag y) velDistLike
        (Icc 0 1 ×ˢ (albertiTraj y '' Icc 0 1)) :=
  not_tendstoTopAtDomBoundary_alberti_velDistLike hy
    (fun v hv ↦ by
      rw [albertiLag_apply]
      exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨⟨le_rfl, zero_lt_one⟩, hv⟩)).elim)
    (fun w hw ↦ by
      rw [albertiLag_apply]; refine ite_eq_right_iff.mpr fun h ↦ ?_
      rcases h with ⟨-, hle⟩ | h1
      · exact (hw.not_ge hle).elim
      · simp at h1)

/-- For any Alberti profile `y`, `albertiLag y` fails `(L_{y,Λ})` with respect to EVERY
distance-like function `d` on `[0, 1]`. -/
theorem not_tendstoTopAtDomBoundary_albertiLag_any {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {d : (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞}
    (hd : IsDistanceLikeOn 0 1 d) :
    ¬ TendstoTopAtDomBoundary 0 1 (albertiLag y) d
        (Icc 0 1 ×ˢ (albertiTraj y '' Icc 0 1)) :=
  fun hlim ↦ not_tendstoTopAtDomBoundary_albertiLag_velDistLike hy (hlim.to_velDistLike hd)

/-- For any Alberti profile `y`, `albertiLagStrict y` fails `(L_{y,Λ})` with respect to
`velDistLike`. -/
theorem not_tendstoTopAtDomBoundary_albertiLagStrict_velDistLike {y : ℝ → ℝ}
    (hy : IsAlbertiProfile y) :
    ¬ TendstoTopAtDomBoundary 0 1 (albertiLagStrict y) velDistLike
        (Icc 0 1 ×ˢ (albertiTraj y '' Icc 0 1)) :=
  not_tendstoTopAtDomBoundary_alberti_velDistLike hy
    (fun v hv ↦ by
      rw [albertiLagStrict_apply]
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨⟨le_rfl, zero_lt_one⟩, hv⟩).elim)
    (fun w hw ↦ by
      rw [albertiLagStrict_apply]
      exact ite_eq_right_iff.mpr fun h ↦ (hw.not_ge h.2).elim)

/-- For any Alberti profile `y`, `albertiLagStrict y` fails `(L_{y,Λ})` with respect to EVERY
distance-like function `d` on `[0, 1]`. -/
theorem not_tendstoTopAtDomBoundary_albertiLagStrict_any {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {d : (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞}
    (hd : IsDistanceLikeOn 0 1 d) :
    ¬ TendstoTopAtDomBoundary 0 1 (albertiLagStrict y) d
        (Icc 0 1 ×ˢ (albertiTraj y '' Icc 0 1)) :=
  fun hlim ↦ not_tendstoTopAtDomBoundary_albertiLagStrict_velDistLike hy (hlim.to_velDistLike hd)

end TheoremAssumptionsAndBoundary

/-! ### 2. Part c) — One-Endpoint Avoidance and Failure of `[CM5]` `(B_{y,Λ})` -/

section OneEndpointAvoidance

private lemma lintegral_lt_top_of_energy_zero
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hF : factoredEnergy 0 1 Λ albertiPsi y = 0) :
    (∫⁻ s in Icc (0 : ℝ) 1, Λ (s, y s, deriv y s)) < ⊤ := by
  have heq : (∫⁻ s in Icc (0 : ℝ) 1, Λ (s, y s, deriv y s)) =
      factoredEnergy 0 1 Λ albertiPsi y := by
    rw [factoredEnergy_apply]
    exact setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ by simp [albertiPsi_apply]
  rw [heq, hF]; exact ENNReal.zero_lt_top

private lemma noLavrentievGapAt_alberti_one {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (hB : IsFactoredLagrangianOn 0 1 Λ albertiPsi) (hS : HasConditionSOn 1 0 1 Λ)
    (hSt : HasStructurePropsOn 0 1 Λ) (h0t : ∀ ω, Λ ω = 0 ∨ Λ ω = ⊤)
    (hF : factoredEnergy 0 1 Λ albertiPsi (albertiTraj y) = 0) :
    NoLavrentievGapAt 1 0 1 Λ albertiPsi (oneEndpointTraj 1 0 1 0 univ) (albertiTraj y) :=
  noLavrentievGapAt_oneEndpointTraj zero_le_one le_rfl hB hS hSt
    (mem_oneEndpointTraj_iff.mpr ⟨hy.memW1pInterval, hy.albertiTraj_zero, subset_univ _⟩)
    (lintegral_lt_top_of_energy_zero hF) ⟨1, zero_le_one, fun _ _ _ _ ↦ by simp⟩
    (fun _ _ ↦ by simp only [albertiPsi_apply]; exact continuousOn_const)
    ⟨1, zero_lt_one, 0, le_rfl, fun s _ z _ v _ _ ↦ by
      rcases h0t (s, z, v) with h | h <;> simp [h]⟩

private lemma noLavrentievGapAt_alberti_right {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (hB : IsFactoredLagrangianOn 0 1 Λ albertiPsi) (hS : HasConditionSOn 1 0 1 Λ)
    (hSt : HasStructurePropsOn 0 1 Λ) (h0t : ∀ ω, Λ ω = 0 ∨ Λ ω = ⊤)
    (hF : factoredEnergy 0 1 Λ albertiPsi (albertiTraj y) = 0) :
    NoLavrentievGapAt 1 0 1 Λ albertiPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) (albertiTraj y) :=
  noLavrentievGapAt_rightEndpointTraj zero_le_one le_rfl hB hS hSt
    (mem_rightEndpointTraj_iff.mpr ⟨hy.memW1pInterval, hy.albertiTraj_one, subset_univ _⟩)
    (lintegral_lt_top_of_energy_zero hF) ⟨1, zero_le_one, fun _ _ _ _ ↦ by simp⟩
    (fun _ _ ↦ by simp only [albertiPsi_apply]; exact continuousOn_const)
    ⟨1, zero_lt_one, 0, le_rfl, fun s _ z _ v _ _ ↦ by
      rcases h0t (s, z, v) with h | h <;> simp [h]⟩

/-- Non-occurrence of the Lavrentiev gap at `albertiTraj y` for `albertiLag y` with initial-
endpoint constraint `z(0) = 0`. -/
theorem noLavrentievGapAt_albertiLag_oneEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievGapAt 1 0 1 (albertiLag y) albertiPsi (oneEndpointTraj 1 0 1 0 univ)
      (albertiTraj y) :=
  noLavrentievGapAt_alberti_one hy (isFactoredLagrangianOn_albertiLag hy)
    (hasConditionSOn_albertiLag y) (hasStructurePropsOn_albertiLag hy)
    (fun _ ↦ by rw [albertiLag_apply]; split_ifs <;> simp)
    (factoredEnergy_albertiLag_albertiTraj hy)

/-- Non-occurrence of the Lavrentiev gap at `albertiTraj y` for `albertiLagStrict y` with initial-
endpoint constraint `z(0) = 0`. -/
theorem noLavrentievGapAt_albertiLagStrict_oneEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievGapAt 1 0 1 (albertiLagStrict y) albertiPsi (oneEndpointTraj 1 0 1 0 univ)
      (albertiTraj y) :=
  noLavrentievGapAt_alberti_one hy (isFactoredLagrangianOn_albertiLagStrict hy)
    (hasConditionSOn_albertiLagStrict y) (hasStructurePropsOn_albertiLagStrict hy)
    (fun _ ↦ by rw [albertiLagStrict_apply]; split_ifs <;> simp)
    (factoredEnergy_albertiLagStrict_albertiTraj hy)

/-- Non-occurrence of the Lavrentiev gap at `albertiTraj y` for `albertiLag y` with terminal-
endpoint constraint `z(1) = e₀`. -/
theorem noLavrentievGapAt_albertiLag_rightEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievGapAt 1 0 1 (albertiLag y) albertiPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) (albertiTraj y) :=
  noLavrentievGapAt_alberti_right hy (isFactoredLagrangianOn_albertiLag hy)
    (hasConditionSOn_albertiLag y) (hasStructurePropsOn_albertiLag hy)
    (fun _ ↦ by rw [albertiLag_apply]; split_ifs <;> simp)
    (factoredEnergy_albertiLag_albertiTraj hy)

/-- Non-occurrence of the Lavrentiev gap at `albertiTraj y` for `albertiLagStrict y` with terminal-
endpoint constraint `z(1) = e₀`. -/
theorem noLavrentievGapAt_albertiLagStrict_rightEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievGapAt 1 0 1 (albertiLagStrict y) albertiPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) (albertiTraj y) :=
  noLavrentievGapAt_alberti_right hy (isFactoredLagrangianOn_albertiLagStrict hy)
    (hasConditionSOn_albertiLagStrict y) (hasStructurePropsOn_albertiLagStrict hy)
    (fun _ ↦ by rw [albertiLagStrict_apply]; split_ifs <;> simp)
    (factoredEnergy_albertiLagStrict_albertiTraj hy)

private lemma noLavrentievPhenomenon_of_zero_energy_gap
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin 1))} {y : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hyW : MemW1pInterval 1 0 1 y) (hyΓ : y ∈ Γ)
    (hF0 : factoredEnergy 0 1 Λ Ψ y = 0) (hgap : NoLavrentievGapAt 1 0 1 Λ Ψ Γ y) :
    NoLavrentievPhenomenon 1 0 1 Λ Ψ Γ := by
  rw [noLavrentievPhenomenon_iff]
  have hW_zero : sInf (factoredEnergy 0 1 Λ Ψ '' {z | MemW1pInterval 1 0 1 z ∧ z ∈ Γ}) = 0 :=
    le_antisymm (hF0 ▸ sInf_le (mem_image_of_mem _ ⟨hyW, hyΓ⟩)) zero_le
  have hLip_zero :
      sInf (factoredEnergy 0 1 Λ Ψ '' {z | IsLipschitzCurveOn 0 1 z ∧ z ∈ Γ}) = 0 := by
    obtain ⟨ySeq, hseq, hlimsup, -⟩ := noLavrentievGapAt_iff.mp hgap
    rw [hF0] at hlimsup
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    have hlt : Filter.limsup (fun h ↦ factoredEnergy 0 1 Λ Ψ (ySeq h)) atTop < ε :=
      hlimsup.trans_lt (ENNReal.coe_pos.mpr hε)
    obtain ⟨h, hh⟩ := (Filter.eventually_lt_of_limsup_lt hlt).exists
    exact ((sInf_le (mem_image_of_mem _ (hseq h))).trans hh.le).trans (by simp)
  rw [hW_zero, hLip_zero]

/-- **Example 5.1, Part c)** (initial constraint, `albertiLag`): no Lavrentiev phenomenon occurs
for `oneEndpointTraj 1 0 1 0 univ`. -/
theorem noLavrentievPhenomenon_albertiLag_oneEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievPhenomenon 1 0 1 (albertiLag y) albertiPsi (oneEndpointTraj 1 0 1 0 univ) :=
  noLavrentievPhenomenon_of_zero_energy_gap hy.memW1pInterval
    (mem_oneEndpointTraj_iff.mpr ⟨hy.memW1pInterval, hy.albertiTraj_zero, subset_univ _⟩)
    (factoredEnergy_albertiLag_albertiTraj hy) (noLavrentievGapAt_albertiLag_oneEndpoint hy)

/-- **Example 5.1, Part c)** (initial constraint, `albertiLagStrict`): no Lavrentiev phenomenon
occurs for `oneEndpointTraj 1 0 1 0 univ`. -/
theorem noLavrentievPhenomenon_albertiLagStrict_oneEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievPhenomenon 1 0 1 (albertiLagStrict y) albertiPsi
      (oneEndpointTraj 1 0 1 0 univ) :=
  noLavrentievPhenomenon_of_zero_energy_gap hy.memW1pInterval
    (mem_oneEndpointTraj_iff.mpr ⟨hy.memW1pInterval, hy.albertiTraj_zero, subset_univ _⟩)
    (factoredEnergy_albertiLagStrict_albertiTraj hy)
    (noLavrentievGapAt_albertiLagStrict_oneEndpoint hy)

/-- **Example 5.1, Part c)** (terminal constraint, `albertiLag`): no Lavrentiev phenomenon occurs
for `rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ`. -/
theorem noLavrentievPhenomenon_albertiLag_rightEndpoint {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    NoLavrentievPhenomenon 1 0 1 (albertiLag y) albertiPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) :=
  noLavrentievPhenomenon_of_zero_energy_gap hy.memW1pInterval
    (mem_rightEndpointTraj_iff.mpr ⟨hy.memW1pInterval, hy.albertiTraj_one, subset_univ _⟩)
    (factoredEnergy_albertiLag_albertiTraj hy) (noLavrentievGapAt_albertiLag_rightEndpoint hy)

/-- **Example 5.1, Part c)** (terminal constraint, `albertiLagStrict`): no Lavrentiev phenomenon
occurs for `rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ`. -/
theorem noLavrentievPhenomenon_albertiLagStrict_rightEndpoint {y : ℝ → ℝ}
    (hy : IsAlbertiProfile y) :
    NoLavrentievPhenomenon 1 0 1 (albertiLagStrict y) albertiPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) :=
  noLavrentievPhenomenon_of_zero_energy_gap hy.memW1pInterval
    (mem_rightEndpointTraj_iff.mpr ⟨hy.memW1pInterval, hy.albertiTraj_one, subset_univ _⟩)
    (factoredEnergy_albertiLagStrict_albertiTraj hy)
    (noLavrentievGapAt_albertiLagStrict_rightEndpoint hy)

/-- Failure of `[CM5]` Hypothesis `(B_{y,Λ})` for `albertiLag y`: every neighborhood of
`albertiTraj y 0 = 0` contains states `z` with `albertiLag y (0, z, 0) = ⊤`. -/
theorem not_bddOn_nhds_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : EuclideanSpace ℝ (Fin 1), ‖z - albertiTraj y 0‖ < δ ∧ albertiLag y (0, z, 0) = ⊤ := by
  refine ⟨EuclideanSpace.single 0 (-(δ / 2)),
    by rw [hy.albertiTraj_zero, sub_zero, norm_single_fin1, abs_neg, abs_of_pos (half_pos hδ)]
       linarith, ?_⟩
  rw [albertiLag_apply]; refine ite_eq_right_iff.mpr fun h ↦ ?_
  simp only [single_fin1_coord0] at h; rcases h with ⟨⟨h0, -⟩, -⟩ | heq1 <;> linarith

/-- Failure of `[CM5]` Hypothesis `(B_{y,Λ})` for `albertiLagStrict y`: every neighborhood of
`albertiTraj y 0 = 0` contains states `z` with `albertiLagStrict y (0, z, 0) = ⊤`. -/
theorem not_bddOn_nhds_albertiLagStrict {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : EuclideanSpace ℝ (Fin 1),
      ‖z - albertiTraj y 0‖ < δ ∧ albertiLagStrict y (0, z, 0) = ⊤ :=
  let ⟨z, hz, htop⟩ := not_bddOn_nhds_albertiLag hy hδ
  ⟨z, hz, top_unique (htop ▸ albertiLag_le_albertiLagStrict y _)⟩

end OneEndpointAvoidance

/-! ### 3. Part d) — Constructive Terminal-Endpoint Reparametrization `y_ν` -/

section ConstructiveReparametrization

/-- The threshold time `t_ν ∈ (0, 1)` where `deriv y t_ν = ν`. -/
noncomputable def albertiSwitch (y : ℝ → ℝ) (ν : ℝ) : ℝ := Function.invFunOn (deriv y) (Ico 0 1) ν

theorem albertiSwitch_def (y : ℝ → ℝ) :
    albertiSwitch y = fun ν ↦ Function.invFunOn (deriv y) (Ico 0 1) ν := by rfl

@[simp, grind =]
theorem albertiSwitch_apply (y : ℝ → ℝ) (ν : ℝ) :
    albertiSwitch y ν = Function.invFunOn (deriv y) (Ico 0 1) ν := by rfl

/-- Constructive terminal-anchored time reparametrization `φ_ν` from Step ix′ of Theorem 3.2
applied to a strictly convex Alberti profile `y`. -/
noncomputable def albertiPhi (y : ℝ → ℝ) (ν τ : ℝ) : ℝ :=
  if albertiSwitch y ν ≤ τ then 1 + (y τ - 1) / ν
  else (1 + (y (albertiSwitch y ν) - 1) / ν) + τ - albertiSwitch y ν

theorem albertiPhi_def (y : ℝ → ℝ) :
    albertiPhi y = fun ν τ ↦ if albertiSwitch y ν ≤ τ then 1 + (y τ - 1) / ν
      else (1 + (y (albertiSwitch y ν) - 1) / ν) + τ - albertiSwitch y ν := by rfl

@[simp, grind =]
theorem albertiPhi_apply (y : ℝ → ℝ) (ν τ : ℝ) :
    albertiPhi y ν τ = if albertiSwitch y ν ≤ τ then 1 + (y τ - 1) / ν
      else (1 + (y (albertiSwitch y ν) - 1) / ν) + τ - albertiSwitch y ν := by rfl

/-- Initial preimage time `τ_ν = t_ν - φ_ν(t_ν)` where `φ_ν(τ_ν) = 0`. -/
noncomputable def albertiTau (y : ℝ → ℝ) (ν : ℝ) : ℝ :=
  albertiSwitch y ν - albertiPhi y ν (albertiSwitch y ν)

theorem albertiTau_def (y : ℝ → ℝ) :
    albertiTau y = fun ν ↦ albertiSwitch y ν - albertiPhi y ν (albertiSwitch y ν) := by rfl

@[simp, grind =]
theorem albertiTau_apply (y : ℝ → ℝ) (ν : ℝ) :
    albertiTau y ν = albertiSwitch y ν - albertiPhi y ν (albertiSwitch y ν) := by rfl

/-- Restricted inverse `ψ_ν` of `φ_ν` on `[0, 1]`. -/
noncomputable def albertiPsiInv (y : ℝ → ℝ) (ν s : ℝ) : ℝ :=
  if albertiPhi y ν (albertiSwitch y ν) ≤ s then Function.invFunOn y (Icc 0 1) (1 - (1 - s) * ν)
  else s + albertiTau y ν

theorem albertiPsiInv_def (y : ℝ → ℝ) :
    albertiPsiInv y = fun ν s ↦ if albertiPhi y ν (albertiSwitch y ν) ≤ s then
      Function.invFunOn y (Icc 0 1) (1 - (1 - s) * ν) else s + albertiTau y ν := by rfl

@[simp, grind =]
theorem albertiPsiInv_apply (y : ℝ → ℝ) (ν s : ℝ) :
    albertiPsiInv y ν s = if albertiPhi y ν (albertiSwitch y ν) ≤ s then
      Function.invFunOn y (Icc 0 1) (1 - (1 - s) * ν) else s + albertiTau y ν := by rfl

/-- Constructive `ν`-Lipschitz terminal-constrained approximating curve `y_ν = y ∘ ψ_ν`. -/
noncomputable def albertiReparam (y : ℝ → ℝ) (ν s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  albertiTraj y (albertiPsiInv y ν s)

theorem albertiReparam_def (y : ℝ → ℝ) :
    albertiReparam y = fun ν s ↦ albertiTraj y (albertiPsiInv y ν s) := by rfl

@[simp, grind =]
theorem albertiReparam_apply (y : ℝ → ℝ) (ν s : ℝ) :
    albertiReparam y ν s = albertiTraj y (albertiPsiInv y ν s) := by rfl

private lemma exists_deriv_eq_of_gt_deriv_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) : ν ∈ deriv y '' Ico 0 1 := by
  have hev : ∀ᶠ b in 𝓝[<] (1 : ℝ), ν + 1 ≤ deriv y b :=
    (isAlbertiProfile_iff.mp hy).2.2.2.2.2.eventually_ge_atTop (ν + 1)
  obtain ⟨b, hb_big, hb_ioo⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc hb_ioo.1.le
    (hy.continuousOn_deriv.mono (Icc_subset_Ico_right hb_ioo.2)) ⟨hν.le, by linarith⟩
  exact ⟨t, ⟨ht_icc.1, ht_icc.2.trans_lt hb_ioo.2⟩, ht_eq⟩

/-- For `ν > y'(0)`, `albertiSwitch y ν` attains `deriv y (albertiSwitch y ν) = ν`. -/
theorem deriv_albertiSwitch_eq {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) : deriv y (albertiSwitch y ν) = ν := by
  rw [albertiSwitch_apply]; exact Function.invFunOn_eq (exists_deriv_eq_of_gt_deriv_zero hy hν)

/-- For `ν > y'(0)`, `albertiSwitch y ν` lies in the open interval `(0, 1)`. -/
theorem albertiSwitch_mem_Ioo {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) : albertiSwitch y ν ∈ Ioo 0 1 := by
  have hmem : albertiSwitch y ν ∈ Ico (0 : ℝ) 1 := by
    rw [albertiSwitch_apply]; exact Function.invFunOn_mem (exists_deriv_eq_of_gt_deriv_zero hy hν)
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, hmem.2⟩
  have hd := deriv_albertiSwitch_eq hy hν; rw [← h0] at hd; exact hν.ne hd

/-- Uniqueness of `albertiSwitch y ν` when `deriv y` is strictly increasing on `[0, 1)`. -/
theorem albertiSwitch_eq_of_eq {y : ℝ → ℝ} (hinc : StrictMonoOn (deriv y) (Ico 0 1))
    {ν t : ℝ} (ht : t ∈ Ico 0 1) (hdt : deriv y t = ν) : albertiSwitch y ν = t := by
  rw [albertiSwitch_apply, ← hdt]; exact hinc.injOn.leftInvOn_invFunOn ht

/-- Evaluation `φ_ν(t_ν) = 1 + (y(t_ν) - 1) / ν`. -/
theorem albertiPhi_switch (y : ℝ → ℝ) (ν : ℝ) :
    albertiPhi y ν (albertiSwitch y ν) = 1 + (y (albertiSwitch y ν) - 1) / ν := by
  rw [albertiPhi_apply, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]

/-- Terminal value `φ_ν(1) = 1`. -/
theorem albertiPhi_one {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {ν : ℝ} (hν : deriv y 0 < ν) :
    albertiPhi y ν 1 = 1 := by
  have ht := albertiSwitch_mem_Ioo hy hν
  rw [albertiPhi_apply, ite_eq_left_iff.mpr fun h ↦ (h ht.2.le).elim,
    (isAlbertiProfile_iff.mp hy).2.2.2.1, sub_self, zero_div, add_zero]

/-- For `ν > y'(0)` and `ν ≥ 1`, the switch time `φ_ν(t_ν)` lies in `(0, 1)`. -/
theorem albertiPhi_switch_mem_Ioo {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    albertiPhi y ν (albertiSwitch y ν) ∈ Ioo 0 1 := by
  have ht := albertiSwitch_mem_Ioo hy hν
  have hyt_pos : 0 < y (albertiSwitch y ν) := (isAlbertiProfile_iff.mp hy).2.2.1 ▸
    hy.strictMonoOn (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1
  have hyt_lt1 : y (albertiSwitch y ν) < 1 := (isAlbertiProfile_iff.mp hy).2.2.2.1 ▸
    hy.strictMonoOn (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2
  rw [albertiPhi_switch]
  have hdiv_le := div_le_self (sub_pos.mpr hyt_lt1).le hν1
  exact ⟨by linarith [show 1 + (y (albertiSwitch y ν) - 1) / ν =
      1 - (1 - y (albertiSwitch y ν)) / ν by ring],
    by linarith [div_neg_of_neg_of_pos (sub_neg.mpr hyt_lt1) (by linarith : 0 < ν)]⟩

/-- Nonpositivity `φ_ν(0) ≤ 0`. -/
theorem albertiPhi_zero_le_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) :
    albertiPhi y ν 0 ≤ 0 := by
  have ht := albertiSwitch_mem_Ioo hy hν
  have hν_pos : 0 < ν :=
    ((isAlbertiProfile_iff.mp hy).2.2.2.2.1 0 (left_mem_Ico.mpr zero_lt_one)).trans hν
  have hac_sub : AbsolutelyContinuousOnInterval y (albertiSwitch y ν) 1 :=
    (isAlbertiProfile_iff.mp hy).1.mono (by
      rw [uIcc_of_le ht.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.1.le le_rfl)
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht.2.le
    (intervalIntegrable_const (c := ν))
    hac_sub.intervalIntegrable_deriv_of_finiteDimensional (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_iff.mpr (by simp : volume {τ : ℝ | ¬ τ ≠ 1} = 0)] with τ hτ1 hτ
      exact (deriv_albertiSwitch_eq hy hν).symm.trans_le (hinc.monotoneOn
        (Ioo_subset_Ico_self ht) ⟨ht.1.le.trans hτ.1, lt_of_le_of_ne hτ.2 hτ1⟩ hτ.1))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
    hac_sub.integral_deriv_eq_sub_of_finiteDimensional, (isAlbertiProfile_iff.mp hy).2.2.2.1]
    at hint_le
  have hdiv : 1 - albertiSwitch y ν ≤ (1 - y (albertiSwitch y ν)) / ν :=
    (le_div_iff₀ hν_pos).mpr (by linarith)
  rw [albertiPhi_apply, ite_eq_right_iff.mpr fun h ↦ (ht.1.not_ge h).elim]
  linarith [show 1 + (y (albertiSwitch y ν) - 1) / ν = 1 - (1 - y (albertiSwitch y ν)) / ν by ring]

/-- For `ν > y'(0)` and `ν ≥ 1`, `τ_ν = albertiTau y ν` belongs to `[0, 1)`. -/
theorem albertiTau_mem_Ico {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    albertiTau y ν ∈ Ico 0 1 := by
  have ht := albertiSwitch_mem_Ioo hy hν; have h0 := albertiPhi_zero_le_zero hy hinc hν
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  rw [albertiPhi_apply, ite_eq_right_iff.mpr fun h ↦ (ht.1.not_ge h).elim] at h0
  rw [albertiTau_apply, albertiPhi_switch]
  exact ⟨by linarith, by linarith [albertiPhi_switch y ν ▸ hs₀.1, ht.2]⟩

/-- Vanishing `φ_ν(τ_ν) = 0`. -/
theorem albertiPhi_tau_eq_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    albertiPhi y ν (albertiTau y ν) = 0 := by
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have hlt : albertiTau y ν < albertiSwitch y ν := by rw [albertiTau_apply]; linarith [hs₀.1]
  rw [albertiPhi_apply, ite_eq_right_iff.mpr fun h ↦ (hlt.not_ge h).elim, albertiTau_apply,
    albertiPhi_switch]; ring

private lemma sub_one_sub_mul_mem_Icc {y : ℝ → ℝ} {ν : ℝ} (hν1 : 1 ≤ ν) {s : ℝ}
    (hs_ge : albertiPhi y ν (albertiSwitch y ν) ≤ s) (hs_le1 : s ≤ 1) :
    1 - (1 - s) * ν ∈ Icc (y (albertiSwitch y ν)) 1 := by
  have hν_pos : 0 < ν := by linarith
  rw [albertiPhi_switch] at hs_ge
  have hmul : (1 - s) * ν ≤ 1 - y (albertiSwitch y ν) := (le_div_iff₀ hν_pos).mp (by
    linarith [show (y (albertiSwitch y ν) - 1) / ν = -((1 - y (albertiSwitch y ν)) / ν) by ring])
  exact ⟨by linarith, by linarith [mul_nonneg (sub_nonneg.mpr hs_le1) hν_pos.le]⟩

private lemma switch_le_invFunOn_sub {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) {s : ℝ}
    (hs_ge : albertiPhi y ν (albertiSwitch y ν) ≤ s) (hs_le1 : s ≤ 1) :
    1 - (1 - s) * ν ∈ Icc (0 : ℝ) 1 ∧
      albertiSwitch y ν ≤ Function.invFunOn y (Icc 0 1) (1 - (1 - s) * ν) := by
  have ht := albertiSwitch_mem_Ioo hy hν
  have hy_t : y (albertiSwitch y ν) ∈ Icc (0 : ℝ) 1 :=
    hy.image_Icc ▸ mem_image_of_mem y (Ioo_subset_Icc_self ht)
  have hz_sub := sub_one_sub_mul_mem_Icc hν1 hs_ge hs_le1
  have hz_icc : 1 - (1 - s) * ν ∈ Icc (0 : ℝ) 1 := ⟨hy_t.1.trans hz_sub.1, hz_sub.2⟩
  have hmono := hy.strictMonoOn_invFunOn.monotoneOn hy_t hz_icc hz_sub.1
  rw [hy.invOn_invFunOn.1 (Ioo_subset_Icc_self ht)] at hmono
  exact ⟨hz_icc, hmono⟩

/-- On `[0, 1]`, `φ_ν (ψ_ν s) = s`. -/
theorem albertiPhi_albertiPsiInv {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) {s : ℝ} (hs : s ∈ Icc 0 1) :
    albertiPhi y ν (albertiPsiInv y ν s) = s := by
  have hν_pos : 0 < ν := by linarith
  by_cases hs_ge : albertiPhi y ν (albertiSwitch y ν) ≤ s
  · obtain ⟨hz_icc, hinv_ge⟩ := switch_le_invFunOn_sub hy hν hν1 hs_ge hs.2
    rw [albertiPsiInv_apply, ite_eq_left_iff.mpr fun h ↦ (h hs_ge).elim,
      albertiPhi_apply, ite_eq_left_iff.mpr fun h ↦ (h hinv_ge).elim, hy.invOn_invFunOn.2 hz_icc]
    field_simp [hν_pos.ne']; ring
  · have htau_lt : s + albertiTau y ν < albertiSwitch y ν := by
      rw [albertiTau_apply]; linarith [not_le.mp hs_ge]
    rw [albertiPsiInv_apply, ite_eq_right_iff.mpr fun h ↦ (hs_ge h).elim, albertiPhi_apply,
      ite_eq_right_iff.mpr fun h ↦ (htau_lt.not_ge h).elim, albertiTau_apply, albertiPhi_switch]
    ring

/-- On `[τ_ν, 1]`, `ψ_ν (φ_ν τ) = τ`. -/
theorem albertiPsiInv_albertiPhi {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν)
    {τ : ℝ} (hτ : τ ∈ Icc (albertiTau y ν) 1) :
    albertiPsiInv y ν (albertiPhi y ν τ) = τ := by
  have ht := albertiSwitch_mem_Ioo hy hν; have htau := albertiTau_mem_Ico hy hinc hν hν1
  have hν_pos : 0 < ν := by linarith
  have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨htau.1.trans hτ.1, hτ.2⟩
  by_cases hge : albertiSwitch y ν ≤ τ
  · have hy_ge := hy.strictMonoOn.monotoneOn (Ioo_subset_Icc_self ht) hτ_icc hge
    have hphi_ge : albertiPhi y ν (albertiSwitch y ν) ≤ albertiPhi y ν τ := by
      rw [albertiPhi_switch, albertiPhi_apply, ite_eq_left_iff.mpr fun h ↦ (h hge).elim]
      linarith [div_le_div_of_nonneg_right (sub_le_sub_right hy_ge 1) hν_pos.le]
    rw [albertiPsiInv_apply, ite_eq_left_iff.mpr fun h ↦ (h hphi_ge).elim,
      albertiPhi_apply, ite_eq_left_iff.mpr fun h ↦ (h hge).elim,
      show 1 - (1 - (1 + (y τ - 1) / ν)) * ν = y τ by field_simp [hν_pos.ne']; ring,
      hy.invOn_invFunOn.1 hτ_icc]
  · have hphi_lt : albertiPhi y ν τ < albertiPhi y ν (albertiSwitch y ν) := by
      rw [albertiPhi_switch, albertiPhi_apply, ite_eq_right_iff.mpr fun h ↦ (hge h).elim]
      linarith [not_le.mp hge]
    rw [albertiPsiInv_apply, ite_eq_right_iff.mpr fun h ↦ (hphi_lt.not_ge h).elim,
      albertiPhi_apply, ite_eq_right_iff.mpr fun h ↦ (hge h).elim,
      albertiTau_apply, albertiPhi_switch]; ring

/-- Image identity `ψ_ν([0, 1]) = [τ_ν, 1]` (correcting the printed `\varphi_\nu([0, 1]) =
[\tau_\nu, 1]` on line 1507 of `Lavrentiev_1DIM_CONVEX2.tex`). -/
theorem image_albertiPsiInv_Icc {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    albertiPsiInv y ν '' Icc 0 1 = Icc (albertiTau y ν) 1 := by
  have ht := albertiSwitch_mem_Ioo hy hν; have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have htau := albertiTau_mem_Ico hy hinc hν hν1; have hν_pos : 0 < ν := by linarith
  ext τ; constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hs_ge : albertiPhi y ν (albertiSwitch y ν) ≤ s
    · obtain ⟨hz_icc, hinv_ge⟩ := switch_le_invFunOn_sub hy hν hν1 hs_ge hs.2
      rw [albertiPsiInv_apply, ite_eq_left_iff.mpr fun h ↦ (h hs_ge).elim]
      exact ⟨by rw [albertiTau_apply]; linarith [hs₀.1, hinv_ge], (hy.invFunOn_mem_Icc hz_icc).2⟩
    · rw [albertiPsiInv_apply, ite_eq_right_iff.mpr fun h ↦ (hs_ge h).elim]
      exact ⟨by linarith [hs.1], by rw [albertiTau_apply]; linarith [not_le.mp hs_ge, ht.2]⟩
  · intro hτ; refine ⟨albertiPhi y ν τ, ?_, albertiPsiInv_albertiPhi hy hinc hν hν1 hτ⟩
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨htau.1.trans hτ.1, hτ.2⟩
    by_cases hge : albertiSwitch y ν ≤ τ
    · have hy_ge := hy.strictMonoOn.monotoneOn (Ioo_subset_Icc_self ht) hτ_icc hge
      have hy_τ : y τ ∈ Icc (0 : ℝ) 1 := hy.image_Icc ▸ mem_image_of_mem y hτ_icc
      rw [albertiPhi_apply, ite_eq_left_iff.mpr fun h ↦ (h hge).elim]
      have hge0 : albertiPhi y ν (albertiSwitch y ν) ≤ 1 + (y τ - 1) / ν := by
        rw [albertiPhi_switch]
        linarith [div_le_div_of_nonneg_right (sub_le_sub_right hy_ge 1) hν_pos.le]
      exact ⟨hs₀.1.le.trans hge0,
        by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_τ.2) hν_pos.le]⟩
    · rw [albertiPhi_apply, ite_eq_right_iff.mpr fun h ↦ (hge h).elim]
      rw [albertiTau_apply, albertiPhi_switch] at hτ
      exact ⟨by linarith [hτ.1], by linarith [not_le.mp hge, albertiPhi_switch y ν ▸ hs₀.2]⟩

/-- Explicit piecewise formula for `albertiReparam y ν` on `[0, 1]`. -/
theorem albertiReparam_eq_piecewise {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) {s : ℝ} (hs : s ∈ Icc 0 1) :
    albertiReparam y ν s = EuclideanSpace.single 0
      (if albertiPhi y ν (albertiSwitch y ν) ≤ s then 1 + s * ν - ν
        else y (s + albertiTau y ν)) := by
  rw [albertiReparam_apply, albertiTraj_apply]; congr 1
  by_cases hs_ge : albertiPhi y ν (albertiSwitch y ν) ≤ s
  · obtain ⟨hz_icc, -⟩ := switch_le_invFunOn_sub hy hν hν1 hs_ge hs.2
    rw [albertiPsiInv_apply, ite_eq_left_iff.mpr fun h ↦ (h hs_ge).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hs_ge).elim, hy.invOn_invFunOn.2 hz_icc]; ring
  · rw [albertiPsiInv_apply, ite_eq_right_iff.mpr fun h ↦ (hs_ge h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hs_ge h).elim]

/-- Initial endpoint value `y_ν(0) = y(τ_ν) e₀`. -/
theorem albertiReparam_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    albertiReparam y ν 0 = EuclideanSpace.single 0 (y (albertiTau y ν)) := by
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  rw [albertiReparam_eq_piecewise hy hν hν1 (left_mem_Icc.mpr zero_le_one),
    ite_eq_right_iff.mpr fun h ↦ (hs₀.1.not_ge h).elim, zero_add]

/-- Terminal endpoint condition `y_ν(1) = e₀`. -/
theorem albertiReparam_one {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    albertiReparam y ν 1 = EuclideanSpace.single 0 1 := by
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  rw [albertiReparam_eq_piecewise hy hν hν1 (right_mem_Icc.mpr zero_le_one),
    ite_eq_left_iff.mpr fun h ↦ (h hs₀.2.le).elim]; ring_nf

private lemma abs_sub_le_of_ord {f : ℝ → ℝ} {S : Set ℝ} {ν : ℝ}
    (hord : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → |f b - f a| ≤ ν * (b - a))
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : |f a - f b| ≤ ν * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hord a ha b hb hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact hord b hb a ha hba

private lemma lipschitz_of_deriv_le_on_Icc {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν)
    {a b : ℝ} (ha : a ∈ Icc 0 (albertiSwitch y ν)) (hb : b ∈ Icc 0 (albertiSwitch y ν)) :
    |y a - y b| ≤ ν * |a - b| := by
  obtain ⟨ht1, ht2⟩ := albertiSwitch_mem_Ioo hy hν
  refine abs_sub_le_of_ord (f := y) (S := Icc 0 (albertiSwitch y ν))
    (fun u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ↦ ?_) ha hb
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hlt
      (hy.continuousOn.mono (Icc_subset_Icc hu1 (hv2.trans ht2.le)))
      fun c hc ↦ (hy.differentiableAt ⟨by linarith [hc.1], by linarith [hc.2]⟩).hasDerivAt
    have hc_ico : c ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hdc_pos := (isAlbertiProfile_iff.mp hy).2.2.2.2.1 c hc_ico
    have hdc_le : deriv y c ≤ ν :=
      deriv_albertiSwitch_eq hy hν ▸ hinc.monotoneOn hc_ico ⟨ht1.le, ht2⟩ (by linarith)
    rw [show y v - y u = deriv y c * (v - u) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
      abs_mul, abs_of_pos hdc_pos, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hdc_le (sub_pos.mpr hlt).le

/-- Every constructive reparametrization `albertiReparam y ν` is `ν`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_albertiReparam {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    LipschitzOnWith (Real.toNNReal ν) (albertiReparam y ν) (Icc 0 1) := by
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have htau := albertiTau_mem_Ico hy hinc hν hν1
  have hν_pos : 0 < ν := by linarith
  set s₀ : ℝ := albertiPhi y ν (albertiSwitch y ν); set τ₀ : ℝ := albertiTau y ν
  have hs₀τ : s₀ + τ₀ = albertiSwitch y ν := by dsimp [s₀, τ₀]; rw [albertiTau_apply]; ring
  let g : ℝ → ℝ := fun s ↦ if s₀ ≤ s then 1 + s * ν - ν else y (s + τ₀)
  have hg_le : ∀ s ∈ Icc (0 : ℝ) s₀, g s = y (s + τ₀) := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · rw [hs₀τ]; dsimp [g, s₀]
      rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, albertiPhi_switch]
      field_simp [hν_pos.ne']; ring
    · dsimp [g]; exact ite_eq_right_iff.mpr fun h ↦ (hlt.not_ge h).elim
  have hleft : ∀ a ∈ Icc (0 : ℝ) s₀, ∀ b ∈ Icc (0 : ℝ) s₀, a ≤ b →
      |g b - g a| ≤ ν * (b - a) := fun a ha b hb hab ↦ by
    rw [hg_le a ha, hg_le b hb]
    simpa [show b + τ₀ - (a + τ₀) = b - a by ring, abs_of_nonneg (sub_nonneg.mpr hab)] using
      lipschitz_of_deriv_le_on_Icc (a := b + τ₀) (b := a + τ₀) hy hinc hν
        ⟨by linarith [hb.1, htau.1], by linarith [hb.2, hs₀τ]⟩
        ⟨by linarith [ha.1, htau.1], by linarith [ha.2, hs₀τ]⟩
  have hright : ∀ a ∈ Icc s₀ (1 : ℝ), ∀ b ∈ Icc s₀ (1 : ℝ), a ≤ b →
      |g b - g a| ≤ ν * (b - a) := fun a ha b hb hab ↦ by
    have hga : g a = 1 + a * ν - ν := ite_eq_left_iff.mpr fun h ↦ (h ha.1).elim
    have hgb : g b = 1 + b * ν - ν := ite_eq_left_iff.mpr fun h ↦ (h hb.1).elim
    rw [hga, hgb, show (1 + b * ν - ν) - (1 + a * ν - ν) = ν * (b - a) by ring,
      abs_of_nonneg (mul_nonneg hν_pos.le (sub_nonneg.mpr hab))]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y' hy' ↦ ?_
  rw [Real.coe_toNNReal _ hν_pos.le, dist_eq_norm,
    albertiReparam_eq_piecewise hy hν hν1 hx, albertiReparam_eq_piecewise hy hν hν1 hy',
    ← singleFin1CLM_apply, ← singleFin1CLM_apply, ← singleFin1CLM.map_sub,
    singleFin1CLM_apply, norm_single_fin1, Real.dist_eq]
  change |g x - g y'| ≤ ν * |x - y'|
  refine abs_sub_le_of_ord (f := g) (S := Icc 0 1) (fun a ha b hb hab ↦ ?_) hx hy'
  rcases le_total b s₀ with hb_le | hb_ge
  · exact hleft a ⟨ha.1, hab.trans hb_le⟩ b ⟨hb.1, hb_le⟩ hab
  · rcases le_total s₀ a with ha_ge | ha_le
    · exact hright a ⟨ha_ge, ha.2⟩ b ⟨hb_ge, hb.2⟩ hab
    · calc |g b - g a| ≤ |g b - g s₀| + |g s₀ - g a| := abs_sub_le _ _ _
        _ ≤ ν * (b - s₀) + ν * (s₀ - a) := add_le_add
            (hright s₀ ⟨le_rfl, hs₀.2.le⟩ b ⟨hb_ge, hb.2⟩ hb_ge)
            (hleft a ⟨ha.1, ha_le⟩ s₀ ⟨hs₀.1.le, le_rfl⟩ ha_le)
        _ = ν * (b - a) := by ring

/-- Every constructive reparametrization `albertiReparam y ν` is a Lipschitz curve on `[0, 1]`. -/
theorem isLipschitzCurveOn_albertiReparam {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    IsLipschitzCurveOn 0 1 (albertiReparam y ν) :=
  isLipschitzCurveOn_iff.mpr ⟨_, lipschitzOnWith_albertiReparam hy hinc hν hν1⟩

/-- For `ν > y'(0)` and `ν ≥ 1`, `albertiReparam y ν` belongs to `rightEndpointTraj 1 0 1 e₀ S`
whenever `{w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Icc 0 1} ⊆ S`. -/
theorem albertiReparam_mem_rightEndpointTraj {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν)
    {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : {w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Icc 0 1} ⊆ S) :
    albertiReparam y ν ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) S := by
  rw [mem_rightEndpointTraj_iff]
  refine ⟨(isLipschitzCurveOn_albertiReparam hy hinc hν hν1).memW1pInterval zero_le_one,
    albertiReparam_one hy hν hν1, hS.trans' ?_⟩
  rw [show albertiReparam y ν = albertiTraj y ∘ albertiPsiInv y ν by rfl,
    Set.image_comp, image_albertiPsiInv_Icc hy hinc hν hν1]
  rintro _ ⟨τ, hτ, rfl⟩
  have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨(albertiTau_mem_Ico hy hinc hν hν1).1.trans hτ.1, hτ.2⟩
  simpa using (hy.image_Icc ▸ mem_image_of_mem y hτ_icc : y τ ∈ Icc (0 : ℝ) 1)

private lemma deriv_albertiReparam_of_lt {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν)
    {s : ℝ} (hs : s ∈ Ioo 0 (albertiPhi y ν (albertiSwitch y ν))) :
    deriv (albertiReparam y ν) s = EuclideanSpace.single 0 (deriv y (s + albertiTau y ν)) := by
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have htau := albertiTau_mem_Ico hy hinc hν hν1
  have hshift_ico : s + albertiTau y ν ∈ Ico (0 : ℝ) 1 := by
    have hsum : albertiPhi y ν (albertiSwitch y ν) + albertiTau y ν = albertiSwitch y ν := by
      rw [albertiTau_apply]; ring
    exact ⟨by linarith [hs.1, htau.1], by linarith [hs.2, (albertiSwitch_mem_Ioo hy hν).2]⟩
  have hcomp : HasDerivAt (fun r : ℝ ↦ y (r + albertiTau y ν))
      (deriv y (s + albertiTau y ν)) s := by
    simpa [Function.comp_def] using
      ((hy.differentiableAt hshift_ico).hasDerivAt).comp s
        ((hasDerivAt_id' s).add_const (albertiTau y ν))
  rw [← singleFin1CLM_apply]
  refine ((singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hcomp).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [albertiReparam_eq_piecewise hy hν hν1 ⟨hr.1.le, hr.2.le.trans hs₀.2.le⟩,
    ite_eq_right_iff.mpr fun h ↦ (hr.2.not_ge h).elim, Function.comp_apply, singleFin1CLM_apply]

private lemma deriv_albertiReparam_of_gt {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν)
    {s : ℝ} (hs : s ∈ Ioo (albertiPhi y ν (albertiSwitch y ν)) 1) :
    deriv (albertiReparam y ν) s = EuclideanSpace.single 0 ν := by
  have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have hlin : HasDerivAt (fun r : ℝ ↦ 1 + r * ν - ν) ν s := by
    simpa [one_mul] using (((hasDerivAt_id' s).mul_const ν).const_add (1 : ℝ)).sub_const ν
  rw [← singleFin1CLM_apply]
  refine ((singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hlin).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [albertiReparam_eq_piecewise hy hν hν1 ⟨hs₀.1.le.trans hr.1.le, hr.2.le⟩,
    ite_eq_left_iff.mpr fun h ↦ (h hr.1.le).elim, Function.comp_apply, singleFin1CLM_apply]

private lemma disjoint_Ioo_split (s₀ : ℝ) : Disjoint (Ioo 0 s₀) (Ioo s₀ 1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]

private lemma ae_Icc_eq_Ioo_union_Ioo {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_lt : s₀ < 1) :
    (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo 0 s₀ ∪ Ioo s₀ 1) := by
  have hsub : Ioo 0 s₀ ∪ Ioo s₀ 1 ⊆ Icc 0 1 := union_subset
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_lt.le))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀_pos.le le_rfl))
  have hdiff : Icc 0 1 \ (Ioo 0 s₀ ∪ Ioo s₀ 1) ⊆ {0, s₀, 1} := fun s ⟨⟨h0, h1⟩, hn⟩ ↦ by
    by_contra hne; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
    · exact hn (Or.inl ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), hlt⟩)
    · exact hn (Or.inr ⟨hgt, lt_of_le_of_ne h1 hne.2.2⟩)
  exact ae_eq_set.mpr ⟨measure_mono_null hdiff (Set.Countable.measure_zero (by simp) _),
    by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩

/-- Every constructive reparametrization `albertiReparam y ν` has zero energy under
`albertiLagStrict y`. -/
theorem factoredEnergy_albertiLagStrict_albertiReparam {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    factoredEnergy 0 1 (albertiLagStrict y) albertiPsi (albertiReparam y ν) = 0 := by
  have ht := albertiSwitch_mem_Ioo hy hν; have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have htau := albertiTau_mem_Ico hy hinc hν hν1; have hν_pos : 0 < ν := by linarith
  set s₀ : ℝ := albertiPhi y ν (albertiSwitch y ν)
  rw [factoredEnergy_apply, Measure.restrict_congr_set (ae_Icc_eq_Ioo_union_Ioo hs₀.1 hs₀.2),
    lintegral_union measurableSet_Ioo (disjoint_Ioo_split s₀)]
  have hzero1 : ∫⁻ s in Ioo (0 : ℝ) s₀,
      albertiLagStrict y (s, albertiReparam y ν s, deriv (albertiReparam y ν) s) *
        albertiPsi (s, albertiReparam y ν s) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans lintegral_zero
    have hsum : s₀ + albertiTau y ν = albertiSwitch y ν := by
      dsimp [s₀]; rw [albertiTau_apply]; ring
    have hshift : s + albertiTau y ν ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [hs.1, htau.1], by linarith [hs.2, ht.2]⟩
    have hy_ico := hy.image_Ico ▸ mem_image_of_mem y hshift
    rw [albertiReparam_eq_piecewise hy hν hν1 ⟨hs.1.le, hs.2.le.trans hs₀.2.le⟩,
      ite_eq_right_iff.mpr fun h ↦ (hs.2.not_ge h).elim,
      deriv_albertiReparam_of_lt hy hinc hν hν1 hs, albertiLagStrict_apply, albertiPsi_apply,
      mul_one, single_fin1_coord0, single_fin1_coord0,
      hy.albertiSlope_apply_eq (Ico_subset_Icc_self hshift)]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hy_ico, le_rfl⟩).elim
  have hzero2 : ∫⁻ s in Ioo s₀ 1,
      albertiLagStrict y (s, albertiReparam y ν s, deriv (albertiReparam y ν) s) *
        albertiPsi (s, albertiReparam y ν s) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans lintegral_zero
    have hy_mem : y (albertiSwitch y ν) ∈ Icc (0 : ℝ) 1 :=
      hy.image_Icc ▸ mem_image_of_mem y (Ioo_subset_Icc_self ht)
    have hval_gt : y (albertiSwitch y ν) < 1 + s * ν - ν := by
      have : 1 + s₀ * ν - ν = y (albertiSwitch y ν) := by
        dsimp [s₀]; rw [albertiPhi_switch]; field_simp [hν_pos.ne']; ring
      nlinarith [hs.1]
    have hval_ico : 1 + s * ν - ν ∈ Ico (0 : ℝ) 1 :=
      ⟨hy_mem.1.trans hval_gt.le, by nlinarith [hs.2]⟩
    have hinv_mem := hy.invFunOn_mem_Ico hval_ico
    have ht_lt_inv : albertiSwitch y ν < Function.invFunOn y (Icc 0 1) (1 + s * ν - ν) := by
      have hlt' := hy.strictMonoOn_invFunOn hy_mem (Ico_subset_Icc_self hval_ico) hval_gt
      rwa [hy.invOn_invFunOn.1 (Ioo_subset_Icc_self ht)] at hlt'
    have hnu_le : ν ≤ albertiSlope y (1 + s * ν - ν) := by
      rw [albertiSlope_apply]; conv_lhs => rw [← deriv_albertiSwitch_eq hy hν]
      exact hinc.monotoneOn (Ioo_subset_Ico_self ht) hinv_mem ht_lt_inv.le
    rw [albertiReparam_eq_piecewise hy hν hν1 ⟨hs₀.1.le.trans hs.1.le, hs.2.le⟩,
      ite_eq_left_iff.mpr fun h ↦ (h hs.1.le).elim,
      deriv_albertiReparam_of_gt hy hν hν1 hs, albertiLagStrict_apply, albertiPsi_apply,
      mul_one, single_fin1_coord0, single_fin1_coord0]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hval_ico, hnu_le⟩).elim
  rw [hzero1, hzero2, add_zero]

/-- Every constructive reparametrization `albertiReparam y ν` has zero energy under
`albertiLag y`. -/
theorem factoredEnergy_albertiLag_albertiReparam {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    factoredEnergy 0 1 (albertiLag y) albertiPsi (albertiReparam y ν) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← factoredEnergy_albertiLagStrict_albertiReparam hy hinc hν hν1,
    factoredEnergy_apply, factoredEnergy_apply]
  exact lintegral_mono fun _ ↦
    mul_le_mul_of_nonneg_right (albertiLag_le_albertiLagStrict y _) zero_le

private lemma tendsto_albertiSwitch_atTop {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1))
    {νSeq : ℕ → ℝ} (hν : ∀ k, deriv y 0 < νSeq k) (htop : Tendsto νSeq atTop atTop) :
    Tendsto (fun k ↦ albertiSwitch y (νSeq k)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set a : ℝ := max (1 / 2) (1 - ε / 2)
  have ha_ico : a ∈ Ico (0 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  filter_upwards [htop.eventually_gt_atTop (deriv y a)] with k hk
  have ht := albertiSwitch_mem_Ioo hy (hν k)
  have ha_lt_t : a < albertiSwitch y (νSeq k) := by
    by_contra! hle; have hd_le := hinc.monotoneOn (Ioo_subset_Ico_self ht) ha_ico hle
    rw [deriv_albertiSwitch_eq hy (hν k)] at hd_le; linarith
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
  linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

private lemma integral_deriv_sub_albertiReparam_le {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) {ν : ℝ} (hν : deriv y 0 < ν) (hν1 : 1 ≤ ν) :
    (∫ s in Icc (0 : ℝ) 1, ‖deriv (albertiReparam y ν) s - deriv (albertiTraj y) s‖) ≤
      2 - 2 * y (albertiPhi y ν (albertiSwitch y ν)) - y (albertiTau y ν) := by
  have ht := albertiSwitch_mem_Ioo hy hν; have hs₀ := albertiPhi_switch_mem_Ioo hy hν hν1
  have htau := albertiTau_mem_Ico hy hinc hν hν1
  have hlip := isLipschitzCurveOn_albertiReparam hy hinc hν hν1
  set s₀ : ℝ := albertiPhi y ν (albertiSwitch y ν); set τ₀ : ℝ := albertiTau y ν
  have hint_diff : IntegrableOn (fun s ↦ ‖deriv (albertiReparam y ν) s -
      deriv (albertiTraj y) s‖) (Icc 0 1) volume :=
    (((hlip.memW1pInterval (p := 1) zero_le_one).integrableOn_deriv le_rfl zero_le_one).sub
      (hy.memW1pInterval.integrableOn_deriv le_rfl zero_le_one)).norm
  rw [setIntegral_congr_set (ae_Icc_eq_Ioo_union_Ioo hs₀.1 hs₀.2),
    setIntegral_union (disjoint_Ioo_split s₀) measurableSet_Ioo
      (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀.2.le)))
      (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀.1.le le_rfl)))]
  have hleft_eq :
      (∫ s in Ioo (0 : ℝ) s₀, ‖deriv (albertiReparam y ν) s - deriv (albertiTraj y) s‖) =
        y (albertiSwitch y ν) - y τ₀ - y s₀ := by
    have hcongr :
        (∫ s in Ioo (0 : ℝ) s₀, ‖deriv (albertiReparam y ν) s - deriv (albertiTraj y) s‖) =
          ∫ s in Ioo (0 : ℝ) s₀, (deriv (fun r ↦ albertiReparam y ν r 0) s - deriv y s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsum : s₀ + τ₀ = albertiSwitch y ν := by dsimp [s₀, τ₀]; rw [albertiTau_apply]; ring
      rw [deriv_coord0, norm_fin1_eq_abs, PiLp.sub_apply,
        deriv_albertiReparam_of_lt hy hinc hν hν1 hs,
        deriv_albertiTraj_of_lt_one hy ⟨hs.1.le, hs.2.trans hs₀.2⟩,
        single_fin1_coord0, single_fin1_coord0]
      exact abs_of_nonneg (sub_nonneg.mpr (hinc.monotoneOn ⟨hs.1.le, hs.2.trans hs₀.2⟩
        ⟨by linarith [hs.1, htau.1], by linarith [hs.2, ht.2]⟩ (by linarith [htau.1])))
    have hac1 : AbsolutelyContinuousOnInterval (fun r ↦ albertiReparam y ν r 0) 0 s₀ :=
      (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal ν) fun a ha b hb ↦ by
        rw [uIcc_of_le hs₀.1.le] at ha hb
        have hd := (lipschitzOnWith_albertiReparam hy hinc hν hν1).dist_le_mul
          a ⟨ha.1, ha.2.trans hs₀.2.le⟩ b ⟨hb.1, hb.2.trans hs₀.2.le⟩
        rwa [dist_eq_norm, norm_fin1_eq_abs, PiLp.sub_apply, ← Real.dist_eq] at hd
      ).absolutelyContinuousOnInterval
    have hac2 : AbsolutelyContinuousOnInterval y 0 s₀ := (isAlbertiProfile_iff.mp hy).1.mono (by
      rw [uIcc_of_le hs₀.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs₀.2.le)
    have hr0 : albertiReparam y ν 0 0 = y τ₀ := by
      rw [albertiReparam_eq_piecewise hy hν hν1 (left_mem_Icc.mpr zero_le_one),
        ite_eq_right_iff.mpr fun h ↦ (hs₀.1.not_ge h).elim, single_fin1_coord0, zero_add]
    have hrs₀ : albertiReparam y ν s₀ 0 = y (albertiSwitch y ν) := by
      rw [albertiReparam_eq_piecewise hy hν hν1 (Ioo_subset_Icc_self hs₀),
        ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, single_fin1_coord0]
      dsimp [s₀]; rw [albertiPhi_switch]; field_simp [(by linarith : ν ≠ 0)]; ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₀.1.le,
      intervalIntegral.integral_sub hac1.intervalIntegrable_deriv_of_finiteDimensional
        hac2.intervalIntegrable_deriv_of_finiteDimensional,
      hac1.integral_deriv_eq_sub_of_finiteDimensional,
      hac2.integral_deriv_eq_sub_of_finiteDimensional, hr0, hrs₀,
      (isAlbertiProfile_iff.mp hy).2.2.1, sub_zero]
  have hright_le :
      (∫ s in Ioo s₀ 1, ‖deriv (albertiReparam y ν) s - deriv (albertiTraj y) s‖) ≤
        (1 - y (albertiSwitch y ν)) + (1 - y s₀) := by
    have hac_y : AbsolutelyContinuousOnInterval y s₀ 1 := (isAlbertiProfile_iff.mp hy).1.mono (by
      rw [uIcc_of_le hs₀.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs₀.1.le le_rfl)
    have hint_sum : IntegrableOn (fun s ↦ ν + deriv y s) (Ioo s₀ 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀.2.le]
      exact intervalIntegrable_const.add hac_y.intervalIntegrable_deriv_of_finiteDimensional
    refine (setIntegral_mono_on
      (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀.1.le le_rfl)))
      hint_sum measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_
    · have hdy_pos := (isAlbertiProfile_iff.mp hy).2.2.2.2.1 s ⟨hs₀.1.le.trans hs.1.le, hs.2⟩
      refine le_trans (norm_sub_le _ _) (le_of_eq ?_)
      rw [deriv_albertiReparam_of_gt hy hν hν1 hs,
        deriv_albertiTraj_of_lt_one hy ⟨hs₀.1.le.trans hs.1.le, hs.2⟩,
        norm_single_fin1, norm_single_fin1, abs_of_pos (by linarith), abs_of_pos hdy_pos]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₀.2.le,
        intervalIntegral.integral_add intervalIntegrable_const
          hac_y.intervalIntegrable_deriv_of_finiteDimensional,
        intervalIntegral.integral_const, smul_eq_mul,
        hac_y.integral_deriv_eq_sub_of_finiteDimensional, (isAlbertiProfile_iff.mp hy).2.2.2.1,
        show (1 - s₀) * ν = 1 - y (albertiSwitch y ν) by
          dsimp [s₀]; rw [albertiPhi_switch]; field_simp [(by linarith : ν ≠ 0)]; ring]
  linarith

/-- The constructive terminal-endpoint reparametrization sequence
`k ↦ albertiReparam y (deriv y 0 + k + 1)` converges to `albertiTraj y` in
`W^{1,1}([0, 1]; ℝ¹)`. -/
theorem tendstoInW1pInterval_albertiReparam {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    (hinc : StrictMonoOn (deriv y) (Ico 0 1)) :
    TendstoInW1pInterval 1 0 1 (fun k : ℕ ↦ albertiReparam y (deriv y 0 + (k : ℝ) + 1))
      (albertiTraj y) := by
  let νSeq : ℕ → ℝ := fun k ↦ deriv y 0 + (k : ℝ) + 1
  have hdy0_pos := (isAlbertiProfile_iff.mp hy).2.2.2.2.1 0 (left_mem_Ico.mpr zero_lt_one)
  have hν_gt : ∀ k, deriv y 0 < νSeq k := fun k ↦ by dsimp [νSeq]; linarith
  have hν_ge1 : ∀ k, 1 ≤ νSeq k := fun k ↦ by dsimp [νSeq]; linarith
  have hν_top : Tendsto νSeq atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by dsimp [νSeq]; linarith) tendsto_natCast_atTop_atTop
  have ht_tend := tendsto_albertiSwitch_atTop hy hinc hν_gt hν_top
  have hs₀_tend : Tendsto (fun k ↦ albertiPhi y (νSeq k) (albertiSwitch y (νSeq k))) atTop
      (𝓝 1) := by
    have hdiff : Tendsto (fun k ↦ (y (albertiSwitch y (νSeq k)) - 1) / νSeq k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hν_top)
      have hy_mem : y (albertiSwitch y (νSeq k)) ∈ Icc (0 : ℝ) 1 :=
        hy.image_Icc ▸ mem_image_of_mem y (Ioo_subset_Icc_self (albertiSwitch_mem_Ioo hy (hν_gt k)))
      rw [Real.norm_eq_abs, abs_div, abs_of_nonpos (sub_nonpos.mpr hy_mem.2),
        abs_of_pos (by linarith [hν_ge1 k])]
      exact div_le_div_of_nonneg_right (by linarith [hy_mem.1]) (by linarith [hν_ge1 k])
    simpa [albertiPhi_switch] using tendsto_const_nhds.add hdiff
  have htau_tend : Tendsto (fun k ↦ albertiTau y (νSeq k)) atTop (𝓝 0) := by
    simpa [albertiTau_apply] using ht_tend.sub hs₀_tend
  have hlip_seq : ∀ k, IsLipschitzCurveOn 0 1 (albertiReparam y (νSeq k)) :=
    fun k ↦ isLipschitzCurveOn_albertiReparam hy hinc (hν_gt k) (hν_ge1 k)
  refine tendstoInW1pInterval_of_tendstoUniformlyOn_of_integral_rpow le_rfl zero_le_one
    (fun k ↦ ((hlip_seq k).memW1pInterval (p := 1) zero_le_one).continuousOn zero_le_one)
    (hy.memW1pInterval.continuousOn zero_le_one)
    (fun k ↦ (memW1pInterval_iff.mp ((hlip_seq k).memW1pInterval (p := 1) zero_le_one)).2)
    (memW1pInterval_iff.mp hy.memW1pInterval).2 ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hy.continuousOn) ε hε
    have hmax_tend : Tendsto (fun k ↦ max (albertiTau y (νSeq k))
        (1 - albertiPhi y (νSeq k) (albertiSwitch y (νSeq k)))) atTop (𝓝 0) := by
      simpa using htau_tend.max ((tendsto_const_nhds (x := (1 : ℝ))).sub hs₀_tend)
    filter_upwards [hmax_tend.eventually (gt_mem_nhds hδ)] with k hk s hs
    have htau := albertiTau_mem_Ico hy hinc (hν_gt k) (hν_ge1 k)
    have hpsi_mem : albertiPsiInv y (νSeq k) s ∈ Icc (0 : ℝ) 1 :=
      have himg : albertiPsiInv y (νSeq k) s ∈ Icc (albertiTau y (νSeq k)) 1 :=
        image_albertiPsiInv_Icc hy hinc (hν_gt k) (hν_ge1 k) ▸ mem_image_of_mem _ hs
      ⟨htau.1.trans himg.1, himg.2⟩
    have hdist_psi : dist (albertiPsiInv y (νSeq k) s) s < δ := by
      refine lt_of_le_of_lt ?_ hk
      by_cases hs_ge : albertiPhi y (νSeq k) (albertiSwitch y (νSeq k)) ≤ s
      · have hpsi_ge_t : albertiSwitch y (νSeq k) ≤ albertiPsiInv y (νSeq k) s := by
          rw [albertiPsiInv_apply, ite_eq_left_iff.mpr fun h ↦ (h hs_ge).elim]
          exact (switch_le_invFunOn_sub hy (hν_gt k) (hν_ge1 k) hs_ge hs.2).2
        have htau_nn : 0 ≤ albertiSwitch y (νSeq k) -
            albertiPhi y (νSeq k) (albertiSwitch y (νSeq k)) := albertiTau_apply y _ ▸ htau.1
        exact (le_max_right _ _).trans' (by
          rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hs.2], by linarith [hpsi_mem.2]⟩)
      · rw [albertiPsiInv_apply, ite_eq_right_iff.mpr fun h ↦ (hs_ge h).elim]
        exact (le_max_left _ _).trans' (by
          rw [Real.dist_eq, show s + albertiTau y (νSeq k) - s = albertiTau y (νSeq k) by ring,
            abs_of_nonneg htau.1])
    rw [dist_comm, dist_eq_norm, albertiReparam_apply, albertiTraj_apply, albertiTraj_apply,
      ← singleFin1CLM_apply, ← singleFin1CLM_apply, ← singleFin1CLM.map_sub, singleFin1CLM_apply,
      norm_single_fin1]
    simpa [Real.dist_eq] using huc (albertiPsiInv y (νSeq k) s) hpsi_mem s hs hdist_psi
  · have hy_s₀ : Tendsto (fun k ↦ y (albertiPhi y (νSeq k) (albertiSwitch y (νSeq k)))) atTop
        (𝓝 1) := by
      simpa [Function.comp_def, (isAlbertiProfile_iff.mp hy).2.2.2.1] using
        (hy.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hs₀_tend, Filter.Eventually.of_forall fun k ↦
            Ioo_subset_Icc_self (albertiPhi_switch_mem_Ioo hy (hν_gt k) (hν_ge1 k))⟩)
    have hy_tau : Tendsto (fun k ↦ y (albertiTau y (νSeq k))) atTop (𝓝 0) := by
      simpa [Function.comp_def, (isAlbertiProfile_iff.mp hy).2.2.1] using
        (hy.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨htau_tend, Filter.Eventually.of_forall fun k ↦
            Ico_subset_Icc_self (albertiTau_mem_Ico hy hinc (hν_gt k) (hν_ge1 k))⟩)
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity)
      (fun k ↦ by simpa [Real.rpow_one] using
        integral_deriv_sub_albertiReparam_le hy hinc (hν_gt k) (hν_ge1 k))
      (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).sub (hy_s₀.const_mul 2)).sub hy_tau)

/-- Explicit switch time `t_ν = 1 - 1 / (4 ν²)` for the model curve `y(s) = 1 - √(1 - s)`. -/
theorem albertiSwitch_albertiScalar {ν : ℝ} (hν : 1 / 2 < ν) :
    albertiSwitch albertiScalar ν = 1 - 1 / (4 * ν ^ 2) := by
  have hν_pos : 0 < ν := by linarith
  have hden_gt : 1 < 4 * ν ^ 2 := by nlinarith
  have ht_mem : 1 - 1 / (4 * ν ^ 2) ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one (by positivity : 0 < 4 * ν ^ 2)).mpr hden_gt],
      by linarith [show (0 : ℝ) < 1 / (4 * ν ^ 2) by positivity]⟩
  refine albertiSwitch_eq_of_eq strictMonoOn_deriv_albertiScalar ht_mem ?_
  rw [deriv_albertiScalar_of_lt_one ht_mem.2,
    show 1 - (1 - 1 / (4 * ν ^ 2)) = (1 / (2 * ν)) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by positivity)]
  field_simp

/-- Explicit reparametrization breakpoint `φ_ν(t_ν) = 1 - 1 / (2 ν²)` for the model curve
`y(s) = 1 - √(1 - s)`. -/
theorem albertiPhi_switch_albertiScalar {ν : ℝ} (hν : 1 / 2 < ν) :
    albertiPhi albertiScalar ν (albertiSwitch albertiScalar ν) = 1 - 1 / (2 * ν ^ 2) := by
  have hν_pos : 0 < ν := by linarith
  have hden_gt : 1 < 4 * ν ^ 2 := by nlinarith
  have ht_le : 1 - 1 / (4 * ν ^ 2) ≤ 1 := by
    linarith [show (0 : ℝ) < 1 / (4 * ν ^ 2) by positivity]
  rw [albertiPhi_switch, albertiSwitch_albertiScalar hν, albertiScalar_apply,
    ite_eq_left_iff.mpr fun h ↦ (h ht_le).elim,
    show 1 - (1 - 1 / (4 * ν ^ 2)) = (1 / (2 * ν)) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by positivity)]
  field_simp; ring

/-- Explicit initial preimage time `τ_ν = 1 / (4 ν²)` for the model curve
`y(s) = 1 - √(1 - s)`. -/
theorem albertiTau_albertiScalar {ν : ℝ} (hν : 1 ≤ ν) :
    albertiTau albertiScalar ν = 1 / (4 * ν ^ 2) := by
  have hν_half : 1 / 2 < ν := by linarith
  have hν_ne : ν ≠ 0 := by linarith
  rw [albertiTau_apply, albertiPhi_switch_albertiScalar hν_half,
    albertiSwitch_albertiScalar hν_half]
  field_simp; ring

/-- For the model curve `y(s) = 1 - √(1 - s)` and every `ν ≥ 1`, the reparametrized initial
coordinate `y_ν(0)₀ = y(τ_ν)` is strictly positive (matching Figure 3). -/
theorem albertiReparam_zero_albertiScalar_pos {ν : ℝ} (hν : 1 ≤ ν) :
    0 < albertiReparam albertiScalar ν 0 0 := by
  have hν0 : deriv albertiScalar 0 < ν := by rw [deriv_albertiScalar_zero]; linarith
  rw [albertiReparam_zero isAlbertiProfile_albertiScalar hν0 hν, single_fin1_coord0,
    albertiTau_albertiScalar hν, ← albertiScalar_zero]
  exact isAlbertiProfile_albertiScalar.strictMonoOn (left_mem_Icc.mpr zero_le_one)
    ⟨by positivity, (div_le_one (by positivity : 0 < 4 * ν ^ 2)).mpr (by nlinarith)⟩
    (by positivity)

/-- For the model curve `y(s) = 1 - √(1 - s)`, the breakpoint satisfies `φ_ν(t_ν) ≤ 0` whenever
`1 / 2 < ν` and `ν ^ 2 ≤ 1 / 2`. -/
theorem albertiPhi_switch_albertiScalar_nonpos {ν : ℝ} (hν : 1 / 2 < ν) (hν2 : ν ^ 2 ≤ 1 / 2) :
    albertiPhi albertiScalar ν (albertiSwitch albertiScalar ν) ≤ 0 := by
  rw [albertiPhi_switch_albertiScalar hν]
  have hden_pos : 0 < 2 * ν ^ 2 := by nlinarith
  have hle : 1 ≤ 1 / (2 * ν ^ 2) := (one_le_div hden_pos).mpr (by linarith)
  linarith

/-- Explicit counterexample at `ν = 3 / 5` (`1 / 2 < 3 / 5 ≤ 1 / √2`) where
`φ_{3/5}(t_{3/5}) = -7 / 18 < 0`, illustrating why `ν` must be sufficiently large in Example
5.1(d). -/
theorem albertiPhi_switch_albertiScalar_neg_of_three_fifths :
    albertiPhi albertiScalar (3 / 5) (albertiSwitch albertiScalar (3 / 5)) < 0 := by
  rw [albertiPhi_switch_albertiScalar (by norm_num)]
  norm_num

end ConstructiveReparametrization

end Papers.arxiv_2201_07222
